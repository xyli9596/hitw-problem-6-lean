import Challenge
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The multiplicity form of initial-value uniqueness for the monic
equations in Proposition 5.1. -/

open scoped BigOperators

namespace HITW.HigherInitialValue

private theorem le_order_sum {ι : Type*} (s : Finset ι) (g : ι → ℂ → ℂ) (z : ℂ)
    {k : ℕ∞} (h : ∀ i ∈ s, k ≤ analyticOrderAt (g i) z) :
    k ≤ analyticOrderAt (∑ i ∈ s, g i) z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [(AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero (f := (0 : ℂ → ℂ))
      z (fun _ => analyticAt_const)).mpr rfl]
    exact le_top
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (le_min (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))).trans le_analyticOrderAt_add

/-- A nonzero entire solution of a monic homogeneous order-`n`
equation with entire coefficients cannot have a zero of order `n`. -/
theorem analyticOrderAt_lt_of_solvesOrder {n : ℕ} {f : ℂ → ℂ} {A : Fin n → ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hA : ∀ j z, AnalyticAt ℂ (A j) z)
    (hne : f ≠ 0) (hn : 0 < n) (hODE : SolvesOrder n f A) (z : ℂ) :
    analyticOrderAt f z < (n : ℕ∞) := by
  have htop : analyticOrderAt f z ≠ ⊤ :=
    fun h => hne ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero z hf).mp h)
  by_contra! hge
  let m := analyticOrderNatAt f z
  have hm : (m : ℕ∞) = analyticOrderAt f z := Nat.cast_analyticOrderNatAt htop
  have hnm : n ≤ m := ENat.natCast_le_natCast.mp (hm ▸ hge)
  have horder (j : ℕ) (hj : j ≤ m) :
      analyticOrderAt (iteratedDeriv j f) z = (m - j : ℕ) := by
    rw [iteratedDeriv_eq_iterate]
    exact analyticOrderAt_iterated_deriv (hf z) hm (by omega) hj
  have hEq : iteratedDeriv n f = -(∑ j : Fin n, A j * iteratedDeriv j.val f) := by
    funext w
    simp only [Pi.neg_apply, Finset.sum_apply, Pi.mul_apply]
    have hw := hODE w
    linear_combination hw
  have hterms (j : Fin n) :
      (↑(m - n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (A j * iteratedDeriv j.val f) z := by
    have hfj : AnalyticAt ℂ (iteratedDeriv j.val f) z := by
      rw [iteratedDeriv_eq_iterate]
      exact (hf z).iterated_deriv j.val
    rw [analyticOrderAt_mul (hA j z) hfj, horder _ (j.isLt.le.trans hnm)]
    exact (ENat.natCast_le_natCast.mpr (show m - n + 1 ≤ m - j.val by omega)).trans
      (le_add_of_nonneg_left zero_le)
  have hsum := le_order_sum Finset.univ (fun j : Fin n => A j * iteratedDeriv j.val f) z
    (fun j _ => hterms j)
  have hnorder := horder n hnm
  rw [hEq, analyticOrderAt_neg] at hnorder
  rw [hnorder] at hsum
  exact (Nat.not_succ_le_self (m - n)) (ENat.natCast_le_natCast.mp hsum)

/-- Zero initial derivatives through order `n-1` force the entire
solution to vanish identically. -/
theorem zero_of_zero_initial_data {n : ℕ} {f : ℂ → ℂ} {A : Fin n → ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hA : ∀ j z, AnalyticAt ℂ (A j) z)
    (hn : 0 < n) (hODE : SolvesOrder n f A) {z : ℂ}
    (hzero : ∀ j < n, iteratedDeriv j f z = 0) : f = 0 := by
  by_contra hne
  exact (not_le_of_gt (analyticOrderAt_lt_of_solvesOrder hf hA hne hn hODE z))
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z)).mpr hzero)

/-- Entire solutions of the same equation with the same first `n`
initial derivatives are equal. -/
theorem unique_of_equal_initial_data {n : ℕ} {f g : ℂ → ℂ} {A : Fin n → ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hA : ∀ j z, AnalyticAt ℂ (A j) z) (hn : 0 < n)
    (hODEf : SolvesOrder n f A) (hODEg : SolvesOrder n g A) {z : ℂ}
    (hinit : ∀ j < n, iteratedDeriv j f z = iteratedDeriv j g z) : f = g := by
  have hd (k : ℕ) (w : ℂ) :
      iteratedDeriv k (f - g) w = iteratedDeriv k f w - iteratedDeriv k g w :=
    iteratedDeriv_sub (hf w).contDiffAt (hg w).contDiffAt
  apply sub_eq_zero.mp
  refine zero_of_zero_initial_data (fun w => (hf w).sub (hg w)) hA hn ?_ (z := z) ?_
  · intro w
    change iteratedDeriv n (f - g) w +
      (∑ j : Fin n, A j w * iteratedDeriv j.val (f - g) w) = 0
    simp_rw [hd, mul_sub, Finset.sum_sub_distrib]
    linear_combination hODEf w - hODEg w
  · intro j hj
    exact (hd j z).trans (sub_eq_zero.mpr (hinit j hj))

end HITW.HigherInitialValue
