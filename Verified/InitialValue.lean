import Challenge
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

namespace HITW.InitialValue

private theorem second_deriv (f : ℂ → ℂ) : iteratedDeriv 2 f = deriv (deriv f) := by
  simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := f))

/-- A solution of the complex equation with zero value and first derivative is zero.
If a nonzero solution vanished to order (n \ge 2), its second derivative
would have order (n - 2), strictly below either lower-order term. -/
theorem zero_of_zero_initial_data {f A B : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hA : ∀ z, AnalyticAt ℂ A z)
    (hB : ∀ z, AnalyticAt ℂ B z)
    (heq : SolvesSecondOrder f A B) {z : ℂ}
    (hz : f z = 0) (hdz : deriv f z = 0) : f = 0 := by
  by_contra hfn
  have htop : analyticOrderAt f z ≠ ⊤ := by
    intro h
    have hf' : AnalyticOnNhd ℂ f Set.univ := fun w _ ↦ hf w
    have hzero := hf'.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_univ (Set.mem_univ z) (analyticOrderAt_eq_top.mp h)
    exact hfn (funext fun w ↦ hzero (Set.mem_univ w))
  have htwo : (↑(2 : ℕ) : ℕ∞) ≤ analyticOrderAt f z := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf z)).2
    intro i hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with (rfl | rfl)
    · simpa using hz
    · simpa using hdz
  let n := analyticOrderNatAt f z
  have hn : (n : ℕ∞) = analyticOrderAt f z := Nat.cast_analyticOrderNatAt htop
  have hn₂ : 2 ≤ n := ENat.natCast_le_natCast.mp (hn ▸ htwo : _ ≤ (n : ℕ∞))
  have h₁ : analyticOrderAt (deriv f) z = (n - 1 : ℕ) := by
    apply analyticOrderAt_deriv_of_pos (hf z)
    rw [← hn, ← Nat.cast_add_one]
    congr 1
    omega
  have h₂ : analyticOrderAt (deriv (deriv f)) z = (n - 2 : ℕ) := by
    apply analyticOrderAt_deriv_of_pos (hf z).deriv
    rw [h₁, ← Nat.cast_add_one]
    congr 1
    omega
  have hEq : deriv (deriv f) = -(A * deriv f + B * f) := by
    funext w
    have hw := heq w
    rw [second_deriv] at hw
    change deriv (deriv f) w = -(A w * deriv f w + B w * f w)
    linear_combination hw
  have hle₁ : (↑(n - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (A * deriv f) z := by
    rw [analyticOrderAt_mul (hA z) (hf z).deriv, h₁]
    exact le_add_of_nonneg_left zero_le
  have hle₂ : (↑(n - 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (B * f) z := by
    rw [analyticOrderAt_mul (hB z) (hf z), ← hn]
    exact (ENat.natCast_le_natCast.mpr (Nat.sub_le ..)).trans
      (le_add_of_nonneg_left zero_le)
  have hp := (le_min hle₁ hle₂).trans
    (le_analyticOrderAt_add (f := A * deriv f) (g := B * f) (z₀ := z))
  rw [hEq, analyticOrderAt_neg] at h₂
  rw [h₂] at hp
  have hbad := ENat.natCast_le_natCast.mp hp
  omega

/-- Entire solutions of the same second-order equation with the same
initial value and first derivative coincide. -/
theorem unique_of_equal_initial_data {f g A B : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hg : ∀ z, AnalyticAt ℂ g z)
    (hA : ∀ z, AnalyticAt ℂ A z)
    (hB : ∀ z, AnalyticAt ℂ B z)
    (heqf : SolvesSecondOrder f A B) (heqg : SolvesSecondOrder g A B)
    {z : ℂ} (hz : f z = g z) (hdz : deriv f z = deriv g z) : f = g := by
  apply sub_eq_zero.mp
  have hfirst : deriv (f - g) = deriv f - deriv g := by
    funext w
    exact deriv_sub (hf w).differentiableAt (hg w).differentiableAt
  have hsecond : deriv (deriv (f - g)) = deriv (deriv f) - deriv (deriv g) := by
    rw [hfirst]
    funext w
    exact deriv_sub (hf w).deriv.differentiableAt (hg w).deriv.differentiableAt
  refine zero_of_zero_initial_data (fun w ↦ (hf w).sub (hg w)) hA hB ?_ (z := z) ?_ ?_
  · intro w
    have hwf := heqf w
    have hwg := heqg w
    rw [second_deriv] at hwf hwg
    rw [second_deriv, hsecond, hfirst]
    simp only [Pi.sub_apply]
    linear_combination hwf - hwg
  · exact sub_eq_zero.mpr hz
  · rw [hfirst]
    exact sub_eq_zero.mpr hdz

/-- At each zero of a nonzero solution, the first derivative is nonzero. -/
theorem nonzero_solution_deriv_ne_zero {f A B : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hA : ∀ z, AnalyticAt ℂ A z)
    (hB : ∀ z, AnalyticAt ℂ B z)
    (heq : SolvesSecondOrder f A B) (hnonzero : f ≠ 0) {z : ℂ}
    (hz : f z = 0) : deriv f z ≠ 0 :=
  fun hdz ↦ hnonzero (zero_of_zero_initial_data hf hA hB heq hz hdz)

/-- In Section 2.2 each nonzero entire solution, including a twisted
solution, has analytic order exactly one at every zero. -/
theorem simple_zero_of_secondOrder {f A B : ℂ → ℂ}
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hA : ∀ z, AnalyticAt ℂ A z)
    (hB : ∀ z, AnalyticAt ℂ B z)
    (heq : SolvesSecondOrder f A B) (hnonzero : f ≠ 0) {z : ℂ}
    (hz : f z = 0) : analyticOrderAt f z = 1 :=
  (hf z).analyticOrderAt_eq_one_of_zero_deriv_ne_zero hz
    (nonzero_solution_deriv_ne_zero hf hA hB heq hnonzero hz)

end HITW.InitialValue
