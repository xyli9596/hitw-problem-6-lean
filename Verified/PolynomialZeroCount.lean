import Challenge
import Verified.Factor
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Algebra.Polynomial.Roots

/-! The zero count for a single exponential term. -/

open Filter Polynomial
open scoped BigOperators

namespace HITW

/-- Analytic multiplicity for a nonzero polynomial is its algebraic root multiplicity. -/
theorem analyticOrderNatAt_polynomial {P : Polynomial ℂ} (hP : P ≠ 0) (a : ℂ) :
    analyticOrderNatAt P.eval a = P.rootMultiplicity a := by
  obtain ⟨q, he, hq⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP a
  have hqa : q.eval a ≠ 0 := fun ha => hq (dvd_iff_isRoot.mpr ha)
  have ho : analyticOrderAt P.eval a = (P.rootMultiplicity a : ℕ∞) := by
    apply (AnalyticOnNhd.eval_polynomial P a (Set.mem_univ a)).analyticOrderAt_eq_natCast.mpr
    exact ⟨q.eval, AnalyticOnNhd.eval_polynomial q a (Set.mem_univ a), hqa, Filter.Eventually.of_forall fun z => by
      simpa only [eval_mul, eval_pow, eval_sub, eval_X, eval_C, smul_eq_mul] using
        congrArg (eval z) he⟩
  simp [analyticOrderNatAt, ho]

/-- The disk zero count of a polynomial times an exponential is bounded by its degree. -/
theorem zeroCount_polynomial_mul_exp_le_natDegree {P : Polynomial ℂ} (hP : P ≠ 0)
    (Q : Polynomial ℂ) (r : ℝ) :
    zeroCount (fun z => P.eval z * Complex.exp (Q.eval z)) r ≤ P.natDegree := by
  classical
  have horder (z : ℂ) :
      analyticOrderNatAt (fun z => P.eval z * Complex.exp (Q.eval z)) z =
        P.rootMultiplicity z := by
    have h := HITWVerified.nonvanishing_factor_order (fun z => Complex.exp (Q.eval z))
      P.eval z (AnalyticOnNhd.eval_polynomial Q z (Set.mem_univ z)).cexp
      (AnalyticOnNhd.eval_polynomial P z (Set.mem_univ z)) (Complex.exp_ne_zero _)
    have he : (fun z => P.eval z * Complex.exp (Q.eval z)) =
        (fun z => Complex.exp (Q.eval z)) * P.eval := by
      ext w
      exact mul_comm _ _
    simpa only [he, analyticOrderNatAt, h] using analyticOrderNatAt_polynomial hP z
  unfold zeroCount
  apply iSup_le
  intro s
  have hs : ∑ z ∈ s, P.roots.count z ≤ P.natDegree := by
    calc
      _ ≤ ∑ z ∈ s ∪ P.roots.toFinset, P.roots.count z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => Nat.zero_le _)
      _ = P.roots.card :=
        Multiset.sum_count_eq_card (fun _ hz => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz))
      _ ≤ P.natDegree := P.card_roots'
  calc
    _ ≤ ∑ z ∈ s, (P.roots.count z : ENNReal) := by
      apply Finset.sum_le_sum
      intro z _
      rw [horder, count_roots]
      split_ifs <;> simp
    _ ≤ (P.natDegree : ENNReal) := by exact_mod_cast hs

/-- In the one-term case the zero count is uniformly bounded. -/
theorem linearZeroCount_polynomial_mul_exp {P : Polynomial ℂ} (hP : P ≠ 0)
    (Q : Polynomial ℂ) : LinearZeroCount (fun z => P.eval z * Complex.exp (Q.eval z)) := by
  refine ⟨P.natDegree, ENNReal.natCast_lt_top _, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have h : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  exact (zeroCount_polynomial_mul_exp_le_natDegree hP Q r).trans
    (le_mul_of_one_le_right' h)

end HITW
