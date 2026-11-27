import Verified.Independence
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open Filter Topology
open scoped BigOperators

namespace HITW.Independence

/-- Clearing denominators in a rational relation gives an identity of entire
functions. Each resulting polynomial multiplier is zero iff the corresponding
rational multiplier is zero. -/
private theorem clear_rational_denominators {ι : Type*} (S : Finset ι)
    (R : ι → RatFunc ℂ) (Q : ι → Polynomial ℂ)
    (h : ∀ z : ℂ, (∀ i ∈ S, (R i).denom.eval z ≠ 0) →
      ∑ i ∈ S, RatFunc.eval (RingHom.id ℂ) z (R i) * Complex.exp ((Q i).eval z) = 0) :
    ∃ P : ι → Polynomial ℂ, (∀ i ∈ S, P i = 0 ↔ R i = 0) ∧
      (fun z : ℂ => ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z)) = 0 := by
  classical
  let D : Polynomial ℂ := ∏ i ∈ S, (R i).denom
  let P : ι → Polynomial ℂ := fun i => (R i).num * ∏ j ∈ S.erase i, (R j).denom
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (R i).denom_ne_zero)
  obtain ⟨z₀, hz₀⟩ := (Polynomial.finite_setOfPred_isRoot hD).exists_notMem
  have hD₀ : D.eval z₀ ≠ 0 := hz₀
  have hcont : Continuous (fun z => D.eval z) :=
    continuous_iff_continuousAt.mpr fun z =>
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℂ) D z (Set.mem_univ z)).continuousAt
  have hev : ∀ᶠ z in 𝓝 z₀, D.eval z ≠ 0 := hcont.continuousAt.eventually_ne hD₀
  refine ⟨P, ?_, ?_⟩
  · intro i _
    have hprod : (∏ j ∈ S.erase i, (R j).denom) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun j _ => (R j).denom_ne_zero)
    simp [P, hprod, RatFunc.num_eq_zero_iff]
  have hana : AnalyticOnNhd ℂ
      (fun z : ℂ => ∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z)) Set.univ := by
    apply Finset.analyticOnNhd_fun_sum
    intro i hi z hz
    exact (AnalyticOnNhd.eval_polynomial (P i) z hz).mul
      (AnalyticOnNhd.eval_polynomial (Q i) z hz).cexp'
  apply hana.eq_of_eventuallyEq analyticOnNhd_const
  filter_upwards [hev] with z hz
  have hsplit (i : ι) (hi : i ∈ S) :
      D.eval z = (∏ j ∈ S.erase i, (R j).denom).eval z * (R i).denom.eval z := by
    rw [← Polynomial.eval_mul, Finset.prod_erase_mul S _ hi]
  have hne (i : ι) (hi : i ∈ S) : (R i).denom.eval z ≠ 0 := by
    intro hi₀
    exact hz (by rw [hsplit i hi, hi₀, mul_zero])
  change (∑ i ∈ S, (P i).eval z * Complex.exp ((Q i).eval z)) = 0
  calc
    _ = D.eval z * ∑ i ∈ S, RatFunc.eval (RingHom.id ℂ) z (R i) *
        Complex.exp ((Q i).eval z) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      rw [hsplit i hi]
      simp only [P, Polynomial.eval_mul, RatFunc.eval, Polynomial.eval₂_id]
      field_simp [hne i hi]
    _ = 0 := by rw [h z hne, mul_zero]

/-- The independence statement in Section 2.2, with coefficients in `ℂ(z)`.
The relation is evaluated at every point where all coefficients are regular. -/
theorem exp_rational_independent {ι : Type*} (S : Finset ι)
    (R : ι → RatFunc ℂ) (Q : ι → Polynomial ℂ)
    (hQ : Set.InjOn Q (↑S : Set ι)) (hnorm : ∀ i ∈ S, (Q i).eval 0 = 0)
    (h : ∀ z : ℂ, (∀ i ∈ S, (R i).denom.eval z ≠ 0) →
      ∑ i ∈ S, RatFunc.eval (RingHom.id ℂ) z (R i) * Complex.exp ((Q i).eval z) = 0) :
    ∀ i ∈ S, R i = 0 := by
  obtain ⟨P, hP, hz⟩ := clear_rational_denominators S R Q h
  intro i hi
  exact (hP i hi).mp (exp_polynomial_independent S P Q hQ hnorm hz i hi)

end HITW.Independence
