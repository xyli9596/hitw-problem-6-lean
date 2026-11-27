import Verified.Theorem1_1
import Verified.Corollary
import Verified.CorollaryStructureExpansion
import Verified.ExponentialPolynomialOrder

/-! Section 4, conditional on the external HITW structure theorem. -/

open Filter Asymptotics Polynomial
open scoped BigOperators

namespace HITW.Corollary

/-- The second-order structure theorem of Heittokangas, Ishizaki, Tohge
and Wen (survey Theorem 4.16(a), with the normalized form from §3).
Low order for exponential polynomials is written as a bound on the
degrees in a normalized presentation. The orders of `f` and `A` are
expressed by the characteristic used in the challenge. -/
def HITWStructure4_16a : Prop :=
  ∀ f A B : ℂ → ℂ,
    ExponentialPolynomial f → Transcendental f →
    ExponentialPolynomial A → Transcendental A → Differentiable ℂ B →
    (ValueDistribution.characteristic B ⊤) =o[atTop]
      (ValueDistribution.characteristic A ⊤) →
    SolvesSecondOrder f A B →
    ∃ q : ℕ, 0 < q ∧ growthOrder f = (q : EReal) ∧ growthOrder A = (q : EReal) ∧
      (∃ v : ℂ, v ≠ 0 ∧ FrequenciesOnRay f q v ∧ FrequenciesOnRay A q (-v)) ∧
      (∃ (m : ℕ) (c : ℂ) (w : Fin m → ℂ) (F : Fin m → ℂ → ℂ),
        0 < m ∧ c ≠ 0 ∧ (∀ j, w j ≠ 0) ∧ Function.Injective w ∧
        (∀ j, F j ≠ 0) ∧
        (∀ j, ∃ (n : ℕ) (P Q : Fin n → Polynomial ℂ),
          normalized P Q ∧ F j = expSum P Q ∧ ∀ i, (Q i).natDegree < q) ∧
        f = fun z => c + ∑ j, F j z * Complex.exp (w j * z ^ q)) ∧
      (∃ (n : ℕ) (P Q : Fin n → Polynomial ℂ),
        normalized P Q ∧ B = expSum P Q ∧ ∀ i, (Q i).natDegree ≤ q - 1)

/-- Corollary 1.2 with its external structure theorem as an explicit premise. -/
theorem corollary_1_2_of_hitw (hstructure : HITWStructure4_16a) : Corollary1_2 := by
  intro f A B hf htf hA htA hB hsmall heq
  obtain ⟨q, hq, hqf, hqA, _, ⟨m, c, w, F, hm, hc, hw₀, hw, hF₀, hF, he⟩,
    ⟨k, PB, QB, hBnorm, hBe, hBdeg⟩⟩ :=
    hstructure f A B hf htf hA htA hB hsmall heq
  obtain ⟨n, P, Q, hnorm, hsum, i₀, i, hzero, hdeg⟩ :=
    exists_normalized_of_structural_sum q m hq hm c hc w hw₀ hw F hF₀ hF
  have hfEq : f = expSum P Q := he.trans hsum
  have hf₀ : f ≠ 0 := by
    intro hzero
    exact htf ⟨0, hzero.trans (by funext z; simp)⟩
  have hdiff := (theorem_1_1 f A B n P Q hA ⟨k, PB, QB, hBnorm, hBe⟩
    hnorm hfEq hf₀ heq).1
  have hq₁ := degree_one_from_constant_exponent Q i₀ i hzero hdeg hq hdiff
  rw [hq₁] at hqf hqA hBdeg
  refine ⟨by simpa using hqf, by simpa using hqA, ?_⟩
  rw [hBe]
  exact polynomialFunction_expSum_of_natDegree_le_zero hBnorm.2.2 (by simpa using hBdeg)

end HITW.Corollary
