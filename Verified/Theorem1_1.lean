import Verified.FilledNormalization
import Verified.LinearFrequency
import Verified.JensenLinearBound
import Verified.ZeroCountDivisor
import Verified.PolynomialZeroCount

/-! The exponent and zero-count clauses of Theorem 1.1. -/

open Filter Polynomial
open scoped BigOperators

namespace HITW

/-- Exponential type gives the required linear bound for the closed-disk
count with analytic multiplicities. -/
theorem linearZeroCount_of_exp_bound {g : ℂ → ℂ} (hg : ∀ z, AnalyticAt ℂ g z)
    {A B : ℝ} (hbound : ∀ z, ‖g z‖ ≤ A * Real.exp (B * ‖z‖)) : LinearZeroCount g := by
  obtain ⟨C, hC, h⟩ := JensenLinearBound.divisor_mass_le_linear hg hbound
  refine ⟨ENNReal.ofReal C, ENNReal.ofReal_lt_top, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  rw [zeroCount_eq_divisor_mass hg r, ← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h r hr)

/-- Apply Jensen after removing the common exponential. This estimate works
for any nonempty number of terms, including a single zero frequency. -/
theorem linearZeroCount_of_exponent_difference {m : ℕ} {P Q : Fin m → Polynomial ℂ}
    (hnf : normalized P Q) (hne : expSum P Q ≠ 0)
    (hdeg : ∀ i j, (Q i - Q j).natDegree ≤ 1) : LinearZeroCount (expSum P Q) := by
  obtain ⟨q, a, _, hf⟩ := exists_linear_frequency_factor hnf hne hdeg
  let u (z : ℂ) := Complex.exp (q.eval z)
  let g (z : ℂ) := ∑ j, (P j).eval z * Complex.exp (a j * z)
  have hu (z : ℂ) : AnalyticAt ℂ u z := by
    have hq : AnalyticAt ℂ (fun w => q.eval w) z := by
      simpa [aeval_def] using (analyticAt_id (z := z)).aeval_polynomial q
    exact hq.cexp
  have hg : ∀ z, AnalyticAt ℂ g z := analyticAt_linear_frequency_sum P a
  obtain ⟨A, B, _, _, hbound⟩ := linear_frequency_exp_bound P a
  obtain ⟨C, hC, h⟩ := linearZeroCount_of_exp_bound hg hbound
  have he : expSum P Q = u * g := funext hf
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with r hr
  rw [he, zeroCount_mul_of_nonvanishing hu hg (fun z => Complex.exp_ne_zero _) r]
  exact hr

/-- With one exponential term, the zero count is bounded in every closed
disk by the degree of its polynomial coefficient. -/
theorem zeroCount_expSum_one_le_natDegree (P Q : Fin 1 → Polynomial ℂ)
    (hP : P 0 ≠ 0) (r : ℝ) : zeroCount (expSum P Q) r ≤ (P 0).natDegree := by
  have he : expSum P Q = fun z => (P 0).eval z * Complex.exp ((Q 0).eval z) := by
    funext z
    simp [expSum]
  rw [he]
  exact zeroCount_polynomial_mul_exp_le_natDegree hP (Q 0) r

/-- Theorem 1.1, with zero multiplicities counted by the definition in
`Challenge.lean`. -/
theorem theorem_1_1 : Theorem1_1 := by
  intro f A B m P Q hA hB hnf hf hne heq
  have hdeg := Section3.exponent_difference_bound f A B P Q hA hB hnf hf hne heq
  refine ⟨hdeg, ?_⟩
  subst f
  exact linearZeroCount_of_exponent_difference hnf hne hdeg

end HITW
