import Challenge
import Verified.Factor
import Mathlib.Analysis.Analytic.Polynomial

/-! Factor a common exponential and bound the remaining linear-frequency sum. -/

open Filter Polynomial
open scoped BigOperators

namespace HITW

/-- A normalized finite presentation with linear exponent differences has a
common exponential factor and pairwise distinct linear frequencies. -/
theorem exists_linear_frequency_factor {m : ℕ} {P Q : Fin m → Polynomial ℂ}
    (hnf : normalized P Q) (hne : expSum P Q ≠ 0)
    (hdeg : ∀ i j, (Q i - Q j).natDegree ≤ 1) :
    ∃ (q : Polynomial ℂ) (a : Fin m → ℂ), Function.Injective a ∧
      ∀ z, expSum P Q z = Complex.exp (q.eval z) *
        ∑ j, (P j).eval z * Complex.exp (a j * z) := by
  have hm : 0 < m := by
    by_contra! h
    have hm : m = 0 := by omega
    subst m
    exact hne (by ext z; simp [expSum])
  let j₀ : Fin m := ⟨0, hm⟩
  let a (j : Fin m) := (Q j - Q j₀).coeff 1
  have hq (j : Fin m) : Q j = Q j₀ + C (a j) * X := by
    have h := HITWVerified.normalized_degree_one (Q j - Q j₀)
      (by simp [hnf.2.2]) (hdeg j j₀)
    rw [← h, add_sub_cancel]
  refine ⟨Q j₀, a, ?_, HITWVerified.factor_common_exponential P Q (Q j₀) a hq⟩
  intro i j h
  exact hnf.2.1 (by rw [hq i, hq j, h])

/-- Multiplication by an everywhere nonzero analytic factor preserves
the multiplicity count in every closed disk. -/
theorem zeroCount_mul_of_nonvanishing {u g : ℂ → ℂ}
    (hu : ∀ z, AnalyticAt ℂ u z) (hg : ∀ z, AnalyticAt ℂ g z)
    (hu₀ : ∀ z, u z ≠ 0) (r : ℝ) :
    zeroCount (u * g) r = zeroCount g r := by
  classical
  unfold zeroCount
  congr 1
  funext s
  apply Finset.sum_congr rfl
  intro z _
  rw [analyticOrderNatAt, analyticOrderNatAt,
    HITWVerified.nonvanishing_factor_order u g z (hu z) (hg z) (hu₀ z)]

private theorem polynomial_eval_exp_bound (P : Polynomial ℂ) (z : ℂ) :
    ‖P.eval z‖ ≤ (∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖) *
      Real.exp ((P.natDegree : ℝ) * ‖z‖) := by
  rw [eval_eq_sum_range]
  calc
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z^i‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1),
        ‖P.coeff i‖ * Real.exp ((P.natDegree : ℝ) * ‖z‖) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, norm_pow, Real.exp_nat_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have he : ‖z‖ ≤ Real.exp ‖z‖ :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      exact (pow_le_pow_left₀ (norm_nonneg _) he _).trans
        (pow_le_pow_right₀ (Real.one_le_exp (norm_nonneg _))
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    _ = _ := (Finset.sum_mul ..).symm

/-- A finite polynomially weighted linear-frequency sum is of exponential
type. Zero frequency and a single summand are allowed. -/
theorem linear_frequency_exp_bound {m : ℕ} (P : Fin m → Polynomial ℂ) (a : Fin m → ℂ) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ z : ℂ,
      ‖∑ j, (P j).eval z * Complex.exp (a j * z)‖ ≤ A * Real.exp (B * ‖z‖) := by
  let K (j : Fin m) := ∑ i ∈ Finset.range ((P j).natDegree + 1), ‖(P j).coeff i‖
  let b (j : Fin m) := ((P j).natDegree : ℝ) + ‖a j‖
  have hK (j : Fin m) : 0 ≤ K j := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hb (j : Fin m) : 0 ≤ b j := by dsimp [b]; positivity
  let A := ∑ j, K j
  let B := ∑ j, b j
  refine ⟨A, B, Finset.sum_nonneg (fun j _ => hK j), Finset.sum_nonneg (fun j _ => hb j), ?_⟩
  intro z
  calc
    ‖∑ j, (P j).eval z * Complex.exp (a j * z)‖ ≤
        ∑ j, ‖(P j).eval z * Complex.exp (a j * z)‖ := norm_sum_le _ _
    _ ≤ ∑ j, K j * Real.exp (B * ‖z‖) := by
      apply Finset.sum_le_sum
      intro j hj
      have he : ‖Complex.exp (a j * z)‖ ≤ Real.exp (‖a j‖ * ‖z‖) := by
        simpa only [norm_mul] using Complex.norm_exp_le_exp_norm (a j * z)
      have hbB : b j ≤ B := Finset.single_le_sum (f := b) (fun i _ => hb i) hj
      rw [norm_mul]
      calc
        _ ≤ (K j * Real.exp (((P j).natDegree : ℝ) * ‖z‖)) *
            Real.exp (‖a j‖ * ‖z‖) :=
          mul_le_mul (polynomial_eval_exp_bound (P j) z) he (norm_nonneg _)
            (mul_nonneg (hK j) (Real.exp_nonneg _))
        _ = K j * Real.exp (b j * ‖z‖) := by
          rw [mul_assoc, ← Real.exp_add]
          dsimp [b]
          rw [add_mul]
        _ ≤ K j * Real.exp (B * ‖z‖) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right hbB (norm_nonneg _))) (hK j)
    _ = _ := (Finset.sum_mul ..).symm

/-- The reduced linear-frequency sum is entire. -/
theorem analyticAt_linear_frequency_sum {m : ℕ} (P : Fin m → Polynomial ℂ)
    (a : Fin m → ℂ) (z : ℂ) :
    AnalyticAt ℂ (fun w => ∑ j, (P j).eval w * Complex.exp (a j * w)) z := by
  apply Finset.analyticAt_fun_sum
  intro j _
  have hp : AnalyticAt ℂ (fun w => (P j).eval w) z := by
    simpa [aeval_def] using (analyticAt_id (z := z)).aeval_polynomial (P j)
  exact hp.mul ((analyticAt_const.mul analyticAt_id).cexp)

end HITW
