import Challenge
import Verified.Higher
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The explicit solution and coefficients in the proof of Proposition 1.3. -/

open Polynomial
open scoped BigOperators

namespace HITW.HigherConstruction

/-- The normalized exponent `z^q/q - z`. -/
noncomputable def prescribedExponent (q : ℕ) : Polynomial ℂ :=
  monomial q ((q : ℂ)⁻¹) - X

theorem prescribedExponent_eval_zero {q : ℕ} (hq : 0 < q) :
    (prescribedExponent q).eval 0 = 0 := by
  simp [prescribedExponent, hq.ne']

theorem prescribedExponent_coeff {q : ℕ} (hq : 2 ≤ q) :
    (prescribedExponent q).coeff q = (q : ℂ)⁻¹ := by
  simp [prescribedExponent, coeff_X, show 1 ≠ q by omega]

theorem prescribedExponent_natDegree {q : ℕ} (hq : 2 ≤ q) :
    (prescribedExponent q).natDegree = q := by
  refine le_antisymm ((natDegree_sub_le _ _).trans (max_le (natDegree_monomial_le _) ?_))
    (le_natDegree_of_ne_zero ?_)
  · simpa using (show 1 ≤ q by omega)
  · rw [prescribedExponent_coeff hq]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))

theorem prescribedExponent_derivative {q : ℕ} (hq : 0 < q) :
    (prescribedExponent q).derivative = X ^ (q - 1) - 1 := by
  rw [prescribedExponent, derivative_sub, derivative_monomial, derivative_X,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'), monomial_one_right_eq_X_pow]

/-- The polynomial factor of the (j)-th derivative of `exp Q`. -/
noncomputable def derivativeMultiplier (Q : Polynomial ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | j + 1 => (derivativeMultiplier Q j).derivative + Q.derivative * derivativeMultiplier Q j

@[simp] theorem derivativeMultiplier_one (Q : Polynomial ℂ) :
    derivativeMultiplier Q 1 = Q.derivative := by simp [derivativeMultiplier]

theorem derivativeMultiplier_two (Q : Polynomial ℂ) :
    derivativeMultiplier Q 2 = Q.derivative.derivative + Q.derivative ^ 2 := by
  change (derivativeMultiplier Q 1).derivative + Q.derivative * derivativeMultiplier Q 1 = _
  rw [derivativeMultiplier_one, pow_two]

/-- Every positive derivative of `1 + exp Q` is `exp Q` times a
polynomial, by the product and chain rules. -/
theorem iteratedDeriv_one_add_exp (Q : Polynomial ℂ) (j : ℕ) (hj : 0 < j) (z : ℂ) :
    iteratedDeriv j (fun w => 1 + Complex.exp (Q.eval w)) z =
      Complex.exp (Q.eval z) * (derivativeMultiplier Q j).eval z := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  clear hj
  induction k generalizing z with
  | zero =>
    simpa [iteratedDeriv_one, mul_comm] using ((Q.hasDerivAt z).cexp.const_add 1).deriv
  | succ k ih =>
    rw [show k.succ + 1 = (k + 1) + 1 from rfl, iteratedDeriv_succ, _root_.funext ih]
    simpa only [derivativeMultiplier, eval_add, eval_mul] using
      (Higher.derivative_recurrence _ _ z _ _ (Q.hasDerivAt z)
        ((derivativeMultiplier Q (k + 1)).hasDerivAt z)).deriv

/-- The three nonzero slots in the prescribed equation are
`-Q'`, `1 - V + exp (-Q)` and `-U`. -/
noncomputable def prescribedCoefficients {n : ℕ} (q : ℕ) (U V : Polynomial ℂ)
    (j : Fin n) : ℂ → ℂ :=
  match j.val with
  | 0 => fun z => -(prescribedExponent q).derivative.eval z
  | 1 => fun z => 1 - V.eval z + Complex.exp (-(prescribedExponent q).eval z)
  | 2 => fun z => -U.eval z
  | _ => 0

private theorem prescribed_sum {n : ℕ} (hn : 3 ≤ n) (q : ℕ)
    (U V : Polynomial ℂ) (f : ℂ → ℂ) (z : ℂ) :
    (∑ j : Fin n, prescribedCoefficients q U V j z * iteratedDeriv j.val f z) =
      -(prescribedExponent q).derivative.eval z * f z +
      ((1 - V.eval z + Complex.exp (-(prescribedExponent q).eval z)) * iteratedDeriv 1 f z +
      -U.eval z * iteratedDeriv 2 f z) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [prescribedCoefficients, Fin.val_succ, iteratedDeriv_zero,
    Nat.mod_eq_of_lt (show 2 < k + 3 by omega)]

/-- Bézout for `Q'` and `Q'' + (Q')²` gives the explicit order-`n`
equation for `1 + exp Q`, with every coefficient above order two zero. -/
theorem exists_prescribed_coefficients {n q : ℕ} (hn : 3 ≤ n) (hq : 2 ≤ q) :
    ∃ U V : Polynomial ℂ,
      SolvesOrder n (fun z => 1 + Complex.exp ((prescribedExponent q).eval z))
        (prescribedCoefficients q U V) := by
  let Q := prescribedExponent q
  let P := Q.derivative
  let f : ℂ → ℂ := fun z => 1 + Complex.exp (Q.eval z)
  have hP : P = X ^ (q - 1) - 1 := prescribedExponent_derivative (by omega)
  obtain ⟨U, V, hUV⟩ := Higher.bezout_for_higher (q - 1) (by omega) (derivativeMultiplier Q n)
  rw [← hP] at hUV
  refine ⟨U, V, fun z => ?_⟩
  change iteratedDeriv n f z +
    (∑ j : Fin n, prescribedCoefficients q U V j z * iteratedDeriv j.val f z) = 0
  rw [prescribed_sum hn, iteratedDeriv_one_add_exp Q n (by omega) z,
    iteratedDeriv_one_add_exp Q 1 (by decide) z, iteratedDeriv_one_add_exp Q 2 (by decide) z,
    derivativeMultiplier_one, derivativeMultiplier_two]
  change Complex.exp (Q.eval z) * (derivativeMultiplier Q n).eval z +
    (-P.eval z * (1 + Complex.exp (Q.eval z)) +
      ((1 - V.eval z + Complex.exp (-(Q.eval z))) * (Complex.exp (Q.eval z) * P.eval z) +
        -U.eval z * (Complex.exp (Q.eval z) * (P.derivative + P ^ 2).eval z))) = 0
  rw [Complex.exp_neg]
  have hEval :
      (derivativeMultiplier Q n).eval z =
        U.eval z * (P.derivative + P ^ 2).eval z + V.eval z * P.eval z := by
    simpa only [eval_add, eval_mul] using congrArg (fun p : Polynomial ℂ => p.eval z) hUV
  convert Higher.equation_algebra _ _ _ _ _ _ (Complex.exp_ne_zero (Q.eval z)) hEval using 1
  ring

end HITW.HigherConstruction
