import Challenge
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! Degree-zero normalized presentations in the proof of Corollary 1.2. -/

open Polynomial
open scoped BigOperators

namespace HITW

/-- A normalized exponent of degree at most zero is the zero polynomial. -/
theorem normalized_exponent_eq_zero_of_natDegree_le_zero {p : Polynomial ℂ}
    (h₀ : p.eval 0 = 0) (hd : p.natDegree ≤ 0) : p = 0 := by
  rw [eq_C_of_natDegree_le_zero hd, coeff_zero_eq_eval_zero, h₀, map_zero]

/-- If all exponents in a normalized presentation have degree at most zero,
the exponential polynomial is the sum of its polynomial multipliers. -/
theorem polynomialFunction_expSum_of_natDegree_le_zero {m : ℕ}
    {P Q : Fin m → Polynomial ℂ} (hQ : ∀ j, (Q j).eval 0 = 0)
    (hd : ∀ j, (Q j).natDegree ≤ 0) : PolynomialFunction (expSum P Q) := by
  have hz (j : Fin m) : Q j = 0 :=
    normalized_exponent_eq_zero_of_natDegree_le_zero (hQ j) (hd j)
  refine ⟨∑ j, P j, ?_⟩
  funext z
  simp [expSum, hz, eval_finsetSum]

end HITW
