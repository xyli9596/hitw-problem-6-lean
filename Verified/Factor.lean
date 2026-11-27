import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The elementary factorization after Theorem 1.1. -/
open scoped BigOperators
namespace HITWVerified

/-- A normalized polynomial of degree at most one is exactly linear. -/
theorem normalized_degree_one (p : Polynomial ℂ) (h0 : p.eval 0 = 0)
    (hdeg : p.natDegree ≤ 1) : p = Polynomial.C (p.coeff 1) * Polynomial.X := by
  have hc : p.coeff 0 = 0 := by simpa [Polynomial.coeff_zero_eq_eval_zero] using h0
  simpa [hc] using Polynomial.eq_X_add_C_of_natDegree_le_one hdeg

/-- The normalized exponent differences are linear in z. -/
theorem normalized_difference (p q : Polynomial ℂ)
    (hp : p.eval 0 = 0) (hq : q.eval 0 = 0) (h : (p - q).natDegree ≤ 1) :
    ∃ a : ℂ, p - q = Polynomial.C a * Polynomial.X := by
  exact ⟨(p - q).coeff 1, normalized_degree_one (p - q) (by simp [hp, hq]) h⟩

/-- Pulling out a common exponential is the precise algebraic step used before Dickson. -/
theorem factor_common_exponential {m : ℕ} (P Q : Fin m → Polynomial ℂ)
    (q : Polynomial ℂ) (a : Fin m → ℂ)
    (h : ∀ j, Q j = q + Polynomial.C (a j) * Polynomial.X) (z : ℂ) :
    (∑ j, (P j).eval z * Complex.exp ((Q j).eval z)) =
      Complex.exp (q.eval z) * ∑ j, (P j).eval z * Complex.exp (a j * z) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [h j]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Complex.exp_add]
  ring

/-- Multiplication by the nonvanishing exponential preserves the zero set. -/
theorem factor_zero_iff (q : Polynomial ℂ) (g : ℂ → ℂ) (z : ℂ) :
    Complex.exp (q.eval z) * g z = 0 ↔ g z = 0 := by
  simp [Complex.exp_ne_zero]
/-- A nonvanishing analytic factor also preserves zero multiplicities. -/
theorem nonvanishing_factor_order (u g : ℂ → ℂ) (z : ℂ)
    (hu : AnalyticAt ℂ u z) (hg : AnalyticAt ℂ g z) (huz : u z ≠ 0) :
    analyticOrderAt (u * g) z = analyticOrderAt g z := by
  rw [analyticOrderAt_mul hu hg, (hu.analyticOrderAt_eq_zero).2 huz, zero_add]

end HITWVerified
