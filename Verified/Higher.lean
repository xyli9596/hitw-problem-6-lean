import Mathlib.FieldTheory.Separable
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

namespace HITW.Higher

open Polynomial

/-- The polynomials `R₁ = z^(q-1)-1` and `R₂ = R₁' + R₁²` in
Proposition 1.3 are coprime. The parameter `k` is `q-1`. -/
theorem coprime_first_second (k : ℕ) (hk : 0 < k) :
    IsCoprime (X ^ k - 1 : ℂ[X])
      ((X ^ k - 1 : ℂ[X]).derivative + (X ^ k - 1) ^ 2) := by
  let P : ℂ[X] := X ^ k - 1
  have hcast : (k : ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
  have hs : P.Separable := by
    simpa [P] using (separable_X_pow_sub_C (F := ℂ) (n := k) 1 hcast one_ne_zero)
  have hc : IsCoprime P P.derivative := hs
  simpa [P, pow_two] using hc.add_mul_left_right P

/-- Bézout yields the coefficients required for any prescribed `Rₙ`. -/
theorem bezout_for_higher (k : ℕ) (hk : 0 < k) (R : ℂ[X]) :
    ∃ U V : ℂ[X], R = U * ((X ^ k - 1 : ℂ[X]).derivative + (X ^ k - 1) ^ 2)
      + V * (X ^ k - 1) := by
  obtain ⟨a, b, hab⟩ := coprime_first_second k hk
  refine ⟨R * b, R * a, ?_⟩
  calc
    R = R * 1 := by simp
    _ = R * (a * (X ^ k - 1) + b * ((X ^ k - 1 : ℂ[X]).derivative + (X ^ k - 1) ^ 2)) := by rw [hab]
    _ = _ := by ring

/-- The extra relation added to the equation in Proposition 1.3. -/
theorem additional_relation (E P : ℂ) (hE : E ≠ 0) :
    (1 + E⁻¹) * (E * P) - P * (1 + E) = 0 := by
  field_simp
  ring

/-- The recurrence `Rₙ₊₁ = Rₙ' + Q' Rₙ` follows from the product and chain rules. -/
theorem derivative_recurrence (Q R : ℂ → ℂ) (z q r : ℂ)
    (hQ : HasDerivAt Q q z) (hR : HasDerivAt R r z) :
    HasDerivAt (fun w ↦ Complex.exp (Q w) * R w)
      (Complex.exp (Q z) * (r + q * R z)) z := by
  simpa only [Pi.mul_def, mul_add, mul_assoc, add_comm] using (hQ.cexp.mul hR)

/-- Substitution of the Bézout identity and the extra relation into the equation. -/
theorem equation_algebra (E P R₂ Rₙ U V : ℂ) (hE : E ≠ 0)
    (hR : Rₙ = U * R₂ + V * P) :
    E * Rₙ - U * (E * R₂) + (1 + E⁻¹ - V) * (E * P) - P * (1 + E) = 0 := by
  rw [hR]
  field_simp
  ring

end HITW.Higher
