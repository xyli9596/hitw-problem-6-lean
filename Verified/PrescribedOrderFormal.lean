import Verified.Twist
import Mathlib.Data.Fintype.EquivFin

/-! The group algebra realizes all orders of differentiation and evaluation
at the complex points used in Proposition 5.1. -/

open Polynomial
open scoped BigOperators
noncomputable section

namespace HITW.Evaluation

variable {G : Type*} [AddCommGroup G]

theorem eval_iterate_differentiate (E : G →+ Polynomial ℂ) (F : Formal G) (n : ℕ) :
    eval E (((differentiate E)^[n]) F) = iteratedDeriv n (eval E F) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ← deriv_eval, ih, iteratedDeriv_succ]

theorem iterate_differentiate_twist (E : G →+ Polynomial ℂ)
    (χ : Multiplicative G →* ℂˣ) (F : Formal G) (n : ℕ) :
    ((differentiate E)^[n]) (twist χ F) = twist χ (((differentiate E)^[n]) F) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      differentiate_twist]

/-- Evaluating a formal sum with distinct normalized exponents gives an
exponential polynomial in the convention of the challenge. -/
theorem exponentialPolynomial_eval (E : G →+ Polynomial ℂ) (hE : Function.Injective E)
    (hnorm : ∀ γ, (E γ).eval 0 = 0) (F : Formal G) : ExponentialPolynomial (eval E F) := by
  classical
  let S := F.coeff.support
  let e := S.equivFin.symm
  let P (i : Fin S.card) := F.coeff (e i)
  let Q (i : Fin S.card) := E (e i)
  refine ⟨S.card, P, Q, ⟨fun i => Finsupp.mem_support_iff.mp (e i).property,
    hE.comp (Subtype.val_injective.comp e.injective), fun i => hnorm (e i)⟩, ?_⟩
  funext z
  rw [eval_eq_sum, expSum]
  calc
    _ = ∑ γ : S, (F.coeff γ).eval z * Complex.exp ((E γ).eval z) :=
      (Finset.sum_coe_sort S _).symm
    _ = _ := (Equiv.sum_comp e _).symm

/-- A formal equation evaluates to the corresponding monic differential
equation, and injection recovers the formal equation. -/
theorem solvesOrder_eval_iff (E : G →+ Polynomial ℂ) (hE : Function.Injective E)
    (hnorm : ∀ γ, (E γ).eval 0 = 0) {n : ℕ} (F : Formal G) (A : Fin n → Formal G) :
    SolvesOrder n (eval E F) (fun j => eval E (A j)) ↔
      ((differentiate E)^[n]) F + ∑ j : Fin n, A j * ((differentiate E)^[j.val]) F = 0 := by
  constructor
  · intro h
    apply eval_injective E hE hnorm
    funext z
    simpa only [map_zero, map_add, map_sum, map_mul, Pi.add_apply, Finset.sum_apply,
      Pi.mul_apply, Pi.zero_apply, eval_iterate_differentiate] using h z
  · intro h z
    have he := congrArg (fun K => eval E K z) h
    simpa only [map_zero, map_add, map_sum, map_mul, Pi.add_apply, Finset.sum_apply,
      Pi.mul_apply, Pi.zero_apply, eval_iterate_differentiate] using he

private def torusMonomial : Multiplicative G →* Formal G where
  toFun g := AddMonoidAlgebra.single g.toAdd 1
  map_one' := rfl
  map_mul' g h := by simp [AddMonoidAlgebra.single_mul_single]

/-- A complex algebra point of the group algebra evaluates the base
polynomial at one point and the exponential monomials at a single twist
of that point. -/
theorem algebra_point_eq_twisted_eval (E : G →+ Polynomial ℂ) (φ : Formal G →ₐ[ℂ] ℂ) :
    ∃ (a : ℂ) (χ : Multiplicative G →* ℂˣ),
      ∀ F : Formal G, φ F = eval E (twist χ F) a := by
  let iP : Polynomial ℂ →+* Formal G := algebraMap _ _
  let a := φ (iP X)
  have hP : φ.toRingHom.comp iP = evalRingHom a := by
    apply Polynomial.ringHom_ext
    · intro c
      change φ (iP (C c)) = (C c).eval a
      rw [eval_C]
      exact φ.commutes c
    · simp [a]
  let τ := (φ.toMonoidHom.comp (torusMonomial (G := G))).toHomUnits
  let exp_a : Multiplicative G →* ℂ :=
    { toFun := fun g => Complex.exp ((E g.toAdd).eval a)
      map_one' := by simp
      map_mul' := fun g h => by simp [Complex.exp_add] }
  let χ := τ * exp_a.toHomUnits⁻¹
  refine ⟨a, χ, fun F => ?_⟩
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH => simp [hF, hH]
  | single γ P =>
    have hp : φ (iP P) = P.eval a := DFunLike.congr_fun hP P
    have hmul : (iP P) * AddMonoidAlgebra.single γ 1 = AddMonoidAlgebra.single γ P := by
      change AddMonoidAlgebra.single 0 P * AddMonoidAlgebra.single γ 1 = _
      simp [AddMonoidAlgebra.single_mul_single]
    rw [← hmul, map_mul, hp, hmul, eval_twist_single]
    have hχ : (χ (Multiplicative.ofAdd γ) : ℂ) =
        φ (AddMonoidAlgebra.single γ 1) * (Complex.exp ((E γ).eval a))⁻¹ := by
      simp [χ, τ, exp_a, torusMonomial, Units.val_inv_eq_inv_val]
    rw [hχ]
    field_simp [Complex.exp_ne_zero]

end HITW.Evaluation

namespace HITW.PrescribedOrder

open Evaluation

/-- The ambient group of all normalized polynomial exponents. -/
abbrev AllExponents : Submodule ℤ (Polynomial ℂ) :=
  ((evalRingHom 0 : Polynomial ℂ →+* ℂ).toAddMonoidHom.toIntLinearMap).ker

theorem exponentGroup_le_allExponents {m : ℕ} {Q : Fin m → Polynomial ℂ}
    (hQ : ∀ i, (Q i).eval 0 = 0) : exponentGroup Q ≤ AllExponents := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact hQ i

/-- The formal presentation on the solution's own exponent group. -/
def formalSolution {m : ℕ} (P Q : Fin m → Polynomial ℂ) : Formal (exponentGroup Q) :=
  Presentation.formalSum P (fun i => ⟨Q i, Submodule.subset_span ⟨i, rfl⟩⟩)

theorem eval_formalSolution {m : ℕ} (P Q : Fin m → Polynomial ℂ) :
    eval (exponentGroup Q).subtype.toAddMonoidHom (formalSolution P Q) = expSum P Q :=
  Presentation.eval_formalSum _ _ _

theorem eval_twist_formalSolution {m : ℕ} (P Q : Fin m → Polynomial ℂ)
    (χ : Multiplicative (exponentGroup Q) →* ℂˣ) :
    eval (exponentGroup Q).subtype.toAddMonoidHom (twist χ (formalSolution P Q)) =
      twistOfPresentation P Q χ := by
  funext z
  simp only [formalSolution, Presentation.formalSum, map_sum, Finset.sum_apply,
    eval_twist_single, twistOfPresentation]
  rfl

end HITW.PrescribedOrder
