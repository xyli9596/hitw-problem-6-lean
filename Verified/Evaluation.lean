import Verified.Algebra
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Evaluation and differentiation of the formal exponential sums in Section 2.2. -/

noncomputable section
namespace HITW.Evaluation

open Polynomial

variable {G : Type*} [AddCommGroup G]

/-- Formal sums of polynomial multiples of exponential monomials. -/
abbrev Formal (G : Type*) := AddMonoidAlgebra (Polynomial ℂ) G

private def polynomialEval : Polynomial ℂ →+* (ℂ → ℂ) where
  toFun P z := P.eval z
  map_zero' := by ext z; simp
  map_one' := by ext z; simp
  map_add' P Q := by ext z; simp
  map_mul' P Q := by ext z; simp

private def exponentEval (E : G →+ Polynomial ℂ) : Multiplicative G →* (ℂ → ℂ) where
  toFun γ z := Complex.exp ((E γ.toAdd).eval z)
  map_one' := by ext z; simp
  map_mul' γ δ := by ext z; simp [Complex.exp_add]

/-- Evaluate each formal monomial as `P(z) exp(E(γ)(z))`. -/
def eval (E : G →+ Polynomial ℂ) : Formal G →+* (ℂ → ℂ) :=
  AddMonoidAlgebra.liftNCRingHom polynomialEval (exponentEval E) (fun _ _ => Commute.all ..)

@[simp] theorem eval_single (E : G →+ Polynomial ℂ) (γ : G) (P : Polynomial ℂ) :
    eval E (AddMonoidAlgebra.single γ P) = fun z => P.eval z * Complex.exp ((E γ).eval z) := by
  rw [eval, AddMonoidAlgebra.liftNCRingHom_single]
  rfl

/-- The ring homomorphism is the expected finite sum over the support. -/
theorem eval_eq_sum (E : G →+ Polynomial ℂ) (F : Formal G) (z : ℂ) :
    eval E F z = ∑ γ ∈ F.coeff.support, (F.coeff γ).eval z * Complex.exp ((E γ).eval z) := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  simp only [Finsupp.sum, map_sum, Finset.sum_apply, eval_single]

/-- The character values are constant polynomials in the group algebra. -/
def twist (χ : Multiplicative G →* ℂˣ) : Formal G →ₐ[Polynomial ℂ] Formal G :=
  HITW.Algebra.twist ((Units.map (Polynomial.C : ℂ →+* Polynomial ℂ).toMonoidHom).comp χ)

@[simp] theorem twist_single (χ : Multiplicative G →* ℂˣ) (γ : G) (P : Polynomial ℂ) :
    twist χ (AddMonoidAlgebra.single γ P) =
      AddMonoidAlgebra.single γ (P * Polynomial.C (χ (Multiplicative.ofAdd γ) : ℂ)) := by
  simp [twist]

/-- Evaluating the formal twist multiplies the term by the value of the character. -/
theorem eval_twist_single (E : G →+ Polynomial ℂ) (χ : Multiplicative G →* ℂˣ)
    (γ : G) (P : Polynomial ℂ) (z : ℂ) :
    eval E (twist χ (AddMonoidAlgebra.single γ P)) z =
      (χ (Multiplicative.ofAdd γ) : ℂ) * (P.eval z * Complex.exp ((E γ).eval z)) := by
  simp [mul_left_comm, mul_assoc]

/-- Evaluating a twisted sum gives exactly the manuscript's character-twist formula. -/
theorem eval_twist (E : G →+ Polynomial ℂ) (χ : Multiplicative G →* ℂˣ)
    (F : Formal G) (z : ℂ) :
    eval E (twist χ F) z = ∑ γ ∈ F.coeff.support,
      (χ (Multiplicative.ofAdd γ) : ℂ) * ((F.coeff γ).eval z * Complex.exp ((E γ).eval z)) := by
  classical
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single F]
  simp only [Finsupp.sum, map_sum, Finset.sum_apply, eval_twist_single]

/-- A character twist takes nonzero formal sums to nonzero formal sums. -/
theorem twist_ne_zero (χ : Multiplicative G →* ℂˣ) {F : Formal G} (hF : F ≠ 0) :
    twist χ F ≠ 0 := HITW.Algebra.twist_ne_zero _ hF

private def derivativeMonomial (E : G →+ Polynomial ℂ) (γ : G) :
    Polynomial ℂ →+ Formal G :=
  (AddMonoidAlgebra.singleAddHom γ).comp {
    toFun P := P.derivative + (E γ).derivative * P
    map_zero' := by simp
    map_add' P Q := by simp [mul_add, add_add_add_comm] }

/-- Differentiate the multiplier of the `γ` monomial by `P ↦ P' + E(γ)'P`. -/
def differentiate (E : G →+ Polynomial ℂ) : Formal G →+ Formal G :=
  (Finsupp.liftAddHom (derivativeMonomial E)).comp
    (AddMonoidAlgebra.coeffAddEquiv : Formal G ≃+ (G →₀ Polynomial ℂ)).toAddMonoidHom

@[simp] theorem differentiate_single (E : G →+ Polynomial ℂ) (γ : G) (P : Polynomial ℂ) :
    differentiate E (AddMonoidAlgebra.single γ P) =
      AddMonoidAlgebra.single γ (P.derivative + (E γ).derivative * P) := by
  change (Finsupp.liftAddHom (derivativeMonomial E)) (Finsupp.single γ P) = _
  rw [Finsupp.liftAddHom_apply_single]
  rfl

/-- Evaluation of a formal exponential sum is entire. -/
theorem analyticAt_eval (E : G →+ Polynomial ℂ) (F : Formal G) (z : ℂ) :
    AnalyticAt ℂ (eval E F) z := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero]
    exact (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => (0 : ℂ)) z)
  | add F H hF hH => simpa only [map_add] using hF.add hH
  | single γ P =>
    rw [eval_single]
    exact (AnalyticOnNhd.eval_polynomial P z (Set.mem_univ z)).mul
      ((AnalyticOnNhd.eval_polynomial (E γ) z (Set.mem_univ z)).cexp')

/-- Analytic differentiation commutes with evaluating the formal sum. -/
theorem hasDerivAt_eval (E : G →+ Polynomial ℂ) (F : Formal G) (z : ℂ) :
    HasDerivAt (eval E F) (eval E (differentiate E F) z) z := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH => simpa only [map_add, Pi.add_apply] using hF.add hH
  | single γ P =>
    rw [differentiate_single, eval_single, eval_single]
    have hc : P.derivative.eval z * Complex.exp ((E γ).eval z) +
        P.eval z * (Complex.exp ((E γ).eval z) * (E γ).derivative.eval z) =
        (P.derivative + (E γ).derivative * P).eval z * Complex.exp ((E γ).eval z) := by
      simp only [Polynomial.eval_add, Polynomial.eval_mul]
      ring
    simpa only [hc, Pi.mul_def] using (P.hasDerivAt z).mul (((E γ).hasDerivAt z).cexp)

theorem deriv_eval (E : G →+ Polynomial ℂ) (F : Formal G) :
    deriv (eval E F) = eval E (differentiate E F) :=
  funext fun z => (hasDerivAt_eval E F z).deriv

/-- The character is constant in `z`, so its twist commutes with differentiation. -/
theorem differentiate_twist (E : G →+ Polynomial ℂ) (χ : Multiplicative G →* ℂˣ)
    (F : Formal G) : differentiate E (twist χ F) = twist χ (differentiate E F) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add F H hF hH => simp [hF, hH]
  | single γ P =>
    simp only [twist_single, differentiate_single, Polynomial.derivative_mul,
      Polynomial.derivative_C, mul_zero, add_zero]
    congr 1
    ring

end HITW.Evaluation
