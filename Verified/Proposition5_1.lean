import Verified.PrescribedOrderFormal
import Verified.FormalExponentRestriction
import Verified.HigherInitialValue
import Verified.TorusNullstellensatz

/-! The equivalence between a monic equation of prescribed order and
the multiplicities of all twists in Proposition 5.1. -/

open Polynomial
open scoped BigOperators
noncomputable section

namespace HITW.PrescribedOrder

open Evaluation ExponentRestriction

/-- Coefficients of an actual monic equation can be projected to the
solution's exponent group by discarding terms outside it. -/
theorem project_equation_to_exponent_group {n m : ℕ} (P Q : Fin m → Polynomial ℂ)
    (hQ : ∀ i, (Q i).eval 0 = 0) (A : Fin n → ℂ → ℂ)
    (hA : ∀ j, ExponentialPolynomial (A j)) (hODE : SolvesOrder n (expSum P Q) A) :
    let E := (exponentGroup Q).subtype.toAddMonoidHom
    let F := formalSolution P Q
    ∃ V : Fin n → Formal (exponentGroup Q),
      ((differentiate E)^[n]) F + ∑ j : Fin n, V j * ((differentiate E)^[j.val]) F = 0 := by
  classical
  dsimp only
  let E := (exponentGroup Q).subtype.toAddMonoidHom
  let F := formalSolution P Q
  let Eall := AllExponents.subtype.toAddMonoidHom
  let e := (Submodule.inclusion (exponentGroup_le_allExponents hQ)).toAddMonoidHom
  have he : Function.Injective e := by
    intro u v huv
    exact Subtype.ext (congrArg (fun p : AllExponents => (p : Polynomial ℂ)) huv)
  have heE : Eall.comp e = E := rfl
  choose k PA QA hnorm hsum using hA
  let W (j : Fin n) : Formal AllExponents := Presentation.formalSum (PA j)
    (fun i => ⟨QA j i, (hnorm j).2.2 i⟩)
  have hW (j : Fin n) : eval Eall (W j) = A j :=
    (Presentation.eval_formalSum Eall _ _).trans (hsum j).symm
  have hF : eval Eall (inclusion e F) = expSum P Q := by
    rw [eval_inclusion, heE, eval_formalSolution]
  have hODE' : SolvesOrder n (eval Eall (inclusion e F)) (fun j => eval Eall (W j)) := by
    rw [hF, funext hW]
    exact hODE
  have hformal := (solvesOrder_eval_iff Eall Subtype.val_injective
    (fun γ => γ.property) (inclusion e F) W).mp hODE'
  refine ⟨fun j => restrict e he (W j), ?_⟩
  have hh := congrArg (restrict e he) hformal
  simp only [map_add, map_sum, map_zero, iterate_differentiate_inclusion,
    heE, restrict_mul_inclusion, restrict_inclusion] at hh
  exact hh

/-- The forward direction, using the projected equation and the initial
value theorem for a monic equation of any positive order. -/
theorem twist_order_bound_of_equation {n m : ℕ} (P Q : Fin m → Polynomial ℂ)
    (hn : 0 < n) (hQ : ∀ i, (Q i).eval 0 = 0) (hf : expSum P Q ≠ 0)
    (A : Fin n → ℂ → ℂ) (hA : ∀ j, ExponentialPolynomial (A j))
    (hODE : SolvesOrder n (expSum P Q) A)
    (χ : Multiplicative (exponentGroup Q) →* ℂˣ) (z : ℂ) :
    analyticOrderAt (twistOfPresentation P Q χ) z < (n : ℕ∞) := by
  let E := (exponentGroup Q).subtype.toAddMonoidHom
  let F := formalSolution P Q
  have hnorm (γ : exponentGroup Q) : (E γ).eval 0 = 0 :=
    exponentGroup_le_allExponents hQ γ.property
  obtain ⟨V, hV⟩ := project_equation_to_exponent_group P Q hQ A hA hODE
  change ((differentiate E)^[n]) F + ∑ j : Fin n, V j * ((differentiate E)^[j.val]) F = 0 at hV
  have htw : SolvesOrder n (eval E (twist χ F)) (fun j => eval E (twist χ (V j))) := by
    apply (solvesOrder_eval_iff E Subtype.val_injective hnorm _ _).mpr
    simpa only [map_add, map_sum, map_mul, map_zero, ← iterate_differentiate_twist] using
      congrArg (twist χ) hV
  have hne : eval E (twist χ F) ≠ 0 := by
    apply eval_twist_ne_zero E Subtype.val_injective hnorm χ
    rwa [eval_formalSolution]
  rw [← eval_twist_formalSolution]
  exact HigherInitialValue.analyticOrderAt_lt_of_solvesOrder
    (analyticAt_eval E _) (fun j => analyticAt_eval E _) hne hn htw z

/-- The reverse direction, using the coefficient ring's complex points
and the finite-type weak Nullstellensatz. -/
theorem equation_of_twist_order_bound {n m : ℕ} (P Q : Fin m → Polynomial ℂ)
    (hn : 0 < n) (hQ : ∀ i, (Q i).eval 0 = 0)
    (h : ∀ (χ : Multiplicative (exponentGroup Q) →* ℂˣ) (z : ℂ),
      twistOfPresentation P Q χ z = 0 →
      analyticOrderAt (twistOfPresentation P Q χ) z < (n : ℕ∞)) :
    ∃ A : Fin n → ℂ → ℂ, (∀ j, ExponentialPolynomial (A j)) ∧
      SolvesOrder n (expSum P Q) A := by
  classical
  let G := exponentGroup Q
  let E := G.subtype.toAddMonoidHom
  let F := formalSolution P Q
  let D := differentiate E
  let H (j : Fin n) := (D^[j.val]) F
  have hnorm (γ : G) : (E γ).eval 0 = 0 :=
    exponentGroup_le_allExponents hQ γ.property
  let : Module.Finite ℤ G := Module.Finite.span_of_finite ℤ (Set.finite_range Q)
  let b := Module.Free.chooseBasis ℤ G
  have hp (φ : Formal G →ₐ[ℂ] ℂ) : ∃ j, φ (H j) ≠ 0 := by
    by_contra! hφ
    obtain ⟨a, χ, hpoint⟩ := algebra_point_eq_twisted_eval E φ
    have hj (j : Fin n) : iteratedDeriv j.val (twistOfPresentation P Q χ) a = 0 := by
      rw [← eval_twist_formalSolution, ← eval_iterate_differentiate, iterate_differentiate_twist]
      exact (hpoint (H j)).symm.trans (hφ j)
    have ha : AnalyticAt ℂ (twistOfPresentation P Q χ) a := by
      rw [← eval_twist_formalSolution]
      exact analyticAt_eval E _ a
    have hzero : twistOfPresentation P Q χ a = 0 := by
      simpa using hj ⟨0, hn⟩
    have ho : (n : ℕ∞) ≤ analyticOrderAt (twistOfPresentation P Q χ) a :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).2 (fun j hjn => hj ⟨j,hjn⟩)
    exact (not_lt_of_ge ho) (h χ a hzero)
  obtain ⟨U, hU⟩ := exists_bezout_of_no_common_algebra_points b H hp
  let V (j : Fin n) := -((D^[n]) F) * U j
  refine ⟨fun j => eval E (V j), fun j =>
    exponentialPolynomial_eval E Subtype.val_injective hnorm _, ?_⟩
  rw [← eval_formalSolution]
  apply (solvesOrder_eval_iff E Subtype.val_injective hnorm F V).mpr
  change (D^[n]) F + ∑ j : Fin n, V j * H j = 0
  calc
    _ = (D^[n]) F + -((D^[n]) F) * ∑ j, U j * H j := by
      rw [Finset.mul_sum]
      simp only [V, mul_assoc]
    _ = 0 := by rw [hU, mul_one, add_neg_cancel]

end HITW.PrescribedOrder

namespace HITW

/-- The prescribed-order criterion in the current A4 manuscript. -/
theorem proposition_5_1 : Proposition5_1 := by
  intro n m P Q hn hnorm hf
  constructor
  · rintro ⟨A, hA, heq⟩ χ z _
    exact PrescribedOrder.twist_order_bound_of_equation P Q hn hnorm.2.2 hf A hA heq χ z
  · exact PrescribedOrder.equation_of_twist_order_bound P Q hn hnorm.2.2

end HITW
