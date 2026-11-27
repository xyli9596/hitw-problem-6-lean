import Verified.Presentation
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-! Integer coordinates in the exponent group and the coefficient maps on its real span. -/

namespace HITW.Coordinates

open Polynomial
open scoped BigOperators
noncomputable section

variable {m n k : ℕ}

/-- The common exponent group is finitely generated and free. -/
theorem exponentSpan_finite_free
    (Qf : Fin m → Polynomial ℂ) (QA : Fin n → Polynomial ℂ) (QB : Fin k → Polynomial ℂ) :
    Module.Finite ℤ (Presentation.exponentSpan Qf QA QB) ∧
      Module.Free ℤ (Presentation.exponentSpan Qf QA QB) := by
  classical
  let S := (Finset.univ.image Qf ∪ Finset.univ.image QA) ∪ Finset.univ.image QB
  have hs : (↑S : Set (Polynomial ℂ)) = Set.range Qf ∪ Set.range QA ∪ Set.range QB := by
    simp [S, Set.union_assoc]
  unfold Presentation.exponentSpan
  rw [← hs]
  exact ⟨Module.Finite.span_of_finite ℤ S.finite_toSet, Algebra.exponent_span_free S⟩

/-- Choose a finite integer coordinate system for the common exponent group. -/
theorem exponentSpan_has_coordinates
    (Qf : Fin m → Polynomial ℂ) (QA : Fin n → Polynomial ℂ) (QB : Fin k → Polynomial ℂ) :
    ∃ r : ℕ, Nonempty (Presentation.exponentSpan Qf QA QB ≃ₗ[ℤ] (Fin r → ℤ)) := by
  classical
  let Γ := Presentation.exponentSpan Qf QA QB
  let : Module.Finite ℤ Γ := (exponentSpan_finite_free Qf QA QB).1
  let : Module.Free ℤ Γ := (exponentSpan_finite_free Qf QA QB).2
  let B := Module.Free.chooseBasis ℤ Γ
  let ι := Module.Free.ChooseBasisIndex ℤ Γ
  let e := Fintype.equivFin ι
  exact ⟨Fintype.card ι, ⟨(B.reindex e).equivFun⟩⟩

variable {G ι : Type*} [AddCommGroup G] [Fintype ι]

/-- The real-linear extension of a polynomial coefficient from lattice coordinates. -/
def coeffLinear (B : Module.Basis ι ℤ G) (E : G →+ Polynomial ℂ) (d : ℕ) :
    (ι → ℝ) →ₗ[ℝ] ℂ where
  toFun x := ∑ i, x i • (E (B i)).coeff d
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum, mul_smul]

/-- On the integer lattice, the real-linear extension agrees with the original
polynomial coefficient. -/
theorem coeffLinear_lattice (B : Module.Basis ι ℤ G) (E : G →+ Polynomial ℂ) (d : ℕ) (q : G) :
    coeffLinear B E d (fun i => (B.equivFun q i : ℝ)) = (E q).coeff d := by
  have h := congrArg (fun g : G => (E g).coeff d) (B.sum_equivFun q)
  simp only [map_sum, map_zsmul, finsetSum_coeff, coeff_smul] at h
  simpa [coeffLinear, Int.cast_smul_eq_zsmul] using h

end
end HITW.Coordinates
