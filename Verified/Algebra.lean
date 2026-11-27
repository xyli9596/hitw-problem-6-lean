import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic

noncomputable section

namespace HITW.Algebra

open scoped BigOperators

/-- The finitely generated exponent group is free abelian (Section 2.1). -/
theorem exponent_span_free (s : Finset (Polynomial ℂ)) :
    Module.Free ℤ (Submodule.span ℤ (↑s : Set (Polynomial ℂ))) := by
  letI : Module.Finite ℤ (Submodule.span ℤ (↑s : Set (Polynomial ℂ))) :=
    Module.Finite.span_of_finite ℤ s.finite_toSet
  infer_instance

/-- Values on a ℤ-basis extend uniquely to a character (Section 2.1). -/
theorem character_exists_unique {ι G U : Type*} [AddCommGroup G] [CommGroup U]
    (b : Module.Basis ι ℤ G) (w : ι → U) :
    ∃! χ : G →+ Additive U, ∀ i, χ (b i) = Additive.ofMul (w i) := by
  refine ⟨(b.constr ℤ (fun i => Additive.ofMul (w i))).toAddMonoidHom, ?_, ?_⟩
  · intro i
    exact b.constr_basis ℤ (fun i => Additive.ofMul (w i)) i
  · intro χ hχ
    apply AddMonoidHom.toIntLinearMap_injective
    apply b.ext
    intro i
    simpa using hχ i

variable {R G : Type*} [CommRing R] [AddCommGroup G]

/-- Character twist on the finite group algebra of exponents. -/
def characterMonomial (χ : Multiplicative G →* Rˣ) :
    Multiplicative G →* AddMonoidAlgebra R G where
  toFun g := AddMonoidAlgebra.single g.toAdd (χ g : R)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' x y := by
    simp [AddMonoidAlgebra.single_mul_single]

/-- Multiplying the coefficient at γ by χ(γ), before evaluation as entire functions. -/
def twist (χ : Multiplicative G →* Rˣ) :
    AddMonoidAlgebra R G →ₐ[R] AddMonoidAlgebra R G :=
  AddMonoidAlgebra.lift R (AddMonoidAlgebra R G) G (characterMonomial χ)

@[simp] theorem twist_single (χ : Multiplicative G →* Rˣ) (γ : G) (a : R) :
    twist χ (AddMonoidAlgebra.single γ a) =
      AddMonoidAlgebra.single γ (a * (χ (Multiplicative.ofAdd γ) : R)) := by
  simp [twist, characterMonomial, AddMonoidAlgebra.smul_single]

/-- The twist respects products because exponents add (Section 2.2). -/
theorem twist_mul (χ : Multiplicative G →* Rˣ) (f g : AddMonoidAlgebra R G) :
    twist χ (f * g) = twist χ f * twist χ g := map_mul (twist χ) f g

/-- Twists compose according to multiplication of characters. -/
theorem twist_comp (χ ψ : Multiplicative G →* Rˣ) (f : AddMonoidAlgebra R G) :
    twist χ (twist ψ f) = twist (χ * ψ) f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of γ => simp [AddMonoidAlgebra.of_apply, mul_comm]
  | add f g hf hg => simp [hf, hg]
  | smul a f hf => simp [hf]

/-- The trivial character acts as the identity. -/
theorem twist_one (f : AddMonoidAlgebra R G) : twist 1 f = f := by
  induction f using AddMonoidAlgebra.induction_on with
  | of γ => simp [AddMonoidAlgebra.of_apply]
  | add f g hf hg => simp [hf, hg]
  | smul a f hf => simp [hf]

/-- Twisting is invertible, so a nonzero formal exponential sum stays nonzero. -/
theorem twist_ne_zero (χ : Multiplicative G →* Rˣ) {f : AddMonoidAlgebra R G}
    (hf : f ≠ 0) : twist χ f ≠ 0 := by
  intro h
  apply hf
  have h' := congrArg (twist χ⁻¹) h
  have hc : χ⁻¹ * χ = 1 := by
    ext g
    simp
  rw [twist_comp, hc, twist_one, map_zero] at h'
  exact h'

end HITW.Algebra
