import Verified.Evaluation
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The weak Nullstellensatz in the polynomial-coefficient group algebra. -/

open Set Polynomial
open HITW.Evaluation

namespace HITW

private theorem formal_finiteType {G ι : Type*} [AddCommGroup G] [Finite ι]
    (b : Module.Basis ι ℤ G) : Algebra.FiniteType ℂ (Formal G) := by
  classical
  let := Fintype.ofFinite ι
  let gen : ι ⊕ ι → Formal G := Sum.elim
    (fun i => AddMonoidAlgebra.single (b i) 1)
    (fun i => AddMonoidAlgebra.single (-b i) 1)
  let L := Algebra.adjoin (Polynomial ℂ) (range gen)
  have hpos (i : ι) : AddMonoidAlgebra.single (b i) 1 ∈ L :=
    Algebra.subset_adjoin ⟨Sum.inl i, rfl⟩
  have hneg (i : ι) : AddMonoidAlgebra.single (-b i) 1 ∈ L :=
    Algebra.subset_adjoin ⟨Sum.inr i, rfl⟩
  have hzero : (AddMonoidAlgebra.single (0 : G) 1 : Formal G) ∈ L := L.one_mem
  have hadd {x y : G} (hx : (AddMonoidAlgebra.single x 1 : Formal G) ∈ L)
      (hy : (AddMonoidAlgebra.single y 1 : Formal G) ∈ L) :
      (AddMonoidAlgebra.single (x + y) 1 : Formal G) ∈ L := by
    simpa only [AddMonoidAlgebra.single_mul_single, mul_one] using L.mul_mem hx hy
  have hsmul (i : ι) (m : ℤ) : (AddMonoidAlgebra.single (m • b i) 1 : Formal G) ∈ L := by
    induction m using Int.induction_on with
    | zero => simpa only [zero_smul] using hzero
    | succ m ih => simpa only [add_zsmul, one_zsmul] using hadd ih (hpos i)
    | pred m ih =>
      simpa only [sub_zsmul, sub_eq_add_neg, add_zsmul, neg_zsmul, one_zsmul] using
        hadd ih (hneg i)
  have hsingle (g : G) : (AddMonoidAlgebra.single g 1 : Formal G) ∈ L := by
    have hs (s : Finset ι) :
        (AddMonoidAlgebra.single (∑ i ∈ s, b.repr g i • b i) 1 : Formal G) ∈ L := by
      induction s using Finset.induction_on with
      | empty => simpa only [Finset.sum_empty] using hzero
      | insert i s hi ih => simpa only [Finset.sum_insert hi] using hadd (hsmul i _) ih
    simpa only [b.sum_repr g] using hs Finset.univ
  have hall (p : Formal G) : p ∈ L := by
    rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum]
    apply L.sum_mem
    intro g _
    have hp : (AddMonoidAlgebra.single (0 : G) (p.coeff g) : Formal G) ∈ L :=
      L.algebraMap_mem _
    simpa only [AddMonoidAlgebra.single_mul_single, zero_add, mul_one] using
      L.mul_mem hp (hsingle g)
  apply Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℂ (Polynomial ℂ))
  refine ⟨⟨(finite_range gen).toFinset, ?_⟩⟩
  rw [Set.Finite.coe_toFinset]
  exact eq_top_iff.mpr fun p _ => hall p

/-- A family of polynomial-coefficient Laurent sums with no common complex
algebra point generates the unit ideal. -/
theorem exists_bezout_of_no_common_algebra_points {G ι : Type*} [AddCommGroup G] [Finite ι]
    (b : Module.Basis ι ℤ G) {n : ℕ} (H : Fin n → Formal G)
    (h : ∀ φ : Formal G →ₐ[ℂ] ℂ, ∃ j, φ (H j) ≠ 0) :
    ∃ U : Fin n → Formal G, ∑ j, U j * H j = 1 := by
  classical
  let := formal_finiteType b
  let I := Ideal.span (range H)
  apply Ideal.mem_span_range_iff_exists_fun.mp
  by_contra h1
  have hI : I ≠ ⊤ := by
    intro he
    apply h1
    change 1 ∈ I
    rw [he]
    simp
  obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hI
  let := Ideal.Quotient.field M
  let := finite_of_finite_type_of_isJacobsonRing ℂ (Formal G ⧸ M)
  let e : ℂ ≃ₐ[ℂ] (Formal G ⧸ M) :=
    AlgEquiv.ofBijective (Algebra.ofId ℂ _) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let φ : Formal G →ₐ[ℂ] ℂ := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ M)
  obtain ⟨j, hj⟩ := h φ
  have hjM : H j ∈ M := hIM (Ideal.subset_span (mem_range_self j))
  apply hj
  change e.symm (Ideal.Quotient.mk M (H j)) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hjM, map_zero]

end HITW
