import Verified.Coordinates
import Verified.EdgeChoice
import Verified.IntegralSupport
import Verified.Primitive

/-! Pass from a high polynomial coefficient to a Newton edge and integer weights. -/

namespace HITW.NewtonEdge

open Polynomial
open scoped BigOperators
noncomputable section

variable {G ι : Type*} [AddCommGroup G] [Fintype ι] {m : ℕ}

/-- Embed the integer coordinate vector into the real space of the Newton polytope. -/
def realPoint (p : ι → ℤ) : ι → ℝ := fun j => p j

/-- Witnesses for the exposed Newton edge and its lattice parametrization. -/
structure Data (B : Module.Basis ι ℤ G) (E : G →+ Polynomial ℂ) (Q : Fin m → G) where
  start : Fin m
  finish : Fin m
  u : G
  length : ℕ
  a : G →+ ℤ
  b : G →+ ℤ
  normal : (ι → ℝ) →ₗ[ℝ] ℝ
  positive_length : 0 < length
  direction_degree : 2 ≤ (E u).natDegree
  endpoint_degree : 2 ≤ (E (Q finish) - E (Q start)).natDegree
  endpoint : Q finish = Q start + length • u
  primitive : b u = 1
  annihilates : a u = 0
  minimum : ∀ i, a (Q start) ≤ a (Q i)
  face : let x := fun i => realPoint (B.equivFun (Q i))
         convexHull ℝ (Set.range x) ∩ {v | normal v = normal (x start)} =
           segment ℝ (x start) (x finish)
  normal_lattice : ∀ γ, normal (realPoint (B.equivFun γ)) = (a γ : ℝ)
  real_minimum : let x := fun i => realPoint (B.equivFun (Q i))
                 ∀ v ∈ convexHull ℝ (Set.range x), normal (x start) ≤ normal v
  on_segment : ∀ i, a (Q i) = a (Q start) ↔
    realPoint (B.equivFun (Q i)) ∈
      segment ℝ (realPoint (B.equivFun (Q start))) (realPoint (B.equivFun (Q finish)))
  lattice_steps : ∀ i, a (Q i) = a (Q start) →
    ∃ j : ℕ, j ≤ length ∧ Q i = Q start + j • u ∧ b (Q i) = b (Q start) + j

/-- If a pair of exponents differs in degree at least two, an actual exposed edge
of the Newton polytope has a primitive direction of degree at least two. -/
theorem exists_newton_edge (B : Module.Basis ι ℤ G) (E : G →+ Polynomial ℂ) (Q : Fin m → G)
    (hhigh : ∃ i j, 2 ≤ (E (Q i) - E (Q j)).natDegree) : Nonempty (Data B E Q) := by
  classical
  let p := fun i => B.equivFun (Q i)
  let x := fun i => realPoint (p i)
  let S := Finset.univ.image x
  have hx (i) : x i ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨i, j, hij⟩ := hhigh
  let d := (E (Q i) - E (Q j)).natDegree
  have hd : 2 ≤ d := hij
  have hn : E (Q i) - E (Q j) ≠ 0 := by
    intro hn
    rw [hn, natDegree_zero] at hij
    omega
  let C := Coordinates.coeffLinear B E d
  have hC (k : Fin m) : C (x k) = (E (Q k)).coeff d :=
    Coordinates.coeffLinear_lattice B E d (Q k)
  have hCne : C (x i) ≠ C (x j) := by
    rw [hC, hC, ← sub_ne_zero, ← coeff_sub]
    change (E (Q i) - E (Q j)).coeff (E (Q i) - E (Q j)).natDegree ≠ 0
    rw [coeff_natDegree]
    exact leadingCoeff_ne_zero.mpr hn
  have hpart : (C (x i)).re ≠ (C (x j)).re ∨ (C (x i)).im ≠ (C (x j)).im := by
    by_contra! h
    exact hCne (Complex.ext h.1 h.2)
  obtain ⟨L, hL, hdiff⟩ : ∃ L : (ι → ℝ) →ₗ[ℝ] ℝ,
      L (x i) ≠ L (x j) ∧
        (∀ i j : Fin m, L (x i) ≠ L (x j) → (E (Q i)).coeff d ≠ (E (Q j)).coeff d) := by
    rcases hpart with hr | hi
    · refine ⟨Complex.reLm.comp C, hr, ?_⟩
      intro a b hab he
      apply hab
      change (C (x a)).re = (C (x b)).re
      rw [hC, hC, he]
    · refine ⟨Complex.imLm.comp C, hi, ?_⟩
      intro a b hab he
      apply hab
      change (C (x a)).im = (C (x b)).im
      rw [hC, hC, he]
  obtain ⟨x₀, hx₀, x₁, hx₁, hLlt, c, hmin, hface⟩ :=
    EdgeChoice.exists_exposed_edge S L ⟨x i, hx i, x j, hx j, hL⟩
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx₀
  obtain ⟨i₁, _, rfl⟩ := Finset.mem_image.mp hx₁
  have hneq : p i₁ - p i₀ ≠ 0 := by
    intro h
    have he : x i₀ = x i₁ := congrArg realPoint (sub_eq_zero.mp h).symm
    exact hLlt.ne (congrArg L he)
  obtain ⟨l, v, b, hl, hv, hbu⟩ := Primitive.exists_primitive_direction (p i₁ - p i₀) hneq
  let u := B.equivFun.symm v
  have hu : B.equivFun u = v := B.equivFun.apply_symm_apply v
  have hQend : Q i₁ = Q i₀ + l • u := by
    apply B.equivFun.injective
    rw [map_add, map_nsmul, hu]
    exact eq_add_of_sub_eq' hv
  have hdegree : 2 ≤ (E u).natDegree := by
    apply hd.trans (le_natDegree_of_ne_zero (n := d) ?_)
    intro h
    apply hdiff i₀ i₁ hLlt.ne
    rw [hQend, map_add, map_nsmul, coeff_add, coeff_smul, h, smul_zero, add_zero]
  let e := segment ℝ (x i₀) (x i₁)
  have hcend : c (x i₁) = c (x i₀) :=
    (hface _ (hx _)).2 (right_mem_segment ℝ _ _)
  have hreal (s t : ι → ℤ) : realPoint (s - t) = realPoint s - realPoint t := by
    ext k
    simp [realPoint]
  have hcdir : c (realPoint v) = 0 := by
    have hzero : c (realPoint (p i₁ - p i₀)) = 0 := by
      rw [hreal, map_sub, hcend, sub_self]
    have hsv : realPoint (l • v) = (l : ℝ) • realPoint v := by
      ext k
      simp [realPoint]
    rw [hv, hsv, map_smul, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hl.ne')
  let off := (Finset.univ.filter (fun i : Fin m => x i ∉ e)).image p
  obtain ⟨a, haa, haoff⟩ := IntegralSupport.exists_integral_support_linear off (p i₀) v b hbu c hcdir (by
    intro y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    have hke : x k ∉ e := (Finset.mem_filter.mp hk).2
    have hcne : c (x k) ≠ c (x i₀) := fun he => hke ((hface _ (hx _)).1 he)
    change 0 < c (realPoint (p k - p i₀))
    rw [hreal, map_sub]
    exact sub_pos.mpr (lt_of_le_of_ne (hmin _ (hx _)) (Ne.symm hcne)))
  have hsteps (i : Fin m) (hi : x i ∈ e) :=
    Primitive.lattice_point_on_segment (p i₀) (p i₁) v (p i) l b hv hbu hi
  have hon (i : Fin m) (hi : x i ∈ e) : a (p i) = a (p i₀) := by
    obtain ⟨j, _, hj, _⟩ := hsteps i hi
    rw [hj, map_add, map_nsmul, haa, nsmul_zero, add_zero]
  have hstrict (i : Fin m) (hi : x i ∉ e) : a (p i₀) < a (p i) := by
    have h := haoff (p i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩, rfl⟩)
    rwa [map_sub, sub_pos] at h
  have hmem (i : Fin m) : a (p i) = a (p i₀) ↔ x i ∈ e := by
    refine ⟨fun h => ?_, hon i⟩
    by_contra hne
    exact (hstrict i hne).ne h.symm
  obtain ⟨aReal, hCast⟩ := IntegralSupport.exists_real_extension a
  have hReal (y : ι → ℤ) : aReal (realPoint y) = (a y : ℝ) := hCast y
  have hS : (S : Set (ι → ℝ)) = Set.range x := by simp [S]
  have hminInt (i : Fin m) : a (p i₀) ≤ a (p i) := by
    by_cases h : x i ∈ e
    · exact (hon i h).ge
    · exact (hstrict i h).le
  have hminReal : ∀ y ∈ S, aReal (x i₀) ≤ aReal y := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change aReal (realPoint (p i₀)) ≤ aReal (realPoint (p i))
    rw [hReal (p i₀), hReal (p i)]
    exact_mod_cast hminInt i
  have hfaceReal : ∀ y ∈ S, aReal y = aReal (x i₀) ↔ y ∈ e := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    change aReal (realPoint (p i)) = aReal (realPoint (p i₀)) ↔ x i ∈ e
    rw [hReal (p i), hReal (p i₀), Int.cast_inj]
    exact hmem i
  refine ⟨{
    start := i₀
    finish := i₁
    u := u
    length := l
    a := a.toAddMonoidHom.comp B.equivFun.toAddMonoidHom
    b := b.toAddMonoidHom.comp B.equivFun.toAddMonoidHom
    normal := aReal
    positive_length := hl
    direction_degree := hdegree
    endpoint_degree := hd.trans (le_natDegree_of_ne_zero (by
      rw [coeff_sub]
      exact sub_ne_zero.mpr (hdiff i₀ i₁ hLlt.ne).symm))
    endpoint := hQend
    primitive := by change b (B.equivFun u) = 1; rw [hu, hbu]
    annihilates := by change a (B.equivFun u) = 0; rw [hu, haa]
    minimum := hminInt
    face := ?_
    normal_lattice := fun γ => hReal _
    real_minimum := ?_
    on_segment := hmem
    lattice_steps := ?_ }⟩
  · have h := EdgeChoice.exposes_segment S aReal (hx i₀) (hx i₁) hminReal hfaceReal
    rwa [hS] at h
  · have h := EdgeChoice.support_le_convexHull S aReal (aReal (x i₀)) hminReal
    rwa [hS] at h
  · intro i hi
    obtain ⟨j, hj, hvj, hb⟩ := hsteps i ((hmem i).1 hi)
    refine ⟨j, hj, ?_, hb⟩
    apply B.equivFun.injective
    rw [map_add, map_nsmul, hu]
    exact hvj

end
end HITW.NewtonEdge
