import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An exposed edge carrying a nonconstant linear observable on a finite convex hull.
The proof uses a finite family of slopes, with no connectivity theorem. -/

open Set
open scoped BigOperators

namespace HITW.EdgeChoice

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private theorem exists_separating_functional (U : Finset V) :
    ∃ A : V →ₗ[ℝ] ℝ, Set.InjOn A (↑U : Set V) := by
  let I := {p : (↑U : Set V) × (↑U : Set V) // p.1 ≠ p.2}
  let d (p : I) : V := (p.val.1 : V) - (p.val.2 : V)
  have hd (p : I) : d p ≠ 0 := by
    intro h
    exact p.property (Subtype.ext (sub_eq_zero.mp h))
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  obtain ⟨A, hA⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℝ) d hd
  refine ⟨A, ?_⟩
  intro x hx y hy hxy
  by_contra hne
  have h := hA (⟨(⟨x, hx⟩, ⟨y, hy⟩), fun h => hne (congrArg Subtype.val h)⟩ : I)
  exact h (by simp [d, hxy])

private noncomputable def slopeVector (L : V →ₗ[ℝ] ℝ) (p x : V) : V :=
  (L x - L p)⁻¹ • (x - p)

/-- If a real linear functional varies on a finite point set, some exposed
edge has different values at its endpoints. The witness exposes exactly
the points of the finite set on the indicated segment. -/
theorem exists_exposed_edge (S : Finset V) (L : V →ₗ[ℝ] ℝ)
    (hL : ∃ x ∈ S, ∃ y ∈ S, L x ≠ L y) :
    ∃ p ∈ S, ∃ q ∈ S, L p < L q ∧ ∃ a : V →ₗ[ℝ] ℝ,
      (∀ x ∈ S, a p ≤ a x) ∧
      (∀ x ∈ S, a x = a p ↔ x ∈ segment ℝ p q) := by
  classical
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy⟩ := hL
  let U := S ∪ (S.product S).image (fun px => slopeVector L px.1 px.2)
  obtain ⟨A, hA⟩ := exists_separating_functional U
  have hU (x : V) (hx : x ∈ S) : x ∈ U := Finset.mem_union_left _ hx
  have hU' (p x : V) (hp : p ∈ S) (hx : x ∈ S) : slopeVector L p x ∈ U :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(p, x), Finset.mem_product.mpr ⟨hp, hx⟩, rfl⟩)
  obtain ⟨p₀, hp₀, hmin₀⟩ := S.exists_min_image L ⟨x₀, hx₀⟩
  let S₀ := S.filter (fun x => L x = L p₀)
  have hp₀' : p₀ ∈ S₀ := Finset.mem_filter.mpr ⟨hp₀, rfl⟩
  obtain ⟨p, hp', hminA⟩ := S₀.exists_min_image A ⟨p₀, hp₀'⟩
  obtain ⟨hp, hpL⟩ := Finset.mem_filter.mp hp'
  have hminL (x : V) (hx : x ∈ S) : L p ≤ L x := by
    rw [hpL]
    exact hmin₀ x hx
  let T := S.filter (fun x => L p < L x)
  have hT : T.Nonempty := by
    by_contra h
    have hz (x : V) (hx : x ∈ S) : L x = L p :=
      ((hminL x hx).eq_or_lt.resolve_right fun hlt => h ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩⟩).symm
    exact hxy ((hz x₀ hx₀).trans (hz y₀ hy₀).symm)
  let σ (x : V) := A (slopeVector L p x)
  obtain ⟨r, hr, hrmin⟩ := T.exists_min_image σ hT
  let W := T.filter (fun x => σ x = σ r)
  have hrW : r ∈ W := Finset.mem_filter.mpr ⟨hr, rfl⟩
  obtain ⟨q, hqW, hqmax⟩ := W.exists_max_image L ⟨r, hrW⟩
  obtain ⟨hqT, hqσ⟩ := Finset.mem_filter.mp hqW
  obtain ⟨hq, hLq⟩ := Finset.mem_filter.mp hqT
  let a := A - σ r • L
  have hslope (x : V) (hx : L p < L x) :
      a x - a p = (L x - L p) * (σ x - σ r) := by
    dsimp [a, σ, slopeVector]
    simp only [map_smul, smul_eq_mul, map_sub]
    field_simp [sub_ne_zero.mpr (ne_of_gt hx)]
    ring
  have ha_q : a q = a p := by
    apply sub_eq_zero.mp
    rw [hslope q hLq, hqσ, sub_self, mul_zero]
  have ha_min (x : V) (hx : x ∈ S) : a p ≤ a x := by
    rcases (hminL x hx).eq_or_lt with heq | hlt
    · have hx' : x ∈ S₀ := Finset.mem_filter.mpr ⟨hx, heq.symm.trans hpL⟩
      simpa only [a, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, heq] using
        (sub_le_sub_right (hminA x hx') (σ r * L x))
    · apply sub_nonneg.mp
      rw [hslope x hlt]
      exact mul_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr (hrmin x (Finset.mem_filter.mpr ⟨hx, hlt⟩)))
  refine ⟨p, hp, q, hq, hLq, a, ha_min, ?_⟩
  intro x hx
  constructor
  · intro hax
    rcases (hminL x hx).eq_or_lt with heq | hlt
    · have hEq : A x = A p := by
        simpa only [a, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, heq,
          sub_left_inj] using hax
      have hxp := hA (hU x hx) (hU p hp) hEq
      rw [hxp]
      exact left_mem_segment ℝ p q
    · have hσα : σ x = σ r := by
        have hzero : (L x - L p) * (σ x - σ r) = 0 := (hslope x hlt).symm.trans (sub_eq_zero.mpr hax)
        exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (ne_of_gt hlt)))
      have hxW : x ∈ W := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx, hlt⟩, hσα⟩
      have hvec : slopeVector L p x = slopeVector L p q :=
        hA (hU' p x hp hx) (hU' p q hp hq) (hσα.trans hqσ.symm)
      let c := (L x - L p) / (L q - L p)
      have hc : c ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hlt.le) (sub_nonneg.mpr hLq.le),
         (div_le_one (sub_pos.mpr hLq)).mpr (sub_le_sub_right (hqmax x hxW) _)⟩
      have hline : x - p = c • (q - p) := by
        have h' := congrArg (fun v : V => (L x - L p) • v) hvec
        dsimp [slopeVector] at h'
        simp only [smul_smul, mul_inv_cancel₀ (sub_ne_zero.mpr (ne_of_gt hlt)), one_smul] at h'
        simpa [c, div_eq_mul_inv] using h'
      have hxp : x = (1 - c) • p + c • q := by
        calc
          x = (x - p) + p := (sub_add_cancel x p).symm
          _ = c • (q - p) + p := by rw [hline]
          _ = _ := by module
      exact ⟨1-c, c, sub_nonneg.mpr hc.2, hc.1, by ring, hxp.symm⟩
  · rintro ⟨s, t, hs, ht, hst, rfl⟩
    simp only [map_add, map_smul, smul_eq_mul, ha_q, ← add_mul, hst, one_mul]

/-- For any supporting functional of the finite set, the face of its convex
hull is the convex hull of the points attaining equality. -/
theorem convexHull_minimum_face (S : Finset V) (a : V →ₗ[ℝ] ℝ) (m : ℝ)
    (hmin : ∀ x ∈ S, m ≤ a x) :
    convexHull ℝ (↑S : Set V) ∩ {x | a x = m} =
      convexHull ℝ (↑(S.filter (fun x => a x = m)) : Set V) := by
  classical
  ext x
  constructor
  · rintro ⟨hx, hax⟩
    change a x = m at hax
    obtain ⟨w, hw, hw1, hwx⟩ := Finset.mem_convexHull'.mp hx
    have hz : (∑ y ∈ S, w y * (a y - m)) = 0 := by
      have hp := congrArg a hwx
      simp only [map_sum, map_smul, smul_eq_mul] at hp
      simp_rw [mul_sub, Finset.sum_sub_distrib, hp, ← Finset.sum_mul, hw1, one_mul, hax, sub_self]
    have hw0 : ∀ y ∈ S, w y * (a y - m) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun y hy => mul_nonneg (hw y hy) (sub_nonneg.mpr (hmin y hy))).mp hz
    have hvanish (y : V) (hy : y ∈ S) (hy' : a y ≠ m) : w y = 0 :=
      (mul_eq_zero.mp (hw0 y hy)).resolve_right (sub_ne_zero.mpr hy')
    apply Finset.mem_convexHull'.mpr
    refine ⟨w, fun y hy => hw y (Finset.mem_filter.mp hy).1, ?_, ?_⟩
    · rw [Finset.sum_filter, ← hw1]
      exact Finset.sum_congr rfl (fun y hy => by
        split_ifs with he <;> simp [hvanish y hy, he])
    · rw [Finset.sum_filter, ← hwx]
      exact Finset.sum_congr rfl (fun y hy => by
        split_ifs with he <;> simp [hvanish y hy, he])
  · intro hx
    refine ⟨convexHull_mono (by intro y hy; exact (Finset.mem_filter.mp hy).1) hx, ?_⟩
    change a x = m
    obtain ⟨w, hw, hw1, rfl⟩ := Finset.mem_convexHull'.mp hx
    simp only [map_sum, map_smul, smul_eq_mul]
    rw [Finset.sum_congr rfl (fun y hy => congrArg (w y * ·) (Finset.mem_filter.mp hy).2),
      ← Finset.sum_mul, hw1, one_mul]

/-- A linear lower bound valid at every point of the finite set holds on its convex hull. -/
theorem support_le_convexHull (S : Finset V) (a : V →ₗ[ℝ] ℝ) (m : ℝ)
    (hmin : ∀ x ∈ S, m ≤ a x) : ∀ x ∈ convexHull ℝ (↑S : Set V), m ≤ a x := by
  intro x hx
  exact convexHull_min (fun y hy => hmin y hy) ((convex_Ici (𝕜 := ℝ) m).linear_preimage a) hx

/-- The selected segment is exactly the minimizing face of the Newton polytope. -/
theorem exposes_segment (S : Finset V) (a : V →ₗ[ℝ] ℝ) {p q : V}
    (hp : p ∈ S) (hq : q ∈ S) (hmin : ∀ x ∈ S, a p ≤ a x)
    (hface : ∀ x ∈ S, a x = a p ↔ x ∈ segment ℝ p q) :
    convexHull ℝ (↑S : Set V) ∩ {x | a x = a p} = segment ℝ p q := by
  classical
  rw [convexHull_minimum_face S a (a p) hmin]
  apply Set.Subset.antisymm
  · apply convexHull_min _ (convex_segment p q)
    intro x hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hx
    exact (hface x h₁).mp h₂
  · exact segment_subset_convexHull
      (Finset.mem_filter.mpr ⟨hp, rfl⟩)
      (Finset.mem_filter.mpr ⟨hq, (hface q hq).mpr (right_mem_segment ℝ p q)⟩)

end HITW.EdgeChoice
