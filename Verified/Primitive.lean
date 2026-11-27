import Mathlib.Analysis.Convex.Segment
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic

/-! Primitive directions and integer points on an edge of the exponent lattice. -/

namespace HITW.Primitive

open scoped BigOperators

variable {ι : Type*} [Fintype ι]

/-- The integer linear functional with coefficient vector `c`. -/
def intDot (c : ι → ℤ) : (ι → ℤ) →ₗ[ℤ] ℤ where
  toFun x := ∑ i, c i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring

@[simp] theorem intDot_apply (c x : ι → ℤ) : intDot c x = ∑ i, c i * x i := rfl

/-- Divide the nonzero lattice vector by the positive generator of its
coordinate ideal. A Bézout combination of the new coordinates is one. -/
theorem exists_primitive_direction_coeffs (v : ι → ℤ) (hv : v ≠ 0) :
    ∃ (l : ℕ) (u c : ι → ℤ), 0 < l ∧ v = l • u ∧ intDot c u = 1 := by
  classical
  let I : Ideal ℤ := Ideal.span (Set.range v)
  let g : ℤ := Submodule.IsPrincipal.generator I
  have hd (i : ι) : g ∣ v i :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (Ideal.subset_span ⟨i, rfl⟩)
  have hg : g ≠ 0 := by
    intro h
    apply hv
    funext i
    have hi := hd i
    simpa [h] using hi
  let l := g.natAbs
  have hl : 0 < l := Int.natAbs_pos.mpr hg
  have hl0 : (l : ℤ) ≠ 0 := by exact_mod_cast hl.ne'
  have hld (i : ι) : (l : ℤ) ∣ v i := Int.natAbs_dvd.mpr (hd i)
  choose u hu using hld
  have hlI : (l : ℤ) ∈ I :=
    (Submodule.IsPrincipal.mem_iff_generator_dvd I).mpr (Int.dvd_natAbs.mpr dvd_rfl)
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hlI
  refine ⟨l, u, c, hl, ?_, ?_⟩
  · funext i
    simpa only [Pi.smul_apply, nsmul_eq_mul, Nat.cast_ofNat] using hu i
  · apply mul_left_cancel₀ hl0
    change (l : ℤ) * (∑ i, c i * u i) = (l : ℤ) * 1
    calc
      (l : ℤ) * (∑ i, c i * u i) = ∑ i, c i * v i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hu i]; ring
      _ = (l : ℤ) * 1 := by simpa only [mul_one] using hc

/-- A nonzero lattice vector is a positive multiple of a primitive vector.
Primitivity is witnessed by an integer linear functional taking value one. -/
theorem exists_primitive_direction (v : ι → ℤ) (hv : v ≠ 0) :
    ∃ (l : ℕ) (u : ι → ℤ) (b : (ι → ℤ) →ₗ[ℤ] ℤ), 0 < l ∧ v = l • u ∧ b u = 1 := by
  obtain ⟨l, u, c, hl, hvu, hcu⟩ := exists_primitive_direction_coeffs v hv
  exact ⟨l, u, intDot c, hl, hvu, hcu⟩

/-- Integer points on the segment from `p` to `q = p + l • u` occur at
integer steps along the primitive vector `u`. The functional records the step. -/
theorem lattice_point_on_segment_coeffs (p q u c x : ι → ℤ) (l : ℕ) (hq : q - p = l • u)
    (hu : intDot c u = 1)
    (hx : (fun i => (x i : ℝ)) ∈ segment ℝ (fun i => (p i : ℝ)) (fun i => (q i : ℝ))) :
    ∃ j : ℕ, j ≤ l ∧ x = p + j • u ∧ intDot c x = intDot c p + (j : ℤ) := by
  rw [segment_eq_image'] at hx
  obtain ⟨θ, ⟨hθ₀, hθ₁⟩, hx⟩ := hx
  let s : ℝ := θ * (l : ℝ)
  have hs₀ : 0 ≤ s := mul_nonneg hθ₀ (Nat.cast_nonneg l)
  have hs₁ : s ≤ l := by
    calc
      s ≤ 1 * (l : ℝ) := mul_le_mul_of_nonneg_right hθ₁ (Nat.cast_nonneg l)
      _ = l := one_mul _
  have hq' (i : ι) : (q i : ℝ) - (p i : ℝ) = (l : ℝ) * (u i : ℝ) := by
    have h := congrFun hq i
    simp only [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul] at h
    exact_mod_cast h
  have hx' (i : ι) : (x i : ℝ) - (p i : ℝ) = s * (u i : ℝ) := by
    have h := congrFun hx i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at h
    rw [hq' i] at h
    rw [← h]
    dsimp [s]
    ring
  let k : ℤ := intDot c x - intDot c p
  have hk : (k : ℝ) = s := by
    have huc : (∑ i, (c i : ℝ) * (u i : ℝ)) = 1 := by exact_mod_cast hu
    change ((intDot c x - intDot c p : ℤ) : ℝ) = s
    push_cast
    simp only [intDot_apply, Int.cast_sum, Int.cast_mul]
    rw [← Finset.sum_sub_distrib]
    calc
      ∑ i, ((c i : ℝ) * (x i : ℝ) - (c i : ℝ) * (p i : ℝ)) =
          s * ∑ i, (c i : ℝ) * (u i : ℝ) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← mul_sub, hx' i]; ring
      _ = s := by rw [huc, mul_one]
  have hk₀ : 0 ≤ k := by exact_mod_cast (hk ▸ hs₀ : (0 : ℝ) ≤ (k : ℝ))
  let j := k.toNat
  have hj : (j : ℤ) = k := Int.toNat_of_nonneg hk₀
  have hj' : (j : ℝ) = s := by
    rw [← hk]
    exact_mod_cast hj
  refine ⟨j, ?_, ?_, ?_⟩
  · exact_mod_cast (hj' ▸ hs₁ : (j : ℝ) ≤ (l : ℝ))
  · funext i
    have h := hx' i
    rw [← hj'] at h
    have h' : x i - p i = (j : ℤ) * u i := by exact_mod_cast h
    simp only [Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    omega
  · rw [hj]
    dsimp [k]
    omega

/-- Any integer linear functional on a finite lattice is an integer dot product. -/
theorem exists_intDot_eq (b : (ι → ℤ) →ₗ[ℤ] ℤ) : ∃ c : ι → ℤ, intDot c = b := by
  classical
  refine ⟨fun i => b (Pi.single i 1), LinearMap.ext fun x => ?_⟩
  symm
  calc
    b x = b (∑ i, Pi.single i (x i)) := congrArg b (LinearMap.sum_single_apply (fun _ : ι => ℤ) x).symm
    _ = ∑ i, b (Pi.single i (x i)) := map_sum b _ _
    _ = intDot (fun i => b (Pi.single i 1)) x := by
      rw [intDot_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hs : (Pi.single i (x i) : ι → ℤ) = x i • Pi.single i 1 := by
        simp only [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [hs, LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Lattice step characterization using any integer linear functional that
witnesses primitivity. -/
theorem lattice_point_on_segment (p q u x : ι → ℤ) (l : ℕ)
    (b : (ι → ℤ) →ₗ[ℤ] ℤ) (hq : q - p = l • u) (hu : b u = 1)
    (hx : (fun i => (x i : ℝ)) ∈ segment ℝ (fun i => (p i : ℝ)) (fun i => (q i : ℝ))) :
    ∃ j : ℕ, j ≤ l ∧ x = p + j • u ∧ b x = b p + (j : ℤ) := by
  obtain ⟨c, hc⟩ := exists_intDot_eq b
  rw [← hc] at hu ⊢
  exact lattice_point_on_segment_coeffs p q u c x l hq hu hx

end HITW.Primitive
