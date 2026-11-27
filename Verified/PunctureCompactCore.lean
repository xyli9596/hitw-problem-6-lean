import Verified.TauCeti.PunctureFilling

/-! Compactness for fillings with a compact regular core. -/

open Set Metric Topology
namespace HITW.PunctureCompactCore

local notation "𝔻*" => Set.Elem (ball (0 : ℂ) 1 \ {0})

/-- A single positive base shrink can be chosen for finitely many filling
charts, even when each has a different radius and ramification exponent. -/
theorem exists_uniform_power_shrink {ι : Type*} [Finite ι] (R : ι → ℝ)
    (m : ι → ℕ) (hR : ∀ i, 0 < R i) {r : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ i, δ ≤ R i * r ^ m i := by
  classical
  let := Fintype.ofFinite ι
  let S := insert (1 : ℝ) (Finset.univ.image fun i => R i * r ^ m i)
  have hs : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  have hsPos (x : ℝ) (hx : x ∈ S) : 0 < x := by
    rcases Finset.mem_insert.mp hx with h | h
    · simp [h]
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact mul_pos (hR i) (pow_pos hr _)
  exact ⟨S.min' hs, hsPos _ (S.min'_mem hs), fun i =>
    S.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

/-- Once the base radius is shrunk below `R r^m`, any point in its
preimage under the power chart lies in the source disk of radius `r`. -/
theorem norm_lt_of_power_disk {z : ℂ} {R r δ : ℝ} {m : ℕ}
    (hR : 0 ≤ R) (hr : 0 ≤ r) (hδ : δ ≤ R * r ^ m)
    (hz : R * ‖z‖ ^ m < δ) : ‖z‖ < r := by
  by_contra! h
  exact (not_lt_of_ge (hδ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr h _) hR))) hz

/-- The complement of the small puncture charts is compact whenever it lies
in the inverse image of a compact regular core and that inverse image is
compact. Equality with the core is unnecessary. -/
theorem compactSpace_of_preimage_core {E X ι : Type*} [TopologicalSpace E]
    [Finite ι] (φ : ι → 𝔻* → E) (π : E → X) (K : Set X)
    {r : ℝ} (hr : r < 1) (hφ : ∀ i, IsOpenMap (φ i))
    (hK : IsCompact (π ⁻¹' K))
    (hcover : ∀ e, π e ∉ K → ∃ (i : ι) (w : 𝔻*), ‖(w : ℂ)‖ < r ∧ φ i w = e) :
    CompactSpace (TauCeti.PunctureFilling φ) := by
  apply TauCeti.PunctureFilling.compactSpace hr
  have ho : IsOpen (⋃ i, φ i '' {w : 𝔻* | ‖(w : ℂ)‖ < r}) :=
    isOpen_iUnion fun i => hφ i _ (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const)
  refine hK.of_isClosed_subset ho.isClosed_compl ?_
  intro e he
  by_contra hNot
  obtain ⟨i,w,hw,rfl⟩ := hcover e hNot
  exact he (mem_iUnion.mpr ⟨i, w, hw, rfl⟩)

end HITW.PunctureCompactCore
