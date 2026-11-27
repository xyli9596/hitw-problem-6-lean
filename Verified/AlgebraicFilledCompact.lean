import Verified.AlgebraicEnds
import Verified.PunctureCompactCore
import Verified.RegularCoverCompact

/-! Compactness of the normalization obtained by filling the algebraic ends. -/

open Filter Topology Metric Set Polynomial
open HITW.Section3

namespace HITW.RegularAlgebraicCover

/-- The algebraic ends fill in to a compact space. The bounded core of the
base stays away from every finite exceptional value. -/
theorem AlgebraicEnds.compactSpace_filling {P : Polynomial (Polynomial ℂ)}
    {H : Polynomial (RatFunc ℂ)} {S : Finset ℂ} (d : AlgebraicEnds P H S)
    (hcover : ∀ z ∉ S, IsEvenlyCovered (fun p : rootSpace H S => p.val.2)
      z (Fin H.natDegree)) :
    CompactSpace (TauCeti.PunctureFilling d.punctureChart) := by
  classical
  let := d.finite
  let r : ℝ := 1 / 2
  have hr : 0 < r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  let width (i : d.Index) := (d.center i).elim d.outerRadius d.radius
  have hw (i : d.Index) : 0 < width i := by
    cases hi : d.center i with
    | none => simpa [width, hi] using d.outerRadius_pos
    | some a => simpa [width, hi] using d.radius_pos a
  obtain ⟨δ₁, hδ₁, hδwidth⟩ :=
    HITW.PunctureCompactCore.exists_uniform_power_shrink width d.N hw hr
  obtain ⟨δ₂, hδ₂, hδradius⟩ := HITW.PunctureCompactCore.exists_uniform_power_shrink
    d.radius (fun _ => 0) d.radius_pos hr
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hlewidth (i : d.Index) : δ ≤ width i * r ^ d.N i :=
    (min_le_left ..).trans (hδwidth i)
  have hlerad (a : (↑S : Set ℂ)) : δ ≤ d.radius a :=
    (min_le_right ..).trans (by simpa using hδradius a)
  obtain ⟨M, hM⟩ := Finite.bddAbove_range (fun i : d.Index => d.outerRadius / r ^ d.N i)
  let B := max M d.outerRadius
  have hB₁ : d.outerRadius ≤ B := le_max_right ..
  have hB₂ (i : d.Index) : d.outerRadius / r ^ d.N i ≤ B :=
    (hM (mem_range_self i)).trans (le_max_left ..)
  let K : Set ℂ := closedBall 0 B \ ⋃ a : (↑S : Set ℂ), ball (a : ℂ) δ
  let π := fun e : rootSpace H S => e.val.2
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).diff (isOpen_iUnion fun _ => isOpen_ball)
  have hKreg (a : ℂ) (ha : a ∈ K) : a ∉ S := by
    intro hs
    exact ha.2 (mem_iUnion.mpr ⟨⟨a, hs⟩, mem_ball_self hδ⟩)
  have hK' : IsCompact (π ⁻¹' K) :=
    HITW.RegularCoverCompact.isCompact_preimage hK (fun z hz => hcover z (hKreg z hz))
  have hget (a : Option (↑S : Set ℂ)) (e : rootSpace H S)
      (he : π e ∈ endRegion d.radius d.outerRadius a) :
      ∃ i : d.Index, d.center i = a ∧ ∃ s : puncturedUnitDisc, d.G i s = e := by
    have hh : e ∈ ⋃ i : {i // d.center i = a}, range (d.G i.1) := (d.cover a).symm ▸ he
    obtain ⟨i, s, hs⟩ := mem_iUnion.mp hh
    exact ⟨i.1, i.2, s, hs⟩
  refine HITW.PunctureCompactCore.compactSpace_of_preimage_core d.punctureChart π K
    hr₁ (fun i => (d.embedding i).isOpenMap) hK' ?_
  intro e he
  by_cases hb : π e ∈ closedBall 0 B
  · have hsmall : π e ∈ ⋃ a : (↑S : Set ℂ), ball (a : ℂ) δ :=
      not_not.mp (fun h => he ⟨hb,h⟩)
    obtain ⟨a, ha⟩ := mem_iUnion.mp hsmall
    have hneq : π e ≠ (a : ℂ) := by
      intro heq
      apply e.property.1
      change π e ∈ S
      rw [heq]
      exact a.2
    have href : π e ∈ endRegion d.radius d.outerRadius (some a) :=
      ⟨ball_subset_ball (hlerad a) ha, hneq⟩
    obtain ⟨i, hi, s, rfl⟩ := hget (some a) e href
    have hn : dist (π (d.G i s)) (a : ℂ) = d.radius a * ‖(s : ℂ)‖ ^ d.N i := by
      rw [dist_eq_norm, show π (d.G i s) = d.z i s from congrArg Prod.snd (d.coordinates i s),
        d.formula, hi]
      simp [norm_pow, abs_of_pos (d.radius_pos a)]
    have hs : ‖(s : ℂ)‖ < r := by
      have hd : δ ≤ d.radius a * r ^ d.N i := by simpa [width, hi] using hlewidth i
      exact HITW.PunctureCompactCore.norm_lt_of_power_disk (d.radius_pos a).le hr.le hd
        (hn ▸ (mem_ball.mp ha))
    exact ⟨i, s, hs, rfl⟩
  · have hB : B < ‖π e‖ := lt_of_not_ge fun h => hb (mem_closedBall_zero_iff.mpr h)
    have href : π e ∈ endRegion d.radius d.outerRadius none := hB₁.trans_lt hB
    obtain ⟨i, hi, s, rfl⟩ := hget none e href
    have hn : ‖π (d.G i s)‖ = d.outerRadius / ‖(s : ℂ)‖ ^ d.N i := by
      rw [show π (d.G i s) = d.z i s from congrArg Prod.snd (d.coordinates i s), d.formula, hi]
      simp [norm_pow, abs_of_pos d.outerRadius_pos]
    have hs : ‖(s : ℂ)‖ < r := by
      by_contra! hnge
      have hh := div_le_div_of_nonneg_left d.outerRadius_pos.le (pow_pos hr (d.N i))
        (pow_le_pow_left₀ hr.le hnge (d.N i))
      exact (not_lt_of_ge ((hn.le.trans hh).trans (hB₂ i))) hB
    exact ⟨i, s, hs, rfl⟩

end HITW.RegularAlgebraicCover
