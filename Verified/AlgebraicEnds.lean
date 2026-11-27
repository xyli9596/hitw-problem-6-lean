import Verified.FiniteAlgebraicPartition
import Verified.InfiniteAlgebraicPuncture

/-! The punctured coordinates over all exceptional base values and infinity. -/

open Filter Topology Metric Set Polynomial
open HITW.Section3

namespace HITW.RegularAlgebraicCover

/-- The finite base disk at `some a`, or the exterior disk at `none`. -/
def endRegion {S : Finset ℂ} (radius : (↑S : Set ℂ) → ℝ) (outerRadius : ℝ)
    (center : Option (↑S : Set ℂ)) : Set ℂ :=
  match center with
  | none => {z | outerRadius < ‖z‖}
  | some a => ball (a : ℂ) (radius a) \ {(a : ℂ)}

/-- The finite family of disjoint punctured disk charts in the regular root
space, indexed by their finite exceptional base values or infinity. -/
structure AlgebraicEnds (P : Polynomial (Polynomial ℂ)) (H : Polynomial (RatFunc ℂ))
    (S : Finset ℂ) where
  Index : Type
  finite : Finite Index
  N : Index → ℕ
  positive : ∀ i, 0 < N i
  G : Index → C(puncturedUnitDisc, rootSpace H S)
  embedding : ∀ i, IsOpenEmbedding (G i)
  x : Index → ℂ → ℂ
  z : Index → ℂ → ℂ
  center : Index → Option (↑S : Set ℂ)
  radius : (↑S : Set ℂ) → ℝ
  outerRadius : ℝ
  radius_pos : ∀ a, 0 < radius a
  outerRadius_pos : 0 < outerRadius
  formula : ∀ i s, z i s = match center i with
    | none => (outerRadius : ℂ) / s^(N i)
    | some a => (a : ℂ) + (radius a : ℂ) * s^(N i)
  coordinates : ∀ i (s : puncturedUnitDisc), (G i s).val = (x i s, z i s)
  x_meromorphic : ∀ i, MeromorphicAt (x i) 0
  x_analytic : ∀ i (s : puncturedUnitDisc), AnalyticAt ℂ (x i) s
  x_ne_zero : ∀ i (s : puncturedUnitDisc), x i s ≠ 0
  equation : ∀ i (s : puncturedUnitDisc), P.eval₂ (evalRingHom (z i s)) (x i s) = 0
  over_infinity : ∃ i, center i = none
  disjoint : Pairwise (fun i j => Disjoint (range (G i)) (range (G j)))
  cover : ∀ a, (⋃ i : {i // center i = a}, range (G i.1)) =
    (fun e : rootSpace H S => e.val.2) ⁻¹' endRegion radius outerRadius a

/-- The algebraic end chart with the geometric punctured disk domain. -/
noncomputable def AlgebraicEnds.punctureChart {P : Polynomial (Polynomial ℂ)} {H : Polynomial (RatFunc ℂ)}
    {S : Finset ℂ} (d : AlgebraicEnds P H S) (i : d.Index)
    (s : Set.Elem (ball (0 : ℂ) 1 \ {0})) : rootSpace H S :=
  d.G i s

private theorem exists_disjoint_end_radii (S : Finset ℂ) {R : ℝ}
    (hR : ∀ a : (↑S : Set ℂ), ‖(a : ℂ)‖ < R) :
    ∃ radius : (↑S : Set ℂ) → ℝ, (∀ a, 0 < radius a) ∧
      (∀ a : (↑S : Set ℂ), ball (a : ℂ) (radius a) \ {(a : ℂ)} ⊆ (↑S : Set ℂ)ᶜ) ∧
      (∀ a : (↑S : Set ℂ), ball (a : ℂ) (radius a) ⊆ ball 0 R) ∧
      Pairwise (fun (a b : (↑S : Set ℂ)) => Disjoint (ball (a : ℂ) (radius a)) (ball (b : ℂ) (radius b))) := by
  classical
  have hex (a : (↑S : Set ℂ)) : ∃ δ > 0,
      ball (a : ℂ) δ ⊆ ((↑(S.erase a) : Set ℂ)ᶜ ∩ ball 0 R) := by
    apply Metric.mem_nhds_iff.mp
    apply ((S.erase a).finite_toSet.isClosed.isOpen_compl.inter isOpen_ball).mem_nhds
    exact ⟨by simp, mem_ball_zero_iff.mpr (hR a)⟩
  choose δ hδ hsub using hex
  let r (a : (↑S : Set ℂ)) := δ a / 2
  have hsmall (a : (↑S : Set ℂ)) : ball (a : ℂ) (r a) ⊆ ball (a : ℂ) (δ a) :=
    ball_subset_ball (by dsimp [r]; linarith [hδ a])
  refine ⟨r, fun a => div_pos (hδ a) (by norm_num), ?_, ?_, ?_⟩
  · intro a w hw
    exact fun hs => (hsub a (hsmall a hw.1)).1 (Finset.mem_erase.mpr ⟨hw.2, hs⟩)
  · intro a w hw
    exact (hsub a (hsmall a hw)).2
  · intro a b hab
    apply Set.disjoint_left.mpr
    intro w hw₁ hw₂
    have hd : dist (a : ℂ) (b : ℂ) < r a + r b := by
      calc
        dist (a : ℂ) (b : ℂ) ≤ dist (a : ℂ) w + dist w (b : ℂ) := dist_triangle _ _ _
        _ < r a + r b := add_lt_add (by rwa [dist_comm]) hw₂
    have hsep₁ : δ a ≤ dist (a : ℂ) (b : ℂ) := by
      apply le_of_not_gt
      intro hab'
      exact (hsub a (by rwa [mem_ball, dist_comm])).1
        (Finset.mem_erase.mpr ⟨fun he => hab (Subtype.ext he.symm), b.2⟩)
    have hsep₂ : δ b ≤ dist (a : ℂ) (b : ℂ) := by
      apply le_of_not_gt
      intro hab'
      exact (hsub b hab').1
        (Finset.mem_erase.mpr ⟨fun he => hab (Subtype.ext he), a.2⟩)
    dsimp [r] at hd
    linarith

/-- The regular cover of the selected factor carries all its puncture charts
with compatible grouping and pairwise disjoint images. -/
theorem exists_algebraic_ends (P : Polynomial (Polynomial ℂ)) (H : Polynomial (RatFunc ℂ))
    (hH : H.Monic) (hi : Irreducible H) (hH₀ : H.coeff 0 ≠ 0)
    (hP : H ∣ overRationalFunction P) :
    ∃ S : Finset ℂ, Nonempty (AlgebraicEnds P H S) ∧
      (∀ z ∉ S, IsEvenlyCovered (fun p : rootSpace H S => p.val.2) z (Fin H.natDegree)) ∧
      (∀ z ∉ S, (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
        (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
        (fiber z H).coeff 0 ≠ 0 ∧ fiber z H ∣ P.map (evalRingHom z)) := by
  classical
  obtain ⟨S, _, hcover, hreg⟩ := exists_regular_root_cover P H hH hi hH₀ hP
  have hdegree : 0 < H.natDegree := natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hi)
  have hregular (z : ℂ) (hz : z ∉ S) :
      (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
        (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
        fiber z H ∣ P.map (evalRingHom z) := by
    obtain ⟨hden, hm, hn, hs, _, hdvd⟩ := hreg z hz
    exact ⟨hden, hm, hn, hs, hdvd⟩
  obtain ⟨R, IInf, hR, hlarge, hIInf, hneInf, nInf, gInf, xInf, hInf, hdInf, huInf⟩ :=
    exists_infinity_chart_partition P H hdegree S S hcover hregular
  have hlarge' (a : (↑S : Set ℂ)) : ‖(a : ℂ)‖ < R :=
    hlarge a (Finset.mem_union_left _ a.property)
  obtain ⟨r, hr, havoid, hinside, hpair⟩ := exists_disjoint_end_radii S hlarge'
  have hex (a : (↑S : Set ℂ)) := exists_finite_chart_partition P H hdegree S S hcover hregular
    a (r a) (hr a) (fun z hz => by simpa using havoid a hz)
  choose I hI hne n g x hfin hdfin hufin using hex
  let J := IInf ⊕ (Σ a, I a)
  let _ : Finite IInf := hIInf
  let _ (a : (↑S : Set ℂ)) : Finite (I a) := hI a
  let F := fun a : Option (↑S : Set ℂ) => endRegion r R a
  let proj := fun e : rootSpace H S => e.val.2
  let center : J → Option (↑S : Set ℂ) := Sum.elim (fun _ => none) (fun j => some j.1)
  let N : J → ℕ := Sum.elim nInf (fun j => n j.1 j.2)
  let G : J → C(puncturedUnitDisc, rootSpace H S) := Sum.elim gInf (fun j => g j.1 j.2)
  let X : J → ℂ → ℂ := Sum.elim xInf (fun j => x j.1 j.2)
  let Z (i : J) (s : ℂ) := match center i with
    | none => (R : ℂ) / s^(N i)
    | some a => (a : ℂ) + (r a : ℂ) * s^(N i)
  have hpoint (i : J) (s : puncturedUnitDisc) :
      (G i s).val = (X i s, Z i s) ∧ AnalyticAt ℂ (X i) s ∧
      P.eval₂ (evalRingHom (Z i s)) (X i s) = 0 := by
    cases i with
    | inl i => exact (hInf i).2.2.2.2 s
    | inr j => exact (hfin j.1 j.2).2.2.2 s
  have hproj (i : J) : range (G i) ⊆ proj ⁻¹' F (center i) := by
    cases i with
    | inl i =>
      change range (gInf i) ⊆ {e | R < ‖(e : rootSpace H S).val.2‖}
      rw [← huInf]
      exact subset_iUnion (fun i => range (gInf i)) i
    | inr j =>
      change range (g j.1 j.2) ⊆ {e | (e : rootSpace H S).val.2 ∈ ball (j.1 : ℂ) (r j.1) \ {(j.1 : ℂ)}}
      rw [← hufin j.1]
      exact subset_iUnion (fun i => range (g j.1 i)) j.2
  have hregions : Pairwise (fun a b => Disjoint (F a) (F b)) := by
    intro a b hab
    cases a <;> cases b
    · exact (hab rfl).elim
    · rename_i b
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      exact (lt_asymm hz₁) (mem_ball_zero_iff.mp (hinside b hz₂.1))
    · rename_i a
      refine Set.disjoint_left.mpr fun z hz₁ hz₂ => ?_
      exact (lt_asymm hz₂) (mem_ball_zero_iff.mp (hinside a hz₁.1))
    · rename_i a b
      exact (hpair (fun h => hab (congrArg some h))).mono sdiff_subset sdiff_subset
  refine ⟨S, ⟨{
    Index := J
    finite := inferInstance
    N := N
    positive := fun i => by cases i with | inl i => exact (hInf i).1 | inr j => exact (hfin j.1 j.2).1
    G := G
    embedding := fun i => by cases i with | inl i => exact (hInf i).2.1 | inr j => exact (hfin j.1 j.2).2.1
    x := X
    z := Z
    center := center
    radius := r
    outerRadius := R
    radius_pos := hr
    outerRadius_pos := hR
    formula := fun i s => rfl
    coordinates := fun i s => (hpoint i s).1
    x_meromorphic := fun i => by
      cases i with | inl i => exact (hInf i).2.2.1 | inr j => exact (hfin j.1 j.2).2.2.1
    x_analytic := fun i s => (hpoint i s).2.1
    x_ne_zero := ?_
    equation := fun i s => (hpoint i s).2.2
    over_infinity := ⟨Sum.inl hneInf.some, rfl⟩
    disjoint := ?_
    cover := ?_ }⟩, hcover, hreg⟩
  · intro i s hzero
    have hw : (G i s).val.2 ∉ S := (G i s).property.1
    have hcoeff := (hreg _ hw).2.2.2.2.1
    have hroot := (G i s).property.2
    rw [(hpoint i s).1] at hroot hcoeff
    change (fiber (Z i s) H).eval (X i s) = 0 at hroot
    rw [hzero, ← coeff_zero_eq_eval_zero] at hroot
    exact hcoeff hroot
  · intro i j hij
    by_cases hc : center i = center j
    · cases i with
      | inl i =>
        cases j with
        | inl j => exact hdInf (fun he => hij (congrArg Sum.inl he))
        | inr j =>
          change (none : Option (↑S : Set ℂ)) = some j.1 at hc
          cases hc
      | inr i =>
        cases j with
        | inl j =>
          change some i.1 = (none : Option (↑S : Set ℂ)) at hc
          cases hc
        | inr j =>
          obtain ⟨a,k⟩ := i
          obtain ⟨b,l⟩ := j
          have hab : a = b := Option.some.inj hc
          subst b
          exact hdfin a (fun he => hij (congrArg (fun t : I a => (Sum.inr ⟨a,t⟩ : J)) he))
    · exact Set.disjoint_left.mpr fun e he₁ he₂ =>
        Set.disjoint_left.mp (hregions hc) (hproj i he₁) (hproj j he₂)
  · intro a
    apply Subset.antisymm
    · intro e he
      obtain ⟨i, hi⟩ := mem_iUnion.mp he
      exact i.property ▸ hproj i.val hi
    · intro e he
      cases a with
      | none =>
        have he' : e ∈ ⋃ i, range (gInf i) := huInf.symm ▸ he
        obtain ⟨i, hi⟩ := mem_iUnion.mp he'
        exact mem_iUnion.mpr ⟨⟨Sum.inl i,rfl⟩, hi⟩
      | some a =>
        have he' : e ∈ ⋃ i, range (g a i) := (hufin a).symm ▸ he
        obtain ⟨i, hi⟩ := mem_iUnion.mp he'
        exact mem_iUnion.mpr ⟨⟨Sum.inr ⟨a,i⟩,rfl⟩, hi⟩

end HITW.RegularAlgebraicCover
