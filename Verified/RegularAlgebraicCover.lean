import Verified.AlgebraicFactor
import Verified.SimpleCover
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! The regular fibers of an algebraic function over the complement of a finite set. -/

namespace HITW.RegularAlgebraicCover

open Polynomial Filter Topology Set
open scoped BigOperators

noncomputable section

private theorem eval_ne_zero_of_dvd {p q : Polynomial ℂ} (z : ℂ) (h : p ∣ q)
    (hq : q.eval z ≠ 0) : p.eval z ≠ 0 := by
  obtain ⟨r, rfl⟩ := h
  rw [eval_mul] at hq
  exact (mul_ne_zero_iff.mp hq).1

/-- Rational functions whose reduced denominators are nonzero at the base point. -/
def regular (z : ℂ) : Subsemiring (RatFunc ℂ) where
  carrier := {r | r.denom.eval z ≠ 0}
  zero_mem' := by simp [RatFunc.denom_zero]
  one_mem' := by simp [RatFunc.denom_one]
  add_mem' := by
    intro r s hr hs
    exact eval_ne_zero_of_dvd z (RatFunc.denom_add_dvd _ _) (by simpa using mul_ne_zero hr hs)
  mul_mem' := by
    intro r s hr hs
    exact eval_ne_zero_of_dvd z (RatFunc.denom_mul_dvd _ _) (by simpa using mul_ne_zero hr hs)

/-- Evaluation is a ring homomorphism on regular coefficients. -/
def specialize (z : ℂ) : regular z →+* ℂ where
  toFun r := RatFunc.eval (RingHom.id ℂ) z r
  map_zero' := RatFunc.eval_zero _ _
  map_one' := RatFunc.eval_one _ _
  map_add' r s := RatFunc.eval_add (RingHom.id ℂ) z (by rw [eval₂_id]; exact r.property)
      (by rw [eval₂_id]; exact s.property)
  map_mul' r s := RatFunc.eval_mul (RingHom.id ℂ) z (by rw [eval₂_id]; exact r.property)
      (by rw [eval₂_id]; exact s.property)

/-- Specialize the coefficients of the polynomial at the chosen base point.
Applications below avoid all poles in the coefficients. -/
def fiber (z : ℂ) (H : Polynomial (RatFunc ℂ)) : Polynomial ℂ :=
  ∑ n ∈ H.support, monomial n (RatFunc.eval (RingHom.id ℂ) z (H.coeff n))

@[simp] theorem coeff_fiber (z : ℂ) (H : Polynomial (RatFunc ℂ)) (i : ℕ) :
    (fiber z H).coeff i = RatFunc.eval (RingHom.id ℂ) z (H.coeff i) := by
  classical
  rw [fiber, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ h
    simp [coeff_monomial, h]
  · intro h
    simp [notMem_support_iff.mp h]

private def restrictPolynomial (z : ℂ) (H : Polynomial (RatFunc ℂ))
    (h : ∀ i, H.coeff i ∈ regular z) : Polynomial (regular z) :=
  ∑ i ∈ H.support, monomial i ⟨H.coeff i, h i⟩

private theorem map_restrictPolynomial (z : ℂ) (H : Polynomial (RatFunc ℂ))
    (h : ∀ i, H.coeff i ∈ regular z) :
    (restrictPolynomial z H h).map (regular z).subtype = H := by
  classical
  ext i
  rw [coeff_map, restrictPolynomial, finsetSum_coeff, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [coeff_monomial, hj]
  · intro hi
    simp only [coeff_monomial_same]
    exact Subtype.ext (notMem_support_iff.mp hi)

private theorem specialize_restrictPolynomial (z : ℂ) (H : Polynomial (RatFunc ℂ))
    (h : ∀ i, H.coeff i ∈ regular z) :
    (restrictPolynomial z H h).map (specialize z) = fiber z H := by
  ext i
  rw [coeff_map, coeff_fiber]
  have hh := congrArg (fun p : Polynomial (RatFunc ℂ) => p.coeff i) (map_restrictPolynomial z H h)
  rw [coeff_map] at hh
  exact congrArg (RatFunc.eval (RingHom.id ℂ) z) hh

private theorem map_regular_injective (z : ℂ) :
    Function.Injective (Polynomial.map (regular z).subtype) :=
  Polynomial.map_injective (regular z).subtype (fun _ _ h => Subtype.ext h)

private def denominatorException (H : Polynomial (RatFunc ℂ)) : Finset ℂ :=
  H.support.biUnion (fun i => (H.coeff i).denom.roots.toFinset)

private theorem regular_of_notMem_exception {H : Polynomial (RatFunc ℂ)} {z : ℂ}
    (hz : z ∉ denominatorException H) (i : ℕ) : H.coeff i ∈ regular z := by
  classical
  by_cases hi : i ∈ H.support
  · intro h
    apply hz (Finset.mem_biUnion.mpr ⟨i, hi, ?_⟩)
    exact Multiset.mem_toFinset.mpr ((mem_roots (H.coeff i).denom_ne_zero).mpr h)
  · rw [notMem_support_iff.mp hi]
    exact (regular z).zero_mem

private theorem regular_image_polynomial (z : ℂ) (P : Polynomial (Polynomial ℂ)) (i : ℕ) :
    (Section3.overRationalFunction P).coeff i ∈ regular z := by
  rw [Section3.overRationalFunction, coeff_map]
  change (RatFunc.denom (algebraMap _ _ (P.coeff i))).eval z ≠ 0
  simp

/-- Generic fibers of the selected factor. Off a finite subset of the base,
the specialized factor is monic, separable and nonzero at zero, with the
same degree as the rational factor. Its roots satisfy the original equation. -/
theorem exists_regular_fibers (P : Polynomial (Polynomial ℂ)) (H : Polynomial (RatFunc ℂ))
    (hH : H.Monic) (hi : Irreducible H) (hH₀ : H.coeff 0 ≠ 0)
    (hP : H ∣ Section3.overRationalFunction P) :
    ∃ S : Finset ℂ, ∀ z ∉ S,
      (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
      (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
      (fiber z H).coeff 0 ≠ 0 ∧ (fiber z H) ∣ P.map (evalRingHom z) := by
  classical
  obtain ⟨A, B, hAB⟩ := hi.separable
  obtain ⟨J, hJ⟩ := hP
  let S := denominatorException H ∪ denominatorException A ∪ denominatorException B ∪
    denominatorException J ∪ (H.coeff 0).num.roots.toFinset
  refine ⟨S, ?_⟩
  intro z hz
  have hregH := regular_of_notMem_exception (H := H) (z := z) (by
    intro he
    exact hz (by simp [S, he]))
  have hregA := regular_of_notMem_exception (H := A) (z := z) (by
    intro he
    exact hz (by simp [S, he]))
  have hregB := regular_of_notMem_exception (H := B) (z := z) (by
    intro he
    exact hz (by simp [S, he]))
  have hregJ := regular_of_notMem_exception (H := J) (z := z) (by
    intro he
    exact hz (by simp [S, he]))
  let L := restrictPolynomial z H hregH
  let U := restrictPolynomial z A hregA
  let V := restrictPolynomial z B hregB
  let K := restrictPolynomial z J hregJ
  let M := restrictPolynomial z (Section3.overRationalFunction P) (regular_image_polynomial z P)
  let incl := (regular z).subtype
  have hL : L.map incl = H := map_restrictPolynomial _ _ _
  have hU : U.map incl = A := map_restrictPolynomial _ _ _
  have hV : V.map incl = B := map_restrictPolynomial _ _ _
  have hK : K.map incl = J := map_restrictPolynomial _ _ _
  have hM : M.map incl = Section3.overRationalFunction P := map_restrictPolynomial _ _ _
  have hLe : L.map (specialize z) = fiber z H := specialize_restrictPolynomial _ _ _
  have hMe : M.map (specialize z) = P.map (evalRingHom z) := by
    rw [specialize_restrictPolynomial]
    ext i
    simp [Section3.overRationalFunction, RatFunc.eval_algebraMap]
  have hLu : L.Monic := monic_of_injective (f := incl) Subtype.val_injective (hL.symm ▸ hH)
  refine ⟨hregH, hLe ▸ hLu.map _, ?_, ?_, ?_, ?_⟩
  · rw [← hLe, ← hL, hLu.natDegree_map, natDegree_map_eq_of_injective Subtype.val_injective]
  · have h : U * L + V * L.derivative = 1 := by
      apply map_regular_injective z
      rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
        Polynomial.map_one, hU, hV, hL]
      exact hAB
    have he := congrArg (Polynomial.map (specialize z)) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← Polynomial.derivative_map,
      Polynomial.map_one, hLe] at he
    exact ⟨U.map (specialize z), V.map (specialize z), he⟩
  · rw [coeff_fiber, RatFunc.eval, eval₂_id, eval₂_id]
    refine div_ne_zero ?_ (hregH 0)
    intro he
    apply hz
    have hr : z ∈ (H.coeff 0).num.roots := (mem_roots (RatFunc.num_ne_zero hH₀)).mpr he
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hr)
  · have h : M = L * K := by
      apply map_regular_injective z
      rw [Polynomial.map_mul, hM, hL, hK]
      exact hJ
    have he := congrArg (Polynomial.map (specialize z)) h
    rw [Polynomial.map_mul, hMe, hLe] at he
    exact ⟨K.map (specialize z), he⟩

/-- The rational-coefficient equation is jointly holomorphic wherever its
coefficient denominators have no poles. Coordinates are `(x,z)`. -/
theorem analyticAt_fiber_eval (H : Polynomial (RatFunc ℂ)) (x z : ℂ)
    (h : ∀ i, (H.coeff i).denom.eval z ≠ 0) :
    AnalyticAt ℂ (fun a : ℂ × ℂ => (fiber a.2 H).eval a.1) (x,z) := by
  simp only [fiber, eval_finsetSum, eval_monomial]
  apply Finset.analyticAt_fun_sum
  intro i _
  have han (p : Polynomial ℂ) :
      AnalyticAt ℂ (fun a : ℂ × ℂ => p.eval a.2) (x,z) :=
    show AnalyticAt ℂ ((fun v : ℂ => p.eval v) ∘ Prod.snd) (x,z) from
      AnalyticAt.comp (x := (x,z)) (g := fun v : ℂ => p.eval v)
        (AnalyticOnNhd.eval_polynomial p z (Set.mem_univ z)) analyticAt_snd
  simp only [RatFunc.eval, eval₂_id]
  exact ((han _).div (han _) (h i)).mul (analyticAt_fst.pow i)

/-- At every regular point, a root is represented by a holomorphic graph of
the base coordinate, with a verified local equality of zero sets. -/
theorem regular_root_graph {H : Polynomial (RatFunc ℂ)} {x z : ℂ}
    (h : ∀ i, (H.coeff i).denom.eval z ≠ 0)
    (hs : (fiber z H).Separable) (hr : (fiber z H).eval x = 0) :
    ∃ g : ℂ → ℂ, g z = x ∧ AnalyticAt ℂ g z ∧
      (∀ᶠ a in 𝓝 (x,z), (fiber a.2 H).eval a.1 = 0 ↔ a.1 = g a.2) ∧
      (∀ᶠ a in 𝓝 z, (fiber a H).eval (g a) = 0) := by
  apply SimpleCover.implicit_graph (F := fun a => (fiber a.2 H).eval a.1)
    (p := (x,z)) (analyticAt_fiber_eval H x z h) hr
  rw [((fiber z H).hasDerivAt x).deriv]
  intro hd
  obtain ⟨A, B, he⟩ := hs
  have hh := congrArg (eval x) he
  simp only [eval_add, eval_mul, eval_one, hr, hd, mul_zero, add_zero] at hh
  exact zero_ne_one hh

/-- Away from finitely many base values, the fiber is locally the disjoint
union of `deg H` holomorphic root graphs. The graphs also satisfy the
original edge polynomial and have nonzero fiber coordinate. -/
theorem exists_regular_sheet_enumerations (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hH : H.Monic) (hi : Irreducible H)
    (hH₀ : H.coeff 0 ≠ 0) (hP : H ∣ Section3.overRationalFunction P) :
    ∃ S : Finset ℂ, (∀ z ∉ S, ∃ g : Fin H.natDegree → ℂ → ℂ,
      (∀ j, AnalyticAt ℂ (g j) z) ∧
      ∀ᶠ w in 𝓝 z, w ∉ S ∧ Function.Injective (fun j => g j w) ∧
        (∀ x : ℂ, (fiber w H).eval x = 0 ↔ ∃ j, g j w = x) ∧
        ∀ j, g j w ≠ 0 ∧ P.eval₂ (evalRingHom w) (g j w) = 0) ∧
      (∀ z ∉ S, (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
        (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
        (fiber z H).coeff 0 ≠ 0 ∧ fiber z H ∣ P.map (evalRingHom z)) := by
  classical
  obtain ⟨S, hS⟩ := exists_regular_fibers P H hH hi hH₀ hP
  refine ⟨S, ?_, hS⟩
  intro z hz
  let roots (w : ℂ) := (fiber w H).roots.toFinset
  have hCard (w : ℂ) (hw : w ∉ S) : (roots w).card = H.natDegree := by
    obtain ⟨_, _, hd, hs, _, _⟩ := hS w hw
    exact (Multiset.toFinset_card_of_nodup (nodup_roots hs)).trans
      (IsAlgClosed.card_roots_eq_natDegree.trans hd)
  have hmem (w x : ℂ) (hw : w ∉ S) :
      x ∈ roots w ↔ (fiber w H).eval x = 0 :=
    Multiset.mem_toFinset.trans (mem_roots (hS w hw).2.1.ne_zero)
  let e : Fin H.natDegree ≃ roots z := (Finset.equivFinOfCardEq (hCard z hz)).symm
  let x₀ : Fin H.natDegree → ℂ := fun j => (e j).val
  have hx₀ : Function.Injective x₀ := Subtype.val_injective.comp e.injective
  obtain ⟨hden, _, _, hs, _, _⟩ := hS z hz
  have hh (j : Fin H.natDegree) := regular_root_graph (x := x₀ j) hden hs
    ((hmem z _ hz).mp (e j).property)
  choose g hg₀ hgA _ hgRoot using hh
  refine ⟨g, hgA, ?_⟩
  have hnot : ∀ᶠ w in 𝓝 z, w ∉ S :=
    S.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
  have hiEv : ∀ᶠ w in 𝓝 z, Function.Injective (fun j => g j w) := by
    have hev : ∀ j k, ∀ᶠ w in 𝓝 z, j ≠ k → g j w ≠ g k w := by
      intro j k
      by_cases h : j = k
      · exact Eventually.of_forall (fun _ hn => (hn h).elim)
      have hz' : g j z ≠ g k z := by
        rw [hg₀ j, hg₀ k]
        exact fun h' => h (hx₀ h')
      have hc := ((hgA j).continuousAt.sub (hgA k).continuousAt).eventually_ne (sub_ne_zero.mpr hz')
      exact hc.mono (fun _ he _ => sub_ne_zero.mp he)
    filter_upwards [eventually_all.mpr (fun j => eventually_all.mpr (hev j))] with w h j k he
    exact not_ne_iff.mp (fun hh => h j k hh he)
  filter_upwards [hnot, hiEv, eventually_all.mpr hgRoot] with w hw hI hR
  have he : Finset.univ.image (fun j => g j w) = roots w := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hmem w _ hw).mpr (hR j)
    · rw [Finset.card_image_of_injective _ hI, Finset.card_univ, Fintype.card_fin, hCard w hw]
  refine ⟨hw, hI, ?_, ?_⟩
  · intro x
    rw [← hmem w x hw, ← he, Finset.mem_image]
    simp
  · intro j
    obtain ⟨_, _, _, _, hc, hdiv⟩ := hS w hw
    have hne : g j w ≠ 0 := by
      intro h
      apply hc
      have hh := hR j
      rwa [h, ← coeff_zero_eq_eval_zero] at hh
    obtain ⟨J, hJ⟩ := hdiv
    have hh : (P.map (evalRingHom w)).eval (g j w) = 0 := by
      rw [hJ, eval_mul, hR j, zero_mul]
    exact ⟨hne, by simpa only [eval_map] using hh⟩

/-- The regular algebraic curve in coordinates `(x,z)`, with the finite
exceptional set removed from the base. -/
def rootSpace (H : Polynomial (RatFunc ℂ)) (S : Finset ℂ) : Set (ℂ × ℂ) :=
  {p | p.2 ∉ S ∧ (fiber p.2 H).eval p.1 = 0}

/-- Over one regular neighborhood a finite list of distinct continuous
roots gives an evenly covered neighborhood for the root projection. -/
private theorem evenlyCovered_of_graphs (H : Polynomial (RatFunc ℂ)) (S : Finset ℂ)
    {a : ℂ} {U : Set ℂ} (hU : IsOpen U) (ha : a ∈ U) {m : ℕ}
    (g : Fin m → ℂ → ℂ) (hg : ∀ j, ContinuousOn (g j) U)
    (hreg : ∀ z ∈ U, z ∉ S)
    (hI : ∀ z ∈ U, Function.Injective (fun j => g j z))
    (hR : ∀ z ∈ U, ∀ x : ℂ, (fiber z H).eval x = 0 ↔ ∃ j, g j z = x) :
    IsEvenlyCovered (fun p : rootSpace H S => p.val.2) a (Fin m) := by
  classical
  let Z := rootSpace H S
  let π : Z → ℂ := fun p => p.val.2
  let D : Set Z := π ⁻¹' U
  have hπ : Continuous π := continuous_snd.comp continuous_subtype_val
  let base : D → U := fun q => ⟨π q.val, q.property⟩
  let value : D → ℂ := fun q => q.val.val.1
  have hbase : Continuous base := (hπ.comp continuous_subtype_val).subtype_mk _
  have hval : Continuous value := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have he (q : D) : ∃ j, g j (base q) = value q :=
    (hR _ (base q).property _).mp q.val.property.2
  let index (q : D) := (he q).choose
  have hindex (q : D) : g (index q) (base q) = value q := (he q).choose_spec
  let go := fun q : D => (base q, index q)
  have hm (p : U × Fin m) :
      (g p.2 (p.1 : ℂ), (p.1 : ℂ)) ∈ Z :=
    ⟨hreg _ p.1.property, (hR _ p.1.property _).mpr ⟨p.2, rfl⟩⟩
  let back : U × Fin m → D := fun p => ⟨⟨(g p.2 (p.1 : ℂ), (p.1 : ℂ)), hm p⟩, p.1.property⟩
  have hcG (j : Fin m) : Continuous (fun p : U => g j p) :=
    continuousOn_iff_continuous_domRestrict.mp (hg j)
  have hiCont : Continuous index := continuous_iff_continuousAt.mpr fun q => by
    have hne (j : Fin m) (hj : j ≠ index q) : g j (base q) ≠ value q := by
      rw [← hindex q]
      exact fun heq => hj (hI _ (base q).property heq)
    have hn (j : Fin m) : ∀ᶠ q' in 𝓝 q, j ≠ index q → g j (base q') ≠ value q' := by
      by_cases hj : j ≠ index q
      · have hdiff := ((hcG j).comp hbase).sub hval
        have hn' := hdiff.continuousAt.eventually_ne (sub_ne_zero.mpr (hne j hj))
        exact hn'.mono (fun _ hz _ => sub_ne_zero.mp hz)
      · exact Eventually.of_forall (fun _ hcontra => (hj hcontra).elim)
    have heq : index =ᶠ[𝓝 q] (fun _ => index q) := by
      filter_upwards [eventually_all.mpr hn] with q' hq'
      by_contra heq
      exact hq' (index q') heq (hindex q')
    exact continuousAt_const.congr heq.symm
  have hbackG : Continuous (fun p : U × Fin m => g p.2 p.1) :=
    continuous_iff_continuousAt.mpr fun p => by
      have hfix : ∀ᶠ q : U × Fin m in 𝓝 p, q.2 = p.2 :=
        continuous_snd.continuousAt.tendsto.eventually
          ((isOpen_discrete ({p.2} : Set (Fin m))).mem_nhds (mem_singleton _))
      exact ((hcG p.2).comp continuous_fst).continuousAt.congr
        (hfix.mono fun q hq => by simp only [Function.comp_apply, hq])
  have hbCont : Continuous back :=
    (hbackG.prodMk (continuous_subtype_val.comp continuous_fst)).subtype_mk _ |>.subtype_mk _
  refine ⟨inferInstance, U, ha, hU, hU.preimage hπ, {
    toFun := go
    invFun := back
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := hbase.prodMk hiCont
    continuous_invFun := hbCont }, fun q => rfl⟩
  · intro q
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext (hindex q) rfl
  · intro p
    apply Prod.ext
    · rfl
    · apply hI _ p.1.property
      exact hindex (back p)

/-- The regular root space of the irreducible factor is a finite covering
of the complement of a finite set of base values. -/
theorem exists_regular_root_cover (P : Polynomial (Polynomial ℂ))
    (H : Polynomial (RatFunc ℂ)) (hH : H.Monic) (hi : Irreducible H)
    (hH₀ : H.coeff 0 ≠ 0) (hP : H ∣ Section3.overRationalFunction P) :
    ∃ S : Finset ℂ, IsCoveringMapOn (fun p : rootSpace H S => p.val.2) {z | z ∉ S} ∧
      (∀ z ∉ S, IsEvenlyCovered (fun p : rootSpace H S => p.val.2) z (Fin H.natDegree)) ∧
      (∀ z ∉ S, (∀ i, (H.coeff i).denom.eval z ≠ 0) ∧ (fiber z H).Monic ∧
        (fiber z H).natDegree = H.natDegree ∧ (fiber z H).Separable ∧
        (fiber z H).coeff 0 ≠ 0 ∧ fiber z H ∣ P.map (evalRingHom z)) := by
  obtain ⟨S, hS, hreg⟩ := exists_regular_sheet_enumerations P H hH hi hH₀ hP
  have hcov (a : ℂ) (ha : a ∉ S) :
      IsEvenlyCovered (fun p : rootSpace H S => p.val.2) a (Fin H.natDegree) := by
    obtain ⟨g, hg, he⟩ := hS a ha
    have hga : ∀ᶠ w in 𝓝 a, ∀ j, AnalyticAt ℂ (g j) w :=
      eventually_all.mpr fun j => (hg j).eventually_analyticAt
    obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.mp (he.and hga)
    exact evenlyCovered_of_graphs H S hUo haU g
      (fun j w hw => ((hU w hw).2 j).continuousAt.continuousWithinAt)
      (fun w hw => (hU w hw).1.1) (fun w hw => (hU w hw).1.2.1)
      (fun w hw => (hU w hw).1.2.2.1)
  exact ⟨S, fun z hz => (hcov z hz).to_isEvenlyCovered_preimage, hcov, hreg⟩

end
end HITW.RegularAlgebraicCover
