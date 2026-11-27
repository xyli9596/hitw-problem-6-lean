import Verified.PeriodicLift
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic.Ring

open Function Metric Set Topology

namespace HITW.Section3

private def negHalfplane : Set ℂ := {z | z.re < 0}

/-- The punctured unit disk. -/
def puncturedUnitDisc : Set ℂ := ball 0 1 \ {0}

private theorem convex_negHalfplane : Convex ℝ negHalfplane :=
  (convex_Iio (𝕜 := ℝ) (0 : ℝ)).linear_preimage Complex.reLm

private theorem isOpen_negHalfplane : IsOpen negHalfplane :=
  isOpen_lt Complex.continuous_re continuous_const

private noncomputable def expDisc (z : negHalfplane) : puncturedUnitDisc :=
  ⟨Complex.exp z, ⟨by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.mpr z.2, Complex.exp_ne_zero z⟩⟩

private noncomputable def logDisc (z : puncturedUnitDisc) : negHalfplane :=
  ⟨Complex.log z, by
    rw [show Complex.log (z : ℂ) ∈ negHalfplane ↔ (Complex.log (z : ℂ)).re < 0 from Iff.rfl,
      Complex.log_re]
    exact Real.log_neg (norm_pos_iff.mpr z.2.2) (mem_ball_zero_iff.mp z.2.1)⟩

private theorem expDisc_log (z : puncturedUnitDisc) : expDisc (logDisc z) = z :=
  Subtype.ext (Complex.exp_log z.2.2)

private theorem isQuotientMap_expDisc : IsQuotientMap expDisc := by
  have hc : Continuous (fun z : negHalfplane => Complex.exp (z : ℂ)) :=
    Complex.continuous_exp.comp continuous_subtype_val
  have ho : IsOpenMap (fun z : negHalfplane => Complex.exp (z : ℂ)) :=
    Complex.isOpenMap_exp.comp isOpen_negHalfplane.isOpenEmbedding_subtypeVal.isOpenMap
  have hs : Surjective expDisc := fun z => ⟨logDisc z, expDisc_log z⟩
  apply IsOpenMap.isQuotientMap _ (hc.subtype_mk _) hs
  intro U hU
  have he : expDisc '' U = Subtype.val ⁻¹' ((fun z : negHalfplane => Complex.exp (z : ℂ)) '' U) := by
    ext z
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, he⟩
      exact ⟨a, ha, Subtype.ext he⟩
  change IsOpen (expDisc '' U)
  rw [he]
  exact (ho U hU).preimage continuous_subtype_val

private noncomputable def period : ℂ := 2 * Real.pi * Complex.I

private theorem period_re : period.re = 0 := by simp [period, Complex.mul_re]

private noncomputable def shift : negHalfplane ≃ₜ negHalfplane where
  toFun z := ⟨z + period, by simpa [negHalfplane, Complex.add_re, period_re] using z.2⟩
  invFun z := ⟨z - period, by simpa [negHalfplane, Complex.sub_re, period_re] using z.2⟩
  left_inv := fun z => Subtype.ext (add_sub_cancel_right (z : ℂ) period)
  right_inv := fun z => Subtype.ext (sub_add_cancel (z : ℂ) period)
  continuous_toFun := (continuous_subtype_val.add continuous_const).subtype_mk (fun z => by
    change ((z : ℂ) + period).re < 0
    rw [Complex.add_re, period_re, add_zero]
    exact z.2)
  continuous_invFun := (continuous_subtype_val.sub continuous_const).subtype_mk (fun z => by
    change ((z : ℂ) - period).re < 0
    rw [Complex.sub_re, period_re, sub_zero]
    exact z.2)

private theorem coe_shift (a : negHalfplane) : (shift a : ℂ) = (a : ℂ) + period := rfl

private theorem coe_shift_iterate (n : ℕ) (a : negHalfplane) :
      ((shift^[n] a : negHalfplane) : ℂ) = (a : ℂ) + n * period := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply, ih, Nat.cast_succ]
    rw [coe_shift]
    ring

/-- A finite cover of the punctured unit disk admits a finitely ramified
power substitution admitting a continuous lift through each point above a
fixed base point. -/
theorem exists_lift_after_power_substitution {E : Type*} [TopologicalSpace E]
    {p : E → ℂ} (hp : IsCoveringMapOn p puncturedUnitDisc)
    [Finite {e : E // p e = Complex.exp (-1)}] :
    ∃ N : ℕ, 0 < N ∧ ∃ d₀ : puncturedUnitDisc, (d₀ : ℂ)^N = Complex.exp (-1) ∧
      ∀ e : E, p e = Complex.exp (-1) →
      ∃ G : C(puncturedUnitDisc, E), G d₀ = e ∧ ∀ z, p (G z) = (z : ℂ)^N := by
  classical
  let a₀ : negHalfplane := ⟨-1, by norm_num [negHalfplane]⟩
  let f : C(negHalfplane, ℂ) := ⟨fun z => Complex.exp z,
    Complex.continuous_exp.comp continuous_subtype_val⟩
  let := convex_negHalfplane.contractibleSpace ⟨a₀, a₀.2⟩
  let := convex_negHalfplane.locallyPathConnectedSpace
  obtain ⟨N, hN, hg⟩ := exists_common_period_for_finite_cover_lifts
    hp f (fun z => (expDisc z).2) a₀ shift (fun z => by
      change Complex.exp (shift z : ℂ) = Complex.exp (z : ℂ)
      rw [coe_shift, Complex.exp_add, show Complex.exp period = 1 from Complex.exp_two_pi_mul_I, mul_one])
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmulN (z : negHalfplane) : (N : ℂ) * (z : ℂ) ∈ negHalfplane := by
    change ((N : ℂ) * (z : ℂ)).re < 0
    simpa [Complex.mul_re] using mul_neg_of_pos_of_neg hNr z.2
  let mulN : C(negHalfplane, negHalfplane) := ⟨
    (fun z => ⟨(N : ℂ) * z, hmulN z⟩),
    (continuous_const.mul continuous_subtype_val).subtype_mk hmulN⟩
  let a₁ : negHalfplane := ⟨(↑(-1 / (N : ℝ)) : ℂ), by
    change (↑(-1 / (N : ℝ)) : ℂ).re < 0
    simpa using div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hNr⟩
  have ha₁ : mulN a₁ = a₀ := by
    apply Subtype.ext
    change (N : ℂ) * (↑(-1 / (N : ℝ)) : ℂ) = -1
    push_cast
    have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    field_simp [hNc]
  let d₀ := expDisc a₁
  have hpown (a : negHalfplane) : (expDisc a : ℂ)^N = Complex.exp (mulN a) := by
    simp [expDisc, mulN, Complex.exp_nat_mul]
  refine ⟨N, hN, d₀, by rw [hpown, ha₁], ?_⟩
  intro e he
  obtain ⟨g, hg₀, hpg, hper⟩ := hg e he
  let g' : ℂ → E := fun z => if h : z ∈ negHalfplane then g ⟨z, h⟩ else e
  have hNP : Function.Periodic g' ((N : ℂ) * period) := by
    intro z
    by_cases hz : z ∈ negHalfplane
    · have hv := hper ⟨z, hz⟩
      let b := shift^[N] (⟨z, hz⟩ : negHalfplane)
      have he : (b : ℂ) = z + (N : ℂ) * period := coe_shift_iterate N ⟨z,hz⟩
      rw [← he]
      simpa only [g', dif_pos hz, dif_pos b.2, Subtype.coe_eta] using hv
    · have hn : z + (N : ℂ) * period ∉ negHalfplane := by
        simpa [negHalfplane, Complex.add_re, Complex.mul_re, period_re] using hz
      simp [g', hz, hn]
  let G : puncturedUnitDisc → E := fun z => g (mulN (logDisc z))
  have hG (z : negHalfplane) : G (expDisc z) = g (mulN z) := by
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (congrArg Subtype.val (expDisc_log (expDisc z)))
    change (logDisc (expDisc z) : ℂ) = (z : ℂ) + (j : ℂ) * period at hj
    have heq : (mulN (logDisc (expDisc z)) : ℂ) = (mulN z : ℂ) + j • ((N : ℂ) * period) := by
      change (N : ℂ) * (logDisc (expDisc z) : ℂ) = (N : ℂ) * (z : ℂ) + j • ((N : ℂ) * period)
      rw [hj, zsmul_eq_mul]
      ring
    have ha := (hNP.zsmul j) (mulN z)
    rw [← heq] at ha
    simpa [g', G, (mulN z).2, (mulN (logDisc (expDisc z))).2] using ha
  have hcont : Continuous G := isQuotientMap_expDisc.continuous_iff.mpr (by
    rw [show G ∘ expDisc = g ∘ mulN from funext hG]
    exact g.continuous.comp mulN.continuous)
  refine ⟨⟨G, hcont⟩, ?_, ?_⟩
  · change G d₀ = e
    rw [show G d₀ = g (mulN a₁) from hG a₁, ha₁, hg₀]
  · intro z
    change p (G z) = (z : ℂ) ^ N
    rw [← expDisc_log z]
    exact (congrArg p (hG (logDisc z))).trans
      ((congrFun hpg _).trans (hpown _).symm)

/-- A point in a finite covering over the punctured disk belongs to an open
punctured chart. Its projection in this chart is a positive integer power. -/
theorem exists_primitive_punctured_disk_chart {E : Type*} [TopologicalSpace E]
    {p : E → ℂ} (hp : IsCoveringMapOn p puncturedUnitDisc)
    [Finite {e : E // p e = Complex.exp (-1)}]
    (e : E) (he : p e = Complex.exp (-1)) :
    ∃ N : ℕ, 0 < N ∧ ∃ d₀ : puncturedUnitDisc, (d₀ : ℂ)^N = Complex.exp (-1) ∧
      ∃ G : C(puncturedUnitDisc, E), G d₀ = e ∧ IsOpenEmbedding G ∧
        ∀ z, p (G z) = (z : ℂ)^N := by
  classical
  let a₀ : negHalfplane := ⟨-1, by norm_num [negHalfplane]⟩
  let f : C(negHalfplane, ℂ) := ⟨fun z => Complex.exp z,
    Complex.continuous_exp.comp continuous_subtype_val⟩
  let := convex_negHalfplane.contractibleSpace ⟨a₀, a₀.2⟩
  let := convex_negHalfplane.locallyPathConnectedSpace
  have hexp_shift (z : negHalfplane) : f (shift z) = f z := by
    change Complex.exp (shift z : ℂ) = Complex.exp (z : ℂ)
    rw [coe_shift, Complex.exp_add, show Complex.exp period = 1 from Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨g, N, hN, hg₀, hpg, hper⟩ := exists_minimal_period_for_finite_cover_lift
    hp f (fun z => (expDisc z).2) a₀ shift hexp_shift e he
  have hNc : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hmulN (z : negHalfplane) : (N : ℂ) * (z : ℂ) ∈ negHalfplane := by
    change ((N : ℂ) * (z : ℂ)).re < 0
    simpa [Complex.mul_re] using mul_neg_of_pos_of_neg hNr z.2
  let mulN : C(negHalfplane, negHalfplane) := ⟨
    (fun z => ⟨(N : ℂ) * z, hmulN z⟩),
    (continuous_const.mul continuous_subtype_val).subtype_mk hmulN⟩
  let a₁ : negHalfplane := ⟨(↑(-1 / (N : ℝ)) : ℂ), by
    change (↑(-1 / (N : ℝ)) : ℂ).re < 0
    simpa using div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) hNr⟩
  have ha₁ : mulN a₁ = a₀ := by
    apply Subtype.ext
    change (N : ℂ) * (↑(-1 / (N : ℝ)) : ℂ) = -1
    push_cast
    field_simp [hNc]
  let d₀ := expDisc a₁
  have hpown (a : negHalfplane) : (expDisc a : ℂ)^N = Complex.exp (mulN a) := by
    simp [expDisc, mulN, Complex.exp_nat_mul]
  refine ⟨N, hN, d₀, by rw [hpown, ha₁], ?_⟩
  let g' : ℂ → E := fun z => if h : z ∈ negHalfplane then g ⟨z, h⟩ else e
  have hNP : Function.Periodic g' ((N : ℂ) * period) := by
    intro z
    by_cases hz : z ∈ negHalfplane
    · have hv := (hper N ⟨z, hz⟩).mpr dvd_rfl
      let b := shift^[N] (⟨z, hz⟩ : negHalfplane)
      have he : (b : ℂ) = z + (N : ℂ) * period := coe_shift_iterate N ⟨z,hz⟩
      rw [← he]
      simpa only [g', dif_pos hz, dif_pos b.2, Subtype.coe_eta] using hv
    · have hn : z + (N : ℂ) * period ∉ negHalfplane := by
        simpa [negHalfplane, Complex.add_re, Complex.mul_re, period_re] using hz
      simp [g', hz, hn]
  let G : puncturedUnitDisc → E := fun z => g (mulN (logDisc z))
  have hG (z : negHalfplane) : G (expDisc z) = g (mulN z) := by
    obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp
      (congrArg Subtype.val (expDisc_log (expDisc z)))
    change (logDisc (expDisc z) : ℂ) = (z : ℂ) + (j : ℂ) * period at hj
    have heq : (mulN (logDisc (expDisc z)) : ℂ) = (mulN z : ℂ) + j • ((N : ℂ) * period) := by
      change (N : ℂ) * (logDisc (expDisc z) : ℂ) = (N : ℂ) * (z : ℂ) + j • ((N : ℂ) * period)
      rw [hj, zsmul_eq_mul]
      ring
    have ha := (hNP.zsmul j) (mulN z)
    rw [← heq] at ha
    simpa [g', G, (mulN z).2, (mulN (logDisc (expDisc z))).2] using ha
  have hcont : Continuous G := isQuotientMap_expDisc.continuous_iff.mpr (by
    rw [show G ∘ expDisc = g ∘ mulN from funext hG]
    exact g.continuous.comp mulN.continuous)
  have hproj (z : puncturedUnitDisc) : p (G z) = (z : ℂ)^N := by
    rw [← expDisc_log z]
    exact (congrArg p (hG (logDisc z))).trans
      ((congrFun hpg _).trans (hpown _).symm)
  have hdiv (u v : negHalfplane) (k : ℤ)
      (hk : (u : ℂ) = (v : ℂ) + (k : ℂ) * period) (he' : g u = g v) :
      (N : ℤ) ∣ k := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · have hx : u = shift^[n] v := Subtype.ext (hk.trans (coe_shift_iterate n v).symm)
      exact_mod_cast (hper n v).mp (hx ▸ he')
    · have hx : v = shift^[n] u := by
        apply Subtype.ext
        rw [coe_shift_iterate]
        push_cast at hk
        linear_combination -hk
      apply dvd_neg.mpr
      exact_mod_cast (hper n u).mp (hx ▸ he'.symm)
  have hGinj : Injective G := by
    intro z y he'
    let u := mulN (logDisc z)
    let v := mulN (logDisc y)
    have hg_eq : g u = g v := he'
    have hbase : Complex.exp (u : ℂ) = Complex.exp (v : ℂ) :=
      ((congrFun hpg u).symm.trans (congrArg p hg_eq)).trans (congrFun hpg v)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hbase
    obtain ⟨j,hj⟩ := hdiv u v k hk hg_eq
    have heq : (logDisc z : ℂ) = (logDisc y : ℂ) + (j : ℂ) * period := by
      apply mul_left_cancel₀ hNc
      have hj' : (k : ℂ) = (N : ℂ) * (j : ℂ) := by exact_mod_cast hj
      change (N : ℂ) * (logDisc z : ℂ) =
        (N : ℂ) * (logDisc y : ℂ) + (k : ℂ) * period at hk
      rw [hj'] at hk
      linear_combination hk
    apply Subtype.ext
    have he := Complex.exp_eq_exp_iff_exists_int.mpr ⟨j, heq⟩
    simpa [logDisc, Complex.exp_log z.2.2, Complex.exp_log y.2.2] using he
  have hGopen : IsOpenEmbedding G := by
    have hopen : IsOpen puncturedUnitDisc := isOpen_ball.sdiff isClosed_singleton
    have hlocalPow :=
      (isCoveringMapOn_npow N hNc).isLocalHomeomorphOn
    have hlocalIncl : IsLocalHomeomorph (Subtype.val : puncturedUnitDisc → ℂ) :=
      hopen.isOpenEmbedding_subtypeVal.isLocalHomeomorph
    have hlocPowComp : IsLocalHomeomorphOn (fun z : puncturedUnitDisc => (z : ℂ)^N) univ :=
      hlocalPow.comp hlocalIncl.isLocalHomeomorphOn
        (fun z _ => pow_ne_zero N z.2.2)
    have heq : p ∘ G = (fun z : puncturedUnitDisc => (z : ℂ)^N) := funext hproj
    rw [← heq] at hlocPowComp
    have hlocG := hlocPowComp.of_comp_left (hp.isLocalHomeomorphOn.mono (by
      rintro _ ⟨z, _, rfl⟩
      change p (G z) ∈ puncturedUnitDisc
      rw [hproj]
      refine ⟨?_, pow_ne_zero N z.2.2⟩
      rw [mem_ball_zero_iff, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp z.2.1) hN.ne'))
      (fun z _ => hcont.continuousAt)
    exact (isLocalHomeomorph_iff_isLocalHomeomorphOn_univ.mpr hlocG).isOpenEmbedding_of_injective hGinj
  refine ⟨⟨G, hcont⟩, ?_, hGopen, hproj⟩
  change G d₀ = e
  rw [show G d₀ = g (mulN a₁) from hG a₁, ha₁, hg₀]


/-- The punctured disk is path connected via the exponential map on the
left half-plane. -/
theorem pathConnectedSpace_puncturedUnitDisc : PathConnectedSpace puncturedUnitDisc := by
  have hH : negHalfplane.Nonempty := ⟨-1, by norm_num [negHalfplane]⟩
  let := convex_negHalfplane.contractibleSpace hH
  have hc : Continuous (fun z : negHalfplane => Complex.exp (z : ℂ)) :=
    Complex.continuous_exp.comp continuous_subtype_val
  have hc' : Continuous expDisc := hc.subtype_mk _
  have hs : Surjective expDisc := fun z => ⟨logDisc z, expDisc_log z⟩
  exact Function.Surjective.pathConnectedSpace hs hc'

private theorem pow_mem_puncturedUnitDisc_iff {N : ℕ} (hN : 0 < N) (z : ℂ) :
    z ^ N ∈ puncturedUnitDisc ↔ z ∈ puncturedUnitDisc := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have hn : ‖z‖ ^ N < 1 := by simpa [mem_ball_zero_iff, norm_pow] using h.1
      apply mem_ball_zero_iff.mpr
      contrapose! hn
      exact one_le_pow₀ hn
    · intro he
      change z = 0 at he
      exact h.2 (by simp [he, hN.ne'])
  · intro h
    refine ⟨?_, pow_ne_zero N h.2⟩
    rw [mem_ball_zero_iff, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp h.1) hN.ne'

private theorem isProperMap_power_puncturedUnitDisc {N : ℕ} (hN : 0 < N) :
    IsProperMap (fun z : puncturedUnitDisc =>
      (⟨(z : ℂ)^N, (pow_mem_puncturedUnitDisc_iff hN _).mpr z.2⟩ : puncturedUnitDisc)) := by
  have hp : IsProperMap (fun x : ℂ => x ^ N) := by
    simpa only [Polynomial.eval_X_pow] using
      (Polynomial.X ^ N : Polynomial ℂ).isProperMap_eval
        (by
          rw [Polynomial.degree_X_pow]
          exact_mod_cast hN)
  have hd : puncturedUnitDisc = (fun x : ℂ => x ^ N) ⁻¹' puncturedUnitDisc :=
    Set.ext fun z => (pow_mem_puncturedUnitDisc_iff hN z).symm
  exact (hp.restrictPreimage puncturedUnitDisc).comp (Homeomorph.setCongr hd).isProperMap

private noncomputable def liftIntoCoverPreimage {E : Type*} [TopologicalSpace E] {p : E → ℂ}
    {N : ℕ} (hN : 0 < N) (G : C(puncturedUnitDisc, E))
    (hG : ∀ z, p (G z) = (z : ℂ)^N) : C(puncturedUnitDisc, p ⁻¹' puncturedUnitDisc) :=
  ⟨fun z => ⟨G z, by
    change p (G z) ∈ puncturedUnitDisc
    rw [hG z]
    exact (pow_mem_puncturedUnitDisc_iff hN _).mpr z.2⟩,
    G.continuous.subtype_mk _⟩

/-- An open punctured chart of a Hausdorff cover has closed range in the
restricted cover as well. -/
theorem isClopen_primitive_chart_range {E : Type*} [TopologicalSpace E] [T2Space E]
    {p : E → ℂ} (hp : IsCoveringMapOn p puncturedUnitDisc)
    {N : ℕ} (hN : 0 < N) (G : C(puncturedUnitDisc, E)) (hopen : IsOpenEmbedding G)
    (hG : ∀ z, p (G z) = (z : ℂ)^N) :
    IsClopen (Subtype.val ⁻¹' range G : Set (p ⁻¹' puncturedUnitDisc)) := by
  have heq : (Subtype.val ⁻¹' range G : Set (p ⁻¹' puncturedUnitDisc)) =
      range (liftIntoCoverPreimage hN G hG) := by
    ext y
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z, rfl⟩
      exact ⟨z, rfl⟩
  refine ⟨?_, (hopen.isOpen_range).preimage continuous_subtype_val⟩
  rw [heq]
  let G' := liftIntoCoverPreimage hN G hG
  let p' := puncturedUnitDisc.restrictPreimage p
  have hcomp : IsProperMap (p' ∘ G') := by
    convert isProperMap_power_puncturedUnitDisc hN using 1
    ext z
    exact hG z
  exact (isProperMap_of_comp_of_t2 G'.continuous
    hp.isCoveringMap_restrictPreimage.continuous hcomp).isClosed_range

set_option maxHeartbeats 600000 in
/-- The finite covering preimage of a punctured disk is partitioned into
open punctured charts, each of which projects by a positive integer power. -/
theorem exists_finite_primitive_punctured_disk_charts {E : Type u}
    [TopologicalSpace E] [T2Space E] {p : E → ℂ}
    (hp : IsCoveringMapOn p puncturedUnitDisc)
    [Finite {e : E // p e = Complex.exp (-1)}] :
    ∃ ι : Type u, Finite ι ∧ ∃ (N : ι → ℕ) (G : ι → C(puncturedUnitDisc, E)),
      (∀ i, 0 < N i) ∧ (∀ i, IsOpenEmbedding (G i)) ∧
      (∀ i z, p (G i z) = (z : ℂ)^(N i)) ∧
      Pairwise (fun i j => Disjoint (range (G i)) (range (G j))) ∧
      (⋃ i : ι, range (G i)) = p ⁻¹' puncturedUnitDisc := by
  classical
  let := pathConnectedSpace_puncturedUnitDisc
  let Fib := {e : E // p e = Complex.exp (-1)}
  have hex (e : Fib) := exists_primitive_punctured_disk_chart hp e.1 e.2
  choose N hN d₀ hd₀ G hG₀ hGop hG using hex
  let E' := p ⁻¹' puncturedUnitDisc
  let G' (e : Fib) := liftIntoCoverPreimage (hN e) (G e) (hG e)
  let R (e : Fib) : Set E' := Subtype.val ⁻¹' range (G e)
  have hR (e : Fib) : R e = range (G' e) := by
    ext y
    constructor
    · rintro ⟨z,hz⟩
      exact ⟨z, Subtype.ext hz⟩
    · rintro ⟨z,rfl⟩
      exact ⟨z, rfl⟩
  have hc (e : Fib) : IsClopen (R e) := isClopen_primitive_chart_range hp (hN e) (G e) (hGop e) (hG e)
  have hconn (e : Fib) : IsPreconnected (R e) := by
    rw [hR]
    exact isPreconnected_range (G' e).continuous
  have hcover (y : E') : ∃ e : Fib, y ∈ R e := by
    let p' := puncturedUnitDisc.restrictPreimage p
    let cov := hp.isCoveringMap_restrictPreimage
    let a₀ : negHalfplane := ⟨-1, by norm_num [negHalfplane]⟩
    let dbase := expDisc a₀
    let γ := PathConnectedSpace.somePath (p' y) dbase
    let β := cov.liftPath γ.toContinuousMap y (by exact γ.source)
    have hβ₀ : β 0 = y := cov.liftPath_zero _ _ _
    have hβ₁ : p' (β 1) = dbase :=
      (congrFun (cov.liftPath_lifts _ _ _) 1).trans γ.target
    let e : Fib := ⟨(β 1).1, congrArg Subtype.val hβ₁⟩
    have hb : β 1 ∈ R e := ⟨d₀ e, hG₀ e⟩
    refine ⟨e, ?_⟩
    have hs : range β ⊆ R e :=
      (isPreconnected_range β.continuous).subset_isClopen (hc e) ⟨β 1, ⟨1,rfl⟩, hb⟩
    exact hs ⟨0,hβ₀⟩
  let ι := range R
  let idx (i : ι) : Fib := Classical.choose i.2
  have hidx (i : ι) : R (idx i) = i.1 := Classical.choose_spec i.2
  have hfi : Finite ι := (finite_range R).to_subtype
  refine ⟨ι, hfi, N ∘ idx, G ∘ idx, fun i => hN _, fun i => hGop _,
    fun i => hG _, ?_, ?_⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro z hz hy
    have hz' : p z ∈ puncturedUnitDisc := by
      obtain ⟨w,rfl⟩ := hz
      change p (G (idx i) w) ∈ puncturedUnitDisc
      rw [hG (idx i) w]
      exact (pow_mem_puncturedUnitDisc_iff (hN (idx i)) _).mpr w.2
    let w : E' := ⟨z,hz'⟩
    have hw : (R (idx i) ∩ R (idx j)).Nonempty := ⟨w,hz,hy⟩
    have he₁ := (hconn (idx i)).subset_isClopen (hc (idx j)) hw
    have he₂ := (hconn (idx j)).subset_isClopen (hc (idx i))
      ⟨w,hy,hz⟩
    exact hij (Subtype.ext ((hidx i).symm.trans ((Subset.antisymm he₁ he₂).trans (hidx j))))
  · ext z
    constructor
    · intro hz
      obtain ⟨i,w,rfl⟩ := mem_iUnion.mp hz
      change p (G (idx i) w) ∈ puncturedUnitDisc
      rw [hG (idx i) w]
      exact (pow_mem_puncturedUnitDisc_iff (hN (idx i)) _).mpr w.2
    · intro hz
      obtain ⟨e,he⟩ := hcover ⟨z,hz⟩
      let i : ι := ⟨R e, e, rfl⟩
      refine mem_iUnion.mpr ⟨i,?_⟩
      change (⟨z, hz⟩ : E') ∈ R (idx i)
      rw [hidx i]
      exact he

end HITW.Section3
