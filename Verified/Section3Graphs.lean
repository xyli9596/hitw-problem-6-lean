import Verified.Section3Domains
import Verified.BranchContradiction
import Verified.SimpleCover
import Verified.RootGraphs

/-! From simple perturbation zeros to finitely many analytic limit graphs. -/

open Filter Topology Set Metric

namespace HITW.Section3

private theorem graphs_on_disks (F : ℂ × ℂ → ℂ) (a b : ℂ) (r ρ : ℝ) (hρ : 0 < ρ)
    (hA : ∀ p ∈ closedBall a r ×ˢ closedBall b ρ, AnalyticAt ℂ F p)
    (hboundary : ∀ w ∈ ball b ρ, ∀ z ∈ sphere a r, F (z,w) ≠ 0)
    (hS : ∀ z ∈ closedBall a r, ∀ w ∈ ball b ρ, F (z,w) = 0 →
      analyticOrderAt (fun x => F (x,w)) z = 1) :
    ∃ (m : ℕ) (g : Fin m → ℂ → ℂ),
      (∀ j, AnalyticOnNhd ℂ (g j) (ball b ρ)) ∧
      (∀ w ∈ ball b ρ, ∀ z, z ∈ closedBall a r ∧ F (z,w) = 0 ↔ ∃ j, g j w = z) ∧
      ∀ w ∈ ball b ρ, Function.Injective (fun j => g j w) := by
  obtain ⟨m, g, hg, hroot, hinj⟩ := SimpleCover.simple_zeros_global_graphs
    (F := F) (U := closedBall a r) (V := closedBall b ρ) (Vₒ := ball b ρ)
    (mem_ball_self hρ) (isCompact_closedBall _ _) (isCompact_closedBall _ _)
    isOpen_ball (convex_ball _ _) ball_subset_closedBall
    (fun p hp => (hA p hp).continuousAt.continuousWithinAt)
    (by
      intro p hp hw
      have hpc : p.1 ∈ closedBall a r := hp.1.1
      apply ball_subset_interior_closedBall
      rw [← ball_union_sphere] at hpc
      exact hpc.resolve_right (fun hs => hboundary p.2 hw p.1 hs hp.2))
    (fun p hp _ => hA p hp.1)
    (by
      intro p hp hw
      have hsa : AnalyticAt ℂ (fun z : ℂ => F (z,p.2)) p.1 :=
        AnalyticAt.comp (f := fun z : ℂ => (z,p.2)) (hA p hp.1)
          (analyticAt_id.prod analyticAt_const)
      exact SimpleCover.deriv_ne_zero_of_order_one hsa hp.2 (hS p.1 hp.1.1 p.2 hw hp.2))
  refine ⟨m, g, hg, ?_, hinj⟩
  intro w hw z
  simpa [SimpleCover.rootSet, ball_subset_closedBall hw] using hroot w hw z

private theorem card_of_enumerations {m n : ℕ} (f : Fin m → ℂ) (g : Fin n → ℂ)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : ∀ z, (∃ i, f i = z) ↔ ∃ j, g j = z) : m = n := by
  classical
  let e₁ := Equiv.ofInjective f hf
  let e₂ := Equiv.ofInjective g hg
  have hr : range f = range g := Set.ext hfg
  let e := e₁.trans ((Equiv.setCongr hr).trans e₂.symm)
  simpa using Fintype.card_congr e

private theorem positive_sequence_in_tangent_disk {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ t : ℕ → ℂ, Tendsto t atTop (𝓝 0) ∧
      ∀ n, t n ∈ ball (↑(ρ / 2) : ℂ) (ρ / 2) := by
  let a : ℝ := ρ / 2
  let q : ℝ := 1 / 2
  have ha : 0 < a := half_pos hρ
  have hq : 0 < q := by norm_num [q]
  have hq' : q < 1 := by norm_num [q]
  let t := fun n : ℕ => (↑(a * q ^ n) : ℂ)
  refine ⟨t, ?_, ?_⟩
  · have hreal : Tendsto (fun n : ℕ => a * q ^ n) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').const_mul a
    simpa [t, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  · intro n
    have hpos : 0 < a * q ^ n := mul_pos ha (pow_pos hq _)
    have hle : a * q ^ n ≤ a := mul_le_of_le_one_right ha.le (pow_le_one₀ hq.le hq'.le)
    change dist (↑(a * q ^ n) : ℂ) (↑a : ℂ) < a
    rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith

/-- The complete analytic half of Section 3.4: all nearby limit zeros lie
on finitely many analytic graphs. The common root count comes from lifting
over a second disk in the `t` variable tangent to zero. -/
theorem localGraphs_of_simple_perturbations (H : ℂ → ℂ × ℂ → ℂ) (z₀ w₀ : ℂ)
    (hw₀ : w₀ ≠ 0)
    (hA : ∀ p : ℂ × (ℂ × ℂ), p.2.2 ≠ 0 →
      AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => H x.1 x.2) p)
    (hU : ∀ K : Set (ℂ × ℂ), IsCompact K → (∀ zw ∈ K, zw.2 ≠ 0) →
      TendstoUniformlyOn H (H 0) (𝓝 0) K)
    (hS : ∀ t w z : ℂ, t ≠ 0 → w ≠ 0 → H t (z,w) = 0 →
      analyticOrderAt (fun x => H t (x,w)) z = 1)
    (hN : ∀ w : ℂ, w ≠ 0 → (fun z : ℂ => H 0 (z,w)) ≠ 0) :
    LocalGraphs (H 0) z₀ w₀ := by
  obtain ⟨r, ρ, hr, hρ, hρw, _, hboundary⟩ := exists_root_cylinder H z₀ w₀ hw₀ hA (hN w₀ hw₀)
  let U := ball z₀ r
  let V := ball w₀ ρ
  let c : ℂ := ↑(ρ / 2)
  have hc : ‖c‖ = ρ / 2 := by simpa [c] using hρ.le
  have hW {w : ℂ} (hw : w ∈ closedBall w₀ ρ) : w ≠ 0 := by
    intro h
    subst w
    exact hρw.not_ge (by simpa [dist_eq_norm] using hw)
  have ht₀ {t : ℂ} (ht : t ∈ ball c (ρ / 2)) : t ≠ 0 := by
    intro h
    subst t
    have he : dist (0 : ℂ) c < ρ / 2 := ht
    rw [dist_zero_left, hc] at he
    exact lt_irrefl _ he
  have htρ {t : ℂ} (ht : t ∈ ball c (ρ / 2)) : t ∈ ball (0 : ℂ) ρ := by
    have ht' : dist t c < ρ / 2 := ht
    have he : dist t (0 : ℂ) ≤ dist t c + ρ / 2 := by
      calc
        _ ≤ dist t c + dist c (0 : ℂ) := dist_triangle t c 0
        _ = _ := by rw [dist_zero_right, hc]
    exact he.trans_lt (by linarith)
  have hsA (t z w : ℂ) (hw : w ≠ 0) : AnalyticAt ℂ (fun x : ℂ => H t (x,w)) z :=
    AnalyticAt.comp (f := fun x : ℂ => (t,(x,w))) (hA (t,(z,w)) hw)
      (analyticAt_const.prod (analyticAt_id.prod analyticAt_const))
  obtain ⟨M, k, _, hk, hkInj⟩ := graphs_on_disks
    (fun p : ℂ × ℂ => H p.2 (p.1,w₀)) z₀ c r (ρ / 2) (half_pos hρ)
    (by
      intro p _
      exact AnalyticAt.comp (f := fun q : ℂ × ℂ => (q.2,(q.1,w₀)))
        (hA (p.2,(p.1,w₀)) hw₀) (analyticAt_snd.prod (analyticAt_fst.prod analyticAt_const)))
    (fun t ht z hz => hboundary t (htρ ht) w₀ (mem_closedBall_self hρ.le) z hz)
    (fun z _ t ht he => hS t w₀ z (ht₀ ht) hw₀ he)
  obtain ⟨t, ht, htd⟩ := positive_sequence_in_tangent_disk hρ
  have hg (n : ℕ) := graphs_on_disks (H (t n)) z₀ w₀ r ρ hρ
    (by
      intro p hp
      exact AnalyticAt.comp (f := fun q : ℂ × ℂ => (t n,q))
        (hA (t n,p) (hW hp.2)) (analyticAt_const.prod analyticAt_id))
    (fun w hw z hz => hboundary (t n) (htρ (htd n)) w (ball_subset_closedBall hw) z hz)
    (fun z _ w hw he => hS (t n) w z (ht₀ (htd n)) (hW (ball_subset_closedBall hw)) he)
  choose m g hgA hgroot hginj using hg
  have hm (n : ℕ) : m n = M := by
    refine card_of_enumerations (fun j => g n j w₀) (fun j => k j (t n))
      (hginj n w₀ (mem_ball_self hρ)) (hkInj (t n) (htd n)) ?_
    intro z
    exact (hgroot n w₀ (mem_ball_self hρ) z).symm.trans (hk (t n) (htd n) z)
  let root := fun n (j : Fin M) => g n (Fin.cast (hm n).symm j)
  have hroot (n : ℕ) (w : ℂ) (hw : w ∈ V) (z : ℂ) :
      z ∈ closedBall z₀ r ∧ H (t n) (z,w) = 0 ↔ ∃ j, root n j w = z := by
    rw [hgroot n w hw z]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨Fin.cast (hm n) j, by simpa [root] using hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨Fin.cast (hm n).symm j, hj⟩
  obtain ⟨l, hlA, hlroot⟩ := RootGraphs.exists_limit_graphs
    (U := U) (V := V) (F := fun n z w => H (t n) (z,w)) (f := fun z w => H 0 (z,w))
    isOpen_ball isOpen_ball root (fun n j => hgA n (Fin.cast (hm n).symm j))
    (by
      refine ⟨r + ‖z₀‖, ?_⟩
      intro n j w hw
      have hz : root n j w ∈ closedBall z₀ r := ((hroot n w hw _).mpr ⟨j,rfl⟩).1
      have htri := dist_triangle (root n j w) z₀ 0
      rw [dist_zero_right, dist_zero_right] at htri
      exact htri.trans (add_le_add_left (mem_closedBall.mp hz) _))
    (by
      intro n z hz w hw he
      obtain ⟨j, hj⟩ := (hroot n w hw z).mp ⟨ball_subset_closedBall hz, he⟩
      exact ⟨j, hj.symm⟩)
    (fun n w hw z _ => (hsA (t n) z w (hW (ball_subset_closedBall hw))).differentiableAt.differentiableWithinAt)
    (fun w hw z _ => hsA 0 z w (hW (ball_subset_closedBall hw)))
    (fun w hw => hN w (hW (ball_subset_closedBall hw)))
    (fun w hw => slice_tendstoLocallyUniformly hU t ht isOpen_ball (hW (ball_subset_closedBall hw)))
  exact ⟨U, ball_mem_nhds _ hr, V, ball_mem_nhds _ hρ, M, l, hlA, hlroot⟩

end HITW.Section3
