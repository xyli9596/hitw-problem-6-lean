import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Topology.UniformSpace.UniformConvergence

open Filter Topology
open scoped BigOperators

namespace HITW.Analytic

/-- Section 2: at `t = 0`, a finite normalized weighted sum retains exactly
    the terms of weight zero. The coefficients can already include `z` and `w`. -/
theorem finite_weight_limit {ι : Type*} (S : Finset ι) (n : ι → ℕ) (c : ι → ℂ) :
    Tendsto (fun t : ℂ => ∑ i ∈ S, t ^ n i * c i) (𝓝 0)
      (𝓝 (∑ i ∈ S.filter (fun i => n i = 0), c i)) := by
  classical
  have hc : Continuous (fun t : ℂ => ∑ i ∈ S, t ^ n i * c i) := by
    fun_prop
  have hzero : (∑ i ∈ S, (0 : ℂ) ^ n i * c i) =
      ∑ i ∈ S.filter (fun i => n i = 0), c i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : n i = 0 <;> simp [h]
  simpa only [hzero] using hc.tendsto 0

/-- The same limit is uniform on compact parameter sets when the coefficient
    functions are continuous there. `T` is a compact neighbourhood of `0`. -/
theorem finite_weight_uniform {ι X : Type*} [UniformSpace X]
    (S : Finset ι) (n : ι → ℕ) (c : ι → X → ℂ)
    (K : Set X) (hK : IsCompact K) (hc : ∀ i ∈ S, ContinuousOn (c i) K)
    (T : Set ℂ) (hT : IsCompact T) (hT0 : T ∈ 𝓝 0) :
    TendstoUniformlyOn (fun t x => ∑ i ∈ S, t ^ n i * c i x)
      (fun x => ∑ i ∈ S.filter (fun i => n i = 0), c i x) (𝓝 0) K := by
  classical
  let F : ℂ → X → ℂ := fun t x => ∑ i ∈ S, t ^ n i * c i x
  have hF : ContinuousOn (Function.uncurry F) (T ×ˢ K) := by
    apply continuousOn_finsetSum
    intro i hi
    apply ContinuousOn.mul
    · exact (continuous_fst.pow (n i)).continuousOn
    · exact (hc i hi).comp continuous_snd.continuousOn (by
        intro p hp
        exact hp.2)
  have hu : UniformContinuousOn (Function.uncurry F) (T ×ˢ K) :=
    (hT.prod hK).uniformContinuousOn_of_continuous hF
  have ht := UniformContinuousOn.tendstoUniformlyOn (F := F) hu (mem_of_mem_nhds hT0)
  rw [nhdsWithin_eq_nhds.mpr hT0] at ht
  have hzero : F 0 = fun x => ∑ i ∈ S.filter (fun i => n i = 0), c i x := by
    funext x
    dsimp [F]
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : n i = 0 <;> simp [h]
  simpa only [hzero] using ht

/-- Section 2, edge selection after graph connectivity: a path between
    unequal vertex values contains an edge with unequal values. -/
theorem path_has_value_changing_edge {V A : Type*} (G : SimpleGraph V)
    (L : V → A) {v w : V} (path : G.Reachable v w) (h : L v ≠ L w) :
    ∃ a b, G.Adj a b ∧ L a ≠ L b := by
  obtain ⟨p⟩ := path
  induction p with
  | nil => exact (h rfl).elim
  | @cons u v w huv p ih =>
      by_cases h₁ : L u = L v
      · exact ih (fun h₂ => h (h₁.trans h₂))
      · exact ⟨u, v, huv, h₁⟩

/-- The divisor arithmetic in the branching lemma: a total order at least
    `-2` and one pole of order at least three force a zero. This does not
    establish the compact-surface differential order formula. -/
theorem large_pole_forces_zero {ι : Type*} (S : Finset ι) (ord : ι → ℤ)
    (p : ι) (hp : p ∈ S) (hpole : ord p ≤ -3)
    (htotal : -2 ≤ ∑ i ∈ S, ord i) : ∃ i ∈ S, 0 < ord i := by
  classical
  by_contra h
  have hle : ∀ i ∈ S, ord i ≤ 0 := by
    intro i hi
    exact le_of_not_gt (fun hpos => h ⟨i, hi, hpos⟩)
  have hrest : (∑ i ∈ S.erase p, ord i) ≤ 0 :=
    Finset.sum_nonpos (fun i hi => hle i (Finset.mem_of_mem_erase hi))
  have heq := Finset.sum_erase_add S ord hp
  linarith

/-- Section 3: a branch contained in one graph cannot have two different
    parameters over one value of `w` when `(z,w)` is injective. -/
theorem graph_contradicts_branch {S Z W : Type*} (z : S → Z) (w : S → W)
    (g : W → Z) (hinj : Function.Injective (fun s => (z s, w s)))
    (hgraph : ∀ s, z s = g (w s)) : Function.Injective w := by
  intro s₁ s₂ h
  apply hinj
  apply Prod.ext
  · calc
      z s₁ = g (w s₁) := hgraph s₁
      _ = g (w s₂) := congrArg g h
      _ = z s₂ := (hgraph s₂).symm
  · exact h

/-- Section 3, fixed-limit-root step: if finitely many analytic factors
    have zero product on a connected parameter disk, one factor vanishes
    throughout the disk. -/
theorem analytic_product_has_fixed_zero {ι : Type*} (S : Finset ι)
    (U : Set ℂ) (hU : IsPreconnected U) (hne : U.Nonempty)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) U)
    (hz : ∀ z ∈ U, ∏ i ∈ S, f i z = 0) :
    ∃ i ∈ S, ∀ z ∈ U, f i z = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      obtain ⟨z, hzU⟩ := hne
      simpa using hz z hzU
  | @insert a S ha ih =>
      have hfa : AnalyticOnNhd ℂ (f a) U := hf a (Finset.mem_insert_self a S)
      have hfS : ∀ i ∈ S, AnalyticOnNhd ℂ (f i) U := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hp : AnalyticOnNhd ℂ (fun z => ∏ i ∈ S, f i z) U :=
        S.analyticOnNhd_fun_prod hfS
      have hm : ∀ z ∈ U, f a z * (∏ i ∈ S, f i z) = 0 := by
        intro z hzU
        simpa [Finset.prod_insert, ha] using hz z hzU
      rcases AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero hfa hp hm hU with h | h
      · exact ⟨a, Finset.mem_insert_self a S, h⟩
      · obtain ⟨i, hi, hz'⟩ := ih hfS h
        exact ⟨i, Finset.mem_insert_of_mem hi, hz'⟩

end HITW.Analytic

#print axioms HITW.Analytic.finite_weight_limit
#print axioms HITW.Analytic.finite_weight_uniform
#print axioms HITW.Analytic.analytic_product_has_fixed_zero
#print axioms HITW.Analytic.graph_contradicts_branch
#print axioms HITW.Analytic.large_pole_forces_zero
#print axioms HITW.Analytic.path_has_value_changing_edge
