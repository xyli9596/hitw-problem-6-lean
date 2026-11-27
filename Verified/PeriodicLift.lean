import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Dynamics.PeriodicPts.Lemmas

open Function

namespace HITW.Section3

/-- Precomposing lifts with a base-preserving homeomorphism permutes their
finite fiber. Consequently a single iterate fixes every lift. -/
theorem exists_common_period_for_finite_cover_lifts
    {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} {S : Set X} (hp : IsCoveringMapOn p S)
    (f : C(A, X)) (hf : ∀ a, f a ∈ S) (a₀ : A)
    [Finite {e : E // p e = f a₀}]
    (τ : A ≃ₜ A) (hτ : ∀ a, f (τ a) = f a) :
    ∃ N : ℕ, 0 < N ∧ ∀ e : E, p e = f a₀ →
      ∃ g : C(A, E), g a₀ = e ∧ p ∘ g = f ∧ ∀ a, g (τ^[N] a) = g a := by
  let L := {g : C(A, E) // p ∘ g = f}
  let val : L → {e : E // p e = f a₀} :=
    fun g => ⟨g.1 a₀, congrFun g.2 a₀⟩
  have hv : Injective val := by
    intro g k h
    obtain ⟨G, hG, hu⟩ := hp.existsUnique_continuousMap_lifts f (e₀ := g.1 a₀)
      (congrFun g.2 a₀) hf
    have hg : g.1 = G := hu _ ⟨rfl, g.2⟩
    have hk : k.1 = G := hu _ ⟨(congrArg Subtype.val h).symm, k.2⟩
    exact Subtype.ext (hg.trans hk.symm)
  let : Finite L := Finite.of_injective _ hv
  let cm : C(A, A) := ⟨τ, τ.continuous⟩
  let cm' : C(A, A) := ⟨τ.symm, τ.symm.continuous⟩
  have hτ' (a : A) : f (τ.symm a) = f a := by
    simpa using (hτ (τ.symm a)).symm
  let shift : Equiv.Perm L := {
    toFun := fun g => ⟨g.1.comp cm, funext fun a =>
      (congrFun g.2 (τ a)).trans (hτ a)⟩
    invFun := fun g => ⟨g.1.comp cm', funext fun a =>
      (congrFun g.2 (τ.symm a)).trans (hτ' a)⟩
    left_inv := by
      intro g
      apply Subtype.ext
      ext a
      change g.1 (τ (τ.symm a)) = g.1 a
      rw [τ.apply_symm_apply]
    right_inv := by
      intro g
      apply Subtype.ext
      ext a
      change g.1 (τ.symm (τ a)) = g.1 a
      rw [τ.symm_apply_apply] }
  have hiter (n : ℕ) (g : L) (a : A) : ((shift ^ n) g).1 a = g.1 (τ^[n] a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply]
      change ((shift ^ n) g).1 (τ a) = _
      exact ih (τ a)
  refine ⟨orderOf shift, orderOf_pos shift, ?_⟩
  intro e he
  obtain ⟨g, hg, _⟩ := hp.existsUnique_continuousMap_lifts f he hf
  let G : L := ⟨g, hg.2⟩
  refine ⟨g, hg.1, hg.2, ?_⟩
  intro a
  have h := hiter (orderOf shift) G a
  rw [pow_orderOf_eq_one] at h
  exact h.symm

/-- Each lift has a least positive period under the deck shift, and equality
at any single point detects divisibility by that period. -/
theorem exists_minimal_period_for_finite_cover_lift
    {A E X : Type*} [TopologicalSpace A] [TopologicalSpace E] [TopologicalSpace X]
    [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {p : E → X} {S : Set X} (hp : IsCoveringMapOn p S)
    (f : C(A, X)) (hf : ∀ a, f a ∈ S) (a₀ : A)
    [Finite {e : E // p e = f a₀}]
    (τ : A ≃ₜ A) (hτ : ∀ a, f (τ a) = f a)
    (e : E) (he : p e = f a₀) :
    ∃ (g : C(A, E)) (N : ℕ), 0 < N ∧
      g a₀ = e ∧ p ∘ g = f ∧ ∀ n a, g (τ^[n] a) = g a ↔ N ∣ n := by
  let L := {g : C(A, E) // p ∘ g = f}
  have hinj (a : A) : Injective (fun g : L => g.1 a) := by
    intro g k h
    obtain ⟨G, hG, hu⟩ := hp.existsUnique_continuousMap_lifts f (e₀ := g.1 a)
      (congrFun g.2 a) hf
    have hg : g.1 = G := hu _ ⟨rfl, g.2⟩
    have hk : k.1 = G := hu _ ⟨h.symm, k.2⟩
    exact Subtype.ext (hg.trans hk.symm)
  let cm : C(A, A) := ⟨τ, τ.continuous⟩
  let shift : L → L := fun g => ⟨g.1.comp cm,
    funext fun a => (congrFun g.2 (τ a)).trans (hτ a)⟩
  have hiter (n : ℕ) (g : L) (a : A) : (shift^[n] g).1 a = g.1 (τ^[n] a) := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply]
      change (shift^[n] g).1 (τ a) = _
      exact ih (τ a)
  obtain ⟨M, hM, hall⟩ := exists_common_period_for_finite_cover_lifts hp f hf a₀ τ hτ
  obtain ⟨g, hge, hgp, hper⟩ := hall e he
  let G : L := ⟨g, hgp⟩
  have hm : IsPeriodicPt shift M G := hinj a₀ ((hiter M G a₀).trans (hper a₀))
  refine ⟨g, minimalPeriod shift G, hm.minimalPeriod_pos hM, hge, hgp, ?_⟩
  intro n a
  rw [← isPeriodicPt_iff_minimalPeriod_dvd]
  exact ⟨fun h => hinj a ((hiter n G a).trans h),
    fun h => (hiter n G a).symm.trans (congrArg (fun k : L => k.1 a) h)⟩

end HITW.Section3
