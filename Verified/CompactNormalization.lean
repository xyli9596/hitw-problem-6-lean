import Verified.Section3
import Verified.ReciprocalDifferential
import Verified.BinomialBranch

/-! An alternative to the divisor-degree input in Section 3. -/

open Filter Polynomial Set
open scoped Topology

namespace HITW.Section3

/-- The compact normalized function surface in local coordinates. The last
fields identify the chartwise ratio on a dense regular locus. No canonical
divisor, genus, or bound on the sum of its orders is part of this input. -/
structure CompactNormalizedCharts (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ) where
  Surface : Type
  topology : TopologicalSpace Surface
  compact : @CompactSpace Surface topology
  hausdorff : @T2Space Surface topology
  locallyConnected : @LocallyConnectedSpace Surface topology
  param : Surface → ℂ → Surface
  param_zero : ∀ p, param p 0 = p
  map_nhds : ∀ p, map (param p) (𝓝 (0 : ℂ)) = @nhds Surface topology p
  map_punctured_nhds : ∀ p,
    map (param p) (𝓝[≠] (0 : ℂ)) = @nhdsWithin Surface topology p {p}ᶜ
  z : Surface → ℂ → ℂ
  x : Surface → ℂ → ℂ
  z_meromorphic : ∀ p, MeromorphicAt (z p) 0
  x_meromorphic : ∀ p, MeromorphicAt (x p) 0
  x_not_zero_germ : ∀ p, meromorphicOrderAt (x p) 0 ≠ ⊤
  over_infinity :
    ∃ p, ∃ k : ℤ, k < 0 ∧ meromorphicOrderAt (z p) 0 = (k : WithTop ℤ)
  equation : ∀ p, ∀ᶠ s in 𝓝[≠] (0 : ℂ), P.eval₂ (evalRingHom (z p s)) (x p s) = 0
  injective : ∀ p, ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (z p s, x p s)) (U \ {0})
  regular : Set Surface
  dense_regular : @Dense Surface topology regular
  regular_ratio : Surface → ℂ
  continuous_ratio :
    (∀ p, ¬ (0 < meromorphicOrderAt (ReciprocalDifferential.eta Q (z p) (x p)) 0 ∧
      meromorphicOrderAt (ReciprocalDifferential.eta Q (z p) (x p)) 0 ≠ ⊤)) →
    @ContinuousOn Surface ℂ topology _ regular_ratio regular
  identifies_ratio : ∀ p, ∀ᶠ s in 𝓝[≠] (0 : ℂ), param p s ∈ regular ∧
    regular_ratio (param p s) = ReciprocalDifferential.ratio Q (z p) (x p) s

/-- A compact normalization yields the required local branch by the maximum
modulus principle for the ratio `dz / (dx/x - d(Q ∘ z))`. -/
theorem branch_of_compact_normalization {P : Polynomial (Polynomial ℂ)} {Q : Polynomial ℂ}
    (hQ : 2 ≤ Q.natDegree) (d : CompactNormalizedCharts P Q) :
    Nonempty (Branch (edgeEquation P Q)) := by
  let := d.topology
  let := d.compact
  let := d.locallyConnected
  exact ReciprocalDifferential.exists_branch_of_compact_regular_locus P Q hQ
    d.param d.param_zero d.map_nhds d.map_punctured_nhds d.z d.x
    d.z_meromorphic d.x_meromorphic d.x_not_zero_germ
    d.over_infinity d.equation d.injective
    d.regular d.dense_regular d.regular_ratio d.continuous_ratio d.identifies_ratio

/-- The exponent-difference clause only needs the analytic normalization
with coherent charts. A canonical-divisor degree formula is unnecessary. -/
theorem exponent_difference_bound_of_compact_normalization
    (normalize : ∀ (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
        (H : Polynomial (RatFunc ℂ)),
      H.Monic → Irreducible H → H ∣ overRationalFunction P → H.coeff 0 ≠ 0 →
      2 ≤ Q.natDegree → Nonempty (CompactNormalizedCharts P Q))
    (f A B : ℂ → ℂ) {m : ℕ} (Pf Qf : Fin m → Polynomial ℂ)
    (hA : ExponentialPolynomial A) (hB : ExponentialPolynomial B)
    (hnf : normalized Pf Qf) (hf : f = expSum Pf Qf) (hne : f ≠ 0)
    (heq : SolvesSecondOrder f A B) : ∀ i j, (Qf i - Qf j).natDegree ≤ 1 := by
  intro i j
  by_contra h
  have hhigh : 2 ≤ (Qf i - Qf j).natDegree := by omega
  obtain ⟨n, PA, QA, hnA, rfl⟩ := hA
  obtain ⟨k, PB, QB, hnB, rfl⟩ := hB
  subst f
  obtain ⟨r, C, ⟨d⟩⟩ :=
    Presentation.exists_edge_degeneration_of_expSum Qf QA QB Pf PA PB hnf hnA hnB
      hne heq ⟨i, j, hhigh⟩
  obtain ⟨H, hHm, hHi, hHd, _, hH₀⟩ :=
    exists_algebraic_factor _ d.const_ne (d.degree.symm ▸ d.edge.positive_length)
  obtain ⟨c⟩ := normalize _ _ H hHm hHi hHd hH₀ d.edge.direction_degree
  obtain ⟨b⟩ := branch_of_compact_normalization d.edge.direction_degree c
  exact no_branch_of_edge_result d b

/-- A nonzero rational root of the edge polynomial suffices for a
contradiction, without any compact normalization hypothesis. -/
theorem no_rational_root_of_edge_result {G ι : Type*} [AddCommGroup G] [Fintype ι]
    {m : ℕ} {B : Module.Basis ι ℤ G} {E : G →+ Polynomial ℂ}
    {P : Fin m → Polynomial ℂ} {Q : Fin m → G} (d : NewtonEdge.Result B E P Q)
    {r : RatFunc ℂ} (hr : r ≠ 0) :
    (d.edge.polynomial P).eval₂ (algebraMap (Polynomial ℂ) (RatFunc ℂ)) r ≠ 0 := by
  intro h
  obtain ⟨b⟩ := RationalBranch.branch_of_ratFunc_root (d.edge.polynomial P) (E d.edge.u)
    d.edge.direction_degree r hr h
  exact no_branch_of_edge_result d b

/-- An unconditional instance of the exponent bound when the solution has
exactly two exponential terms. Its selected edge polynomial is binomial. -/
theorem exponent_difference_bound_two_terms
    (f A B : ℂ → ℂ) (Pf Qf : Fin 2 → Polynomial ℂ)
    (hA : ExponentialPolynomial A) (hB : ExponentialPolynomial B)
    (hnf : normalized Pf Qf) (hf : f = expSum Pf Qf) (hne : f ≠ 0)
    (heq : SolvesSecondOrder f A B) : ∀ i j, (Qf i - Qf j).natDegree ≤ 1 := by
  classical
  intro i j
  by_contra h
  have hhigh : 2 ≤ (Qf i - Qf j).natDegree := by omega
  obtain ⟨n, PA, QA, hnA, rfl⟩ := hA
  obtain ⟨k, PB, QB, hnB, rfl⟩ := hB
  subst f
  obtain ⟨r, C, ⟨d⟩⟩ :=
    Presentation.exists_edge_degeneration_of_expSum Qf QA QB Pf PA PB hnf hnA hnB
      hne heq ⟨i, j, hhigh⟩
  let a := d.edge.start
  let b := d.edge.finish
  have hab : a ≠ b := by
    intro he
    have hdeg := d.edge.endpoint_degree
    change 2 ≤ (Qf b - Qf a).natDegree at hdeg
    rw [he, sub_self] at hdeg
    simp at hdeg
  have ha : a ∈ d.edge.indices := by simp [a, NewtonEdge.Data.indices]
  have hb : b ∈ d.edge.indices := by
    simp [b, NewtonEdge.Data.indices, d.edge.endpoint, d.edge.annihilates]
  have hidx : d.edge.indices = {a,b} := by
    ext j
    have hj : j = a ∨ j = b := by
      apply or_iff_not_imp_left.mpr
      intro hj
      apply Fin.ext
      have he₁ : a.val ≠ b.val := fun h => hab (Fin.ext h)
      have he₂ : j.val ≠ a.val := fun h => hj (Fin.ext h)
      have ha' := a.isLt
      have hb' := b.isLt
      have hj' := j.isLt
      omega
    rcases hj with rfl | rfl
    · simpa using ha
    · simpa using hb
  have h₀ : d.edge.step a = 0 := by simp [a, NewtonEdge.Data.step]
  have h₁ : d.edge.step b = d.edge.length := by
    simp [b, NewtonEdge.Data.step, d.edge.endpoint, d.edge.primitive]
  have hP : d.edge.polynomial Pf =
      Polynomial.C (Pf b) * Polynomial.X ^ d.edge.length - Polynomial.C (-Pf a) := by
    rw [NewtonEdge.Data.polynomial, Degeneration.edgePolynomial, hidx,
      Finset.sum_pair hab, h₀, h₁]
    simp [C_mul_X_pow_eq_monomial, add_comm]
  have hb' := RationalBranch.branch_of_binomial (-Pf a) (Pf b) (d.edge.u : Polynomial ℂ)
    d.edge.positive_length (neg_ne_zero.mpr (hnf.1 a)) (hnf.1 b) d.edge.direction_degree
  rw [← hP] at hb'
  obtain ⟨br⟩ := hb'
  exact no_branch_of_edge_result d br

end HITW.Section3
