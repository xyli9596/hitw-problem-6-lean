import Verified.Section3Graphs
import Verified.Ramification
import Verified.ConstantRootBranch
import Verified.AlgebraicFactor

/-! Section 3, including the divisor-based proof with its global input. -/

open Filter Topology Set Polynomial
open scoped BigOperators Topology

namespace HITW.Section3

/-- The edge equation as a function of `(z,w)`. -/
noncomputable def edgeEquation (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ) (zw : ℂ × ℂ) : ℂ :=
  P.eval₂ (evalRingHom zw.1) (zw.2 * Complex.exp (Q.eval zw.1))

/-- Compact-surface input for Sections 3.1–3.3. The indices enumerate the
differential divisor's support. Each chart records the germs of the base
coordinate and the algebraic root, and the actual local order of the differential. -/
structure AlgebraicDifferentialData (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ) where
  count : ℕ
  genus : ℕ
  z : Fin count → ℂ → ℂ
  x : Fin count → ℂ → ℂ
  order : Fin count → ℤ
  z_meromorphic : ∀ i, MeromorphicAt (z i) 0
  x_meromorphic : ∀ i, MeromorphicAt (x i) 0
  x_not_identically_zero : ∀ i, meromorphicOrderAt (x i) 0 ≠ ⊤
  over_infinity : ∃ i, ∃ k : ℤ, k < 0 ∧ meromorphicOrderAt (z i) 0 = (k : WithTop ℤ)
  local_order : ∀ i,
    meromorphicOrderAt (logDeriv (x i) - deriv (fun s => Q.eval (z i s))) 0 =
      (order i : WithTop ℤ)
  total : (∑ i, order i) = 2 * (genus : ℤ) - 2
  equation : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    P.eval₂ (evalRingHom (z i s)) (x i s) = 0
  injective : ∀ i, ∃ U ∈ 𝓝 (0 : ℂ), Set.InjOn (fun s => (z i s, x i s)) (U \ {0})

/-- The compact-surface chart and divisor data give the branch of Lemma 3.1.
The local pole computations and the choice of the critical chart are proved. -/
theorem branch_of_algebraic_differential_data {P : Polynomial (Polynomial ℂ)}
    {Q : Polynomial ℂ} (hQ : 2 ≤ Q.natDegree) (d : AlgebraicDifferentialData P Q) :
    Nonempty (Branch (edgeEquation P Q)) := by
  have htot : -2 ≤ ∑ i, d.order i := by
    rw [d.total]
    have h : 0 ≤ (d.genus : ℤ) := by positivity
    omega
  refine Ramification.exists_branch_of_divisor_data P Q hQ
    Finset.univ d.z d.x d.order
    (fun i _ => d.z_meromorphic i) (fun i _ => d.x_meromorphic i)
    (fun i _ => d.x_not_identically_zero i) ?_
    (fun i _ => d.local_order i) htot (fun i _ => d.equation i) (fun i _ => d.injective i)
  obtain ⟨i, k, hk, he⟩ := d.over_infinity
  exact ⟨i, Finset.mem_univ i, k, hk, he⟩

/-- Apply the analytic root-graph theorem to a normalized edge degeneration. -/
theorem localGraphs_of_edge_result {G ι : Type*} [AddCommGroup G] [Fintype ι] {m : ℕ}
    {B : Module.Basis ι ℤ G} {E : G →+ Polynomial ℂ}
    {P : Fin m → Polynomial ℂ} {Q : Fin m → G} (d : NewtonEdge.Result B E P Q)
    (z₀ w₀ : ℂ) (hw₀ : w₀ ≠ 0) :
    LocalGraphs (d.edge.family P 0) z₀ w₀ := by
  refine localGraphs_of_simple_perturbations _ z₀ w₀ hw₀ d.analytic d.uniform ?_ d.nonzero_slice
  intro t w z ht hw hz
  exact d.simple (Units.mk0 t ht) (Units.mk0 w hw) z hz

/-- The branched edge equation is incompatible with the simple perturbations
produced in Section 2. -/
theorem no_branch_of_edge_result {G ι : Type*} [AddCommGroup G] [Fintype ι] {m : ℕ}
    {B : Module.Basis ι ℤ G} {E : G →+ Polynomial ℂ}
    {P : Fin m → Polynomial ℂ} {Q : Fin m → G} (d : NewtonEdge.Result B E P Q)
    (b : Branch (edgeEquation (d.edge.polynomial P) (E d.edge.u))) : False := by
  have hw : ∀ᶠ s in 𝓝 (0 : ℂ), b.w s ≠ 0 :=
    b.analytic_w.continuousAt.eventually_ne b.w_ne
  let b' : Branch (d.edge.family P 0) :=
    { z := b.z
      w := b.w
      analytic_z := b.analytic_z
      analytic_w := b.analytic_w
      w_ne := b.w_ne
      zero := by
        filter_upwards [b.zero, hw] with s hs hn
        exact (d.edge.limit_zero_iff P (b.z s) (b.w s) hn).mpr hs
      injective_pair := b.injective_pair
      degree := b.degree
      degree_ge := b.degree_ge
      order_eq := b.order_eq }
  exact Ramification.not_localGraphs_of_branch b'
    (localGraphs_of_edge_result d (b.z 0) (b.w 0) b.w_ne)

/-- The constant-root case of the branched-edge obstruction has no
compact-surface hypothesis. -/
theorem no_constant_root_of_edge_result {G ι : Type*} [AddCommGroup G] [Fintype ι] {m : ℕ}
    {B : Module.Basis ι ℤ G} {E : G →+ Polynomial ℂ}
    {P : Fin m → Polynomial ℂ} {Q : Fin m → G} (d : NewtonEdge.Result B E P Q)
    {c : ℂ} (hc : c ≠ 0) :
    ¬ ∀ z : ℂ, (d.edge.polynomial P).eval₂ (evalRingHom z) c = 0 := by
  intro hz
  obtain ⟨b⟩ := branch_of_constant_root (d.edge.polynomial P) (E d.edge.u)
    d.edge.direction_degree c hc hz
  exact no_branch_of_edge_result d b

/-- The exponent-difference clause of Theorem 1.1, conditional on the
compact algebraic function surface data. The zero-count clause is separate. -/
theorem exponent_difference_bound_of_divisor_data
    (hglobal : ∀ (P : Polynomial (Polynomial ℂ)) (Q : Polynomial ℂ)
        (H : Polynomial (RatFunc ℂ)),
      H.Monic → Irreducible H → H ∣ overRationalFunction P → H.coeff 0 ≠ 0 →
      2 ≤ Q.natDegree → Nonempty (AlgebraicDifferentialData P Q))
    (f A B : ℂ → ℂ) {m : ℕ} (Pf Qf : Fin m → Polynomial ℂ)
    (hA : ExponentialPolynomial A) (hB : ExponentialPolynomial B)
    (hnf : normalized Pf Qf) (hf : f = expSum Pf Qf) (hne : f ≠ 0)
    (heq : SolvesSecondOrder f A B) : ∀ i j, ((Qf i) - (Qf j)).natDegree ≤ 1 := by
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
  obtain ⟨dd⟩ := hglobal _ _ H hHm hHi hHd hH₀ d.edge.direction_degree
  obtain ⟨b⟩ := branch_of_algebraic_differential_data d.edge.direction_degree dd
  exact no_branch_of_edge_result d b

end HITW.Section3
