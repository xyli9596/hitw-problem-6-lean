import Verified.NewtonEdge
import Verified.Degeneration

/-! The complete reduction from a large exponent difference to the edge family. -/

open Filter Topology
open scoped BigOperators

namespace HITW.NewtonEdge

open Polynomial Evaluation Degeneration
noncomputable section

variable {G ι : Type*} [AddCommGroup G] [Fintype ι] {m : ℕ}
variable {B : Module.Basis ι ℤ G} {E : G →+ Polynomial ℂ} {Q : Fin m → G}

/-- The indices of the terms retained by the degeneration. -/
def Data.indices (d : Data B E Q) : Finset (Fin m) :=
  Finset.univ.filter (fun i => d.a (Q i) = d.a (Q d.start))

/-- The lattice coordinate along the selected edge, starting at zero. -/
def Data.step (d : Data B E Q) (i : Fin m) : ℕ :=
  (d.b (Q i) - d.b (Q d.start)).toNat

theorem Data.step_spec (d : Data B E Q) (i : Fin m) (hi : i ∈ d.indices) :
    d.step i ≤ d.length ∧ Q i = Q d.start + d.step i • d.u := by
  obtain ⟨j, hj, hq, hb⟩ := d.lattice_steps i (Finset.mem_filter.mp hi).2
  have he : d.step i = j := by
    unfold Data.step
    rw [hb, add_sub_cancel_left, Int.toNat_natCast]
  rw [he]
  exact ⟨hj, hq⟩

/-- The coefficient of `x^j` is the original multiplier at the j-th lattice step. -/
def Data.polynomial (d : Data B E Q) (P : Fin m → Polynomial ℂ) :
    Polynomial (Polynomial ℂ) :=
  edgePolynomial d.indices P d.step

theorem Data.polynomial_endpoints (d : Data B E Q) (P : Fin m → Polynomial ℂ)
    (hQ : Function.Injective Q) :
    (d.polynomial P).coeff 0 = P d.start ∧ (d.polynomial P).coeff d.length = P d.finish := by
  have hinj : Set.InjOn d.step (↑d.indices : Set (Fin m)) := by
    intro i hi j hj h
    apply hQ
    rw [(d.step_spec i hi).2, (d.step_spec j hj).2, h]
  have hs₀ : d.start ∈ d.indices := by simp [Data.indices]
  have hs₁ : d.finish ∈ d.indices := by
    simp [Data.indices, d.endpoint, d.annihilates]
  have h₀ : d.step d.start = 0 := by simp [Data.step]
  have h₁ : d.step d.finish = d.length := by
    simp [Data.step, d.endpoint, d.primitive]
  constructor
  · rw [← h₀]
    exact edgePolynomial_coeff _ _ _ hinj hs₀
  · rw [← h₁]
    exact edgePolynomial_coeff _ _ _ hinj hs₁

theorem Data.polynomial_natDegree (d : Data B E Q) (P : Fin m → Polynomial ℂ)
    (hQ : Function.Injective Q) (hP : ∀ i, P i ≠ 0) :
    (d.polynomial P).natDegree = d.length := by
  apply le_antisymm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    rw [Data.polynomial, edgePolynomial, finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : d.step i ≠ k := (lt_of_le_of_lt (d.step_spec i hi).1 hk).ne
    simp [coeff_monomial, hne]
  · apply le_natDegree_of_ne_zero
    rw [(d.polynomial_endpoints P hQ).2]
    exact hP _

/-- The normalized family attached to the selected edge. -/
def Data.family (d : Data B E Q) (P : Fin m → Polynomial ℂ) : ℂ → ℂ × ℂ → ℂ :=
  Degeneration.family E Finset.univ P Q d.a d.b (Q d.start)

/-- The limit has exactly the factored edge equation in Section 2.3. -/
theorem Data.limit_eq (d : Data B E Q) (P : Fin m → Polynomial ℂ) (z w : ℂ) (hw : w ≠ 0) :
    d.family P 0 (z, w) =
      (w ^ d.b (Q d.start) * Complex.exp ((E (Q d.start)).eval z)) *
        (d.polynomial P).eval₂ (evalRingHom z) (w * Complex.exp ((E d.u).eval z)) := by
  unfold Data.family
  rw [family_at_zero E Finset.univ P Q d.a d.b (Q d.start) (fun i _ => d.minimum i)]
  exact edge_factor E d.indices P Q d.b (Q d.start) d.u d.step d.primitive
    (fun i hi => (d.step_spec i hi).2) z w hw

/-- For `w ≠ 0`, the edge equation gives precisely the limiting zeros. -/
theorem Data.limit_zero_iff (d : Data B E Q) (P : Fin m → Polynomial ℂ) (z w : ℂ) (hw : w ≠ 0) :
    d.family P 0 (z, w) = 0 ↔
      (d.polynomial P).eval₂ (evalRingHom z) (w * Complex.exp ((E d.u).eval z)) = 0 := by
  rw [d.limit_eq P z w hw]
  simp [zpow_ne_zero _ hw, Complex.exp_ne_zero]

/-- For fixed nonzero `w`, the limiting slice cannot vanish identically. -/
theorem Data.limit_slice_ne_zero (d : Data B E Q) (P : Fin m → Polynomial ℂ)
    (hE : Function.Injective E) (hQ : Function.Injective Q) (hnorm : ∀ γ, (E γ).eval 0 = 0)
    (hP : ∀ i, P i ≠ 0) (w : ℂ) (hw : w ≠ 0) :
    (fun z : ℂ => d.family P 0 (z, w)) ≠ 0 := by
  let M := fun i => C (w ^ d.b (Q i)) * P i
  have he : (fun z : ℂ => d.family P 0 (z, w)) =
      fun z : ℂ => ∑ i ∈ d.indices, (M i).eval z * Complex.exp ((E (Q i)).eval z) := by
    funext z
    unfold Data.family
    rw [family_at_zero E Finset.univ P Q d.a d.b (Q d.start) (fun i _ => d.minimum i)]
    simp only [Data.indices, M, eval_mul, eval_C, mul_assoc]
  intro hz
  have hs := Independence.exp_polynomial_independent d.indices M (E ∘ Q)
    (hE.comp hQ).injOn (fun i _ => hnorm (Q i)) (he.symm.trans hz)
  have hm := hs d.start (by simp [Data.indices])
  have hc : C (w ^ d.b (Q d.start)) ≠ 0 :=
    C_ne_zero.mpr (zpow_ne_zero _ hw)
  exact (mul_ne_zero hc (hP d.start)) hm

/-- All conclusions of the Section 2 reduction, for use in Section 3. -/
structure Result (B : Module.Basis ι ℤ G) (E : G →+ Polynomial ℂ)
    (P : Fin m → Polynomial ℂ) (Q : Fin m → G) where
  edge : Data B E Q
  const_ne : (edge.polynomial P).coeff 0 ≠ 0
  last_ne : (edge.polynomial P).coeff edge.length ≠ 0
  degree : (edge.polynomial P).natDegree = edge.length
  analytic : ∀ tzw : ℂ × (ℂ × ℂ), tzw.2.2 ≠ 0 →
    AnalyticAt ℂ (fun x : ℂ × (ℂ × ℂ) => edge.family P x.1 x.2) tzw
  uniform : ∀ K : Set (ℂ × ℂ), IsCompact K → (∀ zw ∈ K, zw.2 ≠ 0) →
    TendstoUniformlyOn (edge.family P) (edge.family P 0) (𝓝 0) K
  simple : ∀ (t w : ℂˣ) (z : ℂ), edge.family P t (z, w) = 0 →
    analyticOrderAt (fun x => edge.family P t (x, w)) z = 1
  nonzero_slice : ∀ w : ℂ, w ≠ 0 → (fun z => edge.family P 0 (z, w)) ≠ 0
  factor : ∀ z w : ℂ, w ≠ 0 → edge.family P 0 (z, w) =
    (w ^ edge.b (Q edge.start) * Complex.exp ((E (Q edge.start)).eval z)) *
      (edge.polynomial P).eval₂ (evalRingHom z) (w * Complex.exp ((E edge.u).eval z))

/-- A high exponent difference in the nonzero solution yields the family of Section 2.3. -/
theorem exists_edge_degeneration (B : Module.Basis ι ℤ G)
    (E : G →+ Polynomial ℂ) (hE : Function.Injective E) (hnorm : ∀ γ, (E γ).eval 0 = 0)
    (P : Fin m → Polynomial ℂ) (Q : Fin m → G) (A C : Formal G)
    (hQ : Function.Injective Q) (hP : ∀ i, P i ≠ 0)
    (hF : eval E (Presentation.formalSum P Q) ≠ 0)
    (heq : SolvesSecondOrder (eval E (Presentation.formalSum P Q)) (eval E A) (eval E C))
    (hhigh : ∃ i j, 2 ≤ (E (Q i) - E (Q j)).natDegree) : Nonempty (Result B E P Q) := by
  obtain ⟨d⟩ := exists_newton_edge B E Q hhigh
  have hends := d.polynomial_endpoints P hQ
  exact ⟨{
    edge := d
    const_ne := hends.1.symm ▸ hP d.start
    last_ne := hends.2.symm ▸ hP d.finish
    degree := d.polynomial_natDegree P hQ hP
    analytic := analyticAt_family E Finset.univ P Q d.a d.b (Q d.start)
    uniform := family_uniform E Finset.univ P Q d.a d.b (Q d.start) (fun i _ => d.minimum i)
    simple := fun t w z => family_simple_zeros E hE hnorm P Q A C d.a d.b (Q d.start)
      d.minimum hF heq t w (z := z)
    nonzero_slice := d.limit_slice_ne_zero P hE hQ hnorm hP
    factor := d.limit_eq P }⟩

end
end HITW.NewtonEdge

namespace HITW.Presentation

open Polynomial Evaluation
noncomputable section

variable {m n k : ℕ}
variable (Qf : Fin m → Polynomial ℂ) (QA : Fin n → Polynomial ℂ) (QB : Fin k → Polynomial ℂ)

/-- Section 2.3 in terms of the three finite presentations in Challenge.lean. -/
theorem exists_edge_degeneration_of_expSum
    (Pf : Fin m → Polynomial ℂ) (PA : Fin n → Polynomial ℂ) (PB : Fin k → Polynomial ℂ)
    (hnf : normalized Pf Qf) (hnA : normalized PA QA) (hnB : normalized PB QB)
    (hf : expSum Pf Qf ≠ 0)
    (heq : SolvesSecondOrder (expSum Pf Qf) (expSum PA QA) (expSum PB QB))
    (hhigh : ∃ i j, (2 : ℕ) ≤ (Qf i - Qf j).natDegree) :
    ∃ (r : ℕ) (B : Module.Basis (Fin r) ℤ (exponentSpan Qf QA QB)),
      Nonempty (NewtonEdge.Result B (exponentSpan Qf QA QB).subtype.toAddMonoidHom
        Pf (solutionExponents Qf QA QB)) := by
  let Γ := exponentSpan Qf QA QB
  let E : Γ →+ Polynomial ℂ := Γ.subtype.toAddMonoidHom
  let f := formalSum Pf (solutionExponents Qf QA QB)
  let a := formalSum PA (fun i => (⟨QA i, Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))⟩ : Γ))
  let b := formalSum PB (fun i => (⟨QB i, Submodule.subset_span (Or.inr ⟨i, rfl⟩)⟩ : Γ))
  have heF : eval E f = expSum Pf Qf := eval_formalSum E _ _
  have heA : eval E a = expSum PA QA := eval_formalSum E _ _
  have heB : eval E b = expSum PB QB := eval_formalSum E _ _
  obtain ⟨r, ⟨e⟩⟩ := Coordinates.exponentSpan_has_coordinates Qf QA QB
  refine ⟨r, Module.Basis.ofEquivFun e,
    NewtonEdge.exists_edge_degeneration _ E Subtype.val_injective
      (exponentSpan_normalized hnf.2.2 hnA.2.2 hnB.2.2) Pf _ a b
      (fun _ _ h => hnf.2.1 (congrArg Subtype.val h)) hnf.1
      (by rwa [heF]) (by rwa [heF, heA, heB]) hhigh⟩

end
end HITW.Presentation
