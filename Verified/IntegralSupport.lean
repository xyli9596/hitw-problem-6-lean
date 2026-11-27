import Mathlib.Data.Matrix.Mul
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic

/-! Integer supporting functionals for lattice edges (Section 2.3). -/

namespace HITW.IntegralSupport

open scoped BigOperators

private theorem dotProduct_continuous {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun w : ι → ℝ => w ⬝ᵥ v) := by
  unfold dotProduct
  fun_prop

private theorem exists_clear_denominators {ι : Type*} [Fintype ι] (q : ι → ℚ) :
    ∃ (N : ℕ) (a : ι → ℤ), 0 < N ∧
      (fun i => (a i : ℝ)) = (N : ℝ) • (fun i => (q i : ℝ)) := by
  classical
  let N := ∏ i, (q i).den
  let a (i : ι) : ℤ := ((∏ j ∈ Finset.univ.erase i, (q j).den : ℕ) : ℤ) * (q i).num
  refine ⟨N, a, Finset.prod_pos (fun i _ => (q i).pos), ?_⟩
  funext i
  have hN : N = (∏ j ∈ Finset.univ.erase i, (q j).den) * (q i).den :=
    (Finset.prod_erase_mul Finset.univ (fun j => (q j).den) (Finset.mem_univ i)).symm
  have hden : ((q i).den : ℝ) ≠ 0 := by exact_mod_cast (q i).den_nz
  simp only [a, Int.cast_mul, Int.cast_natCast, Pi.smul_apply, smul_eq_mul]
  rw [hN, Nat.cast_mul, Rat.cast_def]
  field_simp

/-- Convert a real supporting normal to an integer normal. The list `S`
contains the lattice points that must stay strictly above the value at `p`.
`b` is an integral functional that takes the value one at the primitive
direction `u`. It lets us project rational approximants to the hyperplane
perpendicular to `u` without losing rationality. -/
theorem exists_integral_support {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℤ)) (p u b : ι → ℤ) (hb : b ⬝ᵥ u = 1)
    (c : ι → ℝ) (hcu : c ⬝ᵥ (fun i => (u i : ℝ)) = 0)
    (hc : ∀ x ∈ S, 0 < c ⬝ᵥ (fun i => ((x - p) i : ℝ))) :
    ∃ a : ι → ℤ, a ⬝ᵥ u = 0 ∧ ∀ x ∈ S, 0 < a ⬝ᵥ (x - p) := by
  classical
  let ur : ι → ℝ := fun i => (u i : ℝ)
  let br : ι → ℝ := fun i => (b i : ℝ)
  let proj (d : ι → ℝ) : ι → ℝ := d - (d ⬝ᵥ ur) • br
  have hbr : br ⬝ᵥ ur = 1 := by
    simpa [br, ur, dotProduct] using congrArg (fun a : ℤ => (a : ℝ)) hb
  have hproj_cont : Continuous proj :=
    continuous_id.sub ((dotProduct_continuous ur).smul continuous_const)
  have hproj_c : proj c = c := by simp [proj, ur, hcu]
  let U : Set (ι → ℝ) := ⋂ x ∈ S, {d | 0 < proj d ⬝ᵥ (fun i => ((x - p) i : ℝ))}
  have hU : IsOpen U := by
    apply isOpen_biInter_finset
    intro x hx
    exact isOpen_lt continuous_const ((dotProduct_continuous _).comp hproj_cont)
  have hcU : c ∈ U := by
    simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, hproj_c]
    exact hc
  have hrat : DenseRange (fun d : ι → ℚ => fun i => (d i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  obtain ⟨d, hd⟩ := hrat.exists_mem_open hU ⟨c, hcU⟩
  let dr : ι → ℝ := fun i => (d i : ℝ)
  let q : ι → ℚ := d - (d ⬝ᵥ (fun i => (u i : ℚ))) • (fun i => (b i : ℚ))
  have hqr : (fun i => (q i : ℝ)) = proj dr := by
    have hdot : ((d ⬝ᵥ (fun i => (u i : ℚ)) : ℚ) : ℝ) = dr ⬝ᵥ ur := by
      simp only [dotProduct, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, dr, ur]
    funext i
    simp only [q, proj, dr, br, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Rat.cast_sub,
      Rat.cast_mul, Rat.cast_intCast, hdot]
  obtain ⟨N, a, hN, ha⟩ := exists_clear_denominators q
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha' : (fun i => (a i : ℝ)) = (N : ℝ) • proj dr := ha.trans (congrArg _ hqr)
  have hscaled (v : ι → ℤ) : ((a ⬝ᵥ v : ℤ) : ℝ) =
      (N : ℝ) * (proj dr ⬝ᵥ (fun i => (v i : ℝ))) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← ha']
    simp [dotProduct]
  have hproj_u : proj dr ⬝ᵥ ur = 0 := by
    simp [proj, sub_dotProduct, smul_dotProduct, hbr]
  refine ⟨a, ?_, ?_⟩
  · have hz : ((a ⬝ᵥ u : ℤ) : ℝ) = 0 := by
      rw [hscaled]
      change (N : ℝ) * (proj dr ⬝ᵥ ur) = 0
      rw [hproj_u, mul_zero]
    exact_mod_cast hz
  · intro x hx
    have hpos : 0 < proj dr ⬝ᵥ (fun i => ((x - p) i : ℝ)) := by
      exact Set.mem_iInter.mp (Set.mem_iInter.mp (show dr ∈ U from hd) x) hx
    have hp : (0 : ℝ) < ((a ⬝ᵥ (x - p) : ℤ) : ℝ) := by rw [hscaled]; exact mul_pos hNr hpos
    exact_mod_cast hp

/-- Coordinates of a linear functional in the standard basis. -/
theorem linear_form_eq_dotProduct {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (f : (ι → R) →ₗ[R] R) (x : ι → R) : f x = (fun i => f (Pi.single i 1)) ⬝ᵥ x := by
  conv_lhs => rw [pi_eq_sum_univ' x]
  simp [dotProduct, smul_eq_mul, mul_comm]

/-- Linear map version of `exists_integral_support`. -/
theorem exists_integral_support_linear {ι : Type*} [Fintype ι]
    (S : Finset (ι → ℤ)) (p u : ι → ℤ) (b : (ι → ℤ) →ₗ[ℤ] ℤ) (hb : b u = 1)
    (c : (ι → ℝ) →ₗ[ℝ] ℝ) (hcu : c (fun i => (u i : ℝ)) = 0)
    (hc : ∀ x ∈ S, 0 < c (fun i => ((x - p) i : ℝ))) :
    ∃ a : (ι → ℤ) →ₗ[ℤ] ℤ, a u = 0 ∧ ∀ x ∈ S, 0 < a (x - p) := by
  classical
  rw [linear_form_eq_dotProduct b u] at hb
  rw [linear_form_eq_dotProduct c (fun i => (u i : ℝ))] at hcu
  have hc' (x : ι → ℤ) (hx : x ∈ S) :
      0 < (fun i => c (Pi.single i 1)) ⬝ᵥ (fun i => ((x - p) i : ℝ)) := by
    rw [← linear_form_eq_dotProduct]
    exact hc x hx
  obtain ⟨a, ha, hs⟩ := exists_integral_support S p u _ hb _ hcu hc'
  refine ⟨{ toFun := (a ⬝ᵥ ·), map_add' := dotProduct_add a, map_smul' := ?_ }, ha, hs⟩
  intro r x
  exact dotProduct_smul r a x

/-- An integral linear functional extends to real coordinates, with the same
values on lattice points. -/
theorem exists_real_extension {ι : Type*} [Fintype ι]
    (a : (ι → ℤ) →ₗ[ℤ] ℤ) : ∃ aReal : (ι → ℝ) →ₗ[ℝ] ℝ,
    ∀ x : ι → ℤ, aReal (fun i => (x i : ℝ)) = (a x : ℝ) := by
  classical
  let c : ι → ℝ := fun i => (a (Pi.single i 1) : ℝ)
  refine ⟨{ toFun := (c ⬝ᵥ ·), map_add' := dotProduct_add c, map_smul' := ?_ }, ?_⟩
  · intro r v
    exact dotProduct_smul r c v
  · intro x
    change (c ⬝ᵥ (fun i => (x i : ℝ))) = (a x : ℝ)
    rw [linear_form_eq_dotProduct a x]
    simp [dotProduct, c]

end HITW.IntegralSupport
