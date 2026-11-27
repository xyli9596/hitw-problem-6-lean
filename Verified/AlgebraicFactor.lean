import Mathlib.Data.Complex.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! The algebraic input polynomial for the compact normalization in Section 3. -/

namespace HITW.Section3

open Polynomial

/-- Viewing the edge polynomial as an `x`-polynomial over `ℂ(z)`. -/
noncomputable def overRationalFunction (P : Polynomial (Polynomial ℂ)) : Polynomial (RatFunc ℂ) :=
  P.map (algebraMap (Polynomial ℂ) (RatFunc ℂ))

/-- The required monic irreducible factor over `ℂ(z)` has positive degree
and a nonzero constant coefficient. -/
theorem exists_algebraic_factor (P : Polynomial (Polynomial ℂ))
    (h₀ : P.coeff 0 ≠ 0) (hd : 0 < P.natDegree) :
    ∃ H : Polynomial (RatFunc ℂ), H.Monic ∧ Irreducible H ∧
      H ∣ overRationalFunction P ∧ 0 < H.natDegree ∧ H.coeff 0 ≠ 0 := by
  let F := overRationalFunction P
  have hinj := RatFunc.algebraMap_injective ℂ
  have hFd : 0 < F.natDegree := by
    change 0 < (P.map _).natDegree
    rwa [natDegree_map_eq_of_injective hinj]
  have hF₀ : F.coeff 0 ≠ 0 := by
    change (P.map _).coeff 0 ≠ 0
    rw [coeff_map]
    exact (map_ne_zero_iff _ hinj).mpr h₀
  have hNu : ¬ IsUnit F := by
    intro h
    exact (natDegree_pos_iff_degree_pos.mp hFd).ne' (degree_eq_zero_of_isUnit h)
  obtain ⟨H, hm, hi, hdiv⟩ := exists_monic_irreducible_factor F hNu
  refine ⟨H, hm, hi, hdiv, natDegree_pos_iff_degree_pos.mpr
    (degree_pos_of_irreducible hi), ?_⟩
  intro he
  obtain ⟨J, hJ⟩ := hdiv
  exact hF₀ (by rw [hJ, mul_coeff_zero, he, zero_mul])

end HITW.Section3
