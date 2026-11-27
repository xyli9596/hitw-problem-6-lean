import Challenge

namespace HITW.Corollary

/-- Section 4: if a normalized presentation contains the exponent `0`
    and an exponent of positive degree `q`, the exponent-difference bound
    forces `q = 1`. The HITW structure theorem supplies these exponents;
    that external theorem is not assumed here or proved in this file. -/
theorem degree_one_from_constant_exponent {m q : ℕ}
    (Q : Fin m → Polynomial ℂ) (j₀ j : Fin m)
    (hzero : Q j₀ = 0) (hdegree : (Q j).natDegree = q) (hpositive : 0 < q)
    (hdiff : ∀ i k, ((Q i) - (Q k)).natDegree ≤ 1) : q = 1 := by
  have h := hdiff j j₀
  rw [hzero, sub_zero, hdegree] at h
  omega

end HITW.Corollary
#print axioms HITW.Corollary.degree_one_from_constant_exponent
