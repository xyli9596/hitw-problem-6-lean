import Mathlib.Analysis.Complex.ValueDistribution.CharacteristicFunction
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.LinearAlgebra.Span.Defs

/-!
# Problem 6: statements from the A4 manuscript

The propositions below state the manuscript's claims. Open `Verify.lean` for
the proof checks and axiom reports.

## Notation

`ℂ`, `ℝ`, and `ℕ` are the complex, real, and natural numbers. `Fin m` indexes
`m` terms from `0` to `m - 1`. For a polynomial `Q`, `Q.eval z` is its value
at `z`, `Q.coeff q` is its coefficient of degree `q`, and `Q.natDegree` is
its degree as a natural number. The zero polynomial has `natDegree = 0`.
-/

open Filter Asymptotics
open scoped BigOperators
noncomputable section
namespace HITW

/-- The sum in (1.1) evaluated at `z`. Each `P j` is a polynomial multiplier
and each `Q j` is the polynomial in the exponential of term `j`. -/
def expSum {m : ℕ} (P Q : Fin m → Polynomial ℂ) (z : ℂ) : ℂ :=
  ∑ j, (P j).eval z * Complex.exp ((Q j).eval z)

/-- A presentation is normalized when its multipliers are nonzero, the
exponents are pairwise distinct, and every exponent vanishes at `0`. -/
def normalized {m : ℕ} (P Q : Fin m → Polynomial ℂ) : Prop :=
  (∀ j, P j ≠ 0) ∧ Function.Injective Q ∧ ∀ j, (Q j).eval 0 = 0

/-- A function admitting a normalized finite exponential-polynomial sum.
The empty sum represents the zero function. -/
def ExponentialPolynomial (f : ℂ → ℂ) : Prop :=
  ∃ (m : ℕ) (P Q : Fin m → Polynomial ℂ), normalized P Q ∧ f = expSum P Q

/-- A function obtained by evaluating a complex polynomial at every point. -/
def PolynomialFunction (f : ℂ → ℂ) : Prop :=
  ∃ P : Polynomial ℂ, f = fun z => P.eval z

/-- For the entire functions in the manuscript, the condition that `f` is
transcendental means that no polynomial represents it. -/
def Transcendental (f : ℂ → ℂ) : Prop := ¬ PolynomialFunction f

/-- The equation `f'' + A f' + B f = 0` at every complex point.
`deriv` is the complex derivative and `iteratedDeriv 2` is the second derivative. -/
def SolvesSecondOrder (f A B : ℂ → ℂ) : Prop :=
  ∀ z, iteratedDeriv 2 f z + A z * deriv f z + B z * f z = 0

/-- For a nonzero entire `f`, the number of zeros in the closed disk
`‖z‖ ≤ r`, counted with multiplicity. The supremum `⨆` ranges over finite
sets of complex points. Each point in the disk contributes
`analyticOrderNatAt f z`, its vanishing order as a natural number. `ENNReal`
is the type of extended nonnegative real numbers. -/
def zeroCount (f : ℂ → ℂ) (r : ℝ) : ENNReal :=
  ⨆ s : Finset ℂ, ∑ z ∈ s, if ‖z‖ ≤ r then (analyticOrderNatAt f z : ENNReal) else 0

/-- The bound `zeroCount f r ≤ C r` for some finite constant `C` and all
sufficiently large real radii `r`, expressed by `∀ᶠ r in atTop`. -/
def LinearZeroCount (f : ℂ → ℂ) : Prop :=
  ∃ C : ENNReal, C < ⊤ ∧ ∀ᶠ r : ℝ in atTop, zeroCount f r ≤ C * ENNReal.ofReal r

/-- The growth order `ρ(f)` uses the limsup of
`log (max 1 T(r,f)) / log r` as `r → ∞`. The expression
`characteristic f ⊤ r` denotes the Nevanlinna characteristic `T(r,f)`,
with `⊤` specifying the target value infinity. The type `EReal` allows
infinite limits. -/
def growthOrder (f : ℂ → ℂ) : EReal :=
  Filter.limsup (fun r : ℝ => ((Real.log (max 1 (ValueDistribution.characteristic f ⊤ r)) /
    Real.log r : ℝ) : EReal)) atTop

/-- Theorem 1.1. For a nonzero solution with any normalized presentation
`P,Q` and exponential-polynomial coefficients `A,B`, every exponent difference
has degree at most one and the zero count with multiplicity is `O(r)`. -/
def Theorem1_1 : Prop :=
  ∀ (f A B : ℂ → ℂ) (m : ℕ) (P Q : Fin m → Polynomial ℂ),
    ExponentialPolynomial A → ExponentialPolynomial B → normalized P Q →
    f = expSum P Q → f ≠ 0 → SolvesSecondOrder f A B →
    (∀ i j, ((Q i) - (Q j)).natDegree ≤ 1) ∧ LinearZeroCount f

/-- Corollary 1.2. The solution `f` and coefficient `A` are transcendental
exponential polynomials. The assumption `Differentiable ℂ B` says that `B`
is entire, and `=o[atTop]` means `T(r,B) = o(T(r,A))` as `r → ∞`.
The conclusions are `ρ(f) = ρ(A) = 1` and polynomiality of `B`. -/
def Corollary1_2 : Prop :=
  ∀ f A B : ℂ → ℂ,
    ExponentialPolynomial f → Transcendental f →
    ExponentialPolynomial A → Transcendental A → Differentiable ℂ B →
    (ValueDistribution.characteristic B ⊤) =o[atTop]
      (ValueDistribution.characteristic A ⊤) →
    SolvesSecondOrder f A B →
    growthOrder f = 1 ∧ growthOrder A = 1 ∧ PolynomialFunction B

/-- All exponents have degree at most `q`, and at least one coefficient of
degree `q` is nonzero. Each such nonzero coefficient is a frequency of
order `q` and lies on the ray `t * v` for positive real `t`. -/
def FrequenciesOnRay (f : ℂ → ℂ) (q : ℕ) (v : ℂ) : Prop :=
  ∃ (m : ℕ) (P Q : Fin m → Polynomial ℂ), normalized P Q ∧ f = expSum P Q ∧
    (∀ j, (Q j).natDegree ≤ q) ∧
    (∃ j, (Q j).coeff q ≠ 0) ∧
    ∀ j, (Q j).coeff q ≠ 0 → ∃ t : ℝ, 0 < t ∧ (Q j).coeff q = (t : ℂ) * v

/-- The monic equation of order `n`, with coefficient `A j` multiplying
the `j`-th derivative of `f`. The index `j.val` is the derivative order
as a natural number, so `j = 0` gives the term `A 0 * f`. -/
def SolvesOrder (n : ℕ) (f : ℂ → ℂ) (A : Fin n → ℂ → ℂ) : Prop :=
  ∀ z, iteratedDeriv n f z + ∑ j : Fin n, A j z * iteratedDeriv j.val f z = 0

/-- The exponent group `Γ_f`, consisting of integer linear combinations of
the polynomials `Q j` from the solution's normalized presentation. -/
def exponentGroup {m : ℕ} (Q : Fin m → Polynomial ℂ) : Submodule ℤ (Polynomial ℂ) :=
  Submodule.span ℤ (Set.range Q)

/-- The twist `f_χ` multiplies each term by the character value `χ(Q i)`.
A character maps the additive group of exponents to the multiplicative group
`ℂˣ` of nonzero complex numbers. `Multiplicative` lets Lean write this map
as a multiplicative homomorphism. The pair `⟨Q i, …⟩` places `Q i` in
`Γ_f`, and the cast to `ℂ` reads the character value as a complex scalar. -/
def twistOfPresentation {m : ℕ} (P Q : Fin m → Polynomial ℂ)
    (χ : Multiplicative (exponentGroup Q) →* ℂˣ) (z : ℂ) : ℂ :=
  ∑ i, (χ (Multiplicative.ofAdd (⟨Q i, Submodule.subset_span ⟨i, rfl⟩⟩ :
    exponentGroup Q)) : ℂ) * ((P i).eval z * Complex.exp ((Q i).eval z))

/-- Proposition 5.1. A nonzero exponential polynomial solves a monic
equation of order `n > 0` with exponential-polynomial coefficients exactly
when every zero of every twist has multiplicity less than `n`. The type
`ℕ∞` allows the analytic vanishing order to be infinite. -/
def Proposition5_1 : Prop :=
  ∀ (n m : ℕ) (P Q : Fin m → Polynomial ℂ),
    0 < n → normalized P Q → expSum P Q ≠ 0 →
    ((∃ A : Fin n → ℂ → ℂ, (∀ j, ExponentialPolynomial (A j)) ∧
        SolvesOrder n (expSum P Q) A) ↔
      ∀ (χ : Multiplicative (exponentGroup Q) →* ℂˣ) (z : ℂ),
        twistOfPresentation P Q χ z = 0 →
        analyticOrderAt (twistOfPresentation P Q χ) z < (n : ℕ∞))

/-- Proposition 1.3. For every equation order `n ≥ 3` and growth order
`q ≥ 2`, there is an exponential-polynomial solution `f` of order `q` with
frequencies on the ray directed by `v`. The exponential-polynomial coefficient
of `f'`, indexed by `⟨1, by omega⟩`, has order `q` and frequencies on the
opposite ray. All other coefficients are polynomials. -/
def Proposition1_3 : Prop :=
  ∀ n q : ℕ, (hn : 3 ≤ n) → 2 ≤ q →
    ∃ (f : ℂ → ℂ) (A : Fin n → ℂ → ℂ) (v : ℂ),
      v ≠ 0 ∧ ExponentialPolynomial f ∧ (∀ j, ExponentialPolynomial (A j)) ∧
      SolvesOrder n f A ∧ growthOrder f = (q : EReal) ∧
      growthOrder (A ⟨1, by omega⟩) = (q : EReal) ∧
      FrequenciesOnRay f q v ∧ FrequenciesOnRay (A ⟨1, by omega⟩) q (-v) ∧
      ∀ j : Fin n, j.val ≠ 1 → PolynomialFunction (A j)

end HITW
