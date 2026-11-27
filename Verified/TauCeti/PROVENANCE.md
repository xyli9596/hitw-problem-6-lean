# Tau Ceti puncture filling

`PunctureFilling.lean` is vendored from
[TauCeti/Topology/PunctureFilling.lean at b79bd62f](https://github.com/TauCetiProject/TauCeti/blob/b79bd62f4c5c34bea97fbb0998de8b7b6680befe/TauCeti/Topology/PunctureFilling.lean).
Copyright remains with the Tau Ceti contributors. See [LICENSE](LICENSE)
for the full Apache 2.0 terms.

The compatibility backport for this project's Lean 4.33.0 and pinned Mathlib
uses the corresponding dependent-if lemmas `dif_pos` and `dif_neg` in place
of `dite_eq_left` and `dite_eq_right`, and `continuous_subtype_val` in place
of `continuous_subtypeVal`. The vendored file is the checked backported source
with its namespace unchanged.
