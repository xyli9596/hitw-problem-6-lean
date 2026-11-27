import Verified

/-!
# HITW Problem 6 — verification entry point

Open this file from the Lake project in VS Code. Select a command to see its
result in Lean Infoview. The proofs are in `Verified/`.
-/

open HITW

-- The three statements proved from the manuscript's hypotheses.
#check (theorem_1_1 : Theorem1_1)
#check (proposition_1_3 : Proposition1_3)
#check (proposition_5_1 : Proposition5_1)

-- The arrow makes the external input to Corollary 1.2 explicit.
#check (Corollary.corollary_1_2_of_hitw : Corollary.HITWStructure4_16a → Corollary1_2)
#print HITW.Corollary.HITWStructure4_16a

-- These commands report the kernel axioms used by each proof.
#print axioms HITW.theorem_1_1
#print axioms HITW.proposition_1_3
#print axioms HITW.proposition_5_1
#print axioms HITW.Corollary.corollary_1_2_of_hitw
