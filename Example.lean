import Hackengarden

open GardenQBF Hackengarden NormalGarden

-- Outer quantifier first. A true flag is existential.
-- The two clauses express (x ∨ y) ∧ (¬x ∨ ¬y).
def showHeights (exFirst : Bool) : List Nat × List Nat :=
  let h := (forwardProgram (exampleQ exFirst)).value
  (h.redWords.map readNat, h.blueWords.map readNat)

#eval showHeights false  -- ∀x ∃y, x ≠ y
#eval showHeights true   -- ∃x ∀y, x ≠ y

example : Win (forwardProgram (exampleQ false)).value.position ∧
    ¬Win (forwardProgram (exampleQ true)).value.position := sample_outcomes

#check GardenQBF.quantified_cnf_equivalence
#check GardenQBF.polynomial_degrees
#check GardenQBF.promised_reduction
#check DyadicGarden.move_is_ordinal_sum
#check DyadicGarden.dyadic_space
#print axioms GardenQBF.quantified_cnf_equivalence
