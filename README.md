# Hackengarden: binary and unary stem heights

This repository shares AI-generated proofs and Lean formalizations of PSPACE-completeness claims for Hackengarden with **binary-encoded stem heights** and **unary (explicitly drawn) stem heights**. It is published for inspection and review; publication is not an independent mathematical certification.

## Unary case

The December 3, 2026 research draft addresses explicitly drawn unit flowers. It claims PSPACE-completeness for deciding whether Left wins when starting, and for membership in each of the outcome classes N, R, and L; membership in P has a polynomial-time test. The reduction produces equal flower counts and no bare stems.

- [Unary research paper (PDF)](unary/Unary-Hackengarden-outcomes.pdf)
- [LaTeX source](unary/Unary-Hackengarden-outcomes.tex)
- [Source overview and Python check instructions](unary/README.md)
- [Lean proof guide and computational-model qualifications](unary/lean/README.md)
- [Original source archive](unary/Unary-Hackengarden-outcomes-source.zip)

The unary sources and supplied verification log are preserved as received. The PDF above is the separately supplied manuscript; the original archive also retains its bundled PDF. Their extracted text matches, although the PDF bytes differ. The existing binary project remains at the repository root. The unary Lean project is separate: run `lake build` from `unary/lean/` with its pinned Lean 4.19.0 toolchain. The proofs and checks were not independently rerun when adding these files.

## Binary case

- [Research note: Hackengarden VII](Hackengarden_VII.pdf)
- [Standalone Lean formalization](Hackengarden.lean)
- [Executable example](Example.lean)
- [Supplied verification log](verification.txt)
- [Optional QSAT bridge](qsat-bridge/)

The manuscript and Lean source files are preserved as supplied. The verification logs came with the source archive. The PDF mentions `hackengarden_qbf.py`, `verify_qbf.py`, and `verify_moves.py`; those Python scripts were not included in the supplied archive and are not included here.

The original binary claim concerns explicitly listed flowers with numerical stem heights encoded in binary. That argument alone does **not** settle the edge-by-edge (unary-height) version; the separate unary work is linked above. See the cost-model qualifications below for the boundary of the binary formalization.

For explicitly listed, positive, binary-encoded stem heights, deciding whether Left wins a sum of ordinal-sum flowers is PSPACE-complete. The lower bound holds with equally many positive and negative unit blossoms and no bare heaps. On the reduction's promised instances, Right wins when Right starts. The upper bound extends to short dyadic blossoms given by binary numerators and denominators.

## Run the proof

Unzip the archive and open a terminal in the folder containing this README. With Lean's toolchain manager elan installed, run

```sh
lake build
lake env lean Example.lean
```

The root project pins Lean 4.19.0 and imports only Std. The example prints two gardens and checks their outcomes. To check the single source file by itself with warnings treated as errors, run

```sh
elan run leanprover/lean4:v4.19.0 lean -DwarningAsError=true Hackengarden.lean
```

The optional QSAT subproject pins Lean 4.36.0, mathlib, and Pierre Senellart's descriptive-complexity library. Its first build requires Internet access for those dependencies.

```sh
cd qsat-bridge
lake build
```

## The main theorem

Search the standalone source for `GardenQBF.quantified_cnf_equivalence`. It gives executable, answer-preserving reductions in both directions, with explicit polynomial bounds on their charged operations. `GardenQBF.polynomial_degrees` checks degrees four and ten for these particular forward and reverse bounds. The expanded reverse Boolean matrix has a separate degree-five size bound. These deliberately coarse bounds establish polynomial growth.

| Declaration | What Lean checks |
| --- | --- |
| `DyadicGarden.move_is_ordinal_sum` | A legal move changes one component. Moving in its nimber base discards the blossom, and moving in its blossom preserves the base. |
| `GardenFormula.online` and `GardenFormula.true_iff_suited_win` | A variable's existential choice depends only on earlier universal replies. The resulting suited game has the truth value of the quantified CNF. |
| `GardenQBF.promised_reduction` | For every sparse quantified CNF, Left wins the encoded garden exactly when it is true. Right wins moving first. The two colors balance and the garden has no bare heaps. |
| `GardenQBF.forward_program` | The encoder reads finite clauses and emits actual binary stem heights. The bound includes row normalization, wire generation, sequential list lookup, and the final increment to turn cut masks into heights. |
| `GardenQBF.reverse_program` and `GardenQBF.sparse_size` | The reverse program handles all short dyadic inputs. Its CNF has at most three literals per clause. For a Boolean matrix with S nodes, the Tseitin conversion introduces S existential variables and exactly 4S+1 clauses. |
| `GardenSearch.unit_space` and `DyadicGarden.dyadic_space` | Independent deterministic solvers halt with the correct outcome. Every reachable search configuration round-trips through a binary representation of cubic length in the input budget. |
| `DyadicGarden.pure_numbers` and `GardenQBF.arbitrary_stems` | Height-zero stems are pure numbers. A nonzero numerical total wins for its owner. A zero numerical total leaves the garden's outcome. |
| `GardenQBF.example_heights` and `GardenQBF.sample_outcomes` | The printed example for the two orders of quantification gives a Left win for ∀x ∃y (x ≠ y) and a Left loss for ∃x ∀y (x ≠ y). |

## Encodings and cost model

Every flower is listed once per occurrence. In the internal garden types a cut mask equals the positive stem height minus one. The forward output writes the actual heights, least significant bit first. A zero blossom is a bare nim heap. Red and blue in the initial output are the blossoms opposed to and owned by Left, respectively. Swapping the hands evaluates Right as first player.

A dyadic magnitude is a positive binary numerator over a power of two. The input budget charges the bit length of the ordinary denominator, so 2^e contributes e+1 digits. On a common grid, blossom options are the canonical Conway options. Repeated stems and equal blossoms are allowed. In the sparse formula syntax the outermost quantifier comes first and a true flag denotes an existential quantifier. The internal finite matrix uses the reverse order.

The reductions count operations of explicit functional programs. Their charges cover list traversal and copying, word comparisons and bit inspection, shifts, XOR, small index arithmetic, and output construction. The checks include certificate decoding, cancellation, survivor numbering, and gate and clause emission where those operations are used. The main formal result is polynomial equivalence to quantified CNF in that operational model. The conventional PSPACE classification uses PSPACE-completeness of quantified CNF and the ordinary simulation of these bounded word and list operations in polynomial bit time. A generic compiler and simulation theorem from the charged primitives to a standard multitape Turing machine remain outside the project.

The external bridge imports the existing `DescriptiveComplexity.QSAT_PSPACE_complete` theorem. Its `pspace_source_reduction` composes a first-order interpretation for any problem in the imported PSPACE class with the garden construction. Its `dense_qsat_iff_flowers` verifies an executable translation of numbered Boolean relation tables, including malformed orders and tautological clauses. The imported completeness predicate uses descriptive complexity on finite structures. The package does not register a separate bitstring Hackengarden language in that external framework. The standalone axiom audit and a separate bridge build log are included.

The binary encoding matters. The hardness reduction can produce exponentially tall stems. The edge-by-edge or unary-height problem remains open in this work.
