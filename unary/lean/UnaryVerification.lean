import UnaryClasses
import UnaryWordSpace
import UnarySpace
import UnaryFinish
import UnaryVariable
import UnaryGuards
import UnaryProtocol
import ExampleAE
import ExampleEA

/-! Public theorem dependency audit for the unary development. -/

#print axioms UnaryGarden.round_mono
#print axioms UnaryGarden.xor_one
#print axioms UnaryGarden.strict_on_odd
#print axioms UnaryGarden.kills_small
#print axioms UnaryGarden.upper_full_iff
#print axioms UnaryGarden.lower_full
#print axioms UnaryGarden.gate_cap
#print axioms UnaryGarden.gate_exact
#print axioms UnaryGarden.gate_deficit
#print axioms UnaryGarden.terminal_gate
#print axioms UnaryGarden.round_project
#print axioms UnaryGarden.upper_split
#print axioms UnaryGarden.lower_split
#print axioms UnaryGarden.upper_disjoint
#print axioms UnaryGarden.lower_subset
#print axioms UnaryGarden.data_round
#print axioms UnaryGarden.clause_test
#print axioms UnaryGarden.clause_drops
#print axioms UnaryGarden.Clock.run_append
#print axioms UnaryGarden.Clock.run_le
#print axioms UnaryGarden.Clock.gates_append
#print axioms UnaryGarden.Clock.OnTime.append
#print axioms UnaryGarden.Clock.holds_ceiling
#print axioms UnaryGarden.Clock.Chain.bounds
#print axioms UnaryGarden.Clock.clock_rigidity
#print axioms UnaryGarden.Finish.play_high
#print axioms UnaryGarden.Finish.positive_trace
#print axioms UnaryGarden.Finish.deficit_survives
#print axioms UnaryGarden.Cover.split_weight
#print axioms UnaryGarden.Cover.split_total
#print axioms UnaryGarden.Cover.bound_weight
#print axioms UnaryGarden.Cover.choose_spec
#print axioms UnaryGarden.Cover.halve
#print axioms UnaryGarden.Cover.log_cover
#print axioms UnaryGarden.Cover.missed_iff
#print axioms UnaryGarden.Cover.row_lengths
#print axioms UnaryGarden.Cover.family_correct
#print axioms UnaryGarden.Words.witness
#print axioms UnaryGarden.Words.union_bit
#print axioms UnaryGarden.Words.clauseLits_mem
#print axioms UnaryGarden.Words.membership
#print axioms UnaryGarden.Words.word_size
#print axioms UnaryGarden.Words.even_word
#print axioms UnaryGarden.Words.signs_disjoint
#print axioms UnaryGarden.Words.positive_larger
#print axioms UnaryGarden.Words.request_count
#print axioms UnaryGarden.Words.polynomial_word_bound
#print axioms UnaryGarden.Variable.existential_update
#print axioms UnaryGarden.Variable.universal_updates
#print axioms UnaryGarden.Variable.transfer
#print axioms UnaryGarden.Variable.both_signs_fail
#print axioms UnaryGarden.Variable.marker_fails
#print axioms UnaryGarden.Guards.complement_disjoint
#print axioms UnaryGarden.Guards.width
#print axioms UnaryGarden.Guards.incomparable
#print axioms UnaryGarden.Guards.and_block
#print axioms UnaryGarden.Guards.fits_variable
#print axioms UnaryGarden.Guards.fits_clause
#print axioms UnaryGarden.Guards.fixes
#print axioms UnaryGarden.Guards.clause_membership
#print axioms UnaryGarden.Protocol.ordered_equivalence
#print axioms UnaryGarden.Tags.code_bound
#print axioms UnaryGarden.Tags.antichain
#print axioms UnaryGarden.Tags.echo_strict
#print axioms UnaryGarden.Tags.positive_attack
#print axioms UnaryGarden.Tags.high
#print axioms UnaryGarden.Tags.matched_round
#print axioms UnaryGarden.Tags.suit_equivalence
#print axioms UnaryGarden.Physical.tagged_equiv
#print axioms UnaryGarden.Physical.separation
#print axioms UnaryGarden.Physical.garden_equiv
#print axioms UnaryGarden.Physical.field_size
#print axioms UnaryGarden.Physical.space_bound
#print axioms UnaryGarden.Physical.seed_bound
#print axioms UnaryGarden.Physical.bounded_garden_equiv
#print axioms UnaryGarden.Physical.height_bound
#print axioms UnaryGarden.Physical.maximum
#print axioms UnaryGarden.Physical.reduced_P
#print axioms UnaryGarden.Physical.isP_correct
#print axioms UnaryGarden.Eval.upper_loose
#print axioms UnaryGarden.Eval.lower_loose
#print axioms UnaryGarden.Eval.fast_correct
#print axioms UnaryGarden.Eval.fits_width
#print axioms UnaryGarden.Eval.update_correct
#print axioms UnaryGarden.Eval.adjoint
#print axioms UnaryGarden.Eval.need_correct
#print axioms UnaryGarden.Cert.picks_iff
#print axioms UnaryGarden.Cert.reply_iff
#print axioms UnaryGarden.Cert.Each.get
#print axioms UnaryGarden.Cert.attack
#print axioms UnaryGarden.Cert.defense
#print axioms UnaryGarden.Cert.end_loss
#print axioms UnaryGarden.Cert.mono
#print axioms UnaryGarden.Cert.project
#print axioms UnaryGarden.Cert.trim
#print axioms UnaryGarden.Cert.pack_correct
#print axioms UnaryGarden.Cert.draw_correct
#print axioms UnaryGarden.Cert.right_starts
#print axioms UnaryGarden.Cert.promised_outcomes
#print axioms UnaryGarden.Examples.AE.outcome
#print axioms UnaryGarden.Examples.EA.outcome
#print axioms UnaryGarden.Space.move_size
#print axioms UnaryGarden.Space.branch_bound
#print axioms UnaryGarden.Space.quadratic_stack

#print axioms UnaryGarden.Compiler.compiled_promise
#print axioms UnaryGarden.Compiler.true_to_garden
#print axioms UnaryGarden.Compiler.successful_order
#print axioms UnaryGarden.Compiler.successful_evidence
#print axioms UnaryGarden.Compiler.causal
#print axioms UnaryGarden.Compiler.cards_to_true
#print axioms UnaryGarden.Compiler.outcome_equivalence
#print axioms UnaryGarden.Compiler.unary_height
#print axioms UnaryGarden.Compiler.unary_size
#print axioms UnaryGarden.Cost.physical_words
#print axioms UnaryGarden.Cost.leafWidth_bound
#print axioms UnaryGarden.Cost.program_correct
#print axioms UnaryGarden.Cost.unary_outcome_reduction
#print axioms UnaryGarden.Source.source_correct
#print axioms UnaryGarden.Source.from_boolean_formula
#print axioms UnaryGarden.Source.sparse_reduction
#print axioms UnaryGarden.Space.search_correct
#print axioms UnaryGarden.Space.full_stack
#print axioms UnaryGarden.Classes.outcome_classes
#print axioms UnaryGarden.Classes.previous_polynomial
#print axioms UnaryGarden.Classes.compose_reductions
