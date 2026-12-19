-- codex-2f29, Lean axiom audit for the ordinary Burnside problem
import TwoPositions
import Membership
import Orbit
import ResidualRows
import Fourth
import PositiveLoops
import LocalActions
import TwistEleven
import TwistRow
import Opposite
import Depth
import Weighted52
import TwoShears
import Walk
import Triple
import Cycle
import FixedTrace
import ClassSum
import PlaneOrbit

#print axioms Burnside5.Burnside.TwoPositions.engel_of_finite
#print axioms Burnside5.Burnside.TwoPositions.eventually_mem
#print axioms Burnside5.Burnside.TwoPositions.finite_of_shift
#print axioms Burnside5.Burnside.TwoPositions.finite_of_two
#print axioms Burnside5.Burnside.TwoPositions.seq_mem
#print axioms Burnside5.Burnside.TwoPositions.finite_of_two_engel
#print axioms Burnside5.Burnside.TwoPositions.shear_action
#print axioms Burnside5.Burnside.TwoPositions.shear_of_map
#print axioms Burnside5.Burnside.TwoPositions.shear
#print axioms Burnside5.Burnside.TwoPositions.finite_of_one
#print axioms Burnside5.Burnside.TwoPositions.finite_partner
#print axioms Burnside5.Burnside.TwoPositions.finite_of_difference
#print axioms Burnside5.Burnside.TwoPositions.finite_of_collision
#print axioms Burnside5.Burnside.TwoPositions.finite_of_table
#print axioms Burnside5.Burnside.TwoPositions.free_iff

#print axioms Burnside5.Burnside.TwoPositions.overlap_centralizes
#print axioms Burnside5.Burnside.TwoPositions.in_edge
#print axioms Burnside5.Burnside.TwoPositions.cosets_eq_iff
#print axioms Burnside5.Burnside.TwoPositions.finite_of_cosets
#print axioms Burnside5.Burnside.TwoPositions.finite_of_membership
#print axioms Burnside5.Burnside.TwoPositions.mem_overlap
#print axioms Burnside5.Burnside.TwoPositions.finite_of_overlap
#print axioms Burnside5.Burnside.TwoPositions.overlap_iff
#print axioms Burnside5.Burnside.TwoPositions.membership_iff

#print axioms Burnside5.Burnside.TwoPositions.trivial_of_shear
#print axioms Burnside5.Burnside.TwoPositions.edge_centralizer
#print axioms Burnside5.Burnside.TwoPositions.orbit_injective
#print axioms Burnside5.Burnside.TwoPositions.project_edge
#print axioms Burnside5.Burnside.TwoPositions.commutator_fc_iff
#print axioms Burnside5.Burnside.TwoPositions.collision_fc_iff
#print axioms Burnside5.Burnside.TwoPositions.cosets_fc_iff
#print axioms Burnside5.Burnside.TwoPositions.membership_fc_iff

#print axioms Burnside5.Burnside.TwoPositions.quotient_pair
#print axioms Burnside5.Burnside.TwoPositions.internal_of_mem
#print axioms Burnside5.Burnside.TwoPositions.sparse_of_mem
#print axioms Burnside5.Burnside.TwoPositions.mem_residual
#print axioms Burnside5.Burnside.TwoPositions.ordinary
#print axioms Burnside5.Burnside.TwoPositions.internal
#print axioms Burnside5.Burnside.TwoPositions.four_survive
#print axioms Burnside5.Burnside.TwoPositions.sixth_table_iff

#print axioms Burnside5.Burnside.TwoPositions.Fourth.products
#print axioms Burnside5.Burnside.TwoPositions.Fourth.commutes_of_finite
#print axioms Burnside5.Burnside.TwoPositions.Fourth.finite_iff
#print axioms Burnside5.Burnside.TwoPositions.Fourth.cosets_iff

#print axioms Burnside5.Burnside.PositiveLoops.positive_append
#print axioms Burnside5.Burnside.PositiveLoops.stage_mono
#print axioms Burnside5.Burnside.PositiveLoops.loop_mem
#print axioms Burnside5.Burnside.PositiveLoops.stage_le
#print axioms Burnside5.Burnside.PositiveLoops.expand_length
#print axioms Burnside5.Burnside.PositiveLoops.correction
#print axioms Burnside5.Burnside.PositiveLoops.paired_length
#print axioms Burnside5.Burnside.PositiveLoops.signed_pow_short
#print axioms Burnside5.Burnside.PositiveLoops.signed_pow_mem
#print axioms Burnside5.Burnside.PositiveLoops.stages
#print axioms Burnside5.Burnside.PositiveLoops.stage_union
#print axioms Burnside5.Burnside.PositiveLoops.survives_iff
#print axioms Burnside5.Burnside.PositiveLoops.selected_le
#print axioms Burnside5.Burnside.PositiveLoops.stage_le_selected
#print axioms Burnside5.Burnside.PositiveLoops.selected_union

#print axioms Burnside5.Burnside.LocalActions.finite_ball
#print axioms Burnside5.Burnside.LocalActions.project_target
#print axioms Burnside5.Burnside.LocalActions.nonmem
#print axioms Burnside5.Burnside.LocalActions.finite_trace
#print axioms Burnside5.Burnside.LocalActions.witness_of_nonmem
#print axioms Burnside5.Burnside.LocalActions.witness_iff_nonmem
#print axioms Burnside5.Burnside.LocalActions.infinite_iff
#print axioms Burnside5.Burnside.LocalActions.fourth_iff
#print axioms Burnside5.Burnside.LocalActions.short_tuple
#print axioms Burnside5.Burnside.LocalActions.short_fifth
#print axioms Burnside5.Burnside.LocalActions.finite_collapse
#print axioms Burnside5.Burnside.LocalActions.escape
#print axioms Burnside5.Burnside.LocalActions.no_projection
#print axioms Burnside5.Burnside.LocalActions.radius_bound

#print axioms Burnside5.Burnside.TwistEleven.products
#print axioms Burnside5.Burnside.TwistEleven.noncentral
#print axioms Burnside5.Burnside.TwistEleven.counterexample

#print axioms Burnside5.Burnside.TwistRow.distance_two
#print axioms Burnside5.Burnside.TwistRow.twist_iff
#print axioms Burnside5.Burnside.TwistRow.split
#print axioms Burnside5.Burnside.TwistRow.vanish
#print axioms Burnside5.Burnside.TwistRow.nilpotent_image
#print axioms Burnside5.Burnside.TwistRow.finite_row
#print axioms Burnside5.Burnside.TwistRow.infinite_of_split
#print axioms Burnside5.Burnside.TwistRow.infinite_of_twist
#print axioms Burnside5.Burnside.TwistRow.finite_pair_iff

#print axioms Burnside5.Burnside.Opposite.collision_iff
#print axioms Burnside5.Burnside.Opposite.opposite_iff
#print axioms Burnside5.Burnside.Opposite.shifted_iff
#print axioms Burnside5.Burnside.Opposite.injective_of_mem
#print axioms Burnside5.Burnside.Opposite.trivial_of_mem

#print axioms Burnside5.Burnside.LocalActions.Depth.approximate
#print axioms Burnside5.Burnside.LocalActions.Depth.in_pre
#print axioms Burnside5.Burnside.LocalActions.Depth.derived_moves
#print axioms Burnside5.Burnside.LocalActions.Depth.obstruction

#print axioms Weighted52.High.mul
#print axioms Weighted52.High.add
#print axioms Weighted52.high_zero
#print axioms Weighted52.high_any
#print axioms Weighted52.High.sandwich
#print axioms Weighted52.High.trans
#print axioms Weighted52.High.congr_mul
#print axioms Weighted52.High.congr_pow
#print axioms Weighted52.High.fifth
#print axioms Weighted52.letter_high
#print axioms Weighted52.period
#print axioms Weighted52.horizontal
#print axioms Weighted52.vertical
#print axioms Weighted52.insertion
#print axioms Weighted52.witnesses

#print axioms Burnside5.Burnside.TwoShears.plus
#print axioms Burnside5.Burnside.TwoShears.minus
#print axioms Burnside5.Burnside.TwoShears.finite_pair
#print axioms Burnside5.Burnside.TwoShears.plus_two
#print axioms Burnside5.Burnside.TwoShears.minus_two
#print axioms Burnside5.Burnside.TwoShears.any_two
#print axioms Burnside5.Burnside.TwoShears.finite_of_two

#print axioms Burnside5.Burnside.Walk.endpoint
#print axioms Burnside5.Burnside.Walk.affine
#print axioms Burnside5.Burnside.Walk.negative
#print axioms Burnside5.Burnside.Walk.incompatible
#print axioms Burnside5.Burnside.Opposite.centralizer_iff

#print axioms Burnside5.Burnside.TripleEdge.mem_middle
#print axioms Burnside5.Burnside.TripleEdge.trivial
#print axioms Burnside5.Burnside.TripleEdge.stride
#print axioms Burnside5.Burnside.TripleEdge.three
#print axioms Burnside5.Burnside.TripleEdge.faithful

#print axioms Burnside5.Burnside.Cycle.transfer
#print axioms Burnside5.Burnside.Cycle.shared
#print axioms Burnside5.Burnside.Cycle.same
#print axioms Burnside5.Burnside.Cycle.normal

#print axioms Burnside5.Burnside.FixedTrace.invariant
#print axioms Burnside5.Burnside.FixedTrace.commute_tr
#print axioms Burnside5.Burnside.FixedTrace.fixed_right
#print axioms Burnside5.Burnside.FixedTrace.same_four
#print axioms Burnside5.Burnside.FixedTrace.plane
#print axioms Burnside5.Burnside.FixedTrace.no_inverse
#print axioms Burnside5.Burnside.FixedTrace.equal_plane
#print axioms Burnside5.Burnside.FixedTrace.exchange
#print axioms Burnside5.Burnside.FixedTrace.fixed_output
#print axioms Burnside5.Burnside.FixedTrace.symmetric_defect

#print axioms Burnside5.Burnside.ClassSum.cyclic_fifth
#print axioms Burnside5.Burnside.ClassSum.cyclic
#print axioms Burnside5.Burnside.ClassSum.fifth
#print axioms Burnside5.Burnside.ClassSum.aug_mul
#print axioms Burnside5.Burnside.ClassSum.all_powers

#print axioms Burnside5.Burnside.PlaneOrbit.shift_left
#print axioms Burnside5.Burnside.PlaneOrbit.shift_right
#print axioms Burnside5.Burnside.PlaneOrbit.distinguish
#print axioms Burnside5.Burnside.PlaneOrbit.full
#print axioms Burnside5.Burnside.PlaneOrbit.shift_grid
#print axioms Burnside5.Burnside.PlaneOrbit.y_grid
#print axioms Burnside5.Burnside.PlaneOrbit.residual
#print axioms Burnside5.Burnside.PlaneOrbit.collapse
#print axioms Burnside5.Burnside.PlaneOrbit.ordinary_iff
