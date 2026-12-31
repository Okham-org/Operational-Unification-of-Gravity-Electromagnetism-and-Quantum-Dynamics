import Modelos
import LedgerBalance
import TransferExistence
import Range
import CommonGain
import ExchangeRefinement
import Routes
import RouteGrouping
import ExchangeJoint
import ExchangeSelection
import Pool
import Rolling
import Ambiguity
import ExchangeLocal
import Pairs
import Cross
import Cycle
import Optics

-- clock-free-exchange
#print axioms LedgerBalance.internal_cancel
#print axioms LedgerBalance.subsystem
#print axioms LedgerBalance.isolated
#print axioms LedgerBalance.telescope
#print axioms LedgerBalance.affine_iff
#print axioms LedgerBalance.read_after_path
#print axioms LedgerBalance.two_channels
#print axioms LedgerBalance.channel_balance
#print axioms LedgerBalance.one_unit
#print axioms LedgerBalance.valid
#print axioms LedgerBalance.witness
#print axioms LedgerBalance.insufficient
#print axioms LedgerBalance.plan_margins
#print axioms LedgerBalance.admits_plan
#print axioms LedgerBalance.finite_channels
#print axioms FlightRange.root_slope
#print axioms FlightRange.endpoint
#print axioms FlightRange.profile
#print axioms FlightRange.eliminate
#print axioms FlightRange.rolling
#print axioms FlightRange.zero_branch
#print axioms FlightRange.late_derivative
#print axioms FlightRange.delayed_branch
#print axioms CommonGain.gain_at
#print axioms CommonGain.unique_iff
#print axioms CommonGain.held_out_iff
#print axioms CommonGain.baseline_iff
#print axioms CommonGain.error_bound
#print axioms CommonGain.incompatible
#print axioms CommonGain.box_iff

-- energy-distribution
#print axioms Refinement.monotone
#print axioms Refinement.bounded
#print axioms Refinement.carry
#print axioms Refinement.multiples
#print axioms Refinement.proportional
#print axioms Refinement.no_capacity
#print axioms Refinement.axes
#print axioms Refinement.split_axes
#print axioms Refinement.coefficient
#print axioms Refinement.classify
#print axioms Refinement.sufficient
#print axioms Refinement.rule_iff
#print axioms Refinement.full_energy_axis
#print axioms Routes.distinct_routes
#print axioms Routes.product_delivery
#print axioms Routes.independent_iff_product
#print axioms Routes.unique_independent
#print axioms Routes.binary_iff_product
#print axioms Routes.ledger_iff
#print axioms Routes.tick_plan
#print axioms Routes.forced_zero
#print axioms Routes.quadratic_identity
#print axioms Routes.quadratic_minimum
#print axioms RouteGrouping.axis
#print axioms RouteGrouping.forced
#print axioms RouteGrouping.tests_iff
#print axioms RouteGrouping.pairs_insufficient
#print axioms RouteGrouping.extends_iff_product
#print axioms RouteGrouping.extends_iff_independent
#print axioms RouteGrouping.residual_iff
#print axioms RouteGrouping.local_delivery
#print axioms RouteGrouping.diagonal_gap
#print axioms RouteGrouping.classified_ambiguity
#print axioms Joint.difference
#print axioms Joint.coordinate
#print axioms Joint.small_step
#print axioms Joint.perturb
#print axioms Joint.unique_iff
#print axioms Joint.positive_iff
#print axioms Joint.overlap_kernel
#print axioms Joint.recover
#print axioms Joint.overlap_iff
#print axioms Joint.boundary
#print axioms Selection.composition
#print axioms Selection.fixed_iff
#print axioms Selection.changed_and_stable
#print axioms Selection.mixture
#print axioms Selection.stable_all
#print axioms Selection.fresh
#print axioms Selection.calibrate
#print axioms Selection.legal
#print axioms Selection.family
#print axioms Selection.two_models
#print axioms Pool.full
#print axioms Pool.scale
#print axioms Pool.circular
#print axioms Pool.units
#print axioms Rolling.radial
#print axioms Rolling.geometry
#print axioms Rolling.solid
#print axioms Rolling.shares
#print axioms Rolling.pooled
#print axioms Rolling.range_from_pool
#print axioms Ambiguity.budget
#print axioms Ambiguity.same_ranges
#print axioms Ambiguity.matched
#print axioms Ambiguity.release
#print axioms Ambiguity.identify
#print axioms LocalPool.share
#print axioms LocalPool.split
#print axioms LocalPool.local_range
#print axioms LocalPool.water
#print axioms LocalPool.passive
#print axioms Pairs.feasible
#print axioms Pairs.binary
#print axioms Pairs.thirds
#print axioms Cross.forward
#print axioms Cross.backward
#print axioms Cross.fits_iff
#print axioms Cross.cramer
#print axioms Cross.identify
#print axioms Cross.common_iff
#print axioms Cross.unique
#print axioms Cross.third
#print axioms Cross.exists_iff
#print axioms Cycle.product
#print axioms Cycle.predict_iff
#print axioms Cycle.held_out
#print axioms Cycle.positive_iff
#print axioms Optics.global
#print axioms Optics.local_tests
#print axioms Optics.log_cycle
#print axioms Optics.exclusion
