module

import Champernowne

/-!
Types and transitive axioms for all declarations shown by `#print prefix Champernowne`.
The list in `checks/Declarations.tsv` follows source order. Lines for generated
declarations point to the source command that introduced them.
-/

-- Champernowne/Blocks/Basic.lean
#check Champernowne.N
#print axioms Champernowne.N
#check Champernowne.N_zero
#print axioms Champernowne.N_zero
#check Champernowne.N_succ
#print axioms Champernowne.N_succ
#check Champernowne.momentBlock
#print axioms Champernowne.momentBlock
#check Champernowne.changeBlock
#print axioms Champernowne.changeBlock
#check Champernowne.moment
#print axioms Champernowne.moment
#check Champernowne.change
#print axioms Champernowne.change
#check Champernowne.ordered
#print axioms Champernowne.ordered
#check Champernowne.family
#print axioms Champernowne.family

-- Champernowne/Blocks/Collision.lean
#check Champernowne.Blocks.collision_weight
#print axioms Champernowne.Blocks.collision_weight
#check Champernowne.Blocks.wt_succ
#print axioms Champernowne.Blocks.wt_succ
#check Champernowne.Blocks.first_collision
#print axioms Champernowne.Blocks.first_collision

-- Champernowne/Blocks/Convergence.lean
#check Champernowne.Blocks.bound
#print axioms Champernowne.Blocks.bound
#check Champernowne.Blocks.norm_block_le
#print axioms Champernowne.Blocks.norm_block_le
#check Champernowne.Blocks.bound_step
#print axioms Champernowne.Blocks.bound_step
#check Champernowne.Blocks.geometric
#print axioms Champernowne.Blocks.geometric
#check Champernowne.Blocks.summable_blocks
#print axioms Champernowne.Blocks.summable_blocks
#check Champernowne.Blocks.tail_bound
#print axioms Champernowne.Blocks.tail_bound
#check Champernowne.Blocks.prefix_cost
#print axioms Champernowne.Blocks.prefix_cost
#check Champernowne.summable_rationalBlock
#print axioms Champernowne.summable_rationalBlock
#check Champernowne.rationalBlock_tail
#print axioms Champernowne.rationalBlock_tail

-- Champernowne/Blocks/Coordinates.lean
#check Champernowne.Blocks.choose_coordinate
#print axioms Champernowne.Blocks.choose_coordinate
#check Champernowne.Blocks.scaling_intertwines
#print axioms Champernowne.Blocks.scaling_intertwines

-- Champernowne/Blocks/Detection.lean
#check Champernowne.Blocks.selected
#print axioms Champernowne.Blocks.selected
#check Champernowne.Blocks.regular_other_terms
#print axioms Champernowne.Blocks.regular_other_terms
#check Champernowne.Blocks.parameter_mem
#print axioms Champernowne.Blocks.parameter_mem
#check Champernowne.Blocks.selected_principal
#print axioms Champernowne.Blocks.selected_principal

-- Champernowne/Blocks/Digits.lean
#check Champernowne.digitTotal
#print axioms Champernowne.digitTotal
#check Champernowne.digitTotal_through
#print axioms Champernowne.digitTotal_through
#check Champernowne.digitTotal_block
#print axioms Champernowne.digitTotal_block
#check Champernowne.momentTerm
#print axioms Champernowne.momentTerm
#check Champernowne.moment_partial
#print axioms Champernowne.moment_partial
#check Champernowne.moment_hasSum
#print axioms Champernowne.moment_hasSum
#check Champernowne.moment_eq_tsum
#print axioms Champernowne.moment_eq_tsum

-- Champernowne/Blocks/Expansion.lean
#check Champernowne.Blocks.kBlock_at
#print axioms Champernowne.Blocks.kBlock_at
#check Champernowne.Blocks.summable_correction_error
#print axioms Champernowne.Blocks.summable_correction_error
#check Champernowne.Blocks.jumpAt
#print axioms Champernowne.Blocks.jumpAt
#check Champernowne.Blocks.block_expansion
#print axioms Champernowne.Blocks.block_expansion

-- Champernowne/Blocks/Finite.lean
#check Champernowne.Blocks.ascending
#print axioms Champernowne.Blocks.ascending
#check Champernowne.Blocks.forward
#print axioms Champernowne.Blocks.forward
#check Champernowne.Blocks.recurrence
#print axioms Champernowne.Blocks.recurrence
#check Champernowne.Blocks.ascending_step
#print axioms Champernowne.Blocks.ascending_step
#check Champernowne.Blocks.ascending_eq
#print axioms Champernowne.Blocks.ascending_eq
#check Champernowne.Blocks.descending_eq
#print axioms Champernowne.Blocks.descending_eq
#check Champernowne.Blocks.rationalBlock_eq
#print axioms Champernowne.Blocks.rationalBlock_eq

-- Champernowne/Blocks/FirstVariation.lean
#check Champernowne.Poles.variation
#print axioms Champernowne.Poles.variation
#check Champernowne.Poles.variation_coeff
#print axioms Champernowne.Poles.variation_coeff
#check Champernowne.Poles.variation_mul
#print axioms Champernowne.Poles.variation_mul
#check Champernowne.Poles.RegularBelow
#print axioms Champernowne.Poles.RegularBelow
#check Champernowne.Poles.regular_variation
#print axioms Champernowne.Poles.regular_variation

-- Champernowne/Blocks/Formula.lean
#check Champernowne.kBlock
#print axioms Champernowne.kBlock
#check Champernowne.blockZ
#print axioms Champernowne.blockZ
#check Champernowne.blockU
#print axioms Champernowne.blockU
#check Champernowne.blockF
#print axioms Champernowne.blockF
#check Champernowne.blockF.eq_def
#print axioms Champernowne.blockF.eq_def
#check Champernowne.blockRev
#print axioms Champernowne.blockRev
#check Champernowne.blockFront
#print axioms Champernowne.blockFront
#check Champernowne.blockBack
#print axioms Champernowne.blockBack
#check Champernowne.blockJump
#print axioms Champernowne.blockJump
#check Champernowne.blockDegree
#print axioms Champernowne.blockDegree
#check Champernowne.blockMask
#print axioms Champernowne.blockMask
#check Champernowne.blockJ
#print axioms Champernowne.blockJ

-- Champernowne/Blocks/Fraction.lean
#check Champernowne.Blocks.series_family
#print axioms Champernowne.Blocks.series_family
#check Champernowne.Blocks.IndependentOverFractions
#print axioms Champernowne.Blocks.IndependentOverFractions
#check Champernowne.Blocks.extend_fraction
#print axioms Champernowne.Blocks.extend_fraction
#check Champernowne.Blocks.series_fraction
#print axioms Champernowne.Blocks.series_fraction

-- Champernowne/Blocks/Germs.lean
#check Champernowne.Blocks.Z
#print axioms Champernowne.Blocks.Z
#check Champernowne.Blocks.U
#print axioms Champernowne.Blocks.U
#check Champernowne.Blocks.prefixGerm
#print axioms Champernowne.Blocks.prefixGerm
#check Champernowne.Blocks.bit_exists
#print axioms Champernowne.Blocks.bit_exists
#check Champernowne.Blocks.bit
#print axioms Champernowne.Blocks.bit
#check Champernowne.Blocks.bit_eq
#print axioms Champernowne.Blocks.bit_eq
#check Champernowne.Blocks.bit_moment
#print axioms Champernowne.Blocks.bit_moment
#check Champernowne.Blocks.bit_degree
#print axioms Champernowne.Blocks.bit_degree
#check Champernowne.Blocks.jump
#print axioms Champernowne.Blocks.jump
#check Champernowne.Blocks.series
#print axioms Champernowne.Blocks.series
#check Champernowne.Blocks.series.congr_simp
#print axioms Champernowne.Blocks.series.congr_simp
#check Champernowne.Blocks.germCharZero
#print axioms Champernowne.Blocks.germCharZero
#check Champernowne.Blocks.Z_at
#print axioms Champernowne.Blocks.Z_at
#check Champernowne.Blocks.Z_at_ne_one
#print axioms Champernowne.Blocks.Z_at_ne_one
#check Champernowne.Blocks.Z_at_ne
#print axioms Champernowne.Blocks.Z_at_ne
#check Champernowne.Blocks.Z_at_injective
#print axioms Champernowne.Blocks.Z_at_injective
#check Champernowne.Blocks.Z_log
#print axioms Champernowne.Blocks.Z_log
#check Champernowne.Blocks.Z_degree
#print axioms Champernowne.Blocks.Z_degree
#check Champernowne.Blocks.U_degree
#print axioms Champernowne.Blocks.U_degree

-- Champernowne/Blocks/HeightTools.lean
#check Champernowne.Blocks.Slow
#print axioms Champernowne.Blocks.Slow
#check Champernowne.Blocks.height_rat
#print axioms Champernowne.Blocks.height_rat
#check Champernowne.Blocks.Slow.complex
#print axioms Champernowne.Blocks.Slow.complex
#check Champernowne.Blocks.Slow.const
#print axioms Champernowne.Blocks.Slow.const
#check Champernowne.Blocks.Slow.op
#print axioms Champernowne.Blocks.Slow.op
#check Champernowne.Blocks.Slow.add
#print axioms Champernowne.Blocks.Slow.add
#check Champernowne.Blocks.Slow.sub
#print axioms Champernowne.Blocks.Slow.sub
#check Champernowne.Blocks.Slow.mul
#print axioms Champernowne.Blocks.Slow.mul
#check Champernowne.Blocks.Slow.div
#print axioms Champernowne.Blocks.Slow.div
#check Champernowne.Blocks.Slow.neg
#print axioms Champernowne.Blocks.Slow.neg
#check Champernowne.Blocks.Slow.inv
#print axioms Champernowne.Blocks.Slow.inv
#check Champernowne.Blocks.Slow.pow
#print axioms Champernowne.Blocks.Slow.pow
#check Champernowne.Blocks.Slow.ite
#print axioms Champernowne.Blocks.Slow.ite
#check Champernowne.Blocks.Slow.sum
#print axioms Champernowne.Blocks.Slow.sum
#check Champernowne.Blocks.Slow.eval
#print axioms Champernowne.Blocks.Slow.eval
#check Champernowne.Blocks.digits_le
#print axioms Champernowne.Blocks.digits_le
#check Champernowne.Blocks.digits_shift_le
#print axioms Champernowne.Blocks.digits_shift_le
#check Champernowne.Blocks.small_power
#print axioms Champernowne.Blocks.small_power
#check Champernowne.Blocks.base_unit
#print axioms Champernowne.Blocks.base_unit
#check Champernowne.Blocks.base_unit_inv
#print axioms Champernowne.Blocks.base_unit_inv
#check Champernowne.Blocks.digit_unit
#print axioms Champernowne.Blocks.digit_unit

-- Champernowne/Blocks/Heights.lean
#check Champernowne.kBlock_le
#print axioms Champernowne.kBlock_le
#check Champernowne.kBlock_tendsto
#print axioms Champernowne.kBlock_tendsto
#check Champernowne.kBlock_small
#print axioms Champernowne.kBlock_small
#check Champernowne.N_shift_le
#print axioms Champernowne.N_shift_le
#check Champernowne.blockZ_unit
#print axioms Champernowne.blockZ_unit
#check Champernowne.blockU_unit
#print axioms Champernowne.blockU_unit
#check Champernowne.blockZ_slow
#print axioms Champernowne.blockZ_slow
#check Champernowne.blockF_slow
#print axioms Champernowne.blockF_slow
#check Champernowne.blockRev_slow
#print axioms Champernowne.blockRev_slow
#check Champernowne.blockFront_slow
#print axioms Champernowne.blockFront_slow
#check Champernowne.blockBack_slow
#print axioms Champernowne.blockBack_slow
#check Champernowne.blockJ_slow
#print axioms Champernowne.blockJ_slow
#check Champernowne.blockJ_small
#print axioms Champernowne.blockJ_small

-- Champernowne/Blocks/Identification.lean
#check Champernowne.rationalBlock_forward
#print axioms Champernowne.rationalBlock_forward
#check Champernowne.rationalBlock_change
#print axioms Champernowne.rationalBlock_change
#check Champernowne.summable_momentBlock
#print axioms Champernowne.summable_momentBlock
#check Champernowne.summable_masked_change
#print axioms Champernowne.summable_masked_change
#check Champernowne.ordered_blocks
#print axioms Champernowne.ordered_blocks
#check Champernowne.family_blocks
#print axioms Champernowne.family_blocks

-- Champernowne/Blocks/Independence.lean
#check Champernowne.Poles.derivative_vars
#print axioms Champernowne.Poles.derivative_vars
#check Champernowne.Poles.derivative_ne_zero
#print axioms Champernowne.Poles.derivative_ne_zero
#check Champernowne.Poles.derivative_degree_lt
#print axioms Champernowne.Poles.derivative_degree_lt
#check Champernowne.Poles.Detects
#print axioms Champernowne.Poles.Detects
#check Champernowne.Poles.aeval_mem
#print axioms Champernowne.Poles.aeval_mem
#check Champernowne.Poles.independent
#print axioms Champernowne.Poles.independent

-- Champernowne/Blocks/Local.lean
#check Champernowne.Poles.Safe
#print axioms Champernowne.Poles.Safe
#check Champernowne.Poles.Safe.mul
#print axioms Champernowne.Poles.Safe.mul
#check Champernowne.Poles.regular
#print axioms Champernowne.Poles.regular
#check Champernowne.Poles.regular_mem
#print axioms Champernowne.Poles.regular_mem
#check Champernowne.Poles.regular_inv
#print axioms Champernowne.Poles.regular_inv
#check Champernowne.Poles.regular_eventually
#print axioms Champernowne.Poles.regular_eventually
#check Champernowne.Poles.regular_avoid
#print axioms Champernowne.Poles.regular_avoid

-- Champernowne/Blocks/Pairing.lean
#check Champernowne.Blocks.leading
#print axioms Champernowne.Blocks.leading
#check Champernowne.Blocks.leading_mem
#print axioms Champernowne.Blocks.leading_mem
#check Champernowne.Blocks.leading_pairing
#print axioms Champernowne.Blocks.leading_pairing

-- Champernowne/Blocks/Pole.lean
#check Champernowne.Blocks.nonregular
#print axioms Champernowne.Blocks.nonregular
#check Champernowne.Blocks.detects_series
#print axioms Champernowne.Blocks.detects_series
#check Champernowne.Blocks.series_independent
#print axioms Champernowne.Blocks.series_independent

-- Champernowne/Blocks/Prefix.lean
#check Champernowne.blockEntry
#print axioms Champernowne.blockEntry
#check Champernowne.rationalBlock
#print axioms Champernowne.rationalBlock
#check Champernowne.prefixAt
#print axioms Champernowne.prefixAt
#check Champernowne.blockPrefix
#print axioms Champernowne.blockPrefix

-- Champernowne/Blocks/PrefixHeight.lean
#check Champernowne.Blocks.nat_height_le
#print axioms Champernowne.Blocks.nat_height_le
#check Champernowne.Blocks.exponent_le
#print axioms Champernowne.Blocks.exponent_le
#check Champernowne.Blocks.entry_le
#print axioms Champernowne.Blocks.entry_le
#check Champernowne.Blocks.numerator
#print axioms Champernowne.Blocks.numerator
#check Champernowne.Blocks.numerator_le
#print axioms Champernowne.Blocks.numerator_le
#check Champernowne.Blocks.numerator_eq
#print axioms Champernowne.Blocks.numerator_eq
#check Champernowne.Blocks.prefix_height
#print axioms Champernowne.Blocks.prefix_height
#check Champernowne.blockPrefix_height
#print axioms Champernowne.blockPrefix_height

-- Champernowne/Blocks/Principal.lean
#check Champernowne.Poles.Congr
#print axioms Champernowne.Poles.Congr
#check Champernowne.Poles.Congr.add
#print axioms Champernowne.Poles.Congr.add
#check Champernowne.Poles.Congr.mul
#print axioms Champernowne.Poles.Congr.mul
#check Champernowne.Poles.Congr.sum
#print axioms Champernowne.Poles.Congr.sum
#check Champernowne.Poles.Congr.high
#print axioms Champernowne.Poles.Congr.high
#check Champernowne.Poles.F_mem
#print axioms Champernowne.Poles.F_mem
#check Champernowne.Poles.rev_mem
#print axioms Champernowne.Poles.rev_mem
#check Champernowne.Poles.back_mem
#print axioms Champernowne.Poles.back_mem
#check Champernowne.Poles.jump_mem
#print axioms Champernowne.Poles.jump_mem
#check Champernowne.Poles.F_principal
#print axioms Champernowne.Poles.F_principal
#check Champernowne.Poles.jump_principal
#print axioms Champernowne.Poles.jump_principal

-- Champernowne/Blocks/Regularity.lean
#check Champernowne.Blocks.base_inv_mem
#print axioms Champernowne.Blocks.base_inv_mem
#check Champernowne.Blocks.Z_mem
#print axioms Champernowne.Blocks.Z_mem
#check Champernowne.Blocks.U_mem
#print axioms Champernowne.Blocks.U_mem
#check Champernowne.Blocks.U_unit
#print axioms Champernowne.Blocks.U_unit
#check Champernowne.Blocks.fixedRing
#print axioms Champernowne.Blocks.fixedRing
#check Champernowne.Blocks.fixed_mem
#print axioms Champernowne.Blocks.fixed_mem
#check Champernowne.Blocks.fixed_inv
#print axioms Champernowne.Blocks.fixed_inv
#check Champernowne.Blocks.z_succ
#print axioms Champernowne.Blocks.z_succ
#check Champernowne.Blocks.series_mem
#print axioms Champernowne.Blocks.series_mem
#check Champernowne.Blocks.parameter
#print axioms Champernowne.Blocks.parameter
#check Champernowne.Blocks.LocalRings.mk
#print axioms Champernowne.Blocks.LocalRings.mk
#check Champernowne.Blocks.LocalRings.casesOn
#print axioms Champernowne.Blocks.LocalRings.casesOn
#check Champernowne.Blocks.LocalRings.ctorIdx
#print axioms Champernowne.Blocks.LocalRings.ctorIdx
#check Champernowne.Blocks.LocalRings.mk.noConfusion
#print axioms Champernowne.Blocks.LocalRings.mk.noConfusion
#check Champernowne.Blocks.LocalRings.noConfusion
#print axioms Champernowne.Blocks.LocalRings.noConfusion
#check Champernowne.Blocks.LocalRings.noConfusionType
#print axioms Champernowne.Blocks.LocalRings.noConfusionType
#check Champernowne.Blocks.LocalRings.recOn
#print axioms Champernowne.Blocks.LocalRings.recOn
#check Champernowne.Blocks.LocalRings.rec
#print axioms Champernowne.Blocks.LocalRings.rec
#check Champernowne.Blocks.LocalRings.mk.inj
#print axioms Champernowne.Blocks.LocalRings.mk.inj
#check Champernowne.Blocks.LocalRings.mk.injEq
#print axioms Champernowne.Blocks.LocalRings.mk.injEq
#check Champernowne.Blocks.LocalRings.mk.sizeOf_spec
#print axioms Champernowne.Blocks.LocalRings.mk.sizeOf_spec
#check Champernowne.Blocks.LocalRings
#print axioms Champernowne.Blocks.LocalRings
#check Champernowne.Blocks.LocalRings.V
#print axioms Champernowne.Blocks.LocalRings.V
#check Champernowne.Blocks.LocalRings.regular
#print axioms Champernowne.Blocks.LocalRings.regular
#check Champernowne.Blocks.LocalRings.inverse
#print axioms Champernowne.Blocks.LocalRings.inverse
#check Champernowne.Blocks.LocalRings.eventual
#print axioms Champernowne.Blocks.LocalRings.eventual
#check Champernowne.Blocks.LocalRings.avoid
#print axioms Champernowne.Blocks.LocalRings.avoid
#check Champernowne.Blocks.localRings_nonempty
#print axioms Champernowne.Blocks.localRings_nonempty

-- Champernowne/Blocks/Remainder.lean
#check Champernowne.Blocks.corrected
#print axioms Champernowne.Blocks.corrected
#check Champernowne.Blocks.corrected_succ
#print axioms Champernowne.Blocks.corrected_succ
#check Champernowne.Blocks.corrected_eq_prefix
#print axioms Champernowne.Blocks.corrected_eq_prefix
#check Champernowne.Blocks.corrected_step
#print axioms Champernowne.Blocks.corrected_step
#check Champernowne.Blocks.Slow.exp_bound
#print axioms Champernowne.Blocks.Slow.exp_bound
#check Champernowne.Blocks.small_back
#print axioms Champernowne.Blocks.small_back
#check Champernowne.Blocks.double_exp
#print axioms Champernowne.Blocks.double_exp
#check Champernowne.block_telescope
#print axioms Champernowne.block_telescope
#check Champernowne.block_remainder
#print axioms Champernowne.block_remainder

-- Champernowne/Blocks/Scales.lean
#check Champernowne.kBlock_next
#print axioms Champernowne.kBlock_next
#check Champernowne.N_identity
#print axioms Champernowne.N_identity
#check Champernowne.N_estimate
#print axioms Champernowne.N_estimate
#check Champernowne.Blocks.base_gt
#print axioms Champernowne.Blocks.base_gt
#check Champernowne.Blocks.k_real
#print axioms Champernowne.Blocks.k_real
#check Champernowne.Blocks.scaleRatio
#print axioms Champernowne.Blocks.scaleRatio
#check Champernowne.Blocks.scaleRatio_bounds
#print axioms Champernowne.Blocks.scaleRatio_bounds
#check Champernowne.Blocks.blockZ_div
#print axioms Champernowne.Blocks.blockZ_div
#check Champernowne.Blocks.log_per_digit
#print axioms Champernowne.Blocks.log_per_digit
#check Champernowne.Blocks.log_Z
#print axioms Champernowne.Blocks.log_Z
#check Champernowne.Blocks.N_rate_bounds
#print axioms Champernowne.Blocks.N_rate_bounds
#check Champernowne.Blocks.blockU_log
#print axioms Champernowne.Blocks.blockU_log
#check Champernowne.blockU_decay
#print axioms Champernowne.blockU_decay
#check Champernowne.Blocks.ratio_exists
#print axioms Champernowne.Blocks.ratio_exists
#check Champernowne.Blocks.rho
#print axioms Champernowne.Blocks.rho
#check Champernowne.Blocks.rho.congr_simp
#print axioms Champernowne.Blocks.rho.congr_simp
#check Champernowne.Blocks.rho_range
#print axioms Champernowne.Blocks.rho_range
#check Champernowne.Blocks.rho_limit
#print axioms Champernowne.Blocks.rho_limit
#check Champernowne.Blocks.wt
#print axioms Champernowne.Blocks.wt
#check Champernowne.Blocks.wt.congr_simp
#print axioms Champernowne.Blocks.wt.congr_simp
#check Champernowne.Blocks.wt_pos
#print axioms Champernowne.Blocks.wt_pos
#check Champernowne.Blocks.wt_strict
#print axioms Champernowne.Blocks.wt_strict
#check Champernowne.Blocks.wt_tendsto
#print axioms Champernowne.Blocks.wt_tendsto
#check Champernowne.Blocks.wt_limit
#print axioms Champernowne.Blocks.wt_limit
#check Champernowne.Blocks.wt_comparison
#print axioms Champernowne.Blocks.wt_comparison

-- Champernowne/Blocks/Scaling.lean
#check Champernowne.Poles.integer_coordinates
#print axioms Champernowne.Poles.integer_coordinates
#check Champernowne.Poles.scaling_exists
#print axioms Champernowne.Poles.scaling_exists
#check Champernowne.Poles.scale
#print axioms Champernowne.Poles.scale
#check Champernowne.Poles.scale_unit
#print axioms Champernowne.Poles.scale_unit
#check Champernowne.Poles.scale_mul
#print axioms Champernowne.Poles.scale_mul
#check Champernowne.Poles.scale_polynomial
#print axioms Champernowne.Poles.scale_polynomial
#check Champernowne.Poles.scale_ne_eventually
#print axioms Champernowne.Poles.scale_ne_eventually

-- Champernowne/Blocks/Series.lean
#check Champernowne.formalSeries
#print axioms Champernowne.formalSeries
#check Champernowne.formalSeries_coeff
#print axioms Champernowne.formalSeries_coeff
#check Champernowne.formalSeries_zero
#print axioms Champernowne.formalSeries_zero
#check Champernowne.formalSeries_mem
#print axioms Champernowne.formalSeries_mem
#check Champernowne.formalSeries_finite
#print axioms Champernowne.formalSeries_finite

-- Champernowne/Blocks/Specialization.lean
#check Champernowne.Blocks.jump_eq
#print axioms Champernowne.Blocks.jump_eq
#check Champernowne.Blocks.term_eq
#print axioms Champernowne.Blocks.term_eq
#check Champernowne.Blocks.series_rate
#print axioms Champernowne.Blocks.series_rate

-- Champernowne/Core/Arithmetic.lean
#check Champernowne.VarRep.mono
#print axioms Champernowne.VarRep.mono
#check Champernowne.VarRep.reindex
#print axioms Champernowne.VarRep.reindex
#check Champernowne.VarRep.exact
#print axioms Champernowne.VarRep.exact
#check Champernowne.VarRep.add
#print axioms Champernowne.VarRep.add
#check Champernowne.VarRep.mul
#print axioms Champernowne.VarRep.mul
#check Champernowne.repRing
#print axioms Champernowne.repRing

-- Champernowne/Core/Basic.lean
#check Champernowne.Base
#print axioms Champernowne.Base
#check Champernowne.Mask
#print axioms Champernowne.Mask
#check Champernowne.Label
#print axioms Champernowne.Label
#check Champernowne.CoeffField
#print axioms Champernowne.CoeffField
#check Champernowne.NumField
#print axioms Champernowne.NumField
#check Champernowne.HeightO
#print axioms Champernowne.HeightO
#check Champernowne.UnitSeq
#print axioms Champernowne.UnitSeq
#check Champernowne.ApproxAt
#print axioms Champernowne.ApproxAt
#check Champernowne.Represented
#print axioms Champernowne.Represented
#check Champernowne.BOn
#print axioms Champernowne.BOn
#check Champernowne.B
#print axioms Champernowne.B

-- Champernowne/Core/Growth.lean
#check Champernowne.ExpO
#print axioms Champernowne.ExpO
#check Champernowne.ExpO.const
#print axioms Champernowne.ExpO.const
#check Champernowne.HeightO.expO
#print axioms Champernowne.HeightO.expO
#check Champernowne.ExpO.mul
#print axioms Champernowne.ExpO.mul
#check Champernowne.ExpO.add
#print axioms Champernowne.ExpO.add
#check Champernowne.rapid_zero
#print axioms Champernowne.rapid_zero
#check Champernowne.Rapid.add
#print axioms Champernowne.Rapid.add
#check Champernowne.Rapid.mul_expO
#print axioms Champernowne.Rapid.mul_expO
#check Champernowne.Rapid.sum
#print axioms Champernowne.Rapid.sum

-- Champernowne/Core/Height.lean
#check Champernowne.exists_auxUnit
#print axioms Champernowne.exists_auxUnit
#check Champernowne.auxUnit_mul
#print axioms Champernowne.auxUnit_mul
#check Champernowne.auxUnit_one
#print axioms Champernowne.auxUnit_one
#check Champernowne.auxUnit_pow
#print axioms Champernowne.auxUnit_pow
#check Champernowne.unitSeq_pow
#print axioms Champernowne.unitSeq_pow
#check Champernowne.HeightO.const
#print axioms Champernowne.HeightO.const
#check Champernowne.HeightO.mul
#print axioms Champernowne.HeightO.mul
#check Champernowne.UnitSeq.mono
#print axioms Champernowne.UnitSeq.mono
#check Champernowne.UnitSeq.mul
#print axioms Champernowne.UnitSeq.mul
#check Champernowne.UnitSeq.one
#print axioms Champernowne.UnitSeq.one

-- Champernowne/Core/Input.lean
#check Champernowne.ST₀.mono
#print axioms Champernowne.ST₀.mono
#check Champernowne.st₀_period
#print axioms Champernowne.st₀_period
#check Champernowne.st₀_bot
#print axioms Champernowne.st₀_bot

-- Champernowne/Core/Moving.lean
#check Champernowne.VarApproxAt
#print axioms Champernowne.VarApproxAt
#check Champernowne.VarRep
#print axioms Champernowne.VarRep
#check Champernowne.PolySum
#print axioms Champernowne.PolySum
#check Champernowne.combine
#print axioms Champernowne.combine
#check Champernowne.HasSize
#print axioms Champernowne.HasSize
#check Champernowne.Moving
#print axioms Champernowne.Moving
#check Champernowne.Rapid
#print axioms Champernowne.Rapid

-- Champernowne/Core/Scale.lean
#check Champernowne.represented_iff
#print axioms Champernowne.represented_iff
#check Champernowne.Represented.reindex
#print axioms Champernowne.Represented.reindex
#check Champernowne.BOn_reindex
#print axioms Champernowne.BOn_reindex
#check Champernowne.B_le_BOn
#print axioms Champernowne.B_le_BOn
#check Champernowne.Represented.mem
#print axioms Champernowne.Represented.mem
#check Champernowne.Represented.algebraic
#print axioms Champernowne.Represented.algebraic
#check Champernowne.Represented.add
#print axioms Champernowne.Represented.add
#check Champernowne.Represented.mul
#print axioms Champernowne.Represented.mul
#check Champernowne.represented_adjoin
#print axioms Champernowne.represented_adjoin
#check Champernowne.clear_one
#print axioms Champernowne.clear_one
#check Champernowne.clear_tuple
#print axioms Champernowne.clear_tuple
#check Champernowne.common_data
#print axioms Champernowne.common_data

-- Champernowne/Core/Sequential.lean
#check Champernowne.Sequential
#print axioms Champernowne.Sequential

-- Champernowne/Core/Translate.lean
#check Champernowne.Sequential.rapid_coeff
#print axioms Champernowne.Sequential.rapid_coeff
#check Champernowne.shift
#print axioms Champernowne.shift
#check Champernowne.shift_inverse
#print axioms Champernowne.shift_inverse
#check Champernowne.eval_shift
#print axioms Champernowne.eval_shift
#check Champernowne.eval_sum
#print axioms Champernowne.eval_sum
#check Champernowne.VarRep.expO
#print axioms Champernowne.VarRep.expO
#check Champernowne.Sequential.add_prefix
#print axioms Champernowne.Sequential.add_prefix

-- Champernowne/Core/Uniform.lean
#check Champernowne.Sequential.moving
#print axioms Champernowne.Sequential.moving

-- Champernowne/Digits/Approximation.lean
#check Champernowne.Digits.AB.system
#print axioms Champernowne.Digits.AB.system
#check Champernowne.Digits.AB.vec
#print axioms Champernowne.Digits.AB.vec
#check Champernowne.Digits.AB.vector
#print axioms Champernowne.Digits.AB.vector
#check Champernowne.Digits.AB.vector_eq
#print axioms Champernowne.Digits.AB.vector_eq
#check Champernowne.Digits.AB.system_li
#print axioms Champernowne.Digits.AB.system_li
#check Champernowne.Digits.AB.system_mem
#print axioms Champernowne.Digits.AB.system_mem
#check Champernowne.Digits.AB.arch_eval
#print axioms Champernowne.Digits.AB.arch_eval
#check Champernowne.Digits.AB.marks
#print axioms Champernowne.Digits.AB.marks
#check Champernowne.Digits.AB.product_estimate
#print axioms Champernowne.Digits.AB.product_estimate
#check Champernowne.Digits.AB.vec_ne
#print axioms Champernowne.Digits.AB.vec_ne
#check Champernowne.Digits.AB.height_estimate
#print axioms Champernowne.Digits.AB.height_estimate

-- Champernowne/Digits/Binary.lean
#check Champernowne.Digits.binaryWeight
#print axioms Champernowne.Digits.binaryWeight
#check Champernowne.Digits.thue
#print axioms Champernowne.Digits.thue
#check Champernowne.Digits.thueWord
#print axioms Champernowne.Digits.thueWord
#check Champernowne.Digits.binaryWeight_div
#print axioms Champernowne.Digits.binaryWeight_div
#check Champernowne.Digits.thue_even
#print axioms Champernowne.Digits.thue_even
#check Champernowne.Digits.thue_odd
#print axioms Champernowne.Digits.thue_odd
#check Champernowne.Digits.binaryWeight_block
#print axioms Champernowne.Digits.binaryWeight_block
#check Champernowne.Digits.thue_block
#print axioms Champernowne.Digits.thue_block
#check Champernowne.Digits.thue_factorCount_block
#print axioms Champernowne.Digits.thue_factorCount_block
#check Champernowne.Digits.thue_factorCount
#print axioms Champernowne.Digits.thue_factorCount
#check Champernowne.Digits.binaryWeight_complement
#print axioms Champernowne.Digits.binaryWeight_complement
#check Champernowne.Digits.thue_power
#print axioms Champernowne.Digits.thue_power
#check Champernowne.Digits.thue_aperiodic
#print axioms Champernowne.Digits.thue_aperiodic
#check Champernowne.Digits.thue_nonterminal
#print axioms Champernowne.Digits.thue_nonterminal

-- Champernowne/Digits/Compression.lean
#check Champernowne.Digits.slots
#print axioms Champernowne.Digits.slots
#check Champernowne.Digits.cost
#print axioms Champernowne.Digits.cost
#check Champernowne.Digits.cost_nonneg
#print axioms Champernowne.Digits.cost_nonneg
#check Champernowne.Digits.Sheet.mk
#print axioms Champernowne.Digits.Sheet.mk
#check Champernowne.Digits.Sheet.casesOn
#print axioms Champernowne.Digits.Sheet.casesOn
#check Champernowne.Digits.Sheet.ctorIdx
#print axioms Champernowne.Digits.Sheet.ctorIdx
#check Champernowne.Digits.Sheet.mk.noConfusion
#print axioms Champernowne.Digits.Sheet.mk.noConfusion
#check Champernowne.Digits.Sheet.noConfusion
#print axioms Champernowne.Digits.Sheet.noConfusion
#check Champernowne.Digits.Sheet.noConfusionType
#print axioms Champernowne.Digits.Sheet.noConfusionType
#check Champernowne.Digits.Sheet.recOn
#print axioms Champernowne.Digits.Sheet.recOn
#check Champernowne.Digits.Sheet.rec
#print axioms Champernowne.Digits.Sheet.rec
#check Champernowne.Digits.Sheet.mk.inj
#print axioms Champernowne.Digits.Sheet.mk.inj
#check Champernowne.Digits.Sheet.mk.injEq
#print axioms Champernowne.Digits.Sheet.mk.injEq
#check Champernowne.Digits.Sheet.mk.sizeOf_spec
#print axioms Champernowne.Digits.Sheet.mk.sizeOf_spec
#check Champernowne.Digits.Sheet
#print axioms Champernowne.Digits.Sheet
#check Champernowne.Digits.Sheet.y
#print axioms Champernowne.Digits.Sheet.y
#check Champernowne.Digits.Sheet.bound
#print axioms Champernowne.Digits.Sheet.bound
#check Champernowne.Digits.Sheet.point
#print axioms Champernowne.Digits.Sheet.point
#check Champernowne.Digits.Sheet.upper
#print axioms Champernowne.Digits.Sheet.upper
#check Champernowne.Digits.Sheet.lower
#print axioms Champernowne.Digits.Sheet.lower
#check Champernowne.Digits.Sheet.select
#print axioms Champernowne.Digits.Sheet.select
#check Champernowne.Digits.Sheet.value
#print axioms Champernowne.Digits.Sheet.value
#check Champernowne.Digits.Marks.Key
#print axioms Champernowne.Digits.Marks.Key
#check Champernowne.Digits.Marks.key
#print axioms Champernowne.Digits.Marks.key
#check Champernowne.Digits.Marks.key_mem
#print axioms Champernowne.Digits.Marks.key_mem
#check Champernowne.Digits.Marks.weights_key
#print axioms Champernowne.Digits.Marks.weights_key
#check Champernowne.Digits.Marks.sheet
#print axioms Champernowne.Digits.Marks.sheet

-- Champernowne/Digits/Consequences.lean
#check Champernowne.Digits.reciprocal
#print axioms Champernowne.Digits.reciprocal
#check Champernowne.Digits.letter
#print axioms Champernowne.Digits.letter
#check Champernowne.Digits.reciprocal_mem
#print axioms Champernowne.Digits.reciprocal_mem
#check Champernowne.Digits.reciprocal_ne_zero
#print axioms Champernowne.Digits.reciprocal_ne_zero
#check Champernowne.Digits.norm_reciprocal
#print axioms Champernowne.Digits.norm_reciprocal
#check Champernowne.Digits.letters_finite
#print axioms Champernowne.Digits.letters_finite
#check Champernowne.Digits.letters_mem
#print axioms Champernowne.Digits.letters_mem
#check Champernowne.Digits.digitsValue_series
#print axioms Champernowne.Digits.digitsValue_series
#check Champernowne.Digits.digitsValue_mem
#print axioms Champernowne.Digits.digitsValue_mem
#check Champernowne.Digits.of_series_mem
#print axioms Champernowne.Digits.of_series_mem
#check Champernowne.Digits.mem_of_prefixes
#print axioms Champernowne.Digits.mem_of_prefixes
#check Champernowne.Digits.mem_of_factor_bounds
#print axioms Champernowne.Digits.mem_of_factor_bounds
#check Champernowne.Digits.mem_of_good_lengths
#print axioms Champernowne.Digits.mem_of_good_lengths
#check Champernowne.Digits.mem_of_log_edits
#print axioms Champernowne.Digits.mem_of_log_edits
#check Champernowne.Digits.prefixConsequences_of_not_mem
#print axioms Champernowne.Digits.prefixConsequences_of_not_mem

-- Champernowne/Digits/Defs.lean
#check Champernowne.Digits.window
#print axioms Champernowne.Digits.window
#check Champernowne.Digits.complexity
#print axioms Champernowne.Digits.complexity
#check Champernowne.Digits.factorCount
#print axioms Champernowne.Digits.factorCount
#check Champernowne.Digits.hamming
#print axioms Champernowne.Digits.hamming
#check Champernowne.Digits.SimplePrefix
#print axioms Champernowne.Digits.SimplePrefix
#check Champernowne.Digits.digit
#print axioms Champernowne.Digits.digit
#check Champernowne.Digits.digitsValue
#print axioms Champernowne.Digits.digitsValue
#check Champernowne.Digits.GoodLengths
#print axioms Champernowne.Digits.GoodLengths
#check Champernowne.Digits.LinearComplexity
#print axioms Champernowne.Digits.LinearComplexity
#check Champernowne.Digits.series
#print axioms Champernowne.Digits.series
#check Champernowne.Digits.IsDigitSeries
#print axioms Champernowne.Digits.IsDigitSeries
#check Champernowne.DField
#print axioms Champernowne.DField
#check Champernowne.prefixConsequences
#print axioms Champernowne.prefixConsequences

-- Champernowne/Digits/Encoding.lean
#check Champernowne.Digits.Encoded
#print axioms Champernowne.Digits.Encoded
#check Champernowne.Digits.Encoded.congr
#print axioms Champernowne.Digits.Encoded.congr
#check Champernowne.Digits.Encoded.add
#print axioms Champernowne.Digits.Encoded.add
#check Champernowne.Digits.Encoded.approx
#print axioms Champernowne.Digits.Encoded.approx
#check Champernowne.Digits.Encoded.fixed
#print axioms Champernowne.Digits.Encoded.fixed
#check Champernowne.Digits.Encoded.powers
#print axioms Champernowne.Digits.Encoded.powers
#check Champernowne.Digits.Encoded.sparse
#print axioms Champernowne.Digits.Encoded.sparse

-- Champernowne/Digits/Error.lean
#check Champernowne.Digits.complexity_map
#print axioms Champernowne.Digits.complexity_map
#check Champernowne.Digits.factorCount_map
#print axioms Champernowne.Digits.factorCount_map
#check Champernowne.Digits.hamming_map
#print axioms Champernowne.Digits.hamming_map
#check Champernowne.Digits.project
#print axioms Champernowne.Digits.project
#check Champernowne.Digits.project_mem
#print axioms Champernowne.Digits.project_mem
#check Champernowne.Digits.project_self
#print axioms Champernowne.Digits.project_self
#check Champernowne.Digits.projected_changes
#print axioms Champernowne.Digits.projected_changes
#check Champernowne.Digits.represented_tuple_of_edits
#print axioms Champernowne.Digits.represented_tuple_of_edits
#check Champernowne.Digits.represented_of_edits
#print axioms Champernowne.Digits.represented_of_edits

-- Champernowne/Digits/Liminf.lean
#check Champernowne.Digits.AB.linear_coordinates
#print axioms Champernowne.Digits.AB.linear_coordinates
#check Champernowne.Digits.AB.bounded_combination
#print axioms Champernowne.Digits.AB.bounded_combination
#check Champernowne.Digits.AB.impossible
#print axioms Champernowne.Digits.AB.impossible
#check Champernowne.Digits.AB.irrational_excluded
#print axioms Champernowne.Digits.AB.irrational_excluded
#check Champernowne.Digits.not_mem_of_good_lengths
#print axioms Champernowne.Digits.not_mem_of_good_lengths
#check Champernowne.Digits.transcendental_of_good_lengths
#print axioms Champernowne.Digits.transcendental_of_good_lengths

-- Champernowne/Digits/Limits.lean
#check Champernowne.Digits.goodLengths_iff
#print axioms Champernowne.Digits.goodLengths_iff
#check Champernowne.Digits.transcendental_of_liminf
#print axioms Champernowne.Digits.transcendental_of_liminf
#check Champernowne.Digits.mem_of_common_lengths
#print axioms Champernowne.Digits.mem_of_common_lengths
#check Champernowne.Digits.minDistance
#print axioms Champernowne.Digits.minDistance
#check Champernowne.Digits.minDistance_witness
#print axioms Champernowne.Digits.minDistance_witness
#check Champernowne.Digits.minDistance_le
#print axioms Champernowne.Digits.minDistance_le
#check Champernowne.Digits.hamming_limit_iff
#print axioms Champernowne.Digits.hamming_limit_iff
#check Champernowne.Digits.minDistance_limit
#print axioms Champernowne.Digits.minDistance_limit

-- Champernowne/Digits/Marks.lean
#check Champernowne.Digits.window_eq_iff
#print axioms Champernowne.Digits.window_eq_iff
#check Champernowne.Digits.finite_windows
#print axioms Champernowne.Digits.finite_windows
#check Champernowne.Digits.complexity_le_factorCount
#print axioms Champernowne.Digits.complexity_le_factorCount
#check Champernowne.Digits.pad
#print axioms Champernowne.Digits.pad
#check Champernowne.Digits.padded_complexity
#print axioms Champernowne.Digits.padded_complexity
#check Champernowne.Digits.small_increment
#print axioms Champernowne.Digits.small_increment
#check Champernowne.Digits.truncateWord
#print axioms Champernowne.Digits.truncateWord
#check Champernowne.Digits.Marks.mk
#print axioms Champernowne.Digits.Marks.mk
#check Champernowne.Digits.Marks.casesOn
#print axioms Champernowne.Digits.Marks.casesOn
#check Champernowne.Digits.Marks.ctorIdx
#print axioms Champernowne.Digits.Marks.ctorIdx
#check Champernowne.Digits.Marks.mk.noConfusion
#print axioms Champernowne.Digits.Marks.mk.noConfusion
#check Champernowne.Digits.Marks.noConfusion
#print axioms Champernowne.Digits.Marks.noConfusion
#check Champernowne.Digits.Marks.noConfusionType
#print axioms Champernowne.Digits.Marks.noConfusionType
#check Champernowne.Digits.Marks.recOn
#print axioms Champernowne.Digits.Marks.recOn
#check Champernowne.Digits.Marks.rec
#print axioms Champernowne.Digits.Marks.rec
#check Champernowne.Digits.Marks.mk.inj
#print axioms Champernowne.Digits.Marks.mk.inj
#check Champernowne.Digits.Marks.mk.injEq
#print axioms Champernowne.Digits.Marks.mk.injEq
#check Champernowne.Digits.Marks.mk.sizeOf_spec
#print axioms Champernowne.Digits.Marks.mk.sizeOf_spec
#check Champernowne.Digits.Marks
#print axioms Champernowne.Digits.Marks
#check Champernowne.Digits.Marks.l
#print axioms Champernowne.Digits.Marks.l
#check Champernowne.Digits.Marks.low
#print axioms Champernowne.Digits.Marks.low
#check Champernowne.Digits.Marks.high
#print axioms Champernowne.Digits.Marks.high
#check Champernowne.Digits.Marks.types
#print axioms Champernowne.Digits.Marks.types
#check Champernowne.Digits.Marks.few
#print axioms Champernowne.Digits.Marks.few
#check Champernowne.Digits.Marks.first
#print axioms Champernowne.Digits.Marks.first
#check Champernowne.Digits.Marks.recurrent
#print axioms Champernowne.Digits.Marks.recurrent
#check Champernowne.Digits.Marks.deterministic
#print axioms Champernowne.Digits.Marks.deterministic
#check Champernowne.Digits.Marks.count
#print axioms Champernowne.Digits.Marks.count
#check Champernowne.Digits.exists_marks
#print axioms Champernowne.Digits.exists_marks

-- Champernowne/Digits/Overlap.lean
#check Champernowne.Digits.Budget
#print axioms Champernowne.Digits.Budget
#check Champernowne.Digits.Budget.mono
#print axioms Champernowne.Digits.Budget.mono
#check Champernowne.Digits.Budget.zero
#print axioms Champernowne.Digits.Budget.zero
#check Champernowne.Digits.Budget.one
#print axioms Champernowne.Digits.Budget.one
#check Champernowne.Digits.Budget.add
#print axioms Champernowne.Digits.Budget.add
#check Champernowne.Digits.Budget.neg
#print axioms Champernowne.Digits.Budget.neg
#check Champernowne.Digits.Budget.sub
#print axioms Champernowne.Digits.Budget.sub
#check Champernowne.Digits.Budget.mul
#print axioms Champernowne.Digits.Budget.mul
#check Champernowne.Digits.Budget.div
#print axioms Champernowne.Digits.Budget.div
#check Champernowne.Digits.Budget.pow
#print axioms Champernowne.Digits.Budget.pow
#check Champernowne.Digits.segment
#print axioms Champernowne.Digits.segment
#check Champernowne.Digits.segment_congr
#print axioms Champernowne.Digits.segment_congr
#check Champernowne.Digits.segment_add
#print axioms Champernowne.Digits.segment_add
#check Champernowne.Digits.segment_budget
#print axioms Champernowne.Digits.segment_budget
#check Champernowne.Digits.Overlap
#print axioms Champernowne.Digits.Overlap
#check Champernowne.Digits.overlap_segment
#print axioms Champernowne.Digits.overlap_segment
#check Champernowne.Digits.commute
#print axioms Champernowne.Digits.commute
#check Champernowne.Digits.segment_overlap_formula
#print axioms Champernowne.Digits.segment_overlap_formula
#check Champernowne.Digits.overlap_weights
#print axioms Champernowne.Digits.overlap_weights

-- Champernowne/Digits/Radix.lean
#check Champernowne.Digits.digitsValue_digit
#print axioms Champernowne.Digits.digitsValue_digit
#check Champernowne.Digits.digitsValue_eq_tsum
#print axioms Champernowne.Digits.digitsValue_eq_tsum
#check Champernowne.Digits.digitsValue_lt_one
#print axioms Champernowne.Digits.digitsValue_lt_one
#check Champernowne.Digits.prefixNat
#print axioms Champernowne.Digits.prefixNat
#check Champernowne.Digits.prefixNat.eq_def
#print axioms Champernowne.Digits.prefixNat.eq_def
#check Champernowne.Digits.prefixNat_eq
#print axioms Champernowne.Digits.prefixNat_eq
#check Champernowne.Digits.scaled_digitsValue
#print axioms Champernowne.Digits.scaled_digitsValue
#check Champernowne.Digits.digit_digitsValue
#print axioms Champernowne.Digits.digit_digitsValue

-- Champernowne/Digits/Repeat.lean
#check Champernowne.Digits.repeat_window
#print axioms Champernowne.Digits.repeat_window
#check Champernowne.Digits.separate_window
#print axioms Champernowne.Digits.separate_window
#check Champernowne.Digits.separated_repeat
#print axioms Champernowne.Digits.separated_repeat
#check Champernowne.Digits.delta
#print axioms Champernowne.Digits.delta
#check Champernowne.Digits.delta_small
#print axioms Champernowne.Digits.delta_small
#check Champernowne.Digits.delta_le
#print axioms Champernowne.Digits.delta_le

-- Champernowne/Digits/Representation.lean
#check Champernowne.Digits.LongPrefixes
#print axioms Champernowne.Digits.LongPrefixes
#check Champernowne.Digits.represented_of_sheets
#print axioms Champernowne.Digits.represented_of_sheets
#check Champernowne.Digits.represented_with_changes
#print axioms Champernowne.Digits.represented_with_changes
#check Champernowne.Digits.represented_of_prefixes
#print axioms Champernowne.Digits.represented_of_prefixes
#check Champernowne.Digits.represented_of_factors
#print axioms Champernowne.Digits.represented_of_factors
#check Champernowne.Digits.IsDigitSeries.represented
#print axioms Champernowne.Digits.IsDigitSeries.represented
#check Champernowne.DField_le_B
#print axioms Champernowne.DField_le_B

-- Champernowne/Digits/Scales.lean
#check Champernowne.Digits.choose_shell
#print axioms Champernowne.Digits.choose_shell
#check Champernowne.Digits.log_bound
#print axioms Champernowne.Digits.log_bound
#check Champernowne.Digits.common_scales
#print axioms Champernowne.Digits.common_scales

-- Champernowne/Digits/Series.lean
#check Champernowne.Digits.tail_bound
#print axioms Champernowne.Digits.tail_bound
#check Champernowne.Digits.series_precision
#print axioms Champernowne.Digits.series_precision
#check Champernowne.Digits.changes
#print axioms Champernowne.Digits.changes
#check Champernowne.Digits.SparseChanges
#print axioms Champernowne.Digits.SparseChanges
#check Champernowne.Digits.prefix_correction
#print axioms Champernowne.Digits.prefix_correction
#check Champernowne.Digits.Encoded.changes_sum
#print axioms Champernowne.Digits.Encoded.changes_sum
#check Champernowne.Digits.exists_budget
#print axioms Champernowne.Digits.exists_budget

-- Champernowne/Digits/Split.lean
#check Champernowne.Digits.complexity_of_gap
#print axioms Champernowne.Digits.complexity_of_gap
#check Champernowne.Digits.GoodPrefixes
#print axioms Champernowne.Digits.GoodPrefixes
#check Champernowne.Digits.cut
#print axioms Champernowne.Digits.cut
#check Champernowne.Digits.cut_strict
#print axioms Champernowne.Digits.cut_strict
#check Champernowne.Digits.good_of_alternating_gaps
#print axioms Champernowne.Digits.good_of_alternating_gaps
#check Champernowne.Digits.evenBlock
#print axioms Champernowne.Digits.evenBlock
#check Champernowne.Digits.outside_evenBlock
#print axioms Champernowne.Digits.outside_evenBlock
#check Champernowne.Digits.split_word
#print axioms Champernowne.Digits.split_word
#check Champernowne.Digits.split_real
#print axioms Champernowne.Digits.split_real
#check Champernowne.Digits.GoodPrefixes.mem
#print axioms Champernowne.Digits.GoodPrefixes.mem
#check Champernowne.Digits.split_field
#print axioms Champernowne.Digits.split_field

-- Champernowne/Digits/Steps.lean
#check Champernowne.Digits.shift_window
#print axioms Champernowne.Digits.shift_window
#check Champernowne.Digits.Marks.marked
#print axioms Champernowne.Digits.Marks.marked
#check Champernowne.Digits.Marks.exists_gap
#print axioms Champernowne.Digits.Marks.exists_gap
#check Champernowne.Digits.Marks.gap
#print axioms Champernowne.Digits.Marks.gap
#check Champernowne.Digits.Marks.gap_pos
#print axioms Champernowne.Digits.Marks.gap_pos
#check Champernowne.Digits.Marks.gap_marked
#print axioms Champernowne.Digits.Marks.gap_marked
#check Champernowne.Digits.Marks.gap_min
#print axioms Champernowne.Digits.Marks.gap_min
#check Champernowne.Digits.Marks.gap_unmarked
#print axioms Champernowne.Digits.Marks.gap_unmarked
#check Champernowne.Digits.Marks.propagate
#print axioms Champernowne.Digits.Marks.propagate
#check Champernowne.Digits.Marks.gap_le
#print axioms Champernowne.Digits.Marks.gap_le
#check Champernowne.Digits.Marks.eq_until_gap
#print axioms Champernowne.Digits.Marks.eq_until_gap
#check Champernowne.Digits.Marks.gap_eq
#print axioms Champernowne.Digits.Marks.gap_eq
#check Champernowne.Digits.Marks.gap_word_eq
#print axioms Champernowne.Digits.Marks.gap_word_eq
#check Champernowne.Digits.Marks.nearby
#print axioms Champernowne.Digits.Marks.nearby
#check Champernowne.Digits.Marks.step
#print axioms Champernowne.Digits.Marks.step
#check Champernowne.Digits.Marks.step_cases
#print axioms Champernowne.Digits.Marks.step_cases
#check Champernowne.Digits.Marks.step_spec
#print axioms Champernowne.Digits.Marks.step_spec
#check Champernowne.Digits.Marks.two_steps
#print axioms Champernowne.Digits.Marks.two_steps
#check Champernowne.Digits.Marks.point
#print axioms Champernowne.Digits.Marks.point
#check Champernowne.Digits.Marks.point.eq_def
#print axioms Champernowne.Digits.Marks.point.eq_def
#check Champernowne.Digits.Marks.point_marked
#print axioms Champernowne.Digits.Marks.point_marked
#check Champernowne.Digits.Marks.point_upper
#print axioms Champernowne.Digits.Marks.point_upper
#check Champernowne.Digits.Marks.point_lower
#print axioms Champernowne.Digits.Marks.point_lower

-- Champernowne/Digits/ThueMorse.lean
#check Champernowne.Digits.periodic_of_rational
#print axioms Champernowne.Digits.periodic_of_rational
#check Champernowne.Digits.two
#print axioms Champernowne.Digits.two
#check Champernowne.Digits.theta
#print axioms Champernowne.Digits.theta
#check Champernowne.Digits.theta_series
#print axioms Champernowne.Digits.theta_series
#check Champernowne.Digits.theta_digits
#print axioms Champernowne.Digits.theta_digits
#check Champernowne.Digits.theta_irrational
#print axioms Champernowne.Digits.theta_irrational
#check Champernowne.Digits.theta_transcendental
#print axioms Champernowne.Digits.theta_transcendental
#check Champernowne.Digits.theta_mem_DField
#print axioms Champernowne.Digits.theta_mem_DField
#check Champernowne.Digits.signSeries
#print axioms Champernowne.Digits.signSeries
#check Champernowne.Digits.signSeries_eq
#print axioms Champernowne.Digits.signSeries_eq
#check Champernowne.Digits.signSeries_half
#print axioms Champernowne.Digits.signSeries_half
#check Champernowne.Digits.theta_mem_mahlerField
#print axioms Champernowne.Digits.theta_mem_mahlerField

-- Champernowne/Main/Closures.lean
#check Champernowne.acl
#print axioms Champernowne.acl
#check Champernowne.mem_acl
#print axioms Champernowne.mem_acl
#check Champernowne.le_acl
#print axioms Champernowne.le_acl
#check Champernowne.acl_mono
#print axioms Champernowne.acl_mono
#check Champernowne.acl_idem
#print axioms Champernowne.acl_idem
#check Champernowne.acl_le_of_le
#print axioms Champernowne.acl_le_of_le
#check Champernowne.independent_mono
#print axioms Champernowne.independent_mono
#check Champernowne.independent_acl
#print axioms Champernowne.independent_acl
#check Champernowne.exists_basis_in
#print axioms Champernowne.exists_basis_in
#check Champernowne.powers
#print axioms Champernowne.powers
#check Champernowne.powers_mem
#print axioms Champernowne.powers_mem
#check Champernowne.powers_iff
#print axioms Champernowne.powers_iff
#check Champernowne.Moving.paired
#print axioms Champernowne.Moving.paired
#check Champernowne.Moving.independent_over
#print axioms Champernowne.Moving.independent_over

-- Champernowne/Main/DegreeBound.lean
#check Champernowne.monomials
#print axioms Champernowne.monomials
#check Champernowne.mem_monomials
#print axioms Champernowne.mem_monomials
#check Champernowne.theoremD_degree
#print axioms Champernowne.theoremD_degree

-- Champernowne/Main/Factorial.lean
#check Champernowne.factorial_represented
#print axioms Champernowne.factorial_represented
#check Champernowne.factorial_mem_B
#print axioms Champernowne.factorial_mem_B
#check Champernowne.factorial_liouville
#print axioms Champernowne.factorial_liouville
#check Champernowne.trans_of_real
#print axioms Champernowne.trans_of_real
#check Champernowne.pi_trans
#print axioms Champernowne.pi_trans
#check Champernowne.factorial_trans
#print axioms Champernowne.factorial_trans

-- Champernowne/Main/Family.lean
#check Champernowne.CLabel
#print axioms Champernowne.CLabel
#check Champernowne.codedFamily
#print axioms Champernowne.codedFamily
#check Champernowne.CField
#print axioms Champernowne.CField
#check Champernowne.codedFamily_mem
#print axioms Champernowne.codedFamily_mem
#check Champernowne.moment_mem
#print axioms Champernowne.moment_mem
#check Champernowne.coded_mem
#print axioms Champernowne.coded_mem

-- Champernowne/Main/Fixed.lean
#check Champernowne.Moving.finite_relations
#print axioms Champernowne.Moving.finite_relations
#check Champernowne.Moving.relations
#print axioms Champernowne.Moving.relations
#check Champernowne.Moving.independent
#print axioms Champernowne.Moving.independent
#check Champernowne.Moving.extend_linear
#print axioms Champernowne.Moving.extend_linear
#check Champernowne.adjoin_eq_sup
#print axioms Champernowne.adjoin_eq_sup
#check Champernowne.Moving.disjoint
#print axioms Champernowne.Moving.disjoint

-- Champernowne/Main/FromTail.lean
#check Champernowne.moving_of_tail
#print axioms Champernowne.moving_of_tail

-- Champernowne/Main/Independence.lean
#check Champernowne.DM
#print axioms Champernowne.DM
#check Champernowne.DM_le_B
#print axioms Champernowne.DM_le_B
#check Champernowne.independent_on
#print axioms Champernowne.independent_on
#check Champernowne.disjoint_on
#print axioms Champernowne.disjoint_on
#check Champernowne.independent_B
#print axioms Champernowne.independent_B
#check Champernowne.theoremA_classical
#print axioms Champernowne.theoremA_classical
#check Champernowne.theoremA
#print axioms Champernowne.theoremA
#check Champernowne.card_ordered
#print axioms Champernowne.card_ordered
#check Champernowne.C
#print axioms Champernowne.C
#check Champernowne.C.congr_simp
#print axioms Champernowne.C.congr_simp
#check Champernowne.two_four
#print axioms Champernowne.two_four

-- Champernowne/Main/Intersection.lean
#check Champernowne.independent_pair
#print axioms Champernowne.independent_pair
#check Champernowne.independent_flip
#print axioms Champernowne.independent_flip
#check Champernowne.independent_one
#print axioms Champernowne.independent_one
#check Champernowne.independent_descent
#print axioms Champernowne.independent_descent
#check Champernowne.basis_reduction
#print axioms Champernowne.basis_reduction
#check Champernowne.Moving.intersection
#print axioms Champernowne.Moving.intersection

-- Champernowne/Main/Merge.lean
#check Champernowne.Moving.merge
#print axioms Champernowne.Moving.merge
#check Champernowne.Moving.reduce_algebraic
#print axioms Champernowne.Moving.reduce_algebraic

-- Champernowne/Main/Moving.lean
#check Champernowne.FullRank.moving
#print axioms Champernowne.FullRank.moving
#check Champernowne.theoremD
#print axioms Champernowne.theoremD
#check Champernowne.theoremD_classical
#print axioms Champernowne.theoremD_classical

-- Champernowne/Main/Period.lean
#check Champernowne.degree
#print axioms Champernowne.degree
#check Champernowne.period_independent
#print axioms Champernowne.period_independent
#check Champernowne.piFamily
#print axioms Champernowne.piFamily
#check Champernowne.pi_independent_B
#print axioms Champernowne.pi_independent_B
#check Champernowne.pi_independent
#print axioms Champernowne.pi_independent
#check Champernowne.pi_with_right
#print axioms Champernowne.pi_with_right
#check Champernowne.pi_two_four_ten
#print axioms Champernowne.pi_two_four_ten
#check Champernowne.factorial_example
#print axioms Champernowne.factorial_example
#check Champernowne.thue_morse_example
#print axioms Champernowne.thue_morse_example

-- Champernowne/Main/Prefixes.lean
#check Champernowne.intersection
#print axioms Champernowne.intersection
#check Champernowne.theoremC
#print axioms Champernowne.theoremC
#check Champernowne.common_scale_independence
#print axioms Champernowne.common_scale_independence
#check Champernowne.common_lengths_independence
#print axioms Champernowne.common_lengths_independence
#check Champernowne.liminf_criterion
#print axioms Champernowne.liminf_criterion
#check Champernowne.C_prefixes
#print axioms Champernowne.C_prefixes
#check Champernowne.C_nonneg
#print axioms Champernowne.C_nonneg
#check Champernowne.sqrt_prefixes
#print axioms Champernowne.sqrt_prefixes

-- Champernowne/Main/Split.lean
#check Champernowne.Split.independent
#print axioms Champernowne.Split.independent
#check Champernowne.Split.product
#print axioms Champernowne.Split.product
#check Champernowne.Split.separate
#print axioms Champernowne.Split.separate
#check Champernowne.Split.pad
#print axioms Champernowne.Split.pad
#check Champernowne.Split.pad_mem
#print axioms Champernowne.Split.pad_mem
#check Champernowne.Split.pad_out
#print axioms Champernowne.Split.pad_out
#check Champernowne.Split.poly_sum
#print axioms Champernowne.Split.poly_sum

-- Champernowne/Old/BaseChange.lean
#check Champernowne.Old.adjoin_disjoint
#print axioms Champernowne.Old.adjoin_disjoint
#check Champernowne.Old.base_change
#print axioms Champernowne.Old.base_change
#check Champernowne.Old.sup_cast
#print axioms Champernowne.Old.sup_cast
#check Champernowne.Old.intersection
#print axioms Champernowne.Old.intersection
#check Champernowne.Old.powers_independent
#print axioms Champernowne.Old.powers_independent
#check Champernowne.Old.descent
#print axioms Champernowne.Old.descent

-- Champernowne/Old/Consequences.lean
#check Champernowne.oldScale_descent
#print axioms Champernowne.oldScale_descent
#check Champernowne.oldScale_prefixes
#print axioms Champernowne.oldScale_prefixes

-- Champernowne/Old/Degree.lean
#check Champernowne.coded_inclusion
#print axioms Champernowne.coded_inclusion
#check Champernowne.coded_mem_orbit
#print axioms Champernowne.coded_mem_orbit
#check Champernowne.orbitOverB
#print axioms Champernowne.orbitOverB
#check Champernowne.degree_lower
#print axioms Champernowne.degree_lower
#check Champernowne.degree_upper
#print axioms Champernowne.degree_upper
#check Champernowne.degree_of_moving
#print axioms Champernowne.degree_of_moving

-- Champernowne/Old/Exact.lean
#check Champernowne.old_intersection
#print axioms Champernowne.old_intersection
#check Champernowne.old_composite
#print axioms Champernowne.old_composite
#check Champernowne.old_outside
#print axioms Champernowne.old_outside
#check Champernowne.old_exact
#print axioms Champernowne.old_exact
#check Champernowne.old_remainders
#print axioms Champernowne.old_remainders
#check Champernowne.old_shifted_remainders
#print axioms Champernowne.old_shifted_remainders
#check Champernowne.pi_add_mem
#print axioms Champernowne.pi_add_mem
#check Champernowne.pi_add_outside
#print axioms Champernowne.pi_add_outside
#check Champernowne.pi_add_exact
#print axioms Champernowne.pi_add_exact
#check Champernowne.pi_add_remainders
#print axioms Champernowne.pi_add_remainders
#check Champernowne.pi_add_expression_exact
#print axioms Champernowne.pi_add_expression_exact
#check Champernowne.pi_add_moment_exact
#print axioms Champernowne.pi_add_moment_exact

-- Champernowne/Old/Flexible.lean
#check Champernowne.Old.large
#print axioms Champernowne.Old.large
#check Champernowne.Old.large_tendsto
#print axioms Champernowne.Old.large_tendsto
#check Champernowne.Old.ApproxOn
#print axioms Champernowne.Old.ApproxOn
#check Champernowne.Old.AdmissibleOn
#print axioms Champernowne.Old.AdmissibleOn
#check Champernowne.Old.MemberOn
#print axioms Champernowne.Old.MemberOn
#check Champernowne.Old.of_admissible
#print axioms Champernowne.Old.of_admissible
#check Champernowne.Old.ApproxOn.joint
#print axioms Champernowne.Old.ApproxOn.joint
#check Champernowne.Old.AdmissibleOn.joint
#print axioms Champernowne.Old.AdmissibleOn.joint
#check Champernowne.Old.AdmissibleOn.comp
#print axioms Champernowne.Old.AdmissibleOn.comp
#check Champernowne.Old.admissibleOn_iff
#print axioms Champernowne.Old.admissibleOn_iff
#check Champernowne.Old.MemberOn.add
#print axioms Champernowne.Old.MemberOn.add
#check Champernowne.Old.MemberOn.mul
#print axioms Champernowne.Old.MemberOn.mul
#check Champernowne.Old.MemberOn.inv
#print axioms Champernowne.Old.MemberOn.inv
#check Champernowne.Old.fieldOn
#print axioms Champernowne.Old.fieldOn
#check Champernowne.Old.old_le_fieldOn
#print axioms Champernowne.Old.old_le_fieldOn

-- Champernowne/Old/Inclusion.lean
#check Champernowne.block_accuracy
#print axioms Champernowne.block_accuracy
#check Champernowne.family_mem_orbit
#print axioms Champernowne.family_mem_orbit
#check Champernowne.oldInclusion
#print axioms Champernowne.oldInclusion

-- Champernowne/Old/Model.lean
#check Champernowne.Old.Aux
#print axioms Champernowne.Old.Aux
#check Champernowne.Old.Model
#print axioms Champernowne.Old.Model
#check Champernowne.Old.unit_aux
#print axioms Champernowne.Old.unit_aux
#check Champernowne.Old.finite_aux
#print axioms Champernowne.Old.finite_aux
#check Champernowne.Old.model_of_rep
#print axioms Champernowne.Old.model_of_rep
#check Champernowne.Old.IsAux_rescale
#print axioms Champernowne.Old.IsAux_rescale
#check Champernowne.Old.uniform_height
#print axioms Champernowne.Old.uniform_height
#check Champernowne.Old.bounded_sum
#print axioms Champernowne.Old.bounded_sum
#check Champernowne.Old.model_approx
#print axioms Champernowne.Old.model_approx

-- Champernowne/Old/Scale.lean
#check Champernowne.Old.galois_cover
#print axioms Champernowne.Old.galois_cover
#check Champernowne.Old.model_all
#print axioms Champernowne.Old.model_all
#check Champernowne.Old.model_on
#print axioms Champernowne.Old.model_on
#check Champernowne.B_le_orbit
#print axioms Champernowne.B_le_orbit
#check Champernowne.BOn_le_flexible
#print axioms Champernowne.BOn_le_flexible
#check Champernowne.oldScale
#print axioms Champernowne.oldScale

-- Champernowne/Old/Separation.lean
#check Champernowne.Old.kernel_on
#print axioms Champernowne.Old.kernel_on
#check Champernowne.Old.separation_on
#print axioms Champernowne.Old.separation_on

-- Champernowne/Order/Code.lean
#check Champernowne.prefixCode
#print axioms Champernowne.prefixCode
#check Champernowne.prefixCode.eq_def
#print axioms Champernowne.prefixCode.eq_def
#check Champernowne.prefixCode_pos
#print axioms Champernowne.prefixCode_pos
#check Champernowne.prefixCode_injective
#print axioms Champernowne.prefixCode_injective
#check Champernowne.codeMask
#print axioms Champernowne.codeMask
#check Champernowne.codeMask_iff
#print axioms Champernowne.codeMask_iff
#check Champernowne.codeMask_odd
#print axioms Champernowne.codeMask_odd
#check Champernowne.codeMask_singleton
#print axioms Champernowne.codeMask_singleton
#check Champernowne.codeMask_patterns
#print axioms Champernowne.codeMask_patterns
#check Champernowne.codeMask_windowRank
#print axioms Champernowne.codeMask_windowRank
#check Champernowne.codeMask_fullRank
#print axioms Champernowne.codeMask_fullRank
#check Champernowne.codeMask_limit_patterns
#print axioms Champernowne.codeMask_limit_patterns

-- Champernowne/Order/Complement.lean
#check Champernowne.LinearTest
#print axioms Champernowne.LinearTest
#check Champernowne.family_real
#print axioms Champernowne.family_real
#check Champernowne.Ordering.complementary_block
#print axioms Champernowne.Ordering.complementary_block
#check Champernowne.Ordering.complementary_order
#print axioms Champernowne.Ordering.complementary_order
#check Champernowne.Ordering.variation_identity
#print axioms Champernowne.Ordering.variation_identity
#check Champernowne.Ordering.witnessLabels
#print axioms Champernowne.Ordering.witnessLabels
#check Champernowne.Ordering.witnessCoeffs
#print axioms Champernowne.Ordering.witnessCoeffs
#check Champernowne.Ordering.witnessCoeffs_ne
#print axioms Champernowne.Ordering.witnessCoeffs_ne
#check Champernowne.Ordering.witness_value
#print axioms Champernowne.Ordering.witness_value
#check Champernowne.Ordering.failed_rank_witness
#print axioms Champernowne.Ordering.failed_rank_witness
#check Champernowne.LinearTest.fullRank
#print axioms Champernowne.LinearTest.fullRank

-- Champernowne/Order/Concatenate.lean
#check Champernowne.Ordering.BlockOrder
#print axioms Champernowne.Ordering.BlockOrder
#check Champernowne.Ordering.entry
#print axioms Champernowne.Ordering.entry
#check Champernowne.Ordering.entry_eq
#print axioms Champernowne.Ordering.entry_eq
#check Champernowne.Ordering.entry_bounds
#print axioms Champernowne.Ordering.entry_bounds
#check Champernowne.Ordering.numeral
#print axioms Champernowne.Ordering.numeral
#check Champernowne.Ordering.blockAt
#print axioms Champernowne.Ordering.blockAt
#check Champernowne.Ordering.blockAt_start
#print axioms Champernowne.Ordering.blockAt_start
#check Champernowne.Ordering.concatenate
#print axioms Champernowne.Ordering.concatenate
#check Champernowne.Ordering.concatenate_get
#print axioms Champernowne.Ordering.concatenate_get
#check Champernowne.Ordering.leading_digit
#print axioms Champernowne.Ordering.leading_digit
#check Champernowne.Ordering.numeral_prefix
#print axioms Champernowne.Ordering.numeral_prefix
#check Champernowne.Ordering.slot_prefix
#print axioms Champernowne.Ordering.slot_prefix
#check Champernowne.Ordering.distinct_concatenate
#print axioms Champernowne.Ordering.distinct_concatenate
#check Champernowne.Ordering.DistinctBlocks.not_trailing_last
#print axioms Champernowne.Ordering.DistinctBlocks.not_trailing_last
#check Champernowne.Ordering.permuted
#print axioms Champernowne.Ordering.permuted
#check Champernowne.Ordering.permuted_digits
#print axioms Champernowne.Ordering.permuted_digits
#check Champernowne.Ordering.permuted_normal
#print axioms Champernowne.Ordering.permuted_normal

-- Champernowne/Order/Criterion.lean
#check Champernowne.AllMoving
#print axioms Champernowne.AllMoving
#check Champernowne.criterion_of_moving
#print axioms Champernowne.criterion_of_moving

-- Champernowne/Order/Estimates.lean
#check Champernowne.Ordering.count
#print axioms Champernowne.Ordering.count
#check Champernowne.Ordering.base_gt
#print axioms Champernowne.Ordering.base_gt
#check Champernowne.Ordering.base_pos
#print axioms Champernowne.Ordering.base_pos
#check Champernowne.Ordering.base_real
#print axioms Champernowne.Ordering.base_real
#check Champernowne.Ordering.base_real_pos
#print axioms Champernowne.Ordering.base_real_pos
#check Champernowne.Ordering.pow_le_count
#print axioms Champernowne.Ordering.pow_le_count
#check Champernowne.Ordering.count_pos
#print axioms Champernowne.Ordering.count_pos
#check Champernowne.Ordering.count_add
#print axioms Champernowne.Ordering.count_add
#check Champernowne.Ordering.count_cast
#print axioms Champernowne.Ordering.count_cast
#check Champernowne.Ordering.N_step
#print axioms Champernowne.Ordering.N_step
#check Champernowne.Ordering.N_strict
#print axioms Champernowne.Ordering.N_strict
#check Champernowne.Ordering.N_upper
#print axioms Champernowne.Ordering.N_upper
#check Champernowne.Ordering.N_double
#print axioms Champernowne.Ordering.N_double
#check Champernowne.Ordering.N_gap
#print axioms Champernowne.Ordering.N_gap
#check Champernowne.Ordering.place
#print axioms Champernowne.Ordering.place
#check Champernowne.Ordering.scale
#print axioms Champernowne.Ordering.scale
#check Champernowne.Ordering.place_pos
#print axioms Champernowne.Ordering.place_pos
#check Champernowne.Ordering.scale_pos
#print axioms Champernowne.Ordering.scale_pos
#check Champernowne.Ordering.place_zero
#print axioms Champernowne.Ordering.place_zero
#check Champernowne.Ordering.place_end
#print axioms Champernowne.Ordering.place_end
#check Champernowne.Ordering.place_succ
#print axioms Champernowne.Ordering.place_succ
#check Champernowne.Ordering.place_diff
#print axioms Champernowne.Ordering.place_diff
#check Champernowne.Ordering.place_telescope
#print axioms Champernowne.Ordering.place_telescope
#check Champernowne.Ordering.scale_tendsto
#print axioms Champernowne.Ordering.scale_tendsto
#check Champernowne.Ordering.scale_antitone
#print axioms Champernowne.Ordering.scale_antitone
#check Champernowne.Ordering.scale_hasSum
#print axioms Champernowne.Ordering.scale_hasSum
#check Champernowne.Ordering.weighted_abs_le
#print axioms Champernowne.Ordering.weighted_abs_le
#check Champernowne.Ordering.moment_one_bound
#print axioms Champernowne.Ordering.moment_one_bound
#check Champernowne.Ordering.moment_zero_bound
#print axioms Champernowne.Ordering.moment_zero_bound
#check Champernowne.Ordering.weight
#print axioms Champernowne.Ordering.weight
#check Champernowne.Ordering.change_eq
#print axioms Champernowne.Ordering.change_eq
#check Champernowne.Ordering.weight_bound
#print axioms Champernowne.Ordering.weight_bound
#check Champernowne.Ordering.change_bound
#print axioms Champernowne.Ordering.change_bound
#check Champernowne.Ordering.summable_diff
#print axioms Champernowne.Ordering.summable_diff
#check Champernowne.Ordering.moment_one_summable
#print axioms Champernowne.Ordering.moment_one_summable
#check Champernowne.Ordering.moment_zero_summable
#print axioms Champernowne.Ordering.moment_zero_summable
#check Champernowne.Ordering.change_summable
#print axioms Champernowne.Ordering.change_summable
#check Champernowne.Ordering.masked_summable
#print axioms Champernowne.Ordering.masked_summable
#check Champernowne.Ordering.change_first
#print axioms Champernowne.Ordering.change_first
#check Champernowne.Ordering.change_normalized
#print axioms Champernowne.Ordering.change_normalized
#check Champernowne.Ordering.change_limit
#print axioms Champernowne.Ordering.change_limit
#check Champernowne.Ordering.change_dominates
#print axioms Champernowne.Ordering.change_dominates

-- Champernowne/Order/Frequency.lean
#check Champernowne.Ordering.NormalWord
#print axioms Champernowne.Ordering.NormalWord
#check Champernowne.Ordering.Normal
#print axioms Champernowne.Ordering.Normal
#check Champernowne.Ordering.start
#print axioms Champernowne.Ordering.start
#check Champernowne.Ordering.slot
#print axioms Champernowne.Ordering.slot
#check Champernowne.Ordering.DistinctBlocks
#print axioms Champernowne.Ordering.DistinctBlocks
#check Champernowne.Ordering.discrepancy
#print axioms Champernowne.Ordering.discrepancy
#check Champernowne.Ordering.discrepancy_zero
#print axioms Champernowne.Ordering.discrepancy_zero
#check Champernowne.Ordering.discrepancy_add
#print axioms Champernowne.Ordering.discrepancy_add
#check Champernowne.Ordering.discrepancy_length
#print axioms Champernowne.Ordering.discrepancy_length
#check Champernowne.Ordering.discrepancy_split
#print axioms Champernowne.Ordering.discrepancy_split
#check Champernowne.Ordering.discrepancy_boundary
#print axioms Champernowne.Ordering.discrepancy_boundary
#check Champernowne.Ordering.cost
#print axioms Champernowne.Ordering.cost
#check Champernowne.Ordering.cost_pos
#print axioms Champernowne.Ordering.cost_pos
#check Champernowne.Ordering.block_discrepancy
#print axioms Champernowne.Ordering.block_discrepancy
#check Champernowne.Ordering.prefix_discrepancy
#print axioms Champernowne.Ordering.prefix_discrepancy
#check Champernowne.Ordering.prefix_between
#print axioms Champernowne.Ordering.prefix_between
#check Champernowne.Ordering.enclosing_block
#print axioms Champernowne.Ordering.enclosing_block
#check Champernowne.Ordering.N_lower
#print axioms Champernowne.Ordering.N_lower
#check Champernowne.Ordering.discrepancy_small
#print axioms Champernowne.Ordering.discrepancy_small
#check Champernowne.Ordering.DistinctBlocks.normal
#print axioms Champernowne.Ordering.DistinctBlocks.normal

-- Champernowne/Order/Gaps.lean
#check Champernowne.HasGaps
#print axioms Champernowne.HasGaps
#check Champernowne.maskSum
#print axioms Champernowne.maskSum
#check Champernowne.maskSum_bounded
#print axioms Champernowne.maskSum_bounded
#check Champernowne.failed_rank_gaps
#print axioms Champernowne.failed_rank_gaps
#check Champernowne.windowRank_single_iff
#print axioms Champernowne.windowRank_single_iff
#check Champernowne.squareMask
#print axioms Champernowne.squareMask
#check Champernowne.squareMask_iff
#print axioms Champernowne.squareMask_iff
#check Champernowne.squareWeight
#print axioms Champernowne.squareWeight
#check Champernowne.squareWeight_gaps
#print axioms Champernowne.squareWeight_gaps
#check Champernowne.squareWeight_frequently
#print axioms Champernowne.squareWeight_frequently

-- Champernowne/Order/IntegerBound.lean
#check Champernowne.coeffHeight
#print axioms Champernowne.coeffHeight
#check Champernowne.IntegerBound
#print axioms Champernowne.IntegerBound
#check Champernowne.Ordering.cast_natAbs
#print axioms Champernowne.Ordering.cast_natAbs
#check Champernowne.Ordering.coeff_le_height
#print axioms Champernowne.Ordering.coeff_le_height
#check Champernowne.Ordering.coeffHeight_le
#print axioms Champernowne.Ordering.coeffHeight_le
#check Champernowne.Ordering.one_le_coeff
#print axioms Champernowne.Ordering.one_le_coeff
#check Champernowne.Ordering.one_le_height
#print axioms Champernowne.Ordering.one_le_height
#check Champernowne.Ordering.coeff_height_log
#print axioms Champernowne.Ordering.coeff_height_log
#check Champernowne.Ordering.eval_integer
#print axioms Champernowne.Ordering.eval_integer
#check Champernowne.Ordering.degree_box
#print axioms Champernowne.Ordering.degree_box
#check Champernowne.Ordering.nat_scale_lower
#print axioms Champernowne.Ordering.nat_scale_lower
#check Champernowne.Moving.integerBound
#print axioms Champernowne.Moving.integerBound

-- Champernowne/Order/Linear.lean
#check Champernowne.Ordering.linearForm
#print axioms Champernowne.Ordering.linearForm
#check Champernowne.Ordering.linearForm_degree
#print axioms Champernowne.Ordering.linearForm_degree
#check Champernowne.Ordering.linearForm_ne
#print axioms Champernowne.Ordering.linearForm_ne
#check Champernowne.Ordering.linearForm_bound
#print axioms Champernowne.Ordering.linearForm_bound
#check Champernowne.Ordering.linearForm_eval
#print axioms Champernowne.Ordering.linearForm_eval
#check Champernowne.Ordering.liouville_incompatible
#print axioms Champernowne.Ordering.liouville_incompatible
#check Champernowne.IntegerBound.integerTest
#print axioms Champernowne.IntegerBound.integerTest
#check Champernowne.IntegerBound.linearTest
#print axioms Champernowne.IntegerBound.linearTest

-- Champernowne/Order/Normal.lean
#check Champernowne.Ordering.slot_value
#print axioms Champernowne.Ordering.slot_value
#check Champernowne.Ordering.part_value
#print axioms Champernowne.Ordering.part_value
#check Champernowne.Ordering.maskOrder
#print axioms Champernowne.Ordering.maskOrder
#check Champernowne.Ordering.mask_entry
#print axioms Champernowne.Ordering.mask_entry
#check Champernowne.Ordering.mask_block_sum
#print axioms Champernowne.Ordering.mask_block_sum
#check Champernowne.Ordering.mask_prefix_sum
#print axioms Champernowne.Ordering.mask_prefix_sum
#check Champernowne.Ordering.ordered_eq_permuted
#print axioms Champernowne.Ordering.ordered_eq_permuted
#check Champernowne.Ordering.ordered_digits
#print axioms Champernowne.Ordering.ordered_digits
#check Champernowne.Ordering.ordered_normal
#print axioms Champernowne.Ordering.ordered_normal
#check Champernowne.Ordering.no_reversal
#print axioms Champernowne.Ordering.no_reversal
#check Champernowne.Ordering.moment_digits
#print axioms Champernowne.Ordering.moment_digits
#check Champernowne.Ordering.moment_normal
#print axioms Champernowne.Ordering.moment_normal
#check Champernowne.Ordering.coded_normal
#print axioms Champernowne.Ordering.coded_normal
#check Champernowne.Ordering.squares_example
#print axioms Champernowne.Ordering.squares_example

-- Champernowne/Order/Rank.lean
#check Champernowne.maskPair
#print axioms Champernowne.maskPair
#check Champernowne.Separates
#print axioms Champernowne.Separates
#check Champernowne.WindowRank
#print axioms Champernowne.WindowRank
#check Champernowne.FullRank
#print axioms Champernowne.FullRank
#check Champernowne.clearRatTuple
#print axioms Champernowne.clearRatTuple
#check Champernowne.Separates.rat
#print axioms Champernowne.Separates.rat
#check Champernowne.Separates.extend
#print axioms Champernowne.Separates.extend
#check Champernowne.separates_int_iff_rat
#print axioms Champernowne.separates_int_iff_rat
#check Champernowne.WindowRank.limit
#print axioms Champernowne.WindowRank.limit
#check Champernowne.windowRank_pairing
#print axioms Champernowne.windowRank_pairing

-- Champernowne/Order/Span.lean
#check Champernowne.maskRow
#print axioms Champernowne.maskRow
#check Champernowne.maskRow_dot
#print axioms Champernowne.maskRow_dot
#check Champernowne.separates_iff_span
#print axioms Champernowne.separates_iff_span
#check Champernowne.windowRank_iff_span
#print axioms Champernowne.windowRank_iff_span

-- Champernowne/Order/TheoremE.lean
#check Champernowne.theoremE
#print axioms Champernowne.theoremE
#check Champernowne.singleMask_rank_iff
#print axioms Champernowne.singleMask_rank_iff

-- Champernowne/Order/Variance.lean
#check Champernowne.Ordering.Word
#print axioms Champernowne.Ordering.Word
#check Champernowne.Ordering.mean
#print axioms Champernowne.Ordering.mean
#check Champernowne.Ordering.mean_pos
#print axioms Champernowne.Ordering.mean_pos
#check Champernowne.Ordering.mean_le
#print axioms Champernowne.Ordering.mean_le
#check Champernowne.Ordering.centered
#print axioms Champernowne.Ordering.centered
#check Champernowne.Ordering.centered_abs
#print axioms Champernowne.Ordering.centered_abs
#check Champernowne.Ordering.centered_sum
#print axioms Champernowne.Ordering.centered_sum
#check Champernowne.Ordering.exchange
#print axioms Champernowne.Ordering.exchange
#check Champernowne.Ordering.exchange_twice
#print axioms Champernowne.Ordering.exchange_twice
#check Champernowne.Ordering.weighted_centered_sum
#print axioms Champernowne.Ordering.weighted_centered_sum
#check Champernowne.Ordering.subword
#print axioms Champernowne.Ordering.subword
#check Champernowne.Ordering.subword.congr_simp
#print axioms Champernowne.Ordering.subword.congr_simp
#check Champernowne.Ordering.interior
#print axioms Champernowne.Ordering.interior
#check Champernowne.Ordering.deviation
#print axioms Champernowne.Ordering.deviation
#check Champernowne.Ordering.interior_abs
#print axioms Champernowne.Ordering.interior_abs
#check Champernowne.Ordering.interior_sum
#print axioms Champernowne.Ordering.interior_sum
#check Champernowne.Ordering.deviation_sum
#print axioms Champernowne.Ordering.deviation_sum
#check Champernowne.Ordering.disjoint_zero
#print axioms Champernowne.Ordering.disjoint_zero
#check Champernowne.Ordering.covariance_bound
#print axioms Champernowne.Ordering.covariance_bound
#check Champernowne.Ordering.covariance_row_bound
#print axioms Champernowne.Ordering.covariance_row_bound
#check Champernowne.Ordering.variance_bound
#print axioms Champernowne.Ordering.variance_bound
#check Champernowne.Ordering.occurrences
#print axioms Champernowne.Ordering.occurrences
#check Champernowne.Ordering.deviation_eq
#print axioms Champernowne.Ordering.deviation_eq
#check Champernowne.Ordering.occurrences_sum
#print axioms Champernowne.Ordering.occurrences_sum
#check Champernowne.Ordering.exceptional_count
#print axioms Champernowne.Ordering.exceptional_count
#check Champernowne.Ordering.selected_deviations
#print axioms Champernowne.Ordering.selected_deviations

-- Champernowne/Order/Variation.lean
#check Champernowne.Ordering.term
#print axioms Champernowne.Ordering.term
#check Champernowne.Ordering.variation
#print axioms Champernowne.Ordering.variation
#check Champernowne.Ordering.truncation
#print axioms Champernowne.Ordering.truncation
#check Champernowne.Ordering.denominator
#print axioms Champernowne.Ordering.denominator
#check Champernowne.Ordering.truncation_eq
#print axioms Champernowne.Ordering.truncation_eq
#check Champernowne.Ordering.variation_bound
#print axioms Champernowne.Ordering.variation_bound
#check Champernowne.Ordering.term_summable
#print axioms Champernowne.Ordering.term_summable
#check Champernowne.Ordering.variation_error
#print axioms Champernowne.Ordering.variation_error
#check Champernowne.Ordering.eventually_nonzero_error
#print axioms Champernowne.Ordering.eventually_nonzero_error
#check Champernowne.Ordering.variation_rational
#print axioms Champernowne.Ordering.variation_rational
#check Champernowne.Ordering.variation_liouville
#print axioms Champernowne.Ordering.variation_liouville
#check Champernowne.Ordering.variation_alternatives
#print axioms Champernowne.Ordering.variation_alternatives
#check Champernowne.Ordering.squares_liouville
#print axioms Champernowne.Ordering.squares_liouville

-- Champernowne/Support/Bounds.lean
#check Champernowne.mainWeight
#print axioms Champernowne.mainWeight
#check Champernowne.mainWeight.congr_simp
#print axioms Champernowne.mainWeight.congr_simp
#check Champernowne.mainWeight_pos
#print axioms Champernowne.mainWeight_pos
#check Champernowne.supportCost
#print axioms Champernowne.supportCost
#check Champernowne.supportCost.congr_simp
#print axioms Champernowne.supportCost.congr_simp
#check Champernowne.SeqHeight
#print axioms Champernowne.SeqHeight
#check Champernowne.UnitFrame.form
#print axioms Champernowne.UnitFrame.form
#check Champernowne.UnitFrame.Bound
#print axioms Champernowne.UnitFrame.Bound

-- Champernowne/Support/Boxes.lean
#check Champernowne.Support.box
#print axioms Champernowne.Support.box
#check Champernowne.Support.box_size
#print axioms Champernowne.Support.box_size
#check Champernowne.Support.box_ne
#print axioms Champernowne.Support.box_ne
#check Champernowne.Support.box_step
#print axioms Champernowne.Support.box_step
#check Champernowne.Support.size_step
#print axioms Champernowne.Support.size_step
#check Champernowne.Support.small_box
#print axioms Champernowne.Support.small_box

-- Champernowne/Support/Coefficients.lean
#check Champernowne.Support.val_mem
#print axioms Champernowne.Support.val_mem
#check Champernowne.Support.coeff
#print axioms Champernowne.Support.coeff
#check Champernowne.Support.coeff_mem
#print axioms Champernowne.Support.coeff_mem
#check Champernowne.Support.coeff_ne
#print axioms Champernowne.Support.coeff_ne
#check Champernowne.Support.formSum
#print axioms Champernowne.Support.formSum
#check Champernowne.Support.support
#print axioms Champernowne.Support.support
#check Champernowne.Support.support_sub
#print axioms Champernowne.Support.support_sub
#check Champernowne.Support.form_collect
#print axioms Champernowne.Support.form_collect

-- Champernowne/Support/Columns.lean
#check Champernowne.Support.shifted_independent
#print axioms Champernowne.Support.shifted_independent
#check Champernowne.Support.columns_proj
#print axioms Champernowne.Support.columns_proj
#check Champernowne.Support.columns_cost
#print axioms Champernowne.Support.columns_cost

-- Champernowne/Support/Degree.lean
#check Champernowne.Support.seqHeight_iff
#print axioms Champernowne.Support.seqHeight_iff
#check Champernowne.Support.smallUnits
#print axioms Champernowne.Support.smallUnits
#check Champernowne.Support.U
#print axioms Champernowne.Support.U
#check Champernowne.Support.valU
#print axioms Champernowne.Support.valU
#check Champernowne.Support.valU_ne
#print axioms Champernowne.Support.valU_ne
#check Champernowne.Support.valU_marked
#print axioms Champernowne.Support.valU_marked
#check Champernowne.Support.valU_height
#print axioms Champernowne.Support.valU_height
#check Champernowne.Support.valU_inv
#print axioms Champernowne.Support.valU_inv
#check Champernowne.Support.valU_div
#print axioms Champernowne.Support.valU_div
#check Champernowne.Support.constantUnits
#print axioms Champernowne.Support.constantUnits
#check Champernowne.Support.pow_const
#print axioms Champernowne.Support.pow_const
#check Champernowne.Support.Degrees
#print axioms Champernowne.Support.Degrees
#check Champernowne.Support.torsionFreeDegrees
#print axioms Champernowne.Support.torsionFreeDegrees
#check Champernowne.Support.degree
#print axioms Champernowne.Support.degree
#check Champernowne.Support.degree_mul
#print axioms Champernowne.Support.degree_mul
#check Champernowne.Support.degree_eq_iff
#print axioms Champernowne.Support.degree_eq_iff
#check Champernowne.Support.degree_surjective
#print axioms Champernowne.Support.degree_surjective
#check Champernowne.Support.liftUnit
#print axioms Champernowne.Support.liftUnit
#check Champernowne.Support.degree_liftUnit
#print axioms Champernowne.Support.degree_liftUnit
#check Champernowne.Support.liftUnit_mul
#print axioms Champernowne.Support.liftUnit_mul
#check Champernowne.Support.liftUnit_independent
#print axioms Champernowne.Support.liftUnit_independent

-- Champernowne/Support/Frame.lean
#check Champernowne.UnitFrame.mk
#print axioms Champernowne.UnitFrame.mk
#check Champernowne.UnitFrame.casesOn
#print axioms Champernowne.UnitFrame.casesOn
#check Champernowne.UnitFrame.ctorIdx
#print axioms Champernowne.UnitFrame.ctorIdx
#check Champernowne.UnitFrame.mk.noConfusion
#print axioms Champernowne.UnitFrame.mk.noConfusion
#check Champernowne.UnitFrame.noConfusion
#print axioms Champernowne.UnitFrame.noConfusion
#check Champernowne.UnitFrame.noConfusionType
#print axioms Champernowne.UnitFrame.noConfusionType
#check Champernowne.UnitFrame.recOn
#print axioms Champernowne.UnitFrame.recOn
#check Champernowne.UnitFrame.rec
#print axioms Champernowne.UnitFrame.rec
#check Champernowne.UnitFrame.mk.inj
#print axioms Champernowne.UnitFrame.mk.inj
#check Champernowne.UnitFrame.mk.injEq
#print axioms Champernowne.UnitFrame.mk.injEq
#check Champernowne.UnitFrame.mk.sizeOf_spec
#print axioms Champernowne.UnitFrame.mk.sizeOf_spec
#check Champernowne.UnitFrame
#print axioms Champernowne.UnitFrame
#check Champernowne.UnitFrame.u
#print axioms Champernowne.UnitFrame.u
#check Champernowne.UnitFrame.w
#print axioms Champernowne.UnitFrame.w
#check Champernowne.UnitFrame.u_ne
#print axioms Champernowne.UnitFrame.u_ne
#check Champernowne.UnitFrame.li
#print axioms Champernowne.UnitFrame.li
#check Champernowne.UnitFrame.mul
#print axioms Champernowne.UnitFrame.mul
#check Champernowne.UnitFrame.R₀
#print axioms Champernowne.UnitFrame.R₀
#check Champernowne.UnitFrame.R
#print axioms Champernowne.UnitFrame.R
#check Champernowne.UnitFrame.u_mem
#print axioms Champernowne.UnitFrame.u_mem
#check Champernowne.UnitFrame.R₀_le_R
#print axioms Champernowne.UnitFrame.R₀_le_R
#check Champernowne.UnitFrame.u_zero
#print axioms Champernowne.UnitFrame.u_zero
#check Champernowne.UnitFrame.one_as_smul
#print axioms Champernowne.UnitFrame.one_as_smul
#check Champernowne.UnitFrame.u_inv_mem
#print axioms Champernowne.UnitFrame.u_inv_mem
#check Champernowne.UnitFrame.span_eq
#print axioms Champernowne.UnitFrame.span_eq
#check Champernowne.UnitFrame.mem_R_iff
#print axioms Champernowne.UnitFrame.mem_R_iff

-- Champernowne/Support/Gain.lean
#check Champernowne.Support.rowRatio
#print axioms Champernowne.Support.rowRatio
#check Champernowne.Support.rowRatio_apply
#print axioms Champernowne.Support.rowRatio_apply
#check Champernowne.Support.row_estimate
#print axioms Champernowne.Support.row_estimate
#check Champernowne.Support.estimated_raw
#print axioms Champernowne.Support.estimated_raw
#check Champernowne.Support.gain_bound
#print axioms Champernowne.Support.gain_bound

-- Champernowne/Support/Germ.lean
#check Champernowne.SeqField
#print axioms Champernowne.SeqField
#check Champernowne.seqAlgebra
#print axioms Champernowne.seqAlgebra
#check Champernowne.seqOut
#print axioms Champernowne.seqOut
#check Champernowne.seqOut_eq
#print axioms Champernowne.seqOut_eq
#check Champernowne.seqOut_coe
#print axioms Champernowne.seqOut_coe
#check Champernowne.seqOut_const
#print axioms Champernowne.seqOut_const
#check Champernowne.seqOut_zero
#print axioms Champernowne.seqOut_zero
#check Champernowne.seqOut_one
#print axioms Champernowne.seqOut_one
#check Champernowne.seqOut_add
#print axioms Champernowne.seqOut_add
#check Champernowne.seqOut_sub
#print axioms Champernowne.seqOut_sub
#check Champernowne.seqOut_mul
#print axioms Champernowne.seqOut_mul
#check Champernowne.seqOut_inv
#print axioms Champernowne.seqOut_inv
#check Champernowne.seqOut_ne
#print axioms Champernowne.seqOut_ne
#check Champernowne.toComplexSeq
#print axioms Champernowne.toComplexSeq
#check Champernowne.toComplexSeq_coe
#print axioms Champernowne.toComplexSeq_coe
#check Champernowne.seqOut_toComplexSeq
#print axioms Champernowne.seqOut_toComplexSeq
#check Champernowne.Rate
#print axioms Champernowne.Rate

-- Champernowne/Support/Input.lean
#check Champernowne.mainPlace
#print axioms Champernowne.mainPlace
#check Champernowne.mainEmbedding
#print axioms Champernowne.mainEmbedding
#check Champernowne.mainEmbedding_main
#print axioms Champernowne.mainEmbedding_main
#check Champernowne.mainEmbedding_norm
#print axioms Champernowne.mainEmbedding_norm
#check Champernowne.mainSystem
#print axioms Champernowne.mainSystem
#check Champernowne.ST₀
#print axioms Champernowne.ST₀
#check Champernowne.st₀_of_st
#print axioms Champernowne.st₀_of_st

-- Champernowne/Support/Matrix.lean
#check Champernowne.Support.shiftEmbedding
#print axioms Champernowne.Support.shiftEmbedding
#check Champernowne.Support.factor
#print axioms Champernowne.Support.factor
#check Champernowne.Support.factor_ne
#print axioms Champernowne.Support.factor_ne
#check Champernowne.Support.factor_spec
#print axioms Champernowne.Support.factor_spec
#check Champernowne.Support.shiftMatrix
#print axioms Champernowne.Support.shiftMatrix
#check Champernowne.Support.shiftMatrix_mem
#print axioms Champernowne.Support.shiftMatrix_mem
#check Champernowne.Support.shiftMatrix_diag
#print axioms Champernowne.Support.shiftMatrix_diag
#check Champernowne.Support.shiftMatrix_tri
#print axioms Champernowne.Support.shiftMatrix_tri
#check Champernowne.Support.shiftMatrix_sum
#print axioms Champernowne.Support.shiftMatrix_sum

-- Champernowne/Support/Order.lean
#check Champernowne.Support.weight_order
#print axioms Champernowne.Support.weight_order

-- Champernowne/Support/Product.lean
#check Champernowne.Support.raw_gain
#print axioms Champernowne.Support.raw_gain
#check Champernowne.Support.fixed_gain
#print axioms Champernowne.Support.fixed_gain

-- Champernowne/Support/Projective.lean
#check Champernowne.Support.proj_le
#print axioms Champernowne.Support.proj_le
#check Champernowne.Support.outside_cost
#print axioms Champernowne.Support.outside_cost
#check Champernowne.Support.projHt_eventual
#print axioms Champernowne.Support.projHt_eventual
#check Champernowne.Support.systemValues
#print axioms Champernowne.Support.systemValues
#check Champernowne.Support.systemValues.congr_simp
#print axioms Champernowne.Support.systemValues.congr_simp
#check Champernowne.Support.normalized_single
#print axioms Champernowne.Support.normalized_single
#check Champernowne.Support.projective_lower
#print axioms Champernowne.Support.projective_lower

-- Champernowne/Support/Realize.lean
#check Champernowne.Support.represent_unit
#print axioms Champernowne.Support.represent_unit
#check Champernowne.Support.degree_of_unit
#print axioms Champernowne.Support.degree_of_unit
#check Champernowne.Support.degree_of_unitSeq
#print axioms Champernowne.Support.degree_of_unitSeq
#check Champernowne.Support.frame_weight
#print axioms Champernowne.Support.frame_weight
#check Champernowne.Support.finite_constant
#print axioms Champernowne.Support.finite_constant
#check Champernowne.Support.mem_frame
#print axioms Champernowne.Support.mem_frame

-- Champernowne/Support/Replace.lean
#check Champernowne.Support.replaceRows
#print axioms Champernowne.Support.replaceRows
#check Champernowne.Support.replaceRows.congr_simp
#print axioms Champernowne.Support.replaceRows.congr_simp
#check Champernowne.Support.replaceRows_apply
#print axioms Champernowne.Support.replaceRows_apply
#check Champernowne.Support.replaceRows_other
#print axioms Champernowne.Support.replaceRows_other
#check Champernowne.Support.replaceRows_mem
#print axioms Champernowne.Support.replaceRows_mem
#check Champernowne.Support.replaceRows_other_mulVec
#print axioms Champernowne.Support.replaceRows_other_mulVec
#check Champernowne.Support.replaceRows_li
#print axioms Champernowne.Support.replaceRows_li

-- Champernowne/Support/Shift.lean
#check Champernowne.Support.height_rate
#print axioms Champernowne.Support.height_rate
#check Champernowne.Support.inv_height
#print axioms Champernowne.Support.inv_height
#check Champernowne.Support.shifted_rate
#print axioms Champernowne.Support.shifted_rate

-- Champernowne/Support/Theorem.lean
#check Champernowne.Support.fixed_box
#print axioms Champernowne.Support.fixed_box
#check Champernowne.Support.pass_boxes
#print axioms Champernowne.Support.pass_boxes
#check Champernowne.Support.rate_bound
#print axioms Champernowne.Support.rate_bound
#check Champernowne.Support.frame_bound_of_rates
#print axioms Champernowne.Support.frame_bound_of_rates
#check Champernowne.Support.frame_bound
#print axioms Champernowne.Support.frame_bound

-- Champernowne/Support/TwoSided.lean
#check Champernowne.Support.eventually_gt_exp
#print axioms Champernowne.Support.eventually_gt_exp
#check Champernowne.Support.lower_rate
#print axioms Champernowne.Support.lower_rate
#check Champernowne.Support.two_sided
#print axioms Champernowne.Support.two_sided

-- Champernowne/Support/UnitProduct.lean
#check Champernowne.Support.IsMarkedUnit
#print axioms Champernowne.Support.IsMarkedUnit
#check Champernowne.Support.sumValues
#print axioms Champernowne.Support.sumValues
#check Champernowne.Support.sumMatrix
#print axioms Champernowne.Support.sumMatrix
#check Champernowne.Support.sumMatrix_det
#print axioms Champernowne.Support.sumMatrix_det
#check Champernowne.Support.sumMatrix_apply
#print axioms Champernowne.Support.sumMatrix_apply
#check Champernowne.Support.sumMatrix_mulVec
#print axioms Champernowne.Support.sumMatrix_mulVec
#check Champernowne.Support.sumConclusion
#print axioms Champernowne.Support.sumConclusion
#check Champernowne.Support.sum_raw_eq
#print axioms Champernowne.Support.sum_raw_eq
#check Champernowne.Support.sum_normalized_lt
#print axioms Champernowne.Support.sum_normalized_lt
#check Champernowne.Support.no_unit_sum
#print axioms Champernowne.Support.no_unit_sum

-- Champernowne/Support/Units.lean
#check Champernowne.Support.escapes_of_li
#print axioms Champernowne.Support.escapes_of_li
#check Champernowne.Support.MarkedGerm
#print axioms Champernowne.Support.MarkedGerm
#check Champernowne.Support.MarkedGerm.congr_simp
#print axioms Champernowne.Support.MarkedGerm.congr_simp
#check Champernowne.Support.IsMarkedUnit.mono
#print axioms Champernowne.Support.IsMarkedUnit.mono
#check Champernowne.Support.MarkedGerm.ne
#print axioms Champernowne.Support.MarkedGerm.ne
#check Champernowne.Support.MarkedGerm.mul
#print axioms Champernowne.Support.MarkedGerm.mul
#check Champernowne.Support.MarkedGerm.inv
#print axioms Champernowne.Support.MarkedGerm.inv
#check Champernowne.Support.MarkedGerm.const
#print axioms Champernowne.Support.MarkedGerm.const
#check Champernowne.Support.MarkedGerm.common
#print axioms Champernowne.Support.MarkedGerm.common
#check Champernowne.Support.no_sum_germs
#print axioms Champernowne.Support.no_sum_germs
#check Champernowne.Support.unit_independence
#print axioms Champernowne.Support.unit_independence

-- Champernowne/Support/Weights.lean
#check Champernowne.Support.place_log_le_height
#print axioms Champernowne.Support.place_log_le_height
#check Champernowne.Support.main_log_le_height
#print axioms Champernowne.Support.main_log_le_height
#check Champernowne.Support.WLimit
#print axioms Champernowne.Support.WLimit
#check Champernowne.Support.WLimit.exists
#print axioms Champernowne.Support.WLimit.exists
#check Champernowne.Support.WLimit.mul
#print axioms Champernowne.Support.WLimit.mul
#check Champernowne.Support.WLimit.const
#print axioms Champernowne.Support.WLimit.const
#check Champernowne.Support.WLimit.rate
#print axioms Champernowne.Support.WLimit.rate
#check Champernowne.Support.exists_weight
#print axioms Champernowne.Support.exists_weight
#check Champernowne.Support.weightMap
#print axioms Champernowne.Support.weightMap
#check Champernowne.Support.frame
#print axioms Champernowne.Support.frame
#check Champernowne.Support.frame.congr_simp
#print axioms Champernowne.Support.frame.congr_simp
#check Champernowne.Support.frame_limit
#print axioms Champernowne.Support.frame_limit
#check Champernowne.Support.frame_rate
#print axioms Champernowne.Support.frame_rate

-- Champernowne/Transfer/Basis.lean
#check Champernowne.Transfer.clear
#print axioms Champernowne.Transfer.clear
#check Champernowne.Transfer.basis_denominator
#print axioms Champernowne.Transfer.basis_denominator
#check Champernowne.Transfer.alpha_pair
#print axioms Champernowne.Transfer.alpha_pair
#check Champernowne.Transfer.Covered
#print axioms Champernowne.Transfer.Covered
#check Champernowne.Transfer.Covered.mono
#print axioms Champernowne.Transfer.Covered.mono

-- Champernowne/Transfer/Cover.lean
#check Champernowne.Transfer.liftK
#print axioms Champernowne.Transfer.liftK
#check Champernowne.Transfer.liftK.congr_simp
#print axioms Champernowne.Transfer.liftK.congr_simp
#check Champernowne.Transfer.liftK_map
#print axioms Champernowne.Transfer.liftK_map
#check Champernowne.Transfer.liftK_height
#print axioms Champernowne.Transfer.liftK_height
#check Champernowne.Transfer.finite_in_frame
#print axioms Champernowne.Transfer.finite_in_frame
#check Champernowne.Transfer.approx_span
#print axioms Champernowne.Transfer.approx_span
#check Champernowne.Transfer.single_cover
#print axioms Champernowne.Transfer.single_cover
#check Champernowne.Transfer.simultaneous_cover
#print axioms Champernowne.Transfer.simultaneous_cover
#check Champernowne.Transfer.simultaneous_height
#print axioms Champernowne.Transfer.simultaneous_height

-- Champernowne/Transfer/Estimate.lean
#check Champernowne.Transfer.UnitRates
#print axioms Champernowne.Transfer.UnitRates
#check Champernowne.Transfer.rate_scalar
#print axioms Champernowne.Transfer.rate_scalar
#check Champernowne.Transfer.rate_evaluate
#print axioms Champernowne.Transfer.rate_evaluate
#check Champernowne.Transfer.Lift.rate
#print axioms Champernowne.Transfer.Lift.rate
#check Champernowne.Transfer.Den.rate
#print axioms Champernowne.Transfer.Den.rate
#check Champernowne.Transfer.pair
#print axioms Champernowne.Transfer.pair
#check Champernowne.Transfer.pair_zero
#print axioms Champernowne.Transfer.pair_zero
#check Champernowne.Transfer.pair_add
#print axioms Champernowne.Transfer.pair_add
#check Champernowne.Transfer.pair_sub
#print axioms Champernowne.Transfer.pair_sub
#check Champernowne.Transfer.pair_mul
#print axioms Champernowne.Transfer.pair_mul
#check Champernowne.Transfer.Upper
#print axioms Champernowne.Transfer.Upper
#check Champernowne.Transfer.Upper.lift
#print axioms Champernowne.Transfer.Upper.lift
#check Champernowne.Transfer.Upper.fraction
#print axioms Champernowne.Transfer.Upper.fraction
#check Champernowne.Transfer.pair_rate
#print axioms Champernowne.Transfer.pair_rate
#check Champernowne.Transfer.Den.inverse_rate
#print axioms Champernowne.Transfer.Den.inverse_rate
#check Champernowne.Transfer.Fraction.rate
#print axioms Champernowne.Transfer.Fraction.rate

-- Champernowne/Transfer/Evaluate.lean
#check Champernowne.Transfer.Lift.eval
#print axioms Champernowne.Transfer.Lift.eval
#check Champernowne.Transfer.Fraction.eval
#print axioms Champernowne.Transfer.Fraction.eval
#check Champernowne.Transfer.Fraction.unique
#print axioms Champernowne.Transfer.Fraction.unique
#check Champernowne.Transfer.Fraction.injective
#print axioms Champernowne.Transfer.Fraction.injective
#check Champernowne.Transfer.Fraction.weight_unique
#print axioms Champernowne.Transfer.Fraction.weight_unique

-- Champernowne/Transfer/Expansion.lean
#check Champernowne.Transfer.uniform_bound
#print axioms Champernowne.Transfer.uniform_bound
#check Champernowne.Transfer.Realizes
#print axioms Champernowne.Transfer.Realizes
#check Champernowne.Transfer.Expansion
#print axioms Champernowne.Transfer.Expansion
#check Champernowne.Transfer.Expansion.finite
#print axioms Champernowne.Transfer.Expansion.finite
#check Champernowne.Transfer.Expansion.zero
#print axioms Champernowne.Transfer.Expansion.zero
#check Champernowne.Transfer.Expansion.add
#print axioms Champernowne.Transfer.Expansion.add
#check Champernowne.Transfer.Expansion.sum
#print axioms Champernowne.Transfer.Expansion.sum
#check Champernowne.Transfer.Expansion.mul
#print axioms Champernowne.Transfer.Expansion.mul
#check Champernowne.Transfer.Expansion.eq_zero_of_negligible
#print axioms Champernowne.Transfer.Expansion.eq_zero_of_negligible
#check Champernowne.Transfer.Expansion.negligible_of_eq_zero
#print axioms Champernowne.Transfer.Expansion.negligible_of_eq_zero
#check Champernowne.Transfer.Realizes.expansion_iff
#print axioms Champernowne.Transfer.Realizes.expansion_iff
#check Champernowne.Transfer.Realizes.one
#print axioms Champernowne.Transfer.Realizes.one
#check Champernowne.Transfer.Realizes.mul
#print axioms Champernowne.Transfer.Realizes.mul
#check Champernowne.Transfer.Realizes.prod
#print axioms Champernowne.Transfer.Realizes.prod
#check Champernowne.Transfer.Realizes.pow
#print axioms Champernowne.Transfer.Realizes.pow

-- Champernowne/Transfer/Fraction.lean
#check Champernowne.Transfer.Den
#print axioms Champernowne.Transfer.Den
#check Champernowne.Transfer.Fraction
#print axioms Champernowne.Transfer.Fraction
#check Champernowne.Transfer.Den.one
#print axioms Champernowne.Transfer.Den.one
#check Champernowne.Transfer.Den.mul
#print axioms Champernowne.Transfer.Den.mul
#check Champernowne.Transfer.Lift.fraction
#print axioms Champernowne.Transfer.Lift.fraction
#check Champernowne.Transfer.Fraction.zero
#print axioms Champernowne.Transfer.Fraction.zero
#check Champernowne.Transfer.Fraction.one
#print axioms Champernowne.Transfer.Fraction.one
#check Champernowne.Transfer.Fraction.mul
#print axioms Champernowne.Transfer.Fraction.mul
#check Champernowne.Transfer.Fraction.add
#print axioms Champernowne.Transfer.Fraction.add
#check Champernowne.Transfer.Fraction.sub
#print axioms Champernowne.Transfer.Fraction.sub
#check Champernowne.Transfer.Fraction.sum
#print axioms Champernowne.Transfer.Fraction.sum
#check Champernowne.Transfer.Fraction.homogeneous_inv
#print axioms Champernowne.Transfer.Fraction.homogeneous_inv
#check Champernowne.Transfer.Fraction.common
#print axioms Champernowne.Transfer.Fraction.common
#check Champernowne.Transfer.Fraction.finite
#print axioms Champernowne.Transfer.Fraction.finite
#check Champernowne.Transfer.scalars
#print axioms Champernowne.Transfer.scalars
#check Champernowne.Transfer.mem_scalars
#print axioms Champernowne.Transfer.mem_scalars
#check Champernowne.Transfer.single_mul_of_mem_scalars
#print axioms Champernowne.Transfer.single_mul_of_mem_scalars

-- Champernowne/Transfer/Hahn.lean
#check Champernowne.Transfer.Agree
#print axioms Champernowne.Transfer.Agree
#check Champernowne.Transfer.Agree.refl
#print axioms Champernowne.Transfer.Agree.refl
#check Champernowne.Transfer.Agree.symm
#print axioms Champernowne.Transfer.Agree.symm
#check Champernowne.Transfer.Agree.trans
#print axioms Champernowne.Transfer.Agree.trans
#check Champernowne.Transfer.Agree.mono
#print axioms Champernowne.Transfer.Agree.mono
#check Champernowne.Transfer.Agree.add
#print axioms Champernowne.Transfer.Agree.add
#check Champernowne.Transfer.Agree.sub
#print axioms Champernowne.Transfer.Agree.sub
#check Champernowne.Transfer.Agree.sub_zero_iff
#print axioms Champernowne.Transfer.Agree.sub_zero_iff
#check Champernowne.Transfer.Agree.order_iff
#print axioms Champernowne.Transfer.Agree.order_iff
#check Champernowne.Transfer.Agree.mul_zero
#print axioms Champernowne.Transfer.Agree.mul_zero
#check Champernowne.Transfer.Agree.mul_right
#print axioms Champernowne.Transfer.Agree.mul_right
#check Champernowne.Transfer.Agree.mul_left
#print axioms Champernowne.Transfer.Agree.mul_left
#check Champernowne.Transfer.Agree.bound
#print axioms Champernowne.Transfer.Agree.bound
#check Champernowne.Transfer.Agree.eq_of_all
#print axioms Champernowne.Transfer.Agree.eq_of_all
#check Champernowne.Transfer.stabilize
#print axioms Champernowne.Transfer.stabilize
#check Champernowne.Transfer.regular
#print axioms Champernowne.Transfer.regular
#check Champernowne.Transfer.mem_regular
#print axioms Champernowne.Transfer.mem_regular
#check Champernowne.Transfer.finite_below
#print axioms Champernowne.Transfer.finite_below

-- Champernowne/Transfer/Main.lean
#check Champernowne.Transfer.series_sequential
#print axioms Champernowne.Transfer.series_sequential

-- Champernowne/Transfer/NonCancellation.lean
#check Champernowne.Transfer.li_numfield
#print axioms Champernowne.Transfer.li_numfield
#check Champernowne.Transfer.not_small
#print axioms Champernowne.Transfer.not_small
#check Champernowne.Transfer.value_germ
#print axioms Champernowne.Transfer.value_germ
#check Champernowne.Transfer.value_scale
#print axioms Champernowne.Transfer.value_scale
#check Champernowne.Transfer.coefficients_negligible
#print axioms Champernowne.Transfer.coefficients_negligible
#check Champernowne.Transfer.not_rapid
#print axioms Champernowne.Transfer.not_rapid

-- Champernowne/Transfer/Rate.lean
#check Champernowne.Rate.coe_iff
#print axioms Champernowne.Rate.coe_iff
#check Champernowne.Rate.of_bound
#print axioms Champernowne.Rate.of_bound
#check Champernowne.Rate.mono
#print axioms Champernowne.Rate.mono
#check Champernowne.Rate.zero
#print axioms Champernowne.Rate.zero
#check Champernowne.Rate.mul
#print axioms Champernowne.Rate.mul
#check Champernowne.Rate.neg
#print axioms Champernowne.Rate.neg
#check Champernowne.Rate.inv_of_upper
#print axioms Champernowne.Rate.inv_of_upper
#check Champernowne.Rate.eventually_exp
#print axioms Champernowne.Rate.eventually_exp
#check Champernowne.Rate.const
#print axioms Champernowne.Rate.const
#check Champernowne.Rate.one
#print axioms Champernowne.Rate.one
#check Champernowne.Rate.add
#print axioms Champernowne.Rate.add
#check Champernowne.Rate.sub
#print axioms Champernowne.Rate.sub
#check Champernowne.Rate.sum
#print axioms Champernowne.Rate.sum
#check Champernowne.Transfer.Negligible
#print axioms Champernowne.Transfer.Negligible
#check Champernowne.Transfer.Negligible.of_rapid
#print axioms Champernowne.Transfer.Negligible.of_rapid
#check Champernowne.Transfer.Negligible.mul
#print axioms Champernowne.Transfer.Negligible.mul
#check Champernowne.Transfer.Negligible.mul_left
#print axioms Champernowne.Transfer.Negligible.mul_left

-- Champernowne/Transfer/Reduction.lean
#check Champernowne.Transfer.sequential_of
#print axioms Champernowne.Transfer.sequential_of

-- Champernowne/Transfer/Rows.lean
#check Champernowne.Transfer.upper_prod
#print axioms Champernowne.Transfer.upper_prod
#check Champernowne.Transfer.upper_plain
#print axioms Champernowne.Transfer.upper_plain
#check Champernowne.Transfer.upper_one
#print axioms Champernowne.Transfer.upper_one
#check Champernowne.Transfer.regular_rates
#print axioms Champernowne.Transfer.regular_rates
#check Champernowne.Transfer.Covered.approx
#print axioms Champernowne.Transfer.Covered.approx
#check Champernowne.Transfer.Fraction.rate_iff
#print axioms Champernowne.Transfer.Fraction.rate_iff
#check Champernowne.Transfer.fraction_bounds
#print axioms Champernowne.Transfer.fraction_bounds

-- Champernowne/Transfer/Specialize.lean
#check Champernowne.Transfer.mon
#print axioms Champernowne.Transfer.mon
#check Champernowne.Transfer.Realizes.mon
#print axioms Champernowne.Transfer.Realizes.mon
#check Champernowne.Transfer.coeff_vanish
#print axioms Champernowne.Transfer.coeff_vanish
#check Champernowne.Transfer.value
#print axioms Champernowne.Transfer.value
#check Champernowne.Transfer.specialize_stable
#print axioms Champernowne.Transfer.specialize_stable
#check Champernowne.Transfer.specialize
#print axioms Champernowne.Transfer.specialize

-- Champernowne/Transfer/Stable.lean
#check Champernowne.Transfer.Approx
#print axioms Champernowne.Transfer.Approx
#check Champernowne.Transfer.stable_difference
#print axioms Champernowne.Transfer.stable_difference
#check Champernowne.Transfer.Approx.stable
#print axioms Champernowne.Transfer.Approx.stable
#check Champernowne.Transfer.Expansion.column
#print axioms Champernowne.Transfer.Expansion.column

-- Champernowne/Transfer/Tag.lean
#check Champernowne.Transfer.evaluate
#print axioms Champernowne.Transfer.evaluate
#check Champernowne.Transfer.tag
#print axioms Champernowne.Transfer.tag
#check Champernowne.Transfer.tag_single
#print axioms Champernowne.Transfer.tag_single
#check Champernowne.Transfer.tag_finite
#print axioms Champernowne.Transfer.tag_finite
#check Champernowne.Transfer.tag_coeff
#print axioms Champernowne.Transfer.tag_coeff
#check Champernowne.Transfer.tag_coeff_eq_zero_iff
#print axioms Champernowne.Transfer.tag_coeff_eq_zero_iff
#check Champernowne.Transfer.tag_agree_zero
#print axioms Champernowne.Transfer.tag_agree_zero
#check Champernowne.Transfer.eval_mem
#print axioms Champernowne.Transfer.eval_mem
#check Champernowne.Transfer.tag_regular
#print axioms Champernowne.Transfer.tag_regular
#check Champernowne.Transfer.Lift
#print axioms Champernowne.Transfer.Lift
#check Champernowne.Transfer.Lift.exists_iff
#print axioms Champernowne.Transfer.Lift.exists_iff
#check Champernowne.Transfer.Lift.unique
#print axioms Champernowne.Transfer.Lift.unique
#check Champernowne.Transfer.Lift.injective
#print axioms Champernowne.Transfer.Lift.injective
#check Champernowne.Transfer.Lift.gen
#print axioms Champernowne.Transfer.Lift.gen
#check Champernowne.Transfer.Lift.unit
#print axioms Champernowne.Transfer.Lift.unit
#check Champernowne.Transfer.Lift.one
#print axioms Champernowne.Transfer.Lift.one
#check Champernowne.Transfer.Lift.zero
#print axioms Champernowne.Transfer.Lift.zero
#check Champernowne.Transfer.Lift.add
#print axioms Champernowne.Transfer.Lift.add
#check Champernowne.Transfer.Lift.sub
#print axioms Champernowne.Transfer.Lift.sub
#check Champernowne.Transfer.Lift.mul
#print axioms Champernowne.Transfer.Lift.mul
#check Champernowne.Transfer.Lift.finite
#print axioms Champernowne.Transfer.Lift.finite
#check Champernowne.Transfer.Lift.regular
#print axioms Champernowne.Transfer.Lift.regular

-- Champernowne/Transfer/Tails.lean
#check Champernowne.Transfer.agree_partial
#print axioms Champernowne.Transfer.agree_partial
#check Champernowne.Transfer.blockF_mem
#print axioms Champernowne.Transfer.blockF_mem
#check Champernowne.Transfer.blockRev_mem
#print axioms Champernowne.Transfer.blockRev_mem
#check Champernowne.Transfer.blockJump_mem
#print axioms Champernowne.Transfer.blockJump_mem
#check Champernowne.Transfer.realizes_formal
#print axioms Champernowne.Transfer.realizes_formal
#check Champernowne.Transfer.Z_scalar
#print axioms Champernowne.Transfer.Z_scalar
#check Champernowne.Transfer.jump_scalar
#print axioms Champernowne.Transfer.jump_scalar
#check Champernowne.Transfer.block_fraction
#print axioms Champernowne.Transfer.block_fraction
#check Champernowne.Transfer.realizes_series
#print axioms Champernowne.Transfer.realizes_series

-- Champernowne/Transfer/TwoFour.lean
#check Champernowne.Transfer.TwoFour.two
#print axioms Champernowne.Transfer.TwoFour.two
#check Champernowne.Transfer.TwoFour.four
#print axioms Champernowne.Transfer.TwoFour.four
#check Champernowne.Transfer.TwoFour.scale
#print axioms Champernowne.Transfer.TwoFour.scale
#check Champernowne.Transfer.TwoFour.scale_strict
#print axioms Champernowne.Transfer.TwoFour.scale_strict
#check Champernowne.Transfer.TwoFour.at_scale
#print axioms Champernowne.Transfer.TwoFour.at_scale
#check Champernowne.Transfer.TwoFour.k_two
#print axioms Champernowne.Transfer.TwoFour.k_two
#check Champernowne.Transfer.TwoFour.k_four
#print axioms Champernowne.Transfer.TwoFour.k_four
#check Champernowne.Transfer.TwoFour.blockZ_eq
#print axioms Champernowne.Transfer.TwoFour.blockZ_eq
#check Champernowne.Transfer.TwoFour.Z_eq
#print axioms Champernowne.Transfer.TwoFour.Z_eq
#check Champernowne.Transfer.TwoFour.matched
#print axioms Champernowne.Transfer.TwoFour.matched
#check Champernowne.Transfer.TwoFour.match_iff
#print axioms Champernowne.Transfer.TwoFour.match_iff
#check Champernowne.Transfer.TwoFour.first_index
#print axioms Champernowne.Transfer.TwoFour.first_index
#check Champernowne.Transfer.TwoFour.scale_tendsto
#print axioms Champernowne.Transfer.TwoFour.scale_tendsto
#check Champernowne.Transfer.TwoFour.same_weight
#print axioms Champernowne.Transfer.TwoFour.same_weight
#check Champernowne.Transfer.TwoFour.first_weight
#print axioms Champernowne.Transfer.TwoFour.first_weight

-- Champernowne/Values/Basic.lean
#check Champernowne.MahlerEquation
#print axioms Champernowne.MahlerEquation
#check Champernowne.IsMahlerValue
#print axioms Champernowne.IsMahlerValue
#check Champernowne.mahlerField
#print axioms Champernowne.mahlerField
#check Champernowne.IsMahlerValue.mem_mahlerField
#print axioms Champernowne.IsMahlerValue.mem_mahlerField

-- Champernowne/Values/Coefficients.lean
#check Champernowne.Mahler.fieldOf
#print axioms Champernowne.Mahler.fieldOf
#check Champernowne.Mahler.instNumberFieldSubtypeComplexMemNumFieldFieldOf
#print axioms Champernowne.Mahler.instNumberFieldSubtypeComplexMemNumFieldFieldOf
#check Champernowne.Mahler.eventually_mem
#print axioms Champernowne.Mahler.eventually_mem
#check Champernowne.Mahler.eventually_poly
#print axioms Champernowne.Mahler.eventually_poly
#check Champernowne.Mahler.poly_mem
#print axioms Champernowne.Mahler.poly_mem
#check Champernowne.Mahler.poly_jet_mem
#print axioms Champernowne.Mahler.poly_jet_mem
#check Champernowne.Mahler.jet_term_mem
#print axioms Champernowne.Mahler.jet_term_mem
#check Champernowne.Mahler.common_field
#print axioms Champernowne.Mahler.common_field

-- Champernowne/Values/Continuation.lean
#check Champernowne.MahlerEquation.of_meromorphic
#print axioms Champernowne.MahlerEquation.of_meromorphic
#check Champernowne.IsMahlerValue.of_meromorphic
#print axioms Champernowne.IsMahlerValue.of_meromorphic

-- Champernowne/Values/Determinant.lean
#check Champernowne.Descent.TestRing
#print axioms Champernowne.Descent.TestRing
#check Champernowne.Descent.FamilyRing
#print axioms Champernowne.Descent.FamilyRing
#check Champernowne.Descent.liftConst
#print axioms Champernowne.Descent.liftConst
#check Champernowne.Descent.lhs
#print axioms Champernowne.Descent.lhs
#check Champernowne.Descent.rhs
#print axioms Champernowne.Descent.rhs
#check Champernowne.Descent.determinant
#print axioms Champernowne.Descent.determinant
#check Champernowne.Descent.plug
#print axioms Champernowne.Descent.plug
#check Champernowne.Descent.plug_const
#print axioms Champernowne.Descent.plug_const
#check Champernowne.Descent.plug_lhs
#print axioms Champernowne.Descent.plug_lhs
#check Champernowne.Descent.plug_rhs
#print axioms Champernowne.Descent.plug_rhs
#check Champernowne.Descent.plug_det
#print axioms Champernowne.Descent.plug_det
#check Champernowne.Descent.plug_sum
#print axioms Champernowne.Descent.plug_sum
#check Champernowne.Descent.test_continuous
#print axioms Champernowne.Descent.test_continuous
#check Champernowne.Descent.uniform_coeff
#print axioms Champernowne.Descent.uniform_coeff
#check Champernowne.Descent.determinant_lower
#print axioms Champernowne.Descent.determinant_lower

-- Champernowne/Values/Fibers.lean
#check Champernowne.Descent.fiber
#print axioms Champernowne.Descent.fiber
#check Champernowne.Descent.fiber_coeff
#print axioms Champernowne.Descent.fiber_coeff
#check Champernowne.Descent.fiber_eval
#print axioms Champernowne.Descent.fiber_eval
#check Champernowne.Descent.fiber_degree_le
#print axioms Champernowne.Descent.fiber_degree_le
#check Champernowne.Descent.fiber_top
#print axioms Champernowne.Descent.fiber_top
#check Champernowne.Descent.model
#print axioms Champernowne.Descent.model
#check Champernowne.Descent.model_eval
#print axioms Champernowne.Descent.model_eval
#check Champernowne.Descent.model_ne
#print axioms Champernowne.Descent.model_ne
#check Champernowne.Descent.resultant_somewhere
#print axioms Champernowne.Descent.resultant_somewhere
#check Champernowne.Descent.Coeff
#print axioms Champernowne.Descent.Coeff
#check Champernowne.Descent.poly
#print axioms Champernowne.Descent.poly
#check Champernowne.Descent.poly_coeff
#print axioms Champernowne.Descent.poly_coeff
#check Champernowne.Descent.poly_degree
#print axioms Champernowne.Descent.poly_degree
#check Champernowne.Descent.poly_ne
#print axioms Champernowne.Descent.poly_ne
#check Champernowne.Descent.poly_continuous_eval
#print axioms Champernowne.Descent.poly_continuous_eval
#check Champernowne.Descent.continuous_roots
#print axioms Champernowne.Descent.continuous_roots
#check Champernowne.Descent.resultant_upper
#print axioms Champernowne.Descent.resultant_upper

-- Champernowne/Values/Jets.lean
#check Champernowne.Mahler.analytic_poly
#print axioms Champernowne.Mahler.analytic_poly
#check Champernowne.Mahler.analytic_jet
#print axioms Champernowne.Mahler.analytic_jet
#check Champernowne.Mahler.analytic_pow
#print axioms Champernowne.Mahler.analytic_pow
#check Champernowne.Mahler.analytic_sum
#print axioms Champernowne.Mahler.analytic_sum
#check Champernowne.Mahler.germ_of_punctured
#print axioms Champernowne.Mahler.germ_of_punctured
#check Champernowne.Mahler.jet_poly
#print axioms Champernowne.Mahler.jet_poly
#check Champernowne.Mahler.poly_order
#print axioms Champernowne.Mahler.poly_order
#check Champernowne.Mahler.recover
#print axioms Champernowne.Mahler.recover
#check Champernowne.Mahler.jet_comp_pow
#print axioms Champernowne.Mahler.jet_comp_pow

-- Champernowne/Values/Mahler.lean
#check Champernowne.Mahler.companion
#print axioms Champernowne.Mahler.companion
#check Champernowne.Mahler.column
#print axioms Champernowne.Mahler.column
#check Champernowne.Mahler.column_zero
#print axioms Champernowne.Mahler.column_zero
#check Champernowne.Mahler.companion_law
#print axioms Champernowne.Mahler.companion_law
#check Champernowne.Mahler.column_analytic
#print axioms Champernowne.Mahler.column_analytic
#check Champernowne.Mahler.column_field
#print axioms Champernowne.Mahler.column_field
#check Champernowne.IsMahlerValue.represented
#print axioms Champernowne.IsMahlerValue.represented
#check Champernowne.mahlerField_le_B
#print axioms Champernowne.mahlerField_le_B

-- Champernowne/Values/MovingResultant.lean
#check Champernowne.Descent.family_bound
#print axioms Champernowne.Descent.family_bound
#check Champernowne.Descent.scale_bound
#print axioms Champernowne.Descent.scale_bound

-- Champernowne/Values/Normalize.lean
#check Champernowne.complexExponents
#print axioms Champernowne.complexExponents
#check Champernowne.complexExponents_real
#print axioms Champernowne.complexExponents_real
#check Champernowne.IsUNumber
#print axioms Champernowne.IsUNumber
#check Champernowne.Descent.normalized
#print axioms Champernowne.Descent.normalized
#check Champernowne.Descent.normalized_norm
#print axioms Champernowne.Descent.normalized_norm
#check Champernowne.Descent.normalized_eval
#print axioms Champernowne.Descent.normalized_eval
#check Champernowne.Descent.normalized_height
#print axioms Champernowne.Descent.normalized_height
#check Champernowne.Descent.weight
#print axioms Champernowne.Descent.weight
#check Champernowne.Descent.weight_nonneg
#print axioms Champernowne.Descent.weight_nonneg
#check Champernowne.Descent.power_height
#print axioms Champernowne.Descent.power_height

-- Champernowne/Values/Primitive.lean
#check Champernowne.Descent.Relation
#print axioms Champernowne.Descent.Relation
#check Champernowne.Descent.relation_exists
#print axioms Champernowne.Descent.relation_exists
#check Champernowne.Descent.primitive
#print axioms Champernowne.Descent.primitive

-- Champernowne/Values/Row.lean
#check Champernowne.Mahler.poly_height
#print axioms Champernowne.Mahler.poly_height
#check Champernowne.Mahler.row_step
#print axioms Champernowne.Mahler.row_step
#check Champernowne.Mahler.System.matrix
#print axioms Champernowne.Mahler.System.matrix
#check Champernowne.Mahler.System.matrix_height
#print axioms Champernowne.Mahler.System.matrix_height
#check Champernowne.Mahler.System.row
#print axioms Champernowne.Mahler.System.row
#check Champernowne.Mahler.System.row.eq_def
#print axioms Champernowne.Mahler.System.row.eq_def
#check Champernowne.Mahler.System.row_height
#print axioms Champernowne.Mahler.System.row_height
#check Champernowne.Mahler.System.coe_eval
#print axioms Champernowne.Mahler.System.coe_eval
#check Champernowne.Mahler.System.coe_matrix
#print axioms Champernowne.Mahler.System.coe_matrix
#check Champernowne.Mahler.System.row_eq
#print axioms Champernowne.Mahler.System.row_eq
#check Champernowne.Mahler.System.row_mem
#print axioms Champernowne.Mahler.System.row_mem
#check Champernowne.Mahler.System.scaled_height
#print axioms Champernowne.Mahler.System.scaled_height

-- Champernowne/Values/Sign.lean
#check Champernowne.isMahlerValue_of_sign_series
#print axioms Champernowne.isMahlerValue_of_sign_series

-- Champernowne/Values/Singular.lean
#check Champernowne.Mahler.System.regular_germ
#print axioms Champernowne.Mahler.System.regular_germ
#check Champernowne.Mahler.System.regular_jets
#print axioms Champernowne.Mahler.System.regular_jets
#check Champernowne.Mahler.System.represented
#print axioms Champernowne.Mahler.System.represented

-- Champernowne/Values/System.lean
#check Champernowne.Mahler.System.mk
#print axioms Champernowne.Mahler.System.mk
#check Champernowne.Mahler.System.casesOn
#print axioms Champernowne.Mahler.System.casesOn
#check Champernowne.Mahler.System.ctorIdx
#print axioms Champernowne.Mahler.System.ctorIdx
#check Champernowne.Mahler.System.mk.noConfusion
#print axioms Champernowne.Mahler.System.mk.noConfusion
#check Champernowne.Mahler.System.noConfusion
#print axioms Champernowne.Mahler.System.noConfusion
#check Champernowne.Mahler.System.noConfusionType
#print axioms Champernowne.Mahler.System.noConfusionType
#check Champernowne.Mahler.System.recOn
#print axioms Champernowne.Mahler.System.recOn
#check Champernowne.Mahler.System.rec
#print axioms Champernowne.Mahler.System.rec
#check Champernowne.Mahler.System.mk.congr_simp
#print axioms Champernowne.Mahler.System.mk.congr_simp
#check Champernowne.Mahler.System.mk.inj
#print axioms Champernowne.Mahler.System.mk.inj
#check Champernowne.Mahler.System.mk.injEq
#print axioms Champernowne.Mahler.System.mk.injEq
#check Champernowne.Mahler.System.mk.sizeOf_spec
#print axioms Champernowne.Mahler.System.mk.sizeOf_spec
#check Champernowne.Mahler.System
#print axioms Champernowne.Mahler.System
#check Champernowne.Mahler.System.den
#print axioms Champernowne.Mahler.System.den
#check Champernowne.Mahler.System.num
#print axioms Champernowne.Mahler.System.num
#check Champernowne.Mahler.System.ne
#print axioms Champernowne.Mahler.System.ne
#check Champernowne.Mahler.System.Law
#print axioms Champernowne.Mahler.System.Law
#check Champernowne.Mahler.System.avoid_finite
#print axioms Champernowne.Mahler.System.avoid_finite
#check Champernowne.Mahler.System.avoid_zeros
#print axioms Champernowne.Mahler.System.avoid_zeros
#check Champernowne.Mahler.System.pow_tendsto
#print axioms Champernowne.Mahler.System.pow_tendsto
#check Champernowne.Mahler.System.iterate
#print axioms Champernowne.Mahler.System.iterate
#check Champernowne.Mahler.System.iterate.congr_simp
#print axioms Champernowne.Mahler.System.iterate.congr_simp
#check Champernowne.Mahler.System.iterate.eq_def
#print axioms Champernowne.Mahler.System.iterate.eq_def
#check Champernowne.Mahler.System.iterate_zero
#print axioms Champernowne.Mahler.System.iterate_zero
#check Champernowne.Mahler.System.iterate_succ
#print axioms Champernowne.Mahler.System.iterate_succ
#check Champernowne.Mahler.System.iterate_germ
#print axioms Champernowne.Mahler.System.iterate_germ
#check Champernowne.Mahler.System.iterate_point
#print axioms Champernowne.Mahler.System.iterate_point
#check Champernowne.Mahler.System.jet
#print axioms Champernowne.Mahler.System.jet
#check Champernowne.Mahler.System.prolong
#print axioms Champernowne.Mahler.System.prolong
#check Champernowne.Mahler.System.prolong_point
#print axioms Champernowne.Mahler.System.prolong_point
#check Champernowne.Mahler.System.prolong_germ
#print axioms Champernowne.Mahler.System.prolong_germ

-- Champernowne/Values/Taylor.lean
#check Champernowne.Mahler.scale
#print axioms Champernowne.Mahler.scale
#check Champernowne.Mahler.scale_large
#print axioms Champernowne.Mahler.scale_large
#check Champernowne.Mahler.scale_atTop
#print axioms Champernowne.Mahler.scale_atTop
#check Champernowne.Mahler.taylor_term
#print axioms Champernowne.Mahler.taylor_term
#check Champernowne.Mahler.taylor_mem
#print axioms Champernowne.Mahler.taylor_mem
#check Champernowne.Mahler.System.represented_regular
#print axioms Champernowne.Mahler.System.represented_regular

-- Champernowne/Values/TheoremB.lean
#check Champernowne.BoundedRatios
#print axioms Champernowne.BoundedRatios
#check Champernowne.boundedRatios_id
#print axioms Champernowne.boundedRatios_id
#check Champernowne.Descent.select_scale
#print axioms Champernowne.Descent.select_scale
#check Champernowne.Descent.bounded
#print axioms Champernowne.Descent.bounded
#check Champernowne.Moving.bounded_exponents
#print axioms Champernowne.Moving.bounded_exponents
#check Champernowne.theoremB_on
#print axioms Champernowne.theoremB_on
#check Champernowne.theoremB
#print axioms Champernowne.theoremB
#check Champernowne.IsUNumber.descend_on
#print axioms Champernowne.IsUNumber.descend_on
#check Champernowne.IsUNumber.descend
#print axioms Champernowne.IsUNumber.descend
