import Cyclo.Transfer.Upper
import Cyclo.Intersection
import Cyclo.Normal.Law
import Cyclo.Sharp.Asymptotic
import Cyclo.Result

/-! # Cyclovariety measures, from the exponent matrix to logarithmic growth -/
#check Cyclo.chord
#check Cyclo.energy_bound
#check Cyclo.chi_prod
#check Cyclo.orthogonal
#check Cyclo.jensen
#check Cyclo.second
#check Cyclo.fourth
#check Cyclo.fourth_le
#check Cyclo.lower_polynomial
#check Cyclo.from_moments
#check Cyclo.upper_moment
#check Cyclo.growth
#check Cyclo.power
#check Cyclo.circular
#check Cyclo.cyclovariety_growth
#check Cyclo.cyclovariety_cutoff
#check Cyclo.conjecture_9_2_1
#check Cyclo.logarithmic_slope

#print axioms Cyclo.chord
#print axioms Cyclo.energy_bound
#print axioms Cyclo.chi_prod
#print axioms Cyclo.orthogonal
#print axioms Cyclo.jensen
#print axioms Cyclo.second
#print axioms Cyclo.fourth
#print axioms Cyclo.fourth_le
#print axioms Cyclo.lower_polynomial
#print axioms Cyclo.from_moments
#print axioms Cyclo.upper_moment
#print axioms Cyclo.growth
#print axioms Cyclo.power
#print axioms Cyclo.circular
#print axioms Cyclo.cyclovariety_growth
#print axioms Cyclo.cyclovariety_cutoff
#print axioms Cyclo.conjecture_9_2_1
#print axioms Cyclo.logarithmic_slope

#check Cyclo.decompose
#check Cyclo.from_samples
#check Cyclo.Sharp.large_factor
#check Cyclo.Sharp.block_decay
#check Cyclo.Sharp.sampled
#check Cyclo.explicit_lower
#check Cyclo.eventual_lower
#check Cyclo.asymptotic
#print axioms Cyclo.decompose
#print axioms Cyclo.from_samples
#print axioms Cyclo.Sharp.large_factor
#print axioms Cyclo.Sharp.block_decay
#print axioms Cyclo.Sharp.sampled
#print axioms Cyclo.explicit_lower
#print axioms Cyclo.eventual_lower
#print axioms Cyclo.asymptotic

#check Cyclo.Normal.opposite_iff
#check Cyclo.Normal.exact_variance
#check Cyclo.Normal.row_variance
#check Cyclo.Normal.parity
#check Cyclo.Normal.mean_third
#check Cyclo.Normal.single_error
#check Cyclo.Normal.product_gap
#check Cyclo.Normal.distance
#check Cyclo.Normal.characteristic
#check Cyclo.Normal.even_limit
#check Cyclo.Normal.odd_limit
#check Cyclo.Normal.even_law
#check Cyclo.Normal.odd_law
#print axioms Cyclo.Normal.opposite_iff
#print axioms Cyclo.Normal.exact_variance
#print axioms Cyclo.Normal.row_variance
#print axioms Cyclo.Normal.parity
#print axioms Cyclo.Normal.mean_third
#print axioms Cyclo.Normal.single_error
#print axioms Cyclo.Normal.product_gap
#print axioms Cyclo.Normal.distance
#print axioms Cyclo.Normal.characteristic
#print axioms Cyclo.Normal.even_limit
#print axioms Cyclo.Normal.odd_limit
#print axioms Cyclo.Normal.even_law
#print axioms Cyclo.Normal.odd_law

#check Cyclo.Transfer.second_mod
#check Cyclo.Transfer.fourth_mod
#check Cyclo.Transfer.normalized_energy
#check Cyclo.Transfer.energy_eq
#check Cyclo.Transfer.lift_polynomial
#check Cyclo.Transfer.chord_lift
#check Cyclo.Transfer.common_root_power
#check Cyclo.Transfer.many_dvd
#check Cyclo.Transfer.finite_energy
#check Cyclo.Transfer.finite_bounds
#check Cyclo.Transfer.comparison
#check Cyclo.Transfer.certificate_bounds
#check Cyclo.Transfer.exceptional_dvd
#check Cyclo.Transfer.bad_product
#check Cyclo.Transfer.exceptional_bound
#check Cyclo.Transfer.exceptional_log
#check Cyclo.Transfer.relative_density
#check Cyclo.Transfer.conjugate_iff
#check Cyclo.Transfer.equals_iff
#check Cyclo.Transfer.mem_conjugates
#check Cyclo.Transfer.degree_times
#check Cyclo.Transfer.gaussian_degree
#check Cyclo.Transfer.samples_eq_roots
#check Cyclo.Transfer.log_sum_mod
#check Cyclo.Transfer.log_average_mod
#check Cyclo.Transfer.log_all_mod
#check Cyclo.Transfer.gaussian_integral_int
#check Cyclo.Transfer.integer_average
#check Cyclo.Transfer.exists_generator
#check Cyclo.Transfer.direct
#check Cyclo.Transfer.simultaneous_comparison
#check Cyclo.Transfer.global_count
#check Cyclo.Transfer.density_zero
#check Cyclo.Transfer.cube_range
#print axioms Cyclo.Transfer.second_mod
#print axioms Cyclo.Transfer.fourth_mod
#print axioms Cyclo.Transfer.normalized_energy
#print axioms Cyclo.Transfer.energy_eq
#print axioms Cyclo.Transfer.lift_polynomial
#print axioms Cyclo.Transfer.chord_lift
#print axioms Cyclo.Transfer.common_root_power
#print axioms Cyclo.Transfer.many_dvd
#print axioms Cyclo.Transfer.finite_energy
#print axioms Cyclo.Transfer.finite_bounds
#print axioms Cyclo.Transfer.comparison
#print axioms Cyclo.Transfer.certificate_bounds
#print axioms Cyclo.Transfer.exceptional_dvd
#print axioms Cyclo.Transfer.bad_product
#print axioms Cyclo.Transfer.exceptional_bound
#print axioms Cyclo.Transfer.exceptional_log
#print axioms Cyclo.Transfer.relative_density
#print axioms Cyclo.Transfer.conjugate_iff
#print axioms Cyclo.Transfer.equals_iff
#print axioms Cyclo.Transfer.mem_conjugates
#print axioms Cyclo.Transfer.degree_times
#print axioms Cyclo.Transfer.gaussian_degree
#print axioms Cyclo.Transfer.samples_eq_roots
#print axioms Cyclo.Transfer.log_sum_mod
#print axioms Cyclo.Transfer.log_average_mod
#print axioms Cyclo.Transfer.log_all_mod
#print axioms Cyclo.Transfer.gaussian_integral_int
#print axioms Cyclo.Transfer.integer_average
#print axioms Cyclo.Transfer.exists_generator
#print axioms Cyclo.Transfer.direct
#print axioms Cyclo.Transfer.simultaneous_comparison
#print axioms Cyclo.Transfer.global_count
#print axioms Cyclo.Transfer.density_zero
#print axioms Cyclo.Transfer.cube_range

#check Cyclo.Transfer.small_count
#check Cyclo.Transfer.no_tiny_typical
#check Cyclo.Transfer.least_multiplier
#check Cyclo.Transfer.kappa_two
#check Cyclo.Transfer.generator_spec
#check Cyclo.Transfer.alpha_degree
#check Cyclo.Transfer.regular_indices
#check Cyclo.Transfer.range_g
#check Cyclo.Transfer.cube_suffices
#check Cyclo.Transfer.polylog_cube
#check Cyclo.Transfer.joint_iff
#check Cyclo.Transfer.prime_window_iff
#check Cyclo.Transfer.one_sided_iff
#check Cyclo.Transfer.joint_prime_window
#print axioms Cyclo.Transfer.small_count
#print axioms Cyclo.Transfer.no_tiny_typical
#print axioms Cyclo.Transfer.least_multiplier
#print axioms Cyclo.Transfer.kappa_two
#print axioms Cyclo.Transfer.generator_spec
#print axioms Cyclo.Transfer.alpha_degree
#print axioms Cyclo.Transfer.regular_indices
#print axioms Cyclo.Transfer.range_g
#print axioms Cyclo.Transfer.cube_suffices
#print axioms Cyclo.Transfer.polylog_cube
#print axioms Cyclo.Transfer.joint_iff
#print axioms Cyclo.Transfer.prime_window_iff
#print axioms Cyclo.Transfer.one_sided_iff
#print axioms Cyclo.Transfer.joint_prime_window

#check Cyclo.Intersection.real_sum
#check Cyclo.Intersection.first_le
#check Cyclo.Intersection.second_ge
#check Cyclo.Intersection.interval_real
#check Cyclo.Intersection.reflection
#check Cyclo.Intersection.realize_diffs
#check Cyclo.Intersection.real_interval
#check Cyclo.Intersection.torus_point
#check Cyclo.Transfer.uniform_upper
#check Cyclo.Transfer.corrected_upper
#check Cyclo.Transfer.uniform_asymptotic
#check Cyclo.Transfer.pointwise_upper
#check Cyclo.Transfer.upper_almost
#check Cyclo.Transfer.comparison_iff_lower
#print axioms Cyclo.Intersection.real_sum
#print axioms Cyclo.Intersection.first_le
#print axioms Cyclo.Intersection.second_ge
#print axioms Cyclo.Intersection.interval_real
#print axioms Cyclo.Intersection.reflection
#print axioms Cyclo.Intersection.realize_diffs
#print axioms Cyclo.Intersection.real_interval
#print axioms Cyclo.Intersection.torus_point
#print axioms Cyclo.Transfer.uniform_upper
#print axioms Cyclo.Transfer.corrected_upper
#print axioms Cyclo.Transfer.uniform_asymptotic
#print axioms Cyclo.Transfer.pointwise_upper
#print axioms Cyclo.Transfer.upper_almost
#print axioms Cyclo.Transfer.comparison_iff_lower
