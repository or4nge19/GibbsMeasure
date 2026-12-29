/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepSourcesWitness
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.QuadraticTiltWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.SourceFreezingWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.ReferenceLawNormalizerWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepSourcesWilsonWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.SourceFreezingBarycentreWitness

/-!
# Exact axiom audit for source insertions, Gaussian tilts and freezing

The 81 library checks cover the source transforms, kernel and reference-step adapters,
quadratic Gaussian tilts and quantitative freezing API, including four regression declarations.
Seven further checks cover the full barycentre reader, Wilson sources and reference
normalizer counterexamples. Each of the 88 declarations depends on exactly
`[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

/-- info:
'MeasureTheory.analyticOnNhd_integral_mul_pow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.analyticOnNhd_integral_mul_pow

/-- info:
'MeasureTheory.locally_dominated_mul_exp_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.locally_dominated_mul_exp_sum

/-- info:
'MeasureTheory.integrable_mul_exp_sum_of_integrable_exp_norm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integrable_mul_exp_sum_of_integrable_exp_norm

/-- info:
'MeasureTheory.analyticOnNhd_integral_mul_exp_of_integrable_exp_norm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.analyticOnNhd_integral_mul_exp_of_integrable_exp_norm

/-- info:
'MeasureTheory.integrable_exp_norm_mul_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integrable_exp_norm_mul_sum

/-- info:
'MeasureTheory.fderiv_integral_mul_exp_sum_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.fderiv_integral_mul_exp_sum_apply

/-- info:
'MeasureTheory.iteratedFDeriv_integral_mul_exp_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.iteratedFDeriv_integral_mul_exp_sum

/-- info:
'MeasureTheory.analyticOnNhd_integral_mul_exp' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.analyticOnNhd_integral_mul_exp

/-- info:
'MeasureTheory.integral_mul_exp_sum_eq_of_eq_on_real' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MeasureTheory.integral_mul_exp_sum_eq_of_eq_on_real

/-- info:
'ProbabilityTheory.Kernel.norm_integral_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.norm_integral_apply_le

/-- info:
'ProbabilityTheory.Kernel.integrable_exp_norm_integral_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.integrable_exp_norm_integral_apply

/-- info:
'ProbabilityTheory.Kernel.analyticOnNhd_integral_exp_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.analyticOnNhd_integral_exp_apply

/-- info:
'ProbabilityTheory.Kernel.iteratedFDeriv_integral_exp_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.iteratedFDeriv_integral_exp_apply

/-- info:
'ProbabilityTheory.Kernel.norm_integral_exp_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.norm_integral_exp_apply_le

/-- info:
'ProbabilityTheory.Kernel.integral_bind_withDensity_ofReal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.integral_bind_withDensity_ofReal

/-- info:
'ProbabilityTheory.Kernel.integral_exp_one_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.Kernel.integral_exp_one_apply

/-- info:
'LatticeGauge.LargeField.isMarkovKernel_productKernel' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isMarkovKernel_productKernel

/-- info:
'LatticeGauge.LargeField.integral_largeFieldStep' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.integral_largeFieldStep

/-- info:
'LatticeGauge.LargeField.integral_largeFieldStep_withDensity_ofReal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.integral_largeFieldStep_withDensity_ofReal

/-- info:
'LatticeGauge.LargeField.analyticOnNhd_integral_exp_largeFieldStep' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.analyticOnNhd_integral_exp_largeFieldStep

/-- info:
'LatticeGauge.LargeField.iteratedFDeriv_integral_exp_largeFieldStep' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.iteratedFDeriv_integral_exp_largeFieldStep

/-- info:
'LatticeGauge.LargeField.integral_exp_largeFieldStep_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.integral_exp_largeFieldStep_one

/-- info:
'LatticeGauge.LargeField.analyticOnNhd_integral_exp_referenceStep' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.analyticOnNhd_integral_exp_referenceStep

/-- info:
'LatticeGauge.LargeField.integral_referenceStep_withDensity_ofReal' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.integral_referenceStep_withDensity_ofReal

/-- info:
'LatticeGauge.integrable_exp_sum_norm_smearedAction' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.integrable_exp_sum_norm_smearedAction

/-- info:
'LatticeGauge.analyticOnNhd_integral_exp_smearedAction' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticOnNhd_integral_exp_smearedAction

/-- info:
'LatticeGauge.LargeField.measurable_referenceWeight_uncurry' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.measurable_referenceWeight_uncurry

/-- info:
'LatticeGauge.LargeField.measurable_referenceWeight_div' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.measurable_referenceWeight_div

/-- info:
'LatticeGauge.LargeField.lintegral_referenceWeight_div' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.lintegral_referenceWeight_div

/-- info:
'LatticeGauge.LargeField.referenceStep_apply_univ' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.referenceStep_apply_univ

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_multivariateGaussianPi' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_multivariateGaussianPi

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_multivariateGaussianPi_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_multivariateGaussianPi_ne_zero

/-- info:
'Matrix.integrable_norm_cexp_mul_exp_sum_norm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.integrable_norm_cexp_mul_exp_sum_norm

/-- info:
'Matrix.integral_cexp_neg_half_mul_dotProduct' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.integral_cexp_neg_half_mul_dotProduct

/-- info:
'Matrix.integral_cexp_neg_half_mul_dotProduct_mul_dotProduct' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.integral_cexp_neg_half_mul_dotProduct_mul_dotProduct

/-- info:
'Matrix.norm_ofReal_dotProduct_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_ofReal_dotProduct_mulVec_le

/-- info:
'Matrix.norm_cexp_neg_half_one_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_cexp_neg_half_one_sub_le

/-- info:
'Matrix.posDef_map_re_one_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_map_re_one_sub

/-- info:
'Matrix.analyticOnNhd_integral_cexp_neg_half_one_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.analyticOnNhd_integral_cexp_neg_half_one_sub

/-- info:
'Matrix.integral_cexp_neg_half_one_sub_div_eq_exp_trace_log' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.integral_cexp_neg_half_one_sub_div_eq_exp_trace_log

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_mul_multivariateGaussianPi' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_mul_multivariateGaussianPi

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_mul_dotProduct_div' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_mul_dotProduct_div

/-- info:
'Matrix.integral_cexp_neg_half_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.integral_cexp_neg_half_congr

/-- info:
'Matrix.norm_tsum_trace_log_le_card_log' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_tsum_trace_log_le_card_log

/-- info:
'Matrix.tsum_trace_log_neg_smul_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.tsum_trace_log_neg_smul_one

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_eq_div' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_eq_div

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_eq_exp_trace_log' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_eq_exp_trace_log

/-- info:
'Matrix.PosDef.transpose_inv_sqrt_mul_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.PosDef.transpose_inv_sqrt_mul_mul

/-- info:
'Matrix.norm_inv_one_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_inv_one_sub_le

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_eq_exp_trace_log_inv_sqrt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_eq_exp_trace_log_inv_sqrt

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_smul_eq_cpow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_smul_eq_cpow

/-- info:
'ProbabilityTheory.norm_half_tsum_trace_log_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.norm_half_tsum_trace_log_le

/-- info:
'ProbabilityTheory.norm_integral_cexp_quadratic_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.norm_integral_cexp_quadratic_le

/-- info:
'Matrix.inv_congr_sub_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.inv_congr_sub_eq

/-- info:
'Matrix.norm_inv_congr_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_inv_congr_sub_le

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_eq_whitened_div' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_eq_whitened_div

/-- info:
'ProbabilityTheory.analyticOnNhd_integral_cexp_quadratic' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.analyticOnNhd_integral_cexp_quadratic

/-- info:
'Matrix.posDef_map_re_sub_of_norm_congr_lt_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.posDef_map_re_sub_of_norm_congr_lt_one

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_mul_dotProduct_div_of_norm_lt_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_mul_dotProduct_div_of_norm_lt_one

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_source_eq_cpow' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_source_eq_cpow

/-- info:
'ProbabilityTheory.integral_cexp_quadratic_smul_mul_dotProduct_div' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_cexp_quadratic_smul_mul_dotProduct_div

/-- info:
'Function.mem_lipschitzBall_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Function.mem_lipschitzBall_iff

/-- info:
'Function.isOpen_lipschitzBall' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Function.isOpen_lipschitzBall

/-- info:
'Function.lipschitzBall_mono' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Function.lipschitzBall_mono

/-- info:
'Function.add_smul_sub_const_mem_lipschitzBall' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Function.add_smul_sub_const_mem_lipschitzBall

/-- info:
'Function.norm_sub_const_le_of_mem_lipschitzBall' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Function.norm_sub_const_le_of_mem_lipschitzBall

/-- info:
'LatticeGauge.LargeField.isOpen_sourceClass' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.isOpen_sourceClass

/-- info:
'LatticeGauge.LargeField.sourceRadius_sub' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.sourceRadius_sub

/-- info:
'LatticeGauge.LargeField.sourceRadius_gap_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.sourceRadius_gap_le

/-- info:
'LatticeGauge.LargeField.sourceLipschitzRadius_pos' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.sourceLipschitzRadius_pos

/-- info:
'LatticeGauge.LargeField.source_scaled_lipschitzRadius_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.source_scaled_lipschitzRadius_eq

/-- info:
'LatticeGauge.LargeField.sourceClass_mono' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.sourceClass_mono

/-- info:
'LatticeGauge.LargeField.norm_sub_le_of_sourceClass' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_sub_le_of_sourceClass

/-- info:
'LatticeGauge.LargeField.norm_sub_le_of_sourceClass_barycentres' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.norm_sub_le_of_sourceClass_barycentres

/-- info:
'LatticeGauge.LargeField.mem_sourceClass_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.mem_sourceClass_iff

/-- info:
'ProbabilityTheory.integral_multivariateGaussianPi_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ProbabilityTheory.integral_multivariateGaussianPi_zero

/-- info:
'LatticeGauge.LargeField.measurable_referenceWeight_uncurry_of_measurableSet' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.measurable_referenceWeight_uncurry_of_measurableSet

/-- info:
'LatticeGauge.LargeField.measurable_referenceWeight_div_of_measurableSet' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.measurable_referenceWeight_div_of_measurableSet

/-- info:
'LatticeGauge.LargeField.lintegral_referenceWeight_div_of_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.lintegral_referenceWeight_div_of_normalizer

/-- info:
'LatticeGauge.LargeField.analyticOnNhd_integral_exp_referenceStep_of_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.analyticOnNhd_integral_exp_referenceStep_of_normalizer

/-- info:
'LatticeGauge.LargeField.integral_referenceStep_withDensity_ofReal_of_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.integral_referenceStep_withDensity_ofReal_of_normalizer

/-- info:
'ReaderWitness.reader_freezing_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ReaderWitness.reader_freezing_witness

/-- info:
'WilsonWitness.wilson_source_nontrivial' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WilsonWitness.wilson_source_nontrivial

/-- info:
'WilsonWitness.wilson_reference_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WilsonWitness.wilson_reference_witness

/-- info:
'WilsonWitness.wilson_kernel_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WilsonWitness.wilson_kernel_witness

/-- info:
'WilsonWitness.wilson_real_tilt_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms WilsonWitness.wilson_real_tilt_witness

/-- info:
'normalizer_nonzero_falsifier' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizer_nonzero_falsifier

/-- info:
'normalizer_finite_falsifier' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms normalizer_finite_falsifier
