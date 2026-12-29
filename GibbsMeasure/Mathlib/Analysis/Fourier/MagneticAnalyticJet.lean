/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Analytic.ThirdOrderAt
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTwistedJacobi
public import GibbsMeasure.Mathlib.Analysis.Matrix.CommonRate

/-!
# Twisted jets of families of kernels with analytic entries

`MagneticKernel.exists_hasTwistedJet_of_analyticAt`: a family `h(s)` of matrix kernels on `ℤ^ι`
that vanish off one finite set `F` for every `s`, whose entries `s ↦ h(s)(v)_{ij}`, `v ∈ F`, are
real analytic at `0`, has a twisted jet after a rescaling of the field: there is `s₀ > 0` such
that for every rate `ε` the family `σ ↦ h(s₀ σ)` satisfies `HasTwistedJet ε` with the jet
`J = (h(0), s₀ h′(0), (s₀² / 2) h″(0))` of the entrywise derivatives at `0`. The proof is the
third-order Taylor bound of every entry (`AnalyticAt.exists_norm_sub_taylor_two_le_cube`) on one
common interval, read in the `L²` operator norm of the fibre (`Matrix.l2_opNorm_le_card_mul`);
the moments are finite sums. It is the analytic analogue of `IsExpFamily.exists_hasTwistedJet`
(exponential families).
-/

@[expose] public section

open Filter Topology Asymptotics

namespace MagneticKernel

open scoped NNReal Matrix.Norms.L2Operator

section AnalyticJet

variable {ι : Type*} [Fintype ι] {n : Type*} [Fintype n] [DecidableEq n]

/-- **A family with analytic entries on a fixed finite support has a twisted jet**: if the
kernels `h(s)` vanish off a finite set `F` for every `s` and every entry `s ↦ h(s)(v)_{ij}`,
`v ∈ F`, is real analytic at `0`, there is `s₀ > 0` such that for every rate `ε` the rescaled
family `σ ↦ h(s₀ σ)` has the twisted jet `J = (h(0), s₀ h′(0), (s₀² / 2) h″(0))` (entrywise
derivatives at `0`) with some remainder constant `B`:
`∑_v e^{ε |v|₁} ‖h(s₀ σ)(v) - J.eval σ (v)‖ ≤ B |σ|³` for `|σ| ≤ 1`
(`AnalyticAt.exists_norm_sub_taylor_two_le_cube` entrywise, `Matrix.l2_opNorm_le_card_mul`). The
radius `s₀` is that of the Taylor bounds; it does not depend on `ε`. -/
theorem exists_hasTwistedJet_of_analyticAt {h : ℝ → (ι → ℤ) → Matrix n n ℂ}
    {F : Finset (ι → ℤ)} (hF : ∀ s, ∀ v ∉ F, h s v = 0)
    (ha : ∀ v ∈ F, ∀ i j, AnalyticAt ℝ (fun s ↦ h s v i j) 0) :
    ∃ s₀ > 0, ∀ ε : ℝ≥0, ∃ B, HasTwistedJet ε (fun σ ↦ h (s₀ * σ))
      ⟨h 0, fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
        fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) *
          iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩ B := by
  have hT : ∀ q : F × n × n, ∃ C, 0 ≤ C ∧ ∀ᶠ s in 𝓝 (0 : ℝ),
      ‖h s q.1 q.2.1 q.2.2 - h 0 q.1 q.2.1 q.2.2 - s • deriv (fun t ↦ h t q.1 q.2.1 q.2.2) 0 -
        (s ^ 2 / 2) • iteratedDeriv 2 (fun t ↦ h t q.1 q.2.1 q.2.2) 0‖ ≤ C * |s| ^ 3 := by
    intro q
    obtain ⟨C, r, hC, hr, H⟩ := (ha q.1 q.1.2 q.2.1 q.2.2).exists_norm_sub_taylor_two_le_cube
    refine ⟨C, hC, Metric.eventually_nhds_iff.2 ⟨r, hr, fun s hs ↦ H s ?_⟩⟩
    rwa [dist_zero_right, Real.norm_eq_abs] at hs
  choose C hC0 hC using hT
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hC)
  have hz : ∀ v ∉ F, ∀ i j, (fun s ↦ h s v i j) = fun _ ↦ 0 := fun v hv i j ↦
    funext fun s ↦ by rw [hF s v hv, Matrix.zero_apply]
  set s₀ : ℝ := δ / 2 with hs₀
  have hs₀0 : 0 < s₀ := half_pos hδ
  set J : TJet ι n := ⟨h 0, fun v ↦ Matrix.of fun i j ↦ (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0,
    fun v ↦ Matrix.of fun i j ↦ ((s₀ ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fun s ↦ h s v i j) 0⟩
  have hJ0 : ∀ v, J.k₀ v = h 0 v := fun _ ↦ rfl
  have hJ1 : ∀ v i j, J.k₁ v i j = (s₀ : ℂ) * deriv (fun s ↦ h s v i j) 0 := fun _ _ _ ↦ rfl
  have hJ2 : ∀ v i j, J.k₂ v i j =
      ((s₀ ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 2 (fun s ↦ h s v i j) 0 := fun _ _ _ ↦ rfl
  have hentry : ∀ σ v i j, (h (s₀ * σ) - J.eval σ) v i j = h (s₀ * σ) v i j - h 0 v i j -
      (s₀ * σ) • deriv (fun t ↦ h t v i j) 0 -
        ((s₀ * σ) ^ 2 / 2) • iteratedDeriv 2 (fun t ↦ h t v i j) 0 := by
    intro σ v i j
    simp only [TJet.eval, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hJ0, hJ1, hJ2, Complex.real_smul]
    push_cast
    ring
  have hoff : ∀ σ, ∀ v ∉ F, (h (s₀ * σ) - J.eval σ) v = 0 := fun σ v hv ↦
    Matrix.ext fun i j ↦ by
      rw [hentry]
      simp [hz v hv i j, hF (s₀ * σ) v hv, hF 0 v hv]
  have hoff1 : ∀ v ∉ F, J.k₁ v = 0 := fun v hv ↦ Matrix.ext fun i j ↦ by
    rw [hJ1, hz v hv i j]
    simp
  have hoff2 : ∀ v ∉ F, J.k₂ v = 0 := fun v hv ↦ Matrix.ext fun i j ↦ by
    rw [hJ2, hz v hv i j]
    simp
  refine ⟨s₀, hs₀0, fun ε ↦ ⟨(∑ v ∈ F, SubmulWeight.expPoly ε 0 v) *
    (Fintype.card n * ((∑ q, C q) * s₀ ^ 3)), ?_⟩⟩
  change HasTwistedJet ε (fun σ ↦ h (s₀ * σ)) J _
  refine ⟨⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩, fun σ _ ↦ ?_, fun σ hσ ↦ ?_⟩
  · exact summable_of_ne_finset_zero (s := F) fun v hv ↦ by
      rw [hJ0, hF 0 v hv, norm_zero, mul_zero]
  · exact summable_of_ne_finset_zero (s := F) fun v hv ↦ by
      rw [hoff1 v hv, norm_zero, mul_zero]
  · exact summable_of_ne_finset_zero (s := F) fun v hv ↦ by
      rw [hoff2 v hv, norm_zero, mul_zero]
  · exact summable_of_ne_finset_zero (s := F) fun v hv ↦ by
      rw [hF _ v hv, norm_zero, mul_zero]
  · show momentNorm ε 0 (h (s₀ * σ) - J.eval σ) ≤ _
    have hσ' : |s₀ * σ| < δ := by
      calc |s₀ * σ| = s₀ * |σ| := by rw [abs_mul, abs_of_pos hs₀0]
        _ ≤ s₀ * 1 := mul_le_mul_of_nonneg_left hσ hs₀0.le
        _ < δ := by rw [mul_one, hs₀]; linarith
    have hbd := hball (by rwa [dist_zero_right, Real.norm_eq_abs] : dist (s₀ * σ) 0 < δ)
    have key : ∀ v ∈ F, ‖(h (s₀ * σ) - J.eval σ) v‖ ≤
        Fintype.card n * ((∑ q, C q) * |s₀ * σ| ^ 3) := fun v hv ↦
      Matrix.l2_opNorm_le_card_mul
        (mul_nonneg (Finset.sum_nonneg fun q _ ↦ hC0 q) (by positivity)) fun i j ↦ by
          rw [hentry]
          exact (hbd (⟨v, hv⟩, i, j)).trans (mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (fun q _ ↦ hC0 q) (Finset.mem_univ _)) (by positivity))
    rw [momentNorm, tsum_eq_sum (s := F) fun v hv ↦ by rw [hoff σ v hv, norm_zero, mul_zero]]
    calc ∑ v ∈ F, SubmulWeight.expPoly ε 0 v * ‖(h (s₀ * σ) - J.eval σ) v‖
        ≤ ∑ v ∈ F, SubmulWeight.expPoly ε 0 v *
            (Fintype.card n * ((∑ q, C q) * |s₀ * σ| ^ 3)) :=
          Finset.sum_le_sum fun v hv ↦
            mul_le_mul_of_nonneg_left (key v hv) ((SubmulWeight.expPoly ε 0).nonneg v)
      _ = (∑ v ∈ F, SubmulWeight.expPoly ε 0 v) *
            (Fintype.card n * ((∑ q, C q) * s₀ ^ 3)) * |σ| ^ 3 := by
          rw [← Finset.sum_mul, abs_mul, abs_of_pos hs₀0, mul_pow]
          ring

end AnalyticJet

end MagneticKernel

/-- info:
'MagneticKernel.exists_hasTwistedJet_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_hasTwistedJet_of_analyticAt
