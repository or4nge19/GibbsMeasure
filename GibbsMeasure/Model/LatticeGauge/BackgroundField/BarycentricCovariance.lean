/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.BarycentricConstraint
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Covariance

/-!
# Gauge covariance of the analytic block average (0.12)

T. Bałaban, CMP 109 (1987), (0.10)–(0.12) and gauge covariance (CMP 102, (181)): near the flat
field, for block-constant fine frames `ṽ = exp (i ω (block x))` of coarse generators `ω` near `0`,
the constraint (0.12) of the gauge transformed field is the coarse gauge chart of the constraint,
`barycentricCoarseLogC r (gaugeChart ω Z) = coarseGaugeChart ω (barycentricCoarseLogC r Z)`, for
every small radius, on every torus (`eventually_barycentricCoarseLogC_gaugeChart_uniform`); the
(0.12) analogue of `eventually_coarseLogC_gaugeChart`, the input `hGω` of the Ward identity
(`IsSpecialUnitaryBackgroundFieldChart.sum_polarization_gaugeChartDeriv_eq_zero`).

The contours of (0.12) from the centre `y` of the block `z` end in the block `z`
(`torusBlockIndex_torusBlockCenter_add_sum`), so their transports under `ṽ` are conjugated by
`v z` and the averaged contour variable is `v z 𝐔 (v z)⁻¹` (one neighbourhood for every unit of
bounded `‖v‖ ‖v⁻¹‖`, `eventually_contourBarycenterC_fieldConj_uniform`); the loops are conjugated
by `v z`, and the average is `v z M (v (z + e_μ))⁻¹`.
-/

@[expose] public section

open Complex Filter Topology NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

section Gauge

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **Gauge covariance of the constraint (0.12), uniformly in the volume**: for every small radius
`r`, on every torus `(ℤ/LN)^ι`, near `(ω, Z) = (0, 0)`,
`-i log M(exp (i Z)^ṽ) = -i log (exp (i ω) M(exp (i Z)) exp (-i ω))` on every coarse link, i.e.
`barycentricCoarseLogC r (gaugeChart ω Z) = coarseGaugeChart ω (barycentricCoarseLogC r Z)` (the
(0.12) analogue of `eventually_coarseLogC_gaugeChart`). -/
theorem eventually_barycentricCoarseLogC_gaugeChart_uniform :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N],
      ∀ᶠ p : ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A) in 𝓝 0,
        barycentricCoarseLogC L N r (gaugeChart L N p.1 p.2) =
          coarseGaugeChart p.1 (barycentricCoarseLogC L N r p.2) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  filter_upwards [(Filter.eventually_all_finset (blockOffsets L)).2 fun q _ ↦
      eventually_contourBarycenterC_fieldConj_uniform (A := A) (ι := ι) q ((‖(1 : A)‖ + 1) ^ 2),
    Filter.eventually_all.2 fun μ : ι ↦ (Filter.eventually_all_finset (blockOffsets L)).2
      fun q _ ↦ eventually_barycentricBlockLoopC_uniform (A := A) L μ q,
    Filter.eventually_all.2 fun μ : ι ↦ eventually_barycentricBlockAverageC_uniform (A := A) L μ]
    with r hC hl hav N _
  set P := ((ι → ZMod N) → A) × (LatticeLink (ι → ZMod (L * N)) ι → A)
  have hsnd : Tendsto (fun p : P ↦ p.2) (𝓝 0) (𝓝 0) := by
    simpa using continuous_snd.tendsto (0 : P)
  have hω (z : ι → ZMod N) : Tendsto (fun p : P ↦ I • p.1 z) (𝓝 0) (𝓝 0) := by
    have := (((continuous_apply z).comp continuous_fst).const_smul I).tendsto (0 : P)
    simpa [Function.comp_def, Pi.smul_def] using this
  have hexp (z : ι → ZMod N) : Tendsto (fun p : P ↦ exp (I • p.1 z)) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_exp_cstar (A := A)).continuousAt.tendsto.comp (hω z)
  have hexpn (z : ι → ZMod N) : Tendsto (fun p : P ↦ exp (-(I • p.1 z))) (𝓝 0) (𝓝 1) := by
    simpa [Function.comp_def] using
      (continuous_exp_cstar (A := A)).continuousAt.tendsto.comp (hω z).neg
  have hfr (ω : (ι → ZMod N) → A) (z' : ι → ZMod N) {n : ι → ℤ} (hn : n ∈ blockOffsets L) :
      blockFrames L N ω (torusBlockCenter L N z' +
        ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (L * N))) =
      blockFrames L N ω (torusBlockCenter L N z') := by
    simp only [blockFrames, torusBlockIndex_torusBlockCenter_add_sum z' hn,
      torusBlockIndex_torusBlockCenter]
  have hg (z : ι → ZMod N) : Tendsto (fun p : P ↦
      ((blockFrames L N p.1 (torusBlockCenter L N z) : Aˣ) : A)) (𝓝 0) (𝓝 1) := by
    simpa only [coe_blockFrames_torusBlockCenter] using hexp z
  have hginv (z : ι → ZMod N) : Tendsto (fun p : P ↦
      (((blockFrames L N p.1 (torusBlockCenter L N z))⁻¹ : Aˣ) : A)) (𝓝 0) (𝓝 1) := by
    simpa only [coe_blockFrames_inv_torusBlockCenter] using hexpn z
  have hb (z : ι → ZMod N) : ∀ᶠ p : P in 𝓝 0,
      ‖((blockFrames L N p.1 (torusBlockCenter L N z) : Aˣ) : A)‖ *
        ‖(((blockFrames L N p.1 (torusBlockCenter L N z))⁻¹ : Aˣ) : A)‖ ≤
          (‖(1 : A)‖ + 1) ^ 2 := by
    filter_upwards [(hg z).norm.eventually (gt_mem_nhds (lt_add_one ‖(1 : A)‖)),
      (hginv z).norm.eventually (gt_mem_nhds (lt_add_one ‖(1 : A)‖))] with p h₁ h₂
    rw [sq]
    exact mul_le_mul h₁.le h₂.le (norm_nonneg _) (by positivity)
  have hcon (p : P) (hE : expField (gaugeChart L N p.1 p.2) = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (blockFrames L N p.1) (expField p.2))
      (z : ι → ZMod N) {q : ι → ℤ} (hq : q ∈ blockOffsets L) :
      contourBarycenterC (Pi.single · 1) r (gaugeChart L N p.1 p.2) (torusBlockCenter L N z) q =
        contourBarycenterC (Pi.single · 1) r
          (fieldConj (blockFrames L N p.1 (torusBlockCenter L N z)) p.2)
          (torusBlockCenter L N z) q := by
    unfold contourBarycenterC
    congr 1
    funext Γ
    rw [hE, pathHolonomy_gaugeTransform, coe_pathHolonomy_expField_fieldConj, Units.val_mul,
      Units.val_mul, pathEnd_of_mem_contourFamily Γ.2]
    simp only [hfr p.1 z hq]
  have hc (c : LatticeLink (ι → ZMod N) ι) : ∀ᶠ p : P in 𝓝 0,
      barycentricCoarseLogC L N r (gaugeChart L N p.1 p.2) c =
        coarseGaugeChart p.1 (barycentricCoarseLogC L N r p.2) c := by
    obtain ⟨z, μ⟩ := c
    have hy' : torusBlockCenter L N z + L • (Pi.single μ 1 : ι → ZMod (L * N)) =
        torusBlockCenter L N (z + Pi.single μ 1) := (torusBlockCenter_add_single z μ).symm
    have hx (n : ι → ℤ) : torusBlockCenter L N z + ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
        L • (Pi.single μ 1 : ι → ZMod (L * N)) = torusBlockCenter L N (z + Pi.single μ 1) +
          ∑ ν, n ν • (Pi.single ν 1 : ι → ZMod (L * N)) := by
      rw [← hy']
      abel
    have hav' := hav μ (ι → ZMod (L * N)) (Pi.single · 1)
    have hM : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦
        barycentricBlockAverageC (Pi.single · 1) r L Z (torusBlockCenter L N z) μ) (𝓝 0)
          (𝓝 1) := by
      simpa [(hav' _).1] using (hav' (torusBlockCenter L N z)).2.1.continuousAt.tendsto
    have hloop (q : ι → ℤ) (hq : q ∈ blockOffsets L) : Tendsto (fun p : P ↦
        barycentricBlockLoopC (Pi.single · 1) r L p.2 (torusBlockCenter L N z) μ q) (𝓝 0)
          (𝓝 1) := by
      have h := hl μ q hq (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N z)
      simpa [h.1, Function.comp_def] using h.2.1.continuousAt.tendsto.comp hsnd
    filter_upwards [eventually_expField_gaugeChart (A := A) (ι := ι) (L := L) (N := N),
      (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
        hsnd.eventually (hC q hq (ι → ZMod (L * N)) (Pi.single · 1) (torusBlockCenter L N z)),
      (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
        hsnd.eventually (hC q hq (ι → ZMod (L * N)) (Pi.single · 1)
          (torusBlockCenter L N (z + Pi.single μ 1))),
      hb z, hb (z + Pi.single μ 1),
      (Filter.eventually_all_finset (blockOffsets L)).2 fun q hq ↦
        eventually_localLog_units_conj_of_tendsto (𝕂 := ℂ)
          (u := fun p : P ↦ blockFrames L N p.1 (torusBlockCenter L N z)) (hg z) (hginv z)
          (hloop q hq),
      hsnd.eventually (hM.eventually (localLog_spec ℂ A).2.2.2.2)]
      with p hE h₁ h₂ hb₁ hb₂ hlog hexpM
    set g := blockFrames L N p.1 (torusBlockCenter L N z) with hg_def
    set g' := blockFrames L N p.1 (torusBlockCenter L N (z + Pi.single μ 1)) with hg'_def
    have hℓ (q : ι → ℤ) (hq : q ∈ blockOffsets L) :
        barycentricBlockLoopC (Pi.single · 1) r L (gaugeChart L N p.1 p.2)
            (torusBlockCenter L N z) μ q =
          (g : A) * barycentricBlockLoopC (Pi.single · 1) r L p.2 (torusBlockCenter L N z) μ q *
            ↑g⁻¹ := by
      obtain ⟨a, ha⟩ := (h₁ q hq g hb₁).2
      obtain ⟨b, hb⟩ := (h₂ q hq g' hb₂).2
      have hc₁ := (hcon p hE z hq).trans (h₁ q hq g hb₁).1
      have hc₂ := (hcon p hE (z + Pi.single μ 1) hq).trans (h₂ q hq g' hb₂).1
      simp only [barycentricBlockLoopC]
      rw [hy', hc₁, hc₂, hE, pathHolonomy_gaugeTransform, pathHolonomy_gaugeTransform,
        pathEnd_replicate, pathEnd_replicate, hx q, hy', hfr p.1 z hq,
        hfr p.1 (z + Pi.single μ 1) hq, ← ha, ← hb, ← hg_def, ← hg'_def]
      simp only [Ring.inverse_unit, ← Units.val_mul]
      exact congrArg Units.val (by group)
    have hS : ∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        localLog ℂ A (barycentricBlockLoopC (Pi.single · 1) r L (gaugeChart L N p.1 p.2)
          (torusBlockCenter L N z) μ q) =
        (g : A) * (∑ q ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (barycentricBlockLoopC (Pi.single · 1) r L p.2 (torusBlockCenter L N z) μ
            q)) * ↑g⁻¹ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      rw [hℓ q hq, hlog q hq, mul_smul_comm, smul_mul_assoc]
    have hMg : barycentricBlockAverageC (Pi.single · 1) r L (gaugeChart L N p.1 p.2)
        (torusBlockCenter L N z) μ =
        (g : A) * barycentricBlockAverageC (Pi.single · 1) r L p.2 (torusBlockCenter L N z) μ *
          ↑g'⁻¹ := by
      rw [barycentricBlockAverageC, barycentricBlockAverageC, hS, exp_units_conj, hE,
        pathHolonomy_gaugeTransform, pathEnd_replicate, hy', ← hg_def, ← hg'_def, Units.val_mul,
        Units.val_mul]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    change -(I • localLog ℂ A (barycentricBlockAverageC (Pi.single · 1) r L
        (gaugeChart L N p.1 p.2) (torusBlockCenter L N z) μ)) =
      linkChart (p.1 z) (barycentricCoarseLogC L N r p.2 ⟨z, μ⟩) (p.1 (z + Pi.single μ 1))
    rw [hMg, linkChart, conjExp, barycentricCoarseLogC]
    dsimp only
    rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, hexpM,
      ← coe_blockFrames_torusBlockCenter (L := L) p.1 z,
      ← coe_blockFrames_inv_torusBlockCenter (L := L) p.1 (z + Pi.single μ 1)]
  filter_upwards [Filter.eventually_all.2 hc] with p hp
  exact funext hp

end Gauge

end LatticeGauge
