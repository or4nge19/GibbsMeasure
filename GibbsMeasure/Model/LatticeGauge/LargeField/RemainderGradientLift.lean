/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalChartCurved
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.FunctionalGradient

/-!
# The gradient of the functional (80) for any lift

T. Bałaban, CMP 102 (1985), 277, Proposition 4, (85)–(98), pp. 291–293. The estimate
`V′(A′) = O(‖A′‖²) ℓ⁻³` of the functional `V` of (80), stated for ANY lift `H` of the data on the
retained rows with averages `w` for every datum `w`, a bound and a decaying kernel, and any
symmetric form `P` in the place of `Δ_π` which pairs with the lift as in (88), (89). The lifts of
`H_π` for all self-adjoint elements and the completed lift of a colour subspace are of this kind.
Every `L ≥ 2`; the constants depend on `d`, `L`, the algebra, the trace, and the constants of the
lift and of the form.

* `exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_of_lift`: the term (90);
* `exists_norm_fderiv_remainderFunctional_le_sq_of_lift`: (98), with (48) and (55).
-/

@[expose] public section

open Finset Metric
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-- **The term (90) of CMP 102 for any lift, in the norm (43)** (T. Bałaban, CMP 102 (1985), 277,
(90)–(96), pp. 291–292): for `B, δ₀ > 0` there are constants bound before the volume, the depth, the
domain sequence, the background and the lift, such that for every lift `H` with averages `w` for
every datum `w`, `‖H‖ ≤ B` and the kernel bound `B e^{-δ₀ D} m_p⁻¹`, its map `D` (49) and
`χ = A′ - H D(A′)`,
`‖(𝒜′(χ) - 𝒜′(0) - 𝒜″(0) χ)(δ_l u - H D′(A′) δ_l u)‖ ≤ K ‖τ‖ ‖A′‖² ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_of_lift [Nonempty ι]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) {B δ₀ : ℝ} (hB : 0 < B)
    (hδ₀ : 0 < δ₀) :
    ∃ K₉ r₉ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ K₉ ∧ 0 < r₉ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε : ℝ), 0 ≤ ε → ε ≤ αs →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          ε / layerScale L K Ω p.site ^ 2) →
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      ∀ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
      ∀ A' ∈ ball (0 : ScaledSup S) r₉,
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)
              (ScaledSup.toFun (A' - H (Dl A'))) -
            fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 -
            fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W)) 0
              (ScaledSup.toFun (A' - H (Dl A'))))
          (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) -
            ScaledSup.toFun (H (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
          K₉ * ‖τ‖ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨αc, hαc, C₂, hC₂, c₄, hc₄, Cc, hCc, ρT, hρT, ρc, hρc, M, hM, νc, ϱc, HC⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_of_layer (ι := ι) (A := A) hL
  obtain ⟨rc, hrc, hc1, hc2, -⟩ := exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι)
    (L := L) (δ := δ₀ / 2) hC₂ hc₄ hCc hρT hρc hM hB (g := δ₀ / 4) (by positivity)
  obtain ⟨α₀, hα₀, C, hC, ν₁, ϱ₁, R90⟩ :=
    exists_norm_apply_sub_toFun_fderiv_linearizingMap_le_of_dual (ι := ι) (A := A) hL
  have hC0 : 0 ≤ C := hC
  have hC₂0 : 0 ≤ C₂ := hC₂
  obtain ⟨a₉, ha₉, HA⟩ := R90 B hB (δ₀ / 2) (δ₀ / 4) (by positivity) (by positivity)
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := δ₀ / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = min a₉ rc := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := hρ ▸ lt_min ha₉ hrc
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = 1 + B * (4 * C₂ * ρ) := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by
    rw [hc₁]
    positivity
  obtain ⟨εm, hεm⟩ : ∃ εm : ℝ, εm = min αc α₀ := ⟨_, rfl⟩
  have hεm0 : 0 < εm := hεm ▸ lt_min hαc hα₀
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
      (8 * (22 + 32 * εm) + 16 * εm + 64 / 3 * (c₁ * ρ) * Real.exp (4 * L * (c₁ * ρ))) *
      c₁ ^ 2 := ⟨_, rfl⟩
  have hK'0 : 0 ≤ K' := by
    have h1 : 0 ≤ c₁ * ρ := mul_nonneg hc₁0 hρ0.le
    rw [hK']
    positivity
  obtain ⟨cR, hcR⟩ : ∃ cR : ℝ, cR = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4)))) *
      (4 * L * C * Real.exp (δ₀ / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
        Fintype.card ι))) *
      (B * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        layerSumConst (Fintype.card ι) L (δ₀ / 2)) := ⟨_, rfl⟩
  have hcR0 : 0 ≤ cR := by
    have h1 := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4)
    have h2 := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2)
    rw [hcR]
    positivity
  refine ⟨(1 + cR * ρ) * K', ρ, εm,
    max (max ϱc ϱ₁) (max (4 * L) (max ϱ₂
      (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀))),
    max νc ν₁, mul_nonneg (by nlinarith [mul_nonneg hcR0 hρ0.le]) hK'0, hρ0, hεm0,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W ε hε0 hεs hW ↦ ?_⟩
  intro S H hH hHn hker Φ Dl τ' hτ' hτs' A' hA' l u
  simp only [max_le_iff] at hN hϱ
  obtain ⟨⟨hϱc, hϱ1⟩, hϱL, hϱ2, hρ1⟩ := hϱ
  have hεc' : ε ≤ αc := hεs.trans (hεm ▸ min_le_left _ _)
  have hεα : ε ≤ α₀ := hεs.trans (hεm ▸ min_le_right _ _)
  have hA'n : ‖A'‖ < ρ := mem_ball_zero_iff.1 hA'
  have hA9 : ‖A'‖ < a₉ := hA'n.trans_le (hρ ▸ min_le_left _ _)
  have hAc : A' ∈ ball (0 : ScaledSup S) rc :=
    mem_ball_zero_iff.2 (hA'n.trans_le (hρ ▸ min_le_right _ _))
  have hSw : ∀ l', layerScale L K Ω l'.site ≤ S.weight l' := fun l' ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l'
  have hp := HC N K Mc hN.1 ϱ Ω hΩ hϱc W ε hε0 hεc' hW _ S hSw H B hH hHn hB rc hrc hc1 hc2
  have hDA : ‖Dl A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 := (hp.2.1 A' hAc).2.1
  have hrate := div_sub_one_le_rates_of_two_add_le hd hlog hδ₀ hρ1
  have h2 := H2 ϱ hϱ2
  have hu1 : 0 < ϱ - 1 := by linarith [h2.1]
  have hkey : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤ (ϱ - 1) * δ₀ := by
    have h1 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀ ≤ ϱ - 1 := by
      linarith
    exact (div_le_iff₀ hδ₀).1 h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hν1 : δ₀ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * Real.log L ≤ δ₀ / 2 * (ϱ - 1) := by
      linarith
    have h3 := (div_le_iff₀ hu1).2 h1
    rw [mul_div_assoc] at h3
    linarith
  have hν2 : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 2 / 2 * (ϱ - 1) := by
    linarith
  -- the size of `χ = A′ - H D(A′)` in the norm (43)
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = ‖A' - H (Dl A')‖ := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := hr ▸ norm_nonneg _
  have hrc' : r ≤ c₁ * ‖A'‖ := by
    have h1 : ‖H (Dl A')‖ ≤ B * (4 * C₂ * ‖A'‖ ^ 2) :=
      (H.le_opNorm _).trans (mul_le_mul hHn hDA (norm_nonneg _) hB.le)
    have h2 : ‖A'‖ ^ 2 ≤ ρ * ‖A'‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hA'n.le (norm_nonneg _)
    have h3 : B * (4 * C₂ * ‖A'‖ ^ 2) ≤ B * (4 * C₂ * ρ) * ‖A'‖ := by
      have h4 : 0 ≤ B * (4 * C₂) := mul_nonneg hB.le (by positivity)
      calc B * (4 * C₂ * ‖A'‖ ^ 2) = B * (4 * C₂) * ‖A'‖ ^ 2 := by ring
        _ ≤ B * (4 * C₂) * (ρ * ‖A'‖) := mul_le_mul_of_nonneg_left h2 h4
        _ = B * (4 * C₂ * ρ) * ‖A'‖ := by ring
    rw [hr, hc₁]
    calc ‖A' - H (Dl A')‖ ≤ ‖A'‖ + ‖H (Dl A')‖ := norm_sub_le _ _
      _ ≤ (1 + B * (4 * C₂ * ρ)) * ‖A'‖ := by linarith
  have hrρ : r ≤ c₁ * ρ := hrc'.trans (mul_le_mul_of_nonneg_left hA'n.le hc₁0)
  -- the dual bound at `χ`
  have hcoef : ‖τ'‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
      (8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 ≤
      K' * ‖τ'‖ * ‖A'‖ ^ 2 := by
    have hLr : 4 * (L : ℝ) * r ≤ 4 * L * (c₁ * ρ) :=
      mul_le_mul_of_nonneg_left hrρ (by positivity)
    have he : r * Real.exp (4 * L * r) ≤ c₁ * ρ * Real.exp (4 * L * (c₁ * ρ)) :=
      mul_le_mul hrρ (Real.exp_le_exp.2 hLr) (Real.exp_pos _).le (mul_nonneg hc₁0 hρ0.le)
    have hb1 : 8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r) ≤
        8 * (22 + 32 * εm) + 16 * εm + 64 / 3 * (c₁ * ρ) * Real.exp (4 * L * (c₁ * ρ)) := by
      linarith
    have hb0 : 0 ≤ 8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r) := by
      have := Real.exp_pos (4 * L * r)
      positivity
    have hb2 : r ^ 2 ≤ c₁ ^ 2 * ‖A'‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hr0 hrc' 2
    have hD0 : (0 : ℝ) ≤ ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 := by positivity
    have hτD : 0 ≤ ‖τ'‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) :=
      mul_nonneg (norm_nonneg _) hD0
    calc ‖τ'‖ * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4 *
          (8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 =
          ‖τ'‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) *
            (8 * (22 + 32 * ε) + 16 * ε + 64 / 3 * r * Real.exp (4 * L * r)) * r ^ 2 := by
          ring
      _ ≤ ‖τ'‖ * (((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 4) *
            (8 * (22 + 32 * εm) + 16 * εm + 64 / 3 * (c₁ * ρ) *
              Real.exp (4 * L * (c₁ * ρ))) * (c₁ ^ 2 * ‖A'‖ ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hb1 hτD) hb2 (sq_nonneg _)
            (mul_nonneg hτD (hb0.trans hb1))
      _ = K' * ‖τ'‖ * ‖A'‖ ^ 2 := by
          rw [hK']
          ring
  have hε₁ : 0 ≤ K' * ‖τ'‖ * ‖A'‖ ^ 2 :=
    mul_nonneg (mul_nonneg hK'0 (norm_nonneg _)) (sq_nonneg _)
  have hdual : ∀ h, ‖(fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)
        (ScaledSup.toFun (A' - H (Dl A'))) -
      fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W) 0 -
      fderiv ℂ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ' (fun _ ↦ 1) W)) 0
        (ScaledSup.toFun (A' - H (Dl A')))) h‖ ≤
      K' * ‖τ'‖ * ‖A'‖ ^ 2 * ∑ l', (layerScale L K Ω l'.site ^ 3)⁻¹ * ‖h l'‖ := fun h ↦ by
    rw [_root_.sub_apply, _root_.sub_apply]
    have hG := norm_fderiv_weightedWilsonActionC_sub_le_sum_of_covariantGradScaling hΩ hϱL W
      hε0 hW τ' hτ' hτs'
      (w := fun l' ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        K Ω l') (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
      (w' := fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))
        K Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      (fun l' ↦ layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l')
      (fun k ↦ pow_le_pow_left₀ (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le
        (layerScale_le_pow_linkLayer (NeZero.pos L) K Ω k.1) 2)
      (ScaledSup.toFun (A' - H (Dl A'))) (r := r) hr.symm.le h
    refine hG.trans (mul_le_mul_of_nonneg_right hcoef (Finset.sum_nonneg fun l' _ ↦ ?_))
    exact mul_nonneg (inv_nonneg.2 (pow_nonneg
      (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)) (norm_nonneg _)
  -- the term (90) through the reduction
  have hR := HA N K Mc hN.2 ϱ Ω hΩ hϱ1 W ε hε0 hεα hW
    (LatticeLink (ι → ZMod (towerSize L N K)) ι × ι) S hSw H hH hHn δ₀ hker hrate.1
    hrate.2.1 hrate.2.2 (δ₀ / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1
    (δ₀ / 2) (by positivity) hν1 hν2 A' hA9 _ _ hε₁ hdual l u
  have hR' := hR.trans_eq (c := (1 + cR * ‖A'‖) * (K' * ‖τ'‖ * ‖A'‖ ^ 2) *
    (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) (by rw [hcR])
  have hinv : 0 ≤ (layerScale L K Ω l.site ^ 3)⁻¹ :=
    inv_nonneg.2 (pow_nonneg (layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _).le 3)
  have h1 : 1 + cR * ‖A'‖ ≤ 1 + cR * ρ := by
    have := mul_le_mul_of_nonneg_left hA'n.le hcR0
    linarith
  refine hR'.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h1 hε₁) hinv) (norm_nonneg u)).trans_eq ?_)
  ring

/-- **Proposition 4 of CMP 102 for any lift, in the norm (43)** (T. Bałaban, CMP 102 (1985), 277,
(97)–(98), p. 292, with (48), (55), p. 286): let `τ` be tracial and real, `B, δ₀ > 0` and `C₈ ≥ 0`.
There are `a₃, α_* > 0`, `C₄ ≥ 0`, `ϱ_*`, `ν_*`, all bound before the volume, the depth, the domain
sequence, the background, the lift and the form, with the following property at every background of
the class of (14), p. 280, `α ≤ α_*`. Let `H` be a lift with averages `w` for every datum `w`,
`‖H‖ ≤ B` and the kernel bound `B e^{-δ₀ D} m_p⁻¹`, and `D` its map (49). For `‖A′‖ < a₃`,
`Φ(A′ - H D(A′)) = Φ′(0) A′` and `‖D(A′)‖ ≤ C₄ ‖A′‖²`, and `D` is analytic there. Let `P` be a
symmetric form with `|P(A″)(H δ_p u)| ≤ C₈ ‖A″‖ m_p^{d-4} ‖u‖` and
`|P(H w)(δ_l u)| ≤ C₈ ‖w‖ ℓ(l)⁻³ ‖u‖`. The functional `V` of (80) at `P` is analytic for `‖A′‖ < a₃`
and `‖V′(A′) δ_l u‖ ≤ C₄ ‖A′‖² ℓ(l)⁻³ ‖u‖`. -/
theorem exists_norm_fderiv_remainderFunctional_le_sq_of_lift [Nonempty ι] [Nontrivial A]
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) (τ : A →L[ℂ] ℂ)
    (hτ : ∀ u v, τ (u * v) = τ (v * u)) (hτs : ∀ u, τ (star u) = star (τ u)) {B δ₀ C₈ : ℝ}
    (hB : 0 < B) (hδ₀ : 0 < δ₀) (hC₈ : 0 ≤ C₈) :
    ∃ a₃ αs C₄ ϱs : ℝ, ∃ νs : ℕ, 0 < a₃ ∧ 0 < αs ∧ 0 ≤ C₄ ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → ϱs ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
      let S := covariantGradScaling (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) W
        (fun l ↦ (L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) K Ω
          d.1) ^ 2) (fun _ ↦ sq_nonneg _)
      ∀ H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (c : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) c.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) c.1 : A) = w j c) →
      ‖H‖ ≤ B →
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j c ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩) l‖ ≤
          B * Real.exp (-(δ₀ * layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (layerCorner L K Ω l.site)
            (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let Dl := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      AnalyticOnNhd ℂ Dl (ball 0 a₃) ∧
      (∀ A' ∈ ball (0 : ScaledSup S) a₃, Φ (A' - H (Dl A')) = fderiv ℂ Φ 0 A' ∧
        ‖Dl A'‖ ≤ C₄ * ‖A'‖ ^ 2) ∧
      ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ, (∀ x y, P x y = P y x) →
        (∀ (A'' : ScaledSup S) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
          ‖P (ScaledSup.toFun A'') (ScaledSup.toFun (H fun j c ↦
              (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
            C₈ * ‖A''‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖) →
        (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
            (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖P (ScaledSup.toFun (H w)) (Pi.single l u)‖ ≤
            C₈ * ‖w‖ * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) →
        let Act := weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W
        let T : ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :=
          ScaledSup.equiv S
        let V : ScaledSup S → ℂ := fun B ↦ Act 0 + fderiv ℂ Act 0 (T (B - H (Dl B))) +
          (1 / 2 : ℂ) * P (T (B - H (Dl B))) (T (B - H (Dl B))) +
          (Act (T (B - H (Dl B))) - Act 0 - fderiv ℂ Act 0 (T (B - H (Dl B))) -
            (1 / 2 : ℂ) * fderiv ℂ (fderiv ℂ Act) 0 (T (B - H (Dl B))) (T (B - H (Dl B)))) -
          Act 0 - fderiv ℂ Act 0 (T B) -
          (1 / 2 : ℂ) * (P (T B) (T B) - fderiv ℂ Act 0 (T (H (fderiv ℂ (fderiv ℂ Φ) 0 B B))))
        AnalyticOnNhd ℂ V (ball 0 a₃) ∧
        ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ V A' (ScaledSup.ofFun S (Pi.single l u))‖ ≤
            C₄ * ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hL1 : 1 ≤ L := by omega
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL1)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  obtain ⟨αc, hαc, C₂, hC₂, c₄, hc₄, Cc, hCc, ρT, hρT, ρc, hρc, M, hM, νc, ϱc, HC⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_of_layer (ι := ι) (A := A) hL
  obtain ⟨rc, hrc, hc1, hc2, -⟩ := exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι)
    (L := L) (δ := δ₀ / 2) hC₂ hc₄ hCc hρT hρc hM hB (g := δ₀ / 4) (by positivity)
  obtain ⟨α₆, hα₆, C₆, hC₆, ν₆, ϱ₆, R86⟩ :=
    exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq (ι := ι)
      (A := A) hL
  obtain ⟨α₇, hα₇, C₇, hC₇, C₇', hC₇', ν₇, ϱ₇, R9⟩ :=
    exists_norm_bilinear_linearizingMap_fderiv_le_sq_of_family (ι := ι) (A := A) hL
  obtain ⟨α₈, hα₈, C₈', hC₈', ν₈, ϱ₈, R8⟩ :=
    exists_norm_bilinear_toFun_fderiv_linearizingMap_le_sq_of_family (ι := ι) (A := A) hL
  obtain ⟨K₉, r₉, α₉, ϱ₉, ν₉, hK₉, hr₉, hα₉, H90⟩ :=
    exists_norm_remainder_apply_fderiv_linearizingMap_le_sq_of_lift (ι := ι) (A := A) hL hB hδ₀
  obtain ⟨rV, αV, ϱV, νV, hrV, hαV, HV⟩ :=
    exists_isCriticalConfiguration_re_iff_of_norm_le.{_, _, _, 0, 0} (ι := ι) (A := A) hL B
  obtain ⟨αΦ, hαΦ, ρΦ, hρΦ, _M, _hM, νΦ, HΦ⟩ :=
    exists_analyticOnNhd_structureNewCoordC_retainedBonds_of_layer (ι := ι) (A := A) hL
  obtain ⟨a₆, ha₆, HA6⟩ := R86 B hB (δ₀ / 2) (δ₀ / 4) (by positivity) (by positivity)
  obtain ⟨a₇, ha₇, HA7⟩ := R9 B hB (δ₀ / 2) (δ₀ / 4) (by positivity) (by positivity)
  obtain ⟨a₈, ha₈, HA8⟩ := R8 B hB (δ₀ / 2) (δ₀ / 4) (by positivity) (by positivity)
  obtain ⟨ϱ₂, H2⟩ := norm_sum_clm_fderiv_single_rate_witness (ι := ι) (A := A) (L := L)
    (δ := δ₀ / 2) (by positivity) ((Fintype.card ι : ℤ) - 4)
  have hC₂0 : 0 ≤ C₂ := hC₂
  have hC₆0 : 0 ≤ C₆ := hC₆
  have hC₇0 : 0 ≤ C₇ := hC₇
  have hC₇'0 : 0 ≤ C₇' := hC₇'
  have hC₈'0 : 0 ≤ C₈' := hC₈'
  have hs1 := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4)
  have hs2 := layerSumConst_nonneg (Fintype.card ι) L (δ₀ / 2)
  -- the constants of the five terms
  obtain ⟨S₀, hS₀⟩ : ∃ S₀ : ℝ, S₀ = (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
      (L * (2 * Fintype.card ι * (L * (1 + 2 / (δ₀ / 2 / 2 / 2)) *
        layerSumConst (Fintype.card ι) L (δ₀ / 2 / 2 / 2 / 4)))) := ⟨_, rfl⟩
  have hS₀0 : 0 ≤ S₀ := by rw [hS₀]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = Real.exp (δ₀ / 2 * (2 * ((Fintype.card ι : ℝ) + 1) * L +
      Fintype.card ι)) := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨J₀, hJ₀⟩ : ∃ J₀ : ℝ, J₀ = B * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
      layerSumConst (Fintype.card ι) L (δ₀ / 2) := ⟨_, rfl⟩
  have hJ₀0 : 0 ≤ J₀ := by rw [hJ₀]; positivity
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℝ, k₁ = S₀ * (8 * L * C₆ * E) * (‖τ‖ * J₀) / a₆ := ⟨_, rfl⟩
  obtain ⟨k₂, hk₂⟩ : ∃ k₂ : ℝ, k₂ = S₀ * (4 * L * C₈' * E) * C₈ := ⟨_, rfl⟩
  obtain ⟨k₃, hk₃⟩ : ∃ k₃ : ℝ, k₃ = C₈ * (4 * C₂) := ⟨_, rfl⟩
  obtain ⟨k₄, hk₄⟩ : ∃ k₄ : ℝ, k₄ = S₀ * (4 * L * C₇ * E) * (C₈ * B * (4 * C₇' * a₇)) :=
    ⟨_, rfl⟩
  have hk₁0 : 0 ≤ k₁ := by rw [hk₁]; positivity
  have hk₂0 : 0 ≤ k₂ := by rw [hk₂]; positivity
  have hk₃0 : 0 ≤ k₃ := by rw [hk₃]; positivity
  have hk₄0 : 0 ≤ k₄ := by rw [hk₄]; positivity
  have hk₅0 : 0 ≤ K₉ * ‖τ‖ := mul_nonneg hK₉ (norm_nonneg τ)
  refine ⟨min (min (min rc rV) (min a₆ a₇)) (min (min a₈ r₉) ρΦ),
    min (min (min αc α₆) (min α₇ α₈)) (min (min α₉ αV) (min αΦ 1)),
    4 * C₂ + (k₁ + k₂ + k₃ + k₄ + K₉ * ‖τ‖),
    max (max (max ϱc ϱ₆) (max ϱ₇ ϱ₈)) (max (max ϱ₉ ϱV) (max (2 * ((Fintype.card ι : ℝ) + 1) * L)
      (max ϱ₂ (2 + 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀)))),
    max (max (max νc ν₆) (max ν₇ ν₈)) (max (max ν₉ νV) νΦ),
    lt_min (lt_min (lt_min hrc hrV) (lt_min ha₆ ha₇)) (lt_min (lt_min ha₈ hr₉) hρΦ),
    lt_min (lt_min (lt_min hαc hα₆) (lt_min hα₇ hα₈)) (lt_min (lt_min hα₉ hαV)
      (lt_min hαΦ one_pos)), by positivity,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαs hW ↦ ?_⟩
  intro S H hH hHn hker Φ Dl
  simp only [max_le_iff] at hN hϱ
  simp only [le_min_iff] at hαs
  obtain ⟨⟨⟨hNc, hN6⟩, hN7, hN8⟩, ⟨hN9, hNV⟩, hNΦ⟩ := hN
  obtain ⟨⟨⟨hϱc, hϱ6⟩, hϱ7, hϱ8⟩, ⟨hϱ9, hϱV⟩, hϱΦ, hϱ2, hρ1⟩ := hϱ
  obtain ⟨⟨⟨hαc', hα6⟩, hα7, hα8⟩, ⟨hα9, hαV'⟩, hαΦ', hα1⟩ := hαs
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet
      (ε := fun _ ↦ α) (εl := fun _ ↦ α) (c := α) NeZero.one_le hα (fun _ _ ↦ le_rfl) hW
  have hSw : ∀ l', layerScale L K Ω l'.site ≤ S.weight l' := fun l' ↦
    layerScale_le_pow_linkLayer (NeZero.pos L) K Ω l'
  have hp := HC N K Mc hNc ϱ Ω hΩ hϱc W α hα hαc' hWp _ S hSw H B hH hHn hB rc hrc hc1 hc2
  have hsum0 : 0 ≤ k₁ + k₂ + k₃ + k₄ + K₉ * ‖τ‖ := by positivity
  refine ⟨hp.1.mono (ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))), fun A' hA' ↦ ?_, fun P hPs hfam hcol ↦ ?_⟩
  · have hA := mem_ball_zero_iff.1 hA'
    simp only [lt_min_iff] at hA
    have h1 := hp.2.1 A' (mem_ball_zero_iff.2 hA.1.1.1)
    exact ⟨h1.1, h1.2.1.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))⟩
  intro Act T V
  have hVan := (HV N K Mc hNV ϱ Ω hΩ hϱV W α hα hαV' hWp S hSw H hHn τ P).2.1
  refine ⟨hVan.mono (ball_subset_ball ((min_le_left _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))), fun A' hA' l u ↦ ?_⟩
  simp only [lt_min_iff] at hA'
  obtain ⟨⟨⟨hAc, -⟩, hA6, hA7⟩, ⟨hA8, hA9⟩, -⟩ := hA'
  have hDd : DifferentiableAt ℂ Dl A' := (hp.1 A' (mem_ball_zero_iff.2 hAc)).differentiableAt
  have hDA : ‖Dl A'‖ ≤ 4 * C₂ * ‖A'‖ ^ 2 := (hp.2.1 A' (mem_ball_zero_iff.2 hAc)).2.1
  have hΦan := (HΦ N K Mc hNΦ ϱ Ω hΩ hϱΦ W α hα hαΦ' hWp _ S hSw).1
  have hsymΦ : IsSymmSndFDerivAt ℂ Φ 0 :=
    ((hΦan 0 (mem_ball_self hρΦ)).contDiffAt (n := ⊤)).isSymmSndFDerivAt_of_omega
  -- the rates
  have hrate := div_sub_one_le_rates_of_two_add_le hd hlog hδ₀ hρ1
  have h2 := H2 ϱ hϱ2
  have hu1 : 0 < ϱ - 1 := by linarith [h2.1]
  have hkey : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L ≤ (ϱ - 1) * δ₀ := by
    have h1 : 128 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ₀ ≤ ϱ - 1 := by
      linarith
    exact (div_le_iff₀ hδ₀).1 h1
  have hdl : 0 ≤ (Fintype.card ι : ℝ) * Real.log L := mul_nonneg hd hlog
  have hν1 : δ₀ / 2 + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ := by
    have h1 : ((Fintype.card ι : ℝ) + 3) * Real.log L ≤ δ₀ / 2 * (ϱ - 1) := by
      linarith
    have h3 := (div_le_iff₀ hu1).2 h1
    rw [mul_div_assoc] at h3
    linarith
  have hν2 : 2 * Fintype.card ι * Real.log L ≤ δ₀ / 2 / 2 * (ϱ - 1) := by
    linarith
  have hℓ := layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = ‖A'‖ ^ 2 * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := by rw [hm]; positivity
  -- the five terms
  have t86 : ‖fderiv ℂ Act 0 (T (H (fderiv ℂ (fun y ↦ Dl y - (1 / 2 : ℂ) •
      fderiv ℂ (fderiv ℂ Φ) 0 y y) A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤ k₁ * m := by
    refine (HA6 N K Mc hN6 ϱ Ω hΩ hϱ6 τ hτ W (fun _ ↦ α) (fun _ ↦ α) α α hα hα6 hα
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hW _ S hSw H hH hHn δ₀ hker hrate.1 hrate.2.1 hrate.2.2
      (δ₀ / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1 (δ₀ / 2) (by positivity) hν1 hν2 A'
      hA6 l u).trans ?_
    rw [← hS₀, ← hE]
    calc _ = S₀ * (8 * L * C₆ * E) * (‖τ‖ * α * J₀) / a₆ * m := by rw [hJ₀, hm]; ring
      _ ≤ S₀ * (8 * L * C₆ * E) * (‖τ‖ * 1 * J₀) / a₆ * m := by gcongr
      _ = k₁ * m := by rw [hk₁, mul_one]
  have t88 : ‖P (T A') (T (H (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤ k₂ * m := by
    refine (HA8 N K Mc hN8 ϱ Ω hΩ hϱ8 W α hα hα8 hWp _ S hSw H hH hHn δ₀ hker hrate.1 hrate.2.1
      hrate.2.2 (δ₀ / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1 P C₈ hC₈ hfam A' hA8 l
      u).trans_eq ?_
    rw [← hS₀, ← hE, hk₂, hm]
    ring
  have t88' : ‖P (T (H (Dl A'))) (T (ScaledSup.ofFun S (Pi.single l u)))‖ ≤ k₃ * m := by
    refine (hcol (Dl A') l u).trans ?_
    calc C₈ * ‖Dl A'‖ * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ≤
          C₈ * (4 * C₂ * ‖A'‖ ^ 2) * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by gcongr
      _ = k₃ * m := by rw [hk₃, hm]; ring
  have t89 : ‖P (T (H (Dl A'))) (T (H (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
      k₄ * m := by
    refine (HA7 N K Mc hN7 ϱ Ω hΩ hϱ7 W α hα hα7 hWp _ S hSw H hH hHn δ₀ hker hrate.1 hrate.2.1
      hrate.2.2 (δ₀ / 2 / 2) (by positivity) h2.2.1 h2.2.2.1 h2.2.2.2.1 P (C₈ * B) (by positivity)
      (fun w p u ↦ (hfam (H w) p u).trans ?_) A' hA7 l u).trans_eq ?_
    · have h3 : ‖H w‖ ≤ B * ‖w‖ := (H.le_opNorm w).trans
        (mul_le_mul_of_nonneg_right hHn (norm_nonneg w))
      have h4 : 0 ≤ ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by positivity
      calc C₈ * ‖H w‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖ ≤
            C₈ * (B * ‖w‖) * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖ := by
            gcongr
        _ = _ := by ring
    · rw [← hS₀, ← hE, hk₄, hm]
      ring
  have t90 : ‖(fderiv ℂ Act (T (A' - H (Dl A'))) - fderiv ℂ Act 0 -
      fderiv ℂ (fderiv ℂ Act) 0 (T (A' - H (Dl A'))))
        (T (ScaledSup.ofFun S (Pi.single l u) -
          H (fderiv ℂ Dl A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤ K₉ * ‖τ‖ * m := by
    refine (H90 N K Mc hN9 ϱ Ω hΩ hϱ9 W α hα hα9 hWp H hH hHn hker τ hτ hτs A'
      (mem_ball_zero_iff.2 hA9) l u).trans_eq ?_
    rw [hm]
    ring
  have hV := norm_fderiv_weightedWilsonActionC_remainderFunctional_le (Pi.single · 1) τ
    (fun _ ↦ 1) W T H (fderiv ℂ (fderiv ℂ Φ) 0) (fun x y ↦ hsymΦ x y) P hPs hDd
    (ScaledSup.ofFun S (Pi.single l u)) t86 t88 t88' t89 t90
  refine hV.trans ?_
  calc k₁ * m + k₂ * m + k₃ * m + k₄ * m + K₉ * ‖τ‖ * m =
        (k₁ + k₂ + k₃ + k₄ + K₉ * ‖τ‖) * m := by ring
    _ ≤ (4 * C₂ + (k₁ + k₂ + k₃ + k₄ + K₉ * ‖τ‖)) * m :=
        mul_le_mul_of_nonneg_right (by linarith) hm0
    _ = _ := by rw [hm]; ring

end LatticeGauge.Multiscale
