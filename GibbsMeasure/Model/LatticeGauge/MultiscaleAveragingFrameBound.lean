/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameParametrix

/-!
# The remainder sums of the parametrix for a uniformly averaging frame family

The bounds on the sums of (3.95) of T. Bałaban, CMP 99 (1985), 389, p. 411–412
(`MultiscaleCornerParametrixBound.lean`, at the family `𝒟` of p. 408 with the corrected cutoffs
`coverCutoff` and the corrected localisation `Ω_n ∩ B_n`), restated for every uniformly averaging
frame family (`IsUniformAveragingFrame`); the carrier statements on `gaugeAverageKernel` are derived
at the (0.4) instance (`example`s against `type_of%`). The bounds are in the weight
`w_t(x, y) = ℓ(y)^{(d+4)/2} / ℓ(x)^{(d+4)/2} · e^{t ρ(x, y)}` on the corners.

* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le`: the
  separation sum `∑_□ |(1 - □̃) K h_□ C_□ h_□|` (majorant form) is at most `c e^{-r (M - 1) / L}`;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le`: **the
  separation sum of (3.95)** `∑_□ (1 - □̃) K h_□ C_□ h_□` is at most `c e^{-r (M - 1) / L}`;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le`: the
  commutator sum `∑_□ |res (⁅□̃ K'_□, h_□⁆ C_□ h_□) ext|` (majorant form) is at most `c L² / M`;
* `IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le`: **the commutator
  sum of (3.95)** `∑_□ res (⁅□̃ K'_□, h_□⁆ C_□ h_□) ext` is at most `c L² / M`;
* `Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq`: the row of a cell corner of the kernel
  `fun c x ↦ Φ (layer k Ω c) x` of any frame `Φ` reads the geometry only through the layer of the
  corner (the kernel-structure fact the block-spin theorems read);
* `Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq`: the identity (3.95) for the
  kernel of any frame read at the layer and any unitary field;
* `IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq`: **(3.95) under the
  hypotheses of Theorem 3.9**: the local coarse operators are invertible and the identity holds;
* `Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq`: the row of `Dᴴ D + Qᴴ W Q` with the
  kernel of any frame read at the layer reads the geometry only through the layer of the row;
* `Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq`: for such kernels the rows of the
  localized and the global operators agree on the common box outside `Ω_{j+2}`;
* `IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq`: one piece of the parametrix
  of `G'` at a cube, `Δ⁻¹ χ² - χ Gₑ χ = Δ⁻¹ ⁅χ, Δ⁆ Gₑ χ` (CMP 99 (3.87), (3.97)).
-/

@[expose] public section

open Finset

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The separation sum of (3.95), majorant form, for every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389, p. 411; the abstract form of
`Multiscale.exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le`, weaker than the print
as that statement: the plaquette class in the place of (3.35)): if `Φ` is uniformly averaging at
`(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for
`L ≥ 2`, `a > 0` there are `c₁ ≥ 0`, `r₁ > 0`, `t₀ > 0`, a separation `ϱc` and `ε₂ > 0` such that,
under the hypotheses of the carrier statement and `Ng ≤ L N`, the `w_t` weighted row norm of the
majorant `∑_□ |(1 - □̃) K h_□ C_□ h_□|` (entrywise norms; `K` the coarse operator of the kernel of
`Φ` at the represented field `ρ ∘ φ ∘ U`, `C_□` the inverse of the local coarse operator of the
patch `Ωl β`, read along the chart `π β`) is at most `c₁ e^{-r₁ (M - 1) / L}` for `0 ≤ t ≤ t₀`.
The carrier's proof, with `IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le` and
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c₁ r₁ t₀ ϱc ε₂ : ℝ, 0 ≤ c₁ ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N k F U (layer k Ω c) x)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, ((1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)).map (‖·‖)) :
        ℝ) ≤
      c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) := by
  obtain ⟨cK, rK, ϱK, εK, hcK, hrK, hϱK, hεK, HK⟩ :=
    hΦ.exists_norm_cornerGreenSq_apply_le hγ hε₁ hL ha
  obtain ⟨B₀, b, ϱB, εB, hB, hb, hεB, HB⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le hγ hε₁ hC₀ hCρ hρ hL ha
  have hL1 : 1 ≤ L := by omega
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLR1
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ, ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (rK / 4) +
      4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) := ⟨_, rfl⟩
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = max (max ϱK ϱB) ϱS := ⟨_, rfl⟩
  have hS₁c := layerSumConst_nonneg (Fintype.card ι) L (rK / 4)
  have hS₂c := layerSumConst_nonneg (Fintype.card ι) L (b / 2)
  refine ⟨cK * B₀ * ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (rK / 4)) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)), rK / 4, min rK b / 2,
    ϱ₁, min εK εB, by positivity, by positivity, half_pos (lt_min hrK hb), lt_min hεK hεB,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  subst hD
  intro Q Ql K' h e t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM : 0 < M := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ₁K : ϱK ≤ ϱ := le_trans (by rw [hϱ₁]; exact (le_max_left _ _).trans (le_max_left _ _)) hϱ
  have hϱ₁B : ϱB ≤ ϱ₁ := by rw [hϱ₁]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱ₁S : ϱS ≤ ϱ := le_trans (by rw [hϱ₁]; exact le_max_right _ _) hϱ
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hbox : ∀ β (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ8 (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)))
      (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  have hsepΩ : ∀ ϱ' : ℝ, ϱ' ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ' * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun ϱ' hϱ' j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hϱ' (by positivity)) (hΩ.separated_of_one_le j hj hjk x hx y hy)
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  -- the scales and the distance on the corners
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hreach : ∀ u v : ι → ZMod (towerSize L N k), (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Reachable u v := fun u v ↦
    (torus_connected (ι := ι) (n := towerSize L N k)).preconnected u v
  -- the decay of `Q'G'²Q'*`
  have HKg := HK N k k Ω hgeom le_rfl hNg (hsepΩ ϱK hϱ₁K) o ho ho' F hF U ε hε
    (hεε.trans (min_le_left _ _)) hU univ
  -- Theorem 3.2 for the localized sequences, read in the global scales on the cube
  have HC : ∀ β (z y : CornerIndex L k Ω univ κ), h β z ≠ 0 → h β y ≠ 0 →
      ‖chartInverse (π β) (K' β) z y‖ ≤
        B₀ / (Real.sqrt (layerScale L k Ω z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) := by
    intro β z y hz hy
    have hloc := (HB N k M M₀ A ϱ Ω hΩ h0 hNg (hϱ₁B.trans hϱ) (hϱ₁B.trans hA) (hϱ₁B.trans hM')
      hM₀N hM₀M hM₀A β.1.1 β.1.2 (mem_coverCentres.1 (hDm β).2).1 (hmarg _ (hDm β).1) F hF U
      ε hε (hεε.trans (min_le_right _ _)) hU (Ωl β) (funext (hΩl β))).2
    have hz2 := hcut β _ hz
    have hy2 := hcut β _ hy
    have hlz : layerCorner L k (Ωl β) z.1.1 = z.1.1 := by
      rw [layerCorner, (hbox β _ hz2).1]
      exact z.2.1
    have hly : layerCorner L k (Ωl β) y.1.1 = y.1.1 := by
      rw [layerCorner, (hbox β _ hy2).1]
      exact y.2.1
    have hpz : π β ⟨z.1, hlz, (hbox β _ hz2).2⟩ = some z := (hπ' β _ z).2 rfl
    have hpy : π β ⟨y.1, hly, (hbox β _ hy2).2⟩ = some y := (hπ' β _ y).2 rfl
    rw [chartInverse_apply_of_eq_some (π β) (K' β) hpz hpy]
    have h1 : ‖Ring.inverse (K' β) ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩‖ *
        (Real.sqrt (layerScale L k (Ωl β) z.1.1 ^ (Fintype.card ι + 4)) *
          Real.sqrt (layerScale L k (Ωl β) y.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) := by
      have h2 := hloc ⟨z.1, hlz, (hbox β _ hz2).2⟩ ⟨y.1, hly, (hbox β _ hy2).2⟩
      rw [Matrix.nonsing_inv_eq_ringInverse] at h2
      exact h2
    have hsz : layerScale L k (Ωl β) z.1.1 = layerScale L k Ω z.1.1 := by
      simp only [layerScale, (hbox β _ hz2).1]
    have hsy : layerScale L k (Ωl β) y.1.1 = layerScale L k Ω y.1.1 := by
      simp only [layerScale, (hbox β _ hy2).1]
    rw [hsz, hsy] at h1
    have hρd : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1 ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1 :=
      layerDist_le_layerDist_of_subset hLR1
        (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)
    have hexp : Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) z.1.1 y.1.1)) ≤
        Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) :=
      Real.exp_le_exp.2 (by have := mul_le_mul_of_nonneg_left hρd hb.le; linarith)
    have hzy := mul_pos (hs z) (hs y)
    rw [div_mul_eq_mul_div, le_div_iff₀ hzy]
    exact h1.trans (mul_le_mul_of_nonneg_left hexp hB)
  -- the overlap of the cover
  have hcount : ∀ z : CornerIndex L k Ω univ κ, #(univ.filter fun β ↦ h β z ≠ 0) ≤
      3 * 2 ^ Fintype.card ι := fun z ↦ by
    obtain ⟨s, hs, hzero⟩ := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ13 hML h0 z.1.1
    refine (card_le_card fun β hβ ↦ ?_).trans hs
    by_contra hβs
    exact (mem_filter.1 hβ).2 (hzero β hβs z.1.1 (Or.inl rfl))
  have hf : ∀ β z, |h β z| ≤ 1 := fun β z ↦
    (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 z.1.1).2 β
  have he : ∀ β x, 0 ≤ e β x ∧ e β x ≤ 1 := fun β x ↦ by
    simp only [e]
    split_ifs <;> norm_num
  have hsepβ : ∀ β x z, e β x ≠ 1 → h β z ≠ 0 → ((M : ℝ) - 1) / L ≤
      layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1 := by
    intro β x z hx hz
    have hx' : x.1.1 ∉ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
      fun hmem ↦ hx (by simp only [e]; exact ite_eq_left_iff.2 fun h' ↦ absurd hmem h')
    rw [layerDist_comm (Nat.cast_nonneg L)]
    exact hΩ.sub_one_div_le_layerDist_of_coverCutoff_ne_zero hM hϱ13 h0 (hDm β).1 (hDm β).2 hx' hz
  -- the sums over the corners
  have hϱS1 : 1 < ϱS := by
    have hX : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (rK / 4) := by positivity
    have hY : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (b / 2) := by positivity
    rw [hϱS]
    linarith only [hX, hY]
  have htrK : t ≤ rK := by linarith only [htt, min_le_left rK b, hrK]
  have htb : t ≤ b := by linarith only [htt, min_le_right rK b, hb]
  have hS₁ : ∀ x : CornerIndex L k Ω univ κ, ∑ z : CornerIndex L k Ω univ κ,
      Real.exp (-((rK - t) / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 z.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (rK / 4) := fun x ↦ by
    refine le_trans (Finset.sum_le_sum fun z _ ↦ Real.exp_le_exp.2 ?_)
      (sum_cornerIndex_exp_le hgeom (ϱ := ϱS) hϱS1 (hsepΩ ϱS hϱ₁S)
        (by positivity) ?_ univ x.1.1)
    · exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [htt, min_le_left rK b])
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))
    · exact two_mul_mul_le_div_two_mul_sub_one (by positivity) (by positivity) hϱS
  have hS₂ : ∀ z : CornerIndex L k Ω univ κ, ∑ y : CornerIndex L k Ω univ κ,
      Real.exp (-((b - t) * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω z.1.1 y.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2) := fun z ↦ by
    refine le_trans (Finset.sum_le_sum fun y _ ↦ Real.exp_le_exp.2 ?_)
      (sum_cornerIndex_exp_le hgeom (ϱ := ϱS) hϱS1 (hsepΩ ϱS hϱ₁S)
        (by positivity) ?_ univ z.1.1)
    · exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith only [htt, min_le_right rK b])
        (layerDist_nonneg (Nat.cast_nonneg L) _ _))
    · exact two_mul_mul_le_div_two_mul_sub_one
        (Y := 4 * ((Fintype.card ι : ℝ) * Real.log L) / (rK / 4)) (by positivity) (by positivity)
        (by rw [hϱS]; ring)
  have key := weightedRowNorm_sum_map_norm_one_sub_cutoffDiagonal_mul_mul_le
    (ρ := fun x y : CornerIndex L k Ω univ κ ↦ layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)
    (fun x y z ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
    (s := fun x : CornerIndex L k Ω univ κ ↦
      Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4))) hs ht
    (fun x y ↦ (Real.coe_toNNReal _ (mul_nonneg (div_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)) (Real.exp_pos _).le)).le)
    (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a) (fun β ↦ chartInverse (π β) (K' β)) h e
    hcK hB
    (by positivity) (by positivity) htrK HKg HC hf he hsepβ hcount hS₁ hS₂
  refine key.trans ?_
  have hD0 : 0 ≤ ((M : ℝ) - 1) / L := div_nonneg (sub_nonneg.2 hMR) (by positivity)
  have hexp : Real.exp (-((rK - t) / 2 * (((M : ℝ) - 1) / L))) ≤
      Real.exp (-(rK / 4 * (((M : ℝ) - 1) / L))) :=
    Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right
      (by linarith only [htt, min_le_left rK b]) hD0))
  have hc0 : 0 ≤ cK * B₀ * ((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (rK / 4)) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (b / 2)) := by positivity
  exact mul_le_mul_of_nonneg_left hexp hc0

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The separation sum of (3.95) is small, for every uniformly averaging frame family** (T.
Bałaban, CMP 99 (1985), 389, p. 411: the first sum `∑ (1 - □̃) Q'G'²Q'* h_□ C_□ h_□` is
`O(e^{-δ M})`; the abstract form of
`Multiscale.exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le`, under the
hypotheses of Theorem 3.9 with the plaquette class in the place of (3.35)): if `Φ` is uniformly
averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
then for `L ≥ 2`, `a > 0` there are `c₁ ≥ 0`, `r₁ > 0`, `t₀ > 0`, a separation `ϱc` and `ε₂ > 0`
such that, under the hypotheses of the carrier statement and `Ng ≤ L N`,
`‖∑_□ (1 - □̃) K h_□ C_□ h_□‖_{w_t} ≤ c₁ e^{-r₁ (M - 1) / L}` for `0 ≤ t ≤ t₀` (`K` the coarse
operator of the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U`, `C_□` the inverse of the local
coarse operator of the patch `Ωl β`, read along the chart `π β`). The carrier's proof, from the
majorant form `IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le`
with `Matrix.weightedRowNorm_sum_le_sum_map_norm`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c₁ r₁ t₀ ϱc ε₂ : ℝ, 0 ≤ c₁ ∧ 0 < r₁ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N k F U (layer k Ω c) x)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
        cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β)) : ℝ) ≤
      c₁ * Real.exp (-(r₁ * (((M : ℝ) - 1) / L))) := by
  obtain ⟨c₁, r₁, t₀, ϱc, ε₂, hc₁, hr₁, ht₀, hε₂, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c₁, r₁, t₀, ϱc, ε₂, hc₁, hr₁, ht₀, hε₂,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  intro Q Ql K' h e t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ t ht htt)

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The commutator sum of (3.95) is `O(M⁻¹)`, majorant form, for every uniformly averaging
frame family** (T. Bałaban, CMP 99 (1985), 389, p. 412; the abstract form of
`Multiscale.exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le`, weaker than the
print as that statement: the plaquette class in the place of (3.35)): if `Φ` is uniformly
averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
then for `L ≥ 2`, `a > 0` there are `c₃ ≥ 0`, `t₀ > 0`, a separation `ϱc` and `ε₂ > 0` such that,
under the hypotheses of the carrier statement and `Ng ≤ L N`, the `w_t` weighted row norm of the
majorant `∑_□ |res (⁅□̃ K'_□, h_□⁆ C_□ h_□) ext|` (entrywise norms; `K'_□` the local coarse
operator of the kernel of `Φ` on the patch `Ωl β` at the represented field `ρ ∘ φ ∘ U`, `C_□` its
inverse, transported along the chart `π β`) is at most `c₃ L² / M` for `0 ≤ t ≤ t₀`. The carrier's
proof, with `IsUniformAveragingFrame.exists_norm_cornerGreenSq_apply_le` at the localized
sequences and `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le`.
-/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c₃ t₀ ϱc ε₂ : ℝ, 0 ≤ c₃ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, (((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)).map (‖·‖)) : ℝ) ≤
      c₃ * (L : ℝ) ^ 2 / M := by
  obtain ⟨cK, rK, ϱK, εK, hcK, hrK, hϱK, hεK, HK⟩ :=
    hΦ.exists_norm_cornerGreenSq_apply_le hγ hε₁ hL ha
  obtain ⟨B₀, b, ϱB, εB, hB, hb, hεB, HB⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨C₁, hC₁, HL⟩ := exists_abs_coverCutoff_sub_le_mul_layerDist (ι := ι)
  have hL1 : 1 ≤ L := by omega
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hLR1
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (rK / 2) b := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; exact lt_min (by positivity) hb
  have hqr : q ≤ rK / 2 := by rw [hq]; exact min_le_left _ _
  have hqb : q ≤ b := by rw [hq]; exact min_le_right _ _
  obtain ⟨ϱS, hϱS⟩ : ∃ ϱS : ℝ,
      ϱS = 2 + 4 * ((Fintype.card ι : ℝ) * Real.log L) / (q / 4) := ⟨_, rfl⟩
  have hϱS1 : 1 < ϱS := by
    have : 0 ≤ 4 * ((Fintype.card ι : ℝ) * Real.log L) / (q / 4) := by positivity
    rw [hϱS]
    linarith only [this]
  have hcondS : ∀ s : ℝ, q / 4 ≤ s → 2 * Fintype.card ι * Real.log L ≤ s / 2 * (ϱS - 1) := by
    intro s hs
    have h1 := two_mul_mul_le_div_two_mul_sub_one (d := (Fintype.card ι : ℝ)) (l := Real.log L)
      (S := ϱS) (by positivity : (0 : ℝ) < q / 4) le_rfl (by rw [hϱS, add_zero])
    have h2 : q / 4 / 2 * (ϱS - 1) ≤ s / 2 * (ϱS - 1) :=
      mul_le_mul_of_nonneg_right (by linarith only [hs]) (by linarith only [hϱS1])
    linarith only [h1, h2]
  obtain ⟨ϱ₁, hϱ₁⟩ : ∃ ϱ₁ : ℝ, ϱ₁ = max (max ϱK ϱB) ϱS := ⟨_, rfl⟩
  have hSl := layerSumConst_nonneg (Fintype.card ι) L (q / 2)
  have hSg := layerSumConst_nonneg (Fintype.card ι) L (q / 4)
  refine ⟨((3 * 2 ^ Fintype.card ι : ℕ) : ℝ) * (cK * B₀ * (2 / rK) *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 2)) * C₁ *
      ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 4))), q / 4, ϱ₁,
    min εK εB, by positivity, by positivity, lt_min hεK hεB,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  subst hD
  intro Ql K' h' e' t ht htt
  have hL0 : 0 < L := NeZero.pos L
  have hM : 0 < M := by omega
  have hgeom := hΩ.isMultiscaleGeometry
  have hϱ₁K : ϱK ≤ ϱ₁ := by rw [hϱ₁]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hϱ₁B : ϱB ≤ ϱ₁ := by rw [hϱ₁]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hϱ₁S : ϱS ≤ ϱ₁ := by rw [hϱ₁]; exact le_max_right _ _
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hϱ0 : (0 : ℝ) ≤ ϱ := le_trans (by positivity) hϱ13.le
  have hϱ8 : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L := by
    have h1 : (0 : ℝ) ≤ Fintype.card ι * M := by positivity
    have h2 : (Fintype.card ι * M : ℝ) ≤ Fintype.card ι * M * L := le_mul_of_one_le_right h1 hLR1
    have h4 : ϱ ≤ ϱ * L := le_mul_of_one_le_right hϱ0 hLR1
    linarith only [h1, h2, h4, hϱ13]
  have hDm : ∀ β : ↥((range (k + 1) ×ˢ univ).filter
      (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)),
      β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hbox : ∀ β (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ8 (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1)))
      (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  have hreach : ∀ u v : ι → ZMod (towerSize L N k), (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).Reachable u v := fun u v ↦
    (torus_connected (ι := ι) (n := towerSize L N k)).preconnected u v
  -- the localized sequences: domain sequences, separation, plaquettes, decay of `K'` and `C_□`
  have hDS : ∀ β, IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) (Ωl β) := fun β ↦ by
    rw [hΩl' β]
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDm β).2).1
      (hmarg _ (hDm β).1)
  have hmin : ϱ₁ ≤ min ϱ (min (2 * A) M) := le_min hϱ (le_min hA hM')
  have hsepl : ∀ β (ϱ' : ℝ), ϱ' ≤ ϱ₁ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ωl β j,
      ∀ y ∈ Ωl β (j + 1), ϱ' * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y :=
    fun β ϱ' hϱ' j hj hjk x hx y hy ↦ lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (hϱ'.trans hmin) (by positivity))
      ((hDS β).separated_of_one_le j hj hjk x hx y hy)
  have hUl : ∀ β (p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι),
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k (Ωl β) p.site ^ 2 := fun β p ↦ by
    rw [hΩl' β]
    exact (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR1
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have HKl : ∀ β (i j : CornerIndex L k (Ωl β) (Ωl β 0) κ), ‖K' β i j‖ ≤
      cK * (Real.sqrt (layerScale L k (Ωl β) i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k (Ωl β) j.1.1 ^ (Fintype.card ι + 4))) *
      Real.exp (-(rK * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) i.1.1 j.1.1)) :=
    fun β ↦ HK N k k (Ωl β) (hDS β).isMultiscaleGeometry le_rfl hNg (hsepl β ϱK hϱ₁K) o ho ho'
      F hF U ε hε (hεε.trans (min_le_left _ _)) (hUl β) (Ωl β 0)
  have HBl : ∀ β (i j : CornerIndex L k (Ωl β) (Ωl β 0) κ), ‖Ring.inverse (K' β) i j‖ *
      (Real.sqrt (layerScale L k (Ωl β) i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k (Ωl β) j.1.1 ^ (Fintype.card ι + 4))) ≤
      B₀ * Real.exp (-(b * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) i.1.1 j.1.1)) := by
    intro β i j
    have h2 := (HB N k M M₀ A ϱ Ω hΩ h0 hNg (hϱ₁B.trans hϱ) (hϱ₁B.trans hA) (hϱ₁B.trans hM')
      hM₀N hM₀M hM₀A β.1.1 β.1.2 (mem_coverCentres.1 (hDm β).2).1 (hmarg _ (hDm β).1) F hF U
      ε hε (hεε.trans (min_le_right _ _)) hU (Ωl β) (funext (hΩl β))).2 i j
    rw [Matrix.nonsing_inv_eq_ringInverse] at h2
    exact h2
  have hSloc : ∀ β (x : CornerIndex L k (Ωl β) (Ωl β 0) κ),
      ∑ v : CornerIndex L k (Ωl β) (Ωl β 0) κ, Real.exp (-(q / 2 * layerDist
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k))))
          (L : ℝ) k (Ωl β) x.1.1 v.1.1)) ≤
      (Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 2) := fun β x ↦
    sum_cornerIndex_exp_le (hDS β).isMultiscaleGeometry hϱS1 (hsepl β ϱS hϱ₁S) (by positivity)
      (hcondS _ (by linarith)) (Ωl β 0) x.1.1
  -- the overlap of the cover
  have hcount : ∀ z : CornerIndex L k Ω univ κ, #(univ.filter fun (β :
      ↥((range (k + 1) ×ˢ univ).filter
        (fun β : ℕ × (ι → ZMod (towerSize L N k)) ↦ β.2 ∈ coverCentres L N k M Ω β.1))) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 z.1.1 ≠ 0) ≤ 3 * 2 ^ Fintype.card ι := fun z ↦ by
    obtain ⟨s, hs, hzero⟩ := hΩ.exists_card_le_coverCutoff_eq_zero hM5 hMN hϱ13 hML h0 z.1.1
    refine (card_le_card fun β hβ ↦ ?_).trans hs
    by_contra hβs
    exact (mem_filter.1 hβ).2 (hzero β hβs z.1.1 (Or.inl rfl))
  -- the entries of the transported commutators
  set lam : ℝ := C₁ * (L : ℝ) ^ 2 / M with hlam
  have hlam0 : 0 ≤ lam := by positivity
  set C₃ : ℝ := cK * B₀ * (2 / rK) *
    ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 2)) with hC₃
  have hC₃0 : 0 ≤ C₃ := by positivity
  have hs : ∀ x : CornerIndex L k Ω univ κ,
      0 < Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := fun x ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hsl : ∀ β (v : CornerIndex L k (Ωl β) (Ωl β 0) κ),
      0 < Real.sqrt (layerScale L k (Ωl β) v.1.1 ^ (Fintype.card ι + 4)) := fun β v ↦
    Real.sqrt_pos.2 (pow_pos (layerScale_pos hL0 _) _)
  have hlocal : ∀ β (x' w' : CornerIndex L k (Ωl β) (Ωl β 0) κ),
      ‖(⁅cutoffDiagonal (e' β) * K' β, cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) *
          cutoffDiagonal (h' β)) x' w'‖ ≤
        C₃ * lam * (Real.sqrt (layerScale L k (Ωl β) x'.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k (Ωl β) w'.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) x'.1.1 w'.1.1)) := by
    intro β x' w'
    have h := norm_lie_mul_ringInverse_mul_cutoffDiagonal_apply_le (K' β) (e' β) (h' β)
      (ρ := fun u v : CornerIndex L k (Ωl β) (Ωl β 0) κ ↦ layerDist (addCayley (Set.range
        fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) u.1.1 v.1.1)
      (fun _ _ _ ↦ layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _)
      (fun _ _ ↦ layerDist_nonneg (Nat.cast_nonneg L) _ _)
      (s := fun u : CornerIndex L k (Ωl β) (Ωl β 0) κ ↦
        Real.sqrt (layerScale L k (Ωl β) u.1.1 ^ (Fintype.card ι + 4)))
      (hsl β) hcK hrK hB hlam0 hq0.le hqr hqb
      (fun u ↦ by simp only [e']; split_ifs <;> norm_num)
      (fun u ↦ (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 u.1.1).2 β)
      (fun u v ↦ (HL hΩ hM5 hMN hN hϱ13 h0 (hDm β).1 (hDm β).2 _ _).trans
        (mul_le_mul_of_nonneg_left (by
          rw [layerDist_comm (Nat.cast_nonneg L)]
          exact layerDist_le_layerDist_of_subset hLR1
            (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)) hlam0))
      (HKl β) (HBl β) (hSloc β) x' w'
    refine h.trans (le_of_eq ?_)
    rw [hC₃]
    ring
  have hentry : ∀ β (x w : CornerIndex L k Ω univ κ),
      ‖(((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)) x w‖ ≤
      if coverCutoff L N k M Ω β.1.1 β.1.2 w.1.1 ≠ 0 then
        C₃ * lam * (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1))
      else 0 := by
    intro β x w
    by_cases hw : coverCutoff L N k M Ω β.1.1 β.1.2 w.1.1 = 0
    · simp only [ne_eq, hw, not_true_eq_false, ↓reduceIte, norm_le_zero_iff]
      rcases hsw : (π β).symm w with - | w'
      · exact toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_right _ _ _ hsw
      rcases hsx : (π β).symm x with - | x'
      · exact toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ _ hsx _
      have hw' : π β w' = some w := (PEquiv.eq_some_iff _).1 hsw
      have hx' : π β x' = some x := (PEquiv.eq_some_iff _).1 hsx
      rw [toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some _ _ hx' hw', mul_cutoffDiagonal_apply]
      have hww : h' β w' = 0 := by
        simp only [h']
        rw [← (hπ' β w' w).1 hw']
        exact hw
      rw [hww, Complex.ofReal_zero, mul_zero]
    simp only [ne_eq, hw, not_false_eq_true, ↓reduceIte]
    have hG0 : 0 ≤ C₃ * lam * (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1)) := by
      have := hs x
      have := hs w
      positivity
    have hw2 := hcut β _ hw
    have hlw : layerCorner L k (Ωl β) w.1.1 = w.1.1 := by
      rw [layerCorner, (hbox β _ hw2).1]
      exact w.2.1
    set w' : CornerIndex L k (Ωl β) (Ωl β 0) κ := ⟨w.1, hlw, (hbox β _ hw2).2⟩ with hw'def
    have hw' : π β w' = some w := (hπ' β _ w).2 rfl
    rcases hsx : (π β).symm x with - | x'
    · rw [toMatrix_symm_mul_mul_toMatrix_apply_of_symm_eq_none_left _ _ hsx, norm_zero]
      exact hG0
    have hx' : π β x' = some x := (PEquiv.eq_some_iff _).1 hsx
    have hxx : x.1 = x'.1 := (hπ' β x' x).1 hx'
    rw [toMatrix_symm_mul_mul_toMatrix_apply_of_eq_some _ _ hx' hw']
    by_cases hex : e' β x' = 0
    · rw [mul_cutoffDiagonal_apply, Matrix.mul_apply]
      have hz : ∀ v, ⁅cutoffDiagonal (e' β) * K' β, cutoffDiagonal (h' β)⁆ x' v = 0 := fun v ↦ by
        rw [lie_cutoffDiagonal_mul_cutoffDiagonal_apply, hex, Complex.ofReal_zero, zero_mul,
          zero_mul]
      simp only [hz, zero_mul, Finset.sum_const_zero, norm_zero]
      exact hG0
    -- `x'` lies in `□̃`, where the local and global scales agree
    have hxbox : x'.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) := by
      by_contra hn
      exact hex (by simp only [e']; exact ite_eq_right_iff.2 fun h ↦ absurd h hn)
    have hsx' : Real.sqrt (layerScale L k (Ωl β) x'.1.1 ^ (Fintype.card ι + 4)) =
        Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) := by
      rw [hxx]
      simp only [layerScale, (hbox β _ hxbox).1]
    have hsw' : Real.sqrt (layerScale L k (Ωl β) w'.1.1 ^ (Fintype.card ι + 4)) =
        Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4)) := by
      simp only [hw'def, layerScale, (hbox β _ hw2).1]
    have hρ₃ : layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1 ≤
        layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) x'.1.1 w'.1.1 := by
      rw [hxx]
      exact layerDist_le_layerDist_of_subset hLR1
        (fun n ↦ by rw [hΩl β n]; exact inter_subset_left) (hreach _ _)
    have hexp : Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k (Ωl β) x'.1.1 w'.1.1)) ≤
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hρ₃ (by positivity)))
    have hsxw : 0 ≤ Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
        Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4)) := by
      have := hs x
      have := hs w
      positivity
    refine (hlocal β x' w').trans ?_
    rw [hsx', hsw']
    exact mul_le_mul_of_nonneg_left hexp (mul_nonneg (mul_nonneg hC₃0 hlam0) hsxw)
  -- the cubes summed in the columns
  have hG : ∀ x : CornerIndex L k Ω univ κ, ∑ w : CornerIndex L k Ω univ κ,
      ((Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1)).toNNReal :
        ℝ) * (C₃ * lam * (Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))) *
        Real.exp (-(q / 2 * layerDist (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1))) ≤
      C₃ * lam * ((Fintype.card κ : ℝ) * layerSumConst (Fintype.card ι) L (q / 4)) := by
    intro x
    have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ y ∉ Ω j, ∀ z ∈ Ω (j + 1),
        ϱS * (L : ℝ) ^ j < (addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist y z :=
      fun j hj hjk y hy z hz ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
        ((hϱ₁S.trans hϱ)) (by positivity)) (hΩ.separated_of_one_le j hj hjk y hy z hz)
    have hsum := sum_cornerIndex_exp_le (κ := κ) hgeom hϱS1 hsep₁ (by positivity : 0 < q / 4)
      (hcondS _ le_rfl) univ x.1.1
    refine le_trans (Finset.sum_le_sum fun w _ ↦ ?_) (le_of_eq_of_le (Finset.mul_sum _ _ _).symm
      (mul_le_mul_of_nonneg_left hsum (by positivity)))
    have hρ0 := layerDist_nonneg (G := addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (k := k) (Ω := Ω) (Nat.cast_nonneg L)
      x.1.1 w.1.1
    have hsx := hs x
    have hsw := hs w
    rw [Real.coe_toNNReal _ (by positivity)]
    set sx := Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4))
    set sw := Real.sqrt (layerScale L k Ω w.1.1 ^ (Fintype.card ι + 4))
    set ρ := layerDist (addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 w.1.1
    calc sw / sx * Real.exp (t * ρ) * (C₃ * lam * (sx / sw) * Real.exp (-(q / 2 * ρ)))
        = C₃ * lam * (Real.exp (t * ρ) * Real.exp (-(q / 2 * ρ))) * (sx * sx⁻¹) *
            (sw * sw⁻¹) := by
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring
      _ = C₃ * lam * Real.exp (t * ρ + -(q / 2 * ρ)) := by
          rw [mul_inv_cancel₀ hsx.ne', mul_inv_cancel₀ hsw.ne', mul_one, mul_one, Real.exp_add]
      _ ≤ C₃ * lam * Real.exp (-(q / 4 * ρ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by
            linarith only [mul_le_mul_of_nonneg_right htt hρ0])) (mul_nonneg hC₃0 hlam0)
  have key := weightedRowNorm_sum_map_norm_le_of_norm_apply_le_ite (fun β ↦ ((π β).symm.toMatrix :
      Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β, cutoffDiagonal (h' β)⁆ *
        Ring.inverse (K' β) * cutoffDiagonal (h' β)) * ((π β).toMatrix : Matrix _ _ ℂ))
    (fun β (w : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 w.1.1)
    (by positivity) (fun x w ↦ by
      have := hs x
      have := hs w
      positivity) hentry hcount hG
  refine key.trans (le_of_eq ?_)
  rw [hC₃, hlam]
  ring

open Matrix Parametrix PEquiv SimpleGraph in
open scoped NNReal in
/-- **The commutator sum of (3.95) is `O(M⁻¹)`, for every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389, p. 412: the terms of the third sum `∑ [□̃ Q'G'²_□Q'*, h_□] C_□ h_□`
are localized and give small factors `O(M⁻¹)`; the abstract form of
`Multiscale.exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le`, under the hypotheses of
Theorem 3.9 with the plaquette class in the place of (3.35)): if `Φ` is uniformly averaging at
`(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for
`L ≥ 2`, `a > 0` there are `c₃ ≥ 0`, `t₀ > 0`, a separation `ϱc` and `ε₂ > 0` such that, under the
hypotheses of the carrier statement and `Ng ≤ L N`,
`‖∑_□ res (⁅□̃ K'_□, h_□⁆ C_□ h_□) ext‖_{w_t} ≤ c₃ L² / M` for `0 ≤ t ≤ t₀` (`K'_□` the local
coarse operator of the kernel of `Φ` on the patch `Ωl β` at the represented field `ρ ∘ φ ∘ U`).
The carrier's proof, from the majorant form
`IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le` with
`Matrix.weightedRowNorm_sum_le_sum_map_norm`. -/
theorem IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ c₃ t₀ ϱc ε₂ : ℝ, 0 ≤ c₃ ∧ 0 < t₀ ∧ 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 5 ≤ M → M ∣ N → 2 * M ≤ N →
      5 * (Fintype.card ι * L + 2) ≤ 2 * M → 13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    ∀ t : ℝ, 0 ≤ t → t ≤ t₀ →
    (weightedRowNorm (fun x y : CornerIndex L k Ω univ κ ↦
        (Real.sqrt (layerScale L k Ω y.1.1 ^ (Fintype.card ι + 4)) /
          Real.sqrt (layerScale L k Ω x.1.1 ^ (Fintype.card ι + 4)) *
          Real.exp (t * layerDist (addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N k)))) (L : ℝ) k Ω x.1.1 y.1.1)).toNNReal)
      (∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ)) : ℝ) ≤
      c₃ * (L : ℝ) ^ 2 / M := by
  obtain ⟨c₃, t₀, ϱc, ε₂, hc₃, ht₀, hε₂, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨c₃, t₀, ϱc, ε₂, hc₃, ht₀, hε₂,
    fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ ↦ ?_⟩
  intro Ql K' h' e' t ht htt
  exact (NNReal.coe_le_coe.2 (weightedRowNorm_sum_le_sum_map_norm _)).trans
    (H N k M M₀ A ϱ Ω hΩ h0 hNg hM5 hMN hN hML hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A hmarg F hF U ε hε
      hεε hU D hD Ωl hΩl π hπ t ht htt)

omit [LinearOrder ι] [Fintype κ] in
/-- **The row of a cell corner of a frame kernel read at the layer reads the geometry only through
the layer of the corner** (CMP 99 (1985), 389, (3.19); the generic form of
`Multiscale.cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq`): for every frame `Φ j x`
and the kernel `fun c x ↦ Φ (layer k Ω c) x`, if `r` is a cell corner for `Ω` and the two
multiscale geometries give it the same layer, the rows `r` of the averagings agree
(`layerCorner_eq_iff`: the cells of `r` coincide). -/
theorem Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq {n : ℕ} [NeZero n] {k : ℕ}
    {Ω Ω' : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (Φ : ℕ → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    {r : (ι → ZMod n) × κ} (hr : layerCorner L k Ω r.1 = r.1)
    (hlr : layer k Ω r.1 = layer k Ω' r.1) (y : (ι → ZMod n) × κ) :
    cellKernelMatrix L k Ω (fun c x ↦ Φ (layer k Ω c) x) r y =
      cellKernelMatrix L k Ω' (fun c x ↦ Φ (layer k Ω' c) x) r y := by
  have hL0 : 0 < L := hgeom.one_le
  have hr' : layerCorner L k Ω' r.1 = r.1 := by
    rw [layerCorner, ← hlr]
    exact hr
  have hiff : layerCorner L k Ω y.1 = r.1 ↔ layerCorner L k Ω' y.1 = r.1 := by
    rw [layerCorner_eq_iff hL0 hgeom.nested hgeom.block hr,
      layerCorner_eq_iff hL0 hgeom'.nested hgeom'.block hr', hlr]
  simp only [cellKernelMatrix, Matrix.of_apply]
  by_cases hy : layerCorner L k Ω y.1 = r.1
  · rw [ite_eq_left hy, ite_eq_left (hiff.1 hy)]
    simp only [hlr]
  · rw [ite_eq_right hy, ite_eq_right fun h ↦ hy (hiff.2 h)]

open Matrix Parametrix PEquiv SimpleGraph in
/-- **The identity (3.95) of T. Bałaban, CMP 99 (1985), 389, p. 411, at the cubes of the print, for
every frame read at the layer** (the generic form of
`Multiscale.cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`): the statement of the carrier with
the averaging kernel `fun c x ↦ Φ (layer k Ω c) x` of an arbitrary frame `Φ` (and of `Ωl □` in the
place of `Ω` for the localized sequences) and an arbitrary unitary field `U` in the places of the
gauge average kernels of the contour choice `F` and of the field: `K C₀ = 1 + ∑ (1 - □̃) K h C h +
∑ □̃ (K - Kᵍ) h C h + ∑ res (⁅□̃ K'_□, h⁆ C_□ h) ext`, the local coarse operators `K'_□` assumed
invertible. The carrier's proof; the row agreement on `□̃` is
`Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq`. -/
theorem Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq {N k M : ℕ}
    [NeZero L] [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} (hΩ : IsDomainSequence L N k M ϱ Ω)
    (h0 : Ω 0 = univ) (hM : 0 < M) (hMN : M ∣ N) (hN : 2 * M ≤ N)
    (hϱ : 8 * Fintype.card ι * M ≤ ϱ * L) {M₀ A : ℕ} (hM₀N : M₀ ∣ N) (hM₀M : M₀ * L ∣ M)
    (hM₀A : M₀ ∣ A) (hmarg : ∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    (Φ : ℕ → (ι → ZMod (towerSize L N k)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (a : ℝ)
    (D : Finset (ℕ × (ι → ZMod (towerSize L N k))))
    (hD : D = (range (k + 1) ×ˢ univ).filter fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1)
    (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k)))
    (hΩl : ∀ β n, Ωl β n = Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n))
    (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ)
    (hπ : ∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm)
    (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
      {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))})
    (hσ : ∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
      (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) :
    let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ (layer k Ω c) x)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β) (fun c x ↦ Φ (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) U (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) U (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    (∀ β, IsUnit (K' β)) →
    cornerGreenSq univ L k Ω U Q a * ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) *
        cutoffDiagonal (h β) =
      1 + ∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω U Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω U Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ) := by
  intro Q Ql K' Kg h e h' e' hK'
  have hL0 : 0 < L := NeZero.pos L
  have hDm : ∀ β : D, β.1.1 ≤ k ∧ β.1.2 ∈ coverCentres L N k M Ω β.1.1 := fun β ↦ by
    have hβ := β.2
    simp only [hD, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact ⟨Nat.lt_succ_iff.1 hβ.1, hβ.2⟩
  have hΩl' : ∀ β, Ωl β = fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
      (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n) :=
    fun β ↦ funext (hΩl β)
  have hgeom := hΩ.isMultiscaleGeometry
  have hgeoml : ∀ β, IsMultiscaleGeometry L k (Ωl β) := fun β ↦ by
    rw [hΩl' β]
    exact (isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A (mem_coverCentres.1 (hDm β).2).1
      (hmarg _ (hDm β).1)).isMultiscaleGeometry
  have hπ' : ∀ β y x, π β y = some x ↔ x.1 = y.1 := fun β y x ↦ by
    rw [hπ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  have hσ' : ∀ β t s, σ β t = some s ↔ s.1 = t.1 := fun β t s ↦ by
    rw [hσ β]
    exact ofInjOn_val_trans_symm_eq_some_iff
  -- the box `□̃`: layer agreement, membership in the local domain, and the cutoff inside it
  have hbox : ∀ (β : D) (z : ι → ZMod (towerSize L N k)), z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      layer k (Ωl β) z = layer k Ω z ∧ z ∈ Ωl β 0 := fun β z hz ↦ by
    have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
      simp only [patchRadius, Nat.zero_le, ↓reduceIte]
      omega
    have hm0 := hmarg _ (hDm β).1
    refine ⟨?_, ?_⟩
    · rw [hΩl' β]
      exact hΩ.layer_inter_patchBox_eq_of_mem_coverCentres hM hϱ (hDm β).2 hm0
        (torusBox_sub_subset (by omega) (by omega) _ hz)
    · rw [hΩl β 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hz⟩
  have hcut : ∀ (β : D) (z : ι → ZMod (towerSize L N k)),
      coverCutoff L N k M Ω β.1.1 β.1.2 z ≠ 0 → z ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) :=
    fun β z hz ↦ by
      have hr₀ : 5 * (M * L ^ β.1.1) ≤ patchRadius L M A β.1.1 0 := by
        simp only [patchRadius, Nat.zero_le, ↓reduceIte]
        omega
      have hm0 := hmarg _ (hDm β).1
      have hm : 0 < M * L ^ β.1.1 := Nat.mul_pos hM (pow_pos hL0 _)
      have hb : coverBump (M * L ^ β.1.1) β.1.2 z ≠ 0 := fun hb ↦ hz (by
        rw [coverCutoff, hb, zero_div])
      exact torusBox_sub_subset (by omega) (by omega) _ (mem_torusBox_of_coverBump_ne_zero hm hb)
  have hpart : ∀ x : CornerIndex L k Ω univ κ, ∑ β, h β x ^ 2 = 1 := by
    subst hD
    exact fun x ↦ (hΩ.sum_coverCutoff_sq_coe hM hMN hN h0 x.1.1).1
  have hf' : ∀ β y x, π β y = some x → h' β y = h β x := fun β y x hyx ↦ by
    simp only [h', h, (hπ' β y x).1 hyx]
  have he' : ∀ β y x, π β y = some x → e' β y = e β x := fun β y x hyx ↦ by
    simp only [e', e, (hπ' β y x).1 hyx]
  have he : ∀ β x, h β x ≠ 0 → e β x = 1 := fun β x hx ↦ by
    simp only [e]
    exact ite_eq_left (hcut β _ hx)
  have heπ : ∀ β x, e β x ≠ 0 → ∃ y, π β y = some x := fun β x hx ↦ by
    have hz : x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) := by
      by_contra hn
      exact hx (by simp only [e]; exact ite_eq_right hn)
    have hlc : layerCorner L k (Ωl β) x.1.1 = x.1.1 := by
      rw [layerCorner, (hbox β _ hz).1]
      exact x.2.1
    exact ⟨⟨x.1, hlc, (hbox β _ hz).2⟩, (hπ' β _ x).2 rfl⟩
  have hf'0 : ∀ β y, π β y = none → h' β y = 0 := fun β y hy ↦ by
    by_contra hne
    have hne' : coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1 ≠ 0 := hne
    have hc := coverCutoff_ne_zero_patch hΩ hM hϱ (hDm β).2 (hmarg _ (hDm β).1) hne'
    have key : ∀ p, layer k (Ωl β) p = layer k (fun n ↦ Ω n ∩ torusBox (β.1.2 - fun _ ↦
        (patchRadius L M A β.1.1 n : ZMod (towerSize L N k))) (2 * patchRadius L M A β.1.1 n)) p :=
      fun p ↦ by rw [hΩl' β]
    have hlay : layer k (Ωl β) y.1.1 = layer k Ω y.1.1 := (key _).trans hc.2.1
    have hgc : layerCorner L k Ω y.1.1 = y.1.1 := by
      rw [layerCorner, ← hlay]
      exact y.2.1
    rw [(hπ' β y ⟨y.1, hgc, mem_univ _⟩).2 rfl] at hy
    exact Option.some_ne_none _ hy
  have hrow : ∀ (β : D) (x : CornerIndex L k Ω univ κ), x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) →
      ∀ s, Q x.1 s = Ql β x.1 s := fun β x hx s ↦
    Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq hgeom (hgeoml β) Φ x.2.1
      (hbox β _ hx).1.symm s
  have hσt : ∀ β t, ∃ s, σ β t = some s := fun β t ↦ ⟨⟨t.1, mem_univ _⟩, (hσ' β t _).2 rfl⟩
  have hK : ∀ β y w x z, π β y = some x → π β w = some z → e β x ≠ 0 → h β z ≠ 0 →
      Kg β x z = K' β y w := fun β y w x z hyx hwz hex hfz ↦ by
    have hx : x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
        ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) := by
      by_contra hn
      exact hex (by simp only [e]; exact ite_eq_right hn)
    have hz := hcut β _ hfz
    simp only [Kg, K', cornerGreenSq, Matrix.nonsing_inv_eq_ringInverse]
    refine mul_chartInverse_mul_chartInverse_mul_conjTranspose_apply (σ β) (hσt β) _ _ _
      (fun t s hts ↦ ?_) (fun t s hts ↦ ?_)
    · simp only [averageOn, submatrix_apply]
      rw [(hσ' β t s).1 hts, ← (hπ' β y x).1 hyx]
      exact hrow β x hx t.1
    · simp only [averageOn, submatrix_apply]
      rw [(hσ' β t s).1 hts, ← (hπ' β w z).1 hwz]
      exact hrow β z hz t.1
  exact mul_sum_cutoffDiagonal_mul_chartInverse_mul_cutoffDiagonal_eq π _ hK' hpart hf' hf'0 he'
    he heπ hK

open Matrix Parametrix PEquiv SimpleGraph in
/-- **(3.95) of T. Bałaban, CMP 99 (1985), 389, p. 411, under the hypotheses of Theorem 3.9, for
every uniformly averaging frame family** (the abstract form of
`Multiscale.exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq`; the plaquette class in the
place of (3.35)): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`,
`C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`, `a > 0` there are a separation `ϱc` and
`ε₂ > 0` such that, under the hypotheses of the carrier statement and `Ng ≤ L N`, the local coarse
operators `K'_□` of the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U` are invertible and
`K C₀ = 1 + ∑ (1 - □̃) K h C h + ∑ □̃ (K - Kᵍ) h C h + ∑ res (⁅□̃ K'_□, h⁆ C_□ h) ext`. The
carrier's proof, with
`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le` and
`Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq` at the frame `Φ N k F U`. -/
theorem IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ ϱc ε₂ : ℝ, 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < M → M ∣ N → 2 * M ≤ N →
      8 * Fintype.card ι * M ≤ ϱ * L → ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M →
      M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      (∀ j ≤ k, 2 * patchRadius L M A j 0 ≤ towerSize L N k) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (D : Finset (ℕ × (ι → ZMod (towerSize L N k)))),
      D = (range (k + 1) ×ˢ univ).filter (fun β ↦ β.2 ∈ coverCentres L N k M Ω β.1) →
      ∀ (Ωl : D → ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ β n, Ωl β n = Ω n ∩
        torusBox (β.1.2 - fun _ ↦ (patchRadius L M A β.1.1 n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A β.1.1 n)) →
      ∀ (π : ∀ β, CornerIndex L k (Ωl β) (Ωl β 0) κ ≃. CornerIndex L k Ω univ κ),
      (∀ β, π β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
      ∀ (σ : ∀ β, {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωl β 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      (∀ β, σ β = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm) →
    let Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N k F U (layer k Ω c) x)
    let Ql := fun β : D ↦ cellKernelMatrix L k (Ωl β)
      (fun c x ↦ Φ N k F U (layer k (Ωl β) c) x)
    let K' := fun β : D ↦ cornerGreenSq (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l))) (Ql β) a
    let Kg := fun β : D ↦ averageOn univ L k Ω Q *
      (chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a) *
        chartInverse (σ β) (multiscaleOperatorOn (Ωl β 0) L k (Ωl β) (fun l ↦ ρ (φ (U l)))
          (Ql β) a)) *
      (averageOn univ L k Ω Q)ᴴ
    let h := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ coverCutoff L N k M Ω β.1.1 β.1.2 x.1.1
    let e := fun (β : D) (x : CornerIndex L k Ω univ κ) ↦ if x.1.1 ∈ torusBox (β.1.2 - fun _ ↦
      ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1))) then
      (1 : ℝ) else 0
    let h' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦
      coverCutoff L N k M Ω β.1.1 β.1.2 y.1.1
    let e' := fun (β : D) (y : CornerIndex L k (Ωl β) (Ωl β 0) κ) ↦ if y.1.1 ∈ torusBox (β.1.2 -
      fun _ ↦ ((2 * (M * L ^ β.1.1) : ℕ) : ZMod (towerSize L N k))) (2 * (2 * (M * L ^ β.1.1)))
      then (1 : ℝ) else 0
    (∀ β, IsUnit (K' β)) ∧
    cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
        ∑ β, cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) =
      1 + ∑ β, (1 - cutoffDiagonal (e β)) * cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, cutoffDiagonal (e β) * (cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l))) Q a - Kg β) *
          cutoffDiagonal (h β) * chartInverse (π β) (K' β) * cutoffDiagonal (h β) +
        ∑ β, ((π β).symm.toMatrix : Matrix _ _ ℂ) * (⁅cutoffDiagonal (e' β) * K' β,
          cutoffDiagonal (h' β)⁆ * Ring.inverse (K' β) * cutoffDiagonal (h' β)) *
          ((π β).toMatrix : Matrix _ _ ℂ) := by
  obtain ⟨B₀, b, ϱc, ε₂, -, -, hε₂, H⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq_inter_patchBox_le hγ hε₁ hC₀ hCρ hρ hL ha
  refine ⟨ϱc, ε₂, hε₂, fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM hMN hN hϱ8 hϱ hA hM' hM₀N hM₀M hM₀A
    hmarg F hF U ε hε hεε hU D hD Ωl hΩl π hπ σ hσ ↦ ?_⟩
  intro Q Ql K' Kg h e h' e'
  have hK' : ∀ β, IsUnit (K' β) := fun β ↦ by
    have hβ := β.2
    simp only [hD, mem_filter, mem_product, mem_range, mem_univ, and_true] at hβ
    exact (H N k M M₀ A ϱ Ω hΩ h0 hNg hϱ hA hM' hM₀N hM₀M hM₀A β.1.1 β.1.2
      (mem_coverCentres.1 hβ.2).1 (hmarg _ (Nat.lt_succ_iff.1 hβ.1)) F hF U ε hε hεε hU (Ωl β)
      (funext (hΩl β))).1
  exact ⟨hK', Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq hΩ h0 hM hMN hN hϱ8
    hM₀N hM₀M hM₀A hmarg (Φ N k F U) (fun l ↦ ρ (φ (U l))) a D hD Ωl hΩl π hπ σ hσ hK'⟩

/-- **With a frame kernel read at the layer the layer of the row suffices** (the generic form of
`Multiscale.multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq`): for every frame `Φ j x`
and every unitary field `U`, the kernels `fun c z ↦ Φ (layer k Ω c) z` read the geometry only
through the layer of the cell, so two multiscale geometries giving `x` the same layer give the
same row `x` of `Dᴴ D + Qᴴ W Q` (`Multiscale.multiscaleOperator_apply_eq_of_layer_eq`). -/
theorem Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq {n : ℕ} [NeZero n] {k : ℕ}
    {Ω Ω' : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (hgeom' : IsMultiscaleGeometry L k Ω')
    (Φ : ℕ → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) {x : (ι → ZMod n) × κ} (hx : layer k Ω x.1 = layer k Ω' x.1)
    (y : (ι → ZMod n) × κ) :
    multiscaleOperator L k Ω U (cellKernelMatrix L k Ω (fun c z ↦ Φ (layer k Ω c) z)) a x y =
      multiscaleOperator L k Ω' U
        (cellKernelMatrix L k Ω' (fun c z ↦ Φ (layer k Ω' c) z)) a x y := by
  have hlc := (Multiscale.layerCorner_eq_and_layer_layerCorner_eq_of_layer_eq hgeom hgeom' hx).2
  refine Multiscale.multiscaleOperator_apply_eq_of_layer_eq hgeom hgeom' U _ _ a hx
    (fun z _ ↦ ?_) y
  simp only [hlc]

/-- **The row agreement of the localized and the global operators for a frame kernel read at the
layer** (T. Bałaban, CMP 99 (1985), 389, pp. 408–409; the generic form of
`Multiscale.multiscaleOperator_inter_patchBox_apply_eq`): for a domain sequence `Ω`, a centre `c`
on the grid of side `M L^j`, `M₀ ∣ N`, `M₀ L ∣ M`, `M₀ ∣ A` and the margin `2 r₀ ≤ L^k N`, at
every site `x` of the common box `W = c + [-4ML^j, 4ML^j)^ι` outside `Ω_{j+2}` the rows `x` of
the operators `Dᴴ D + Qᴴ W Q` with the kernels `fun b z ↦ Φ (layer k Ω b) z` of any frame `Φ`,
for the localized sequence `Ω_n ∩ B_n` and for `Ω`, agree, for every unitary field and
coupling. -/
theorem Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq {N k M : ℕ} [NeZero L]
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω)
    {M₀ A j : ℕ} (hM₀N : M₀ ∣ N) (hM₀M : M₀ * L ∣ M) (hM₀A : M₀ ∣ A)
    {c : ι → ZMod (towerSize L N k)} (hc : ∀ ν, M * L ^ j ∣ (c ν).val)
    (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    (Φ : ℕ → (ι → ZMod (towerSize L N k)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (U : LatticeLink (ι → ZMod (towerSize L N k)) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (a : ℝ) {x : (ι → ZMod (towerSize L N k)) × κ}
    (hx : x.1 ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j))))
    (hx' : j + 2 ≤ k → x.1 ∉ Ω (j + 2)) (y : (ι → ZMod (towerSize L N k)) × κ) :
    multiscaleOperator L k (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n)) U
      (cellKernelMatrix L k (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n))
        (fun b z ↦ Φ (layer k (fun n ↦ Ω n ∩ torusBox
          (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) b) z)) a x y =
      multiscaleOperator L k Ω U
        (cellKernelMatrix L k Ω (fun b z ↦ Φ (layer k Ω b) z)) a x y :=
  Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq
    (isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hc h0).isMultiscaleGeometry
    hΩ.isMultiscaleGeometry Φ U a (layer_inter_patchBox_eq hΩ h0 hx hx') y

open Matrix Parametrix PEquiv SimpleGraph in
/-- **One piece of the parametrix of `G'` at a cube of `𝒟`, for the change of domain, for every
uniformly averaging frame family** (T. Bałaban, CMP 99 (1985), 389, (3.87) and (3.97); the abstract
form of `Multiscale.exists_ringInverse_mul_coverBump_sq_sub_eq`, the plaquette class in the place
of (3.35)): if `Φ` is uniformly averaging at `(Ng, a, γ, ε₁, ϱ₁, C₀)` with `γ, ε₁ > 0`, then for
`L ≥ 2`, `a > 0` there are a separation `ϱc` and `ε₂ > 0` (here `ϱ₁` and `ε₁`) such that, under
the hypotheses of the carrier statement and `Ng ≤ L N`, the global operator `Δ` and the local one
`Δ_□` of the kernel of `Φ` at the represented field `ρ ∘ φ ∘ U` are invertible and
`Δ⁻¹ χ² - χ Gₑ χ = Δ⁻¹ ⁅χ, Δ⁆ Gₑ χ` for the bump `χ` of radius `6 M L^j` of the cube. The carrier's
proof, with the family's cell averages and
`Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq` at the frame `Φ N k F U`. -/
theorem IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq
    [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Ng : ℕ} {a γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L Ng φ ρ a γ ε₁ ϱ₁ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ ϱc ε₂ : ℝ, 0 < ε₂ ∧
    ∀ (N k M M₀ A : ℕ) [NeZero N] (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k))),
      IsDomainSequence L N k M ϱ Ω → Ω 0 = univ → Ng ≤ L * N → 0 < M →
      13 * Fintype.card ι * M * L < ϱ →
      ϱc ≤ ϱ → ϱc ≤ 2 * A → ϱc ≤ M → M₀ ∣ N → M₀ * L ∣ M → M₀ ∣ A →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N k)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (j : ℕ), j ≤ k → 2 * patchRadius L M A j 0 ≤ towerSize L N k →
      ∀ c ∈ coverCentres L N k M Ω j,
      ∀ (Ωc : ℕ → Finset (ι → ZMod (towerSize L N k))), (∀ n, Ωc n = Ω n ∩
        torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
          (2 * patchRadius L M A j n)) →
      ∀ (σ : {x : (ι → ZMod (towerSize L N k)) × κ // x.1 ∈ Ωc 0} ≃.
        {x : (ι → ZMod (towerSize L N k)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}),
      σ = (ofInjOn Subtype.val univ Subtype.val_injective.injOn).trans
        (ofInjOn Subtype.val univ Subtype.val_injective.injOn).symm →
    let Δ := multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun b z ↦ Φ N k F U (layer k Ω b) z)) a
    let Δl := multiscaleOperatorOn (Ωc 0) L k Ωc (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ωc (fun b z ↦ Φ N k F U (layer k Ωc b) z)) a
    let χ := fun x : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))} ↦ coverBump (6 * (M * L ^ j)) c x.1.1
    IsUnit Δ ∧ IsUnit Δl ∧
    Ring.inverse Δ * (cutoffDiagonal χ * cutoffDiagonal χ) -
        cutoffDiagonal χ * chartInverse σ Δl * cutoffDiagonal χ =
      Ring.inverse Δ * ⁅cutoffDiagonal χ, Δ⁆ * chartInverse σ Δl * cutoffDiagonal χ := by
  refine ⟨ϱ₁, ε₁, hε₁, fun N k M M₀ A _ ϱ Ω hΩ h0 hNg hM hϱ13 hϱ hA hM' hM₀N hM₀M hM₀A F hF U ε
    hε hεε hU j hjk hmarg c hc Ωc hΩc σ hσ ↦ ?_⟩
  intro Δ Δl χ
  have hL0 : 0 < L := NeZero.pos L
  have hLR1 : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hgeom := hΩ.isMultiscaleGeometry
  have hΩc' : Ωc = fun n ↦ Ω n ∩ torusBox (c - fun _ ↦
      (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n) :=
    funext hΩc
  have hgrid := (mem_coverCentres.1 hc).1
  have hDS : IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) Ωc := by
    rw [hΩc']
    exact isDomainSequence_inter_patchBox hΩ hM₀N hM₀M hM₀A hgrid hmarg
  obtain ⟨o, ho, ho'⟩ : ∃ o : List ι, o.Nodup ∧ ∀ μ, μ ∈ o :=
    ⟨(univ : Finset ι).toList, Finset.nodup_toList _, fun μ ↦ Finset.mem_toList.2 (mem_univ μ)⟩
  -- the global operator
  have hsepg : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ω j', ∀ y ∈ Ω (j' + 1), ϱ₁ * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y := fun j' hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hϱ (by positivity))
      (hΩ.separated_of_one_le j' hj hjk x hx y hy)
  have hQ := (hΦ N k k Ω hgeom le_rfl hNg hsepg o ho ho' F hF U ε hε hεε hU).2
  have hΔ : IsUnit Δ := isUnit_multiscaleOperatorOn_of_isCellAverage hgeom ha.le hγ hQ univ
  -- the local operator
  have hsepl : ∀ j', 1 ≤ j' → j' < k → ∀ x ∉ Ωc j', ∀ y ∈ Ωc (j' + 1), ϱ₁ * (L : ℝ) ^ j' <
      (addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N k)))).dist x y := fun j' hj hjk x hx y hy ↦
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_min hϱ (le_min hA hM')) (by positivity))
      (hDS.separated_of_one_le j' hj hjk x hx y hy)
  have hUl : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε / layerScale L k Ωc p.site ^ 2 := fun p ↦ by
    rw [hΩc']
    exact (hU p).trans (div_le_div_of_nonneg_left hε (pow_pos (layerScale_pos hL0 _) 2)
      (pow_le_pow_left₀ (layerScale_pos hL0 _).le (pow_le_pow_right₀ hLR1
        (Nat.findGreatest_mono_left (fun n hn ↦ (mem_inter.1 hn).1) k)) 2))
  have hQl := (hΦ N k k Ωc hDS.isMultiscaleGeometry le_rfl hNg hsepl o ho ho' F hF U ε hε hεε
    hUl).2
  have hΔl : IsUnit Δl :=
    isUnit_multiscaleOperatorOn_of_isCellAverage hDS.isMultiscaleGeometry ha.le hγ hQl (Ωc 0)
  -- the bump lives in the common box, inside `B₀`, where the rows agree
  have hm0 : 0 < M * L ^ j := Nat.mul_pos hM (pow_pos hL0 _)
  have hr₀ : 5 * (M * L ^ j) ≤ patchRadius L M A j 0 := by
    simp only [patchRadius, Nat.zero_le, ↓reduceIte]
    omega
  have hW : ∀ x : {x : (ι → ZMod (towerSize L N k)) × κ //
      x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N k)))}, χ x ≠ 0 →
      x.1.1 ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (4 * (M * L ^ j))) := fun x hx ↦ by
    rw [mem_torusBox_iff_val]
    intro μ
    have h5 : 5 * circleDist (x.1.1 μ - c μ) < 3 * (6 * (M * L ^ j)) := by
      by_contra h'
      exact hx (coverBump_eq_zero_of_le (by omega) (not_lt.1 h'))
    simpa only [Pi.sub_apply] using val_sub_sub_lt_of_circleDist_lt (x := x.1.1 μ) (c := c μ)
      (r := 4 * (M * L ^ j)) (by omega)
  have hlay : ∀ z ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j))), j + 2 ≤ k → z ∉ Ω (j + 2) := fun z hz hjk2 hz2 ↦ by
    have h1 := hΩ.layer_le_add_one_of_mem_torusBox hM hϱ13 hjk hc (by omega) hz
      (h0 ▸ mem_univ z) (by simp [torusNatDist])
    have h2 : j + 2 ≤ layer k Ω z := Nat.le_findGreatest hjk2 hz2
    omega
  have hrow : ∀ x, χ x ≠ 0 → ∃ y, σ y = some x ∧
      ∀ w, Δl y w = (Δ * σ.symm.toMatrix : Matrix _ _ ℂ) x w := by
    intro x hx
    have hxW := hW x hx
    have hxB : x.1.1 ∈ Ωc 0 := by
      rw [hΩc 0, h0]
      exact mem_inter.2 ⟨mem_univ _, torusBox_sub_subset (by omega) (by omega) _ hxW⟩
    refine ⟨⟨x.1, hxB⟩, ?_, fun w ↦ ?_⟩
    · rw [hσ]
      exact ofInjOn_val_trans_symm_eq_some_iff.2 rfl
    · have hw : σ w = some ⟨w.1, mem_univ _⟩ := by
        rw [hσ]
        exact ofInjOn_val_trans_symm_eq_some_iff.2 rfl
      rw [mul_toMatrix_symm_apply, hw]
      simp only [Δl, Δ, multiscaleOperatorOn, submatrix_apply]
      have key := Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq hΩ hM₀N hM₀M hM₀A
        hgrid hmarg (Φ N k F U) (fun l ↦ ρ (φ (U l))) a hxW (hlay _ hxW) w.1
      rw [← hΩc'] at key
      exact key
  have hloc := cutoffDiagonal_mul_mul_chartInverse_mul_cutoffDiagonal σ hΔl hrow
  exact ⟨hΔ, hΔl, ringInverse_mul_cutoffDiagonal_mul_self_sub_eq hΔ hloc⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_sum_map_norm_one_sub_mul_chartInverse_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₁, r₁, t₀, ϱc, ε₂, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₁, r₁, t₀, ϱc, ε₂, h0, h1, h2, h3, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le`
(its statement verbatim, by `type_of%`) at the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_weightedRowNorm_sum_one_sub_mul_coverCutoff_chartInverse_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₁, r₁, t₀, ϱc, ε₂, h0, h1, h2, h3, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₁, r₁, t₀, ϱc, ε₂, h0, h1, h2, h3, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le`
(its statement verbatim, by `type_of%`) at the (0.4) instance. -/
example :
    type_of% @Multiscale.exists_weightedRowNorm_sum_map_norm_lie_coverCutoff_chartInverse_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₃, t₀, ϱc, ε₂, h0, h1, h2, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₃, t₀, ϱc, ε₂, h0, h1, h2, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_weightedRowNorm_sum_lie_coverCutoff_chartInverse_le := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨c₃, t₀, ϱc, ε₂, h0, h1, h2, H⟩ :=
    hΦ.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨c₃, t₀, ϱc, ε₂, h0, h1, h2, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq` (its
statement verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.cellKernelMatrix_gaugeAverageKernel_apply_eq_of_layer_eq := by
  intro ι _ _ κ _ _ L N K k _ _ Ω Ω' hgeom hgeom' F U r hr hlr y
  exact Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq hgeom hgeom'
    (fun j x ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j x) hr hlr y

/-- The carrier's `Multiscale.cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` (its statement
verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq := by
  intro ι _ _ κ _ _ L N k M _ _ ϱ Ω hΩ h0 hM hMN hN hϱ M₀ A hM₀N hM₀M hM₀A hmarg F U a D hD Ωl hΩl
    π hπ σ hσ
  have h := Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq hΩ h0 hM hMN hN hϱ
    hM₀N hM₀M hM₀A hmarg (fun j x ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N
      k F U j x) U a D hD Ωl hΩl π hπ σ hσ
  exact h

/-- The carrier's `Multiscale.exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq` (its
statement verbatim, by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_cornerGreenSq_mul_sum_coverCutoff_chartInverse_eq := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  have hC₀ : (0 : ℝ) ≤ 1 * gaugeAverageConst (Fintype.card ι) * L ^ 2 :=
    mul_nonneg (mul_nonneg zero_le_one (by unfold gaugeAverageConst; positivity)) (by positivity)
  obtain ⟨ϱc, ε₂, h0, H⟩ :=
    hΦ.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq hγ hε₁ hC₀ zero_le_one
      (fun _ ↦ (one_mul _).ge) hL ha
  exact ⟨ϱc, ε₂, h0, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0
    (Nat.zero_le _)⟩

/-- The carrier's `Multiscale.multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq` (its
statement verbatim, by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.multiscaleOperator_gaugeAverageKernel_apply_eq_of_layer_eq := by
  intro ι _ _ k κ _ _ L N K _ _ Ω Ω' hgeom hgeom' F U a x hx y
  have h := Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq hgeom hgeom'
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N K F U j z) U a hx y
  exact h

/-- The carrier's `Multiscale.multiscaleOperator_inter_patchBox_apply_eq` (its statement verbatim,
by `type_of%`) at the frame `contourFrame` of the (0.4) instance. -/
example : type_of% @Multiscale.multiscaleOperator_inter_patchBox_apply_eq := by
  intro ι _ _ κ _ _ L N k M _ _ ϱ Ω hΩ M₀ A j hM₀N hM₀M hM₀A c hc h0 F U a x hx hx' y
  have h := Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq hΩ hM₀N hM₀M hM₀A hc h0
    (fun j z ↦ contourFrame (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N k F U j z) U a hx
    hx' y
  exact h

/-- The carrier's `Multiscale.exists_ringInverse_mul_coverBump_sq_sub_eq` (its statement verbatim,
by `type_of%`) at the (0.4) instance. -/
example : type_of% @Multiscale.exists_ringInverse_mul_coverBump_sq_sub_eq := by
  intro ι _ _ κ _ _ _ L _ hL a ha
  obtain ⟨γ, ε₁, ϱ, hγ, hε₁, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι)
    (MonoidHom.id (unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) zero_le_one
    (fun _ ↦ (one_mul _).ge) hL ha
  obtain ⟨ϱc, ε₂, h0, H⟩ := hΦ.exists_ringInverse_mul_coverBump_sq_sub_eq hγ hε₁ hL ha
  exact ⟨ϱc, ε₂, h0, fun N k M M₀ A _ ϱ Ω hΩ h0 ↦ H N k M M₀ A ϱ Ω hΩ h0 (Nat.zero_le _)⟩

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_one_sub_mul_chartInverse_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_one_sub_mul_cutoff_chartInverse_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_norm_lie_cutoff_chartInverse_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_weightedRowNorm_sum_lie_cutoff_chartInverse_le

/-- info:
'LatticeGauge.Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.cellKernelMatrix_frame_apply_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.cornerGreenSq_frame_mul_sum_coverCutoff_chartInverse_eq

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_cornerGreenSq_mul_sum_cutoff_chartInverse_eq

/-- info:
'LatticeGauge.Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleOperator_frame_apply_eq_of_layer_eq

/-- info:
'LatticeGauge.Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.multiscaleOperator_frame_inter_patchBox_apply_eq

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_ringInverse_mul_coverBump_sq_sub_eq
