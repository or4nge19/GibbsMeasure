/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameCoercive

/-!
# Coercivity of the `1`-form operator at an averaging kernel, from the plaquettes near the layers

The bounds of `MultiscaleAveragingFrameCoercive` for one kernel at one field: the kernel is an
averaging kernel at the field (not a family property), its gauge directions vanish on the sites
of layer `0`, and the plaquettes are small within `rP ℓ(y)` of the sites `y` of positive layer
only; nothing is asked of the background far from the positive layers.

* `norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox_of_near`;
* `exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near`;
* `exists_sum_mul_norm_sq_le_gaugeFixed_of_near`;
* `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_near`.
-/

@[expose] public section

open Real Finset Matrix

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

omit [DecidableEq κ] in
/-- `Multiscale.norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox` from the plaquettes
within `rP ℓ(y)` of a site `y` of positive layer, `rP ≥ d`: a cell of layer `0` has no plaquette. -/
theorem norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox_of_near {n : ℕ} [NeZero n]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {κ₀ rP : ℝ} (hrP : (Fintype.card ι : ℝ) ≤ rP)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ κ₀ / layerScale L k Ω p.site ^ 2)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {p : LatticePlaquette (ι → ZMod n) ι}
    (hp : p.InCornerBox c (L ^ layer k Ω c)) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ κ₀ / layerScale L k Ω c ^ 2 := by
  obtain ⟨j, hj, hj1, -⟩ := id hp
  have hL0 : 0 < L := hgeom.one_le
  have hpos : 0 < layer k Ω c := by
    by_contra h0
    have hl : L ^ layer k Ω c = 1 := by rw [show layer k Ω c = 0 by omega, pow_zero]
    omega
  have h1 : layerCorner L k Ω p.site = c := by
    rw [← hj]
    exact layerCorner_cornerBoxSite hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc j
  have h2 := layerScale_layerCorner hgeom p.site
  rw [h1] at h2
  have hps : ∀ ν, (p.site ν - c ν).val < L ^ layer k Ω c := fun ν ↦ by
    rw [← hj]
    simp only [cornerBoxSite, add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (j ν).2
  have hc0 : ∀ ν, (c ν - c ν).val < L ^ layer k Ω c := fun ν ↦ by
    rw [sub_self, ZMod.val_zero]
    exact pow_pos hL0 _
  have hd := torusDist_le_mul_of_val_sub_lt hps hc0
  have hcast : ((L ^ layer k Ω c - 1 : ℕ) : ℝ) ≤ layerScale L k Ω c := by
    have h := Nat.sub_le (L ^ layer k Ω c) 1
    rw [layerScale]
    exact_mod_cast h
  rw [h2]
  refine hU p ⟨c, hpos, hd.trans ?_⟩
  exact mul_le_mul hrP hcast (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hrP)

/-- **The averaging of the cells and the weighted bound of `(Q' G'² Q'*)⁻¹` at an averaging kernel,
from the plaquettes near the positive layers**: the bound of
`IsUniformAveragingFrame.exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le` for a kernel
`Φ N K F U` that is an averaging kernel at the field within `C₀ ε` of the axial cell sum, with the
plaquettes within `rP ℓ(y)` of a site `y` of positive layer only, `rP ≥ d`. -/
theorem exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near
    [NeZero L] (φ : G →* unitary B)
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {C₀ : ℝ}
    (Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [Nonempty κ] (hL : 2 ≤ L) {b : ℝ} (hb : 0 < b) :
    ∃ γb CK ϱ₀ ε₂ : ℝ, 0 < γb ∧ 0 ≤ CK ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      ∀ rP : ℝ, (Fintype.card ι : ℝ) ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
        (C₀ * ε) →
      IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b γb ∧
        ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
        IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b) ∧
        ∀ f : CornerIndex L k Ω S κ → ℂ,
          ∑ i, layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) *
              ‖((cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b)⁻¹ *ᵥ f) i‖ ^ 2 ≤
            CK * ∑ i, ‖f i‖ ^ 2 / layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4) := by
  classical
  -- a cell constant `εc ≤ 1` with a positive cell bound at the coupling `b`
  obtain ⟨εc, hεc0, hεc1, hεcs⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) b := by
    have hm : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) b := lt_min (by positivity) hb
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt hm (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hγ₀ : 0 < cellBound (Fintype.card ι) (1 / 2) b εc := cellBound_half_pos hεcs
  have hγb : 0 < cellBound (Fintype.card ι) (1 / 2) b εc / 4 := by positivity
  obtain ⟨CK, ϱ₂, hCK, -, H2⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le_of_lower (ι := ι) (κ := κ)
      (by omega : 1 ≤ L) hb hγb (4 + b)
  -- the smallness of the distance `C₀ ε` of the kernel to the axial cell sum
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ,
      s = min (1 / 16) (cellBound (Fintype.card ι) (1 / 2) b εc / (4 * b)) := ⟨_, rfl⟩
  have hs0 : 0 < s := by
    rw [hsdef]
    exact lt_min (by norm_num) (by positivity)
  have hs16 : s ≤ 1 / 16 := by
    rw [hsdef]
    exact min_le_left _ _
  have hsb : b * s ≤ cellBound (Fintype.card ι) (1 / 2) b εc / 4 := by
    have h := min_le_right (1 / 16 : ℝ) (cellBound (Fintype.card ι) (1 / 2) b εc / (4 * b))
    rw [← hsdef] at h
    calc b * s ≤ b * (cellBound (Fintype.card ι) (1 / 2) b εc / (4 * b)) :=
          mul_le_mul_of_nonneg_left h hb.le
      _ = cellBound (Fintype.card ι) (1 / 2) b εc / 4 := by field_simp
  refine ⟨cellBound (Fintype.card ι) (1 / 2) b εc / 4, CK, ϱ₂,
    min (εc / (Cρ + 1)) (s / (C₀ + 1)), hγb, hCK, lt_min (by positivity) (by positivity),
    fun N K _ k Ω hgeom hkK hsep o ho ho' F hF U ε hε hε₂ rP hrP hU hM ↦ ?_⟩
  have hsep' {r : ℝ} (hr : r ≤ ϱ₂) := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hρε : Cρ * ε ≤ εc := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1
      (hε₂.trans (min_le_left _ _))
    nlinarith only [hh, hε]
  have hδ : C₀ * ε ≤ s := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < C₀ + 1)).1
      (hε₂.trans (min_le_right _ _))
    nlinarith only [hh, hε]
  have hδ₀ : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε
  have hδ16 : C₀ * ε ≤ 1 / 16 := hδ.trans hs16
  -- the plaquettes of the represented field, on the cells
  have hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε / layerScale L k Ω p.site ^ 2 := by
    intro p hp
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU p hp) hCρ)
  have hcellc : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ εc / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦
      (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox_of_near hgeom hrP hV hc
        hp).trans
        (div_le_div_of_nonneg_right hρε (sq_nonneg _))
  have hcorner : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ 1 / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦ (hcellc c hc p hp).trans (div_le_div_of_nonneg_right hεc1 (sq_nonneg _))
  -- the kernel is an averaging of the cells at the coupling `b`
  have hsq : (C₀ * ε) ^ 2 ≤ s := by
    have h1 : (C₀ * ε) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hδ₀ hδ 2
    nlinarith only [h1, hs0, hs16]
  have hbsq : b * (C₀ * ε) ^ 2 ≤ cellBound (Fintype.card ι) (1 / 2) b εc / 4 :=
    (mul_le_mul_of_nonneg_left hsq hb.le).trans hsb
  have hQb : IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) b
      (cellBound (Fintype.card ι) (1 / 2) b εc / 4) :=
    (hM.isCellAverage hgeom ho ho' hεc0.le hcellc (θ := 1 / 2) (by norm_num) (by norm_num)
      hb.le).mono (by linarith only [hbsq])
  have hcoef : cornerLowerConst (Fintype.card ι) (4 + b) b ≤
      (1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) * cornerLowerConst (Fintype.card ι) 1 b := by
    have h₁ := cornerLowerConst_add_le_half (d := Fintype.card ι) Fintype.card_pos hb.le
    have h₂ : 1 / 2 ≤ 1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2 := by nlinarith only [hδ16, hδ₀]
    have hc : 0 ≤ cornerLowerConst (Fintype.card ι) 1 b := by
      unfold cornerLowerConst
      positivity
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ hc]
  refine ⟨hQb, fun S hS ↦ H2 (towerSize L N K) k Ω (fun l ↦ ρ (φ (U l))) _ hgeom hQb
    (hsep' le_rfl) S fun v ↦ ?_⟩
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho'
    (by norm_num : (0 : ℝ) ≤ 1) hcorner hM hδ₀ (by nlinarith only [hδ16, hδ₀]) hb hγb hQb S hS v
  refine (sum_le_sum fun i _ ↦ ?_).trans hlow
  calc
    _ ≤ ((1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) * cornerLowerConst (Fintype.card ι) 1 b) *
        layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) * ‖v i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (layerScale_pos hgeom.one_le _).le _)) (sq_nonneg _)
    _ = _ := by
      dsimp only [cornerLowerConst]
      ring

/-- **Coercivity of the gauge-fixed form at an averaging kernel, from the plaquettes near the
positive layers**: the bound of `IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_gaugeFixed` for a
kernel `Φ N K F U` that is an averaging kernel at the field within `C₀ ε` of the axial cell sum
and whose gauge directions vanish on the sites of layer `0`, with the plaquettes within `rP ℓ(y)`
of a site `y` of positive layer only, `rP ≥ 4 d L + 3`. -/
theorem exists_sum_mul_norm_sq_le_gaugeFixed_of_near [NeZero L]
    (φ : G →* unitary B)
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {C₀ : ℝ}
    (Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] [Nonempty κ] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₁ ϱ₀ ε₂ : ℝ, 0 ≤ K₁ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      ∀ rP : ℝ, 4 * (Fintype.card ι : ℝ) * L + 3 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
        (C₀ * ε) →
      (∀ μ : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) *ᵥ
          μ = 0 → ∀ x, layer k Ω x.1.1 = 0 → μ x = 0) →
      ∀ A : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
        ∑ b, (layerScale L k Ω b.1.1 ^ 2)⁻¹ * ‖A b‖ ^ 2 ≤ K₁ *
          (∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))) *ᵥ A) p‖ ^ 2 +
            ∑ x, ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) 1 *ᵥ
              (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 +
            lineAverageEnergy univ o L k Ω (fun l ↦ ρ (φ (U l))) a A) := by
  have hL1 : 1 ≤ L := one_le_two.trans hL
  -- the kernel of the frame at the coupling `1`
  obtain ⟨γM, CKM, ϱM, εM, hγM, hCKM, hεM, HM⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near φ Φ hC₀ hCρ hρ hL one_pos
  obtain ⟨ϱGM, hϱGM, hθ1M, hsM⟩ :=
    exists_one_lt_and_multiscaleError_le (Fintype.card ι) (Fintype.card κ) L 1 γM
  have hCGM : 0 ≤ greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1 γM ϱGM :=
    greenScaleConst_nonneg hγM
  set CGM : ℝ := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1 γM ϱGM
  -- the covariant cell sum at a reference cell constant `εc`
  obtain ⟨εc, hεc0, hεcs⟩ : ∃ ε : ℝ, 0 < ε ∧
      2 * (Fintype.card ι : ℝ) ^ 3 * ε ^ 2 < min (2 / (Fintype.card ι : ℝ)) 1 := by
    obtain ⟨δ, hδ, hδc⟩ := exists_pos_mul_lt
      (lt_min (by positivity) one_pos : (0 : ℝ) < min (2 / (Fintype.card ι : ℝ)) 1)
      (2 * (Fintype.card ι : ℝ) ^ 3)
    refine ⟨min δ 1, lt_min hδ one_pos, lt_of_le_of_lt ?_ hδc⟩
    have h0 : 0 ≤ min δ 1 := le_min hδ.le zero_le_one
    have h1 : min δ 1 ^ 2 ≤ δ :=
      (pow_le_of_le_one h0 (min_le_right _ _) two_ne_zero).trans (min_le_left _ _)
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  obtain ⟨CKc, ϱK, hCKc, -, hKall⟩ :=
    exists_sum_mul_norm_inv_cornerGreenSq_mulVec_sq_le ι κ hL1 one_pos hεc0.le hεcs
  have hγc : 0 < cellBound (Fintype.card ι) (1 / 2) 1 εc := cellBound_half_pos hεcs
  obtain ⟨ϱGc, hϱGc, hθ1c, hsc⟩ := exists_one_lt_and_multiscaleError_le (Fintype.card ι)
    (Fintype.card κ) L 1 (cellBound (Fintype.card ι) (1 / 2) 1 εc)
  have hCGc : 0 ≤ greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
      (cellBound (Fintype.card ι) (1 / 2) 1 εc) ϱGc := greenScaleConst_nonneg hγc
  set CGc : ℝ := greenScaleConst (Fintype.card ι) (Fintype.card κ) L 1
    (cellBound (Fintype.card ι) (1 / 2) 1 εc) ϱGc
  -- the slice constant
  have hg := layerGlueConst_nonneg (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι)
  have hp := patchConst_nonneg (Fintype.card ι) L
  have hm : (0 : ℝ) ≤ max 1 a⁻¹ := le_max_of_le_left zero_le_one
  have hcP : 0 ≤ 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹ := by positivity
  set cP : ℝ := 4 * (72 * 3 ^ Fintype.card ι *
      layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
      (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
      (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) * max 1 a⁻¹
  -- one `ε₂` for the seven smallness conditions, by continuity at `0`
  have hev : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → ∀ c : ℝ, 0 < c →
      ∀ᶠ ε in nhds (0 : ℝ), f ε < c := fun f hf h0 c hc ↦
    (hf.tendsto 0).eventually (gt_mem_nhds (by rw [h0]; exact hc))
  have ev1 := hev (fun ε ↦ ε) continuous_id rfl εM hεM
  have ev2 := hev (fun ε ↦ Cρ * ε) (by fun_prop) (by simp) εc hεc0
  have ev3 := hev (fun ε ↦ 2 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 4 * (Cρ * ε) ^ 2)
    (by fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev4 := hev (fun ε ↦ (32 * Fintype.card ι * (72 * 3 ^ Fintype.card ι *
          layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
          (4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
          (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L) *
        ((Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 +
          24 * Fintype.card ι * ((Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 2) ^ 2) +
      12 * 3 ^ Fintype.card ι * layerGlueConst (Fintype.card ι) L 4 (2 * 3 ^ Fintype.card ι) *
        ((4 + 32 * (L : ℝ) ^ 2 * (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι)) *
            (L : ℝ) ^ 2 * patchConst (Fintype.card ι) L *
            (256 * (Fintype.card ι : ℝ) ^ 3 * (L : ℝ) ^ 4 +
              192 * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card ι + 1) ^ 2 * (L : ℝ) ^ 4) +
          256 * (Fintype.card ι : ℝ) ^ 4 * (L : ℝ) ^ 6 *
            (1 + 6 * (Fintype.card ι : ℝ) ^ 2 * 36 ^ Fintype.card ι))) * (Cρ * ε) ^ 2)
    (by fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev5 := hev (fun ε ↦
      let κ₀ := Cρ * ε
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      4 * cP * (e + e'c) * CGc)
    (by dsimp only; fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev6 := hev (fun ε ↦
      let κ₀ := Cρ * ε
      let δ := C₀ * ε
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
      let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
      let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
      let δ₂ := 2 * (2 + 4 * η₁ * CGc) * (4 * cP * (e + e'c) * CGc) + 4 * η₁ * CGc
      let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
      8 * K₂ * CGM * (e + e'M) + δ₂)
    (by dsimp only; fun_prop) (by simp) (1 / 2) (by norm_num)
  have ev7 := hev (fun ε ↦
      let κ₀ := Cρ * ε
      let δ := C₀ * ε
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
      let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
      let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
      let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
      let c₁ := 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
      3 * (4 * K₂) * (e + e'M) * c₁)
    (by dsimp only; fun_prop) (by simp) (1 / 2) (by norm_num)
  obtain ⟨ε₂, ⟨⟨⟨⟨⟨⟨hc1, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩, hc7⟩, hpos⟩ :=
    ((((((((ev1.and ev2).and ev3).and ev4).and ev5).and ev6).and ev7).filter_mono
      nhdsWithin_le_nhds).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ nhdsWithin 0 _)).exists
  have hε₂ : 0 < ε₂ := hpos
  have hc1' : ε₂ < εM := hc1
  have hc2' : Cρ * ε₂ < εc := hc2
  refine ⟨(let κ₀ := Cρ * ε₂
      let δ := C₀ * ε₂
      let e := (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ 8 * κ₀ ^ 2
      let e'c := 24 * Fintype.card ι * a * ((Fintype.card ι + 1) ^ 2 * L ^ 2 * κ₀) ^ 2
      let η₁ := CGM ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKM * δ ^ 2
      let η₂ := CGc ^ 2 * (Fintype.card κ : ℝ) ^ 2 * CKc * δ ^ 2
      let K₂ := 4 * (2 + 4 * η₁ * CGc) * cP
      let e'M := 4 * e'c * (1 + η₂) + 2 * (24 * Fintype.card ι * a) * η₂
      let c₁ := 2 * CGM + 2 * CGM ^ 3 * (Fintype.card κ : ℝ) ^ 4 * CKM
      18 * (1 + c₁) * (4 * K₂) * (1 + (e + e'M) * CGM) + 3 * CGM),
    max (max (max (max (max (sliceSeparation (Fintype.card ι) L)
      (2 * ((Fintype.card ι : ℝ) + 3) * L)) ϱK) ϱGc) ϱGM) ϱM, ε₂, ?_, hε₂,
    fun N K _ k Ω o hgeom hkK h4L ho ho' ϱ hϱ hsep F hF U ε hε hεε rP hrP hU hMε hM0 A ↦ ?_⟩
  · dsimp only
    positivity
  obtain ⟨h5ϱ, hϱM⟩ := max_le_iff.1 hϱ
  obtain ⟨h4ϱ, hϱGM'⟩ := max_le_iff.1 h5ϱ
  obtain ⟨h3ϱ, hϱGc'⟩ := max_le_iff.1 h4ϱ
  obtain ⟨h2ϱ, hϱK⟩ := max_le_iff.1 h3ϱ
  obtain ⟨hϱs, hϱ'⟩ := max_le_iff.1 h2ϱ
  have hrd : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι : ℝ) * L + 3 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (one_le_two.trans hL)
    nlinarith only [this, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  -- the plaquettes at `ε₂`, and those of the represented field
  have hU₂ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
        ε₂ / layerScale L k Ω p.site ^ 2 := fun p hp ↦
    (hU p hp).trans (div_le_div_of_nonneg_right hεε (sq_nonneg _))
  have hV : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ε₂ / layerScale L k Ω p.site ^ 2 := by
    intro p hp
    have he : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
      exact (map_pathHolonomy _ (ρ.comp φ) _ _).symm
    rw [he, mul_div_assoc]
    exact (hρ _).trans (mul_le_mul_of_nonneg_left (hU₂ p hp) hCρ)
  -- the covariant cell sum of the represented field
  have hcellc : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ εc / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦
      (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox_of_near hgeom
        (le_trans hrd hrP) hV hc hp).trans
        (div_le_div_of_nonneg_right hc2'.le (sq_nonneg _))
  have hQc : IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
      (layerCellSumMatrix o L k Ω (fun l ↦ ρ (φ (U l)))) 1
      (cellBound (Fintype.card ι) (1 / 2) 1 εc) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' hεc0.le hcellc (by norm_num) (by norm_num)
      zero_le_one
  have hBc := isUnit_multiscaleOperatorOn hgeom zero_le_one hγc hQc univ
  obtain ⟨hG1c, hG2c, hG3c, -, hG5c, -⟩ := multiscaleOperatorOn_scale_bounds_le hgeom
    zero_le_one hγc hQc univ hϱGc (hsepr hϱGc') hθ1c hsc
  have hKc := fun f ↦ hKall (towerSize L N K) k Ω (fun l ↦ ρ (φ (U l))) o hgeom ho ho' hcellc
    (hsepr hϱK) univ (fun x _ ↦ mem_univ x) f
  -- the kernel of the frame at the field
  have hM : IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
      (C₀ * ε₂) := ⟨hMε.norm_le, fun c hc ↦ (hMε.near c hc).imp fun W hW x hx ↦
        (hW x hx).trans (mul_le_mul_of_nonneg_left hεε hC₀)⟩
  obtain ⟨hQM, hKMall⟩ := HM N K k Ω hgeom hkK (hsepr hϱM) o ho ho' F hF U ε₂ hε₂.le
    hc1'.le rP (le_trans hrd hrP) hU₂ hM
  obtain ⟨hKuM, hKM⟩ := hKMall univ (fun x _ ↦ mem_univ x)
  have hBM := isUnit_multiscaleOperatorOn hgeom zero_le_one hγM hQM univ
  obtain ⟨hG1M, hG2M, hG3M, hG4M, hG5M, hG6M⟩ := multiscaleOperatorOn_scale_bounds_le hgeom
    zero_le_one hγM hQM univ hϱGM (hsepr hϱGM') hθ1M hsM
  exact sum_mul_norm_sq_le_gaugeFixed_of_near_layerCellSum_of_near hgeom hL h4L ho ho' hsep hϱs
    hϱ' (mul_nonneg hCρ hε₂.le) hrP hV hc3.le hc4.le ha hCGc hCKc hBc
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hBc) hG2c hG1c hG3c hG5c hKc hQM.supp
    hQM.norm_apply_le hCGM hCKM hBM hKuM hG2M hG1M hG3M hG4M hG5M hG6M hKM
    (fun c hc ↦ hM.exists_norm_cellKernelMatrix_mulVec_sub_le hc) hM0 hc5.le hc6.le hc7.le A

attribute [local instance] instDecidableEqLevelBondRows

/-- **The `1`-form operator at an averaging kernel is bounded below, from the plaquettes near the
positive layers**: the bound of
`IsUniformAveragingFrame.exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator` under the
hypotheses of `exists_sum_mul_norm_sq_le_gaugeFixed_of_near`. -/
theorem exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_of_near [NeZero L]
    (φ : G →* unitary B)
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {C₀ : ℝ}
    (Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ K₃ ϱ₀ ε₂ : ℝ, 0 < K₃ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (o : List ι), IsMultiscaleGeometry L k Ω → k ≤ K →
      4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      ∀ rP : ℝ, 4 * (Fintype.card ι : ℝ) * L + 3 ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
        (C₀ * ε) →
      (∀ μ : {x : (ι → ZMod (towerSize L N K)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → ℂ,
        averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) *ᵥ
          μ = 0 → ∀ x, layer k Ω x.1.1 = 0 → μ x = 0) →
      ∀ v : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator univ L k Ω
            (fun l ↦ ρ (φ (U l))) (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
            (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l)))) a *ᵥ v)) := by
  cases isEmpty_or_nonempty κ
  · refine ⟨1, 0, 1, one_pos, one_pos,
      fun N K _ k Ω o _ _ _ _ _ ϱ _ _ F _ U ε _ _ rP _ _ _ _ v ↦ ?_⟩
    have : IsEmpty (BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ) :=
      ⟨fun i ↦ isEmptyElim i.1.2⟩
    simp [dotProduct]
  obtain ⟨K₀, ϱ₂, ε₂, hK₀, hε₂, H⟩ :=
    exists_sum_mul_norm_sq_le_gaugeFixed_of_near φ Φ hC₀ hCρ hρ hL ha
  obtain ⟨γa, _, ϱa, εa, hγa, _, hεa, Ha⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near φ Φ hC₀ hCρ hρ hL ha
  obtain ⟨γ1, _, ϱ1, ε1, hγ1, _, hε1, H1⟩ :=
    exists_isCellAverage_and_sum_mul_norm_inv_cornerGreenSq_le_of_near φ Φ hC₀ hCρ hρ hL one_pos
  have hK1 : (0 : ℝ) < 2 * K₀ + 1 := by linarith
  refine ⟨2 * K₀ + 1, max (max ϱ₂ ϱa) ϱ1, min (min ε₂ εa) ε1, hK1,
    lt_min (lt_min hε₂ hεa) hε1,
    fun N K _ k Ω o hgeom hkK h4L ho ho' ϱ hϱ hsep F hF U ε hε hεε rP hrP hU hM hM0 v ↦ ?_⟩
  obtain ⟨h2ϱ, hϱ1⟩ := max_le_iff.1 hϱ
  obtain ⟨hϱ2, hϱa⟩ := max_le_iff.1 h2ϱ
  have hrd : (Fintype.card ι : ℝ) ≤ 4 * (Fintype.card ι : ℝ) * L + 3 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast (one_le_two.trans hL)
    nlinarith only [this, (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
  have hsepr : ∀ {r : ℝ}, r ≤ ϱ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      r * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ) :=
    fun hr j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hr (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  -- the kernel of the frame at the couplings `a` and `1`, and its Landau projection
  obtain ⟨hQa, hKa⟩ := Ha N K k Ω hgeom hkK (hsepr hϱa) o ho ho' F hF U ε hε
    (hεε.trans ((min_le_left _ _).trans (min_le_right _ _))) rP (le_trans hrd hrP) hU hM
  obtain ⟨hQ1, hK1'⟩ := H1 N K k Ω hgeom hkK (hsepr hϱ1) o ho ho' F hF U ε hε
    (hεε.trans (min_le_right _ _)) rP (le_trans hrd hrP) hU hM
  have hBa := isUnit_multiscaleOperatorOn hgeom ha.le hγa hQa univ
  have hB1 := isUnit_multiscaleOperatorOn hgeom zero_le_one hγ1 hQ1 univ
  have hKua := (hKa univ (fun x _ ↦ mem_univ x)).1
  have hKu1 := (hK1' univ (fun x _ ↦ mem_univ x)).1
  have hRa : multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a =
      multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) 1 :=
    multiscaleLandauProjection_eq_of_ker hgeom hQa.supp hQ1.supp univ (fun x _ ↦ mem_univ _)
      hBa hKua hB1 hKu1 fun _ ↦ Iff.rfl
  have hP := isStarProjection_multiscaleLandauProjection univ hKu1
  -- the compression to `BondOn univ κ` of the lower bound of the uncompressed operator
  rw [multiscaleOneFormOperator, hRa, ← inv_mul_le_iff₀ hK1]
  refine le_trans (le_of_eq ?_) (sum_mul_norm_sq_le_re_submatrix Subtype.val_injective
    (Γ := fun x : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((2 * K₀ + 1) * layerScale L k Ω x.1.1 ^ 2)⁻¹)
    (fun w ↦ ?_) v)
  · rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [mul_inv]
    ring
  · refine le_trans ?_ (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
      ((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id (Subtype.val :
        {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → (ι → ZMod (towerSize L N K)) × κ))
      (covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))))
      (levelLineSumMatrix univ o L k Ω (fun l ↦ ρ (φ (U l))))
      (fun b : LevelBond univ L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L b.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq w).symm)
    rw [sum_mul_norm_levelLineSumMatrix_mulVec_sq]
    have hc := H N K k Ω o hgeom hkK h4L ho ho' ϱ hϱ2 hsep F hF U ε hε
      (hεε.trans ((min_le_left _ _).trans (min_le_left _ _))) rP hrP hU hM hM0 w
    have h1 : 0 ≤ ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) (fun l ↦ ρ (φ (U l))) *ᵥ w) p‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∑ x, ‖(multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) 1 *ᵥ
          (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ w)) x‖ ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have h3 : 0 ≤ lineAverageEnergy univ o L k Ω (fun l ↦ ρ (φ (U l))) a w := by
      unfold lineAverageEnergy
      refine sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_
      split_ifs
      · exact mul_nonneg (by unfold levelBondWeight; exact div_nonneg ha.le (by positivity))
          (sq_nonneg _)
      · exact le_rfl
    have hsum : ∑ x, ((2 * K₀ + 1) * layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 =
        (2 * K₀ + 1)⁻¹ * ∑ x, (layerScale L k Ω x.1.1 ^ 2)⁻¹ * ‖w x‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_inv]
      ring
    rw [hsum, inv_mul_le_iff₀ hK1]
    nlinarith [mul_nonneg hK₀ h1, mul_nonneg hK₀ h2, mul_nonneg hK₀ h3]

end LatticeGauge
