/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverageNear

/-!
# The Landau projection at an averaging kernel, from the plaquettes near the layers

The bounds of `MultiscaleAveragingFrameLandau` for one kernel at one field: the kernel is an
averaging kernel at the field and an averaging of the cells, and the plaquettes are small within
`rP ℓ(y)` of the sites `y` of positive layer only.

* `exists_isUnit_and_norm_inv_cornerGreenSq_le_of_near`: the entry decay of `(Q' G'² Q'*)⁻¹`;
* `exists_blockSchurNorm_landauProjection_le_of_near`: the block Schur bound of the projection
  term `ℓ X (1 - R) Xᴴ ℓ` of the `1`-form operator.
-/

@[expose] public section

open Real Finset Matrix

namespace LatticeGauge

open Multiscale Abelian

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

open scoped ComplexOrder in
/-- **Coarse-inverse entry decay at an averaging kernel, from the plaquettes near the positive
layers**: `IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq` for a kernel
`Φ N K F U` that is an averaging kernel within `C₀ ε` of the axial cell sum and an averaging of the
cells at `(a, γ)` at the field, with the plaquettes within `rP ℓ(y)` of a site `y` of positive
layer only, `rP ≥ d`. -/
theorem exists_isUnit_and_norm_inv_cornerGreenSq_le_of_near [NeZero L] (φ : G →* unitary B)
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    ∃ B₀ β ϱ₀ ε₂ : ℝ, 0 ≤ B₀ ∧ 0 < β ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool)))
        (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      ∀ rP : ℝ, (Fintype.card ι : ℝ) ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
        (C₀ * ε) →
      IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a γ →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      IsUnit (cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a) ∧
      ∀ i j : CornerIndex L k Ω S κ,
      ‖(cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
        B₀ * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1)) := by
  classical
  cases isEmpty_or_nonempty κ
  · refine ⟨0, 1, 0, 1, le_rfl, zero_lt_one, zero_lt_one,
      fun N K _ k Ω _ _ o _ _ F U ε _ _ rP _ _ _ _ S _ ↦ ?_⟩
    have : IsEmpty (CornerIndex L k Ω S κ) := inferInstance
    exact ⟨(isUnit_iff_isUnit_det _).2 (by simp), fun i ↦ isEmptyElim i.1.2⟩
  obtain ⟨B₀, β, ϱ₂, hB, hβ, hinv⟩ :=
    exists_norm_inv_cornerGreenSq_apply_le_of_lower (ι := ι) (κ := κ) (L := L)
      (by omega) ha hγ (4 + a)
  refine ⟨B₀, β, ϱ₂, min (1 / (Cρ + 1)) (1 / (16 * (C₀ + 1))), hB, hβ,
    by positivity, fun N K _ k Ω hgeom hsep o ho ho' F U ε hε hε₀ rP hrP hU hM hQ S hS ↦ ?_⟩
  have hδ : C₀ * ε ≤ 1 / 16 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < 16 * (C₀ + 1))).1
      (hε₀.trans (min_le_right _ _))
    nlinarith only [hh, hε]
  have hδ₀ : 0 ≤ C₀ * ε := mul_nonneg hC₀ hε
  have hρε : Cρ * ε ≤ 1 := by
    have hh := (le_div_iff₀ (by positivity : (0 : ℝ) < Cρ + 1)).1
      (hε₀.trans (min_le_left _ _))
    nlinarith only [hh, hε]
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
  have hcorner : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ 1 / layerScale L k Ω c ^ 2 :=
    fun c hc p hp ↦
      (norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_inCornerBox_of_near hgeom hrP hV hc
        hp).trans (div_le_div_of_nonneg_right hρε (sq_nonneg _))
  have hcoef : cornerLowerConst (Fintype.card ι) (4 + a) a ≤
      (1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) * cornerLowerConst (Fintype.card ι) 1 a := by
    have h₁ := cornerLowerConst_add_le_half (d := Fintype.card ι) Fintype.card_pos ha.le
    have h₂ : 1 / 2 ≤ 1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2 := by nlinarith only [hδ, hδ₀]
    have hc : 0 ≤ cornerLowerConst (Fintype.card ι) 1 a := by
      unfold cornerLowerConst
      positivity
    nlinarith only [h₁, mul_le_mul_of_nonneg_right h₂ hc]
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho'
    (by norm_num : (0 : ℝ) ≤ 1) hcorner hM hδ₀ (by nlinarith only [hδ, hδ₀]) ha hγ hQ S hS
  have hfactor : 0 < 1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2 := by nlinarith only [hδ, hδ₀]
  have hCG : IsUnit (cornerGreen S L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a) := by
    apply isUnit_of_sum_mul_norm_sq_le (Γ := fun b ↦
      (1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) /
        (36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2) + a)) *
        layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2))
    · intro b
      have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le b.1.1
      positivity
    · intro v
      convert hlow v using 1
      apply sum_congr rfl
      intro i _
      ring
  have hX : Function.Injective ((multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)))ᴴ).mulVec
      := by
    intro v w he
    apply (mulVec_injective_iff_isUnit.2 hCG)
    change (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) *
      (multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)))ᴴ) *ᵥ v =
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) *
      (multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)))ᴴ) *ᵥ w
    simpa only [← mulVec_mulVec] using congrArg
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))).mulVec he
  have hG : ((multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹)ᴴ =
      (multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ :=
    ((isHermitian_multiscaleOperator (L := L) (k := k) (Ω := Ω)
      (U := fun l ↦ ρ (φ (U l)))
      (Q := cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) (a := a)).submatrix
        Subtype.val).inv.eq
  have hgram : ((multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)))ᴴ)ᴴ *
      ((multiscaleOperatorOn S L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)))ᴴ) =
      cornerGreenSq S L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, hG]
    simp only [cornerGreenSq, Matrix.mul_assoc]
  refine ⟨?_, fun i j ↦ ?_⟩
  · rw [← hgram]
    exact (isUnit_iff_isUnit_det _).2 (PosDef.conjTranspose_mul_self _ hX).det_pos.ne'.isUnit
  refine hinv (towerSize L N K) k Ω (fun l ↦ ρ (φ (U l))) _ hgeom hQ hsep S (fun v ↦ ?_) i j
  refine (sum_le_sum fun b _ ↦ ?_).trans (hlow v)
  calc
    _ ≤ ((1 - 4 * (C₀ * ε) - (C₀ * ε) ^ 2) * cornerLowerConst (Fintype.card ι) 1 a) *
        layerScale L k Ω b.1.1 ^ (Fintype.card ι + 2) * ‖v b‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef
        (pow_nonneg (layerScale_pos hgeom.one_le _).le _)) (sq_nonneg _)
    _ = _ := by dsimp only [cornerLowerConst]; ring

open scoped Matrix.Norms.L2Operator in
/-- **The projection term at an averaging kernel, from the plaquettes near the positive layers**:
`IsUniformAveragingFrame.exists_blockSchurNorm_landauProjection_le` (its first bound,
`𝒩_ν(ℓ X (1 - R) Xᴴ ℓ) ≤ (c_g L κ_ν)² c_K κ_ν`) for a kernel `Φ N K F U` that is an averaging
kernel within `C₀ ε` of the axial cell sum and an averaging of the cells at `(a, γ)` at the field,
with the plaquettes within `rP ℓ(y)` of a site `y` of positive layer only, `rP ≥ d`. -/
theorem exists_blockSchurNorm_landauProjection_le_of_near [NeZero L] (φ : G →* unitary B)
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    (Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) :
    ∃ c_g c_K lam lamK ϱK εK : ℝ, 0 ≤ c_g ∧ 0 ≤ c_K ∧ 0 < lam ∧ 0 < lamK ∧ 1 < ϱK ∧ 0 < εK ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → ∀ ϱ : ℝ, ϱK ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (F : (ι → ℤ) → Finset (List (ι × Bool)))
        (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εK →
      ∀ rP : ℝ, (Fintype.card ι : ℝ) ≤ rP →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∃ y, 0 < layer k Ω y ∧ torusDist p.site y ≤ rP * layerScale L k Ω y) →
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      IsAveragingKernel o L k Ω (fun l ↦ ρ (φ (U l))) (fun c x ↦ Φ N K F U (layer k Ω c) x)
        (C₀ * ε) →
      IsCellAverage L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a γ →
      ∀ ν : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → Real.log L / (ϱ - 1) ≤ ν →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω))
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ layerCorner L k Ω b.1.1)
          (diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ)) *
            (torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val *
            (1 - multiscaleLandauProjection S L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a) *
            ((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} →
                (ι → ZMod (towerSize L N K)) × κ))ᴴ *
            diagonal (fun b : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
              (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
        (c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) := by
  obtain ⟨B₀, β, ϱJ, ε₂, hB₀, hβ, hε₂, hJ⟩ :=
    exists_isUnit_and_norm_inv_cornerGreenSq_le_of_near (κ := κ) φ Φ hC₀ hCρ hρ hL ha hγ
  obtain ⟨εm, hεm, hεm1, hs⟩ :=
    exists_multiscaleError_lt_one (Fintype.card ι) (Fintype.card κ) a γ
  have hs1 : 0 < 1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ εm := by linarith
  have hK0 : 0 ≤ (Fintype.card κ : ℝ) ^ 2 * B₀ := mul_nonneg (sq_nonneg _) hB₀
  refine ⟨Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * εm ^ 2 / γ)) *
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ εm)⁻¹ *
      Real.exp (4 * Fintype.card ι * εm) / Real.sqrt γ, (Fintype.card κ : ℝ) ^ 2 * B₀, εm, β,
    max ϱJ 2, ε₂, by positivity, hK0, hεm, hβ, lt_of_lt_of_le one_lt_two (le_max_right _ _),
    hε₂, fun N K _ k Ω hgeom ϱ hϱ hsep o ho ho' F U ε hε hεK rP hrP hU hM hQ ν hν hνl hνK hθ
      hcond S hS ↦ ?_⟩
  have hϱ1 : 1 < ϱ := lt_of_lt_of_le one_lt_two ((le_max_right _ _).trans hϱ)
  have hsepJ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱJ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y := fun j hj hjk x hx y hy ↦
    (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hϱ)
      (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ j)).trans_lt (hsep j hj hjk x hx y hy)
  have hP : ∀ c, blockNorm (fun i : CornerIndex L k Ω S κ ↦ i.1.1)
      (fun x : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ↦ layerCorner L k Ω x.1.1)
      (averageOn S L k Ω (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))) c c ≤
        Real.sqrt (layerScale L k Ω c ^ Fintype.card ι) :=
    fun c ↦ blockNorm_averageOn_cellKernelMatrix_le hgeom hM.norm_le S c c
  have hJe := (hJ N K k Ω hgeom hsepJ o ho ho' F U ε hε hεK rP hrP hU hM hQ S hS).2
  exact (blockSchurNorm_landauProjection_le_of_le hgeom S hν.le
    (blockSchurNorm_scale_torusDiff_inv_multiscaleOperatorOn_averageOn_le' hgeom ha.le hγ hQ S hP
      hεm.le hεm1 hs hϱ1 hsep hν hνl hθ hcond)
    (blockSchurNorm_inv_multiscaleOperatorOn_averageOn_le' hgeom ha.le hγ hQ S hP hεm.le hs hϱ1
      hsep hν hνl hθ hcond)
    (blockSchurNorm_expWeight_layerDist_le hgeom hϱ1 hsep hν (by linarith) hcond hK0
      (fun i ↦ i.2.1) (fun i ↦ i.2.1) fun c c' _ _ ↦
        blockNorm_scaled_le_of_norm_apply_mul_le _ _ hB₀ hJe c c')).1

/-- info:
'LatticeGauge.exists_isUnit_and_norm_inv_cornerGreenSq_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_isUnit_and_norm_inv_cornerGreenSq_le_of_near

/-- info:
'LatticeGauge.exists_blockSchurNorm_landauProjection_le_of_near'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_blockSchurNorm_landauProjection_le_of_near

end LatticeGauge
