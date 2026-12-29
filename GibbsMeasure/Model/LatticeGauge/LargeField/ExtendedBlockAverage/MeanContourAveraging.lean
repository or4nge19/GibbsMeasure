/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MeanContourFrameNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.MeanContourFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeAverage

/-!
# The mean-contour frame is uniformly averaging

The mean-contour frame (`meanContourFrame`: the traceless adjoint colour of the ordered scalar
transports of T. Bałaban, CMP 99 (1985), 389, (3.19), at the averaged contour variables of CMP 109
(1987), 249, (0.10)–(0.12)) of special unitary fields on `(ℤ/L^K N)^4`, `N ≥ 2`, is a uniformly
averaging frame family on the layered plaquette class
(`eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame`): on the cell of every corner it is
within `C₀ ε` of the axial cell sum up to one unitary (the field `near`,
`eventuallyChosenAt_exists_norm_scalarTransport_sub_mul_le_of_block` with the Lipschitz bound of
the colour representation), hence an averaging of the cells (`IsAveragingKernel.isCellAverage`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField Multiscale

/-- **A unitary representation with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖` is `Cρ`-Lipschitz on the unitaries**:
`‖ρ a - ρ b‖ ≤ Cρ ‖a - b‖`. -/
theorem norm_coe_map_unitary_sub_le {E F : Type*} [NormedRing E] [StarRing E] [CStarRing E]
    [NormedRing F] [StarRing F] [CStarRing F] (ρ : unitary E →* unitary F) {Cρ : ℝ}
    (hρ : ∀ u : unitary E, ‖(ρ u : F) - 1‖ ≤ Cρ * ‖(u : E) - 1‖) (a b : unitary E) :
    ‖(ρ a : F) - ρ b‖ ≤ Cρ * ‖(a : E) - b‖ := by
  rw [CStarRing.norm_coe_unitary_sub (ρ a) (ρ b), ← map_inv, ← map_mul,
    CStarRing.norm_coe_unitary_sub a b]
  exact hρ (a * b⁻¹)

/-- **The mean-contour frame is a uniformly averaging frame family** (BR-2 (a)): for a basis `β`
of the traceless self-adjoint matrices with `tr (β a β a') = c_β δ_{a a'}`, `c_β ≠ 0`, and a weight
`a > 0`, far enough along the order of choice, for `L ≥ 2` there are `γ, ε₁ > 0`, `ϱ` and
`C₀ ≥ 0` such that the frames `meanContourFrame` of the special unitary fields on
`(ℤ/L^K N)^4` (`2 L ≤ L N`, the frame read through `SU(n) →* U(n)` and the traceless adjoint
colour) are uniformly averaging at `(2 L, a, γ, ε₁, ϱ, C₀)`. -/
theorem eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame (n : ℕ) [NeZero n]
    {κ : Type*} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {a : ℝ} (ha : 0 < a) :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ γ ε₁ ϱ C₀ : ℝ, 0 < γ ∧ 0 < ε₁ ∧ 0 ≤ C₀ ∧
        IsUniformAveragingFrame (ι := Fin 4) L (2 * L)
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n))
          (Matrix.tracelessAdjointColour β hβ hcβ) a γ ε₁ ϱ C₀
          (fun N _ _ U j x ↦ meanContourFrame L N β hβ hcβ
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U) j x) := by
  refine (eventuallyChosenAt_exists_norm_scalarTransport_sub_mul_le_of_block n).mono
    fun L _ _ _ h ↦ ?_
  intro hinst hL
  obtain ⟨C, ε₀, hC, hε₀, H⟩ := @h hinst hL
  set ρ := Matrix.tracelessAdjointColour β hβ hcβ
  set Cρ : ℝ := 4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card (Fin n) * ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ *
    ‖(β j : Matrix (Fin n) (Fin n) ℂ)‖ with hCρdef
  have hCρ : 0 ≤ Cρ := by rw [hCρdef]; positivity
  have hρ : ∀ u : unitary (Matrix (Fin n) (Fin n) ℂ),
      ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        Cρ * ‖(u : Matrix (Fin n) (Fin n) ℂ) - 1‖ :=
    Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm hβ hcβ
  set d := Fintype.card (Fin 4)
  set mm := min (2 / (d : ℝ)) a
  have hd : (0 : ℝ) < d := by exact_mod_cast Fintype.card_pos
  have hmm : 0 < mm := lt_min (by positivity) ha
  set γ₁ := cellBound d (1 / 2) a 0 / 4
  have hγ₁ : 0 < γ₁ := div_pos (cellBound_one_pos (ι := Fin 4) ha) (by norm_num)
  set Cd := Cρ * C
  have hCd : 0 ≤ Cd := mul_nonneg hCρ hC
  set ε₁ := min (min 1 ε₀) (mm / (8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1)))
  have hε₁ : 0 < ε₁ := lt_min (lt_min one_pos hε₀) (by positivity)
  refine ⟨γ₁, ε₁, 0, Cd, hγ₁, hε₁, hCd,
    fun N K _ k Ω hgeom hkK hM₀ _ o ho ho' _F _ U ε hε hε₁' hU ↦ ?_⟩
  have hL0 : 0 < L := NeZero.pos L
  have hN2 : 2 ≤ N := Nat.le_of_mul_le_mul_left (by rw [mul_comm] at hM₀; exact hM₀) hL0
  have hε1 : ε ≤ 1 := hε₁'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hεε₀ : ε ≤ ε₀ := hε₁'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε2 : ε ≤ mm / (8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1)) := hε₁'.trans (min_le_right _ _)
  -- the layer scale is constant on the box of a corner
  have hlayer : ∀ c, layerCorner L k Ω c = c →
      ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      p.InCornerBox c (L ^ layer k Ω c) → layerScale L k Ω p.site = layerScale L k Ω c := by
    intro c hc p hp
    obtain ⟨i, hi, -, -⟩ := hp
    rw [← hi]
    have h1 := layerCorner_cornerBoxSite hgeom.one_le hgeom.pow_dvd hgeom.nested hgeom.block hc i
    have h2 := layer_layerCorner hgeom.one_le hgeom.nested hgeom.block (cornerBoxSite c i)
    rw [h1] at h2
    unfold layerScale
    rw [← h2]
  have hmap : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) p =
        ρ (Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U p)) := by
    intro p
    rw [plaquetteHolonomy_eq_pathHolonomy, plaquetteHolonomy_eq_pathHolonomy]
    exact (map_pathHolonomy U (ρ.comp Matrix.specialUnitaryGroup.toUnitary) p.site _).symm
  have hM : IsAveragingKernel o L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l)))
      (fun c x ↦ meanContourFrame L N β hβ hcβ
        (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
        (layer k Ω c) x) (Cd * ε) := by
    refine ⟨fun c x ↦ ?_, fun c hc ↦ ?_⟩
    · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      exact (le_of_eq (ContinuousLinearMap.norm_map_of_mem_unitary
        (meanContourFrame_mem_unitary L N β hβ hcβ _ _ x) v)).trans_eq (one_mul _).symm
    have hlK : layer k Ω c ≤ K := (layer_le k Ω c).trans hkK
    have hcz : towerCorner L N K (K - layer k Ω c) (towerIndex L N K (K - layer k Ω c) c) = c :=
      towerCorner_towerIndex_of_blockCorner (Nat.sub_le K _)
        (by rw [Nat.sub_sub_self hlK]; exact hc)
    have hpl : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ ε / (L : ℝ) ^ (2 * layer k Ω c) := by
      intro p hp
      have h1 := hU p
      rw [Matrix.specialUnitaryGroup.coe_toUnitary, hlayer c hc p hp, layerScale, ← pow_mul,
        mul_comm (layer k Ω c) 2] at h1
      exact h1
    obtain ⟨w, hw⟩ := H N K hN2 o ho ho' U (layer k Ω c) hlK c hcz ε hε hεε₀ hpl
    refine ⟨ρ (Matrix.specialUnitaryGroup.toUnitary w), fun x hx ↦ ?_⟩
    have hxz : towerIndex L N K (K - layer k Ω c) x =
        towerIndex L N K (K - layer k Ω c) c := by
      rw [layerCorner_eq_iff hgeom.one_le hgeom.nested hgeom.block hc] at hx
      rw [towerIndex_eq_iff (Nat.sub_le K _), Nat.sub_sub_self hlK]
      exact hx
    obtain ⟨hTu, hTb⟩ := hw x hxz
    have hlt : layerTransport o L k Ω (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) x =
        ρ (Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U c
          (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)))) := by
      rw [layerTransport, hx]
      exact (map_pathHolonomy U (ρ.comp Matrix.specialUnitaryGroup.toUnitary) c _).symm
    rw [meanContourFrame_of_mem_unitary L N β hβ hcβ _ _ x hTu, hlt]
    have e1 : ((ρ (Matrix.specialUnitaryGroup.toUnitary w) : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) *
        ((ρ (Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U c
          (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)))) : unitary _) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) =
        ((ρ (Matrix.specialUnitaryGroup.toUnitary w *
          Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U c
            (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)))) : unitary _) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) :=
      (congrArg Subtype.val (map_mul ρ _ _)).symm
    rw [e1]
    refine (norm_coe_map_unitary_sub_le ρ hρ ⟨_, hTu⟩ _).trans ?_
    have e2 : (((Matrix.specialUnitaryGroup.toUnitary w *
        Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U c
          (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ))) :
            unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ)) =
        (w : Matrix (Fin n) (Fin n) ℂ) * ((pathHolonomy (Pi.single · 1) U c
          (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) :
            Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
      rw [Submonoid.coe_mul, Matrix.specialUnitaryGroup.coe_toUnitary,
        Matrix.specialUnitaryGroup.coe_toUnitary]
    rw [e2]
    calc Cρ * ‖_‖ ≤ Cρ * (C * ε) := mul_le_mul_of_nonneg_left hTb hCρ
      _ = Cd * ε := by ring
  -- the cell bound
  have hQU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (Fin 4 →
      ZMod (towerSize L N K)) (Fin 4), p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun l ↦ ρ (Matrix.specialUnitaryGroup.toUnitary (U l))) p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          Cρ * ε / layerScale L k Ω c ^ 2 := by
    intro c hc p hp
    rw [hmap p]
    refine (hρ _).trans ?_
    rw [mul_div_assoc, ← hlayer c hc p hp]
    exact mul_le_mul_of_nonneg_left (hU p) hCρ
  have hQ := hM.isCellAverage hgeom ho ho' (mul_nonneg hCρ hε) hQU
    (θ := 1 / 2) (by norm_num) (by norm_num) ha.le
  have hγ : γ₁ ≤ cellBound d (1 / 2) a (Cρ * ε) / 2 - a * (Cd * ε) ^ 2 := by
    have hsq : ε ^ 2 ≤ ε := by nlinarith
    have h2 : ε ^ 2 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1) ≤ mm / 8 := by
      have := mul_le_mul_of_nonneg_right (hsq.trans hε2) (by positivity :
        (0 : ℝ) ≤ 8 * (d ^ 3 * Cρ ^ 2 + a * Cd ^ 2 + 1))
      rw [div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    have h4 : 0 ≤ (d : ℝ) ^ 3 * Cρ ^ 2 * ε ^ 2 := by positivity
    have h5 : 0 ≤ ε ^ 2 := sq_nonneg _
    have key : (d : ℝ) ^ 3 * Cρ ^ 2 * ε ^ 2 / 2 + a * (Cd * ε) ^ 2 ≤ mm / 8 := by
      rw [mul_pow]
      nlinarith
    calc γ₁ = mm / 8 := by simp only [γ₁, cellBound, mm]; ring
      _ ≤ mm / 4 - ((d : ℝ) ^ 3 * Cρ ^ 2 * ε ^ 2 / 2 + a * (Cd * ε) ^ 2) := by linarith
      _ = cellBound d (1 / 2) a (Cρ * ε) / 2 - a * (Cd * ε) ^ 2 := by
          simp only [cellBound, mm]; ring
  exact ⟨hM, hQ.mono hγ⟩

end LatticeGauge

/-- info:
'LatticeGauge.norm_coe_map_unitary_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_coe_map_unitary_sub_le

/-- info:
'LatticeGauge.eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_isUniformAveragingFrame_meanContourFrame
