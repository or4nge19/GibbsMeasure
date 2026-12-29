/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseOperator
public import GibbsMeasure.Model.ChamberDirac.BlockOperatorEigen
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalTwistBridge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SeamWalkGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockAverage
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPhotonCalibration
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellParity
public import GibbsMeasure.Model.ChamberDirac.CellInverse

/-!
# The coarse operator of the photon tower at zero fluctuation

At zero fluctuation the backgrounds `𝒜_j = H_j A_j` of the photon tower obey
`𝒜_j = 𝒜_{j+1} - dω_j` (QED3_supplement.tex l.4652–4657), so the fine field is
`A_0 = H_k A - ∇Ω` with `Ω` the sum of the gauges of the steps (l.4658–4659), and the site phases
of `𝓡 = R_{k-1} ⋯ R_0`, `R_j = 𝖲_j⁻¹ e^{-i e_j ω_j} Q(𝓑_j)` (l.4493–4500), are the level-`k`
block phases of `H_k A + A_χ` times `e^{-iqΩ}`: a gauge of the fine sites with its compensating
phases. This file owns:

* `AbelianGauge.towerStepPhase_eq`: the phases of one averaging map are the one-step block phases
  of the photon field of the terminal field, divided by the gauge of the step at the centres of
  the unit blocks; the outgoing phase of the step cancels;
* `AbelianGauge.exists_towerSitePhase_zero_eq`: the fine field and the site phases of the tower
  at zero fluctuation;
* `AbelianGauge.towerCoarseOperator_zero`: at zero fluctuation the coarse operator of the tower
  is the level-`k` coarse operator `D_k` (QED3_supplement.tex l.8655–8690) at the photon field of
  the terminal field and the boundary character, for every terminal field;
* `AbelianGauge.towerConstantMode` and
  `AbelianGauge.towerCoarseOperator_zero_mulVec_towerConstantMode`: on the constant terminal
  field of holonomy `θ`, with `θ` and the boundary character adding up to a trivial holonomy, the
  coarse operator of the tower at zero fluctuation acts on the constant mode
  `Ψ_u(y) = e^{-i θ·y/N} u` as `b_k μ / (μ + b_k)`, `μ = L^k m` (QED3_supplement.tex
  l.4577–4580, `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`); the antiperiodic data are
  `AbelianGauge.towerCoarseOperator_zero_mulVec_towerConstantMode_pi`.

## References

* QED3_supplement.tex: Theorem 5.16 (l.4410–4490), its proof, Steps 1, 7 and 13 (l.4493–4500,
  l.4577–4580, l.4651–4660); Definition `qcm:rg-operators` (l.8628–8690).
-/

@[expose] public section

noncomputable section

open Matrix Finset LatticeGauge LatticeGauge.Abelian AffineSignedPerm CubicalCell

namespace AffineSignedPerm

/-! ### The free coarse operator on a vector constant in the site -/

section FreeConstant

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The free chamber differences annihilate a vector that is constant in the chamber site**
(QED3_supplement.tex l.4577–4578, `D_Ω f = 0` for a covariantly constant `f`, at the trivial link
field): `∑ᵢ Δᵢ(1) (1 ⊗ u) = 0`. -/
theorem sum_bondDifferenceC_one_mulVec_const (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (u : s → ℂ) :
    (∑ i, bondDifferenceC p γ w ρ (fun _ ↦ (1 : ℂ)) i) *ᵥ
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2) = 0 := by
  rw [Matrix.sum_mulVec]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  funext a
  obtain ⟨x, α⟩ := a
  rw [bondDifferenceC, Matrix.sub_mulVec, Pi.sub_apply, hoppingMatrix_mulVec_apply,
    hoppingMatrix_mulVec_apply]
  simp only [bondPhaseC_one, one_smul, sub_self, Pi.zero_apply]

variable {B : Type*} [DecidableEq B] [Fintype B]

/-- **The free coarse operator on a vector constant in the block** (QED3_supplement.tex
l.4577–4580 at the trivial link field and phases): for a Hermitian spin family, nonnegative
balanced weights, `ρ ≥ 0`, positive mesh, penalty and mass and blocks of equal size, the coarse
operator of the trivial link field with the trivial phases acts on `1 ⊗ u` as
`b μ / (μ + b)`. -/
theorem coarseOperatorC_one_mulVec_const {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (β : X → B)
    (hβ : Function.Surjective β) {η b μ : ℝ} (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ}
    (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N) (u : s → ℂ) :
    coarseOperatorC p γ w ρ β η b μ (fun _ ↦ 1) (fun _ ↦ 1) *ᵥ (fun e : B × s ↦ u e.2) =
      ((b * μ / (μ + b) : ℝ) : ℂ) • fun e : B × s ↦ u e.2 := by
  have hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun _ ↦ (1 : ℂ))
      (fun _ ↦ (1 : ℂˣ))).det := by
    have H := (isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle p hγ hw0 hwb
      hρ β hη hb hμ hN0 hN (fun _ ↦ (1 : Circle)) (fun _ ↦ (1 : ℂˣ)) (fun _ ↦ by simp)).2.1
    simpa only [Circle.coe_one] using H
  have hsurj : Function.Surjective (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) := fun e ↦
    (hβ e).elim fun x hx ↦ ⟨(x, 1), hx⟩
  have hR : ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun _ ↦ (1 : ℂ)) i + (μ : ℂ) • 1) *ᵥ
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2) =
      (μ : ℂ) • fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2 := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, sum_bondDifferenceC_one_mulVec_const,
      smul_zero, zero_add, Matrix.one_mulVec]
  have hQ' : blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun _ ↦ (1 : ℂˣ)) *ᵥ (fun e : B × s ↦ u e.2) =
      fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2 := by
    funext a
    rw [blockLiftUnits_mulVec_apply]
    simp
  have hQ : blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun _ ↦ (1 : ℂˣ)) *ᵥ (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2) =
      fun e : B × s ↦ u e.2 := by
    rw [← hQ', Matrix.mulVec_mulVec, blockAverageUnits_mul_blockLiftUnits _ _ hsurj,
      Matrix.one_mulVec]
  rw [coarseOperatorC]
  rw [blockedOperatorC] at hF
  exact ChamberDirac.terminalCoarseMaps_mulVec_eq_smul hF (add_pos hμ hb).ne' hR hQ' hQ

end FreeConstant

end AffineSignedPerm

namespace AbelianGauge

/-! ### The curvature scale and the phases under a real factor of the charge -/

section Scale

variable {L : ℕ} [NeZero L]

/-- **The curvature scale of one more level** at `d = 3`: `c_{k+1} = L^{1/2} c_k` (the running
charge `e_{k+1} = L^{1/2} e_k`, QED3_supplement.tex l.4419–4421). -/
theorem towerCurlScale_succ_fin_three (k : ℕ) :
    towerCurlScale L (Fin 3) (k + 1) = (L : ℝ) ^ (1 / 2 : ℝ) * towerCurlScale L (Fin 3) k := by
  rw [towerCurlScale_fin_three, towerCurlScale_fin_three, pow_succ, ← Real.sqrt_eq_rpow]
  exact mul_comm _ _

/-- **Two successive curvature scales**: `c_k c_{k+1}⁻¹ L^{1/2} = 1`. -/
theorem towerCurlScale_mul_inv_succ_mul_rpow (k : ℕ) :
    towerCurlScale L (Fin 3) k *
      ((towerCurlScale L (Fin 3) (k + 1))⁻¹ * (L : ℝ) ^ (1 / 2 : ℝ)) = 1 := by
  have hs : towerCurlScale L (Fin 3) k ≠ 0 := (towerCurlScale_pos k).ne'
  have hr : (L : ℝ) ^ (1 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne'
  rw [towerCurlScale_succ_fin_three, mul_inv, mul_comm ((L : ℝ) ^ (1 / 2 : ℝ))⁻¹, mul_assoc,
    inv_mul_cancel₀ hr, mul_one, mul_inv_cancel₀ hs]

end Scale

section Phase

variable (L k N : ℕ) {T : ℕ}

/-- **A real factor of the charge is a factor of the connection** for the one-step block phases
(QED3_supplement.tex l.8659–8662: the phases depend on the charge and the connection through
their product): `e^{i (q c) τB} = e^{i q τ(cB)}`. -/
theorem chamberBlockPhase_mul (q c : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberBlockPhase L k N (q * c) B = chamberBlockPhase L k N q ((c : ℂ) • B) := by
  funext z
  ext
  have h : (fun b ↦ ((c : ℂ) • B) (LatticeLink.equivCubicalCell.symm b)) =
      (c : ℂ) • fun b ↦ B (LatticeLink.equivCubicalCell.symm b) := rfl
  simp only [chamberBlockPhase, coe_expPhaseC]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- **A real factor of the charge is a factor of the gauge function** for the gauge at the
centres of the unit blocks: `e^{i (q c) ω} = e^{i q (c ω)}`. -/
theorem chamberUnitGaugePhase_mul (q c : ℝ) (ω : (Fin 3 → ZMod T) → ℝ) :
    chamberUnitGaugePhase L k N (q * c) ω = chamberUnitGaugePhase L k N q (c • ω) := by
  funext z
  simp only [chamberUnitGaugePhase, Pi.smul_apply, smul_eq_mul, mul_assoc]

end Phase

/-! ### One step of the tower in the tower's normalisation -/

section Step

variable (L : ℕ) [NeZero L]

/-- **The level phases of the photon field at the boundary character do not see the name of the
fine side.** -/
theorem chamberSitePhase_photon_add_seam_siteCast {T T' : ℕ} (e : T = T') (j N : ℕ) [NeZero N]
    (hT : T = L ^ j * N) (hT' : T' = L ^ j * N) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (x : Fin 3 → ZMod T) :
    chamberSitePhase L j q (chamberPhotonField L j N hT A + chamberSeamField T αχ) x =
      chamberSitePhase L j q (chamberPhotonField L j N hT' A + chamberSeamField T' αχ)
        (siteCast e x) := by
  subst e
  exact congrArg _ (siteCast_rfl x).symm

/-- **A photon field minus a gradient on a relabelled torus.** -/
theorem ofReal_linkTransport_eq_chamberPhotonField_sub_gradient {T T' : ℕ} (e : T = T')
    (j N : ℕ) [NeZero N] (hT : T = L ^ j * N) (hT' : T' = L ^ j * N)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (F : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℝ) (Ω : (Fin 3 → ZMod T') → ℝ)
    (hF : (fun l ↦ (F l : ℂ)) = chamberPhotonField L j N hT' A -
      fun l ↦ (gradient (Pi.single · 1) Ω l : ℂ)) :
    (fun l ↦ (linkTransport e.symm F l : ℂ)) = chamberPhotonField L j N hT A -
      fun l ↦ (gradient (Pi.single · 1) (fun x ↦ Ω (siteCast e x)) l : ℂ) := by
  subst e
  simpa only [linkTransport_self, siteCast_rfl] using hF

/-- **The background identity of a step in the tower's normalisation** (QED3_supplement.tex
l.4652–4657, `𝒜_j = (𝒜_{j+1})_L - dω_j` at zero fluctuation): the photon field of the block
minimiser of `A` is the photon field of `A` minus the gradient of `c_k ω_k(c_{k+1}⁻¹ A)`,
`c_j = towerCurlScale L (Fin 3) j`, with `ω_k` the gauge function of the step in the source's
normalisation (`chamberBackgroundGauge`). -/
theorem chamberPhotonField_blockMinimizer_eq_sub_gradient (k N : ℕ) [NeZero N] {T : ℕ}
    (hT : T = L ^ k * (L * N)) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberPhotonField L k (L * N) hT (blockMinimizer L N k A) =
      chamberPhotonField L (k + 1) N (hT.trans h) A -
        fun l ↦ (gradient (Pi.single · 1) (towerCurlScale L (Fin 3) k •
          siteTransport ((towerSize_eq k).trans hT.symm)
            (chamberBackgroundGauge L N k ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A))) l :
              ℂ) := by
  have hst := towerCurlScale_mul_inv_succ_mul_rpow (L := L) k
  have hstC : ((towerCurlScale L (Fin 3) k : ℝ) : ℂ) *
      ((((towerCurlScale L (Fin 3) (k + 1))⁻¹ : ℝ) : ℂ) * (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hst, Complex.ofReal_one]
  have hgrad : gradient (Pi.single · 1) (towerCurlScale L (Fin 3) k •
      siteTransport ((towerSize_eq k).trans hT.symm)
        (chamberBackgroundGauge L N k ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A))) =
      towerCurlScale L (Fin 3) k • gradient (Pi.single · 1)
        (siteTransport ((towerSize_eq k).trans hT.symm)
          (chamberBackgroundGauge L N k ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A))) :=
    map_smul _ _ _
  have hbg := chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient L N k hT h
    ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)
  rw [chamberBlockMinimizer_smul, chamberBlockMinimizer, chamberPhotonField_smul,
    chamberPhotonField_smul, chamberPhotonField_smul] at hbg
  rw [hgrad]
  funext l
  have hl := congrFun hbg l
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Complex.ofReal_mul] at hl ⊢
  linear_combination ((towerCurlScale L (Fin 3) k : ℝ) : ℂ) * hl -
    (chamberPhotonField L k (L * N) hT (blockMinimizer L N k A) l -
      chamberPhotonField L (k + 1) N (hT.trans h) A l) * hstC

/-- **The phases of the top averaging map in the tower's normalisation** (QED3_supplement.tex
l.4493–4500, `R_j = 𝖲_j⁻¹ e^{-i e_j ω_j} Q(𝓑_j)` with `𝓑_j = 𝒜_{j+1} - dω_j`, l.4652–4657): the
one-step block phases of the photon field of the terminal field at the boundary character, at
the level-zero charge, divided by the gauge `e^{i q c_k ω_k}` at the centres of the unit blocks.
The outgoing phase of the step cancels against the gauge at the centres of the blocks of side
`L^{k+1}`. -/
theorem towerStepPhase_eq (k N : ℕ) [NeZero N] {T : ℕ} (hT : T = L ^ k * (L * N))
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerStepPhase L k N q αχ A = fun y ↦
      chamberBlockPhase L k N q
          (chamberPhotonField L (k + 1) N (hT.trans h) A + chamberSeamField T αχ) y *
        (chamberUnitGaugePhase L k N q (towerCurlScale L (Fin 3) k •
          siteTransport ((towerSize_eq k).trans hT.symm)
            (chamberBackgroundGauge L N k ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A))) y)⁻¹ := by
  subst hT
  have hst := towerCurlScale_mul_inv_succ_mul_rpow (L := L) k
  have hstC : ((towerCurlScale L (Fin 3) k : ℝ) : ℂ) *
      ((((towerCurlScale L (Fin 3) (k + 1))⁻¹ : ℝ) : ℂ) * (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) =
      1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hst, Complex.ofReal_one]
  have hssC : ((towerCurlScale L (Fin 3) k : ℝ) : ℂ) *
      (((towerCurlScale L (Fin 3) k)⁻¹ : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_inv_cancel₀ (towerCurlScale_pos k).ne', Complex.ofReal_one]
  funext y
  simp only [towerStepPhase]
  rw [chamberStepBlockPhase_eq L k N h, mul_inv_cancel_right, chamberBlockPhase_mul,
    chamberUnitGaugePhase_mul]
  refine congrArg₂ (· * ·) (congrFun (congrArg (chamberBlockPhase L k N q) ?_) y) rfl
  funext l
  simp only [chamberPhotonField_smul, chamberSeamField_smul, Extraction.connectionScale,
    Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero, add_zero]
  linear_combination chamberPhotonField L (k + 1) N h A l * hstC +
    chamberSeamField (L ^ k * (L * N)) αχ l * hssC

/-- **The fine field and the site phases of the tower at zero fluctuation** (QED3_supplement.tex
l.4652–4659, `A_0 = Ω_0 - dλ` at `ζ = 0`; l.4493–4500): there is a real gauge function `Ω` of
the fine sites with `A_0^↓(A, 0) = H_k A - ∇Ω`, and the site phases of the tower are the
level-`k` block phases of `H_k A + A_χ` times `e^{-iqΩ}`. -/
theorem exists_towerSitePhase_zero_eq (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (k : ℕ) :
    ∀ (N : ℕ) [NeZero N] (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ),
      ∃ Ω : (Fin 3 → ZMod (towerSize L N k)) → ℝ,
        (fun l ↦ (towerField (Fin 3) L k N A 0 l : ℂ)) =
            chamberPhotonField L k N (towerSize_eq k) A -
              (fun l ↦ (gradient (Pi.single · 1) Ω l : ℂ)) ∧
          towerSitePhase L k N q αχ A 0 = fun x ↦
            chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k) A +
              chamberSeamField (towerSize L N k) αχ) x *
            Circle.toUnits (Circle.exp (-(q * Ω x))) := by
  induction k with
  | zero =>
    intro N _ A
    refine ⟨0, ?_, ?_⟩
    · have hH : lineLandauMinimizer L N 0 A = A :=
        LinearMap.congr_fun (lineLandauMinimizer_zero (L := L) (N := N)) A
      funext l
      have hPF : chamberPhotonField L 0 N (towerSize_eq 0) A l = ((A l : ℝ) : ℂ) := by
        simp only [chamberPhotonField, hH]
        rfl
      calc ((towerField (Fin 3) L 0 N A 0 l : ℝ) : ℂ) = ((A l : ℝ) : ℂ) := rfl
        _ = chamberPhotonField L 0 N (towerSize_eq 0) A l -
            ((gradient (Pi.single · 1) (0 : (Fin 3 → ZMod (towerSize L N 0)) → ℝ) l : ℝ) :
              ℂ) := by
          rw [hPF, map_zero, Pi.zero_apply, Complex.ofReal_zero, sub_zero]
    · funext x
      have h0 : Circle.toUnits (Circle.exp
          (-(q * (0 : (Fin 3 → ZMod (towerSize L N 0)) → ℝ) x))) = 1 := by
        rw [Pi.zero_apply, mul_zero, neg_zero, Circle.exp_zero, map_one]
      have h1 : chamberSitePhase L 0 q (chamberPhotonField L 0 N (towerSize_eq 0) A +
          chamberSeamField (towerSize L N 0) αχ) x = 1 :=
        congrFun (chamberSitePhase_level_zero_eq_one L q _) x
      calc towerSitePhase L 0 N q αχ A 0 x = 1 * 1 := (mul_one 1).symm
        _ = chamberSitePhase L 0 q (chamberPhotonField L 0 N (towerSize_eq 0) A +
              chamberSeamField (towerSize L N 0) αχ) x *
            Circle.toUnits (Circle.exp
              (-(q * (0 : (Fin 3 → ZMod (towerSize L N 0)) → ℝ) x))) := by
          rw [h1, h0]
  | succ k ih =>
    intro N _ A
    obtain ⟨Ω', h1, h2⟩ := ih (L * N) (blockMinimizer L N k A)
    have hT' : towerSize L (L * N) k = L ^ k * (L * N) := towerSize_eq k
    have h : L ^ k * (L * N) = L ^ (k + 1) * N := by ring
    obtain ⟨Ωk, hΩk⟩ : ∃ Ωk : (Fin 3 → ZMod (towerSize L (L * N) k)) → ℝ,
        Ωk = towerCurlScale L (Fin 3) k • siteTransport ((towerSize_eq k).trans hT'.symm)
          (chamberBackgroundGauge L N k ((towerCurlScale L (Fin 3) (k + 1))⁻¹ • A)) :=
      ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : LatticeLink (Fin 3 → ZMod (towerSize L (L * N) k)) (Fin 3) → ℂ,
        P = chamberPhotonField L (k + 1) N (hT'.trans h) A +
          chamberSeamField (towerSize L (L * N) k) αχ := ⟨_, rfl⟩
    have hA2 : chamberPhotonField L k (L * N) hT' (blockMinimizer L N k A) =
        chamberPhotonField L (k + 1) N (hT'.trans h) A -
          fun l ↦ (gradient (Pi.single · 1) Ωk l : ℂ) := by
      rw [hΩk]
      exact chamberPhotonField_blockMinimizer_eq_sub_gradient L k N hT' h A
    have hB : chamberPhotonField L k (L * N) hT' (blockMinimizer L N k A) +
          chamberSeamField (towerSize L (L * N) k) αχ =
        P - fun l ↦ (gradient (Pi.single · 1) Ωk l : ℂ) := by
      rw [hP, hA2]
      exact sub_add_eq_add_sub _ _ _
    have hS : towerStepPhase L k N q αχ A = fun y ↦
        chamberBlockPhase L k N q P y * (chamberUnitGaugePhase L k N q Ωk y)⁻¹ := by
      rw [hP, hΩk]
      exact towerStepPhase_eq L k N hT' h q αχ A
    have hlow : ∀ x' : Fin 3 → ZMod (towerSize L (L * N) k),
        towerSitePhase L k (L * N) q αχ (blockMinimizer L N k A) 0 x' =
          chamberSitePhase L k q P x' * Circle.toUnits (Circle.exp (-(q * Ωk x'))) *
            chamberUnitGaugePhase L k N q Ωk
              (torusBlockIndex (L ^ k) (L * N) (siteCast hT' x')) *
            Circle.toUnits (Circle.exp (-(q * Ω' x'))) := by
      intro x'
      rw [h2, hB, chamberSitePhase_sub_gradient L k N hT' q P Ωk]
    refine ⟨fun x ↦ (Ω' + Ωk) (siteCast (towerSize_succ' k) x), ?_, ?_⟩
    · have hF : (fun l ↦ (towerField (Fin 3) L k (L * N) (blockMinimizer L N k A) 0 l : ℂ)) =
          chamberPhotonField L (k + 1) N (hT'.trans h) A -
            fun l ↦ (gradient (Pi.single · 1) (Ω' + Ωk) l : ℂ) := by
        rw [h1, hA2]
        funext l
        simp only [Pi.sub_apply, map_add, Pi.add_apply, Complex.ofReal_add]
        ring
      have hD := ofReal_linkTransport_eq_chamberPhotonField_sub_gradient L (towerSize_succ' k)
        (k + 1) N (towerSize_eq (k + 1)) (hT'.trans h) A _ (Ω' + Ωk) hF
      refine Eq.trans ?_ hD
      rw [towerField_succ, TowerFluct.head_zero, TowerFluct.tail_zero, Matrix.mulVec_zero,
        add_zero]
    · funext x
      have hgrp : ∀ a u s e e' : ℂˣ, a * u⁻¹ * (s * e * u * e') = s * a * (e * e') := by
        intro a u s e e'
        apply Units.ext
        simp only [Units.val_mul, Units.val_inv_eq_inv_val]
        calc (a : ℂ) * (u : ℂ)⁻¹ * (s * e * u * e')
            = s * a * (e * e') * ((u : ℂ)⁻¹ * u) := by ring
          _ = s * a * (e * e') := by rw [inv_mul_cancel₀ u.ne_zero, mul_one]
      have hE : Circle.toUnits (Circle.exp
            (-(q * (Ω' + Ωk) (siteCast (towerSize_succ' k) x)))) =
          Circle.toUnits (Circle.exp (-(q * Ωk (siteCast (towerSize_succ' k) x)))) *
            Circle.toUnits (Circle.exp (-(q * Ω' (siteCast (towerSize_succ' k) x)))) := by
        rw [← map_mul, ← Circle.exp_add]
        exact congrArg (fun r : ℝ ↦ Circle.toUnits (Circle.exp r))
          (by rw [Pi.add_apply]; ring)
      have hC : chamberSitePhase L (k + 1) q (chamberPhotonField L (k + 1) N
            (towerSize_eq (k + 1)) A + chamberSeamField (towerSize L N (k + 1)) αχ) x =
          chamberSitePhase L (k + 1) q P (siteCast (towerSize_succ' k) x) := by
        rw [hP]
        exact chamberSitePhase_photon_add_seam_siteCast L (towerSize_succ' k) (k + 1) N
          (towerSize_eq (k + 1)) (hT'.trans h) q αχ A x
      calc towerSitePhase L (k + 1) N q αχ A 0 x
          = towerStepPhase L k N q αχ A (torusBlockIndex (L ^ k) (L * N)
                (siteCast hT' (siteCast (towerSize_succ' k) x))) *
              towerSitePhase L k (L * N) q αχ (blockMinimizer L N k A +
                sliceSqrt (Fin 3) L N k *ᵥ (0 : TowerFluct (Fin 3) L N (k + 1)).head)
                (0 : TowerFluct (Fin 3) L N (k + 1)).tail (siteCast (towerSize_succ' k) x) :=
            rfl
        _ = chamberSitePhase L (k + 1) q (chamberPhotonField L (k + 1) N
              (towerSize_eq (k + 1)) A + chamberSeamField (towerSize L N (k + 1)) αχ) x *
            Circle.toUnits (Circle.exp
              (-(q * (Ω' + Ωk) (siteCast (towerSize_succ' k) x)))) := by
          rw [TowerFluct.head_zero, TowerFluct.tail_zero, Matrix.mulVec_zero, add_zero, hS,
            hlow, hC, chamberSitePhase_succ L k N hT' q P, hE]
          exact hgrp _ _ _ _ _

end Step

/-! ### The coarse operator of the tower at zero fluctuation -/

section Operator

variable (L : ℕ) [NeZero L] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
  (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **The coarse operator of the tower at zero fluctuation is the level-`k` coarse operator**
(QED3_supplement.tex l.4444–4447 at `ζ = 0`, l.4493–4500, l.4652–4659; `D_k` of l.8655–8690): for
balanced weights and every terminal field `A`, the coarse operator of the tower of `k` steps at
zero fluctuation is the coarse operator of the photon field `H_k A` at the boundary character
`A_χ`, with its level-`k` block phases, the mesh `L^{-k}`, the penalty `b_k` and the mass
`L^k m`: the fine field of the tower and its site phases differ from these by a gauge of the
fine sites with its compensating phases and no block factor. -/
theorem towerCoarseOperator_zero (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (k N : ℕ)
    [NeZero N] (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    towerCoarseOperator L γ w ρ k N q αχ m A 0 =
      coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m)
        (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) A +
          chamberSeamField (towerSize L N k) αχ))
        (chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k) A +
          chamberSeamField (towerSize L N k) αχ)) := by
  obtain ⟨Ω, h1, h2⟩ := exists_towerSitePhase_zero_eq L q αχ k N A
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero k (NeZero.ne L)))
  have hg := coarseOperatorC_gauge (ZMod.torusCast (towerSize L N k)) γ w ρ
    (towerBlockMap L k N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) hw
    (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) A +
      chamberSeamField (towerSize L N k) αχ))
    (linkPhaseC q (chamberPhotonField L k N (towerSize_eq k) A +
      chamberSeamField (towerSize L N k) αχ - fun l ↦ (gradient (Pi.single · 1) Ω l : ℂ)))
    (chamberSitePhase L k q (chamberPhotonField L k N (towerSize_eq k) A +
      chamberSeamField (towerSize L N k) αχ))
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * Ω x)))) (fun _ ↦ 1) hη
    (bondPhaseC_linkPhaseC_sub_gradient q _ Ω)
  rw [towerCoarseOperator, towerSeamLinkField, h1, h2, sub_add_eq_add_sub]
  simpa only [inv_one, mul_one, Units.val_one, Matrix.diagonal_one, one_mul] using hg

end Operator

/-! ### Constant fields at a trivial total holonomy -/

section Constant

/-- **The level phases of a constant field** (QED3_supplement.tex l.8659–8662 at a constant
connection): `e^{i q τ_k a}(x) = e^{i q ∑_ν a_ν off_ν(x)}`, `off(x)` the position of `x` relative
to the centre of its block of side `L^k`. -/
theorem coe_chamberSitePhase_dirConst (L k : ℕ) {T : ℕ} (q : ℝ) (a : Fin 3 → ℝ)
    (x : Fin 3 → ZMod T) :
    (chamberSitePhase L k q (fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦
        ((a l.dir : ℝ) : ℂ)) x : ℂ) =
      Complex.exp (Complex.I * q * ((∑ ν, a ν *
        ((blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℤ) : ℝ) : ℝ) : ℂ)) := by
  have hA := nestedPhaseMap_ofReal (ZMod.torusCast T) L k ZMod.torusLift
    (fun b ↦ a (LatticeLink.equivCubicalCell.symm b).dir) (x, 1)
  have hl : ∀ (y : Fin 3 → ZMod T) (ν : Fin 3),
      (LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν))).dir = ν := fun y ν ↦ by
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  simp only [hl] at hA
  rw [nestedContourSumₗ_const _ L k _ a] at hA
  change Complex.exp (Complex.I * q * nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
    (fun b ↦ ((a (LatticeLink.equivCubicalCell.symm b).dir : ℝ) : ℂ)) (x, 1)) = _
  exact congrArg (fun t : ℂ ↦ Complex.exp (Complex.I * q * t)) hA

/-- **A constant field plus the boundary character is a pure gauge at a trivial total holonomy**
(QED3_supplement.tex l.4437, l.4579: the constant connection and the boundary character together
are flat with trivial holonomy): if `q (T a_ν + α_χ{ν}) ∈ 2πℤ` in every direction, the link field
of `a + A_χ` on `(ℤ/T)³` is the link field of the gauge `x ↦ e^{i q ∑_μ a_μ (x_μ - h₀)}` of the
representatives. -/
theorem linkPhaseC_dirConst_add_chamberSeamField {T : ℕ} [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (a : Fin 3 → ℝ) (h₀ : ℝ)
    (hhol : ∀ ν, ∃ n : ℤ, q * (T * a ν +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n) :
    linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((a l.dir : ℝ) : ℂ)) +
        chamberSeamField T αχ) =
      fun b ↦ (gaugeLinkField (ZMod.torusCast T)
        (fun x ↦ Circle.exp (q * ∑ μ, a μ * (((x μ).val : ℝ) - h₀))) b : ℂ) := by
  funext b
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  obtain ⟨n, hn⟩ := hhol ν
  have hs : ∑ μ, a μ * ((((x + Pi.single ν 1 : Fin 3 → ZMod T) μ).val : ℝ) - h₀) -
      ∑ μ, a μ * (((x μ).val : ℝ) - h₀) = a ν * (((x ν + 1).val : ℝ) - (x ν).val) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν]
    · rw [Pi.add_apply, Pi.single_eq_same]
      ring
    · intro μ _ hμ
      rw [Pi.add_apply, Pi.single_eq_of_ne hμ, add_zero, sub_self]
    · intro hν
      exact absurd (Finset.mem_univ ν) hν
  have hv : ((x ν + 1).val : ℝ) + (if x ν = -1 then (T : ℝ) else 0) = (x ν).val + 1 := by
    have h := ZMod.val_add_one_add_ite (x ν)
    split_ifs at h ⊢ <;> exact_mod_cast h
  have hseam : chamberSeamField T αχ ⟨x, ν⟩ =
      ((if x ν = -1 then αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) else 0 : ℝ) :
        ℂ) := by
    rw [chamberSeamField, seam_equivCubicalCell_mk]
  have hC : Circle.exp (q * (a ν +
        if x ν = -1 then αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) else 0)) =
      (Circle.exp (q * ∑ μ, a μ * (((x μ).val : ℝ) - h₀)))⁻¹ *
        Circle.exp (q * ∑ μ, a μ *
          ((((x + Pi.single ν 1 : Fin 3 → ZMod T) μ).val : ℝ) - h₀)) := by
    rw [← Circle.exp_neg, ← Circle.exp_add, Circle.exp_eq_exp]
    by_cases hx : x ν = -1
    · refine ⟨n, ?_⟩
      rw [ite_eq_left hx] at hv ⊢
      have hd : ((x ν + 1).val : ℝ) - (x ν).val = 1 - T := by linarith
      rw [hd] at hs
      linear_combination hn - q * hs
    · refine ⟨0, ?_⟩
      rw [ite_eq_right hx] at hv ⊢
      have hd : ((x ν + 1).val : ℝ) - (x ν).val = 1 := by linarith
      rw [hd] at hs
      rw [Int.cast_zero, zero_mul, add_zero]
      linear_combination -q * hs
  rw [linkPhaseC_linkEquiv, gaugeLinkField_linkEquiv, ZMod.torusCast_single, ← hC,
    Circle.coe_exp, Pi.add_apply, hseam]
  congr 1
  push_cast
  ring

/-- **The bond phases of a constant field plus the boundary character at a trivial total
holonomy** are those of the trivial link field conjugated by the gauge of the representatives. -/
theorem bondPhaseC_linkPhaseC_dirConst_add_chamberSeamField {T : ℕ} [NeZero T] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (a : Fin 3 → ℝ) (h₀ : ℝ)
    (hhol : ∀ ν, ∃ n : ℤ, q * (T * a ν +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n)
    (x : (Fin 3 → ZMod T) × SignedPerm (Fin 3)) (i : Fin 4) :
    bondPhaseC (ZMod.torusCast T) (linkPhaseC q
        ((fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((a l.dir : ℝ) : ℂ)) +
          chamberSeamField T αχ)) x i =
      (((Circle.toUnits (Circle.exp (q * ∑ μ, a μ * (((x.1 μ).val : ℝ) - h₀))))⁻¹ : ℂˣ) : ℂ) *
        bondPhaseC (ZMod.torusCast T) (fun _ ↦ (1 : ℂ)) x i *
        (Circle.toUnits (Circle.exp (q * ∑ μ, a μ *
          ((((chamberNeighbor (ZMod.torusCast T) x i).1 μ).val : ℝ) - h₀))) : ℂ) := by
  have h := bondPhaseC_mul_gaugeLinkField (ZMod.torusCast T) (fun _ ↦ (1 : ℂ))
    (fun y ↦ Circle.exp (q * ∑ μ, a μ * (((y μ).val : ℝ) - h₀))) x i
  have h1 : ((fun _ ↦ (1 : ℂ)) * fun b ↦ (gaugeLinkField (ZMod.torusCast T)
      (fun y ↦ Circle.exp (q * ∑ μ, a μ * (((y μ).val : ℝ) - h₀))) b : ℂ)) =
      linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ((a l.dir : ℝ) : ℂ)) +
        chamberSeamField T αχ) := by
    rw [linkPhaseC_dirConst_add_chamberSeamField q αχ a h₀ hhol]
    exact one_mul _
  rw [h1] at h
  exact h

variable (L : ℕ) [NeZero L]

/-- **The level phases of a constant field plus the boundary character on the fine torus of the
tower** (QED3_supplement.tex l.8659–8662; the aligned blocks do not meet the seam): the phase of
a fine site is the gauge of its representative divided by the transport `e^{i q c·y}` of its
block `y`, for the fine field `L^{-k} c` of the constant terminal field `c`. -/
theorem chamberSitePhase_dirConst_add_chamberSeamField (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (c : Fin 3 → ℝ)
    (x : Fin 3 → ZMod (towerSize L N k)) :
    chamberSitePhase L k q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
        ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + chamberSeamField (towerSize L N k) αχ) x =
      Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
          (((x μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))) *
        (Circle.toUnits (Circle.exp (q * ∑ μ, c μ *
          ((towerBlockMap L k N x μ).val : ℝ))))⁻¹ := by
  have hK : (L : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hKK : ((L : ℝ) ^ k)⁻¹ * (L : ℝ) ^ k = 1 := inv_mul_cancel₀ hK
  have hv : ∀ {M : ℕ} (e : towerSize L N k = M) (μ : Fin 3),
      (siteCast e x μ).val = (x μ).val := fun e μ ↦ by
    subst e
    rw [siteCast_rfl]
  have hterm : ∀ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
      ((blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) μ : ℤ) : ℝ) =
      ((L : ℝ) ^ k)⁻¹ * c μ * (((x μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)) -
        c μ * ((towerBlockMap L k N x μ).val : ℝ) := by
    intro μ
    have hb : (towerBlockMap L k N x μ).val = (x μ).val / L ^ k := by
      rw [towerBlockMap, val_torusBlockIndex, hv]
    have hmod : (((x μ).val % L ^ k : ℕ) : ℝ) + (L : ℝ) ^ k * (((x μ).val / L ^ k : ℕ) : ℝ) =
        ((x μ).val : ℝ) := by
      exact_mod_cast Nat.mod_add_div (x μ).val (L ^ k)
    have hoff : ((blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) μ : ℤ) : ℝ) =
        (((x μ).val % L ^ k : ℕ) : ℝ) - ((L ^ k / 2 : ℕ) : ℝ) := by
      simp only [LatticeGauge.blockOffset, Int.cast_sub, Int.cast_natCast, ← Int.natCast_emod]
    rw [hoff, hb]
    linear_combination ((L : ℝ) ^ k)⁻¹ * c μ * hmod -
      c μ * (((x μ).val / L ^ k : ℕ) : ℝ) * hKK
  have hsum : ∑ ν, ((L : ℝ) ^ k)⁻¹ * c ν *
      ((blockOffset (L ^ k) (fun ν ↦ ((x ν).val : ℤ)) ν : ℤ) : ℝ) =
      ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ * (((x μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)) -
        ∑ μ, c μ * ((towerBlockMap L k N x μ).val : ℝ) := by
    rw [Finset.sum_congr rfl fun μ _ ↦ hterm μ, Finset.sum_sub_distrib]
  rw [chamberSitePhase_add, Pi.mul_apply,
    chamberSitePhase_chamberSeamField L k (Dvd.intro N (towerSize_eq k).symm) q αχ,
    Pi.one_apply, mul_one]
  apply Units.ext
  rw [coe_chamberSitePhase_dirConst L k q (fun μ ↦ ((L : ℝ) ^ k)⁻¹ * c μ) x, hsum,
    Units.val_mul, Units.val_inv_eq_inv_val, Circle.toUnits_apply, Circle.toUnits_apply,
    Units.val_mk0, Units.val_mk0, ← Circle.coe_inv, ← Circle.coe_mul, ← Circle.exp_neg,
    ← Circle.exp_add, Circle.coe_exp]
  congr 1
  push_cast
  ring

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **The level-`k` coarse operator of a constant field at a trivial total holonomy is conjugate
to the free one** (QED3_supplement.tex l.4437, l.4577–4580): for balanced weights, a constant
terminal field `c` with `q (N c_ν + α_χ{ν}) ∈ 2πℤ` in every direction and a nonzero mesh, the
coarse operator of the fine field `L^{-k} c + A_χ` with its level-`k` block phases is the coarse
operator of the trivial link field and phases conjugated by the transports `e^{i q c·y}` of the
blocks `y`. -/
theorem coarseOperatorC_dirConst_add_chamberSeamField
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (k N : ℕ) [NeZero N] (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (c : Fin 3 → ℝ)
    (hhol : ∀ ν, ∃ n : ℤ, q * (N * c ν +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n)
    (η b μ : ℝ) (hη : η ≠ 0) :
    coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N) η b
        μ (linkPhaseC q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
          ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) + chamberSeamField (towerSize L N k) αχ))
        (chamberSitePhase L k q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k))
          (Fin 3) ↦ ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) +
            chamberSeamField (towerSize L N k) αχ)) =
      diagonal (fun e : (Fin 3 → ZMod N) × s ↦
          (((Circle.toUnits (Circle.exp (q * ∑ μ, c μ * ((e.1 μ).val : ℝ))))⁻¹ : ℂˣ) : ℂ)) *
        coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
          η b μ (fun _ ↦ 1) (fun _ ↦ 1) *
        diagonal (fun e : (Fin 3 → ZMod N) × s ↦
          ((Circle.toUnits (Circle.exp (q * ∑ μ, c μ * ((e.1 μ).val : ℝ))) : ℂˣ) : ℂ)) := by
  have hT : ((towerSize L N k : ℕ) : ℝ) = (L : ℝ) ^ k * N := by
    rw [towerSize_eq, Nat.cast_mul, Nat.cast_pow]
  have hK : (L : ℝ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hhol' : ∀ ν, ∃ n : ℤ, q * ((towerSize L N k : ℕ) * (((L : ℝ) ^ k)⁻¹ * c ν) +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n := by
    intro ν
    obtain ⟨n, hn⟩ := hhol ν
    refine ⟨n, ?_⟩
    rw [hT, ← hn, mul_comm ((L : ℝ) ^ k) (N : ℝ), mul_assoc, mul_inv_cancel_left₀ hK]
  have hψ : chamberSitePhase L k q ((fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k))
      (Fin 3) ↦ ((((L : ℝ) ^ k)⁻¹ * c l.dir : ℝ) : ℂ)) +
        chamberSeamField (towerSize L N k) αχ) = fun x ↦
      (1 : ℂˣ) * Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
          (((x μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))) *
        (Circle.toUnits (Circle.exp (q * ∑ μ, c μ *
          ((towerBlockMap L k N x μ).val : ℝ))))⁻¹ := by
    funext x
    rw [chamberSitePhase_dirConst_add_chamberSeamField L k N q αχ c x, one_mul]
  rw [hψ]
  exact coarseOperatorC_gauge (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N) η
    b μ hw (fun _ ↦ (1 : ℂ)) _ (fun _ ↦ (1 : ℂˣ))
    (fun y ↦ Circle.toUnits (Circle.exp (q * ∑ μ, ((L : ℝ) ^ k)⁻¹ * c μ *
      (((y μ).val : ℝ) - ((L ^ k / 2 : ℕ) : ℝ)))))
    (fun y ↦ Circle.toUnits (Circle.exp (q * ∑ μ, c μ * ((y μ).val : ℝ)))) hη
    (fun x i ↦ bondPhaseC_linkPhaseC_dirConst_add_chamberSeamField q αχ
      (fun ν ↦ ((L : ℝ) ^ k)⁻¹ * c ν) ((L ^ k / 2 : ℕ) : ℝ) hhol' x i)

/-- **The constant mode** `Ψ_u(y) = e^{-i θ·y/N} u` on the coarse torus `(ℤ/N)³`
(QED3_supplement.tex l.4455, `Ψ_u(y) = ℓ_⋆^{-3/2} e^{-i e_⋆ Ω·y} u`, without its normalisation):
the cell gauge `cellGauge N θ` of the holonomy `θ` at the representatives, times a constant
spinor `u`. -/
def towerConstantMode (N : ℕ) (θ : Fin 3 → ℝ) (u : s → ℂ) : (Fin 3 → ZMod N) × s → ℂ :=
  fun e ↦ (cellGauge N θ e.1 : ℂ) * u e.2

/-- **The coarse operator of the tower on the constant mode** (QED3_supplement.tex l.4577–4580,
`D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u`, `d = (b⁻¹ + μ⁻¹)⁻¹`, l.4424): for a Hermitian spin family, nonnegative
balanced weights, `ρ ≥ 0`, `L > 1`, `k ≥ 1`, a nonzero charge, a positive lattice mass and
holonomies `θ` with `θ_ν + q α_χ{ν} ∈ 2πℤ` in every direction, the coarse operator of the tower
at zero fluctuation and the constant terminal field `θ / (q N)` sends the constant mode to
`b_k μ / (μ + b_k)` times itself, `μ = L^k m`. -/
theorem towerCoarseOperator_zero_mulVec_towerConstantMode (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {m : ℝ} (hm : 0 < m) (θ : Fin 3 → ℝ)
    (hθ : ∀ ν, ∃ n : ℤ, θ ν + q * αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) =
      2 * Real.pi * n) (u : s → ℂ) :
    towerCoarseOperator L γ w ρ k N q αχ m (fun l ↦ θ l.dir / (q * N)) 0 *ᵥ
        towerConstantMode N θ u =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) • towerConstantMode N θ u := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (NeZero.pos L) k))
  have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hhol : ∀ ν, ∃ n : ℤ, q * (N * (θ ν / (q * N)) +
      αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) = 2 * Real.pi * n := by
    intro ν
    obtain ⟨n, hn⟩ := hθ ν
    refine ⟨n, ?_⟩
    have h1 : q * (N * (θ ν / (q * N)) +
        αχ (Set.powersetCard.ofCard (Finset.card_singleton ν))) =
        q * q⁻¹ * ((N : ℝ) * (N : ℝ)⁻¹) * θ ν +
          q * αχ (Set.powersetCard.ofCard (Finset.card_singleton ν)) := by ring
    rw [← hn, h1, mul_inv_cancel₀ hq, mul_inv_cancel₀ hN, one_mul, one_mul]
  have hPF : chamberPhotonField L k N (towerSize_eq k) (fun l ↦ θ l.dir / (q * N)) =
      fun l ↦ ((((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) : ℝ) : ℂ) := by
    have h1 : lineLandauMinimizer L N k (fun l ↦ θ l.dir / (q * N)) =
        fun l ↦ ((L : ℝ) ^ k)⁻¹ * (θ l.dir / (q * N)) :=
      lineLandauMinimizer_dirConst (L := L) (N := N) k (fun μ ↦ θ μ / (q * N))
    funext l
    obtain ⟨x, ν⟩ := l
    simp only [chamberPhotonField, h1, linkTransport_apply]
  have hsurj : Function.Surjective (towerBlockMap L k N) := fun z ↦
    ⟨(siteCast (towerSize_eq k)).symm (torusBlockCenter (L ^ k) N z), by
      rw [towerBlockMap, Equiv.apply_symm_apply, torusBlockIndex_torusBlockCenter]⟩
  have hfree := coarseOperatorC_one_mulVec_const (ZMod.torusCast (towerSize L N k)) hγ hw0 hwb
    hρ (towerBlockMap L k N) hsurj hη hb hμ (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (fun e ↦ card_filter_torusBlockIndex_siteCast (L ^ k) (towerSize_eq k) e) u
  obtain ⟨κ, hκ⟩ : ∃ κ : (Fin 3 → ZMod N) → ℂˣ, κ = fun y ↦
      Circle.toUnits (Circle.exp (q * ∑ μ, θ μ / (q * N) * ((y μ).val : ℝ))) := ⟨_, rfl⟩
  have hop : towerCoarseOperator L γ w ρ k N q αχ m (fun l ↦ θ l.dir / (q * N)) 0 =
      diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) *
        coarseOperatorC (n := 2) (ZMod.torusCast (towerSize L N k)) γ w ρ (towerBlockMap L k N)
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L : ℝ) ^ k * m) (fun _ ↦ 1)
          (fun _ ↦ 1) *
        diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (κ e.1 : ℂ)) := by
    subst hκ
    rw [towerCoarseOperator_zero L γ w ρ hwb k N q αχ m, hPF]
    exact coarseOperatorC_dirConst_add_chamberSeamField L γ w ρ hwb k N q αχ
      (fun μ ↦ θ μ / (q * N)) hhol _ _ _ hη.ne'
  have hmode : towerConstantMode N θ u = diagonal (fun e : (Fin 3 → ZMod N) × s ↦
      (((κ e.1)⁻¹ : ℂˣ) : ℂ)) *ᵥ fun e : (Fin 3 → ZMod N) × s ↦ u e.2 := by
    subst hκ
    funext e
    have hsum : q * ∑ μ, θ μ / (q * N) * ((e.1 μ).val : ℝ) =
        (∑ μ, θ μ * ((e.1 μ).val : ℝ)) / N := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      have h1 : q * (θ μ / (q * N) * ((e.1 μ).val : ℝ)) =
          q * q⁻¹ * (θ μ * ((e.1 μ).val : ℝ) / N) := by ring
      rw [h1, mul_inv_cancel₀ hq, one_mul]
    rw [Matrix.mulVec_diagonal, towerConstantMode]
    simp only [Units.val_inv_eq_inv_val, Circle.toUnits_apply, Units.val_mk0]
    rw [← Circle.coe_inv, ← Circle.exp_neg, hsum, cellGauge]
  have hκκ : diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (κ e.1 : ℂ)) *
      diagonal (fun e : (Fin 3 → ZMod N) × s ↦ (((κ e.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext e
    simp
  rw [hop, hmode, Matrix.mulVec_mulVec, Matrix.mul_assoc, hκκ, Matrix.mul_one,
    ← Matrix.mulVec_mulVec, hfree, Matrix.mulVec_smul]

/-- **The coarse operator of the tower on the constant mode at the antiperiodic data**
(QED3_supplement.tex l.4437, l.4455, l.4577–4580): at zero fluctuation, the constant terminal
field `Ω = π / (q N)` of the antiperiodic holonomy (`q Ω_ν N = π`) and the antiperiodic boundary
character `α_χ = π / q`, the coarse operator of the tower sends the constant mode
`e^{-i π ∑_ν y_ν / N} u` to `b_k μ / (μ + b_k)` times itself, `μ = L^k m`. -/
theorem towerCoarseOperator_zero_mulVec_towerConstantMode_pi (hγ : ∀ ν, (γ ν).IsHermitian)
    (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 ≤ ρ)
    (hL : 1 < L) {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {q : ℝ} (hq : q ≠ 0) {m : ℝ}
    (hm : 0 < m) (u : s → ℂ) :
    towerCoarseOperator L γ w ρ k N q (fun _ ↦ Real.pi / q) m
        (fun _ ↦ Real.pi / (q * N)) 0 *ᵥ towerConstantMode N (fun _ ↦ Real.pi) u =
      ((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
        ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ) •
          towerConstantMode N (fun _ ↦ Real.pi) u :=
  towerCoarseOperator_zero_mulVec_towerConstantMode L γ w ρ hγ hw0 hwb hρ hL hk N hq
    (fun _ ↦ Real.pi / q) hm (fun _ ↦ Real.pi) (fun _ ↦ ⟨1, by
      have h : q * (Real.pi / q) = Real.pi := by field_simp
      rw [h, Int.cast_one, mul_one, two_mul]⟩) u

end Constant

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.towerStepPhase_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerStepPhase_eq

/-- info:
'AbelianGauge.towerCoarseOperator_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_zero

/-- info:
'AbelianGauge.towerCoarseOperator_zero_mulVec_towerConstantMode'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_zero_mulVec_towerConstantMode

/-- info:
'AbelianGauge.towerCoarseOperator_zero_mulVec_towerConstantMode_pi'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.towerCoarseOperator_zero_mulVec_towerConstantMode_pi
