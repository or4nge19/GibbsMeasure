/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseSeamInsertion

/-!
# The insertion bounds of the coarse logarithm at the stop-level probe

The proof of prop:interacting-one-cell (QED3.tex 31a47c5 l.18220–18227) at the chamber data of
the stop level `k` (doubled Pauli spins, weights `(6, 6√2, 6√2, 6)`, `0 ≤ ρ ≤ 1`, odd `L > 1`, mesh
`L^{-k}`, penalty `b_k`, the blocks of side `L^k` of `(ℤ/(L^k N'))³`, mass `μ ≥ μ₋ > 0`, charge
`q`): the direction is the probe `a_k(t) = t ĉ` for a REAL bond field `ĉ` (l.17155–17158,
`𝒞(t) = t ĉ_c` at one cell) and the base is the seam `A_χ`. Here the curve `u ↦ u t ĉ + A_χ` is
written as `u ↦ (z e^{u c}, ψ e^{u d})` (`linkPhaseC_smul_add`, `chamberSitePhase_smul_add`), and
every hypothesis of `AffineSignedPerm.insertionBounds_coarseOperatorC_of_terminalInput` except the
terminal input is discharged from `|ĉ| ≤ M`, the support of `ĉ` in the blocks of `P` (the blocks
containing endpoints of the supporting bonds, l.18252–18253), and the smallness
`𝔦 = L^k |q| ‖t‖ M ≤ 1/4`: the bond charges `|q t ĉ| ≤ L^{-k} 𝔦`, the bond phases
`|e^{± i q (u t ĉ + A_χ)}| ≤ e^{1/4}` against the photon hop rows `3 (ρ + 1)`, the block phases
`|e^{± i q τ_k (u t ĉ + A_χ)}| ≤ e^{3𝔦/2}` (FBM1 eq:coarse-phase-bounds), and the phase direction
`|q t τ_k ĉ| ≤ (3/2) 𝔦` on the blocks of `P`, zero elsewhere (the real nested contour bound and
the locality of the nested phases). In the carrier's link variables (`q = e_k`, connections
`η_k ×` the printed field, AG/Renormalization/ChamberInputDensity) `𝔦 = e_* |t ĉ|_∞ = ε_B` of
l.17351. The fine operator at the seam is invertible (`isUnit_det_chamberOperators_of_im_eq_zero`),
and the covariance is `‖D_k(A_χ)⁻¹‖ ≤ b₋⁻¹ + 4/μ₋ = g_1`.

WEAKER than the print, first: a REDUCTION on ONE premise, the bound of the terminal input at the
seam `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block Schur norm (weight one; eq:interacting-terminal-input
l.17409–17413, Divergences QED3-ORDERED-CALIBRATION); `C_K' = 1328 𝒮²` where the proof writes
`C_K = 226 𝒮²`.

* `linkPhaseC_smul_add`, `chamberSitePhase_smul_add`: the link and block phases along `u B + A`.
* `insertionBounds_chamberProbe_of_terminalInput`: the two insertion bounds at the stop-level probe,
  in the form of premise (P3) of
  `AbelianGauge.exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero` at `C_K = 1328 𝒮²`.
* `exists_ne_zero_chamberProbe_terminalInput_data`: witness, the hypotheses hold at some `t ≠ 0`
  at every datum (with a volume-dependent `𝒮`).

## References

* QED3.tex 31a47c5: l.17155–17158, l.17351, l.17409–17413, l.17784, l.18220–18227, l.18252–18253.
* FBM1: *Chamber fermion locality and local integration*, eq:coarse-phase-bounds.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The link phases along an affine complex direction**: `e^{i q (u B + A)} = e^{i q A} e^{u c}`
with `c = i q B`. -/
theorem linkPhaseC_smul_add {n : ℕ} {X : Type*} [AddCommGroup X] (q : ℝ)
    (B A : LatticeLink X (Fin (n + 1)) → ℂ) (u : ℂ) :
    linkPhaseC q (u • B + A) = fun l ↦ linkPhaseC q A l *
      Complex.exp (u * (Complex.I * q * B (LatticeLink.equivCubicalCell.symm l))) := by
  funext l
  simp only [linkPhaseC, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Complex.exp_add]
  congr 1
  ring

/-- **The block phases along an affine complex direction**: `e^{i q τ_k (u B + A)} =
e^{i q τ_k A} e^{u d}` with `d = i q τ_k B` (`τ_k` is complex linear). -/
theorem chamberSitePhase_smul_add (L : ℕ) (k : ℕ) {T : ℕ} (q : ℝ)
    (B A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (u : ℂ) :
    chamberSitePhase L k q (u • B + A) = chamberSitePhase L k q A * fun x ↦
      Units.mk0 (Complex.exp (u * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift
          (fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) (x, 1)))) (Complex.exp_ne_zero _) := by
  funext x
  refine Units.ext ?_
  simp only [chamberSitePhase, Pi.mul_apply, Units.val_mul, coe_expPhaseC, Units.val_mk0,
    ← Complex.exp_add]
  congr 1
  have h : (fun b ↦ (u • B + A) (LatticeLink.equivCubicalCell.symm b)) =
      u • (fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) +
        fun b ↦ A (LatticeLink.equivCubicalCell.symm b) := rfl
  rw [h, map_add, map_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `e^{1/4} ≤ 4/3`. -/
theorem exp_one_div_four_le : Real.exp (1 / 4) ≤ 4 / 3 := by
  have hb := Real.exp_bound' (x := 1 / 4) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

/-- `‖e^{i q w}‖ ≤ e^c` and `‖e^{i q w}⁻¹‖ ≤ e^c` when `|q Im w| ≤ c`. -/
theorem norm_exp_I_mul_le_and_inv_le {q c : ℝ} {w : ℂ} (h : |q * w.im| ≤ c) :
    ‖Complex.exp (Complex.I * q * w)‖ ≤ Real.exp c ∧
      ‖(Complex.exp (Complex.I * q * w))⁻¹‖ ≤ Real.exp c := by
  have hre : (Complex.I * q * w).re = -(q * w.im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im]
    ring
  rw [norm_inv, Complex.norm_exp, hre]
  constructor
  · exact Real.exp_le_exp.2 ((neg_le_abs _).trans h)
  · rw [← Real.exp_neg, neg_neg]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans h)

open scoped Matrix.Norms.L2Operator in
/-- **Reduction of the two insertion bounds at the stop-level probe to the terminal input**
(QED3.tex 31a47c5 l.18220–18227 at `𝒞(t) = t ĉ` of l.17155–17158; `g_1 = b₋⁻¹ + 4/μ₋` l.17784).
PREMISE, named first: the bound of the terminal input at the seam, `‖F_k(A_χ)⁻¹‖ ≤ 𝒮` in the block
Schur norm (eq:interacting-terminal-input l.17409–17413; Divergences QED3-ORDERED-CALIBRATION);
the invertibility of `F_k(A_χ)` is discharged (`isUnit_det_chamberOperators_of_im_eq_zero`). At the
chamber data of the stop level (`0 ≤ ρ ≤ 1`, odd `L > 1`, `k ≥ 1`, `μ ≥ μ₋ > 0`, any charge and
real character), for a REAL bond field `ĉ` with `|ĉ| ≤ M` whose supporting bonds have both
endpoint blocks in `P`, and `t` with `𝔦 = L^k |q| ‖t‖ M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2`: the insertion
`X(t) = D_k(A_χ)⁻¹ (D_k(t ĉ + A_χ) - D_k(A_χ))` has `‖X(t)‖ ≤ 2 g_1 C_K' 𝔦` and
`‖X(t)‖_{𝔖_1} ≤ 4 g_1 C_K' 𝔦 |P|`, `C_K' = 1328 𝒮²`: premise (P3) of
`AbelianGauge.exists_chargeCeiling_abs_referenceFreeCoeff_le_of_levelZero` at `C_K = 1328 𝒮²` and
`e_*^{2ε} ≥ 𝔦`. WEAKER than the print: the terminal input is a premise; `C_K'` for the proof's
`C_K`. NOT the source statement. -/
theorem insertionBounds_chamberProbe_of_terminalInput {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ) [NeZero N']
    [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm) (hμm : μm ≤ μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {P : Finset (Fin 3 → ZMod N')}
    (hĉP : ∀ (y : Fin 3 → ZMod (L ^ k * N')) (ν : Fin 3), ĉ ⟨y, ν⟩ ≠ 0 →
      torusBlockIndex (L ^ k) N' y ∈ P ∧ torusBlockIndex (L ^ k) N' (y + Pi.single ν 1) ∈ P)
    {M : ℝ} (hM : ∀ l, |ĉ l| ≤ M) (t : ℂ) (h𝔦 : ((L : ℝ) ^ k * |q| * ‖t‖ * M) ≤ 1 / 4) {𝒮 : ℝ}
        (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮)
    (hsmall : 146 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 𝒮 ≤ 1 / 2) :
    ‖(coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ *
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))‖ ≤ 2 *
          ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * ((L : ℝ) ^ k * |q| * ‖t‖ * M) ∧
    traceNorm ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ *
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))) ≤ 4 *
          ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * #P := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := by positivity
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ⟨0, 0⟩)
  have hε : 0 ≤ ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by positivity
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M) = |q| * ‖t‖ * M := by
    push_cast
    field_simp
  have hqtM : |q| * ‖t‖ * M ≤ 1 / 4 :=
    calc |q| * ‖t‖ * M ≤ (L : ℝ) ^ k * (|q| * ‖t‖ * M) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = ((L : ℝ) ^ k * |q| * ‖t‖ * M) := by ring
      _ ≤ 1 / 4 := h𝔦
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k := hbm0.trans_le hbm
  have hμ : 0 < μ := hμm0.trans_le hμm
  have hAim : ∀ l, (chamberSeamField (L ^ k * N') αχ l).im = 0 := fun l ↦ by
    simp only [chamberSeamField, Complex.ofReal_im]
  have hF := (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hρ L hL k hk
    (N' := N') rfl hμ q _ hAim).1
  obtain ⟨r, hr⟩ := exists_eq_ofReal_of_im_eq_zero hAim
  have hz : linkPhaseC q (chamberSeamField (L ^ k * N') αχ) = fun b ↦
      ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) := by
    rw [hr]
    exact linkPhaseC_ofReal_eq_circle q r
  have hψ1 := norm_chamberSitePhase_of_im_eq_zero L k q hAim
  have hN : ∀ e, #{x : Fin 3 → ZMod (L ^ k * N') |
      torusBlockIndex (L ^ k) N' (siteCast rfl x) = e} = (L ^ k) ^ 3 :=
    card_filter_torusBlockIndex_siteCast (L ^ k) rfl
  have hcov := norm_inv_coarseOperatorC_le_of_circle (ZMod.torusCast (L ^ k * N')) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        isHermitian_chamberGamma hρ
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L))) hN
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))
    hψ1 (by rw [← hz]; exact hF) hbm0 hbm hμm0 hμm
  rw [← hz] at hcov
  have him : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ l,
      |q * (((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) l).im| ≤
          |q| * ‖t‖ * M := by
    intro u hu l
    have hA0 := hAim l
    have e : (((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) l).im = u
        * (t.im * ĉ l) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Complex.add_im, hA0, add_zero,
        Complex.im_ofReal_mul, Complex.im_mul_ofReal]
    rw [e, abs_mul, abs_mul, abs_mul, abs_of_nonneg hu.1]
    exact mul_le_mul_of_nonneg_left (by
      calc u * (|t.im| * |ĉ l|) ≤ 1 * (‖t‖ * M) :=
            mul_le_mul hu.2 (mul_le_mul (Complex.abs_im_le_norm t) (hM l) (abs_nonneg _)
              (norm_nonneg _)) (by positivity) zero_le_one
        _ = ‖t‖ * M := one_mul _) (abs_nonneg _) |>.trans_eq (by ring)
  have hcb : ∀ b, ‖Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ)))
      (LatticeLink.equivCubicalCell.symm b)‖ ≤
      |q| * ‖t‖ * M := fun b ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, one_mul]
    calc |q| * (‖t‖ * |ĉ (LatticeLink.equivCubicalCell.symm b)|) ≤ |q| * (‖t‖ * M) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hM _) (norm_nonneg _))
            (abs_nonneg _)
      _ = |q| * ‖t‖ * M := by ring
  have hcε : ∀ x, ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b))
      x (Fin.last 3)‖ ≤
      ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * ‖t‖ * M) := fun x ↦ by
    rw [hηε]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb _
    · rw [norm_neg]
      exact hcb _
    · exact absurd rfl h1
  have hcP : ∀ x, bondChargeC (ZMod.torusCast (L ^ k * N'))
      (fun b ↦ Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b))
      x (Fin.last 3) ≠ 0 →
      torusBlockIndex (L ^ k) N' (siteCast rfl x.1) ∈ P ∧
        torusBlockIndex (L ^ k) N'
          (siteCast rfl (chamberNeighbor (ZMod.torusCast (L ^ k * N')) x (Fin.last 3)).1) ∈ P := by
    intro x hx
    simp only [siteCast_rfl]
    rw [chamberNeighbor_last_fst, ZMod.torusCast_single]
    unfold bondChargeC at hx
    split_ifs at hx with h1 h2
    · simp only [Pi.smul_apply, smul_eq_mul, LatticeLink.equivCubicalCell_symm_linkEquiv] at hx
      have hc : ĉ ⟨x.1, x.2.right 0⟩ ≠ 0 := fun h0 ↦ hx (by rw [h0]; simp)
      obtain ⟨h3, h4⟩ := hĉP _ _ hc
      rw [h2]
      simpa using And.intro h3 h4
    · simp only [Pi.smul_apply, smul_eq_mul, LatticeLink.equivCubicalCell_symm_linkEquiv,
        ZMod.torusCast_single, neg_ne_zero] at hx
      have hc : ĉ ⟨x.1 - Pi.single (x.2.right 0) 1, x.2.right 0⟩ ≠ 0 :=
        fun h0 ↦ hx (by rw [h0]; simp)
      obtain ⟨h3, h4⟩ := hĉP _ _ hc
      have h2' : x.2.left (x.2.right 0) = -1 := (Int.units_eq_one_or _).resolve_left h2
      rw [h2']
      rw [sub_add_cancel] at h4
      simpa [sub_eq_add_neg] using And.intro h4 h3
    · exact absurd rfl h1
  have hhop : ∀ (r : SignedPerm (Fin 3)) (α : Fin 2 ⊕ Fin 2), ∑ α',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) α α'‖ ≤
        3 * (ρ + 1) := fun r α ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r α).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  have hψb : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ x,
      ‖(chamberSitePhase L k q
          ((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) ∧
      ‖(((chamberSitePhase L k q
          ((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ) x)⁻¹ : ℂˣ) :
          ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) / 2) := by
    intro u hu x
    have h := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        hLo hε
      (fun b ↦ ((u : ℂ) • (t • (fun l ↦ (ĉ l : ℂ))) + chamberSeamField (L ^ k * N') αχ)
          (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him u hu _).trans (le_of_eq ?_)
        field_simp) (x, 1)
    refine ⟨h.1.trans_eq ?_, h.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hd : ∀ x : Fin 3 → ZMod (L ^ k * N'), ‖Complex.I * q * nestedPhaseMap
      (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1)‖ ≤
      3 / 2 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) *
          (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ P then 1 else 0) := by
    intro x
    have hBT : (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) =
        t • (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) := rfl
    have hsm : nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1) =
        t * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
            (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1) := by
      rw [hBT, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsm]
    split_ifs with hx
    · have key : ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ))
          (x, 1)‖ ≤ 3 / 2 * ((L : ℝ) ^ k * M) := by
        rw [nestedPhaseMap_ofReal, Complex.norm_real]
        refine (norm_nestedContourSumₗ_le_of_le_div_pow _ hLo k _ (ε := (L : ℝ) ^ k * M)
          (by positivity) fun l ↦ ?_).trans (le_of_eq ?_)
        · rw [Real.norm_eq_abs, mul_div_cancel_left₀ _ hLk.ne']
          exact hM _
        · rw [Fintype.card_fin]
          norm_num
      calc ‖Complex.I * q * (t * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
            (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1))‖ =
            |q| * ‖t‖ * ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
              (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1)‖ := by
            simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
            ring
        _ ≤ |q| * ‖t‖ * (3 / 2 * ((L : ℝ) ^ k * M)) :=
            mul_le_mul_of_nonneg_left key (by positivity)
        _ = 3 / 2 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 1 := by ring
    · have h0 := norm_nestedPhaseMap_le_of_block (L := L) (k := k) (N' := N') hLo
        (fun b ↦ ((ĉ (LatticeLink.equivCubicalCell.symm b) : ℝ) : ℂ)) (x, 1) 0 fun y μ hy ↦ by
          simp only [LatticeLink.equivCubicalCell_symm_linkEquiv, Complex.norm_real,
            Real.norm_eq_abs]
          by_contra hne
          have hc0 : ĉ ⟨y, μ⟩ ≠ 0 := fun h ↦ hne (by rw [h, abs_zero])
          apply hx
          have hyP := (hĉP y μ hc0).1
          have e : torusBlockIndex (L ^ k) N' (siteCast rfl x) = torusBlockIndex (L ^ k) N' y := by
            rw [siteCast_rfl]
            exact hy.symm
          rw [e]
          exact hyP
      rw [mul_zero] at h0
      rw [norm_le_zero_iff.1 h0, mul_zero, mul_zero, norm_zero, mul_zero]
  have key := insertionBounds_coarseOperatorC_of_terminalInput (ZMod.torusCast (L ^ k * N'))
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
    sum_smul_bondDirection_standard hη hb.le hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le card_filter_faceNeighbour_le' (ω := fun _ _ ↦ (1 : ℝ≥0))
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
    (fun _ _ _ ↦ by rw [NNReal.coe_one]; exact Real.one_le_exp zero_le_one) (by simp)
    (c := (fun b ↦ Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ)))
        (LatticeLink.equivCubicalCell.symm b))) (P := P) hε (Real.exp_pos _).le (by positivity)
        hθh h𝔦 hcP hcε hhop
    (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ))
        (U :=
        (fun r x ↦ Units.mk0
        (Complex.exp
        (r * (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1))
            (fun _ _ ↦ rfl) hd
    (fun u hu x _ ↦ by
      rw [← linkPhaseC_smul_add q (t • (fun l ↦ (ĉ l : ℂ))) (chamberSeamField (L ^ k * N') αχ)
          (u : ℂ)]
      unfold bondPhaseC
      split_ifs
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).1
      · exact (norm_exp_I_mul_le_and_inv_le ((him u hu _).trans hqtM)).2
      · rw [norm_one]
        exact Real.one_le_exp (by norm_num))
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q (t • (fun l ↦ (ĉ l : ℂ)))
          (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      exact (hψb u hu x).1)
    (fun u hu x ↦ by
      rw [← chamberSitePhase_smul_add L k q (t • (fun l ↦ (ĉ l : ℂ)))
          (chamberSeamField (L ^ k * N') αχ) (u : ℂ)]
      exact (hψb u hu x).2)
    h𝒮 hF hS hsmall hcov.2 (T := 1) ⟨zero_le_one, le_rfl⟩
  have e1 :
      (fun l ↦ linkPhaseC q (chamberSeamField (L ^ k * N') αχ) l * Complex.exp (((1 : ℝ) : ℂ) *
      (Complex.I * q * (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm l)))) =
        linkPhaseC q (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ) := by
    rw [Complex.ofReal_one, ← linkPhaseC_smul_add q (t • (fun l ↦ (ĉ l : ℂ)))
        (chamberSeamField (L ^ k * N') αχ) 1, one_smul]
  have e2 :
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ) * fun x ↦ Units.mk0
      (Complex.exp
      (((1 : ℝ) : ℂ) *
      (Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (t • (fun l ↦ (ĉ l : ℂ))) (LatticeLink.equivCubicalCell.symm b)) (x, 1))))
            (Complex.exp_ne_zero _)) = chamberSitePhase L k q
            (t • (fun l ↦ (ĉ l : ℂ)) + chamberSeamField (L ^ k * N') αχ) := by
    rw [Complex.ofReal_one, ← chamberSitePhase_smul_add L k q (t • (fun l ↦ (ĉ l : ℂ)))
        (chamberSeamField (L ^ k * N') αχ) 1, one_smul]
  rw [e1, e2] at key
  exact key

/-- **Witness: the hypotheses of `insertionBounds_chamberProbe_of_terminalInput` hold at some
`t ≠ 0`** at every datum of the stop level (any `L`, `k`, `N'`, `ρ`, `μ`, charge, character and
`M ≥ 0`): with `𝒮 = max(1, ‖F_k(A_χ)⁻¹‖)` and `t = 1/(876 𝒮 L^k (|q| + 1)(M + 1))`, the terminal
input bound, `𝒮 ≥ 1`, `𝔦 = L^k |q| ‖t‖ M ≤ 1/4` and `146 𝔦 𝒮 ≤ 1/2` hold. The `𝒮` of this witness
depends on the volume; the print's terminal input is a VOLUME-UNIFORM bound, which this witness does
not give (Divergences QED3-ORDERED-CALIBRATION). -/
theorem exists_ne_zero_chamberProbe_terminalInput_data {ρ : ℝ} (L : ℕ) [NeZero L] (k : ℕ)
    (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] (μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        {M : ℝ}
    (hM0 : 0 ≤ M) :
    ∃ t : ℂ, t ≠ 0 ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ 𝒮 ∧
      ((L : ℝ) ^ k * |q| * ‖t‖ * M) ≤ 1 / 4 ∧ 146 * ((L : ℝ) ^ k * |q| * ‖t‖ * M) * 𝒮 ≤ 1 / 2 := by
  obtain ⟨S, hS1, hSb⟩ : ∃ S : ℝ, 1 ≤ S ∧
      (blockMajorantNorm (fun _ _ ↦ (1 : ℝ≥0))
          (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (fun a : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl a.1.1))
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * N') αχ)))⁻¹ : ℝ) ≤ S :=
    ⟨max 1 _, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (L : ℝ) ^ k * (|q| + 1) * (M + 1) := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hK0 : 0 < K := by rw [hK]; positivity
  have hS0 : 0 < S := by linarith
  have hKne := hK0.ne'
  have hSne := hS0.ne'
  have hqM : (L : ℝ) ^ k * |q| * M ≤ K := by
    rw [hK]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith [abs_nonneg q]) (by positivity))
      (by linarith) hM0 (by positivity)
  have ht : ‖(((1 / (876 * S * K)) : ℝ) : ℂ)‖ = 1 / (876 * S * K) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hE : (L : ℝ) ^ k * |q| * (1 / (876 * S * K)) * M ≤ 1 / (876 * S) :=
    calc (L : ℝ) ^ k * |q| * (1 / (876 * S * K)) * M =
          ((L : ℝ) ^ k * |q| * M) * (1 / (876 * S * K)) := by ring
      _ ≤ K * (1 / (876 * S * K)) := mul_le_mul_of_nonneg_right hqM (by positivity)
      _ = 1 / (876 * S) := by field_simp
  refine ⟨(((1 / (876 * S * K)) : ℝ) : ℂ), ?_, S, hS1, hSb, ?_, ?_⟩
  · rw [Ne, Complex.ofReal_eq_zero]
    positivity
  · rw [ht]
    exact hE.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  · rw [ht]
    calc 146 * ((L : ℝ) ^ k * |q| * (1 / (876 * S * K)) * M) * S ≤
          146 * (1 / (876 * S)) * S := by gcongr
      _ = 1 / 6 := by field_simp; norm_num
      _ ≤ 1 / 2 := by norm_num

end AbelianGauge
