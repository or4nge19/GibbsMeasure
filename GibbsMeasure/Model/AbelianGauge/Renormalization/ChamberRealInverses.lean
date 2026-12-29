/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepRealInverse
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityReality
public import GibbsMeasure.Model.ChamberDirac.BlockOperatorAccretive

/-!
# The step operators are invertible at every real connection

QED3.tex 31a47c5 prop:rg-step-real-inverses (l.10297–10302): "Let `B` be real and `μ > 0`. The
operators `𝒟_k(B)` and `K_k(B)` are invertible at every level. In particular `det D_k(0)` and
`δZ_k(0)` are nonzero, including the determinants on the chamber space `𝒱_0`." The proof
(l.10304–10331) is the accretivity of `G = D_B + μ`, of `G + b_k Q*Q`, of the Schur complement
`D_k` (`Re D_k ≥ b_k⁻¹ D_k* D_k`) and of `K_k = D_k + b_L P_L`; its abstract form is
`ChamberDirac.isUnit_det_terminalCoarseMaps_and_inv_mul_re_le`.

* `AffineSignedPerm.isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle` and
  `AffineSignedPerm.isUnit_det_terminalFineMaps_coarseOperatorC_of_circle`: at every `U(1)`
  connection, for every mesh `η > 0`, penalty `b > 0`, mass `μ > 0`, blocks of equal size and
  phases of modulus one, the fine operator `R = η⁻¹ ∑ Δᵢ + μ`, the blocked operator `F_∞`, the
  coarse operator `D` and `K = D + b' 𝒜♯𝒜` (`b' ≥ 0`) are invertible.
* `AbelianGauge.isUnit_det_chamberOperators_of_im_eq_zero`,
  `AbelianGauge.isUnit_det_chamberTwoLevel_of_im_eq_zero`: the print's proposition at the
  level-`j` chamber operators (`j ≥ 1`, every real link field `B`, every charge, every `μ > 0`,
  no charge ceiling, no condition on the cube side): `F_∞(B)`, `D_j(B)` and `K_j(B)` (the
  operators of INV-k, `exists_chargeCeiling_isUnit_det_chamberTwoLevel`).
* `AbelianGauge.isUnit_det_chamberOperators_levelZero_of_im_eq_zero`: level zero,
  `𝒟_0(B) = D_B + μ` and `K_0 = F_0 = D_B + μ + b_L (Q J*)♯ (Q J*)` on the chamber modes.
* `AbelianGauge.isUnit_det_coarseOperatorC_chamberSeamField`,
  `AbelianGauge.isUnit_det_chamberTwoLevel_chamberSeamField` and
  `AbelianGauge.isUnit_det_coarseOperatorC_seam_step`: the reference determinants
  `det D_j(A_χ)`, `δZ_j(A_χ) = det K_j(A_χ)` of the densities (the print's `det D_k(0)`,
  `δZ_k(0)` on the antiperiodic space) are nonzero at every real character; at the step data,
  `det D_k(A_χ)` and `det D_{k+1}(A'_χ)` (RV106 F6) with no charge ceiling.
* `AbelianGauge.isUnit_det_chamberTwoLevel_chamberGamma_of_im_eq_zero`: the printed data
  (`γ_μ = diag(σ_μ, -σ_μ)`, weights `(6, 6√2, 6√2, 6)`), the witness of the hypotheses on `γ`, `w`.

## References

* QED3.tex 31a47c5: prop:rg-step-real-inverses l.10297–10302, its proof l.10304–10331; the
  averages and their adjoints at real connections l.10272–10295; the input density
  eq:rg-step-input-density l.10650–10658.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The fine, blocked and coarse operators at a `U(1)` connection are invertible** (QED3.tex
31a47c5 prop:rg-step-real-inverses l.10297–10331, the level `k ≥ 1` part at any mesh): for a
Hermitian spin family, nonnegative balanced weights, `ρ ≥ 0`, `η > 0`, `b > 0`, `μ > 0`, blocks of
`N ≠ 0` sites, link phases `z = u` of modulus one and averaging phases `ψ` of modulus one, the
fine operator `R = η⁻¹ ∑ᵢ Δᵢ(u) + μ` (`Re R ≥ μ`, `mul_sum_norm_sq_le_re_dotProduct_fineOperator_
mulVec`), the blocked operator `F_∞ = R + b Q♯Q` and the coarse operator `D = b - b Q H` are
invertible (`Q♯ = N |SignedPerm| Qᴴ`, `blockLiftUnits_eq_smul_conjTranspose`). -/
theorem isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) {η b μ : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) :
    IsUnit ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun l ↦ (u l : ℂ)) i +
        (μ : ℂ) • 1).det ∧
      IsUnit (blockedOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det ∧
      IsUnit (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ).det := by
  have hR : ∀ v, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ
      (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1) *ᵥ v)).re := fun v ↦ by
    have h := mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb hη
      u v
    rw [RCLike.re_to_complex] at h
    have h2 : (star v ⬝ᵥ v).re = ∑ a, ‖v a‖ ^ 2 := Matrix.re_star_dotProduct_self v
    rw [h2]
    exact h
  have hc : (0 : ℝ) ≤ ((N * Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ hψ v.1)
    (Nat.mul_ne_zero hN0 Fintype.card_ne_zero) (card_filter_chamber_eq β hN)
  refine ⟨Matrix.isUnit_det_of_mul_re_le hμ hR, ?_, ?_⟩
  · have h := ChamberDirac.isUnit_det_terminalFineMaps_of_accretive (blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1)) hμ (mul_nonneg hb.le hc) hR
    rw [← hQ] at h
    exact h
  · have h := (ChamberDirac.isUnit_det_terminalCoarseMaps_and_inv_mul_re_le (blockAverageUnits
      (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1)) hb hc hμ hR).1
    rw [← hQ] at h
    exact h

/-- **`K = D + b' 𝒜♯𝒜` at a `U(1)` connection is invertible** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10330: "Adding `b_L P_L ≥ 0` shows that `K_k` is invertible"): with
the hypotheses of `isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle`, a second
block map `π` with blocks of `N' ≠ 0` coarse sites, phases `χ` of modulus one and `b' ≥ 0`. -/
theorem isUnit_det_terminalFineMaps_coarseOperatorC_of_circle
    (p : (Fin (n + 1) → ℤ) →+ X) {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i) (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {ρ : ℝ} (hρ : 0 ≤ ρ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) {η b μ : ℝ}
    (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ} (hN0 : N ≠ 0)
    (hN : ∀ e, #{x | β x = e} = N) (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (ψ : X → ℂˣ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ = 1) {B' : Type*} [DecidableEq B'] [Fintype B'] (π : B → B')
    (χ : B → ℂˣ) (hχ : ∀ e, ‖(χ e : ℂ)‖ = 1) {N' : ℕ} (hN'0 : N' ≠ 0)
    (hN' : ∀ e', #{e | π e = e'} = N') {bL : ℝ} (hbL : 0 ≤ bL) :
    IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC p γ w ρ β η b μ (fun l ↦ (u l : ℂ)) ψ)
      (blockAverageUnits (s := s) π χ) (blockLiftUnits (s := s) π χ) bL).det := by
  have hR : ∀ v, μ * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ
      (fun l ↦ (u l : ℂ)) i + (μ : ℂ) • 1) *ᵥ v)).re := fun v ↦ by
    have h := mul_sum_norm_sq_le_re_dotProduct_fineOperator_mulVec p γ w ρ η μ hγ hρ hw0 hwb hη
      u v
    rw [RCLike.re_to_complex] at h
    have h2 : (star v ⬝ᵥ v).re = ∑ a, ‖v a‖ ^ 2 := Matrix.re_star_dotProduct_self v
    rw [h2]
    exact h
  have hc : (0 : ℝ) ≤ ((N * Fintype.card (SignedPerm (Fin (n + 1))) : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  have hQ := blockLiftUnits_eq_smul_conjTranspose (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ hψ v.1)
    (Nat.mul_ne_zero hN0 Fintype.card_ne_zero) (card_filter_chamber_eq β hN)
  have hQ₁ := blockLiftUnits_eq_smul_conjTranspose (s := s) π χ hχ hN'0 hN'
  have h := ChamberDirac.isUnit_det_terminalFineMaps_terminalCoarseMaps (blockAverageUnits
    (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))
    (blockAverageUnits (s := s) π χ) hb hc hμ (mul_nonneg hbL (Nat.cast_nonneg N')) hR
  rw [← hQ, ← hQ₁] at h
  exact h

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The block phases of a real connection have modulus one** (QED3.tex 31a47c5 l.10289–10291:
"For a real `B` the inverse phases in the embeddings are the complex conjugates of the averaging
phases"): `‖e^{i q τ_k B}‖ = 1` for a real link field `B` (`nestedPhaseMap_star`). -/
theorem norm_chamberSitePhase_of_im_eq_zero (L k : ℕ) {T : ℕ} (q : ℝ)
    {B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hB : ∀ l, (B l).im = 0)
    (x : Fin 3 → ZMod T) : ‖(chamberSitePhase L k q B x : ℂ)‖ = 1 :=
  norm_coe_expPhaseC_eq_one_of_star q _ (nestedPhaseMap_star (ZMod.torusCast T) L k ZMod.torusLift)
    (funext fun b ↦ by rw [Pi.star_apply, RCLike.star_def]; exact Complex.conj_eq_iff_im.2 (hB _))
    (x, 1)

/-- **The one-step block phases of a real connection have modulus one** (QED3.tex 31a47c5
l.10289–10291): `‖e^{i q τB(z', z)}‖ = 1` for a real link field `B` (`coarseTransportMap_star`). -/
theorem norm_chamberBlockPhase_of_im_eq_zero (L k N : ℕ) {T : ℕ} (q : ℝ)
    {B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hB : ∀ l, (B l).im = 0)
    (z : Fin 3 → ZMod (L * N)) : ‖(chamberBlockPhase L k N q B z : ℂ)‖ = 1 :=
  norm_coe_expPhaseC_eq_one_of_star q _ (coarseTransportMap_star (ZMod.torusCast T) L k (L * N))
    (funext fun b ↦ by rw [Pi.star_apply, RCLike.star_def]; exact Complex.conj_eq_iff_im.2 (hB _))
    z

/-- A real link field is the complexification of its real part. -/
theorem exists_eq_ofReal_of_im_eq_zero {Y : Type*} {B : Y → ℂ} (hB : ∀ l, (B l).im = 0) :
    ∃ r : Y → ℝ, B = fun l ↦ (r l : ℂ) :=
  ⟨fun l ↦ (B l).re, funext fun l ↦ Complex.ext rfl (by simp [hB l])⟩

/-- The link phases of a real link field `r` are the `U(1)` phases `e^{i q r}`. -/
theorem linkPhaseC_ofReal_eq_circle {T : ℕ} (q : ℝ)
    (r : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    linkPhaseC q (fun l ↦ (r l : ℂ)) = fun b ↦
      ((Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) := by
  funext b
  simp only [linkPhaseC, Circle.coe_exp]
  congr 1
  push_cast
  ring

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **prop:rg-step-real-inverses at the level-`j` chamber operators** (QED3.tex 31a47c5
l.10297–10331, `j ≥ 1`): for a Hermitian spin family `γ`, nonnegative balanced weights `w`,
`ρ ≥ 0`, `L > 1`, a torus `T = L^j N'`, a mass `μ > 0`, every charge `q` and every REAL link field
`B` (`Im B = 0`), the blocked operator `F_∞(B) = η_j⁻¹ ∑ Δᵢ + μ + b_j 𝒬♯𝒬` and the coarse operator
`D_j(B)` of the level-`j` data (mesh `L^{-j}`, penalty `b_j = blockPenaltyCoeff L j`, the blocks
`torusBlockIndex (L^j) N'`, the phases `chamberSitePhase L j q B`) are invertible. No charge
ceiling and no condition on the cube side: the print's proposition, of which INV-k
(`exists_chargeCeiling_isUnit_det_chamberTwoLevel`) is the complex-connection extension under a
ceiling. -/
theorem isUnit_det_chamberOperators_of_im_eq_zero {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (hL : 1 < L) (j : ℕ) (hj : 1 ≤ j) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ j * N')
    {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hB : ∀ l, (B l).im = 0) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B)).det ∧
      IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L j) μ (linkPhaseC q B) (chamberSitePhase L j q B)).det := by
  have hψ := norm_chamberSitePhase_of_im_eq_zero L j q hB
  obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) j :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hj)
  have hη : (0 : ℝ) < ((L ^ j : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j))
  have H := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast T) hγ hw0 hwb hρ (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) hη hb hμ
    (pow_ne_zero 3 (pow_ne_zero j (NeZero.ne L))) (card_filter_torusBlockIndex_siteCast (L ^ j) hT)
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b))) _ hψ
  rw [← linkPhaseC_ofReal_eq_circle q r] at H
  exact H.2

/-- **prop:rg-step-real-inverses for `K_k`** (QED3.tex 31a47c5 l.10297–10331, `k ≥ 1`): with the
hypotheses of `isUnit_det_chamberOperators_of_im_eq_zero` on the torus `T = L^k (L N)`,
`K_k(B) = D_k(B) + b_L 𝒜♯(B) 𝒜(B)` (`b_L = 1/L`, `𝒜 = Q(B)` the one-step average with the phases
`chamberBlockPhase`; the operator of INV-k) is invertible at every real link field. -/
theorem isUnit_det_chamberTwoLevel_of_im_eq_zero {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (hL : 1 < L) (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {T : ℕ} [NeZero T]
    (hT : T = L ^ k * (L * N)) {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (hB : ∀ l, (B l).im = 0) :
    IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det := by
  have hψ := norm_chamberSitePhase_of_im_eq_zero L k q hB
  have hχ := norm_chamberBlockPhase_of_im_eq_zero L k N q hB
  obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ :=
    inv_pos.2 (Nat.cast_pos.2 (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) k))
  have hN' : ∀ e', #{e : Fin 3 → ZMod (L * N) | torusBlockIndex L N e = e'} = L ^ 3 := by
    intro e'
    have h := card_filter_torusBlockIndex_siteCast (T := L * N) L rfl e'
    simp only [siteCast_rfl] at h
    exact h
  have H := isUnit_det_terminalFineMaps_coarseOperatorC_of_circle
    (ZMod.torusCast T) hγ hw0 hwb hρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) hη
    hb hμ (pow_ne_zero 3 (pow_ne_zero k (NeZero.ne L)))
    (card_filter_torusBlockIndex_siteCast (L ^ k) hT)
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b))) _ hψ
    (torusBlockIndex L N) _ hχ (pow_ne_zero 3 (NeZero.ne L)) hN'
    (one_div_nonneg.2 (Nat.cast_nonneg L))
  rw [← linkPhaseC_ofReal_eq_circle q r] at H
  exact H

/-- **prop:rg-step-real-inverses at level zero** (QED3.tex 31a47c5 l.10297–10331, `k = 0`: "At
`k = 0`, `𝒟_0 = G` and `K_0 = G + b_L J P_L J*`, whose real part is at least `μ`"; the chamber
space `𝒱_0` with the cluster mean, l.10248–10258, l.10268–10271): for every real link field `B` on
the level-zero torus `(ℤ/L N)³` and `μ > 0`, `𝒟_0(B) = D_B + μ = ∑ᵢ Δᵢ + μ` on the chamber modes and
`K_0(B) = F_0(B)`, the blocked operator at unit mesh with penalty `b_L = 1/L` and the one-step
average with the chamber mean (`blockAverageUnits` of the chamber sites, fibre `48 L³`, `Q(B) J*`),
are invertible. (Lane C9's `levelZeroDiracAt` at `y = 0` is related to this `K_0` by
`chamberDiracC_eq_sum_bondDifferenceC_add_mass` and `blockLiftUnits_mul_blockAverageUnits`; that
bridge is not compiled here.) -/
theorem isUnit_det_chamberOperators_levelZero_of_im_eq_zero {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (N : ℕ) [NeZero N] {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℂ) (hB : ∀ l, (B l).im = 0) :
    IsUnit (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L * N)) γ w ρ (linkPhaseC q B) i +
        (μ : ℂ) • 1).det ∧
      IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L * N)) γ w ρ (torusBlockIndex L N) 1
        (1 / (L : ℝ)) μ (linkPhaseC q B) (chamberBlockPhase L 0 N q B)).det := by
  have hχ := norm_chamberBlockPhase_of_im_eq_zero L 0 N q hB
  obtain ⟨r, rfl⟩ := exists_eq_ofReal_of_im_eq_zero hB
  have hN : ∀ e', #{e : Fin 3 → ZMod (L * N) | torusBlockIndex L N e = e'} = L ^ 3 := by
    intro e'
    have h := card_filter_torusBlockIndex_siteCast (T := L * N) L rfl e'
    simp only [siteCast_rfl] at h
    exact h
  have H := isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle
    (ZMod.torusCast (L * N)) hγ hw0 hwb hρ (torusBlockIndex L N) one_pos
    (one_div_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L)))) hμ
    (pow_ne_zero 3 (NeZero.ne L)) hN
    (fun b ↦ Circle.exp (q * r (LatticeLink.equivCubicalCell.symm b))) _ hχ
  rw [← linkPhaseC_ofReal_eq_circle q r, Complex.ofReal_one, inv_one, one_smul] at H
  exact ⟨H.1, H.2.1⟩

/-- **The reference determinant `det D_j(A_χ)` is nonzero** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10301–10302, "In particular `det D_k(0)` [is] nonzero", on the
antiperiodic space represented by the seam connection `A_χ`; eq:rg-step-input-density
l.10650–10658): for every real character `α_χ`, every charge, every `μ > 0`, every level `j ≥ 1`
and torus `T = L^j N'`. -/
theorem isUnit_det_coarseOperatorC_chamberSeamField {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (hL : 1 < L) (j : ℕ) (hj : 1 ≤ j) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ j * N')
    {μ : ℝ} (hμ : 0 < μ) (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ j) N' (siteCast hT x)) ((L ^ j : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L j) μ (linkPhaseC q (chamberSeamField T αχ))
      (chamberSitePhase L j q (chamberSeamField T αχ))).det :=
  (isUnit_det_chamberOperators_of_im_eq_zero hγ hw0 hwb hρ L hL j hj hT hμ q _
    fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]).2

/-- **The reference determinant `δZ_k(A_χ) = det K_k(A_χ)` is nonzero** (QED3.tex 31a47c5
prop:rg-step-real-inverses l.10301–10302, "`δZ_k(0)` [is] nonzero", at the seam connection): every
real character, charge, `μ > 0`, level `k ≥ 1`. -/
theorem isUnit_det_chamberTwoLevel_chamberSeamField {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (hL : 1 < L) (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {T : ℕ} [NeZero T]
    (hT : T = L ^ k * (L * N)) {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (chamberSeamField T αχ))
        (chamberSitePhase L k q (chamberSeamField T αχ)))
      (blockAverageUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (chamberSeamField T αχ)))
      (blockLiftUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (chamberSeamField T αχ)))
      (1 / (L : ℝ))).det :=
  isUnit_det_chamberTwoLevel_of_im_eq_zero hγ hw0 hwb hρ L hL k N hk hT hμ q _
    fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]

/-- **RV106 F6 in the print's form: the two reference determinants of the step are nonzero**
(QED3.tex 31a47c5 prop:rg-step-real-inverses l.10297–10302 at the reference connections of
eq:rg-step-input-density l.10650–10658): for every level `k ≥ 1`, cube side `M`, `K'`, real
character `α_χ`, charge `q` and mass `μ > 0`, `det D_k(A_χ)` of the input density and
`det D_{k+1}(A'_χ)` of the output density (torus `L L^k (M K')`, charge `L^{1/2} q`, character
`L^{-1/2} α_χ`, mass `L μ`) are units. No charge ceiling, no condition on `M`: the conclusion of
`exists_chargeCeiling_isUnit_det_coarseOperatorC_seam` (the box frame, `μ ≤ 1`) follows from it. -/
theorem isUnit_det_coarseOperatorC_seam_step {γ : Fin 3 → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin 4 → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (L : ℕ) [NeZero L]
    (hL : 1 < L) (M k K' : ℕ) [NeZero M] [NeZero K'] (hk : 1 ≤ k) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) {μ : ℝ} (hμ : 0 < μ) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * (M * K')))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * (M * K')) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))
        (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * (M * K'))) αχ))).det ∧
      IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * (M * K'))) γ w ρ
          (fun x ↦ torusBlockIndex (L ^ (k + 1)) (M * K')
            (siteCast (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring) x))
          ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k + 1)) (L * μ)
          (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
          (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
            (chamberSeamField (L * L ^ k * (M * K')) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))).det :=
  ⟨isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 hwb hρ L hL k hk rfl hμ q αχ,
    isUnit_det_coarseOperatorC_chamberSeamField hγ hw0 hwb hρ L hL (k + 1) (by omega)
      (show L * L ^ k * (M * K') = L ^ (k + 1) * (M * K') by ring)
      (mul_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))) hμ) _ _⟩

/-- **prop:rg-step-real-inverses at the printed data** (QED3.tex 31a47c5 l.742–745, l.6477–6479,
l.10646: `γ_μ = diag(σ_μ, -σ_μ)`, the weights `(6, 6√2, 6√2, 6)`, `ρ > 0`; the witness of the
hypotheses on `γ` and `w` of the lemmas above, in the printed regime): `D_k(B)` and `K_k(B)` are
invertible at every real link field, `k ≥ 1`, `μ > 0`. -/
theorem isUnit_det_chamberTwoLevel_chamberGamma_of_im_eq_zero {ρ : ℝ} (hρ : 0 < ρ) (L : ℕ)
    [NeZero L] (hL : 1 < L) (k N : ℕ) [NeZero N] (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 < μ) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) (hB : ∀ l, (B l).im = 0) :
    IsUnit (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q B)
        (chamberSitePhase L k q B)).det ∧
      IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
          (ZMod.torusCast (L ^ k * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q B))
        (1 / (L : ℝ))).det := by
  have hγ : ∀ μ, (chamberGamma μ).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  exact ⟨(isUnit_det_chamberOperators_of_im_eq_zero hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ.le L hL k hk rfl hμ q B hB).2,
    isUnit_det_chamberTwoLevel_of_im_eq_zero hγ (fun i ↦ (standardWeights_pos i).le)
      sum_smul_bondDirection_standard hρ.le L hL k N hk rfl hμ q B hB⟩

end AbelianGauge
