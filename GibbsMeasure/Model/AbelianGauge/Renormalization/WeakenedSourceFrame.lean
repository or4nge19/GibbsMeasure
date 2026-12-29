/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransportGauge

/-!
# The weakened families in the source frame

NLM1's weakened families `H_k`, `H̄_k`, `Γ_k`, `M_k` (QED3.tex:7746–7755 at 31a47c5) are taken at
the phases `φ = e^{iqτ_k B}` to the unit centres `c_k` and the connection-dependent coarse
phases `U_B = e^{iqτB(z', z)}` (`P_L(B) = diag(U_B)⁻¹ Π diag(U_B)`, QED3.tex:7618–7657). The
carrier's norm chain is proved in the transported frame `φ̂ = φ · (U_B ∘ β₁) = e^{iqτ_{k+1} B}`,
`ψ_L = 1` (Divergences DEF-CHAMBER-HK-PHASE, rs104 §4). The frame identities (rs104 (20)) are
`AffineSignedPerm.weakenedMeanField_coarsePhase`, `barWeakenedMeanField_coarsePhase`,
`weakenedCovariance_coarsePhase`, `weakenedDiracPrimitive_coarsePhase` and
`weakenedMeanField_mul_weakenedCovariance_coarsePhase` (WeakenedFamiliesGauge); the row transfer
and the Cauchy estimate in a moving frame (rs104 (26)) are
`AffineSignedPerm.sum_norm_transpose_evalMatrix_mul_diagonal_le` and
`sum_norm_evalMatrix_mul_diagonal_sub_le` (SharpRows). This file proves the frame factor and the
frame identities at the source data on the torus.

* `AffineSignedPerm.blockCenter_pow_sub_blockCenter_pow_succ_blockIndex`,
  `coarseTransportMap_ofReal_im`, `norm_coarseTransportMap_sub_le`,
  `norm_expPhaseC_coarseTransportMap_le`: the frame factor
  `|R_B^{±1}| ≤ e^{|q| (n + 1) L^k ⌊L/2⌋ θ₁}` (rs104 §7 item 7).
* `AffineSignedPerm.expPhaseC_nestedPhaseMap_mul_coarseTransportMap`,
  `coarseTransportMap_frame_conditions` (the frame, reality and length hypotheses of the
  source-frame `J_k^#` bound at `τ_{k+1}`, `τ_k`, `τ(z', z)`), `weakenedMeanField_source_eq`,
  `barWeakenedMeanField_source_eq`, `weakenedCovariance_source_eq`,
  `weakenedDiracPrimitive_source_eq`: the frame identities at the source data on the torus (`τ_k`,
  `U_A`, unit blocks of side `L^k`) against the carrier chain's transported frame (`τ_{k+1}`,
  `ψ_L = 1`).

These are the row layer of the source-data norm chain; `J_k^#` and its first consumer are at the
source coarse phases (`Extraction.sum_norm_evalMatrix_weakenedMeanField_sub_le`,
`weightedCoeffNorm_secondFirst_thirdFirst_weakened_le`); the Dirac-primitive, first-family,
fluctuation-activity and reblock layers at the source data are owed (Divergences
DEF-CHAMBER-HK-PHASE).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix ChamberDirac
open scoped Kronecker

namespace AffineSignedPerm

section Transport

open LatticeGauge.Abelian ZMod

/-- **The offset of a unit centre from the next centre** (rs104 §7 item 7): the centre of the
block `z` of side `L^k` minus the centre of the block of side `L^{k+1}` over it is `L^k` times
the offset of `z` in its `L`-block (`blockCenter_blockIndex_sub_mul`); for odd `L` each
coordinate is at most `L^k ⌊L/2⌋` (`abs_blockOffset_le`). -/
theorem blockCenter_pow_sub_blockCenter_pow_succ_blockIndex {ι : Type*} {L : ℕ} (hL : Odd L)
    (k : ℕ) (z : ι → ℤ) :
    blockCenter (L ^ k) z - blockCenter (L ^ (k + 1)) (blockIndex L z) =
      ((L ^ k : ℕ) : ℤ) • blockOffset L z := by
  have h := blockCenter_blockIndex_sub_mul (hL.pow (n := k)) hL (blockCenter (L ^ k) z)
  rw [blockIndex_mul, blockIndex_blockCenter (pow_pos hL.pos k), ← pow_succ] at h
  exact h

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X) (L k : ℕ)

/-- **The coarse transports are real on real connections** (`complexExtend_ofReal`). -/
theorem coarseTransportMap_ofReal_im (N₁ : ℕ) (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (z : Fin (n + 1) → ZMod N₁) :
    (coarseTransportMap p L k N₁ (fun c ↦ (A c : ℂ)) z).im = 0 := by
  rw [coarseTransportMap_apply]
  exact (congrArg Complex.im (LinearMap.complexExtend_ofReal _
    (fun l : LatticeLink X (Fin (n + 1)) ↦ A (CubicalCell.linkEquiv (l.site, l.dir))))).trans
      (Complex.ofReal_im _)

/-- **The length of the coarse transports** (rs104 §7 item 7: the path from `c_{k+1}` to `c_k`
has at most `(n + 1) L^k ⌊L/2⌋ = (n + 1)(L^{k+1} - L^k)/2` fine bonds, odd `L`): if `A` is within
`θ₁` of a real `A₀` on every link, `|τA(z', z) - τA₀(z', z)| ≤ (n + 1) L^k ⌊L/2⌋ θ₁`
(`norm_complexExtend_contourSumₗ_le`). -/
theorem norm_coarseTransportMap_sub_le {L : ℕ} (hL : Odd L) (N₁ : ℕ)
    {A : CubicalCell X (Fin (n + 1)) 1 → ℂ} {A₀ : CubicalCell X (Fin (n + 1)) 1 → ℝ} {θ₁ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hA : ∀ c, ‖A c - A₀ c‖ ≤ θ₁) (z : Fin (n + 1) → ZMod N₁) :
    ‖coarseTransportMap p L k N₁ A z - coarseTransportMap p L k N₁ (fun c ↦ (A₀ c : ℂ)) z‖ ≤
      ((n + 1) * (L ^ k * (L / 2)) : ℕ) * θ₁ := by
  rw [← Pi.sub_apply, ← map_sub, coarseTransportMap_apply]
  refine (norm_complexExtend_contourSumₗ_le _ _ _ hθ₁ fun _ _ l _ ↦ hA _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) hθ₁)
  rw [blockCenter_pow_sub_blockCenter_pow_succ_blockIndex hL]
  calc ∑ ν, ((((L ^ k : ℕ) : ℤ) • blockOffset L (torusLift z)) ν).natAbs
      ≤ ∑ _ν : Fin (n + 1), L ^ k * (L / 2) := Finset.sum_le_sum fun ν _ ↦ by
        rw [Pi.smul_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
        refine Nat.mul_le_mul_left _ (Int.ofNat_le.1 ?_)
        rw [Int.natCast_natAbs]
        exact abs_blockOffset_le hL _ ν
    _ = (n + 1) * (L ^ k * (L / 2)) := by simp

/-- **The frame factor** `|R_B^{±1}| ≤ e^{|q| (n + 1) L^k ⌊L/2⌋ θ₁}` (rs104 §7 item 7,
`|R_B^{±1}| ≤ exp(3/2 (L - 1) e_k ‖Im B‖_∞)` at `n + 1 = 3` and mesh `L^{-k}`): the coarse
transports `U_B = e^{iqτB(z', z)}` of a connection within `θ₁` of a real one
(`norm_expPhaseC_le_and_norm_inv_le`). -/
theorem norm_expPhaseC_coarseTransportMap_le {L : ℕ} (hL : Odd L) (N₁ : ℕ) (q : ℝ)
    {A : CubicalCell X (Fin (n + 1)) 1 → ℂ} {A₀ : CubicalCell X (Fin (n + 1)) 1 → ℝ} {θ₁ : ℝ}
    (hθ₁ : 0 ≤ θ₁) (hA : ∀ c, ‖A c - A₀ c‖ ≤ θ₁) (z : Fin (n + 1) → ZMod N₁) :
    ‖(expPhaseC q (coarseTransportMap p L k N₁) A z : ℂ)‖ ≤
        Real.exp (|q| * (((n + 1) * (L ^ k * (L / 2)) : ℕ) * θ₁)) ∧
      ‖(((expPhaseC q (coarseTransportMap p L k N₁) A z)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (|q| * (((n + 1) * (L ^ k * (L / 2)) : ℕ) * θ₁)) :=
  norm_expPhaseC_le_and_norm_inv_le q (coarseTransportMap p L k N₁) (A₀ := A₀)
    (coarseTransportMap_ofReal_im p L k N₁ A₀)
    (norm_coarseTransportMap_sub_le p k hL N₁ hθ₁ hA) z

end Transport

section Chamber

open LatticeGauge.Abelian

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L N' K : ℕ} (k : ℕ)
  [NeZero L] [NeZero (L ^ k * (L * N'))] [NeZero (L * N')] [NeZero K] (ℓ₁ : ℕ) [NeZero ℓ₁]
  (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) {κ' : Type*} [Fintype κ'] [DecidableEq κ']
  (X' : (Fin (n + 1) → ZMod K) → Finset κ') (a b c q : ℝ)
  (z A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ)

omit [NeZero L] [NeZero (L * N')] in
/-- **The source phases in the transported frame** (rs104 (18)): the source fine phases
`φ = e^{iqτ_k A}` times the coarse transports `U_A = e^{iqτA(z', z)}` of their unit block are
the transported phases `e^{iqτ_{k+1} A}` (`expPhaseC_nestedPhaseMap_succ_torusLift`). -/
theorem expPhaseC_nestedPhaseMap_mul_coarseTransportMap :
    (fun v ↦ expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) A v *
        expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A
          (torusBlockIndex (L ^ k) (L * N') v.1)) =
      expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) A :=
  (expPhaseC_nestedPhaseMap_succ_torusLift L k (ZMod.torusCast _) q A).symm

omit [NeZero L] [NeZero (L * N')] in
/-- **The coarse frame conditions at the source data** (the witness of the frame, reality and
length hypotheses of `Extraction.sum_norm_evalMatrix_weakenedMeanField_sub_le` and
`weightedCoeffNorm_secondFirst_thirdFirst_weakened_le` at `τ = τ_{k+1}`, `τ_f = τ_k`,
`τ_c = τ(z', z)`, `β₁` the unit blocks of side `L^k`, QED3.tex:7618–7657): the transported phase
map is `τ_{k+1} = τ_k + τ(z', z) ∘ β₁` (`nestedPhaseMap_succ_torusLift_apply`), the coarse
transports are real on real connections (`coarseTransportMap_ofReal_im`) and, for odd `L`, of
length `(n + 1) L^k ⌊L/2⌋` (`norm_coarseTransportMap_sub_le` at `A₀ = 0`). -/
theorem coarseTransportMap_frame_conditions (hL : Odd L) :
    (∀ (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) v,
      nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift B v =
        nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift B v +
          coarseTransportMap (ZMod.torusCast _) L k (L * N') B
            (torusBlockIndex (L ^ k) (L * N') v.1)) ∧
      (∀ (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℝ) j,
        (coarseTransportMap (ZMod.torusCast _) L k (L * N') (fun l ↦ (B l : ℂ)) j).im = 0) ∧
      ∀ (B : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ) j (ε : ℝ),
        (∀ c, ‖B c‖ ≤ ε) → ‖coarseTransportMap (ZMod.torusCast _) L k (L * N') B j‖ ≤
          (((n + 1) * (L ^ k * (L / 2)) : ℕ) : ℝ) * ε := by
  refine ⟨fun B v ↦ nestedPhaseMap_succ_torusLift_apply L k (ZMod.torusCast _) B v,
    fun B j ↦ coarseTransportMap_ofReal_im _ L k (L * N') B j, fun B j ε hB ↦ ?_⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hB (linkEquiv (0, 0)))
  have h0 : (fun c ↦ (((0 : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 →
      ℝ) c : ℝ) : ℂ)) = 0 := by
    funext c
    simp
  have h := norm_coarseTransportMap_sub_le (ZMod.torusCast _) k hL (L * N') (A := B) (A₀ := 0) hε
    (fun c ↦ by simpa using hB c) j
  rwa [h0, map_zero, Pi.zero_apply, sub_zero] at h

/-- **The chamber mean field at the source data in the transported frame** (rs104 (20),
`Ĥ = H R_A⁻¹`, at `ψ = e^{iqτ_k A}`, `ψ_L = U_A`, QED3.tex:7618–7657, 7746–7755): the source
`H_k` is the carrier chain's `Ĥ` (`τ_{k+1}`, `ψ_L = 1`) times `R_A = diag(U_A)` on the unit
labels. -/
theorem weakenedMeanField_source_eq (t : κ' → ℂ) :
    weakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ X'
        (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A) a b z
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) A) t =
      weakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
          X' (torusBlockIndex L N') 1 a b z
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) A) t *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A e.1 : ℂ)) := by
  rw [weakenedMeanField_coarsePhase γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b z _
    (ZMod.torusCast_single _) t, expPhaseC_nestedPhaseMap_mul_coarseTransportMap]

/-- **The chamber barred mean field at the source data in the transported frame** (rs104 (20),
`Ĥ̄ = H̄ R_A`): `H̄_k = Ĥ̄ R_A⁻¹`. -/
theorem barWeakenedMeanField_source_eq (V V' : Matrix s s ℂ) (t : κ' → ℂ) :
    barWeakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        X' (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A) a b z
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) A) V V' t =
      barWeakenedMeanField γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc
          Γ X' (torusBlockIndex L N') 1 a b z
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) A) V V' t *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦
          (((expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A e.1)⁻¹ : ℂˣ) : ℂ))
          := by
  rw [barWeakenedMeanField_coarsePhase γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b z _
    (ZMod.torusCast_single _) V V' t, expPhaseC_nestedPhaseMap_mul_coarseTransportMap]

/-- **The chamber coarse covariance at the source data in the transported frame** (rs104 (20),
`Γ̂ = R_A Γ R_A⁻¹`): `Γ_k = R_A⁻¹ Γ̂ R_A`. -/
theorem weakenedCovariance_source_eq (t : κ' → ℂ) :
    weakenedCovariance γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ X'
        (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A) a b c z
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) A) t =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦
        (((expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedCovariance γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc
          Γ X' (torusBlockIndex L N') 1 a b c z
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) A) t *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A e.1 : ℂ)) := by
  rw [weakenedCovariance_coarsePhase γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b c z _
    (ZMod.torusCast_single _) t, expPhaseC_nestedPhaseMap_mul_coarseTransportMap]

omit [Fintype κ'] in
/-- **The chamber Dirac primitives at the source data in the transported frame** (rs104 (20),
`M̂ = R_A M R_A⁻¹`): `M_k(Z) = R_A⁻¹ M̂(Z) R_A`. -/
theorem weakenedDiracPrimitive_source_eq (Z : Finset κ') :
    weakenedDiracPrimitive γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M sc Γ
        X' (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A) a b z
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) A) Z =
      diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦
        (((expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A e.1)⁻¹ : ℂˣ) : ℂ)) *
        weakenedDiracPrimitive γ w ρ (ZMod.torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N')) M
          sc Γ X' (torusBlockIndex L N') 1 a b z
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift) A) Z *
        diagonal (fun e : (Fin (n + 1) → ZMod (L * N')) × s ↦
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')) A e.1 : ℂ)) := by
  rw [weakenedDiracPrimitive_coarsePhase γ w ρ (ZMod.torusCast _) L ℓ₁ _ M sc Γ X' _ _ a b z _
    (ZMod.torusCast_single _) Z, expPhaseC_nestedPhaseMap_mul_coarseTransportMap]

end Chamber

end AffineSignedPerm
