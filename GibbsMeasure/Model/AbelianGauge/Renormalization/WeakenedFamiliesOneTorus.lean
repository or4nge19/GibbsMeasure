/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepFullStrength
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrection
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantDomain

/-!
# The exact values of the weakened families at full strength on `G̃_k`, on the torus

`AffineSignedPerm.exists_weakenedFamiliesC_one_of_gauge` gives the three exact values at `t = 1` of
FBM1's weakened families (`H(1) = a b F_∞⁻¹ 𝒬♯`, `∑_Z M(Z) = a b² 𝒬 F_∞⁻¹ 𝒬♯`,
`Γ(1) = (b + c P - ∑_Z M(Z))⁻¹`, FBM1 eq:local-coarse-families at `s = 1`, QED3.tex 31a47c5
l.7745–7768) near a locally gauge-trivial reference, for any phase map with the frame conditions
of the gauge forms and under four smallness conditions. This file instantiates it on the
level-`k` torus `(ℤ/L^k L M K')³` of the step and on the inverse domain `G̃_k`.

* `AbelianGauge.exists_chargeCeiling_weakenedFamiliesC_one_torus`: for a Hermitian Clifford family
  `γ`, balanced positive weights `w`, `ρ > 0`, odd `L > 1` and `ε > 0` there are a charge ceiling
  `ē₀ > 0` and a cube threshold `M₀`, uniform in the level, as the print needs (l.6250–6252); also
  uniform in the side `M ≥ M₀`, which is more than the print's order, where `M` is fixed before
  `ē₀`; such that for every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M` (`L ∣ M`, `M/L` odd,
  `4 L < M`, `M ≥ M₀`), `K' ≥ 13`, Hermitian involution `Γ`, unit-mesh mass `m₀ ∈ [0, L^{-k}]`,
  polymer labels `X'` and link field `B ∈ G̃_k`
  (`IsLocallyGaugeBounded (L^k) (L M K') M (5 M) q^{-1+ε}`, the domain of INV-k), the weakened
  families at the step's torus data — `p = torusCast`, the unit blocks `torusBlockIndex (L^k)`, the
  `L`-blocks `torusBlockIndex L`, cubes of side `L^k M`, `a = L^{-k}`, `b_k`, `c = L⁻¹`, the link
  field `e^{iqA}`, `A = B ∘ equivCubicalCell⁻¹` — in the transported frame (fine phases
  `e^{iqτ_{k+1} A}`, coarse phases `1`) take the three exact values. These are the premises `hH`,
  `hM`, `hG` of `chamberWeakenedFamilies_one_eq_of_transported`. Proof: the reference `A₀ = Re B₀`
  and the potentials of `IsLocallyGaugeBounded.exists_abs_sub_gradient_le`
  (`θ₀ = θ₁ = q^{-1+ε} / L^k`); the frame conditions of `τ_{k+1}`
  (`nestedPhaseMap_chamber_conditions`, block centres of side `L^{k+1}`, length `3 L^{k+1}`); FBM1's
  penalty data (`blockPenaltyCoeffs_mesh_conditions`, `b = 1`, `κ = (1 - L⁻¹)/L`); the four
  smallness conditions from `q · q^{-1+ε} = q^ε ≤ D⁻¹` (`ē₀ = D^{-1/ε}`) and
  `M ≥ M₀ = 2⁷ C_C C + 1`: the scale `L^k` cancels in each.

## References

* QED3.tex 31a47c5: l.7206–7218 (`G̃_k`), l.7745–7768 (eq:local-coarse-families, "At `s = 1`
  these are the exact operators"), l.12748–12751 (the full-strength identities of
  thm:rgnl-current-step).
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped Kronecker

namespace AbelianGauge

open Function CubicalCell ChamberDirac AffineSignedPerm Extraction LatticeGauge
  LatticeGauge.Abelian

section Torus

/-- **The exact values of the weakened families at full strength on `G̃_k`, on the step's torus**
(FBM1 eq:local-coarse-families at `s = 1` and Propositions 4.2, 4.3; QED3.tex 31a47c5 l.7745–7768
and the inverse domain `G̃_k` l.7206–7218; the input of the full-strength identities
l.12748–12751): for a Hermitian Clifford family `γ`, balanced positive weights `w`, `ρ > 0`, odd
`L > 1` and `ε > 0` there are a charge ceiling `ē₀ > 0` and a cube threshold `M₀` such that for
every charge `0 < q ≤ ē₀`, level `k ≥ 1`, cube side `M` (`L ∣ M`, `M/L` odd, `4 L < M`, `M ≥ M₀`),
`K' ≥ 13`, Hermitian involution `Γ`, unit-mesh mass `m₀ ∈ [0, L^{-k}]`, polymer labels `X'` and
link field `B ∈ G̃_k` (bound `q^{-1+ε}`, enlargement `5 M`), the weakened families at the torus
data of the step in the transported frame (fine phases `e^{iqτ_{k+1} A}`, coarse phases `1`,
`A = B ∘ equivCubicalCell⁻¹`) satisfy `H(1) = a b_k F_∞⁻¹ 𝒬♯`,
`∑_Z M(Z) = a b_k² 𝒬 F_∞⁻¹ 𝒬♯` and `Γ(1) = (b_k + L⁻¹ P - ∑_Z M(Z))⁻¹`, `a = L^{-k}`,
`P = blockMeanUnits (torusBlockIndex L (M K')) 1`. -/
theorem exists_chargeCeiling_weakenedFamiliesC_one_torus {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) (hL1 : 1 < L) {ε : ℝ} (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ, ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (k M K' : ℕ) [NeZero M] [NeZero K'], 1 ≤ k → L ∣ M → Odd (M / L) → 4 * L < M →
      M₀ ≤ M → 13 ≤ K' → ∀ Γ : Matrix s s ℂ, Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m₀ : ℝ, 0 ≤ m₀ → m₀ ≤ 1 / ((L ^ k : ℕ) : ℝ) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod (L * K')) → Finset κ')
        (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ),
      IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (q ^ (-1 + ε)) B →
      weakenedMeanField γ w ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, w i) (L ^ k * M) Γ X'
          (torusBlockIndex L (M * K')) 1
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
        ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ) •
          ((penalizedOperatorC γ w ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K')))
            (m₀ + ρ / 2 * ∑ i, w i) Γ
            (torusBlockIndex L (M * K')) 1
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
              torusBlockIndex (L ^ k) (L * (M * K')) v.1)
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))) ∧
      ∑ Z, weakenedDiracPrimitive γ w ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, w i) (L ^ k * M) Γ X'
          (torusBlockIndex L (M * K')) 1
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z =
        ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k ^ 2 : ℝ) : ℂ) •
          (blockAverageUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
              torusBlockIndex (L ^ k) (L * (M * K')) v.1)
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) *
          (penalizedOperatorC γ w ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) (torusBlockIndex (L ^ k) (L * (M * K')))
            (m₀ + ρ / 2 * ∑ i, w i) Γ
            (torusBlockIndex L (M * K')) 1
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            fun _ ↦ ((1 / ((L ^ k : ℕ) : ℝ) * blockPenaltyCoeff L k : ℝ) : ℂ))⁻¹ *
          blockLiftUnits (s := s)
            (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
              torusBlockIndex (L ^ k) (L * (M * K')) v.1)
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c))) ∧
      weakenedCovariance γ w ρ
          (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
              (torusBlockIndex (L ^ k) (L * (M * K')))
          (m₀ + ρ / 2 * ∑ i, w i) (L ^ k * M) Γ X'
          (torusBlockIndex L (M * K')) 1
          (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹
          (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q
              (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
            fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) 1 =
        ((blockPenaltyCoeff L k : ℂ) • 1 + (((L : ℝ)⁻¹ : ℝ) : ℂ) •
            blockMeanUnits (s := s) (torusBlockIndex L (M * K')) 1 -
          ∑ Z, weakenedDiracPrimitive γ w ρ
            (ZMod.torusCast (L ^ k * (L * (M * K')))) L (L ^ k)
                (torusBlockIndex (L ^ k) (L * (M * K')))
            (m₀ + ρ / 2 * ∑ i, w i) (L ^ k * M) Γ X'
            (torusBlockIndex L (M * K')) 1
            (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
            (expLinkC q fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
            (expPhaseC q
                (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L (k + 1) ZMod.torusLift)
              fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) Z)⁻¹ := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hκ0 : 0 < (1 - (L : ℝ)⁻¹) / L := div_pos (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')) hL0
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_weakenedFamiliesC_one_of_gauge γ w ρ hγ hγγ hw hρ hw0 L zero_le_one hκ0
  -- the constants: `c₁`, the row constant `K₀`, the charge scale `D`
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      (Fintype.card s : ℝ) * (|w (Fin.last (2 + 1))| / 2 * (|ρ| + 1)) = c₁ := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [← hc₁]; positivity
  obtain ⟨E₂, hE₂⟩ : ∃ E₂ : ℝ, Real.exp (ϑ * ((2 + 1) * L)) = E₂ := ⟨_, rfl⟩
  have hE₂0 : 0 ≤ E₂ := by rw [← hE₂]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, Real.exp ϑ * (2 * c₁) +
      4 * ((1 + Fintype.card s) / 2 * (2 * (E₂ * (4 * (3 * L))))) = K₀ := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [← hK₀]; positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 2 * (CV * C * (1 + 3 * L)) + 6 * L + 8 * (C * K₀) +
      2 ^ 7 * (C * K₀) + 1 = D := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [← hD]; positivity
  refine ⟨D⁻¹ ^ ε⁻¹, Real.rpow_pos_of_pos (inv_pos.2 hD0) _, 2 ^ 7 * CC * C + 1,
    fun q hq hqē k M K' _ _ hk hLM hodd h4 hM₀ hK' Γ hΓ hΓΓ m₀ hm0 hm1 κ' _ _ X' B hB ↦ ?_⟩
  -- the side conditions of the gauge form at the cubes of side `L^k M`
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hsc : L ^ k * M / L ^ k = M := Nat.mul_div_cancel_left M hLk
  have hNK : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hdvd : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L]
    exact Nat.mul_dvd_mul_left _ hLM
  have hodd' : Odd (L ^ k * M / (L * L ^ k)) := by
    rw [mul_comm L, Nat.mul_div_mul_left _ _ hLk]
    exact hodd
  have hM1 : 1 ≤ M := Nat.one_le_iff_ne_zero.2 (NeZero.ne M)
  have hK13 : L * (M * 13) ≤ L * (M * K') := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK')
  have h3 : 3 * M + L ≤ L * (M * K') := by nlinarith
  have hN3 : 3 * (L ^ k * M) + L * L ^ k ≤ L ^ k * (L * (M * K')) := by
    calc 3 * (L ^ k * M) + L * L ^ k = L ^ k * (3 * M + L) := by ring
      _ ≤ L ^ k * (L * (M * K')) := Nat.mul_le_mul_left _ h3
  have hsc4 : 4 * (L * L ^ k) < L ^ k * M := by
    calc 4 * (L * L ^ k) = L ^ k * (4 * L) := by ring
      _ < L ^ k * M := mul_lt_mul_of_pos_left h4 hLk
  -- `G̃_k`: the real reference and the local potentials at `θ₀ = θ₁ = q^{-1+ε} / L^k`
  have hA : IsLocallyGaugeBounded (L ^ k) (L * (M * K')) (L ^ k * M / L ^ k)
      ((5 * (L ^ k * M / L ^ k) : ℕ) : ℝ) (q ^ (-1 + ε))
      (fun l ↦ (fun c ↦ B (LatticeLink.equivCubicalCell.symm c))
        (LatticeLink.equivCubicalCell l)) := by
    rw [hsc]
    simpa only [Equiv.symm_apply_apply] using hB
  obtain ⟨A₀, ν, hA₀, hAA⟩ := hA.exists_abs_sub_gradient_le hNK (dvd_mul_right (L ^ k) M)
    (R := ((5 * (L ^ k * M / L ^ k) : ℕ) : ℝ)) (t := q ^ (-1 + ε))
    (A := fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) (Nat.cast_le.2 (by rw [hsc]; omega))
  -- the frame conditions of `τ_{k+1}` and FBM1's penalty data
  obtain ⟨hΛ, hctr, hτd, hτr, hτb⟩ := nestedPhaseMap_chamber_conditions hL k M K'
  obtain ⟨hb'1, -, hc', hdy, hfy, hcy, hdi, hfi, hci⟩ :=
    blockPenaltyCoeffs_mesh_conditions hL1' hk (ℓ := ((L ^ k : ℕ) : ℝ)) (by positivity)
  have hb' : 0 < blockPenaltyCoeff L k :=
    (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1')).trans_le hb'1
  have hℓ0 : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hLk
  have hB0 : (0 : ℝ) ≤ 1 / ((L ^ k : ℕ) : ℝ) := by positivity
  -- the charge factor `q · q^{-1+ε} = q^ε ≤ D⁻¹`
  have hu : |q| * q ^ (-1 + ε) = q ^ ε := by
    rw [abs_of_pos hq, ← Real.rpow_one_add' (y := -1 + ε) hq.le (by simp [hε.ne']),
      add_neg_cancel_left]
  have huD : q ^ ε ≤ D⁻¹ :=
    (Real.rpow_le_rpow hq.le hqē hε.le).trans (Real.rpow_inv_rpow (inv_pos.2 hD0).le hε.ne').le
  have hu0 : 0 ≤ q ^ ε := (Real.rpow_pos_of_pos hq _).le
  have hℓ1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hLk
  have hexp : Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) ≤ Real.exp ϑ :=
    Real.exp_le_exp.2 (div_le_self hϑ.le hℓ1)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast NeZero.pos M
  have hMM : 2 ^ 7 * CC * C + 1 ≤ (M : ℝ) := hM₀
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℝ, ((L ^ k : ℕ) : ℝ) = ℓ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, q ^ (-1 + ε) = t := ⟨_, rfl⟩
  obtain ⟨E₁, hE₁⟩ : ∃ E₁ : ℝ, Real.exp (ϑ / ℓ) = E₁ := ⟨_, rfl⟩
  have hℓne : ℓ ≠ 0 := hℓ ▸ hℓ0.ne'
  rw [hℓ, hE₁] at hexp
  rw [ht] at hu
  have hY : E₁ * (2 * c₁) + 4 * ((1 + Fintype.card s) / 2 * (2 * (E₂ * (4 * (3 * L))))) ≤ K₀ := by
    rw [← hK₀]
    have := mul_le_mul_of_nonneg_right hexp (by positivity : (0 : ℝ) ≤ 2 * c₁)
    linarith
  have hY0 : 0 ≤ E₁ * (2 * c₁) + 4 * ((1 + Fintype.card s) / 2 * (2 * (E₂ * (4 * (3 * L))))) := by
    rw [← hE₁]
    positivity
  refine hspec (B := Fin 3 → ZMod (M * K')) (B₁ := Fin 3 → ZMod (L * (M * K')))
    (Bc := Fin 3 → ZMod (M * K')) (L ^ k * (L * (M * K'))) (ZMod.torusCast _)
    (ZMod.torusCast_single _) (L ^ k)
    (fun x ↦ torusBlockIndex L (M * K') (torusBlockIndex (L ^ k) (L * (M * K')) x))
    (isTorusBlocks_torusBlockIndex_comp (L ^ k) L (M * K'))
    (torusBlockIndex (L ^ k) (L * (M * K'))) (isTorusBlocks_torusBlockIndex (L ^ k) (L * (M * K')))
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) (torusBlockIndex L (M * K')))
    Γ hΓ hΓΓ (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) (L : ℝ)⁻¹ hb' hc' hdy hfy hcy hdi
    hfi hci m₀ hm0 hm1 (L ^ k * M) (L * K') hNK hdvd hodd' hN3 hsc4 κ' X'
    (torusBlockIndex L (M * K'))
    (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ k) (L * (M * K')) v.1) card_filter_torusBlockIndex_fst_eq
      (torusBlockIndex L (M * K')) ψ)
    q (nestedPhaseMap (ZMod.torusCast _) L (k + 1) ZMod.torusLift)
    (fun x ↦ ZMod.torusCast (L ^ k * (L * (M * K')))
      (blockCenter (L ^ (k + 1)) (blockIndex (L ^ (k + 1)) (ZMod.torusLift x))))
    (3 * (L * (L ^ k : ℕ))) hΛ hctr hτd hτr hτb A₀ ν (q ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ))
    (q ^ (-1 + ε) / ((L ^ k : ℕ) : ℝ)) (div_nonneg (Real.rpow_nonneg hq.le _) hℓ0.le)
    (fun j x μ hx ↦ by rw [ZMod.torusCast_single]; exact hA₀ j x μ hx) ?_ ?_
    (1 / ((L ^ k : ℕ) : ℝ)) (norm_le_of_sq_le_mul_re hB0 hdy) (abs_le_of_sq_le_mul hB0 hfi hdi)
    ?_ ?_ (fun c ↦ B (LatticeLink.equivCubicalCell.symm c)) hAA
  · -- `C_V C (1 + 3 L) q^ε ≤ 1/2`
    rw [hℓ, ht]
    refine le_of_eq_of_le (b := CV * C * (1 + 3 * L) * (|q| * t)) (by field_simp) ?_
    rw [hu]
    calc CV * C * (1 + 3 * L) * q ^ ε ≤ CV * C * (1 + 3 * L) * D⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith [mul_nonneg hC hK₀0, hL0]
  · -- `6 L q^ε ≤ 1`
    rw [hℓ, ht]
    refine le_of_eq_of_le (b := 6 * (L : ℝ) * (|q| * t)) (by field_simp; ring) ?_
    rw [hu]
    calc 6 * (L : ℝ) * q ^ ε ≤ 6 * L * D⁻¹ := by gcongr
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith [mul_nonneg hC hK₀0,
          mul_nonneg (mul_nonneg hCV hC) (by linarith : (0 : ℝ) ≤ 1 + 3 * L)]
  · -- `4 C K₀ q^ε ≤ 1/2`
    rw [hc₁, hE₂, hℓ, ht, hE₁]
    refine le_of_eq_of_le (b := 4 * C * (E₁ * (2 * c₁) + 4 * ((1 + Fintype.card s) / 2 *
      (2 * (E₂ * (4 * (3 * L)))))) * (|q| * t)) (by field_simp; ring) ?_
    rw [hu]
    calc 4 * C * (E₁ * (2 * c₁) + 4 * ((1 + Fintype.card s) / 2 *
          (2 * (E₂ * (4 * (3 * L)))))) * q ^ ε ≤ 4 * C * K₀ * D⁻¹ := by
          gcongr
      _ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith [mul_nonneg hC hK₀0,
          mul_nonneg (mul_nonneg hCV hC) (by linarith : (0 : ℝ) ≤ 1 + 3 * L)]
  · -- `2⁵ (C_C C / M + C K₀ q^ε) ≤ 1/2`
    rw [hc₁, hE₂, Nat.cast_mul, hℓ, ht, hE₁]
    refine le_of_eq_of_le (b := 2 ^ 5 * CC * C / M + 2 ^ 5 * C * (E₁ * (2 * c₁) +
      4 * ((1 + Fintype.card s) / 2 * (2 * (E₂ * (4 * (3 * L)))))) * (|q| * t))
      (by field_simp) ?_
    rw [hu]
    have h1 : 2 ^ 5 * CC * C / M ≤ 1 / 4 := by
      rw [div_le_iff₀ hM0]
      linarith [mul_nonneg hCC hC]
    have h2 : 2 ^ 5 * C * (E₁ * (2 * c₁) + 4 * ((1 + Fintype.card s) / 2 *
        (2 * (E₂ * (4 * (3 * L)))))) * q ^ ε ≤ 1 / 4 := by
      calc 2 ^ 5 * C * (E₁ * (2 * c₁) + 4 * ((1 + Fintype.card s) / 2 *
            (2 * (E₂ * (4 * (3 * L)))))) * q ^ ε ≤ 2 ^ 5 * C * K₀ * D⁻¹ := by
            gcongr
        _ ≤ 1 / 4 := by
          rw [mul_inv_le_iff₀ hD0, ← hD]
          linarith [mul_nonneg hC hK₀0,
            mul_nonneg (mul_nonneg hCV hC) (by linarith : (0 : ℝ) ≤ 1 + 3 * L)]
    linarith

end Torus

end AbelianGauge
