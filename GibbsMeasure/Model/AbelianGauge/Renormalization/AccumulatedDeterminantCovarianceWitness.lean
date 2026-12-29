/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminantCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedWitness

/-!
# A witness of the block covariance of the determinant part of `ℓ₀` at a reflection

QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18201 ("independent of `c`"), proof
l.18350–18352 ("the determinant translation and reflection symmetries"). The covariance
`sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm` APPLIED at the flow's frame with a
coordinate reflection (`r.right = 1`, `r ≠ 1`) and the offsets built downward from the top level.

* `sum_accumulatedDeterminant_flow_blockReflection_witness`: the witness.
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section CovarianceWitness

/-- **The block covariance of the determinant part of `ℓ₀`, APPLIED at a reflection** (witness of
`sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm`; QED3.tex 31a47c5 l.18200–18201,
proof l.18350–18352). NOT shown, said first: that the reflection is a wall map of l.17149–17153
(it is the reflection of the top cubes about their centre plane, a block symmetry; the wall
reflections `x_μ ↦ (i + 1) p - x_μ` are not block symmetries of the carrier's blocks); the `g_D^0`
half; anything about the size of either side; that the datum's `η` is `L^{-K}`. Shown: for odd
`L ≥ 5` and every level `k`, at the datum of `exists_probeGain_stop_markedField_witness` at the
stop level `k + 1` (`K = k + 2`; its window `L ∣ M`, `M / L` odd, `4 L < M`, `M = L^m`, and its
level conditions, jointly) with the masses `depthMass L 1 K` at every level, the antiperiodic
characters `α_χ = π / e_j` (`e_j > 0`, `χ² = 1` at every level `j ≤ k`), the coordinate reflection
`r` of the coordinate `0` (`r.right = 1`, `r ≠ 1`) and the offsets `b_j = (L^{k+1-j} - 1) e_0`
(`b_{k+1} = 0`, built downward by `b_j = L b_{j+1} + c₀ - r c₀`, `c₀ = (⌊L/2⌋, …)`), and the
NONZERO copy `ĉ` of the cell `0` of the placed probe: for every complex `t`,
`∑_X 𝔓_{k+1}(X, g (t ĉ)) = ∑_X 𝔓_{k+1}(X, t ĉ)` with `g = blockSymm (L L^k M) r b_{k+1}`. -/
theorem sum_accumulatedDeterminant_flow_blockReflection_witness {ρ : ℝ} {L : ℕ} [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (k : ℕ) :
    ∃ (m T K : ℕ) (ej : ℕ → ℝ) (r : SignedPerm (Fin 3)) (b : ℕ → Fin 3 → ℤ)
      (ĉ : LatticeLink
        (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) →
        ℝ),
      K = k + 2 ∧ L ∣ L ^ m ∧ Odd (L ^ m / L) ∧ 4 * L < L ^ m ∧
      (∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) ∧
      (∀ j < k + 1, 0 < ej j ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
        Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1) ∧
      r.right = 1 ∧ r ≠ 1 ∧ (∀ i, r.left i = if i = 0 then -1 else 1) ∧
      (∀ j i, b j i = if i = 0 then (L : ℤ) ^ (k + 1 - j) - 1 else 0) ∧
      (∀ j ≤ k, b j = (L : ℤ) • b (j + 1) + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
        r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) ∧
      ĉ ≠ 0 ∧
      (∃ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (η e : ℝ) (p : ℕ) (v : ProbeSpace), ∀ l,
        ĉ l = e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ *
          periodizedSource
            (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
            (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l)) ∧
      ∀ t : ℂ,
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
              (depthMass L 1 K) (ej j) (fun _ ↦ Real.pi / ej j))
            (k + 1) X (connectionAct (blockSymm (L * L ^ k * L ^ m) r (b (k + 1)))
              (fun l ↦ t * (ĉ l : ℂ))) =
        ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
          accumulatedDeterminant
            (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
            (A := fun j ↦ LatticeLink
              (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
            (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
            (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
              else ∅)
            (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
              (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                  c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
              (depthMass L 1 K) (ej j) (fun _ ↦ Real.pi / ej j))
            (k + 1) X (fun l ↦ t * (ĉ l : ℂ)) := by
  obtain ⟨_, _, _, _, m, T, K, hK, hLM, hoddM, h4, _, _, _, hlev, _, β, _, η, _, _, _, _, _, _,
    _, _, _, _, _, p, v, _, _, F, _, _, _, h0F, _, _, hcopy, _, _, _, _, _, _, e, _, _, _, _, he,
    _, _, _, _, _, _, _, _, _, ej, _, _, hdata, _, _⟩ :=
    exists_probeGain_stop_markedField_witness hL hL5 (k + 1) 0 0 1 1 one_pos
  obtain ⟨r, hr1, hr2⟩ : ∃ r : SignedPerm (Fin 3), r.right = 1 ∧
      ∀ i, r.left i = if i = 0 then -1 else 1 :=
    ⟨SemidirectProduct.inl (fun i ↦ if i = 0 then -1 else 1), SemidirectProduct.right_inl _,
      fun i ↦ by rw [SemidirectProduct.left_inl]⟩
  have hr1' : r ≠ 1 := by
    intro h
    have h0 := hr2 0
    rw [h, SemidirectProduct.one_left] at h0
    have h3 := congrArg (fun u : ℤˣ ↦ (u : ℤ)) h0
    norm_num at h3
  obtain ⟨b, hbdef⟩ : ∃ b : ℕ → Fin 3 → ℤ,
      ∀ j i, b j i = if i = 0 then (L : ℤ) ^ (k + 1 - j) - 1 else 0 :=
    ⟨fun j i ↦ if i = 0 then (L : ℤ) ^ (k + 1 - j) - 1 else 0, fun _ _ ↦ rfl⟩
  have h2 : 2 * (L / 2) + 1 = L := by
    obtain ⟨l, hl⟩ := hL
    omega
  have h2' : (2 : ℤ) * ((L / 2 : ℕ) : ℤ) + 1 = L := by exact_mod_cast h2
  have hb : ∀ j ≤ k, b j = (L : ℤ) • b (j + 1) + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)) := by
    intro j hj
    funext i
    have hpow : (L : ℤ) ^ (k + 1 - j) = L * L ^ (k + 1 - (j + 1)) := by
      rw [show k + 1 - j = k + 1 - (j + 1) + 1 by omega, pow_succ, mul_comm]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, SignedPerm.smul_apply, hbdef, hr2]
    by_cases hi : i = 0
    · subst hi
      simp only [↓reduceIte, Units.smul_def, Units.val_neg, Units.val_one, smul_eq_mul, neg_mul,
        one_mul]
      linear_combination hpow - h2'
    · simp only [hi, ↓reduceIte, Units.smul_def, Units.val_one, smul_eq_mul, mul_zero, one_mul,
        zero_add, sub_self]
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : LatticeLink
      (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1))))) (Fin 3) → ℝ,
      ∀ l, ĉ l = e⁻¹ * (√((L ^ (k + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource
          (fun _ ↦ L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))) η
          (referenceCellForm p η v β 0) (LatticeLink.equivCubicalCell l) :=
    ⟨_, fun _ ↦ rfl⟩
  have hLk : (0 : ℝ) < ((L ^ (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (NeZero.pos L) (k + 1)
  have hĉ0 : ĉ ≠ 0 := by
    obtain ⟨l0, hl0⟩ := hcopy 0 h0F
    intro h0
    have h1 := congrFun h0 l0
    rw [Pi.zero_apply, hĉ] at h1
    exact mul_ne_zero (mul_ne_zero (inv_ne_zero he.ne') (inv_ne_zero (Real.sqrt_pos.2 hLk).ne'))
      hl0 h1
  have hχ : ∀ j < k + 1, 0 < ej j ∧ ∀ _I : Set.powersetCard (Fin 3) 1,
      Complex.exp (Complex.I * ej j * ((Real.pi / ej j : ℝ) : ℂ)) ^ 2 = 1 := by
    intro j hj
    have hej := (hdata j hj).2.2.1
    have hej0 : (ej j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hej.ne'
    refine ⟨hej, fun _ ↦ ?_⟩
    have e1 : Complex.I * (ej j : ℂ) * ((Real.pi / ej j : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      rw [mul_assoc, mul_comm (ej j : ℂ), Complex.ofReal_div, div_mul_cancel₀ _ hej0, mul_comm]
    rw [e1, Complex.exp_pi_mul_I]
    norm_num
  refine ⟨m, T, K, ej, r, b, ĉ, by omega, hLM, hoddM, h4, hlev, hχ, hr1, hr1', hr2, hbdef, hb,
    hĉ0, ⟨β, η, e, p, v, hĉ⟩, fun t ↦ ?_⟩
  exact sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm (ρ := ρ) L m T K hL hL5 hLM
    hoddM h4 k hlev (fun _ ↦ depthMass L 1 K) ej (fun j _ ↦ Real.pi / ej j)
    (fun j hj I ↦ (hχ j hj).2 I) r hr1 b hb (fun l ↦ t * (ĉ l : ℂ))

end CovarianceWitness

end AbelianGauge
