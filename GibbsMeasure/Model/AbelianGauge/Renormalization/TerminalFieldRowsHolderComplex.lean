/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsHolder
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransportGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.ChamberDirac.BlockedComplex
public import GibbsMeasure.Model.LatticeGauge.Abelian.MeanScaleKernel

/-!
# The short Hölder rows at a complex point of the domain

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17394–17414), the entry `δ_{α,A} H_*` (short)
of l.17397 on the pairs with `d_X < 1`, at a complex point `B = R + 𝒞` of the domain `𝒲`
(l.17416–17423): `R` a real connection near a gradient on every cube neighbourhood (the step
data `c_θ + C + A_χ` of l.14871–14875 with the seam of l.6428–6431) and `𝒞` a complex field with
small sup norm. The print derives the table from the propagator estimates at complex points of
`G̃_*`; here the complex data enter FBM1 Propositions 4.1 and 4.3 at complex connections as a
perturbation of the real reference.

WEAKER than the print, first: the Hölder exponent `α ∈ [0, 1)` is fixed before the constants;
the constants are existential (not `304 e b a'`, not the calibrated `C^F`, l.17382–17386); the
carrier's window for l.17306–17307; the smallness `L^k |q| ‖𝒞‖_∞ ≤ c_δ` with an existential
`c_δ` (the print: `𝔦 < 1/16` on `𝒲`, l.17418–17419); the reference mass `0 ≤ μ ≤ 1`.

* `AbelianGauge.norm_pairTransport_add_mul_circleExp_sub_one_le_of_cubeNeighbours`: the pair
  phase at a complex field `B + 𝒞`, `B` real near a gradient, in Hölder form.
* `AbelianGauge.exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le`: the short Hölder
  rows of the field map of any Hermitian Clifford family at `R + 𝒞`.
* `AbelianGauge.exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_add_le`: the short
  Hölder rows of `H_k` and `H̄_k` at `R_t + 𝒞`, `R_t` the step data.

## References

* QED3.tex 31a47c5: l.6428–6431, l.14871–14875, l.17382–17423.
* FBM1: *Chamber fermion locality and local integration*, Propositions 4.1 and 4.3.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The pair phase of a complex field near a gauge, in Hölder form** (QED3.tex 31a47c5
l.17401–17404 at a complex point `B + 𝒞` of `𝒲`, l.17416–17423): on the torus `(ℤ/n)^ι` cut
into cubes of odd side `s`, `s K = n`, `3 s + ℓ ≤ n`, `ℓ ≥ 1`, if `q B` is real and within `δ`
of the gradient of `f` on the links based over the neighbouring cubes of `k`,
`card ι · ℓ δ ≤ 1`, and the complex field `𝒞` has `‖𝒞‖ ≤ κ` with `card ι · ℓ |q| κ ≤ 1/2`,
then for two sites `c`, `c'` over those cubes at sup distance `d ≤ ℓ` the gauged transport
`U_{B + 𝒞}(c, c') e^{i f(c)} e^{-i f(c')}` is within
`(4 card ι · ℓ δ + 2 card ι · ℓ |q| κ) (max(d, 1)/ℓ)^α` of one, for every `α ≤ 1`
(`U_{B + 𝒞} = U_B U_𝒞`, `pairTransport_add`; the real factor by
`norm_pairTransport_mul_circleExp_sub_one_le_of_cubeNeighbours`; `|τ 𝒞| ≤ card ι · d κ` by
`norm_complexExtend_contourSumₗ_le`). -/
theorem norm_pairTransport_add_mul_circleExp_sub_one_le_of_cubeNeighbours {ι : Type*}
    [Fintype ι] [DecidableEq ι] {n s K ℓ : ℕ} [NeZero n] (hn : s * K = n) (hs : Odd s)
    (hsℓ : 3 * s + ℓ ≤ n) (hℓ : 1 ≤ ℓ) {k : ι → ZMod K} (q : ℝ)
    (B : LatticeLink (ι → ZMod n) ι → ℝ) (f : (ι → ZMod n) → ℝ) {δ α : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ x ν, x ∈ cubeSites s K (cubeNeighbours k) →
      |q * B ⟨x, ν⟩ - (f (x + Pi.single ν 1) - f x)| ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) * ((ℓ : ℝ) * δ) ≤ 1)
    (𝒞 : LatticeLink (ι → ZMod n) ι → ℂ) {κ : ℝ} (hκ : 0 ≤ κ) (h𝒞 : ∀ l, ‖𝒞 l‖ ≤ κ)
    (hsmall' : (Fintype.card ι : ℝ) * ((ℓ : ℝ) * (|q| * κ)) ≤ 1 / 2) (hα : α ≤ 1)
    {c c' : ι → ZMod n} (hc : c ∈ cubeSites s K (cubeNeighbours k))
    (hc' : c' ∈ cubeSites s K (cubeNeighbours k)) (hd : ZMod.torusSupDist c c' ≤ ℓ) :
    ‖pairTransport q (fun l ↦ (B l : ℂ) + 𝒞 l) c c' * (Circle.exp (f c) : ℂ) *
        starRingEnd ℂ (Circle.exp (f c')) - 1‖ ≤
      (4 * Fintype.card ι * ((ℓ : ℝ) * δ) + 2 * Fintype.card ι * ((ℓ : ℝ) * (|q| * κ))) *
        (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α := by
  have hR := norm_pairTransport_mul_circleExp_sub_one_le_of_cubeNeighbours hn hs hsℓ hℓ q B f
    hδ hB hsmall hα hc hc' hd
  have hd' : (ZMod.torusSupDist c c' : ℝ) ≤ ℓ := by exact_mod_cast hd
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (ℓ : ℝ) ≠ 0 := (zero_lt_one.trans_le hℓ').ne'
  have hcard : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hlen : ((∑ μ, (torusOffset c c' μ).natAbs : ℕ) : ℝ) ≤
      Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) := by
    have h : ∑ μ, (torusOffset c c' μ).natAbs ≤ Fintype.card ι * ZMod.torusSupDist c c' := by
      calc ∑ μ, (torusOffset c c' μ).natAbs ≤ ∑ _μ : ι, ZMod.torusSupDist c c' :=
            Finset.sum_le_sum fun μ _ ↦ by
              rw [ZMod.torusSupDist_comm]
              exact ZMod.natAbs_valMinAbs_le_torusSupDist c' c μ
        _ = Fintype.card ι * ZMod.torusSupDist c c' := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    exact_mod_cast h
  have hτ : ‖Complex.I * q *
      (contourSumₗ (Pi.single · (1 : ZMod n)) c (torusOffset c c')).complexExtend 𝒞‖ ≤
      |q| * (Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) * κ) := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_complexExtend_contourSumₗ_le _ c _ hκ
      fun _ _ l _ ↦ h𝒞 l).trans (mul_le_mul_of_nonneg_right hlen hκ)) (abs_nonneg q)
  have hτ1 : |q| * (Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) * κ) ≤ 1 / 2 := by
    have h1 : Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) * κ ≤
        Fintype.card ι * ((ℓ : ℝ) * κ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hκ) hcard
    calc |q| * (Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) * κ)
        ≤ |q| * (Fintype.card ι * ((ℓ : ℝ) * κ)) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg q)
      _ = Fintype.card ι * ((ℓ : ℝ) * (|q| * κ)) := by ring
      _ ≤ 1 / 2 := hsmall'
  have hE1 : ‖pairTransport q 𝒞 c c' - 1‖ ≤
      2 * (|q| * (Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) * κ)) := by
    rw [pairTransport]
    exact (Complex.norm_exp_sub_one_le (hτ.trans (hτ1.trans (by norm_num)))).trans
      (mul_le_mul_of_nonneg_left hτ (by norm_num))
  have hEn : ‖pairTransport q 𝒞 c c'‖ ≤ 2 := by
    calc ‖pairTransport q 𝒞 c c'‖ = ‖(pairTransport q 𝒞 c c' - 1) + 1‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖pairTransport q 𝒞 c c' - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ 2 := by
          rw [norm_one]
          linarith
  have hX := div_le_rpow_max_div hℓ' hd' hα
  have hX0 : 0 ≤ (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α :=
    Real.rpow_nonneg (div_nonneg (le_max_of_le_right zero_le_one) (Nat.cast_nonneg _)) _
  have hE2 : ‖pairTransport q 𝒞 c c' - 1‖ ≤ 2 * Fintype.card ι * ((ℓ : ℝ) * (|q| * κ)) *
      (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α := by
    refine hE1.trans ?_
    have e : 2 * (|q| * (Fintype.card ι * (ZMod.torusSupDist c c' : ℝ) * κ)) =
        2 * Fintype.card ι * ((ℓ : ℝ) * (|q| * κ)) * ((ZMod.torusSupDist c c' : ℝ) / ℓ) := by
      rw [mul_div_assoc', eq_div_iff hℓ0]
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_left hX
      (mul_nonneg (mul_nonneg (by norm_num) hcard)
        (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (abs_nonneg q) hκ)))
  have hsplit : pairTransport q (fun l ↦ (B l : ℂ) + 𝒞 l) c c' =
      pairTransport q (fun l ↦ (B l : ℂ)) c c' * pairTransport q 𝒞 c c' :=
    pairTransport_add q (fun l ↦ (B l : ℂ)) 𝒞 c c'
  have e2 : pairTransport q (fun l ↦ (B l : ℂ) + 𝒞 l) c c' * (Circle.exp (f c) : ℂ) *
      starRingEnd ℂ (Circle.exp (f c')) - 1 =
      (pairTransport q (fun l ↦ (B l : ℂ)) c c' * (Circle.exp (f c) : ℂ) *
        starRingEnd ℂ (Circle.exp (f c')) - 1) * pairTransport q 𝒞 c c' +
      (pairTransport q 𝒞 c c' - 1) := by
    rw [hsplit]
    ring
  rw [e2]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  have h1 := mul_le_mul hR hEn (norm_nonneg _)
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hcard)
      (mul_nonneg (Nat.cast_nonneg _) hδ)) hX0)
  calc _ ≤ 2 * Fintype.card ι * ((ℓ : ℝ) * δ) * (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α *
          2 + 2 * Fintype.card ι * ((ℓ : ℝ) * (|q| * κ)) *
          (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α := add_le_add h1 hE2
    _ = _ := by ring

/-- **The short Hölder rows of the field map and the decaying Hölder rows of the fine inverse at a
complex point near a real connection near a gradient** (QED3.tex 31a47c5
eq:interacting-terminal-input, the entries `δ_{α,A} H_*` and `δ_{α,A} S_*` (short) of l.17397 on
the pairs with `d_X < 1`, l.17406–17414, before localisation by `E`, at a complex point `B = R + 𝒞`
of `𝒲`, l.17416–17423). WEAKER than the print, first: as
`exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le` (the Hölder exponent fixed before the
constants; `𝒮`, `M₀`, `c_δ`, and here the rate `ϑ`, existential; the carrier's window; `R` within
`δ ≤ c_δ L^{-k}` of a gradient on the cube neighbourhoods, `|q| M L^k ≤ c_δ`; `0 ≤ μ ≤ 1`); the
decay is in the `ℓ¹` distance of the fine sites at the rate `ϑ L^{-k}`, from the first point of the
pair. At the data of that statement, on every Hölder pair at sup distance at most `L^k`: its row
bound (the first conjunct, which is that statement), and the row of `δ_{α,B} F_k(B)⁻¹` weighted by
`e^{(ϑ/L^k) d₁}` has absolute sum at most `𝒮`. Proof: as that statement, with the weighted bound of
`exists_sum_norm_meanFieldC_le_and_weightedRowNorm_inv` read on the row of the pair. -/
theorem exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le_and_inv
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ρ : ℝ} (hρ : 0 < ρ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧ ∃ ϑ : ℝ, 0 < ϑ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (Rt : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
        (f : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N)) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * Rt ⟨x, ν⟩ - (f j (x + Pi.single ν 1) - f j x)| ≤ δ) →
      ∀ (𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖𝒞 l‖ ≤ M) →
      |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      ∀ x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k →
        ∑ j, ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ) + 𝒞 l) *
          meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q fun l ↦ (Rt l : ℂ) + 𝒞 l)
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ) + 𝒞 l)) x j‖ ≤ 𝒮 ∧
        ∑ j, Real.exp (ϑ / ((L ^ k : ℕ) : ℝ) * torusDist x.1.1.1.1 j.1.1) *
          ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ) + 𝒞 l) *
            (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ ![6, 6 * √2, 6 * √2, 6] ρ
              (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q fun l ↦ (Rt l : ℂ) + 𝒞 l)
              (chamberSitePhase L k q fun l ↦ (Rt l : ℂ) + 𝒞 l))⁻¹) x j‖ ≤ 𝒮 := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, _hCC, H⟩ :=
    exists_sum_norm_meanFieldC_le_and_weightedRowNorm_inv γ
    ![6, 6 * √2, 6 * √2, 6] ρ hγ hγγ sum_smul_bondDirection_standard hρ standardWeights_pos 1
    (bmax := 1) (κ := 1 / 2) zero_le_one (by norm_num) hα0 hα1
  obtain ⟨Kh, hKh0, hKhe⟩ : ∃ Kh : ℝ, 0 ≤ Kh ∧ (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) *
      (|(![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) (Fin.last (2 + 1))| / 2 * (|ρ| + 1)) = Kh :=
    ⟨_, by positivity, rfl⟩
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 2 * Real.exp ϑ * Kh + 6 * Real.exp (3 * ϑ) := ⟨_, rfl⟩
  have hK₁0 : 0 ≤ K₁ := by
    rw [hK₁]
    have h2 := Real.exp_pos (3 * ϑ)
    have h3 : 0 ≤ Real.exp ϑ * Kh := mul_nonneg (Real.exp_pos ϑ).le hKh0
    linarith
  have hCVC : 0 ≤ CV * C := mul_nonneg hCV hC
  have hCK : 0 ≤ C * K₁ := mul_nonneg hC hK₁0
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 64 * (CV * C + C * K₁ + 1) := ⟨_, rfl⟩
  have hD0 : 0 < D := by
    rw [hD]
    linarith
  have hD1 : 64 ≤ D := by
    rw [hD]
    linarith
  have hD2 : 64 * (CV * C) ≤ D := by
    rw [hD]
    linarith
  have hD3 : 64 * (C * K₁) ≤ D := by
    rw [hD]
    linarith
  refine ⟨max 1 (Real.exp 1 * (32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C)),
    le_max_left _ _, 2 ^ (2 + 3) * CC * C, 1 / D, one_div_pos.2 hD0, ϑ, hϑ,
    fun L _ hL hL1 k hk N _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hMsc q Rt f δ hδ hδℓ hf 𝒞 M
      h𝒞 h𝔦 x hx ↦ ?_⟩
  set B : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ := fun l ↦ (Rt l : ℂ) + 𝒞 l
    with hBdef
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk' : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hLk
  have hLk1 : (1 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hLk
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := inv_pos.2 hLk'
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL3 : 3 ≤ L := by
    obtain ⟨r, hr⟩ := hL
    omega
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb2 : (1 : ℝ) / 2 ≤ blockPenaltyCoeff (L : ℝ) k := by
    have hbm := sub_le_blockPenaltyCoeff hL1' hk
    have h3 : (3 : ℝ) ≤ L := by exact_mod_cast hL3
    have h3' : (L : ℝ)⁻¹ ≤ 1 / 3 := by
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) h3
    linarith
  have hsc : Odd sc := by
    have e : sc = L ^ k * (sc / L ^ k) := (Nat.mul_div_cancel' hdvd).symm
    rw [e]
    exact hL.pow.mul hodd
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (h𝒞 ⟨0, 0⟩)
  have hx0 : 0 ≤ ((L ^ k : ℕ) : ℝ) * δ := mul_nonneg hLk'.le hδ
  have hδ0' : 0 ≤ δ * ((L ^ k : ℕ) : ℝ) := mul_nonneg hδ hLk'.le
  have hδD : δ * ((L ^ k : ℕ) : ℝ) * D ≤ 1 := (le_div_iff₀ hD0).1 hδℓ
  have hδ64 : δ * ((L ^ k : ℕ) : ℝ) * 64 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hD1 hδ0').trans hδD
  have hδCV : δ * ((L ^ k : ℕ) : ℝ) * (64 * (CV * C)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hD2 hδ0').trans hδD
  have hqM0 : 0 ≤ |q| * M := mul_nonneg (abs_nonneg q) hM0
  have hi0 : 0 ≤ |q| * M * ((L ^ k : ℕ) : ℝ) := mul_nonneg hqM0 hLk'.le
  have h𝔦D : |q| * M * ((L ^ k : ℕ) : ℝ) * D ≤ 1 := (le_div_iff₀ hD0).1 h𝔦
  have h𝔦64 : |q| * M * ((L ^ k : ℕ) : ℝ) * 64 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hD1 hi0).trans h𝔦D
  have h𝔦CK : |q| * M * ((L ^ k : ℕ) : ℝ) * (64 * (C * K₁)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hD3 hi0).trans h𝔦D
  have hqM : |q| * M ≤ 1 / 2 := by
    have h := le_mul_of_one_le_right hqM0 hLk1
    linarith
  have hsmall : CV * (3 * δ) * (C * ((L ^ k : ℕ) : ℝ)) ≤ 1 / 2 := by linarith
  have hRl : ∀ (y : Fin 3 → ZMod (L ^ k * N)) (ν : Fin 3),
      LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν)) =
        (⟨y, ν⟩ : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3)) := fun y ν ↦ by
    simp only [LatticeLink.equivCubicalCell, Equiv.symm_trans_apply, Equiv.symm_apply_apply,
      LatticeLink.equivProd_symm_apply]
  have hfc : ∀ j y ν, y ∈ cubeSites sc K' (cubeNeighbours j) →
      |q * Rt (LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν))) -
        (f j (y + Pi.single ν 1) - f j y)| ≤ δ := fun j y ν hy ↦ by
    rw [hRl]
    exact hf j y ν hy
  have hzb : ∀ b, expLinkC q (fun l ↦ ((Rt (LatticeLink.equivCubicalCell.symm l) : ℝ) : ℂ)) b =
      ((Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) := fun b ↦ by
    rw [Circle.coe_exp]
    simp only [expLinkC]
    congr 1
    push_cast
    ring
  have hreal : ∀ y : Fin 3 → ZMod (L ^ k * N), ∃ r : ℝ,
      nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun l ↦ ((Rt (LatticeLink.equivCubicalCell.symm l) : ℝ) : ℂ)) (y, 1) = (r : ℂ) :=
    fun y ↦ ⟨_, nestedPhaseMap_ofReal _ _ _ _ _ _⟩
  choose r hr using hreal
  have hψn : ∀ y, nestedPhase (ZMod.torusCast (L ^ k * N)) q
      (fun l ↦ ((Rt (LatticeLink.equivCubicalCell.symm l) : ℝ) : ℂ)) y =
        Circle.toUnits (Circle.exp (q * r y)) := fun y ↦ Units.ext (by
    rw [Circle.toUnits_apply, Units.val_mk0, Circle.coe_exp, nestedPhase, coe_expPhaseC, hr y]
    congr 1
    push_cast
    ring)
  have hu : ∀ j y ν, y ∈ cubeSites sc K' (cubeNeighbours j) →
      ‖((Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm (linkEquiv (y, ν)))) : Circle) :
          ℂ) - gaugeLinkField (ZMod.torusCast (L ^ k * N)) (fun z ↦ Circle.exp (f j z))
            (linkEquiv (y, ν))‖ ≤ 3 * δ := fun j y ν hy ↦ by
    have h1 := norm_expLinkC_sub_gaugeLinkField_le (ZMod.torusCast (L ^ k * N)) q
      (fun l ↦ Rt (LatticeLink.equivCubicalCell.symm l)) (f j) y ν
    rw [hzb, ZMod.torusCast_single] at h1
    exact h1.trans ((hfc j y ν hy).trans (by linarith))
  have hφs : ∀ j, ∃ c₁ : (Fin 3 → ZMod N) → Circle, ∀ y,
      y ∈ cubeSites sc K' (cubeNeighbours j) →
        ‖((Circle.exp (q * r y) : Circle) : ℂ) -
          (Circle.exp (f j y) * c₁ (torusBlockIndex (L ^ k) N y) : Circle)‖ ≤
            ((L ^ k : ℕ) : ℝ) * (3 * δ) := fun j ↦
    ⟨fun y ↦ (Circle.exp (f j (torusBlockCenter (L ^ k) N y)))⁻¹, fun y hy ↦ by
      have h1 := norm_nestedPhase_sub_gauge_le hL hdvd q
        (fun l ↦ Rt (LatticeLink.equivCubicalCell.symm l)) (f j) _ (hfc j) hy
      rw [hψn y, Circle.toUnits_apply, Units.val_mk0] at h1
      refine h1.trans_eq ?_
      push_cast
      ring⟩
  have hβ : IsTorusBlocks (1 * L ^ k) (torusBlockIndex (ι := Fin 3) (L ^ k) N) := by
    rw [one_mul]
    exact isTorusBlocks_torusBlockIndex (L ^ k) N
  have hM' : (2 : ℝ) ^ (2 + 3) * CC * (C * ((L ^ k : ℕ) : ℝ)) ≤ (sc : ℝ) := by
    calc (2 : ℝ) ^ (2 + 3) * CC * (C * ((L ^ k : ℕ) : ℝ)) =
          2 ^ (2 + 3) * CC * C * ((L ^ k : ℕ) : ℝ) := by ring
      _ ≤ (sc : ℝ) := hMsc
  have hsm3 : (Fintype.card (Fin 3) : ℝ) * (((L ^ k : ℕ) : ℝ) * δ) ≤ 1 := by
    rw [show ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 by simp]
    linarith
  have hsm3' : (Fintype.card (Fin 3) : ℝ) * (((L ^ k : ℕ) : ℝ) * (|q| * M)) ≤ 1 / 2 := by
    rw [show ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 by simp]
    linarith
  have hA : ∀ b, ‖B (LatticeLink.equivCubicalCell.symm b) -
      (Rt (LatticeLink.equivCubicalCell.symm b) : ℂ)‖ ≤ M := fun b ↦ by
    simp only [hBdef, add_sub_cancel_left]
    exact h𝒞 _
  have hre : ∀ v, (nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
      (fun l ↦ ((Rt (LatticeLink.equivCubicalCell.symm l) : ℝ) : ℂ)) v).im = 0 := fun v ↦ by
    rw [nestedPhaseMap_ofReal]
    exact Complex.ofReal_im _
  have hτD : ∀ v, ‖nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
      (fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) v -
      nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift
        (fun l ↦ ((Rt (LatticeLink.equivCubicalCell.symm l) : ℝ) : ℂ)) v‖ ≤
      3 / 2 * ((L ^ k : ℕ) : ℝ) * M := fun v ↦ by
    rw [← Pi.sub_apply, ← map_sub]
    have e : (fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) -
        (fun l ↦ ((Rt (LatticeLink.equivCubicalCell.symm l) : ℝ) : ℂ)) =
        fun b ↦ 𝒞 (LatticeLink.equivCubicalCell.symm b) := by
      funext b
      simp only [Pi.sub_apply, hBdef, add_sub_cancel_left]
    rw [e, nestedPhaseMap_apply]
    refine (norm_complexExtend_nestedContourSumₗ_le_of_block (ZMod.torusCast (L ^ k * N)) hL k
      (ZMod.torusLift v.1)
      (A := latticeLinkField fun b ↦ 𝒞 (LatticeLink.equivCubicalCell.symm b)) hM0
      fun z ν _ ↦ h𝒞 _).trans ?_
    rw [Fintype.card_fin]
    push_cast
    linarith
  have hqΛ : 2 * |q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M) ≤ 1 := by linarith
  have hv₂ : (weightedRowNorm (expWeight (ϑ / ((L ^ k : ℕ) : ℝ))
      (fun x x' : ((Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusDist x.1.1 x'.1.1))
      (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) N v.1) (fun v ↦ chamberSitePhase L k q B v.1) *
        blockAverageUnits
          (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) N v.1) (fun v ↦ chamberSitePhase L k q B v.1) -
        blockMean
          (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦
            torusBlockIndex (L ^ k) N v.1) (fun v ↦ Circle.exp (q * r v.1))) : ℝ) ≤
      Real.exp (3 * ϑ) * (4 * |q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)) := by
    rw [blockLiftUnits_mul_blockAverageUnits]
    refine coe_weightedRowNorm_blockMeanUnits_sub_le _ _ _
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg q))
        (mul_nonneg (mul_nonneg (by norm_num) hLk'.le) hM0))
      (fun v v' _ ↦ ?_) _ (Real.exp_pos _).le (fun a b hab ↦ ?_)
    · have h := norm_expPhaseC_ratio_sub_le q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift) hre hτD hqΛ (v.1, 1)
        (v'.1, 1)
      simp only [hr, Complex.ofReal_re] at h
      exact h
    · have hd := torusDist_le_of_torusBlockIndex_eq hab
      rw [coe_expWeight, Real.exp_le_exp]
      calc ϑ / ((L ^ k : ℕ) : ℝ) * torusDist a.1.1 b.1.1
          ≤ ϑ / ((L ^ k : ℕ) : ℝ) * ((Fintype.card (Fin 3) : ℝ) * (((L ^ k : ℕ) : ℝ) - 1)) :=
            mul_le_mul_of_nonneg_left hd (div_nonneg hϑ.le hLk'.le)
        _ ≤ 3 * ϑ := by
            rw [Fintype.card_fin, div_mul_eq_mul_div, div_le_iff₀ hLk']
            push_cast
            linarith
  have hψc : ∀ x, ‖(((chamberSitePhase L k q B x)⁻¹ : ℂˣ) : ℂ)‖ ≤
      Real.exp (|q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)) := fun x ↦
    (norm_expPhaseC_le_and_norm_inv_le q
      (nestedPhaseMap (ZMod.torusCast (L ^ k * N)) L k ZMod.torusLift) hre hτD (x, 1)).2
  have hexp1 : Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) ≤ Real.exp ϑ :=
    Real.exp_le_exp.2 (div_le_self hϑ.le hLk1)
  have hvC : (Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) * (2 * |q| * M * Kh) +
      ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff (L : ℝ) k *
        (Real.exp (3 * ϑ) * (4 * |q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)))) *
      (2 ^ (2 + 3) * (C * ((L ^ k : ℕ) : ℝ))) ≤ 1 / 2 := by
    have e : (Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) * (2 * |q| * M * Kh) +
        ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff (L : ℝ) k *
          (Real.exp (3 * ϑ) * (4 * |q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)))) *
        (2 ^ (2 + 3) * (C * ((L ^ k : ℕ) : ℝ))) =
        32 * (C * (Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) *
            (2 * Kh * (|q| * M * ((L ^ k : ℕ) : ℝ))) +
          (((L ^ k : ℕ) : ℝ)⁻¹ * ((L ^ k : ℕ) : ℝ)) * (blockPenaltyCoeff (L : ℝ) k *
            (6 * Real.exp (3 * ϑ) * (|q| * M * ((L ^ k : ℕ) : ℝ)))))) := by ring
    rw [e, inv_mul_cancel₀ hLk'.ne', one_mul]
    have h1 : Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) * (2 * Kh * (|q| * M * ((L ^ k : ℕ) : ℝ))) ≤
        Real.exp ϑ * (2 * Kh * (|q| * M * ((L ^ k : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_right hexp1 (mul_nonneg (mul_nonneg (by norm_num) hKh0) hi0)
    have h2 : blockPenaltyCoeff (L : ℝ) k *
        (6 * Real.exp (3 * ϑ) * (|q| * M * ((L ^ k : ℕ) : ℝ))) ≤
        6 * Real.exp (3 * ϑ) * (|q| * M * ((L ^ k : ℕ) : ℝ)) :=
      mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) hi0) hb1
    have h3 : C * (Real.exp ϑ * (2 * Kh * (|q| * M * ((L ^ k : ℕ) : ℝ))) +
        6 * Real.exp (3 * ϑ) * (|q| * M * ((L ^ k : ℕ) : ℝ))) =
        C * (K₁ * (|q| * M * ((L ^ k : ℕ) : ℝ))) := by
      rw [hK₁]
      ring
    have h4 : C * (K₁ * (|q| * M * ((L ^ k : ℕ) : ℝ))) ≤ 1 / 64 := by linarith
    have h5 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC
    linarith
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ≥0,
      (θ' : ℝ) = 12 * (((L ^ k : ℕ) : ℝ) * δ) + 6 * (((L ^ k : ℕ) : ℝ) * (|q| * M)) :=
    ⟨⟨12 * (((L ^ k : ℕ) : ℝ) * δ) + 6 * (((L ^ k : ℕ) : ℝ) * (|q| * M)),
      add_nonneg (mul_nonneg (by norm_num) hx0)
        (mul_nonneg (by norm_num) (mul_nonneg hLk'.le hqM0))⟩, rfl⟩
  obtain ⟨⟨-, -, hHQ⟩, -, hHQw⟩ := H (B := Fin 3 → ZMod N) (B₁ := Fin 3 → ZMod N) (L ^ k * N)
    (ZMod.torusCast (L ^ k * N)) (fun ν ↦ ZMod.torusCast_single _ ν) (L ^ k)
    (torusBlockIndex (L ^ k) N) hβ (torusBlockIndex (L ^ k) N)
    (isTorusBlocks_torusBlockIndex (L ^ k) N) 1
    (blockMean_one_mul_self (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N v.1))
    1 isHermitian_one (one_mul 1) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ hη
    (by rw [← mul_assoc, mul_inv_cancel₀ hLk'.ne', one_mul]; exact hb2)
    (by rw [← mul_assoc, mul_inv_cancel₀ hLk'.ne', one_mul]; exact hb1)
    (mul_nonneg hη.le hμ) (by rw [one_div]; exact mul_le_of_le_one_right hη.le hμ1) sc K' hNK
    (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [one_mul]) (by rwa [one_mul]) hM'
    (fun b ↦ Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)))
    (fun v ↦ Circle.exp (q * r v.1)) (fun v ↦ Circle.exp (q * r v.1))
    (fun j y ↦ Circle.exp (f j y)) (3 * δ) (by linarith) hu
    (fun j ↦ (hφs j).imp fun c hc v hv ↦ by simpa only [Pi.one_apply, one_mul] using hc v.1 hv)
    (fun j ↦ (hφs j).imp fun c hc v hv ↦ hc v.1 hv) hsmall
    {y : HolderPair (L ^ k * N) sc // ZMod.torusSupDist y.1.1.1 y.1.2.1 ≤ L ^ k}
    (fun y ↦ y.1.1.1) (fun y ↦ y.1.1.2) (fun y ↦ y.2)
    (fun y ↦ pairTransport q B y.1.1.1.1 y.1.1.2.1)
    θ'
    (fun j y h1 h2 ↦ by
      have h := norm_pairTransport_add_mul_circleExp_sub_one_le_of_cubeNeighbours hNK hsc hN3
        (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))) q Rt (f j) hδ (hf j) hsm3 𝒞
        hM0 h𝒞 hsm3' hα1.le h1 h2 y.2
      refine h.trans_eq ?_
      rw [hθ', show ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 by simp]
      ring)
    (linkPhaseC q B) (chamberSitePhase L k q B)
    (Real.exp (ϑ / ((L ^ k : ℕ) : ℝ)) * (2 * |q| * M * Kh))
    (Real.exp (3 * ϑ) * (4 * |q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)))
    (Real.exp (|q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)))
    ((coe_weightedRowNorm_chamberDiracC_expLinkC_sub_le γ ![6, 6 * √2, 6 * √2, 6] ρ
      (ZMod.torusCast (L ^ k * N)) hγ hγγ (fun ν ↦ ZMod.torusCast_single _ ν)
      (div_nonneg hϑ.le hLk'.le) _ q (A := fun b ↦ B (LatticeLink.equivCubicalCell.symm b))
      (A₀ := fun b ↦ Rt (LatticeLink.equivCubicalCell.symm b)) hA hqM).trans_eq
      (by rw [← hKhe]))
    hv₂ hvC (Real.exp_pos _).le hψc
  have hθb : (θ' : ℝ) ≤ 18 * (1 / D) := by
    rw [hθ']
    linarith
  have hS32 : 32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C ≤
      max 1 (Real.exp 1 * (32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C)) := by
    refine le_trans ?_ (le_max_right _ _)
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have h2 : 32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C ≤
        32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C :=
      mul_le_mul_of_nonneg_right (by linarith) hC
    have h3 : 0 ≤ 32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C :=
      mul_nonneg (by positivity) hC
    calc 32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C
        ≤ 32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C := h2
      _ = 1 * (32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C) := (one_mul _).symm
      _ ≤ Real.exp 1 * (32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C) :=
          mul_le_mul_of_nonneg_right h1 h3
  refine ⟨?_, ?_⟩
  swap
  · have hw := (NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (A := _) (w := _)
      ((⟨x.1, hx⟩, x.2) : {y : HolderPair (L ^ k * N) sc //
        ZMod.torusSupDist y.1.1.1 y.1.2.1 ≤ L ^ k} × (Fin 2 ⊕ Fin 2)))).trans hHQw
    simp only [NNReal.coe_sum, NNReal.coe_mul, coe_nnnorm, coe_expWeight] at hw
    refine le_trans (le_of_eq ?_) (hw.trans ?_)
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [chamberPairQuotient, Matrix.holderQuotient_mul_apply]
    · have e : ((L ^ k : ℕ) : ℝ)⁻¹ *
          (2 * (16 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * (C * ((L ^ k : ℕ) : ℝ)))) =
          32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C := by
        rw [show ((L ^ k : ℕ) : ℝ)⁻¹ *
            (2 * (16 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * (C * ((L ^ k : ℕ) : ℝ)))) =
            (((L ^ k : ℕ) : ℝ)⁻¹ * ((L ^ k : ℕ) : ℝ)) *
              (32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C) by ring,
          inv_mul_cancel₀ hLk'.ne', one_mul]
      rw [e]
      exact hS32
  have h := hHQ (⟨x.1, hx⟩, x.2)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [chamberPairQuotient, Matrix.holderQuotient_mul_apply]
  · have hc₁e : Real.exp (|q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)) ≤ Real.exp 1 :=
      Real.exp_le_exp.2 (by linarith)
    have e : ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff (L : ℝ) k *
        Real.exp (|q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)) *
        (2 * (16 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * (C * ((L ^ k : ℕ) : ℝ)))) =
        (((L ^ k : ℕ) : ℝ)⁻¹ * ((L ^ k : ℕ) : ℝ)) * (blockPenaltyCoeff (L : ℝ) k *
          Real.exp (|q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)) *
          (32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C)) := by ring
    refine (le_of_eq e).trans ?_
    rw [inv_mul_cancel₀ hLk'.ne', one_mul]
    calc blockPenaltyCoeff (L : ℝ) k * Real.exp (|q| * (3 / 2 * ((L ^ k : ℕ) : ℝ) * M)) *
          (32 * (2 + 2 * (θ' : ℝ) + 3 * Real.pi) * C)
        ≤ 1 * Real.exp 1 * (32 * (2 + 2 * (18 * (1 / D)) + 3 * Real.pi) * C) :=
          mul_le_mul (mul_le_mul hb1 hc₁e (Real.exp_pos _).le zero_le_one)
            (mul_le_mul_of_nonneg_right (by linarith) hC)
            (mul_nonneg (by positivity) hC) (by positivity)
      _ ≤ _ := by
          rw [one_mul]
          exact le_max_right _ _


/-- **The short Hölder rows of the field map at a complex point near a real connection near a
gradient** (QED3.tex 31a47c5 eq:interacting-terminal-input, the entry `δ_{α,A} H_*` (short) of
l.17397 on the pairs with `d_X < 1`, l.17413–17414, at a complex point `B = R + 𝒞` of the domain
`𝒲`, l.17416–17423; FBM1 Propositions 4.1 and 4.3 at complex connections). WEAKER than the
print, first: the Hölder exponent `0 ≤ α < 1` is fixed before the constants; `𝒮`, `M₀`, `c_δ`
existential (not `304 e b a'`, not the calibrated `C^F`, l.17382–17386); the carrier's window for
l.17306–17307; the real part `R` within `δ ≤ c_δ L^{-k}` of a gradient on the cube
neighbourhoods and the complex part with `|q| M L^k ≤ c_δ` (the print: `𝒞 ∈ 𝔛_*` and
`𝔦 < 1/16` on `𝒲`, l.17416–17419); the reference mass `0 ≤ μ ≤ 1`. For a Hermitian Clifford
family `γ` of the doubled spins, the standard weights and `ρ > 0`: at the data of
`exists_sum_norm_chamberPairQuotient_meanFieldC_window_le` and every complex field `𝒞` with
`‖𝒞‖ ≤ M` on every link and `|q| M L^k ≤ c_δ`, on every Hölder pair at sup distance at most
`L^k` the row of `δ_{α,B} H_k(B)` has absolute sum at most `𝒮`. The constants are chosen before
`L`, `k`, `N`, the mass, the window, the charge and both fields. Proof: the real proof with the
complex data `e^{i q B}`, `e^{i q τ_k B}` within `v₁ = e^{ϑ} 2 |q| M h` and
`v₂ = e^{3ϑ} 6 |q| L^k M` of the real reference
(`coe_weightedRowNorm_chamberDiracC_expLinkC_sub_le`, `norm_expPhaseC_ratio_sub_le`,
`coe_weightedRowNorm_blockMeanUnits_sub_le`), the phase bound `|ψ_B^{-1}| ≤ e^{3𝔦/2}`
(`norm_expPhaseC_le_and_norm_inv_le`) and the complex pair phases of
`norm_pairTransport_add_mul_circleExp_sub_one_le_of_cubeNeighbours`. -/
theorem exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hγ : ∀ ν, (γ ν).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {ρ : ℝ} (hρ : 0 < ρ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N],
      ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (Rt : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
        (f : (Fin 3 → ZMod K') → (Fin 3 → ZMod (L ^ k * N)) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * Rt ⟨x, ν⟩ - (f j (x + Pi.single ν 1) - f j x)| ≤ δ) →
      ∀ (𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖𝒞 l‖ ≤ M) →
      |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      ∀ x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k →
        ∑ j, ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ) + 𝒞 l) *
          meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q fun l ↦ (Rt l : ℂ) + 𝒞 l)
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ) + 𝒞 l)) x j‖ ≤ 𝒮 := by
  obtain ⟨𝒮, h𝒮, M₀, cδ, hcδ, _ϑ, -, H⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le_and_inv hγ hγγ hρ hα0 hα1
  exact ⟨𝒮, h𝒮, M₀, cδ, hcδ, fun L _ hL hL1 k hk N _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hMsc q
    Rt f δ hδ hδℓ hf 𝒞 M h𝒞 h𝔦 x hx ↦ (H L hL hL1 k hk N μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hMsc
      q Rt f δ hδ hδℓ hf 𝒞 M h𝒞 h𝔦 x hx).1⟩

/-- **The short Hölder rows of `H_k` and `H̄_k` at a complex point of the domain** (QED3.tex
31a47c5 eq:interacting-terminal-input, the entry `δ_{α,A} H_*` (short) of l.17397 on the pairs
with `d_X^α < 1`, l.17413–17414; the barred map l.17431–17434; at `B = R_t + 𝒞` with the step
data `R_t = c_θ + C + A_χ`, l.14871–14875, the seam l.6428–6431, and a complex `𝒞`: a point of
`𝒲`, l.17416–17423). WEAKER than the print, first: the Hölder exponent `0 ≤ α < 1` is fixed
before the constants; `𝒮`, `M₀`, `c_δ` existential (not `304 e b a'`, not the calibrated `C^F`,
l.17382–17386); the carrier's window for l.17306–17307; `C` real and within `δ ≤ c_δ L^{-k}` of a
gradient `d g_j` on the cube neighbourhood of every cube `j` and `|q| M L^k ≤ c_δ` for
`‖𝒞‖ ≤ M` (the print: the domain `𝒲` with `𝔦 < 1/16`, l.17416–17419); the reference mass
`0 ≤ μ ≤ 1`. At `ρ > 0`, for odd `L > 1`, `k ≥ 1`, every `N` and `T = L^k N`, a window
`sc K' = L^k N` with `sc ≥ M₀ L^k`, every charge `q`, every real `c_θ`, `α_χ`, `C` as above and
every complex `𝒞` as above: on every Hölder pair with `(max(d, 1)/L^k)^α < 1` the rows of
`δ_{α,B} H_k(B)` and of `δ_{α,-B} H̄_k(B)` have absolute sums at most `𝒮`. This is the premise
`hshort` of `sum_norm_evalMatrix_chamberPairQuotient_twist_seam_insertion_le_of_short` at
`𝒳 = C + 𝒞`. The barred rows: `H̄_k` at `B` is the field map of the Hermitian Clifford family
`-γᵀ` at `-B = (-c_θ - C + A_{-χ}) + (-𝒞)` (`barMeanFieldC_eq_meanFieldC`), again of this form.
The constants are chosen before `L`, `k`, `N`, the mass, the window, the charge and the fields. -/
theorem exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_add_le {ρ : ℝ} (hρ : 0 < ρ)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ M₀ : ℝ, ∃ cδ : ℝ, 0 < cδ ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N : ℕ) [NeZero N] {T : ℕ}
      [NeZero T] (hT : T = L ^ k * N), ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
      ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
      ∀ (q : ℝ) (cθ : Fin 3 → ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
        (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ),
      (∀ l, Rt l = cθ l.dir + C l +
        CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l)) →
      ∀ (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) (δ : ℝ), 0 ≤ δ →
      δ * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      (∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) →
      ∀ (𝒞 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (M : ℝ), (∀ l, ‖𝒞 l‖ ≤ M) →
      |q| * M * ((L ^ k : ℕ) : ℝ) ≤ cδ →
      ∀ x : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α →
        ∑ j, ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ) + 𝒞 l) *
          meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ) + 𝒞 l)
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ) + 𝒞 l)) x j‖ ≤ 𝒮 ∧
        ∑ j, ‖(chamberPairQuotient L k sc q α (-(fun l ↦ (Rt l : ℂ) + 𝒞 l)) *
          barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ) + 𝒞 l)
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ) + 𝒞 l)) x j‖ ≤ 𝒮 := by
  have hcl : ∀ μ ν, chamberGamma μ * chamberGamma ν + chamberGamma ν * chamberGamma μ =
      if μ = ν then 2 else 0 := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hγ' : ∀ ν, (-(chamberGamma ν)ᵀ).IsHermitian := fun ν ↦
    (isHermitian_chamberGamma ν).transpose.neg
  have hcl' : ∀ μ ν, -(chamberGamma μ)ᵀ * -(chamberGamma ν)ᵀ +
      -(chamberGamma ν)ᵀ * -(chamberGamma μ)ᵀ = if μ = ν then 2 else 0 := fun μ ν ↦ by
    rw [neg_mul_neg, neg_mul_neg, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.transpose_add, add_comm, hcl μ ν]
    split_ifs <;> simp
  obtain ⟨𝒮₁, h𝒮₁, M₁, c₁, hc₁, H₁⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le isHermitian_chamberGamma hcl hρ
      hα0 hα1
  obtain ⟨𝒮₂, -, M₂, c₂, hc₂, H₂⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le hγ' hcl' hρ hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), max M₁ M₂, min c₁ c₂, lt_min hc₁ hc₂,
    fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ
      hδ hδℓ hC 𝒞 M h𝒞 h𝔦 x hx ↦ ?_⟩
  subst hT
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk' : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hK : 3 < K' := by
    by_contra hK
    have h1 : sc * K' ≤ sc * 3 := Nat.mul_le_mul le_rfl (not_lt.1 hK)
    omega
  have hshort : ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k := by
    by_contra h
    exact hx (one_le_rpow_max_div_of_lt (by exact_mod_cast hLk)
      (by exact_mod_cast not_le.1 h) hα0)
  have hM₁ : M₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hLk').trans hM
  have hM₂ : M₂ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hLk').trans hM
  obtain ⟨f, hf⟩ := exists_abs_mul_stepTwist_sub_gradient_le hNK hK q cθ αχ C Rt hRt g hC
  have hRt' : ∀ l, -Rt l = -cθ l.dir + -C l +
      CubicalCochain.seam (n := fun _ ↦ L ^ k * N) (-αχ) (LatticeLink.equivCubicalCell l) :=
    fun l ↦ by
      rw [hRt l, map_neg, Pi.neg_apply]
      ring
  have hC' : ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
      |q * -C ⟨x, ν⟩ - (-g j (x + Pi.single ν 1) - -g j x)| ≤ δ := fun j x ν hx ↦ by
    rw [show q * -C ⟨x, ν⟩ - (-g j (x + Pi.single ν 1) - -g j x) =
      -(q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)) by ring, abs_neg]
    exact hC j x ν hx
  obtain ⟨f', hf'⟩ := exists_abs_mul_stepTwist_sub_gradient_le hNK hK q (fun ν ↦ -cθ ν) (-αχ)
    (fun l ↦ -C l) (fun l ↦ -Rt l) hRt' (fun j x ↦ -g j x) hC'
  simp only [siteCast_rfl]
  refine ⟨(H₁ L hL hL1 k hk N μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM₁ q Rt f δ hδ
    (hδℓ.trans (min_le_left _ _)) hf 𝒞 M h𝒞 (h𝔦.trans (min_le_left _ _)) x hshort).trans
      (le_max_left _ _), ?_⟩
  have h := H₂ L hL hL1 k hk N μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM₂ q (fun l ↦ -Rt l) f' δ
    hδ (hδℓ.trans (min_le_right _ _)) hf' (-𝒞) M
    (fun l ↦ by rw [Pi.neg_apply, norm_neg]; exact h𝒞 l) (h𝔦.trans (min_le_right _ _)) x hshort
  have hneg : (fun l ↦ ((-Rt l : ℝ) : ℂ) + (-𝒞) l) = -(fun l ↦ (Rt l : ℂ) + 𝒞 l) :=
    funext fun l ↦ by simp only [Pi.neg_apply, Complex.ofReal_neg, neg_add]
  rw [hneg, linkPhaseC_neg, chamberSitePhase_neg] at h
  rw [barMeanFieldC_eq_meanFieldC _ _ _ _ _ _ _ _ _ _ sum_smul_bondDirection_standard]
  exact h.trans (le_max_right _ _)

end AbelianGauge

/-- info:
'AbelianGauge.exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le_and_inv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_sum_norm_chamberPairQuotient_meanFieldC_window_add_le_and_inv
