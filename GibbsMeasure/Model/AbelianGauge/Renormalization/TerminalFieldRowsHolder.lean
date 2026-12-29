/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsBar
public import GibbsMeasure.Model.AbelianGauge.Renormalization.MeanFieldRows
public import GibbsMeasure.Model.LatticeGauge.AbsoluteContinuity

/-!
# The short Hölder rows at the step data

QED3.tex 31a47c5 eq:interacting-terminal-input (l.17394–17413), the entry
`δ_{α,A} H_*` (short) of l.17397 on the pairs with `d_X < 1` (l.17413–17414), at a real connection
of the step data `B_t = c_θ + C + A_χ` (the constant connection of eq:terminal-common-gauge
l.14871–14875, a real field `C` near a gradient on every cube neighbourhood, the seam `A_χ`,
l.6428–6431), for the field map `H_k` and the barred map `H̄_k` (l.17431–17434). With them the
field rows of both substitutions (eq:interacting-global-field-rows l.17424–17431) hold at the step
data with no premise left.

WEAKER than the print, first: the Hölder exponent `α ∈ [0, 1)` is fixed before the constants; the
constants are existential (not `304 e b a'`, not the calibrated `C^F`, l.17382–17386); the
carrier's window for l.17306–17307; `C` real and close to a gradient on every cube neighbourhood
(the print: the domain `𝒲`, l.17416–17418); the constant `4 𝒮` for `C^F` in the field rows.

* `AbelianGauge.mem_cubeSites_cubeNeighbours_of_mem_pathLinks`: the coordinate-order paths of a
  pair of sites of one cube neighbourhood at sup distance at most `ℓ` stay in it.
* `AbelianGauge.norm_pairTransport_mul_circleExp_sub_one_le_of_cubeNeighbours`: the pair phase of a
  real field near a gradient on a cube neighbourhood, in Hölder form.
* `AbelianGauge.exists_abs_mul_stepTwist_sub_gradient_le`: the step data is near a gradient on
  every cube neighbourhood (the constant and the seam are gradients of cumulative sums).
* `AbelianGauge.exists_sum_norm_chamberPairQuotient_meanFieldC_window_le`: the short Hölder rows of
  the field map of any Hermitian Clifford family at a real connection near a gradient.
* `AbelianGauge.exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_le`: the short Hölder rows
  of `H_k` and `H̄_k` at the step data.
* `AbelianGauge.exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le`: the field rows of
  both substitutions at the step data, no premise.

## References

* QED3.tex 31a47c5: l.6428–6431, l.14871–14875, l.17382–17434.
* FBM1: *Chamber fermion locality and local integration*, Propositions 4.1 and 4.3.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

namespace AbelianGauge

/-- **The paths of a short pair of one cube neighbourhood stay in it**: on the torus `(ℤ/n)^ι` cut
into cubes of odd side `s`, `s K = n`, `3 s + ℓ ≤ n`, if two sites `c`, `c'` lie over the
neighbouring cubes of `k` and are at sup distance at most `ℓ`, then every link of every
coordinate-order path from `c` with the offset `torusOffset c c'` is based at a site over the same
neighbouring cubes. -/
theorem mem_cubeSites_cubeNeighbours_of_mem_pathLinks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n s K ℓ : ℕ} [NeZero n] (hn : s * K = n) (hs : Odd s) (hsℓ : 3 * s + ℓ ≤ n)
    {k : ι → ZMod K} {c c' : ι → ZMod n} (hc : c ∈ cubeSites s K (cubeNeighbours k))
    (hc' : c' ∈ cubeSites s K (cubeNeighbours k)) (hd : ZMod.torusSupDist c c' ≤ ℓ)
    {w : List (ι × Bool)} (hw : w ∈ contourFamily (torusOffset c c'))
    {l : LatticeLink (ι → ZMod n) ι} (hl : l ∈ pathLinks (Pi.single · 1) c w) :
    l.site ∈ cubeSites s K (cubeNeighbours k) := by
  obtain ⟨t, ht, -, hsite⟩ := exists_eq_of_mem_pathLinks_of_mem_contourFamily hw hl
  obtain ⟨a, ha⟩ := hs
  refine mem_cubeSites_cubeNeighbours_of_circleDist_lt hn fun μ ↦ ?_
  have h1 := circleDist_sub_le_of_mem_cubeSites_cubeNeighbours hn hc μ
  have h2 := circleDist_sub_le_of_mem_cubeSites_cubeNeighbours hn hc' μ
  set z : ZMod n := cubeCorner s n (k μ) + ((s / 2 : ℕ) : ZMod n) with hz
  have hm : (torusOffset c c' μ).natAbs ≤ ℓ := by
    have h := ZMod.natAbs_valMinAbs_le_torusSupDist c' c μ
    rw [ZMod.torusSupDist_comm] at h
    exact h.trans hd
  have hsμ : l.site μ = c μ + ((t μ : ℤ) : ZMod n) := by
    rw [hsite]
    simp [Finset.sum_apply, Pi.single_apply]
  have hmod : ((((c' μ - z).valMinAbs - (c μ - z).valMinAbs - torusOffset c c' μ : ℤ)) :
      ZMod n) = 0 := by
    simp only [torusOffset, Int.cast_sub, ZMod.coe_valMinAbs]
    ring
  simp only [circleDist] at h1 h2 ⊢
  have hzero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hmod) (by omega)
  have hpt : l.site μ - z = (((c μ - z).valMinAbs + t μ : ℤ) : ZMod n) := by
    rw [hsμ]
    push_cast [ZMod.coe_valMinAbs]
    ring
  have h3 := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hpt.symm
  have htμ := ht μ
  omega

/-- **The pair phase of a real field near a gradient on a cube neighbourhood, in Hölder form**
(QED3.tex 31a47c5 l.7130–7134 with the transport of l.17401–17404): on the torus `(ℤ/n)^ι` cut
into cubes of odd side `s`, `s K = n`, `3 s + ℓ ≤ n`, `ℓ ≥ 1`, if `q B` is within `δ` of the
gradient of `f` on the links based over the neighbouring cubes of `k` and
`card ι · ℓ δ ≤ 1`, then for two sites `c`, `c'` over those cubes at sup distance `d ≤ ℓ` the
gauged transport `U_B(c, c') e^{i f(c)} e^{-i f(c')}` is within
`2 card ι · ℓ δ · (max(d, 1)/ℓ)^α` of one, for every `α ≤ 1`
(`mem_cubeSites_cubeNeighbours_of_mem_pathLinks`,
`AbelianGauge.Extraction.norm_pairTransport_mul_circleExp_sub_one_le`). -/
theorem norm_pairTransport_mul_circleExp_sub_one_le_of_cubeNeighbours {ι : Type*} [Fintype ι]
    [DecidableEq ι] {n s K ℓ : ℕ} [NeZero n] (hn : s * K = n) (hs : Odd s)
    (hsℓ : 3 * s + ℓ ≤ n) (hℓ : 1 ≤ ℓ) {k : ι → ZMod K} (q : ℝ)
    (B : LatticeLink (ι → ZMod n) ι → ℝ) (f : (ι → ZMod n) → ℝ) {δ α : ℝ} (hδ : 0 ≤ δ)
    (hB : ∀ x ν, x ∈ cubeSites s K (cubeNeighbours k) →
      |q * B ⟨x, ν⟩ - (f (x + Pi.single ν 1) - f x)| ≤ δ)
    (hsmall : (Fintype.card ι : ℝ) * ((ℓ : ℝ) * δ) ≤ 1) (hα : α ≤ 1) {c c' : ι → ZMod n}
    (hc : c ∈ cubeSites s K (cubeNeighbours k)) (hc' : c' ∈ cubeSites s K (cubeNeighbours k))
    (hd : ZMod.torusSupDist c c' ≤ ℓ) :
    ‖pairTransport q (fun l ↦ (B l : ℂ)) c c' * (Circle.exp (f c) : ℂ) *
        starRingEnd ℂ (Circle.exp (f c')) - 1‖ ≤
      2 * Fintype.card ι * ((ℓ : ℝ) * δ) *
        (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α := by
  have e : pairTransport 1 (((q : ℝ) : ℂ) • fun l ↦ (B l : ℂ)) c c' =
      pairTransport q (fun l ↦ (B l : ℂ)) c c' := by
    simp only [pairTransport, map_smul, smul_eq_mul]
    congr 1
    push_cast
    ring
  rw [← e]
  have hd' : (ZMod.torusSupDist c c' : ℝ) ≤ ℓ := by exact_mod_cast hd
  have hℓ' : (1 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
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
  have hsm : |(1 : ℝ)| * (Fintype.card ι * (ZMod.torusSupDist c c' : ℝ)) * δ ≤ 1 := by
    rw [abs_one, one_mul]
    calc (Fintype.card ι : ℝ) * (ZMod.torusSupDist c c' : ℝ) * δ =
          Fintype.card ι * ((ZMod.torusSupDist c c' : ℝ) * δ) := by ring
      _ ≤ Fintype.card ι * ((ℓ : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd' hδ) hcard
      _ ≤ 1 := hsmall
  have hpath : ∀ w ∈ contourFamily (torusOffset c c'), ∀ l ∈ pathLinks (Pi.single · 1) c w,
      ‖((((q : ℝ) : ℂ) • fun l ↦ (B l : ℂ)) l) -
        (gradient (Pi.single · (1 : ZMod n)) f l : ℂ)‖ ≤ δ := by
    intro w hw l hl
    have hsite := mem_cubeSites_cubeNeighbours_of_mem_pathLinks hn hs hsℓ hc hc' hd hw hl
    have h := hB l.site l.dir hsite
    have hg : ((gradient (Pi.single · (1 : ZMod n)) f l : ℝ) : ℂ) =
        ((f (l.site + Pi.single l.dir 1) - f l.site : ℝ) : ℂ) := rfl
    have e2 : ((((q : ℝ) : ℂ) • fun l ↦ (B l : ℂ)) l) -
        (gradient (Pi.single · (1 : ZMod n)) f l : ℂ) =
          ((q * B l - (f (l.site + Pi.single l.dir 1) - f l.site) : ℝ) : ℂ) := by
      rw [hg]
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [e2, Complex.norm_real, Real.norm_eq_abs]
    exact h
  have h := norm_pairTransport_mul_circleExp_sub_one_le 1 f hδ hpath hlen hsm
  simp only [one_mul, abs_one] at h
  refine h.trans ?_
  have hℓ0 : (ℓ : ℝ) ≠ 0 := (zero_lt_one.trans_le hℓ').ne'
  calc 2 * ((Fintype.card ι : ℝ) * (ZMod.torusSupDist c c' : ℝ) * δ)
      = 2 * Fintype.card ι * ((ℓ : ℝ) * δ) * ((ZMod.torusSupDist c c' : ℝ) / ℓ) := by
        field_simp
    _ ≤ 2 * Fintype.card ι * ((ℓ : ℝ) * δ) * (max (ZMod.torusSupDist c c' : ℝ) 1 / ℓ) ^ α :=
        mul_le_mul_of_nonneg_left (div_le_rpow_max_div hℓ' hd' hα)
          (mul_nonneg (mul_nonneg (by norm_num) hcard) (mul_nonneg (Nat.cast_nonneg _) hδ))

/-- **The step data is near a gradient on every cube neighbourhood** (QED3.tex 31a47c5
l.14871–14875, the seam l.6428–6431, the domain l.7213–7224): for the cubes of side `sc` of the
torus `(ℤ/T)³`, `sc K' = T`, `K' ≥ 4`, at `R_t(l) = c_θ(dir l) + C(l) + seam α_χ (l)` with `q C`
within `δ` of the gradient of `g_j` on the links based over the neighbouring cubes of `j`, there are
real `f_j` with `q R_t` within `δ` of the gradient of `f_j` there: `f_j = g_j + q Φ_j`, `Φ_j` the
cumulative sums of the constant and the seam from the corner of the first cube of the neighbourhood
(`sum_sum_range_val_sub_add_single_sub`, `add_one_ne_cut_of_mem_cubeSites_cubeNeighbours`). -/
theorem exists_abs_mul_stepTwist_sub_gradient_le {T sc K' : ℕ} [NeZero T] [NeZero K']
    (hNK : sc * K' = T) (hK : 3 < K') (q : ℝ) (cθ : Fin 3 → ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (C Rt : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (hRt : ∀ l, Rt l = cθ l.dir + C l +
      CubicalCochain.seam (n := fun _ ↦ T) αχ (LatticeLink.equivCubicalCell l))
    (g : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ) {δ : ℝ}
    (hC : ∀ j x ν, x ∈ cubeSites sc K' (cubeNeighbours j) →
      |q * C ⟨x, ν⟩ - (g j (x + Pi.single ν 1) - g j x)| ≤ δ) :
    ∃ f : (Fin 3 → ZMod K') → (Fin 3 → ZMod T) → ℝ, ∀ j x ν,
      x ∈ cubeSites sc K' (cubeNeighbours j) →
        |q * Rt ⟨x, ν⟩ - (f j (x + Pi.single ν 1) - f j x)| ≤ δ := by
  obtain ⟨cut, hcut⟩ : ∃ cut : (Fin 3 → ZMod K') → Fin 3 → ZMod T,
      cut = fun j μ' ↦ ((sc * (j μ' - 1).val : ℕ) : ZMod T) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : Fin 3 → ZMod T → ℝ, P = fun μ' y ↦
      cθ μ' + if y = -1 then αχ (Set.powersetCard.ofCard (Finset.card_singleton μ')) else 0 :=
    ⟨_, rfl⟩
  refine ⟨fun j x ↦ g j x + q * ∑ μ', ∑ t ∈ Finset.range (x μ' - cut j μ').val,
    P μ' (cut j μ' + t), fun j x ν hx ↦ ?_⟩
  have hcx : x ν + 1 ≠ cut j ν := by
    rw [hcut]
    exact add_one_ne_cut_of_mem_cubeSites_cubeNeighbours hNK hK hx ν
  have hpot := sum_sum_range_val_sub_add_single_sub P (cut j) x ν hcx
  have hR : Rt ⟨x, ν⟩ = P ν (x ν) + C ⟨x, ν⟩ := by
    rw [hRt, seam_equivCubicalCell_mk, hP]
    dsimp only
    ring
  rw [hR]
  exact (congrArg abs (by linear_combination (-q) * hpot)).trans_le (hC j x ν hx)

/-- **The short Hölder rows of the field map at a real connection near a gradient** (QED3.tex
31a47c5 eq:interacting-terminal-input, the entry `δ_{α,A} H_*` (short) of l.17397 on the pairs
with `d_X < 1`, l.17413–17414; FBM1 Propositions 4.1 and 4.3). WEAKER than the print, first: the
Hölder exponent `0 ≤ α < 1` is fixed before the constants; `𝒮`, `M₀`, `c_δ` existential (not
`304 e b a'`, not the calibrated `C^F`, l.17382–17386); the carrier's window for l.17306–17307;
the closeness to a gradient on the cube neighbourhoods (the print: the domain `𝒲`,
l.17416–17418). For a Hermitian Clifford family `γ` of the doubled spins, the standard weights and
`ρ > 0`: for odd `L > 1`, `k ≥ 1`, every `N`, mass `0 ≤ μ ≤ 1`, a window `sc K' = L^k N` with
`sc ≥ M₀ L^k`, every charge `q` and every real field `R` on the links of `(ℤ/L^k N)³` such that
on the neighbouring cubes of every cube `j` the field `q R` is within `δ ≤ c_δ L^{-k}` of the
gradient of a real `f_j`: on every Hölder pair at sup distance at most `L^k`, the row of
`δ_{α,R} H_k(R) = chamberPairQuotient(R) · H_k(e^{iqR}, e^{iqτ_k R})` has absolute sum at most
`𝒮`. The constants are chosen before `L`, `k`, `N`, the mass, the window, the charge and the
field. Proof: `AffineSignedPerm.exists_sum_norm_meanFieldC_le` at block ratio one (the unit
blocks of side `L^k`), the reference `e^{iqR}` itself (`v₁ = v₂ = 0`), the gauges `e^{i f_j}`
(`3δ`), and the pair phases of `norm_pairTransport_mul_circleExp_sub_one_le_of_cubeNeighbours`
(`θ = 6 L^k δ`). -/
theorem exists_sum_norm_chamberPairQuotient_meanFieldC_window_le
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
      ∀ x : HolderPair (L ^ k * N) sc × (Fin 2 ⊕ Fin 2),
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k →
        ∑ j, ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ)) *
          meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N)) γ ![6, 6 * √2, 6 * √2, 6] ρ
            (torusBlockIndex (L ^ k) N) ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
            (linkPhaseC q fun l ↦ (Rt l : ℂ)) (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))
            x j‖ ≤ 𝒮 := by
  obtain ⟨_ϑ, _hϑ, C, hC, CV, hCV, CC, _hCC, H⟩ := exists_sum_norm_meanFieldC_le γ
    ![6, 6 * √2, 6 * √2, 6] ρ hγ hγγ sum_smul_bondDirection_standard hρ standardWeights_pos 1
    (bmax := 1) (κ := 1 / 2) zero_le_one (by norm_num) hα0 hα1
  refine ⟨max 1 (32 * (2 + 2 * (6 * (1 / (6 * (CV * C + 1)))) + 3 * Real.pi) * C),
    le_max_left _ _, 2 ^ (2 + 3) * CC * C, 1 / (6 * (CV * C + 1)),
    div_pos one_pos (by linarith [mul_nonneg hCV hC]),
    fun L _ hL hL1 k hk N _ μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q Rt f δ hδ hδℓ hf x hx ↦
      ?_⟩
  have hLk : 0 < L ^ k := pow_pos (NeZero.pos L) k
  have hLk' : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast hLk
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
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k := by linarith
  have hsc : Odd sc := by
    have e : sc = L ^ k * (sc / L ^ k) := (Nat.mul_div_cancel' hdvd).symm
    rw [e]
    exact hL.pow.mul hodd
  have hCVC : 0 ≤ CV * C := mul_nonneg hCV hC
  have hcδ : 0 < 6 * (CV * C + 1) := by linarith
  have hLk0 : ((L ^ k : ℕ) : ℝ) ≠ 0 := hLk'.ne'
  have hδL : ((L ^ k : ℕ) : ℝ) * δ ≤ 1 / (6 * (CV * C + 1)) := by
    rw [mul_comm]
    exact hδℓ
  have hx0 : 0 ≤ ((L ^ k : ℕ) : ℝ) * δ := mul_nonneg hLk'.le hδ
  have hδL6 : 6 * (((L ^ k : ℕ) : ℝ) * δ) ≤ 1 := by
    have h6 : 6 * (1 / (6 * (CV * C + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one hcδ]
      linarith
    linarith
  have hsmall : CV * (3 * δ) * (C * ((L ^ k : ℕ) : ℝ)) ≤ 1 / 2 := by
    have h2 : CV * C * (((L ^ k : ℕ) : ℝ) * δ) ≤ CV * C * (1 / (6 * (CV * C + 1))) :=
      mul_le_mul_of_nonneg_left hδL hCVC
    have h3 : CV * C * (1 / (6 * (CV * C + 1))) ≤ 1 / 6 := by
      rw [mul_one_div, div_le_iff₀ hcδ]
      linarith
    calc CV * (3 * δ) * (C * ((L ^ k : ℕ) : ℝ)) =
          3 * (CV * C * (((L ^ k : ℕ) : ℝ) * δ)) := by ring
      _ ≤ 1 / 2 := by linarith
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
  have hz' : linkPhaseC q (fun l ↦ (Rt l : ℂ)) =
      fun b ↦ ((Circle.exp (q * Rt (LatticeLink.equivCubicalCell.symm b)) : Circle) : ℂ) :=
    funext hzb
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
  have hψ : chamberSitePhase L k q (fun l ↦ (Rt l : ℂ)) =
      fun y ↦ Circle.toUnits (Circle.exp (q * r y)) := funext hψn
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
  have hP : blockLiftUnits (s := Fin 2 ⊕ Fin 2)
      (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N v.1)
      (fun v ↦ chamberSitePhase L k q (fun l ↦ (Rt l : ℂ)) v.1) *
      blockAverageUnits
        (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N v.1)
        (fun v ↦ chamberSitePhase L k q (fun l ↦ (Rt l : ℂ)) v.1) =
      blockMean
        (fun v : (Fin 3 → ZMod (L ^ k * N)) × SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) N v.1)
        (fun v ↦ Circle.exp (q * r v.1)) := by
    rw [blockLiftUnits_mul_blockAverageUnits, hψ]
    rfl
  have hψ1 : ∀ y, ‖(((chamberSitePhase L k q (fun l ↦ (Rt l : ℂ)) y)⁻¹ : ℂˣ) : ℂ)‖ ≤ 1 :=
    fun y ↦ le_of_eq (by
      rw [Units.val_inv_eq_inv_val, norm_inv,
        norm_chamberSitePhase_of_im_eq_zero L k q (fun l ↦ Complex.ofReal_im _) y, inv_one])
  have hβ : IsTorusBlocks (1 * L ^ k) (torusBlockIndex (ι := Fin 3) (L ^ k) N) := by
    rw [one_mul]
    exact isTorusBlocks_torusBlockIndex (L ^ k) N
  have hM' : (2 : ℝ) ^ (2 + 3) * CC * (C * ((L ^ k : ℕ) : ℝ)) ≤ (sc : ℝ) := by
    calc (2 : ℝ) ^ (2 + 3) * CC * (C * ((L ^ k : ℕ) : ℝ)) =
          2 ^ (2 + 3) * CC * C * ((L ^ k : ℕ) : ℝ) := by ring
      _ ≤ (sc : ℝ) := hM
  obtain ⟨θ', hθ'⟩ : ∃ θ' : ℝ≥0, (θ' : ℝ) = 6 * (((L ^ k : ℕ) : ℝ) * δ) :=
    ⟨⟨6 * (((L ^ k : ℕ) : ℝ) * δ), mul_nonneg (by norm_num) hx0⟩, rfl⟩
  have hsm3 : (Fintype.card (Fin 3) : ℝ) * (((L ^ k : ℕ) : ℝ) * δ) ≤ 1 := by
    rw [show ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 by simp]
    linarith
  obtain ⟨-, -, hHQ⟩ := H (B := Fin 3 → ZMod N) (B₁ := Fin 3 → ZMod N) (L ^ k * N)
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
    (fun y ↦ pairTransport q (fun l ↦ (Rt l : ℂ)) y.1.1.1.1 y.1.1.2.1)
    θ'
    (fun j y h1 h2 ↦ by
      have h := norm_pairTransport_mul_circleExp_sub_one_le_of_cubeNeighbours hNK hsc hN3
        (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))) q Rt (f j) hδ (hf j) hsm3
        hα1.le h1 h2 y.2
      refine h.trans_eq ?_
      rw [hθ', show ((Fintype.card (Fin 3) : ℕ) : ℝ) = 3 by simp]
      ring)
    (linkPhaseC q fun l ↦ (Rt l : ℂ)) (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)) 0 0 1
    (le_of_eq (by rw [hz', chamberDiracC_coe, sub_self, weightedRowNorm_zero, NNReal.coe_zero]))
    (le_of_eq (by rw [hP, sub_self, weightedRowNorm_zero, NNReal.coe_zero])) (by norm_num)
    zero_le_one hψ1
  have h := hHQ (⟨x.1, hx⟩, x.2)
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [chamberPairQuotient, Matrix.holderQuotient_mul_apply]
  · rw [hθ']
    have e : ((L ^ k : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff (L : ℝ) k * 1 *
        (2 * (16 * (2 + 2 * (6 * (((L ^ k : ℕ) : ℝ) * δ)) + 3 * Real.pi) *
          (C * ((L ^ k : ℕ) : ℝ)))) =
        blockPenaltyCoeff (L : ℝ) k * (32 * (2 + 2 * (6 * (((L ^ k : ℕ) : ℝ) * δ)) +
          3 * Real.pi) * C) := by
      field_simp
      ring
    refine (le_of_eq e).trans ?_
    calc blockPenaltyCoeff (L : ℝ) k * (32 * (2 + 2 * (6 * (((L ^ k : ℕ) : ℝ) * δ)) +
          3 * Real.pi) * C)
        ≤ 1 * (32 * (2 + 2 * (6 * (1 / (6 * (CV * C + 1)))) + 3 * Real.pi) * C) :=
          mul_le_mul hb1 (mul_le_mul_of_nonneg_right (by linarith [hδL]) hC)
            (mul_nonneg (by linarith [hx0, Real.pi_pos]) hC) zero_le_one
      _ ≤ _ := by
          rw [one_mul]
          exact le_max_right _ _

/-- **The short Hölder rows of `H_k` and `H̄_k` at the step data** (QED3.tex 31a47c5
eq:interacting-terminal-input, the entry `δ_{α,A} H_*` (short) of l.17397 on the pairs with
`d_X^α < 1`, l.17413–17414; the barred map l.17431–17434; at `B_t = c_θ + C + A_χ`,
l.14871–14875; the seam l.6428–6431). WEAKER than the print, first: the Hölder exponent
`0 ≤ α < 1` is fixed before the constants; `𝒮`, `M₀`, `c_δ` existential (not `304 e b a'`, not
the calibrated `C^F`, l.17382–17386); the carrier's window for l.17306–17307; `C` real and within
`δ ≤ c_δ L^{-k}` of a gradient `d g_j` on the cube neighbourhood of every cube `j` (the print: the
domain `𝒲`, l.17416–17418). At `ρ > 0`, for odd `L > 1`, `k ≥ 1`, every `N` and `T = L^k N`, mass
`0 ≤ μ ≤ 1`, a window `sc K' = L^k N` with `sc ≥ M₀ L^k`, every charge `q`, every real `c_θ`,
`α_χ` and every real `C` as above, at `R_t(l) = c_θ(dir l) + C(l) + seam α_χ (l)`: on every
Hölder pair with `(max(d, 1)/L^k)^α < 1` the rows of `δ_{α,R_t} H_k(R_t)` and of
`δ_{α,-R_t} H̄_k(R_t)` have absolute sums at most `𝒮`. This is the premise `hshort` of
`exists_sum_norm_evalMatrix_chamberPairQuotient_stepTwist_le`. The barred rows: `H̄_k` at `R_t` is
the field map of the Hermitian Clifford family `-γᵀ` at `-R_t = -c_θ - C + A_{-χ}`
(`barMeanFieldC_eq_meanFieldC`), again step data. The constants are chosen before `L`, `k`, `N`,
the mass, the window, the charge and the connection. -/
theorem exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_le {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
      ∀ x : HolderPair T sc × (Fin 2 ⊕ Fin 2),
        ¬ 1 ≤ (max (ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α →
        ∑ j, ‖(chamberPairQuotient L k sc q α (fun l ↦ (Rt l : ℂ)) *
          meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))) x j‖ ≤ 𝒮 ∧
        ∑ j, ‖(chamberPairQuotient L k sc q α (-(fun l ↦ (Rt l : ℂ))) *
          barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
            (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
            (chamberSitePhase L k q fun l ↦ (Rt l : ℂ))) x j‖ ≤ 𝒮 := by
  have hcl : ∀ μ ν, chamberGamma μ * chamberGamma ν + chamberGamma ν * chamberGamma μ =
      if μ = ν then 2 else 0 := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hγ' : ∀ ν, (-(chamberGamma ν)ᵀ).IsHermitian := fun ν ↦
    (isHermitian_chamberGamma ν).transpose.neg
  have hcl' : ∀ μ ν, -(chamberGamma μ)ᵀ * -(chamberGamma ν)ᵀ +
      -(chamberGamma ν)ᵀ * -(chamberGamma μ)ᵀ = if μ = ν then 2 else 0 := fun μ ν ↦ by
    rw [neg_mul_neg, neg_mul_neg, ← Matrix.transpose_mul, ← Matrix.transpose_mul,
      ← Matrix.transpose_add, add_comm, hcl μ ν]
    split_ifs <;> simp
  obtain ⟨𝒮₁, h𝒮₁, M₁, c₁, hc₁, H₁⟩ := exists_sum_norm_chamberPairQuotient_meanFieldC_window_le
    isHermitian_chamberGamma hcl hρ hα0 hα1
  obtain ⟨𝒮₂, -, M₂, c₂, hc₂, H₂⟩ := exists_sum_norm_chamberPairQuotient_meanFieldC_window_le
    hγ' hcl' hρ hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), max M₁ M₂, min c₁ c₂, lt_min hc₁ hc₂,
    fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ
      hδ hδℓ hC x hx ↦ ?_⟩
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
    (hδℓ.trans (min_le_left _ _)) hf x hshort).trans (le_max_left _ _), ?_⟩
  have h := H₂ L hL hL1 k hk N μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM₂ q (fun l ↦ -Rt l) f' δ
    hδ (hδℓ.trans (min_le_right _ _)) hf' x hshort
  have hneg : (fun l ↦ ((-Rt l : ℝ) : ℂ)) = -(fun l ↦ (Rt l : ℂ)) := funext fun l ↦ by simp
  rw [hneg, linkPhaseC_neg, chamberSitePhase_neg] at h
  rw [barMeanFieldC_eq_meanFieldC _ _ _ _ _ _ _ _ _ _ sum_smul_bondDirection_standard]
  exact h.trans (le_max_right _ _)

/-- **The field rows of both substitutions at the step data, no premise** (QED3.tex 31a47c5
eq:interacting-global-field-rows l.17424–17431, at `B_t = c_θ + C + A_χ`, l.14871–14875; from the
entries of eq:interacting-terminal-input l.17394–17413). WEAKER than the print, first: the Hölder
exponent `0 ≤ α < 1` is fixed before the constants; `𝒮`, `M₀`, `c_δ` existential (not the
calibrated `C^F`, l.17382–17386); the carrier's window for l.17306–17307; `C` real and within
`δ ≤ c_δ L^{-k}` of a gradient on every cube neighbourhood (the print: the domain `𝒲`,
l.17416–17418); the constant `4 𝒮` for `C^F`. At the data of
`exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_le` the column sums of both
substitution matrices at `R_t` are at most `4 𝒮`: the premises `hH`, `hHb` of the step-data
reductions at `C₀ ≥ 4 𝒮`. Discharged: the rows of `H_k` and `H̄_k`
(`exists_sum_norm_barMeanFieldC_stepTwist_le`), the short Hölder rows
(`exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_le`), the long pairs and the column
form (`sum_norm_evalMatrix_chamberPairQuotient_le_of_short` at `θ₁ = 0`). The constants are chosen
before `L`. -/
theorem exists_sum_norm_evalMatrix_chamberPairQuotient_stepData_le {ρ : ℝ} (hρ : 0 < ρ) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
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
      (∀ j, ∑ i, ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))
        (chamberPairQuotient L k sc q α fun l ↦ (Rt l : ℂ)) i j‖ ≤ 4 * 𝒮) ∧
      (∀ j, ∑ i, ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q fun l ↦ (Rt l : ℂ))
        (chamberSitePhase L k q fun l ↦ (Rt l : ℂ)))
        (chamberPairQuotient L k sc q α (-(fun l ↦ (Rt l : ℂ)))) i j‖ ≤ 4 * 𝒮) := by
  obtain ⟨_ϑ, _hϑ, 𝒮₁, h𝒮₁, M₁, c₁, hc₁, H₁⟩ := exists_sum_norm_barMeanFieldC_stepTwist_le hρ
  obtain ⟨𝒮₂, -, M₂, c₂, hc₂, H₂⟩ :=
    exists_sum_norm_chamberPairQuotient_meanFieldC_stepTwist_le hρ hα0 hα1
  refine ⟨max 𝒮₁ 𝒮₂, h𝒮₁.trans (le_max_left _ _), max M₁ M₂, min c₁ c₂, lt_min hc₁ hc₂,
    fun L _ hL hL1 k hk N _ T _ hT μ hμ hμ1 sc K' _ hNK hdvd hodd hN3 h4 hM q cθ αχ C Rt hRt g δ
      hδ hδℓ hC ↦ ?_⟩
  have hLk' : (0 : ℝ) ≤ ((L ^ k : ℕ) : ℝ) := Nat.cast_nonneg _
  have hM₁ : M₁ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hLk').trans hM
  have hM₂ : M₂ * ((L ^ k : ℕ) : ℝ) ≤ sc :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hLk').trans hM
  obtain ⟨hH, hHb⟩ := H₁ L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM₁ q cθ αχ C Rt
    hRt g δ hδ (hδℓ.trans (min_le_left _ _)) hC
  have hS := H₂ L hL hL1 k hk N hT μ hμ hμ1 sc K' hNK hdvd hodd hN3 h4 hM₂ q cθ αχ C Rt hRt g δ
    hδ (hδℓ.trans (min_le_right _ _)) hC
  exact sum_norm_evalMatrix_chamberPairQuotient_le_of_short ρ μ L k N hT sc q α
    (fun l ↦ (Rt l : ℂ)) le_rfl (fun l ↦ by simp) (by simp)
    (fun a ↦ (hH a).trans (le_max_left _ _)) (fun a ↦ (hHb a).trans (le_max_left _ _))
    (fun x hx ↦ ⟨((hS x hx).1).trans (le_max_right _ _), ((hS x hx).2).trans (le_max_right _ _)⟩)

end AbelianGauge
