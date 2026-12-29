/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseModeReading
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityConstantMode
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberTunedMassUpper
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseWeighted
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerDensityNormalisation

/-!
# Step 8 of Proposition 6.2 at the tuned stop

QED3_supplement.tex 4c4750b, proof of Proposition 6.2, Step 8 (l.5312–5341): at the terminal
field `A' = A + c_θ` with `A` coclosed of mean zero, `|dA|_∞ ≤ r_1` and `θ` within `r_1` of `π`,
the reading `c(A')` of the coarse operator at the normalised constant mode `Ψ_u` under the native
law `𝖯^{A'} ∝ det B` is at least `c_⋆/2`, and `𝖤^{A'} ‖𝒟 Ψ_u‖² ≤ 2`. This file owns

* `AbelianGauge.norm_rpow_smul_towerConstantMode_le`: the entries of the normalised constant mode
  `ℓ^{-3/2} e^{-iθ·y/ℓ} u` have modulus at most `1` and square at most `ℓ^{-3}` (l.4455);
* `AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading`: Step 8 at
  the tuned stop, from Step 1 (ii) at the coclosed field
  (`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`), the display of Step 8
  (`sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le`), the mode
  `D_{k⋆}(Ω) Ψ_u = d_⋆ Ψ_u` (`coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode`)
  and `half_le_reading_and_le_two_of_mode`.

## References

* QED3_supplement.tex 4c4750b: l.4455, l.5132–5152, l.5292–5293, l.5312–5341.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **The normalised constant mode** (QED3_supplement.tex l.4455,
`Ψ_u(y) = ℓ_⋆^{-3/2} e^{-i e_⋆ Ω·y} u`, `|Ψ_u(y)|² = ℓ_⋆^{-3}` for a unit spinor): for
`∑ ‖u‖² = 1`, every entry of `N^{-3/2} e^{-iθ·y/N} u` has modulus at most `1` and square at most
`N^{-3}`. -/
theorem norm_rpow_smul_towerConstantMode_le (N : ℕ) [NeZero N] (θ : Fin 3 → ℝ) {s : Type*}
    [Fintype s] (u : s → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) (a : (Fin 3 → ZMod N) × s) :
    ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) a‖ ≤ 1 ∧
      ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) a‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 3 := by
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
  have hN : (0 : ℝ) < N := by linarith
  have hc : 0 ≤ (N : ℝ) ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos hN _).le
  have hc1 : (N : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
  have hu1 : ‖u a.2‖ ≤ 1 := by
    have h := Finset.single_le_sum (f := fun σ ↦ ‖u σ‖ ^ 2) (fun σ _ ↦ sq_nonneg _)
      (Finset.mem_univ a.2)
    rw [hu] at h
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  have he : ‖((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N θ u) a‖ =
      (N : ℝ) ^ (-(3 / 2 : ℝ)) * ‖u a.2‖ := by
    simp only [Pi.smul_apply, norm_smul, towerConstantMode, norm_mul, Circle.norm_coe, one_mul,
      Real.norm_of_nonneg hc]
  have hsq : ((N : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = ((N : ℝ)⁻¹) ^ 3 := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-(3 / 2 : ℝ))) 2, ← Real.rpow_mul hN.le, inv_pow,
      ← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_neg hN.le]
    norm_num
  rw [he]
  refine ⟨(mul_le_mul hc1 hu1 (norm_nonneg _) zero_le_one).trans_eq (one_mul 1), ?_⟩
  calc ((N : ℝ) ^ (-(3 / 2 : ℝ)) * ‖u a.2‖) ^ 2 ≤ ((N : ℝ) ^ (-(3 / 2 : ℝ)) * 1) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (mul_le_mul_of_nonneg_left hu1 hc) 2
    _ = ((N : ℝ)⁻¹) ^ 3 := by rw [mul_one, hsq]

/-- **Step 8 of Proposition 6.2 at the tuned stop** (QED3_supplement.tex 4c4750b l.5312–5341,
with Step 1 (ii), l.5139–5152 and l.5167–5171): with the constants and the frame of
`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`, for `0 ≤ r_1 ≤ 1`
(l.5293), every `θ` with `|θ_i - π| ≤ r_1` (the set `𝖭`, `θ ∈ [π - r_1, π]³`, l.5292), every
coclosed `A` of mean zero with `|dA|_∞ ≤ r_1` (`A ∈ V_t`, l.5140), every spinor `u` vanishing
on the second block of `s ⊕ s` (the vectors of the variance bound of Step 1 (ii) at the stop)
with `∑ ‖u‖² = 1`, the reading
`c(A') = 𝖤^{A'}[Re (Ψ_u, 𝒟 Ψ_u) - b_⋆⁻¹ ‖𝒟 Ψ_u‖²]` at `A' = A + c_θ` under the native law
`𝖯^{A'} ∝ det B` on the box is at least `c_⋆/2`, `c_⋆ = d_⋆ - d_⋆²/b_⋆`, and
`𝖤^{A'} ‖𝒟 Ψ_u‖² ≤ 2` (l.5338–5341). PREMISES, named first, each a sentence of the print: the
kernel bound `L^k |H_k B| ≤ C_0 |B|_∞` of the terminal constant (l.5329, for every real `B`); the
first clause of the terminal smallness `8 C_0² ℓ⁶ (b_-⁻¹ + μ_⋆⁻¹) ≤ e_⋆^{-ε/2}` (l.8277–8278,
used at l.5330); and the choice of `r_1`, in the form `24 r_1 ≤ μ_⋆² c_⋆/28` (from
`r_1 = μ_⋆²/24 min{ϰ_D, c_- / 28}` and `c_- ≤ c_⋆`, l.5134–5136). These are the premises
`hC₀` and `hsmall` of `neg_mul_sq_le_of_towerLandauGood` together with the definition of `r_1`. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ < 1) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ CP γP : ℝ, 0 ≤ CP ∧ 0 < γP ∧ ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧
    ∀ (L : ℕ) [NeZero L], Odd L →
    ∀ {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)),
    IsReflectionEigenbasis bE →
    61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16 →
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
    ∀ p0 : ℝ, ∀ᶠ m in atTop,
    ∃ ē : ℝ, 0 < ē ∧
      ∀ {CF γF : ℝ}, 𝒮 ≤ CF → 0 < γF → γF ≤ 24 →
      ∀ (T K : ℕ) (vK mbar eBar0 CSigma gammaSigma e' : ℝ), 0 ≤ CSigma → 0 ≤ gammaSigma →
      e' ∈ terminalCeilingSet eBar0 ε L ((L : ℝ) ^ m) (terminalCalibConst CP γP CF γF)
        orderedKZero CSigma gammaSigma →
      Real.exp (-vK) ≤ e' → depthSizeIndex L m 2 T vK 0 ≤ 0 →
      stopDepth L m 2 T vK < K → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m 2 T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m 2 T K vK →
      ∀ r₁ : ℝ, 0 ≤ r₁ → r₁ ≤ 1 → ∀ θ : Fin 3 → ℝ, (∀ i, |θ i - Real.pi| ≤ r₁) →
      ∀ A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) →
          ℝ, LatticeGauge.Abelian.divergence (Pi.single · 1) A = 0 →
        (∀ μ, ∑ z, A ⟨z, μ⟩ = 0) →
        (∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1) A Q| ≤ r₁) →
      ∀ u : Fin 2 ⊕ Fin 2 → ℂ, (∀ i, u (Sum.inr i) = 0) → ∑ σ, ‖u σ‖ ^ 2 = 1 →
      ∀ C₀' bm μs : ℝ, 0 < bm → bm ≤ 1 → 0 ≤ μs →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let A' := A + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ tw l.dir
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
          (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ k N q χ
          (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let I := ∫ z in s, ‖B z‖ ∂ν
        let b := blockPenaltyCoeff (L : ℝ) k
        let d := (b⁻¹ + (depthMass L mbar (K - k))⁻¹)⁻¹
        let cs := d - d ^ 2 / b
        let v := (N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u
        (∀ (B' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (β : ℝ), (∀ c, |B' c| ≤ β) →
          ∀ l, (L : ℝ) ^ k * |lineLandauMinimizer L N k B' l| ≤ C₀' * β) →
        8 * C₀' ^ 2 * (N : ℝ) ^ 6 * (bm⁻¹ + μs⁻¹) ≤ e ^ (-ε / 2) →
        24 * r₁ ≤ depthMass L mbar (K - k) ^ 2 * (cs / 28) →
        cs / 2 ≤ (∫ z in s, ‖B z‖ * ((star v ⬝ᵥ (D z *ᵥ v)).re -
            b⁻¹ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2) ∂ν) / I ∧
          (∫ z in s, ‖B z‖ * ∑ i, ‖(D z *ᵥ v) i‖ ^ 2 ∂ν) / I ≤ 2 := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, HV⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd hρ hρ1 hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  filter_upwards [HV L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  refine hm.elim fun ē hē ↦ ⟨ē, hē.1, ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj r₁ hr₀ hr₁ θ hθ A hdiv hmean hcurl u hu0 hu C₀' bm μs hbm hbm1 hμs
    k N e q tw A' μ incoming χ ζ Ac B D s ν I b d cs v hC₀ hsmall hr₁c
  -- the scales of the stop
  obtain ⟨hL1, h8K, -, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  have hvK0 : 0 < vK := by linarith only [h8K]
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hkK : k ≤ K := by
    change j + 1 ≤ K
    rw [hj, hk1]
    exact Nat.sub_le _ _
  have hk1' : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le j)
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1r : (1 : ℝ) < L := by exact_mod_cast hL1
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL1
  have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 NeZero.one_le
  have hNpos : (0 : ℝ) < N := by linarith
  have hlog : vK ≤ depthLogCharge L vK (K - k) := le_depthLogCharge hL1.le _
  have hlog' : vK ≤ depthLogCharge L vK (K - (j + 1)) := le_depthLogCharge hL1.le _
  have he : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hμ0 : 0 < μ := depthMass_pos hL1 hmbar K
  have hμk : (L : ℝ) ^ k * μ = depthMass L mbar (K - k) :=
    pow_mul_depthMass_eq (NeZero.pos L) hkK mbar
  have hμk0 : 0 < (L : ℝ) ^ k * μ := mul_pos (pow_pos hL0 k) hμ0
  have hμk1 : (L : ℝ) ^ k * μ ≤ 1 := by
    rw [hμk]
    exact depthMass_le_one hL1 hmbar (K - k)
  have hb0 : 1 - (L : ℝ)⁻¹ ≤ b := sub_le_blockPenaltyCoeff hL1r hk1'
  have hb1 : b ≤ 1 := blockPenaltyCoeff_le_one hL1r hk1'
  have hLi : (L : ℝ)⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hL2
  have hbh : 1 / 2 ≤ b := by linarith
  have hbpos : 0 < b := by linarith
  have hμb : depthMass L mbar (K - k) ≤ 2 * b := by
    linarith [depthMass_le_one hL1 hmbar (K - k)]
  obtain ⟨hd0, hdb, hcs⟩ :=
    div_three_le_sub_sq_div_inv_add_inv hbpos (depthMass_pos hL1 hmbar (K - k)) hμb
  -- Step 1 (ii) at the coclosed field
  obtain ⟨hAs, hdm, hsup⟩ := coclosed_mem_terminalSmall_and_abs_le hdiv hmean hcurl
  have hP : r₁ ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 :=
    hr₁.trans (one_le_pow₀ (by linarith only [hlog', h8K]))
  have H := hē.2 hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj r₁ hr₀ hP θ A hAs hdm hsup
  obtain ⟨-, -, hδ₁s, hδ₂s, -, hI, -, hmeanD, hentry, -, -, hvec⟩ := H
  -- the normalised constant mode
  have hmode := norm_rpow_smul_towerConstantMode_le N (fun _ ↦ Real.pi) u hu
  have hvz : ∀ x i, v (x, Sum.inr i) = 0 := fun x i ↦ by
    change ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
      (x, Sum.inr i) = 0
    simp [towerConstantMode, hu0]
  have hvn : ∑ a, ‖v a‖ ^ 2 = 1 :=
    sum_norm_sq_rpow_smul_towerConstantMode N (fun _ ↦ Real.pi) u hu
  obtain ⟨hvarI, hvar⟩ := hvec v hvz fun a ↦ (hmode a).2
  -- the weight `‖det B‖ = det B`
  have hBn : ∀ z, ((‖B z‖ : ℝ) : ℂ) = B z := fun z ↦ (Complex.eq_coe_norm_of_nonneg
    (det_towerBlockedOperator_chamberGamma_standard_nonneg L ρ k N q χ (μ + incoming.1) Ac
      (ζ z))).symm
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, B z₀ ≠ 0 := by
    by_contra hcon
    have h0 : I = 0 := setIntegral_eq_zero_of_forall_eq_zero fun z _ ↦ by
      rw [not_not.1 (not_exists.1 hcon z), norm_zero]
    exact hI.ne' h0
  have hae := ae_isUnit_det_towerBlockedOperator_towerFluctOfBasis L chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ bE k N q χ (μ + incoming.1) Ac
    (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) (z₀ := z₀) hz₀
  have hf : ∀ a c, (fun z ↦ ((‖B z‖ : ℝ) : ℂ) * D z a c) = fun z ↦ B z * D z a c :=
    fun a c ↦ funext fun z ↦ by rw [hBn z]
  have hint : ∀ a c, IntegrableOn (fun z ↦ ((‖B z‖ : ℝ) : ℂ) * D z a c) s ν := fun a c ↦ by
    rw [hf a c]
    exact integrableOn_det_mul_towerCoarseOperator_apply L chamberGamma ![6, 6 * √2, 6 * √2, 6]
      ρ bE k N q χ (μ + incoming.1) Ac
      (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0) hae a c
  have hmean' := fun a c ↦
    (congrArg (fun f : (TowerBasisIndex (Fin 3) L κb N k → ℝ) → ℂ ↦ ∫ z in s, f z ∂ν)
      (hf a c)).trans (hmeanD a c)
  -- the display of Step 8 at the stop, `e |𝒜' - Ω| ≤ 2 r₁`
  have heN : 0 < e * (N : ℝ) := mul_pos he hNpos
  have hc' : ∀ i, |tw i - Real.pi / (e * N)| ≤ r₁ / (e * N) := fun i ↦ by
    change |θ i / (e * N) - Real.pi / (e * N)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos heN]
    exact div_le_div_of_nonneg_right (hθ i) heN.le
  have hdisp := sum_norm_coarseOperatorC_chamberPhotonField_add_dirConst_sub_mulVec_sq_le hL k N
    hρ.le hρ1.le hbpos.le hb1 hμk0 hμk1 he.le hC₀ A hsup tw (fun _ ↦ Real.pi / (e * N)) hc'
    (fun _ ↦ Real.pi / e) v
  have hD := hdisp.trans_eq ((congrArg (HMul.hMul _) hvn).trans (mul_one _))
  have ha0 := (mul_nonneg (pow_nonneg hL0.le k) (abs_nonneg _)).trans
    (mul_abs_linkTransport_lineLandauMinimizer_add_dirConst_sub_le k N hC₀ A hsup tw
      (fun _ ↦ Real.pi / (e * N)) hc' ⟨0, 0⟩)
  have hck : 0 < towerCurlScale L (Fin 3) k := towerCurlScale_pos k
  have hqc : |e / towerCurlScale L (Fin 3) k| * towerCurlScale L (Fin 3) k = e := by
    rw [abs_div, abs_of_pos he, abs_of_pos hck, div_mul_cancel₀ _ hck.ne']
  have hdiv' : LatticeGauge.Abelian.divergence (Pi.single · 1)
      (towerCurlScale L (Fin 3) k • A) = 0 := by
    rw [map_smul, hdiv, smul_zero]
  have hmean'' : ∀ i, ∑ z, (towerCurlScale L (Fin 3) k • A) ⟨z, i⟩ = 0 := fun i ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hmean i, mul_zero]
  have hcurl' : ∀ Q, |LatticeGauge.Abelian.curl (Pi.single · 1)
      (towerCurlScale L (Fin 3) k • A) Q| ≤ towerCurlScale L (Fin 3) k * r₁ := fun Q ↦ by
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hck]
    exact mul_le_mul_of_nonneg_left (hcurl Q) hck.le
  have hsm := (abs_mul_lineLandauMinimizer_le_of_terminalSmallness L k N hC₀
    (towerCurlScale L (Fin 3) k • A) hdiv' hmean'' (q := e / towerCurlScale L (Fin 3) k)
    (r₁ := r₁) hcurl' hbm hbm1 hμs (by linarith : ε ≤ 4) (by rw [hqc]; exact he1)
    (by rw [hqc]; exact hsmall)).2
  rw [hqc] at hsm
  have h2 : e * (r₁ / (e * N)) ≤ r₁ := by
    calc e * (r₁ / (e * N)) = r₁ / N := by rw [mul_div_assoc', mul_div_mul_left _ _ he.ne']
      _ ≤ r₁ := div_le_self hr₀ hN1
  have hea : e * (C₀' * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + r₁ / (e * N)) ≤ 2 * r₁ := by
    have hsplit : e * (C₀' * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + r₁ / (e * N)) =
        e * C₀' * (N : ℝ) ^ (5 / 2 : ℝ) * r₁ + e * (r₁ / (e * N)) := by ring
    rw [hsplit]
    linarith
  have hy : 12 * ((L : ℝ) ^ k * μ)⁻¹ ^ 2 *
      (e * (C₀' * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + r₁ / (e * N))) ≤ cs / 28 := by
    have hμne : (L : ℝ) ^ k * μ ≠ 0 := hμk0.ne'
    have hr' : 24 * r₁ ≤ ((L : ℝ) ^ k * μ) ^ 2 * (cs / 28) := by
      rw [hμk]
      exact hr₁c
    calc 12 * ((L : ℝ) ^ k * μ)⁻¹ ^ 2 *
          (e * (C₀' * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + r₁ / (e * N)))
        ≤ 12 * ((L : ℝ) ^ k * μ)⁻¹ ^ 2 * (2 * r₁) :=
          mul_le_mul_of_nonneg_left hea (by positivity)
      _ = ((L : ℝ) ^ k * μ)⁻¹ ^ 2 * (24 * r₁) := by ring
      _ ≤ ((L : ℝ) ^ k * μ)⁻¹ ^ 2 * (((L : ℝ) ^ k * μ) ^ 2 * (cs / 28)) :=
          mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = cs / 28 := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hμne, one_pow, one_mul]
  have hy0 : 0 ≤ 12 * ((L : ℝ) ^ k * μ)⁻¹ ^ 2 *
      (e * (C₀' * ((N : ℝ) ^ (5 / 2 : ℝ) * r₁) + r₁ / (e * N))) :=
    mul_nonneg (by positivity) (mul_nonneg he.le ha0)
  -- the mode `D_k(Ω) Ψ_u = d Ψ_u`
  have h0 := coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ.le hL1 hk1' N
    (T := L ^ k * N) rfl (q := e) he.ne' (m := μ) hμ0 u
  have hbne : blockPenaltyCoeff (L : ℝ) k ≠ 0 := hbpos.ne'
  have hlam : (blockPenaltyCoeff (L : ℝ) k * ((L : ℝ) ^ k * μ) /
      ((L : ℝ) ^ k * μ + blockPenaltyCoeff (L : ℝ) k) : ℝ) = d := by
    change _ = ((blockPenaltyCoeff (L : ℝ) k)⁻¹ + (depthMass L mbar (K - k))⁻¹)⁻¹
    rw [← hμk, inv_add_inv hbne hμk0.ne', inv_div]
    ring
  have hD₀ := ((Matrix.mulVec_smul _ ((N : ℝ) ^ (-(3 / 2 : ℝ)))
    (towerConstantMode N (fun _ ↦ Real.pi) u)).trans
      (congrArg (fun w ↦ (N : ℝ) ^ (-(3 / 2 : ℝ)) • w) h0)).trans (by rw [smul_comm, hlam])
  exact half_le_reading_and_le_two_of_mode (w := fun z ↦ ‖B z‖) (𝒟 := D) (v := v) (I := I)
    (b := b) (d := d) (e := e) (ε := ε) (fun z ↦ norm_nonneg _)
    (Integrable.of_integral_ne_zero hI.ne') rfl hI hint hmean' hvarI hvar hvn
    (fun a ↦ (hmode a).1) hD₀ hD hy0 hentry hbh hd0 hdb (hdb.trans hb1) hcs hy he.le he1 hεbar
    (hδ₁s.trans_eq (by rw [show (1 : ℝ) / 10 ^ 5 = 1 / 100000 by norm_num]))
    (hδ₂s.trans_eq (by rw [show (1 : ℝ) / 10 ^ 6 = 1 / 1000000 by norm_num]))

end AbelianGauge

/-! ### Witnesses -/

/-- WITNESS (the hypotheses of `AbelianGauge.norm_rpow_smul_towerConstantMode_le` at non-constant
data): at `N = 3`, the holonomy `θ = (0, 1, 2)` and the unit spinor `(1, 0)`. -/
example : ‖(((3 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) • AbelianGauge.towerConstantMode 3
    (fun i : Fin 3 ↦ (i : ℝ)) (Pi.single (0 : Fin 2) (1 : ℂ))) (0, 0)‖ ≤ 1 :=
  (AbelianGauge.norm_rpow_smul_towerConstantMode_le 3 (fun i : Fin 3 ↦ (i : ℝ))
    (Pi.single (0 : Fin 2) (1 : ℂ)) (by simp [Fin.sum_univ_two]) (0, 0)).1

/-- WITNESS (the hypotheses on the spinor of
`AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading`): the unit
spinor on the first block, `u = (1, 0; 0, 0)`, vanishes on the second block and has norm one. -/
example : ∃ u : Fin 2 ⊕ Fin 2 → ℂ, (∀ i, u (Sum.inr i) = 0) ∧ ∑ σ, ‖u σ‖ ^ 2 = 1 :=
  ⟨Pi.single (Sum.inl 0) 1, fun i ↦ by simp, by simp⟩

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.norm_rpow_smul_towerConstantMode_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.norm_rpow_smul_towerConstantMode_le

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_half_le_modeReading
