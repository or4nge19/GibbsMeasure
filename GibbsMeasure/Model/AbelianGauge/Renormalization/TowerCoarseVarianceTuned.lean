/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseVarianceStop
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerCoarseMeanTuned
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalQuarticCalibration

/-! # Both variance bounds at the tuned terminal field

At every terminal field `A` of mean zero with `|A| ≤ ℓ_⋆^{5/2} P`, in particular at a coclosed
`A` (QED3_supplement.tex l.5139–5152, l.5329–5331), and at the base-point gauge `A^g`. -/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
open scoped ComplexOrder

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- The two variance inequalities of Proposition 6.2, Step 1(ii), and the two terminal
calibrations, on the trajectory at every Wilson parameter `0 < ρ < 1`, at EVERY terminal field
`A` of mean zero in each direction with `|curl A| ≤ P ≤ v_*^{19}` and `|A| ≤ ℓ_⋆^{5/2} P` on
every link (QED3_supplement.tex l.5139–5152: Step 1 forms the objects of Theorem 5.16 at
`A_{k⋆} = A' = A + c_θ` with `A` coclosed of mean zero, valid at any real element of
`Dom_{k⋆}`; l.5329–5331: (K24) gives `|A|_∞ ≤ ℓ_⋆^{5/2} |dA|_∞` for such `A`). The objects are
formed at `A' = A + c_θ` itself: the domain clause at the zero gauge, the interaction bounds of
`exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd`, the variances at
the native stop (`exists_chargeCeiling_flowPairNative_stop_variances_le`). A coclosed `A` of mean
zero with `|curl A| ≤ P` satisfies the sup bound (`abs_le_rpow_mul_of_divergence_eq_zero`);
the base-point gauge `A^g` satisfies it with `2 ℓ_⋆² P` (the instance
`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson`). -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd {ρ : ℝ}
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
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        (∀ c, |A c| ≤
          ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) ^ (5 / 2 : ℝ) * P) →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let U := Fin 3 → ZMod N
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let A' := A + fun l : LatticeLink U (Fin 3) ↦ tw l.dir
        let γ := chamberGamma
        let wt : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
        let flow := chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 incoming.1 k
        let side := L * chamberFlowSide L m T K k
        let phot := chamberPhotonField L k N rfl A'
        let V := chamberStepInteraction ρ ((L : ℝ) ^ k * μ) L k N (L ^ k * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ k * L ^ m) side x.1) e α (fun _ ↦ Real.pi / e)
          (flow.1 : ℂ) (connectedPolymers side) (extendFamily _ flow.2.1.1) phot 0
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L γ wt ρ k N q χ (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L γ wt ρ k N q χ (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let Aχ := phot + 0 + chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ wt ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * μ) (linkPhaseC e Aχ) (chamberSitePhase L k e Aχ)
        let E := Dk - Matrix.of fun a b ↦ pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, 0)) V
        let δ := fun z ↦ D z - E
        let I := ∫ z in s, ‖B z‖ ∂ν
        let g := fun S ↦
          ‖(Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖
        let A₄ := ∑ S : Finset ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
        let M := (L : ℝ) ^ m
        let C₀ := terminalCalibConst CP γP CF γF
        let δ₁ := 4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)
        let δ₂ := 4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε)
        let d := ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + (depthMass L mbar (K - (j + 1)))⁻¹)⁻¹
        A' ∈ chamberPhotonDomain L k N (L ^ k) rfl (L ^ m) e ε α ∧
        weightedCoeffNorm (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) V ≤
            4 * e ^ (1 / 4 - 6 * ε) * (count₀ * (side : ℝ) ^ 3) ∧
        ((N : ℝ) ^ 3 * δ₁ ≤ 1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d) ∧
        (δ₂ ≤ 1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2) ∧
        (A₄ ≤ (N : ℝ) ^ 3 * δ₂) ∧
        0 < I ∧ (∫ z in s, B z ∂ν) = (I : ℂ) ∧
        (∀ a b, ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b) ∧
        (∑ a, ∑ b, ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2))) V‖ ≤
          (N : ℝ) ^ 3 * δ₁) ∧
        IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * (N : ℝ) ^ 3 * δ₂) ∧
        ∀ Ψ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) → ℂ, (∀ x i, Ψ (x, Sum.inr i) = 0) →
          (∀ b, ‖Ψ b‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 3) →
          IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * δ₂ := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, HB⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_field_interaction_le_bdd hρ hρ1.le
      hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  have hL13 : 13 ≤ L := by omega
  have hL1 : 1 < L := by omega
  filter_upwards [HB L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_flowPairNative_stop_variances_le (ρ := ρ) hρ hρ1
      L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0,
    exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate (ρ := ρ) hρ hρ1.le
      L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα] with m h1 h2 h3
  refine h1.elim fun ē₁ H1 ↦ h2.elim fun ē₂ H2 ↦ (h3 p0).elim fun ē₃ H3 ↦
    (exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow hα0 hα1 L hL hL13 bE m
      ((19 : ℕ) : ℝ) hε.le hεbar).elim fun ē₄ H4 ↦
    ⟨min (min ē₁ ē₂) (min ē₃ ē₄), lt_min (lt_min H1.1 H2.1) (lt_min H3.1 H4.1), ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean hsup k N U e q tw A' γ wt μ incoming flow side
    phot V χ ζ Ac B D s ν Aχ Dk E δ I g A₄ M C₀ δ₁ δ₂ d
  have hck : count₀ = orderedKZero := by rw [Polymer.count₀_eq, orderedKZero]
  -- the scales of the stop
  obtain ⟨-, h8K, hlogK, hscale⟩ := scale_of_mem_terminalCeilingSet he' hvK
  obtain ⟨-, -, g31, -⟩ := he'.2.2 vK hlogK
  have hvK0 : 0 < vK := by linarith only [h8K]
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h15 : 15 ≤ vK := by linarith only [g31, hL0]
  have h31 : (31 * L + 16 : ℝ) < vK ^ 2 := by nlinarith only [g31, h8K, sq_nonneg (vK - 8)]
  obtain ⟨-, -, -, -, t1, -⟩ := he'.2.2 (depthLogCharge L vK (K - (j + 1)))
    (hlogK.trans (le_depthLogCharge hL1.le _))
  have hc : (orderedFluctuationConstant + 2) *
      Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ ε ≤ (1 - (L : ℝ) ^ (-ε / 2)) / 16 := by
    rw [← Real.exp_mul]
    have ht : -depthLogCharge L vK (K - (j + 1)) * ε = -ε * depthLogCharge L vK (K - (j + 1)) :=
      by ring
    rw [ht]
    linarith only [t1]
  have hcX : 61 * (sizeConst * count₀) ≤ orderedFluctuationConstant := by
    rw [hck]
    unfold orderedFluctuationConstant orderedVolumeConstant sizeConst
    exact le_of_eq (by ring)
  -- the produced masses of the tuned pair below the stop
  obtain ⟨hpair, -, -, -, -, -, hbd, -⟩ := H3.2 2 T K vK mbar orderedFluctuationConstant _ rfl
    (by rw [← hj]; exact hc) h15 le_rfl hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans ((min_le_right _ _).trans (min_le_left _ _)))
  beta_reduce at hbd
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  have hmass : ∀ i < stopLevel L m 2 T K vK,
      |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0
        (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2).1 i).1| ≤
        Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε) := fun i hi ↦ by
    rw [hpair]
    exact h18 _ _ (hbd i hi.le).1 (Real.rpow_nonneg (Real.exp_pos _).le _)
  -- the field `A^g + c_θ` lies in the domain
  have hdom := H4.2 2 T K vK hvK0 hscale h31 hT hK
    (hstop.trans ((min_le_right _ _).trans (min_le_right _ _))) j hj P hP0
    (by rw [Real.rpow_natCast]; exact hPle) (fun _ ↦ 0)
    (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA
  have h0 : A - gradient (Pi.single · 1)
      ((fun _ ↦ (0 : (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ)) A) =
      A := by
    simp only [map_zero, sub_zero]
  rw [h0] at hdom
  have hv := H1.2 hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he'
    hvK hT hK hp0 hmbar (hstop.trans ((min_le_left _ _).trans (min_le_left _ _))) j hj P hP0
    hPle θ A hA hmean hsup V rfl
  have hC₀ : 0 ≤ C₀ := (zero_le_one.trans (one_le_terminalCalibConst _ _ ((zero_le_one.trans
    h𝒮).trans hCF) hγF))
  have hc := terminalReadingCalibrations_of_mem_terminalCeilingSet he' hvK hT hmbar hC₀ hCS hgS
    hε.le (Nat.succ_le_succ (Nat.zero_le j))
  obtain ⟨hk1, -⟩ := stopLevel_eq hL1 hvK0 hscale hT hK
  have hKs : K - (j + 1) = stopDepth L m 2 T vK := by omega
  have hunit := (unitSide_eq_chamberFlowSide (K := K) (j := j + 1) hL13 hL hvK0
    hscale h31 hT (le_of_eq hKs.symm)).1
  have hN : N = L ^ (T + (K - (j + 1))) := by
    change L * (L ^ m * _) = _
    rw [← mul_assoc, ← hunit]
  dsimp only at hc
  rw [← hKs, ← hN] at hc
  have hMpos : M ≠ 0 := (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) m).ne'
  have hside : (N : ℝ) = M * ((L * chamberFlowSide L m T K (j + 1) : ℕ) : ℝ) := by
    dsimp only [N, M]
    push_cast
    ring
  have h₄ : A₄ ≤ (N : ℝ) ^ 3 * δ₂ := by
    apply hv.2.2.trans_eq
    exact blockVolume_eq hMpos hside (C₀ ^ 4) count₀ _
  have hentry : ∑ a, ∑ b, ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2))) V‖ ≤
      (N : ℝ) ^ 3 * δ₁ := by
    apply hv.2.1.trans_eq
    exact blockVolume_eq hMpos hside (C₀ ^ 2) count₀ _
  have hM := H2.2 2 T K vK mbar (by linarith only [h15]) le_rfl hscale h31 hT hK hmbar
    (hstop.trans ((min_le_left _ _).trans (min_le_right _ _))) _ hmass (fun _ _ _ ↦ 0)
    (fun _ _ ↦ rfl) j hj _ hdom
  rw [chamberFlowPairActivity_chamberFlowPairProduced] at hM
  obtain ⟨hI, hdet, hmeanD, hhs, hhsVal, hvec⟩ := hM
  obtain ⟨hvec', hhs'⟩ := varianceFactors
    (Nat.cast_pos.2 (NeZero.pos N)) hI.le h₄
  refine ⟨hdom, hv.1, hc.1, hc.2, h₄, hI, hdet, hmeanD, hentry, hhs, hhsVal.trans hhs',
    fun Ψ hΨ hpt ↦ ?_⟩
  obtain ⟨hi, hval⟩ := hvec Ψ hΨ (((N : ℝ)⁻¹) ^ 3) (by positivity) hpt
  exact ⟨hi, hval.trans hvec'⟩
where
  /-- Rewriting the number of blocks as the lattice volume divided by the cube volume gives
  the extensive quartic bound from the polymer coefficient bound. -/
  blockVolume_eq {n M b : ℝ} (hM : M ≠ 0) (hn : n = M * b)
      (c K t : ℝ) : c * (4 * K * t * b ^ 3) =
        n ^ 3 * (4 * c * K * M⁻¹ ^ 3 * t) := by
    rw [hn]
    field_simp
  /-- Removing the volume factor for a normalized vector and doubling the extensive
  bound for both spin sectors. -/
  varianceFactors {n A δ I : ℝ} (hn : 0 < n)
      (hI : 0 ≤ I) (hA : A ≤ n ^ 3 * δ) :
      I * (n⁻¹ ^ 3 * A) ≤ I * δ ∧ I * (2 * A) ≤ I * (2 * n ^ 3 * δ) := by
    constructor
    · refine mul_le_mul_of_nonneg_left ?_ hI
      calc n⁻¹ ^ 3 * A ≤ n⁻¹ ^ 3 * (n ^ 3 * δ) :=
              mul_le_mul_of_nonneg_left hA (by positivity)
           _ = δ := by field_simp
    · exact mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (mul_assoc ..).symm) hI

/-- The two variance inequalities of Proposition 6.2, Step 1(ii), and the two terminal
calibrations, on the trajectory at every Wilson parameter `0 < ρ < 1` (the range of
QED3_supplement.tex l.4412). The statement at `ρ = 1/2` is its instance below; `ρ < 1` is used by
the variance bounds at the native stop (`exists_chargeCeiling_flowPairNative_stop_variances_le`).
It is the instance at the base-point gauge `A^g = A - ∇λ₀` of
`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd`. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson {ρ : ℝ}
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
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let U := Fin 3 → ZMod N
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let Ag := A - gradient (Pi.single · 1) (basePointPotential A 0)
        let A' := Ag + fun l : LatticeLink U (Fin 3) ↦ tw l.dir
        let γ := chamberGamma
        let wt : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 2
        let flow := chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 incoming.1 k
        let side := L * chamberFlowSide L m T K k
        let phot := chamberPhotonField L k N rfl A'
        let V := chamberStepInteraction ρ ((L : ℝ) ^ k * μ) L k N (L ^ k * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ k * L ^ m) side x.1) e α (fun _ ↦ Real.pi / e)
          (flow.1 : ℂ) (connectedPolymers side) (extendFamily _ flow.2.1.1) phot 0
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L γ wt ρ k N q χ (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L γ wt ρ k N q χ (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let Aχ := phot + 0 + chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ wt ρ
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * μ) (linkPhaseC e Aχ) (chamberSitePhase L k e Aχ)
        let E := Dk - Matrix.of fun a b ↦ pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, 0)) V
        let δ := fun z ↦ D z - E
        let I := ∫ z in s, ‖B z‖ ∂ν
        let g := fun S ↦
          ‖(Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖
        let A₄ := ∑ S : Finset ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
        let M := (L : ℝ) ^ m
        let C₀ := terminalCalibConst CP γP CF γF
        let δ₁ := 4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)
        let δ₂ := 4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε)
        let d := ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + (depthMass L mbar (K - (j + 1)))⁻¹)⁻¹
        A' ∈ chamberPhotonDomain L k N (L ^ k) rfl (L ^ m) e ε α ∧
        weightedCoeffNorm (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) V ≤
            4 * e ^ (1 / 4 - 6 * ε) * (count₀ * (side : ℝ) ^ 3) ∧
        ((N : ℝ) ^ 3 * δ₁ ≤ 1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d) ∧
        (δ₂ ≤ 1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2) ∧
        (A₄ ≤ (N : ℝ) ^ 3 * δ₂) ∧
        0 < I ∧ (∫ z in s, B z ∂ν) = (I : ℂ) ∧
        (∀ a b, ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b) ∧
        (∑ a, ∑ b, ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2))) V‖ ≤
          (N : ℝ) ^ 3 * δ₁) ∧
        IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * (N : ℝ) ^ 3 * δ₂) ∧
        ∀ Ψ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) → ℂ, (∀ x i, Ψ (x, Sum.inr i) = 0) →
          (∀ b, ‖Ψ b‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 3) →
          IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * δ₂ := by
  obtain ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, H⟩ :=
    exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd hρ hρ1 hα0 hα1
  refine ⟨CP, γP, hCP, hγP, 𝒮, h𝒮, fun L _ hL κb _ bE hbE hLfl ↦ ?_⟩
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨hL8, -⟩ := four_pow_le_and_le_rpow_of_flowParameter hLfl
  filter_upwards [H L hL bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0] with m hm
  obtain ⟨ē, hē, Hē⟩ := hm
  refine ⟨ē, hē, ?_⟩
  intro CF γF hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0
    hmbar hstop j hj P hP0 hPle θ A hA hmean
  obtain ⟨hAg, hmg, hsup⟩ := sub_gradient_basePointPotential_mem_terminalSmall hP0 hA hmean
  have hpos : 0 < L ^ m * chamberFlowSide L m T K (j + 1) := by
    unfold chamberFlowSide
    positivity
  have hN4 : (4 : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ) := by
    have h := Nat.le_mul_of_pos_right L hpos
    have h4 : 4 ≤ L := le_trans (by norm_num) hL8
    exact_mod_cast h4.trans h
  exact Hē hCF hγF hγF24 T K vK mbar eBar0 CSigma gammaSigma e' hCS hgS he' hvK hT hK hp0 hmbar
    hstop j hj P hP0 hPle θ _ hAg hmg fun c ↦ (hsup c).trans
      (mul_le_mul_of_nonneg_right (two_mul_sq_le_rpow_five_halves hN4) hP0)

/-- The two variance inequalities of Proposition 6.2, Step 1(ii), and the two terminal
calibrations, on the trajectory at Wilson parameter one half: the instance `ρ = 1/2` of
`exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson`. -/
theorem exists_constants_forall_chamberTunedFlowPair_stop_variances_le {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1)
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
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ 19 →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
        let k := j + 1
        let N := L * (L ^ m * chamberFlowSide L m T K k)
        let U := Fin 3 → ZMod N
        let e := Real.exp (-depthLogCharge L vK (K - k))
        let q := Real.exp (-depthLogCharge L vK K)
        let tw := fun i : Fin 3 ↦ θ i / (e * (N : ℝ))
        let Ag := A - gradient (Pi.single · 1) (basePointPotential A 0)
        let A' := Ag + fun l : LatticeLink U (Fin 3) ↦ tw l.dir
        let γ := chamberGamma
        let wt : Fin 4 → ℝ := ![6, 6 * √2, 6 * √2, 6]
        let μ := depthMass L mbar K
        let incoming := chamberTunedFlowPair L m T K vK ε α κd (1 / 2) bE mbar p0 2
        let flow := chamberFlowPairProduced (1 / 2) L m T K vK ε α κd bE mbar p0 incoming.1 k
        let side := L * chamberFlowSide L m T K k
        let phot := chamberPhotonField L k N rfl A'
        let V := chamberStepInteraction (1 / 2) ((L : ℝ) ^ k * μ) L k N (L ^ k * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ k * L ^ m) side x.1) e α (fun _ ↦ Real.pi / e)
          (flow.1 : ℂ) (connectedPolymers side) (extendFamily _ flow.2.1.1) phot 0
        let χ := fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi / q
        let ζ := fun (z : TowerBasisIndex (Fin 3) L κb N k → ℝ) i l ↦
          towerFluctOfBasis (Fin 3) L bE k N z ⟨i, l⟩
        let Ac := towerCurlScale L (Fin 3) k • A'
        let B := fun z ↦ (towerBlockedOperator L γ wt (1 / 2) k N q χ (μ + incoming.1) Ac (ζ z)).det
        let D := fun z ↦ towerCoarseOperator L γ wt (1 / 2) k N q χ (μ + incoming.1) Ac (ζ z)
        let s := towerBox (Fin 3) L (κ := κb) k N
          (fun i : Fin k ↦ depthLogCharge L vK (K - (j - (i : ℕ))) ^ p0)
        let ν := Measure.pi fun _ : TowerBasisIndex (Fin 3) L κb N k ↦ gaussianReal 0 1
        let Aχ := phot + 0 + chamberSeamField (L ^ k * N) (fun _ ↦ Real.pi / e)
        let Dk := coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) γ wt (1 / 2)
          (fun x ↦ torusBlockIndex (L ^ k) N (siteCast (rfl : L ^ k * N = _) x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k)
          ((L : ℝ) ^ k * μ) (linkPhaseC e Aχ) (chamberSitePhase L k e Aχ)
        let E := Dk - Matrix.of fun a b ↦ pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, 0)) V
        let δ := fun z ↦ D z - E
        let I := ∫ z in s, ‖B z‖ ∂ν
        let g := fun S ↦
          ‖(Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr V S‖
        let A₄ := ∑ S : Finset ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) with S.card = 4, g S
        let M := (L : ℝ) ^ m
        let C₀ := terminalCalibConst CP γP CF γF
        let δ₁ := 4 * C₀ ^ 2 * count₀ * M⁻¹ ^ 3 * e ^ (3 / 4 - 8 * ε)
        let δ₂ := 4 * C₀ ^ 4 * count₀ * M⁻¹ ^ 3 * e ^ (5 / 4 - 10 * ε)
        let d := ((blockPenaltyCoeff (L : ℝ) (j + 1))⁻¹ + (depthMass L mbar (K - (j + 1)))⁻¹)⁻¹
        A' ∈ chamberPhotonDomain L k N (L ^ k) rfl (L ^ m) e ε α ∧
        weightedCoeffNorm (Pi.basisFun ℂ ((U × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
          (fun _ ↦ C₀⁻¹ * e ^ (-1 / 4 + ε)) V ≤
            4 * e ^ (1 / 4 - 6 * ε) * (count₀ * (side : ℝ) ^ 3) ∧
        ((N : ℝ) ^ 3 * δ₁ ≤ 1 / 10 ^ 5 * e ^ (3 / 4 - 10 * ε) * d) ∧
        (δ₂ ≤ 1 / 10 ^ 6 * e ^ (5 / 4 - 12 * ε) * d ^ 2) ∧
        (A₄ ≤ (N : ℝ) ^ 3 * δ₂) ∧
        0 < I ∧ (∫ z in s, B z ∂ν) = (I : ℂ) ∧
        (∀ a b, ∫ z in s, B z * D z a b ∂ν = (I : ℂ) * E a b) ∧
        (∑ a, ∑ b, ‖pairCoeff (toLex (a, (1 : Fin 2))) (toLex (b, (0 : Fin 2))) V‖ ≤
          (N : ℝ) ^ 3 * δ₁) ∧
        IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ∑ b, ‖δ z a b‖ ^ 2 ∂ν ≤ I * (2 * (N : ℝ) ^ 3 * δ₂) ∧
        ∀ Ψ : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) → ℂ, (∀ x i, Ψ (x, Sum.inr i) = 0) →
          (∀ b, ‖Ψ b‖ ^ 2 ≤ ((N : ℝ)⁻¹) ^ 3) →
          IntegrableOn (fun z ↦ ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2) s ν ∧
          ∫ z in s, ‖B z‖ * ∑ a, ‖(δ z *ᵥ Ψ) a‖ ^ 2 ∂ν ≤ I * δ₂ :=
  exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson (ρ := 1 / 2)
    (by norm_num) (by norm_num) hα0 hα1

/-- Every native coarse side is divisible by the block factor and is at least 65536. -/
theorem dvd_and_four_pow_le_native_side (L m T K j : ℕ) [NeZero L]
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    L ∣ L * (L ^ m * chamberFlowSide L m T K j) ∧
      4 ^ 8 ≤ L * (L ^ m * chamberFlowSide L m T K j) := by
  have hL := NeZero.pos L
  have H : 0 < L * (L ^ m * chamberFlowSide L m T K j) := by
    unfold chamberFlowSide
    positivity
  have hdiv : L ∣ L * (L ^ m * chamberFlowSide L m T K j) := ⟨_, rfl⟩
  exact ⟨hdiv, (four_pow_le_and_le_rpow_of_flowParameter hLfl).1.trans (Nat.le_of_dvd H hdiv)⟩

example (L m T K j : ℕ) [NeZero L]
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16) :
    L * (L ^ m * chamberFlowSide L m T K j) ≠ 2 := by
  have H := (dvd_and_four_pow_le_native_side L m T K j hLfl).2
  omega

end AbelianGauge

/-- info: 'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_variances_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_variances_le

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_variances_le_wilson

/-- info: 'AbelianGauge.dvd_and_four_pow_le_native_side' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.dvd_and_four_pow_le_native_side

/-- info:
'AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_constants_forall_chamberTunedFlowPair_stop_variances_le_bdd
