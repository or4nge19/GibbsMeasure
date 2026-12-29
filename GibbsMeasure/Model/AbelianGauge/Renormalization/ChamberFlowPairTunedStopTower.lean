/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairControlled
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairDefinedTo
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairPhotonAdmission
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLocalGauge

/-!
# The stop density along the tuned masses is the iterated box density of the fine weight

QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148), proof l.14191–14196,
at the tuned trajectory of thm:rgfl-terminal-zero-pair (l.13647–13667): the produced trajectory
from the tuned initial pair has `m_{k_*} = 0` and `ε^v_{k_*} = 0`, so the native density of the
stop level is the stop density of prop:term-remainder (l.14961–14971) along the tuned masses. With
the admission clause of prop:photon-domain-preservation (l.6255–6257, l.14866–14870), the field
`A - ∇λ + c_θ` of a small terminal field lies in `Dom_{k_*}`, so the identity holds there.

* `AbelianGauge.exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow`.
* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower`.
* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower`.

## References

* QED3.tex 31a47c5: l.6237–6257, l.13647–13667, l.14140–14148, l.14191–14196, l.14866–14870,
  l.14961–14971.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- WEAKER than the print, said first: the photon constants in `C_B` are the carrier's (as in
`exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le`); the hypotheses of
prop:rgfl-scales at `v_K > 0` in the carrier's form and odd `L ≥ 13` are hypotheses; one
existential charge ceiling `ē`, asked of the stop charge `e_{k_*}`; the terminal threshold is any
`P ≤ (-log e_{k_*})^p` (l.6237–6238 at the stop). GENERALISATION: every potential map `λ`, every
`q` and `θ` in `c_θ = θ/(q N)`; the mean-zero condition is not asked.

**The admission clause at the stop of the flow** (QED3.tex 31a47c5 l.14866–14870: "Both `A + c_θ`
and `A^g + c_θ` lie in `Dom_k` by prop:photon-domain-preservation"; the admission clause
l.6255–6257 under the third clause of eq:photon-domain-small-charge, l.6245): for `0 ≤ α < 1`,
odd `L ≥ 13`, the block basis, every cube exponent `m`, every exponent `p` and `0 ≤ ε ≤ 1/200`
there is a charge ceiling `ē > 0` such that for all `r, T, K, v_K` with the hypotheses of
prop:rgfl-scales and `e_{k_*} ≤ ē`, at the stop level `j + 1 = k_*` on the side
`N_* = L (L^m K'_{k_*})`, every real `A` with `|curl A| ≤ P ≤ v̂_{K-k_*}^p` has
`A - ∇λ + c_θ ∈ Dom_{k_*}`. Proof: `curl (A - ∇λ + c_θ) = curl A` (`curl_gradient`,
`curl_dirConst`) and `exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le` below the
ceiling of `exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold`. -/
theorem exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m : ℕ) (p : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (r T K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ (lam : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) → ℝ) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ)
        (q : ℝ) (θ : Fin 3 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P,
        (A - gradient (Pi.single · 1) (lam A) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦
              θ l.dir / (q * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) ∈
          chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α := by
  obtain ⟨C, γ, hC4, hγ, hγ1, H⟩ :=
    exists_photonConstants_mem_chamberPhotonDomain_of_abs_curl_le hα0 hα1 L hL bE
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  have hCB : 0 ≤ photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) :=
    photonLocalConst_nonneg hC hγ L (Nat.cast_nonneg _)
  obtain ⟨ē, hē, hP⟩ := exists_chargeCeiling_mul_neg_log_rpow_le_connectionThreshold
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hCB) p (ε := ε) (by linarith)
  refine ⟨ē, hē, fun r T K vK hvK hscale h31 hT hK hē' j hj P hP0 hPle lam q θ A hA ↦ ?_⟩
  have h13 : 13 ≤ chamberFlowSide L m T K (j + 1) :=
    ((chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK).2.2.2 (j + 1)
      hj.le).2
  rw [← hj] at hē'
  obtain ⟨he1, hCe⟩ := hP (Real.exp (-depthLogCharge L vK (K - (j + 1)))) (Real.exp_pos _) hē'
  rw [Real.log_exp, neg_neg] at hCe
  have h8 : 8 * (photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) * P) ≤
      connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3 :=
    calc 8 * (photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) * P)
        = 8 * photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) * P := by ring
      _ ≤ 8 * photonLocalConst C γ L ((L ^ m : ℕ) : ℝ) *
          depthLogCharge L vK (K - (j + 1)) ^ p :=
        mul_le_mul_of_nonneg_left hPle (mul_nonneg (by norm_num) hCB)
      _ ≤ _ := hCe
  have hN : 13 * ((2 * L + 1) * L ^ m) ≤
      3 * (L * (L ^ m * chamberFlowSide L m T K (j + 1))) :=
    thirteen_mul_le_of_mul_eq (by omega) h13 (mul_assoc _ _ _)
  have hA' : ∀ Q, |Abelian.curl (Pi.single · 1) A Q| ≤ P := hA
  have hc : Abelian.curl (Pi.single · 1)
      (fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦
        θ l.dir / (q * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) = 0 :=
    curl_dirConst _ fun ν ↦ θ ν / (q * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))
  have hcurl : Abelian.curl (Pi.single · 1) (A - gradient (Pi.single · 1) (lam A) +
      fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) ↦
        θ l.dir / (q * ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) =
      Abelian.curl (Pi.single · 1) A := by
    rw [map_add, map_sub, curl_gradient, hc, sub_zero, add_zero]
  exact H (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m)
    (pow_pos (NeZero.pos L) m) hN (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε P
    (Real.exp_pos _) he1.le hε0 hP0 h8 _ fun Q ↦ by rw [hcurl]; exact hA' Q

/-- WEAKER THAN THE PRINT, said first: the frame and the parameters of
`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower` (the external
families `𝔓_i` parameters vanishing at the zero connection, the identity at the zero external
field only, the constant `c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]`, the continuity clause not
stated) and of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate` (the data
`c ≥ 61 c_X K_pol` with `(c + 2) e_{k_*}^ε ≤ (1 - L^{-ε/2})/16`, `v_K ≥ 15`, `p₀ ≥ 1`). The
exponent `p₀` is bound BEFORE the threshold on `m` (the tuned statements bind it after).

**The stop density along the tuned masses is `c` times the iterated box density of the fine
weight from the tuned initial pair** (QED3.tex 31a47c5 eq:term-iterated-density l.14140–14148 at
`𝒞_* = 0`, proof l.14191–14196, along the trajectory of thm:rgfl-terminal-zero-pair
l.13647–13667): at the stop `j + 1 = k_*`, for every `A ∈ Dom_{k_*}`, the terminal density of level
`k_*` at the reference mass `L^{k_*} m̄_K`, the charge `e_{k_*}`, the character `π/e_{k_*}`, the
vacuum `0`, the mass `0`, the family `𝔓_{k_*}` and the pair activity along the tuned masses equals
`c` times the tower fine density from the tuned initial pair `(m_0, v_0) =` `chamberTunedFlowPair`
at `(L^{k_*})^{1/2} A`. Proof: the native iteration at `(m_in, ε_in^v) = (m_0, v_0)`, whose window
premise, vanishing mass and vacuum at the stop and produced masses up to the stop are the
conjuncts of `exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate`; the activity by
`chamberFlowPairActivity_congr`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have E1 := exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower hρ hρ1
    L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0
  have E2 := exists_chargeCeiling_chamberFlowPairProduced_controlled_of_rate hρ hρ1.le L hL hα0
    hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα
  refine (E1.and E2).mono fun m hm ↦ ?_
  obtain ⟨⟨ē₁, hē₁, H1⟩, HC⟩ := hm
  obtain ⟨ē₂, hē₂, H2⟩ := HC p0
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj A hA ↦ ?_⟩
  have hcg : ∀ (v₁ v₂ m₁ m₂ : ℂ) (X₁ X₂ : chamberFlowPairSpace L m T K vK ε α κd (j + 1)),
      v₁ = v₂ → m₁ = m₂ → X₁ = X₂ →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) v₁ m₁
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ X₁.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 =
        chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) v₂ m₂
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ X₂.1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) A 0 := by
    intro v₁ v₂ m₁ m₂ X₁ X₂ h1 h2 h3
    subst h1 h2 h3
    rfl
  obtain ⟨hpair, hprod, -, hμt, hvt, -, hbd, -⟩ := H2 r T K vK mbar c _ rfl hc hvK hr hscale h31
    hT hK hcX hp0 hmbar (hstop.trans (min_le_right _ _))
  beta_reduce at hμt hbd
  have h18 : ∀ x y : ℝ, x ≤ 1 / 8 * y → 0 ≤ y → x ≤ y := fun x y h hy ↦ by linarith
  generalize hpr : chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r = pr
  obtain rfl := hpr.symm.trans hpair
  refine Eq.trans ?_ (H1 r T K vK mbar (by linarith) hr hscale h31 hT hK hmbar
    (hstop.trans (min_le_left _ _)) _ _
    (fun i hi ↦ h18 _ _ (hbd i hi.le).1 (Real.rpow_nonneg (Real.exp_pos _).le _)) 𝔓 h𝔓 j hj
    A hA)
  refine hcg 0 _ 0 _ _ _ ?_ ?_ (chamberFlowPairActivity_congr ρ L m T K vK ε α κd bE mbar p0
    (j + 1) fun i hi ↦ (congrArg Prod.fst (hprod i (by omega))).symm)
  · rw [hj]
    exact ((congrArg Complex.ofReal hvt).trans Complex.ofReal_zero).symm
  · rw [hj]
    exact ((congrArg Complex.ofReal hμt).trans Complex.ofReal_zero).symm

/-- WEAKER THAN THE PRINT, said first: as
`exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower` (whose frame binds `p₀`
before the threshold on `m`) and as
`exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow` (the carrier's photon
constants; one charge ceiling for each `m` and `p`). The left side is the print's `y_*` at the
gauge-fixed field `A^g + c_θ`, `A^g = A - ∇λ_A`, `λ_A = basePointPotential A 0`; the right side is
read at the same field (the gauge clause of thm:term-density, l.14151–14152, is not used here).

**The stop density at `A^g + c_θ` along the tuned masses is `c` times the iterated box density of
the fine weight** (QED3.tex 31a47c5 prop:term-remainder l.14961–14971, the density of its premise,
l.14866–14870; eq:term-iterated-density l.14140–14148): at the stop level `j + 1 = k_*`, for every
`θ` and every mean-zero `A` with `|curl A| ≤ P ≤ (-log e_{k_*})^p`, the terminal density of level
`k_*` (reference mass `L^{k_*} m̄_K`, charge `e_{k_*}`, character `π/e_{k_*}`, vacuum `0`, mass `0`,
family `𝔓_{k_*}`, the pair activity along the tuned masses) at `A^g + θ/(e_{k_*} N_*)` equals `c`
times the tower fine density from the tuned initial pair at `(L^{k_*})^{1/2}(A^g + c_θ)`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_tunedStop_twist_eq_mul_tower
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) {κb : Type} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ p0 : ℝ, ∀ᶠ m in atTop, ∀ p : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar c : ℝ),
      (c + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ r → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) →
      (31 * L + 16 : ℝ) < vK ^ r → depthSizeIndex L m r T vK 0 ≤ 0 →
      stopDepth L m r T vK < K → 61 * (sizeConst * count₀) ≤ c → 1 ≤ p0 → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ 𝔓 : ∀ i : ℕ, Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K i)) →
          (LatticeLink (Fin 3 → ZMod (L ^ i * (L * (L ^ m * chamberFlowSide L m T K i))))
            (Fin 3) → ℂ) → ℂ,
      (∀ i X, 𝔓 i X 0 = 0) →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) P, dirMean A = 0 →
      chamberTerminalDensity ρ ((L : ℝ) ^ (j + 1) * depthMass L mbar K) L (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ (j + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (tunedFlowMass (stopLevel L m r T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar p0)) (j + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (A - gradient (Pi.single · 1) (basePointPotential A 0) +
            fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                  ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ))) 0 =
        (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K) 1).det /
          (chamberDiracC (n := 2) (ZMod.torusCast
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) chamberGamma
            ![6, 6 * √2, 6 * √2, 6] ρ (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i +
              depthMass L mbar K)
            (linkPhaseC (Real.exp (-depthLogCharge L vK K))
              (chamberSeamField
                (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
                (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))))).det *
        towerFineDensity L chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ bE (j + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).2
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K)
          (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar p0 r).1
          (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) •
            (A - gradient (Pi.single · 1) (basePointPotential A 0) +
              fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - (j + 1))) *
                    ((L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ) : ℝ)))) := by
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  have hL13 : 13 ≤ L := by
    have := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
    omega
  refine (exists_chargeCeiling_chamberTerminalDensity_tunedStop_eq_mul_tower hρ hρ1 L hL hα0 hα1
    bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0).mono fun m Hb ↦ ?_
  intro p
  obtain ⟨ē₁, hē₁, H1⟩ := Hb
  obtain ⟨ē₂, hē₂, H2⟩ :=
    exists_chargeCeiling_sub_gradient_mem_chamberPhotonDomain_of_flow hα0 hα1 L hL hL13 bE m p
      hε.le hεbar
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    hstop 𝔓 h𝔓 j hj P hP0 hPle θ A hA _ ↦ ?_⟩
  exact H1 r T K vK mbar c hc hvK hr hscale h31 hT hK hcX hp0 hmbar
    (hstop.trans (min_le_left _ _)) 𝔓 h𝔓 j hj _
    (H2 r T K vK (by linarith) hscale h31 hT hK (hstop.trans (min_le_right _ _)) j hj P hP0 hPle
      (fun B ↦ basePointPotential B 0) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) θ A hA)

end AbelianGauge
