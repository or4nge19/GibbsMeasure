/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrectionCharge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroScaledCorrection
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionMembership

/-!
# `E_0^* ∈ K_1^{x,ℂ}`: the membership of the level-zero scaled correction

QED3.tex 31a47c5, prop:rgnl-scaled-correction (l.12525–12544; its first assertion l.12526–12528,
proof l.12575–12585) at `k = 0`: `E_0^*` belongs to `K_1^{x,ℂ}` (the activity space of
l.8611–8669 at level `1`). The class has nine conditions (continuity among them; reality is not
one of them); the eight clause theorems are theorems of the level-zero chain (holomorphy and norm
below one charge ceiling,
`LevelZeroScaledCorrection`; legs, read-locality and balance, `LevelZeroScaledCorrectionLocality`;
gauge, `LevelZeroScaledCorrectionGauge`; charge, `LevelZeroScaledCorrectionCharge`; lattice,
`LevelZeroScaledCorrectionLattice`), assembled by
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`.

* `exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace`:
  **`E_0^* ∈ K_1^{x,ℂ}`** below one charge ceiling, at the step data, the source's antiperiodic
  character, the source's reflection eigenbasis and the source's polymer families.
* `exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace`: **`E_0^* ∈ K_1^x`**
  for real data (l.12532), with `‖E_0^*‖_1^x ≤ e^{1/4-6ε}`, at `Γ = γ₅` and a real mass; witness of
  the reality hypothesis `exists_real_ne_zero_norm_le_levelZeroMassWindow`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2 (the activity space).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge CubicalCell AffineSignedPerm

namespace AbelianGauge

open Extraction Polymer

section LevelZeroMembership

open SimpleGraph EuclideanSpace Metric LatticeGauge.Abelian Parametrix Filter Topology

/-- **The membership clause of [NL1, prop:rgnl-scaled-correction] at `k = 0`:
`E_0^* ∈ K_1^{x,ℂ}`** — PART (the first assertion, l.12526–12528) of the proposition (QED3.tex
31a47c5 l.12525–12544, proof l.12575–12585: "Ordinary sites scale into `Y` … The map
`(S, a) ↦ (S, a/L)` identifies the lattice actions. For gauges … Charge and reality commute with
the real scaling. prop:rgnl-symmetries therefore gives `K_{k+1}^{x,ℂ}` membership"; the class of
l.8611–8664 at level `1`, charge `e_1 = L^{1/2} e`, side `ℓ/L = M K'`, radius `L M`). Not included
here: the bound `‖E_0^*‖_1^x ≤ e^{1/4-6ε}` (clause (c) of
`exists_chargeCeiling_levelZeroFiniteBounds`), the real subspace `K_1^x`
(`exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace`),
eq:rgnl-coupling-Lipschitz (`exists_chargeCeiling_levelZeroScaledCorrection_lipschitz`) and the
restriction to `𝒞 = 0`. Readings and generalisations: Divergences NLM1-8.1-M' (RV84 §3). With the
quantifiers and fixed data of
`exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection` (`0 < ρ ≤ 1`, weights `w > 0` with
`w₃ = 6`, a rate `κ ≥ 7κ₀ + 7`, an odd `L ≥ 5` with `L(κ - 6κ₀ - 4) - 1 ≥ κ`, `b_L > 0`,
`0 ≤ θ < 1`, every large power `M` of `L`, every `0 < ε ≤ 1/200` and `p`) and the source's
reflection eigenbasis `b`, there is ONE ceiling `ē > 0` such that for every `0 < e ≤ ē`, every
`Γ` hermitian with `Γ² = 1` anticommuting with the `γ_μ`, every odd `K' ≥ 13`, `m, α ≥ 0`, the
source's antiperiodic character `e^{ieα_χ{ν}} = -1` (l.948–949), `|m'| ≤ 8e^{3/4-8ε}`, the source's
polymer and reblock families (all wall-connected polymers) and the weights `h_0/4`, the
restriction of `E_0^*` (at the charge `e`, box radius `(-log e)^p`) to the level-`1` connection
domain (radius `L M`) belongs to `chamberActivitySpace (L L^0) (M K') M K' (L^{1/2} e) ε θ κ (L M)`.
The class has nine conditions (continuity among them, derived from analyticity by the assembly);
reality is not one of them. The eight clause theorems: H
`exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection`; Fn clause (c)
of `exists_chargeCeiling_levelZeroFiniteBounds` (`‖E_0^*‖ ≤ e^{1/4-6ε}`, labels `exists_lblk`);
Lg `isLocal_levelZeroScaledCorrection`; Rd `isReadLocal_levelZeroScaledCorrection`; G
`isGaugeCovariant_levelZeroScaledCorrection` (radius `L L^0`); C
`isChargeConjugate_levelZeroScaledCorrection_antiperiodic`; Lat
`isLatticeCovariant_levelZeroScaledCorrection_spinGroup`; B
`repr_levelZeroScaledCorrection_eq_zero_of_card_ne`; the window conditions from `M = L^j`, `j ≥ 2`
(`levelZeroWindow_of_eq_pow`). Every hypothesis is data. -/
theorem exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i)
    (hw6 : w (Fin.last 3) = 6) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
      ∀ (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ), Γ.IsHermitian → Γ * Γ = 1 →
        (∀ μ, Γ * chamberGamma μ * Γ = -chamberGamma μ) →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → Odd K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M) θ
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
            (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
            (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α αχ
            m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ∈
          chamberActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ κ
            ((L : ℝ) * M) := by
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  filter_upwards [exists_chargeCeiling_isAnalyticOn_levelZeroScaledCorrection w ρ hρ hρ1 hw0 hw6
    hκ L hL hL5 hLκ hbL hθ0 hθ1 b, exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6
    hκ L hL hL5 hLκ hbL hθ0 hθ1 b, hpow] with M hH hF hj
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hH ε p hε hε'
  obtain ⟨ē₂, hē₂, H₂⟩ := hF ε p hε hε'
  obtain ⟨j, hj2, hMj⟩ := hj
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he he' Γ hΓ hΓΓ hanti K' _ m hm hK' hK'o α hα αχ hχ
    m' hm' _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳c h𝒴c hΛc h𝒳'c _ wl _ _ hwl ↦ ?_⟩
  have hw := levelZeroWindow_of_eq_pow hL hL5 hj2 hMj (by omega : 4 ≤ K')
  have hMo : Odd M := hMj ▸ hL.pow
  have h2L : 2 * L ≤ L ^ 0 * M := by have := hw.2.2.2; omega
  have h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳c X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  have h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ (h𝒴c Y).1 hY
  have h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳'c X).1 hX
  have han := H₁ e he (he'.trans (min_le_left _ _)) Γ hΓ hΓΓ hanti K' m hm hK' α hα αχ m' hm' 𝒳
    h𝒳 wl hwl h𝒴 hΛc 𝒳' rfl
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have hfin := (H₂ e he (he'.trans (min_le_right _ _))).2.2.2 Γ hΓ hΓΓ hanti K' m hm hK' α hα αχ
    m' hm' 𝒳 h𝒳 wl hwl h𝒴 hΛc h𝒳' lblk hlblk rfl
  have he₁ : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
  exact restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn (hL.mul hL.pow) hMo he₁ hθ0 han
    (isLocal_levelZeroScaledCorrection chamberGamma w ρ _ L m Γ bL _ e α αχ m' 𝒳 b _ wl 𝒴 Λ 𝒳')
    (fun X ζ ζ' h ↦ isReadLocal_levelZeroScaledCorrection chamberGamma w ρ m Γ bL e α αχ hL hw.1
      hw.2.1 hw.2.2.1 hw.2.2.2 m' 𝒳 b _ wl 𝒴 Λ 𝒳' X ζ ζ' h.2.2)
    (lt_of_le_of_lt hfin ENNReal.ofReal_lt_top)
    (isGaugeCovariant_levelZeroScaledCorrection chamberGamma w ρ m Γ bL e α αχ hL hw.1 hw.2.1
      hw.2.2.1 hw.2.2.2 m' 𝒳 b _ wl 𝒴 Λ 𝒳' (L * L ^ 0) _)
    (isChargeConjugate_levelZeroScaledCorrection_antiperiodic w ρ m Γ bL e α hχ hL hMo hK'o h2L
      m' h𝒳c h𝒴c hΛc b _ wl 𝒳' _)
    (isLatticeCovariant_levelZeroScaledCorrection_spinGroup w ρ m Γ bL e α hχ hL hMo hK'o hw.1
      hw.2.1 hw.2.2.1 m' h𝒳c h𝒴c hΛc h𝒳'c hb _ wl _)
    (fun X ζ T hT ↦ repr_levelZeroScaledCorrection_eq_zero_of_card_ne chamberGamma w ρ _ _ L m Γ
      bL _ e α αχ m' 𝒳 b _ wl 𝒴 Λ 𝒳' X ζ T hT)

/-- **A real family of `K_k^{x,ℂ}` is the family of an element of `K_k^x` with the same norm
bound** (home: `ChamberScaledCorrectionMembership`, after `mk_mem_chamberRealActivitySpace`): if
the restriction of a family `F` of connection pairs to `R̃_k × 𝔛_k` lies in `K_k^{x,ℂ}`, its
extension is real for `𝐊 = conj ∘ map (chamberReality (γ₅ (i γ₂)))` and its norm on the domain is
at most `c`, then it is `E.1` for an `E ∈ K_k^x` whose norm on all of its domain is at most `c`
(`activityNorm_restrictFamily`). -/
theorem exists_mem_chamberRealActivitySpace_restrictFamily {n M K : ℕ} [NeZero n] [NeZero M]
    [NeZero K] [LinearOrder (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2))]
    {e ε α κ R₀ c : ℝ}
    {F : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (M * K))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hF : restrictFamily (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) F ∈
      chamberActivitySpace n (M * K) M K e ε α κ R₀)
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (extendFamily _ (restrictFamily (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) F)))
    (hfin : activityNorm (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K)
      (connectionDomain (ι := Fin 3) n (M * K) M R₀ α (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) F ≤ ENNReal.ofReal c) :
    ∃ E ∈ chamberRealActivitySpace n (M * K) M K e ε α κ R₀,
      E.1 = restrictFamily (connectionDomain (ι := Fin 3) n (M * K) M R₀ α
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) F ∧
      activityNorm (fun g : ActivityLeg (n * (M * K)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
        activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K) Set.univ
        E.1 ≤ ENNReal.ofReal c :=
  ⟨⟨_, hF.1⟩, mk_mem_chamberRealActivitySpace hF hr, rfl,
    (activityNorm_restrictFamily F).trans_le hfin⟩

/-- **The real-data clause of [NL1, prop:rgnl-scaled-correction] at `k = 0`, with the bound:
`E_0^* ∈ K_1^x`, `‖E_0^*‖_1^x ≤ e^{1/4-6ε}`** — PART (the first three assertions, l.12526–12532)
of the proposition (QED3.tex 31a47c5 l.12525–12544, at real data: `Γ = γ₅`, real `m'`;
l.12526–12532: "`E_k^*(m, 𝓔) ∈ K_{k+1}^{x,ℂ}`, `‖E_k^*(m, 𝓔)‖_{k+1}^x ≤ e^{1/4-6ε}`.
For real data its value belongs to `K_{k+1}^x`", proof l.12583–12585: "Charge and reality commute
with the real scaling. prop:rgnl-symmetries therefore gives `K_{k+1}^{x,ℂ}` membership and its
real subspace for real data"; `K_1^x` = the space of l.8611–8669 with the reality requirement
l.8665–8669 at level `1`). With the quantifiers and fixed data of
`exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace` at
`Γ = γ₅` (the matrix of RN1's reality map `ϰ = γ₅ 𝖢`) and a real mass `m̄' = m'`: there is ONE
ceiling `ē > 0` such that for every `0 < e ≤ ē` the restriction of `E_0^*` to the level-`1`
connection domain is the family of an element of `K_1^x` (`chamberRealActivitySpace`, the real
Banach space of `instCompleteSpaceChamberRealActivitySpace`) of norm `≤ e^{1/4-6ε}`. Proof: the
membership theorem at `Γ = γ₅` (`isHermitian_chamberGammaFive`, `chamberGammaFive_mul_self`,
`chamberGammaFive_mul_chamberGamma`), the reality clause
`isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrection_seam`,
`mk_mem_chamberRealActivitySpace`, and clause (c) of `exists_chargeCeiling_levelZeroFiniteBounds`
(`activityNorm_restrictFamily`). Every hypothesis is data (separate existence facts
`levelZeroScaledCorrectionMembership_data`, `exists_real_ne_zero_norm_le_levelZeroMassWindow`; a
joint-satisfiability witness outside the printed regime:
`exists_levelZeroScaledCorrection_mem_chamberRealActivitySpace_instance`; the closed instance of
the spec at a printed block factor: `exists_levelZeroScaledCorrection_spec_instance`). -/
theorem exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hw0 : ∀ i, 0 < w i)
    (hw6 : w (Fin.last 3) = 6) {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (L : ℕ) [NeZero L] (hL : Odd L)
    (hL5 : 5 ≤ L) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {bL : ℝ} (hbL : 0 < bL) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b) :
    ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∀ [NeZero M] (ε p : ℝ), 0 < ε → ε ≤ 1 / 200 →
    ∃ ē : ℝ, 0 < ē ∧ ∀ e : ℝ, 0 < e → e ≤ ē →
        ∀ (K' : ℕ) [NeZero K'] (m : ℝ), 0 ≤ m → 13 ≤ K' → Odd K' → ∀ α : ℝ, 0 ≤ α →
        ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        (∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) →
        ∀ m' : ℂ, ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) → starRingEnd ℂ m' = m' →
        ∀ [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
          [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
          {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))},
        (∀ X, X ∈ 𝒳 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒴 ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        (∀ X, X ∈ 𝒳' ↔ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
          (X : Set (Fin 3 → ZMod (L * K')))).Connected) →
        ∀ [Fact (0 < (-Real.log e) ^ p)]
          (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
          [Fact (∀ j, 0 < wl j)]
          [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
            (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))],
        (∀ g, wl g = activityLegWeight (e ^ (-1 / 4 : ℝ) / 4) (e ^ (-1 / 4 + ε) / 4) (ofLex g).1) →
        ∃ E ∈ chamberRealActivitySpace (L * L ^ 0) (M * K') M K' ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε θ
            κ ((L : ℝ) * M),
          E.1 = restrictFamily (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M ((L : ℝ) * M)
              θ (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 1)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 2)
              (connectionThreshold ((L : ℝ) ^ (1 / 2 : ℝ) * e) ε 3)
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
              (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
            (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast (L ^ 0 * (L * (M * K'))))
              (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m
              chamberGammaFive bL
              (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) e α
              αχ m' 𝒳 b ((-Real.log e) ^ p) wl 𝒴 Λ 𝒳') ∧
          activityNorm (fun g : ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M)
              (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ activityLegWeight
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
                (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex g).1) κ (size K') Set.univ
            E.1 ≤ ENNReal.ofReal (e ^ (1 / 4 - 6 * ε)) := by
  have hpow : ∀ᶠ M : ℕ in Filter.map (L ^ ·) atTop, ∃ j, 2 ≤ j ∧ M = L ^ j :=
    Filter.eventually_map.2 ((Filter.eventually_ge_atTop 2).mono fun j hj ↦ ⟨j, hj, rfl⟩)
  have hanti : ∀ μ, chamberGammaFive * chamberGamma μ * chamberGammaFive = -chamberGamma μ :=
    fun μ ↦ by
      rw [chamberGammaFive_mul_chamberGamma, Matrix.neg_mul, Matrix.mul_assoc,
        chamberGammaFive_mul_self, Matrix.mul_one]
  filter_upwards [
    exists_chargeCeiling_restrictFamily_levelZeroScaledCorrection_mem_chamberActivitySpace w ρ hρ
      hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 hb,
    exists_chargeCeiling_levelZeroFiniteBounds w ρ hρ hρ1 hw0 hw6 hκ L hL hL5 hLκ hbL hθ0 hθ1 b,
    hpow] with M hK hF hj
  intro _ ε p hε hε'
  obtain ⟨ē₁, hē₁, H₁⟩ := hK ε p hε hε'
  obtain ⟨ē₂, hē₂, H₂⟩ := hF ε p hε hε'
  obtain ⟨j, -, hMj⟩ := hj
  refine ⟨min ē₁ ē₂, lt_min hē₁ hē₂, fun e he he' K' _ m hm hK' hK'o α hα αχ hχ m' hm' hreal
    _ _ _ 𝒳 𝒴 Λ 𝒳' h𝒳c h𝒴c hΛc h𝒳'c _ wl _ _ hwl ↦ ?_⟩
  have hMo : Odd M := hMj ▸ hL.pow
  have h𝒳 : ∀ X ∈ 𝒳, X.Nonempty ∧ ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ by
    have hc := (h𝒳c X).1 hX
    obtain ⟨⟨x, hx⟩⟩ := hc.nonempty
    exact ⟨⟨x, Finset.mem_coe.1 hx⟩, hc⟩
  have h𝒴 : ∀ Y ∈ 𝒴, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (Y : Set (Fin 3 → ZMod (L * K')))).Connected := fun Y hY ↦ (h𝒴c Y).1 hY
  have h𝒳' : ∀ X ∈ 𝒳', ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected := fun X hX ↦ (h𝒳'c X).1 hX
  have hmem := H₁ e he (he'.trans (min_le_left _ _)) chamberGammaFive isHermitian_chamberGammaFive
    chamberGammaFive_mul_self hanti K' m hm hK' hK'o α hα αχ hχ m' hm' h𝒳c h𝒴c hΛc h𝒳'c wl hwl
  obtain ⟨lblk, hlblk⟩ := exists_lblk (L := L) (N := M * K') (K := L * K') (M := M) (κb := κb)
  have hfin := (H₂ e he (he'.trans (min_le_right _ _))).2.2.2 chamberGammaFive
    isHermitian_chamberGammaFive chamberGammaFive_mul_self hanti K' m hm hK' α hα αχ m' hm' 𝒳 h𝒳
    wl hwl h𝒴 hΛc h𝒳' lblk hlblk rfl
  exact exists_mem_chamberRealActivitySpace_restrictFamily hmem
    (isRealFamily_extendFamily_restrictFamily_levelZeroScaledCorrection_seam w ρ _ _ L m bL e α hχ
      hL hMo hK'o hreal 𝒳 b _ wl 𝒴 Λ 𝒳' _ _ _ _ _ _ _) hfin

/-- **A nonzero real mass of the level-zero window** (witness of the reality hypothesis
`m̄' = m'` of `exists_chargeCeiling_levelZeroScaledCorrection_mem_chamberRealActivitySpace`, with
its window `‖m'‖ ≤ 8 e^{3/4-8ε}`): for every charge `e > 0` and every `ε`, the real number
`m' = 8 e^{3/4-8ε}` is a nonzero real mass of norm `8 e^{3/4-8ε}`. -/
theorem exists_real_ne_zero_norm_le_levelZeroMassWindow {e : ℝ} (he : 0 < e) (ε : ℝ) :
    ∃ m' : ℂ, m' ≠ 0 ∧ starRingEnd ℂ m' = m' ∧ ‖m'‖ ≤ 8 * e ^ (3 / 4 - 8 * ε) := by
  have hw : 0 < 8 * e ^ (3 / 4 - 8 * ε) := mul_pos (by norm_num) (Real.rpow_pos_of_pos he _)
  refine ⟨((8 * e ^ (3 / 4 - 8 * ε) : ℝ) : ℂ), Complex.ofReal_ne_zero.2 hw.ne',
    Complex.conj_ofReal _, ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg hw.le]

/-- **Separate existence facts for the hypotheses of the membership beyond those of the norm and
holomorphy clauses** (NOT an instance: the facts are proved separately, at `L = 5`, `K' = 13`,
OUTSIDE the printed regime `L ≥ 4^8`, `L^{1/8-3ε̄/2} ≥ 2400`, `ℓ/L` admissible of l.11240,
l.9485, l.9479–9480; the polymer families `{{0}}` of `levelZeroChargeCeiling_data` do not satisfy
the theorem's `X ∈ 𝒳 ↔ Connected`; a closed instance at printed-regime data is owed, RV84 F1):
at every charge `e ≠ 0` the source's
antiperiodic character `α_χ = π/e` exists, `L = 5` carries a reflection eigenbasis, `K' = 13` is
odd with `K' ≥ 13`, and the wall-connected polymers of `(ℤ/5·13)³` form a family
(`exists_levelZeroScaledCorrection_latticeData`). -/
theorem levelZeroScaledCorrectionMembership_data {e : ℝ} (he : e ≠ 0) :
    (∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      ∀ ν, Complex.exp (Complex.I * e * αχ (Set.powersetCard.ofSingleton ν)) = -1) ∧
    (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5))) ℝ
      (blockAxialKernel (Fin 3) 5), IsReflectionEigenbasis b) ∧
    Odd 5 ∧ 5 ≤ 5 ∧ Odd 13 ∧ 13 ≤ 13 ∧
    ∃ 𝒳 : Finset (Finset (Fin 3 → ZMod (5 * 13))), ∀ X, X ∈ 𝒳 ↔
      ((cubeWallGraph (Fin 3) (ZMod (5 * 13))).induce
        (X : Set (Fin 3 → ZMod (5 * 13)))).Connected := by
  obtain ⟨-, -, -, -, -, hχ, hb, h5, -, h13, -, -, -, h𝒳⟩ :=
    exists_levelZeroScaledCorrection_latticeData he
  exact ⟨hχ, hb, h5, le_rfl, h13, le_rfl, h𝒳⟩

end LevelZeroMembership

end AbelianGauge
