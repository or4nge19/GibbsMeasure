/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeStep
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairNativeLevelZero
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerDensity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroNormaliser

/-!
# The top native density of the pair trajectory is the iterated box density of the fine weight

QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148), proof l.14191–14196:
"Starting from `y_0^x(A_0; a) = w_N(A_0 + a)`, iterate the displayed step with Fubini. This
gives eq:term-iterated-density, retaining the unnormalized factors `𝟙_{Box_j} dμ_I`." This file
iterates the integrated step for a family of densities indexed by the level on the sides of the
flow (a reduction of `exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides`),
and feeds it the NATIVE densities of the pair trajectory: the steps at the levels `≥ 1`
(`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral`), the level-zero
step (`exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral`) and the
normalised level-zero density
(`inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight_of_external_zero`).

* `AbelianGauge.exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides`.
* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower`.

## References

* QED3.tex 31a47c5: l.948–949, l.13377, l.13403–13431, l.13520–13540, l.13612–13613,
  l.14084–14095, l.14140–14148, l.14173–14196.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory ExteriorAlgebra LatticeGauge
  LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer CubicalCell Parametrix ChamberDirac Localization SimpleGraph Matrix
  ExteriorAlgebra.WeightedEven

/-- **REDUCTION of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148),
for a family of densities indexed by the level, each on its side of the flow.** PREMISES, named
first: `hstep` (the integrated step at the levels `≥ 1`, l.14175–14184: `F (i + 1)`, the density of
the level `i + 2` on its side `L (L^m K'_{i+2})`, read on a torus `S` presented as `L^m K'_{i+1}`,
is the box integral with radius `v̂_{K-(i+1)}^{p₀}` of `F i` on `L (L^m K'_{i+1})`), `hstep₀` (the
level-zero step, l.14185–14186: `F 0` read on a torus `S = L^m K'_0` is the box integral with
radius `v̂_K^{p₀}` of the family `G` of tori), `hY` (`G = c w_N` on the top torus of the tower,
l.14092–14095, with a constant `c ≠ 0`). A reduction is not a witness. WEAKER than the print, said
next: the existential charge ceiling asked of `e_{k_*}`; the hypotheses of prop:rgfl-scales
(l.13403–13431), `v_K > 0`, `m ≥ 1`, odd `L ≥ 13` with `L^{3/4} ≥ 8/3`; the stop level is written
`j + 1 = k_*`. CONCLUSION: for every `A ∈ Dom_{k_*}` on `L (L^m K'_{k_*})`,
`F j A = c Y_{k_*}((L^{k_*})^{1/2} A)`, the iterated box density with the radii
`v̂_{K-(k_*-1-i)}^{p₀}`. Proof:
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides` at the densities
divided by `c`; the side changes are transports of sides. -/
theorem exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ j, j + 1 = stopLevel L m r T K vK → Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē →
      ∀ (F : ∀ i : ℕ, (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (i + 1)))) (Fin 3) → ℝ) → ℂ)
        (G : ∀ (S : ℕ) [NeZero S], (LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ) → ℂ)
        (c : ℂ) (εv q Mf mf : ℝ) (a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) (Fin 3) → ℂ),
      c ≠ 0 →
      (∀ i, i + 2 ≤ j + 1 → ∀ (S : ℕ) [NeZero S]
          (hS : S = L ^ m * chamberFlowSide L m T K (i + 1))
          (hS' : S = L * (L ^ m * chamberFlowSide L m T K (i + 1 + 1)))
          (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
        B ∈ chamberPhotonDomain L (i + 1 + 1) S (L ^ (i + 1 + 1)) rfl (L ^ m)
            (Real.exp (-depthLogCharge L vK (K - (i + 1 + 1)))) ε α →
        F (i + 1) (linkTransport hS' B) =
          ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - (i + 1)) ^ p0))
            (depthLogCharge L vK (K - (i + 1)) ^ p0),
          F i (chamberBlockField L (L ^ m * chamberFlowSide L m T K (i + 1)) (i + 1) bE
            (linkTransport hS B) ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ (S : ℕ) [NeZero S] (_hS : S = L ^ m * chamberFlowSide L m T K 0)
          (hS' : S = L * (L ^ m * chamberFlowSide L m T K (0 + 1)))
          (hT : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
          (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
        B ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
            (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
        F 0 (linkTransport hS' B) = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc
            (-(depthLogCharge L vK K ^ p0)) (depthLogCharge L vK K ^ p0),
          G _ (linkTransport hT (chamberBlockField L S 0 bE B ζ))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ B, c⁻¹ * G (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1)) B =
        fineWeight (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))) γ w ρ εv q Mf mf
          ((fun l ↦ (B l : ℂ)) + a)) →
      ∀ A ∈ chamberPhotonDomain L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (L ^ (j + 1)) rfl (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
      F j A =
        c * towerFineDensity L γ w ρ bE (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εv q Mf mf a
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides
    γ w ρ L hL hL13 hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK j hj hstop F G c εv q Mf mf a hc hstep
    hstep₀ hY A hA ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK
  have hside : ∀ i, i < j + 1 → L ^ m * chamberFlowSide L m T K i =
      L * (L ^ m * chamberFlowSide L m T K (i + 1)) := by
    intro i hi
    have h := hdat.2.2.1 i (by omega)
    rw [chamberFlowSide_eq_mul_succ h.1 h.2]
    ring
  have hS := towerSize_eq_pow_mul_chamberFlowSide_of_lt hL hL13 hvK hscale h31 hT hK (j + 1) hj
  have h0 : 0 < j + 1 := Nat.succ_pos j
  obtain ⟨Fs, hFs⟩ : ∃ Fs : ℕ → ∀ S : ℕ, (LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ) → ℂ,
      ∀ i S B, Fs i S B = if h : S = L * (L ^ m * chamberFlowSide L m T K (i + 1)) then
        F i (linkTransport h B) else 0 :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hend : ∀ i, j = i → ∀ (S : ℕ) (h₁ : S = L ^ m * chamberFlowSide L m T K i)
      (h₂ : S = L * (L ^ m * chamberFlowSide L m T K (j + 1)))
      (X : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      Fs i (L ^ m * chamberFlowSide L m T K i) (linkTransport h₁ X) =
        F j (linkTransport h₂ X) := by
    intro i hi S h₁ h₂ X
    subst hi
    rw [hFs, dite_eq_left (h₁.symm.trans h₂), linkTransport_linkTransport]
  have hstepS : ∀ i, 1 ≤ i → i ≤ j →
      ∀ B : LatticeLink (Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K i)) (Fin 3) → ℝ,
      B ∈ chamberPhotonDomain L (i + 1) (L ^ m * chamberFlowSide L m T K i) (L ^ (i + 1)) rfl
          (L ^ m) (Real.exp (-depthLogCharge L vK (K - (i + 1)))) ε α →
      Fs i (L ^ m * chamberFlowSide L m T K i) B =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - i) ^ p0))
          (depthLogCharge L vK (K - i) ^ p0),
        Fs (i - 1) (L * (L ^ m * chamberFlowSide L m T K i))
          (chamberBlockField L (L ^ m * chamberFlowSide L m T K i) i bE B ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro i hi1 hi2 B hB
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hk := hside (k + 1) (by omega)
    rw [hFs, dite_eq_left hk, Nat.add_sub_cancel k 1, hstep k (by omega) _ rfl hk B hB]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun ζ _ ↦ ?_
    rw [hFs, dite_eq_left rfl, linkTransport_self, linkTransport_self]
  have hstep₀S : ∀ (S : ℕ) [NeZero S] (hS : S = L ^ m * chamberFlowSide L m T K 0)
      (hT : L * S = L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)))
      (B : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      B ∈ chamberPhotonDomain L (0 + 1) S (L ^ (0 + 1)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (0 + 1)))) ε α →
      Fs 0 S B = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK K ^ p0))
          (depthLogCharge L vK K ^ p0),
        G _ (linkTransport hT (chamberBlockField L S 0 bE B ζ))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro S _ hS hT B hB
    have hS' := hS.trans (hside 0 h0)
    rw [hFs, dite_eq_left hS']
    exact hstep₀ S hS hS' hT B hB
  have hFcongr : ∀ (i i' : ℕ), i = i' → ∀ (S₀ S S' : ℕ) (h : S₀ = S) (h' : S₀ = S')
      (X : LatticeLink (Fin 3 → ZMod S₀) (Fin 3) → ℝ),
      Fs i S (linkTransport h X) = Fs i' S' (linkTransport h' X) := by
    intro i i' hi S₀ S S' h h' X
    subst hi h h'
    rfl
  have hGcongr : ∀ (S S' : ℕ) [NeZero S] [NeZero S'] (h : S = S')
      (X : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ), G S X = G S' (linkTransport h X) := by
    intro S S' _ _ h X
    subst h
    rw [linkTransport_self]
  have hdom : ∀ (k k' : ℕ), k = k' → ∀ (S S' : ℕ) [NeZero S] [NeZero S'] (h : S = S')
      (X : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
      X ∈ chamberPhotonDomain L k S (L ^ k) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - k))) ε α →
      linkTransport h X ∈ chamberPhotonDomain L k' S' (L ^ k') rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - k'))) ε α := by
    intro k k' hk S S' _ _ h X hX
    subst hk h
    rw [linkTransport_self]
    exact hX
  have hmain := H m r T K vK hm hvK hscale h31 hT hK (j + 1) hj hstop
    (fun d ↦ chamberPhotonDomain L (j + 1 - d)
      (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) d) (L ^ (j + 1 - d)) rfl
      (L ^ m) (Real.exp (-depthLogCharge L vK (K - (j + 1 - d)))) ε α)
    (fun d ↦ depthLogCharge L vK (K - (j + 1 - 1 - d)) ^ p0) (fun _ ↦ rfl) (fun _ ↦ rfl) hS
    (fun d B ↦ c⁻¹ * Fs (j + 1 - 1 - d) (L ^ m * chamberFlowSide L m T K (j + 1 - 1 - d)) B)
    (fun d B ↦ c⁻¹ *
      Fs (j + 1 - 1 - d - 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1 - 1 - d))) B)
    (fun d B ↦ c⁻¹ * G (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) d) B)
    εv q Mf mf a
    (fun d hd hd1 A' hA' ↦ by
      rw [integral_const_mul]
      have hB := hdom (j + 1 - d) (j + 1 - 1 - d + 1) (by omega) _ _ (hS d hd) A' hA'
      exact congrArg (fun x ↦ c⁻¹ * x) (hstepS (j + 1 - 1 - d) (by omega) (by omega) _ hB))
    (fun d hd hd' X ↦ by
      exact congrArg (fun x ↦ c⁻¹ * x) (hFcongr _ _ (by omega) _ _ _ _ _ X))
    (fun d hd hd1 A' hA' ↦ by
      rw [integral_const_mul]
      have h0d : j + 1 - 1 - d = 0 := by omega
      have hS0 : towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) d =
          L ^ m * chamberFlowSide L m T K 0 := by
        rw [hS d hd, h0d]
      have hT0 : L * towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) d =
          L ^ 0 * (L * (L ^ m * chamberFlowSide L m T K 0)) := by
        rw [hS0]
        ring
      have hA2 := hdom (j + 1 - d) (0 + 1) (by omega) _ _ rfl A' hA'
      rw [linkTransport_self] at hA2
      have h2 := hstep₀S _ hS0 hT0 A' hA2
      have hbox : ∀ n n' : ℕ, n = n' → ∀ f : ((Fin 3 → ZMod (towerSize L
          (L * (L ^ m * chamberFlowSide L m T K (j + 1))) d)) × κb ⊕ NoncentralFace (Fin 3) L
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) d) → ℝ) → ℂ,
          ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - n) ^ p0))
            (depthLogCharge L vK (K - n) ^ p0), f ζ ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
          ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-(depthLogCharge L vK (K - n') ^ p0))
            (depthLogCharge L vK (K - n') ^ p0), f ζ ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
        intro n n' h f
        subst h
        rfl
      refine congrArg (fun x ↦ c⁻¹ * x) ?_
      rw [hFcongr (j + 1 - 1 - d) 0 h0d _ _ _ (hS d hd) rfl A', linkTransport_self]
      exact h2.trans ((setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
        fun ζ _ ↦ (hGcongr _ _ hT0 _).symm).trans (hbox 0 (j + 1 - 1 - d) h0d.symm _)))
    (fun B _ ↦ by
      exact hY B)
    h0 A hA
  beta_reduce at hmain
  rw [hend (j + 1 - 1 - 0) (by omega) _ (hS 0 h0) rfl A] at hmain
  exact (inv_mul_eq_iff_eq_mul₀ hc).1 hmain

/-- WEAKER THAN THE PRINT, said first. The print's iteration (l.14191–14196): "Starting from
`y_0^x(A_0; a) = w_N(A_0 + a)`, iterate the displayed step with Fubini. This gives
eq:term-iterated-density, retaining the unnormalized factors `𝟙_{Box_j} dμ_I`, and proves
continuity." Here: only the identity at the zero external field `𝒞 = 0` (the external connection
of the fine weight is the seam field `A_χ` of the character `π/e_0`); the external families `𝔓_i`
of the levels `i ≥ 1` are PARAMETERS vanishing at the zero connection (l.13612–13613) and the
level-zero family is `0` (l.13520); the masses and vacua are the produced ones from
`(m_in, ε_in^v)`, with the window `|m_i| ≤ e_i^{3/4-8ε}` below the stop a PREMISE; the trajectory
is that of `chamberFlowPairActivity` (truncated step maps); the fine weight is the carrier's
`fineWeight`, normalised at the periodic free operator, so the identity carries the constant
`c = det 𝒟_M[1] / det 𝒟_M[e^{i e_0 A_χ}]` (the print's `w_N` divides by the antiperiodic free
determinant, l.948–949, l.14086–14089); the continuity clause is not stated. The frame: `p₀` fixed
before the threshold on `m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of
prop:rgfl-scales; the stop level is written `j + 1 = k_*`. The tower reduction is used through
`exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides` and the normalised
level-zero density, not through
`exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides_levelZero`, which binds
the reference mass `μ` before its ceiling `ē` while along the trajectory `μ = m̄_K` depends on
`m̄` and `K`.

**The top native density of the pair trajectory is `c` times the iterated box density of the fine
weight** (QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density l.14140–14148 at `𝒞_* = 0`,
proof l.14173–14196): at the stop `j + 1 = k_*`, for every `A ∈ Dom_{k_*}` on `L (L^m K'_{k_*})`,
the native density of level `k_*` (reference mass `L^{k_*} m̄_K`, charge `e_{k_*}`, character
`π/e_{k_*}`, the produced vacuum and mass of level `k_*`, the family `𝔓_{k_*}` and the pair
activity `𝓔_{k_*}`, at the zero external connection) equals `c` times the carrier's tower fine
density with the radii `v̂_{K-(k_*-1-i)}^{p₀}`, the vacuum `ε_in^v`, the charge `e_0`, the mass
`M_f = ρ/2 Σ_i w_i + m̄_K`, the mass `m_in` and the external field `A_χ`, at `(L^{k_*})^{1/2} A`.
The family fed to the reduction: `F i` is the native density of level `i + 1` on its side
`L (L^m K'_{i+1})`, `G` the Berezin integral of the level-zero density; the premises of the
reduction are the two step statements as they stand. HYPOTHESES ON `L`: odd, and the
print's condition `c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) alone
(`four_pow_le_and_le_rpow_of_flowParameter`). -/
theorem exists_chargeCeiling_chamberTerminalDensity_flowPairNative_stop_eq_mul_tower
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
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ mIn εIn : ℝ, (∀ i < stopLevel L m r T K vK,
        |(chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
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
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (j + 1) : ℂ)
          ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (j + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1))) (𝔓 (j + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
            (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
            (j + 1)).1.1)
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
          (fun i ↦ depthLogCharge L vK (K - (j + 1 - 1 - i)) ^ p0) εIn
          (Real.exp (-depthLogCharge L vK K))
          (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
          (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
            (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
          (((L : ℝ) ^ (j + 1)) ^ (1 / 2 : ℝ) • A) := by
  have hL8 : 4 ^ 8 ≤ L := (four_pow_le_and_le_rpow_of_flowParameter hLfl).1
  have hL1 : 1 < L := by omega
  have hL13 : 13 ≤ L := by omega
  have hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ) := by
    have hL5' : (5 : ℝ) ≤ L := by exact_mod_cast (show 5 ≤ L by omega)
    have hL0 : (0 : ℝ) ≤ L := by positivity
    have key : ((L : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (L : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0]
      norm_num
    refine le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) ?_
    rw [key]
    have h125 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) hL5' 3
    norm_num at h125 ⊢
    linarith
  intro κd hκd1 hκd2 ε hε hεbar hα p0
  obtain ⟨ē₃, hē₃, H3⟩ := exists_chargeCeiling_eq_mul_towerFineDensity_of_levelStep_of_flowSides
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ L hL hL13 hL38 hε hεbar hα0 hα1 bE p0
  have E1 := (exists_chargeCeiling_chamberTerminalDensity_flowPairNative_succ_eq_setIntegral hρ
    hρ1 L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun _ h ↦ h p0
  have E2 := exists_chargeCeiling_chamberTerminalDensity_flowPairNative_one_eq_setIntegral hρ
    hρ1.le L hL hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα p0
  refine ((E1.and E2).and (eventually_ge_atTop 1)).mono fun m hm ↦ ?_
  obtain ⟨⟨⟨ē₁, hē₁, H1⟩, ⟨ē₂, hē₂, H2⟩⟩, hm1⟩ := hm
  refine ⟨min ē₁ (min ē₂ ē₃), lt_min hē₁ (lt_min hē₂ hē₃), fun r T K vK mbar hvK hr hscale h31
    hT hK hmbar hstop mIn εIn hμ 𝔓 h𝔓 j hj A hA ↦ ?_⟩
  have hstop₃ : Real.exp (-depthLogCharge L vK (K - (j + 1))) ≤ ē₃ := by
    rw [hj]
    exact hstop.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hnorm := inv_mul_berezin_chamberLevelZeroDensity_eq_fineWeight_of_external_zero ρ
    (depthMass L mbar K) hρ.le (depthMass_pos hL1 hmbar K)
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
    (Real.exp (-depthLogCharge L vK K)) (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K))
    εIn mIn (connectedPolymers (L * chamberFlowSide L m T K 0)) 0
  have hmain := H3 m r T K vK hm1 (zero_lt_one.trans_le hvK) hscale h31 hT hK j hj hstop₃
    (fun i B ↦ chamberTerminalDensity ρ ((L : ℝ) ^ (i + 1) * depthMass L mbar K) L (i + 1)
      (L * (L ^ m * chamberFlowSide L m T K (i + 1))) (L ^ (i + 1) * L ^ m) rfl
      (fun x ↦ cubeIndex (L ^ (i + 1) * L ^ m) (L * chamberFlowSide L m T K (i + 1)) x.1)
      (Real.exp (-depthLogCharge L vK (K - (i + 1)))) α
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (i + 1))))
      (chamberFlowPairVacuum ρ L m T K vK ε α κd bE mbar p0 mIn εIn (i + 1) : ℂ)
      ((chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn (i + 1)).1 : ℂ)
      (connectedPolymers (L * chamberFlowSide L m T K (i + 1))) (𝔓 (i + 1))
      (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0
        (fun n ↦ (chamberFlowPairProduced ρ L m T K vK ε α κd bE mbar p0 mIn n).1)
        (i + 1)).1.1)
      (extendFamily_mem_even_of_mem_chamberActivitySpace
        (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) B 0)
    (fun N _ Y ↦ berezin (Pi.basisFun ℂ ((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2))
      (WeightedEven.val _ 1 (chamberLevelZeroDensity ρ (depthMass L mbar K) N
        (Real.exp (-depthLogCharge L vK K))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)) (εIn : ℂ) (mIn : ℂ)
        (connectedPolymers (L * chamberFlowSide L m T K 0)) (fun _ _ ↦ 0) Y 0)))
    _ εIn (Real.exp (-depthLogCharge L vK K))
    (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin (2 + 2) → ℝ) i + depthMass L mbar K) mIn
    (chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
      (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))
    hnorm.1
    (fun i hi ↦ H1 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
      mIn εIn hμ 𝔓 h𝔓 i (by omega))
    (H2 r T K vK mbar hvK hr hscale h31 hT hK hmbar
      (hstop.trans ((min_le_right _ _).trans (min_le_left _ _))) mIn εIn hμ 𝔓 h𝔓)
    (fun B ↦ by
      have h := hnorm.2 B
      rw [zero_add (chamberSeamField
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (j + 1))
        (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK K)))] at h
      exact h)
    A hA
  exact hmain

end AbelianGauge
