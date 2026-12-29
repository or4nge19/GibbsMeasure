/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairTowerDomain

/-!
# The integrated densities of the trajectory on the tower: the side transport

QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148), proof l.14166–14198:
the integrated step `y_{k+1}^x(A') = ∫_{Box_k} y_k^x(A_k(ζ))` (eq:rgnl-integrated-step,
l.12709–12715; on the carrier `eventually_chamberTerminalDensity_succ_eq_setIntegral`, typed at
the coarse side `M K'` of the level `k + 1` and `L (M K')` of the level `k`) is iterated on the
tower of sides `towerSize L N_* d`. This file moves the densities from the sides of the integrated
step to the tower sides.

* `setIntegral_chamberBlockField_linkTransport`: the box integral of the block step commutes with
  the relabelling of the coarse side along `S = S'`.
* `towerFineDensity_eq_of_integratedStep_of_sideTransport`: REDUCTION of eq:term-iterated-density
  on the integrated step at the sides `S_d` of the step, the side change of the step's output,
  the level-zero step and `y_0 = w_N`; the tower densities are the step-side densities read
  through `linkTransport`.
* `towerSize_eq_pow_mul_chamberFlowSide_of_lt`: along the flow, the tower side of the level
  `k_* - d` is the step side `L^m K'_{k_*-1-d}`.
* `exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides`: the same REDUCTION
  along the flow, with the domain preservation discharged.
-/

@[expose] public section

open Finset Filter Topology MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

/-- **The block step commutes with the relabelling of the coarse side** (the side transport of
eq:rgnl-integrated-step, l.12709–12715): for `S = S'`, the box integral of `Z` at the block field
`A_k^min(A') + Sq_k ζ` on the side `S`, moved to `L S'`, is the box integral at the block field of
`A'` moved to `S'`. -/
theorem setIntegral_chamberBlockField_linkTransport (L : ℕ) [NeZero L] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) {S S' : ℕ} [NeZero S] [NeZero S']
    (h : S = S') (k : ℕ) (r : ℝ) (Z : (LatticeLink (Fin 3 → ZMod (L * S')) (Fin 3) → ℝ) → ℂ)
    (A' : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ) :
    ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r) r,
        Z (linkTransport (congrArg (fun x ↦ L * x) h) (chamberBlockField L S k bE A' ζ))
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) =
      ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r) r,
        Z (chamberBlockField L S' k bE (linkTransport h A') ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
  subst S'
  rfl

/-- **REDUCTION of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148),
with the densities of the levels on the sides of the integrated step.** PREMISES, named first:
`hIN` (the integrated step at the levels `t - 1 - d ≥ 1`, l.14175–14181, in the shape of
`eventually_chamberTerminalDensity_succ_eq_setIntegral`: the density `Z d` of the level `t - d` on
the side `S_d`, the density `W d` of the level `t - 1 - d` on the side `L S_d`); `hW` (the side
change of the step's output: `W d` and `Z (d + 1)`, read on the tower side of the level `t - 1 - d`,
agree; l.14185–14186: "Its coupling maps are the actual trajectory maps, and its vacuum includes
the box normalization"); `hIN₀` (the level-zero step,
l.14185–14186); `hY₀` (`y_0 = w_N`, l.14092–14095); `hP` (the domain preservation,
l.14166–14171). NOT the source statement: `Z`, `W`, `V` are abstract; their identification with
the integrated densities `y_j^x` of the trajectory (coupling maps, vacuum with the box
normalisation, l.14182–14184) is not stated here. A reduction is not a witness. COMPILED: the
tower densities are `Z d` read through `linkTransport` along `towerSize L N d = S_d` for `d < t`
and `V t` at the fine level; the transport of the block step and of its box integral to the tower
sides (`setIntegral_chamberBlockField_linkTransport`). CONCLUSION: for `t > 0` and every terminal
`A ∈ Dom 0`, `Z_0(A) = Y_{t, N}((L^t)^{1/2} A)`, the iterated box density `towerFineDensity`. -/
theorem towerFineDensity_eq_of_integratedStep_of_sideTransport {s : Type*} [DecidableEq s]
    [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L]
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (t N : ℕ) [NeZero N] (Sf : ℕ → ℕ) [∀ d, NeZero (Sf d)]
    (hS : ∀ d, d < t → towerSize L N d = Sf d)
    (Z : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (Sf d)) (Fin 3) → ℝ) → ℂ)
    (W : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (L * Sf d)) (Fin 3) → ℝ) → ℂ)
    (V : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ) → ℂ)
    (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ))
    (r : ℕ → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin 3 → ZMod (towerSize L N t)) (Fin 3) → ℂ)
    (hIN : ∀ d (hd : d < t), d + 1 < t → ∀ A' ∈ Dom d,
      Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        W d (chamberBlockField L (Sf d) (t - 1 - d) bE (linkTransport (hS d hd) A') ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hW : ∀ d (hd : d < t) (hd' : d + 1 < t)
      (X : LatticeLink (Fin 3 → ZMod (towerSize L N (d + 1))) (Fin 3) → ℝ),
      W d (linkTransport (congrArg (fun x ↦ L * x) (hS d hd)) X) =
        Z (d + 1) (linkTransport (hS (d + 1) hd') X))
    (hIN₀ : ∀ d (hd : d < t), d + 1 = t → ∀ A' ∈ Dom d,
      Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
        V (d + 1) (chamberBlockField L (towerSize L N d) 0 bE A' ζ)
        ∂(Measure.pi fun _ ↦ gaussianReal 0 1))
    (hY₀ : ∀ B ∈ Dom t, V t B =
      fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m ((fun l ↦ (B l : ℂ)) + a))
    (hP : ∀ d, d < t → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
      chamberBlockField L (towerSize L N d) (t - 1 - d) bE A' ζ ∈ Dom (d + 1)) :
    ∀ h0 : 0 < t, ∀ A ∈ Dom 0, Z 0 (linkTransport (hS 0 h0) A) =
      towerFineDensity L γ w ρ bE t N (fun j ↦ r j) εv q M m a
        (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  intro h0 A hA
  have hY : ∀ d (hd : d < t) (B : LatticeLink (Fin 3 → ZMod (towerSize L N d)) (Fin 3) → ℝ),
      (if h : d < t then Z d (linkTransport (hS d h) B) else V d B) =
        Z d (linkTransport (hS d hd) B) := fun d hd B ↦ by
    simp only [hd, ↓reduceDIte]
  have h1 : ∀ d, d + 1 < t → ∀ A' ∈ Dom d,
      (if h : d < t then Z d (linkTransport (hS d h) A') else V d A') =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
          (if h : d + 1 < t then Z (d + 1) (linkTransport (hS (d + 1) h)
              (chamberBlockField L (towerSize L N d) (t - 1 - d) bE A' ζ))
            else V (d + 1) (chamberBlockField L (towerSize L N d) (t - 1 - d) bE A' ζ))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro d hd' A' hA'
    have hd : d < t := by omega
    rw [hY d hd A', hIN d hd hd' A' hA',
      ← setIntegral_chamberBlockField_linkTransport L bE (hS d hd) (t - 1 - d) (r d) (W d) A']
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun ζ _ ↦ ?_
    simp only [hd', ↓reduceDIte]
    exact hW d hd hd' _
  have h2 : ∀ d, d + 1 = t → ∀ A' ∈ Dom d,
      (if h : d < t then Z d (linkTransport (hS d h) A') else V d A') =
        ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-r d) (r d),
          (if h : d + 1 < t then Z (d + 1) (linkTransport (hS (d + 1) h)
              (chamberBlockField L (towerSize L N d) 0 bE A' ζ))
            else V (d + 1) (chamberBlockField L (towerSize L N d) 0 bE A' ζ))
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1) := by
    intro d hdt A' hA'
    have hd : d < t := by omega
    have hn : ¬ d + 1 < t := by omega
    rw [hY d hd A', hIN₀ d hd hdt A' hA']
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc)
      fun ζ _ ↦ ?_
    simp only [hn, ↓reduceDIte]
  have h3 : ∀ B ∈ Dom t, (if h : t < t then Z t (linkTransport (hS t h) B) else V t B) =
      fineWeight (ZMod.torusCast (towerSize L N t)) γ w ρ εv q M m ((fun l ↦ (B l : ℂ)) + a) :=
    fun B hB ↦ by
      simp only [lt_irrefl, ↓reduceDIte]
      exact hY₀ B hB
  have key := towerFineDensity_eq_of_integratedStep γ w ρ bE t N
    (fun d B ↦ if h : d < t then Z d (linkTransport (hS d h) B) else V d B) Dom r εv q M m a
    h1 h2 h3 hP A hA
  exact (hY 0 h0 A).symm.trans key

/-- **Along the flow, the tower side of the level `k_* - d` is the side of the integrated step**
(QED3.tex 31a47c5 prop:rgfl-scales l.13403–13431, the sides `L^m K'_j` of the levels): for odd
`L ≥ 13` and the hypotheses of prop:rgfl-scales at `v_K > 0`, at the stop `t = k_*` and every
`d < t`, `towerSize L N_t d = L^m K'_{t-1-d}` with `N_t = L (L^m K'_t)`. -/
theorem towerSize_eq_pow_mul_chamberFlowSide_of_lt {L : ℕ} (hL : Odd L) (hL13 : 13 ≤ L)
    {m r T K : ℕ} {vK : ℝ} (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    (hK : stopDepth L m r T vK < K) :
    ∀ t, t = stopLevel L m r T K vK → ∀ d, d < t →
      towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d =
        L ^ m * chamberFlowSide L m T K (t - 1 - d) := by
  intro t ht d hd
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK
  rw [← ht] at hdat
  have htK : t ≤ K := hdat.2.1
  have h2 : m + 2 ≤ T + (K - (t - 1 + 1)) := (hdat.2.2.1 (t - 1) (by omega)).2
  rw [towerSize_eq]
  simp only [chamberFlowSide]
  rw [← pow_add L m, ← pow_succ', ← pow_add, ← pow_add]
  congr 1
  omega

/-- **REDUCTION of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148),
along the trajectory, with the densities on the sides of the integrated step.** PREMISES, named
first: `hIN` (the integrated step at the levels `t - 1 - d ≥ 1`, l.14175–14181: the density `Z d`
of the level `t - d` on the side `L^m K'_{t-1-d}` of the frozen typing, the density `W d` of the
level `t - 1 - d` on the side `L (L^m K'_{t-1-d})`), `hW` (the side change of the step's output,
l.14182–14184), `hIN₀` (the level-zero step, l.14185–14186), `hY₀` (`y_0 = w_N`, l.14092–14095);
the side equations `hS` (a theorem: `towerSize_eq_pow_mul_chamberFlowSide_of_lt`). NOT the source
statement: the identification of `Z`, `W`, `V` with the integrated densities of the trajectory
(coupling maps, vacuum with the box normalisation, l.14182–14184) is not stated here. A reduction is
not a witness. WEAKER than the print, said next: the existential charge ceiling asked of
`e_{k_*}`; the hypotheses of prop:rgfl-scales (l.13403–13431), `v_K > 0`, `m ≥ 1`, odd `L ≥ 13`
with `L^{3/4} ≥ 8/3`. DISCHARGED: the domain preservation `hP` (l.14166–14171) by
`exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow`; the transport of the step
sides to the tower sides (`towerFineDensity_eq_of_integratedStep_of_sideTransport`).

ORDER OF THE BINDERS: the fixed parameters and `p₀`; the ceiling `ē` (before `m` and the data);
the data `m, r, T, K, v_K` and their hypotheses; the stop level `t = k_*` and `e_{k_*} ≤ ē`; the
domains and radii with their equations; the side equations; the densities `Z, W, V`, the fine
weight's data and `a`; the premises. CONCLUSION: for `t > 0` and every terminal `A ∈ Dom_t`,
`Z_0(A) = Y_{t, N_t}((L^t)^{1/2} A)` with `Z_0` read through the side equation. -/
theorem exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flowSides {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t = stopLevel L m r T K vK → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ (Dom : ∀ d : ℕ, Set (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ))
        (pb : ℕ → ℝ),
      (∀ d, Dom d = chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α) →
      (∀ d, pb d = depthLogCharge L vK (K - (t - 1 - d)) ^ p0) →
      ∀ (hS : ∀ d, d < t → towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d =
          L ^ m * chamberFlowSide L m T K (t - 1 - d))
        (Z : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (L ^ m * chamberFlowSide L m T K (t - 1 - d))) (Fin 3) → ℝ) → ℂ)
        (W : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (L * (L ^ m * chamberFlowSide L m T K (t - 1 - d)))) (Fin 3) → ℝ) → ℂ)
        (V : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ) → ℂ)
        (εv q Mf mf : ℝ) (a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t)) (Fin 3) → ℂ),
      (∀ d (hd : d < t), d + 1 < t → ∀ A' ∈ Dom d,
        Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          W d (chamberBlockField L (L ^ m * chamberFlowSide L m T K (t - 1 - d)) (t - 1 - d) bE
            (linkTransport (hS d hd) A') ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ d (hd : d < t) (hd' : d + 1 < t) (X : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (d + 1))) (Fin 3) → ℝ),
        W d (linkTransport (congrArg (fun x ↦ L * x) (hS d hd)) X) =
          Z (d + 1) (linkTransport (hS (d + 1) hd') X)) →
      (∀ d (hd : d < t), d + 1 = t → ∀ A' ∈ Dom d,
        Z d (linkTransport (hS d hd) A') = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          V (d + 1) (chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) 0 bE A' ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ B ∈ Dom t, V t B =
        fineWeight (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t)) γ w ρ εv q Mf mf
          ((fun l ↦ (B l : ℂ)) + a)) →
      ∀ h0 : 0 < t, ∀ A ∈ Dom 0, Z 0 (linkTransport (hS 0 h0) A) =
        towerFineDensity L γ w ρ bE t (L * (L ^ m * chamberFlowSide L m T K t))
          (fun j ↦ pb j) εv q Mf mf a (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow L hL
    hL13 hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht hstop Dom pb hDom hpb hS Z W V εv q
    Mf mf a hIN hW hIN₀ hY₀ ↦ ?_⟩
  have hP : ∀ d, d < t → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
      chamberBlockField L (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
        (t - 1 - d) bE A' ζ ∈ Dom (d + 1) := by
    intro d hd A' hA' ζ hζ
    rw [hDom] at hA' ⊢
    rw [hpb] at hζ
    exact H m r T K vK hm hvK hscale h31 hT hK t ht hstop d hd A' hA' ζ hζ
  exact towerFineDensity_eq_of_integratedStep_of_sideTransport γ w ρ L bE t
    (L * (L ^ m * chamberFlowSide L m T K t))
    (fun d ↦ L ^ m * chamberFlowSide L m T K (t - 1 - d)) hS Z W V Dom pb εv q Mf mf a hIN hW
    hIN₀ hY₀ hP

end AbelianGauge
