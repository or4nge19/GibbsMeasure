/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepPhotonDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FlowLevelData
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScaleRanges
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalIterate

/-!
# The photon domains along the trajectory are preserved by the downward steps

The proof of thm:term-density (QED3.tex 31a47c5 l.14165–14198) begins: "The fixed charge choice
gives eq:photon-domain-small-charge at every scale. prop:photon-domain-preservation [...] preserves
`Dom_j` under each downward step with a box fluctuation. Induction therefore validates
eq:term-downward-recursion in every domain for the stated top field and boxes" (l.14166–14171).
This file states that sentence at the charges of the flow, `e_j = exp(-v̂_{K-j})`
(`e_{j+1} = √L e_j`, l.13421), the box radii `p_{0,j} = v̂_{K-j}^{p₀}` (l.6237–6238) and the
cube side `M = L^m`, on the sides of the tower of tori below the stop `t = k_*`
(`towerSize L N_t d` at the level `t - d`, `N_t = L (L^m K'_t)`), in the form of the premise `hP`
of `towerFineDensity_eq_of_integratedStep`, and applies it there:

* `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_of_eq`: the one step of
  prop:photon-domain-preservation at the printed radius with its data given by equations (the
  side `S = M K'`, the levels, the charges, the radius), so that the side of the tower can be used.
* `exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow`: THEOREM. The domains
  `Dom_{t-d}` of the flow on the tower are preserved by every downward step `d < t`.
* `exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow`: REDUCTION of
  eq:term-iterated-density (l.14140–14148) on the integrated steps and `y_0 = w_N` at the domains
  and radii of the flow, the domain preservation discharged.

No carrier statement is edited.

## References

* QED3.tex (31a47c5): thm:term-density (l.14140–14244); prop:photon-domain-preservation
  (l.6254–6270, proof l.6294–6324); eq:rgfl-scale-ranges (l.13410–13422).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

section TowerDomain

/-- **eq:photon-domain-preserved-one-step at the printed radius, with its data given by
equations** (QED3.tex 31a47c5 prop:photon-domain-preservation l.6254–6270, proof l.6294–6324,
with `Box_k` of radius `p_{0,k} = (-log e_k)^{p₀}`, l.6237–6238): there is a charge ceiling
`ē₀ > 0`, depending only on `(L, ε, α, b, p)`, such that for every charge `0 < e_k = q ≤ ē₀`, every
side `S` with `S = M K'`, `M ≥ 9`, `K' ≥ 13`, every level `k`, every `A' ∈ Dom_{k+1}` at the charge
`e_{k+1} = L^{1/2} q` on the side `S` and every `ζ ∈ Box_k` of radius `(-log q)^p`, the block field
`A_k(ζ) = A_k^min(A') + Sq_k ζ` lies in `Dom_k` on the side `L S`. The side, the two levels, the
exponent of the fine side, the two charges and the radius are variables tied by equations, so
that the statement applies on sides that are equal to `M K'` only propositionally (the tower of
tori). Proof: `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_neg_log` after
substituting the equations. -/
theorem exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_of_eq (L : ℕ)
    [NeZero L] (hL : Odd L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ)) {ε α : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p : ℝ) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ q : ℝ, 0 < q → q ≤ ē₀ →
      ∀ (M K' S k j j' n : ℕ) [NeZero M] [NeZero K'] [NeZero S] (e' q' R : ℝ),
        9 ≤ M → 13 ≤ K' → S = M * K' → j = k + 1 → j' = k → n = L * L ^ k →
        e' = (L : ℝ) ^ (1 / 2 : ℝ) * q → q' = q → R = (-Real.log q) ^ p →
      ∀ (hn : n * S = L ^ j * S) (A' : LatticeLink (Fin 3 → ZMod S) (Fin 3) → ℝ),
        A' ∈ chamberPhotonDomain L j S n hn M e' ε α →
      ∀ ζ ∈ Set.univ.pi fun _ : (Fin 3 → ZMod S) × κb ⊕ NoncentralFace (Fin 3) L S ↦
          Set.Icc (-R) R,
        chamberBlockField L S k bE A' ζ ∈
          chamberPhotonDomain L j' (L * S) (L ^ j') rfl M q' ε α := by
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_neg_log L hL hL38 hε hε' hα0
      hα1 bE p
  refine ⟨ē, hē, fun q hq hqē M K' S k j j' n _ _ _ e' q' R hM hK' hS hj hj' hnk he' hq' hR hn A'
    hA' ζ hζ ↦ ?_⟩
  subst S j j' n e' q' R
  exact (H q hq hqē).2 M _ K' hM hK' A' hA' ζ hζ

/-- GENERALISATION of `exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow` to
every level `t ≤ k_*` (QED3_supplement.tex 4c4750b l.4979–4981: `𝓕_k = 𝐓_{k-1} ⋯ 𝐓_0 𝓕_0` on
`Dom_k` at every level `k ≤ k_*(R)`), with the charge ceiling asked of `e_t`; the case `t = k_*`
is that statement. WEAKER than the print, said first: the existential charge ceiling `ē` asked of
the charge `e_t` (that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies it is not
shown); the hypotheses of prop:rgfl-scales (l.13403–13431: the scale condition, `v_K^r > 31 L + 16`,
`𝔫_0 ≤ 0`, `K > s_*`), `v_K > 0`, `m ≥ 1` and odd `L ≥ 13` with `L^{3/4} ≥ 8/3` are hypotheses.
GENERALISATION: the ceiling depends only on `(L, ε, α, b, p₀)`, so it is chosen before `m` and
the data; every exponent `p₀` of the radius.

ORDER OF THE BINDERS: the fixed parameters and `p₀`; the ceiling `ē`; the data `m, r, T, K, v_K`
with their hypotheses; a level `t ≤ k_*` and `e_t ≤ ē`; the depth
`d < t`, the field `A'` and the box point.

**The photon domains along the trajectory are preserved by every downward step** (QED3.tex
31a47c5 l.14166–14171 in the proof of thm:term-density, by prop:photon-domain-preservation
l.6254–6270 at "the fixed charge choice" `e_{j+1} = √L e_j`, l.13421): at a level
`t ≤ k_*`, on the tower of tori above the terminal side `N_t = L (L^m K'_t)` (the level `t - d` on
`towerSize L N_t d`), for every depth `d < t`, every `A' ∈ Dom_{t-d}` at the charge `e_{t-d}` and
every `ζ ∈ Box_{t-1-d}` of radius `p_{0,t-1-d} = v̂_{K-(t-1-d)}^{p₀}`, the block field
`A_{t-1-d}(ζ)` lies in `Dom_{t-d-1}` at the charge `e_{t-d-1}`, with cube side `L^m`. This is the
premise `hP` of `towerFineDensity_eq_of_integratedStep` at `Dom d = Dom_{t-d}` and
`r d = p_{0,t-1-d}`. Proof: `exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_of_eq`
at `q = e_{t-1-d} ≤ e_t ≤ ē` (`exp_neg_depthLogCharge_le`), `M = L^m ≥ 9`,
`K' = K'_{t-1-d} ≥ 13` and `towerSize L N_t d = L^m K'_{t-1-d}`
(`chamberFlowSide_data_of_stopDepth_lt`), `e_{t-d} = √L e_{t-1-d}`
(`exp_neg_depthLogCharge_succ_mul_sqrt`) and `-log e_j = v̂_{K-j}`. -/
theorem exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow_of_le (L : ℕ)
    [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t ≤ stopLevel L m r T K vK → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ d, d < t →
      ∀ A' ∈ chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α,
      ∀ ζ ∈ Set.univ.pi fun _ ↦
          Set.Icc (-(depthLogCharge L vK (K - (t - 1 - d)) ^ p0))
            (depthLogCharge L vK (K - (t - 1 - d)) ^ p0),
        chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
            (t - 1 - d) bE A' ζ ∈
          chamberPhotonDomain L (t - (d + 1))
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (d + 1))
            (L ^ (t - (d + 1))) rfl (L ^ m)
            (Real.exp (-depthLogCharge L vK (K - (t - (d + 1))))) ε α := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_of_eq L hL
    hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht hstop d hd A' hA' ζ hζ ↦ ?_⟩
  have hdat := chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK
  have htK : t ≤ K := ht.trans hdat.2.1
  have h2 : m + 2 ≤ T + (K - (t - 1 + 1)) := (hdat.2.2.1 (t - 1) (by omega)).2
  have hK' : 13 ≤ chamberFlowSide L m T K (t - 1 - d) := (hdat.2.2.2 _ (by omega)).2
  have hq : 0 < Real.exp (-depthLogCharge L vK (K - (t - 1 - d))) := Real.exp_pos _
  have hqē : Real.exp (-depthLogCharge L vK (K - (t - 1 - d))) ≤ ē :=
    (exp_neg_depthLogCharge_le (L := L) (vK := vK) (s := K - t)
      (t := K - (t - 1 - d)) (by omega) (by omega)).trans hstop
  have hM : 9 ≤ L ^ m := le_trans (by omega) (Nat.le_self_pow (by omega) L)
  have hS : towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d =
      L ^ m * chamberFlowSide L m T K (t - 1 - d) := by
    rw [towerSize_eq]
    simp only [chamberFlowSide]
    rw [← pow_add L m, ← pow_succ', ← pow_add, ← pow_add]
    congr 1
    omega
  have hn : L ^ (t - d) = L * L ^ (t - 1 - d) := by
    rw [show t - d = t - 1 - d + 1 by omega, pow_succ']
  have he' : Real.exp (-depthLogCharge L vK (K - (t - d))) =
      (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (t - 1 - d))) := by
    rw [show K - (t - 1 - d) = K - (t - d) + 1 by omega,
      ← exp_neg_depthLogCharge_succ_mul_sqrt (vK := vK) (NeZero.pos L) (K - (t - d)),
      Real.sqrt_eq_rpow]
    ring
  have hq' : Real.exp (-depthLogCharge L vK (K - (t - (d + 1)))) =
      Real.exp (-depthLogCharge L vK (K - (t - 1 - d))) := by
    rw [show t - (d + 1) = t - 1 - d by omega]
  have hR : depthLogCharge L vK (K - (t - 1 - d)) ^ p0 =
      (-Real.log (Real.exp (-depthLogCharge L vK (K - (t - 1 - d))))) ^ p0 := by
    rw [Real.log_exp, neg_neg]
  exact H _ hq hqē (L ^ m) (chamberFlowSide L m T K (t - 1 - d))
    (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) (t - 1 - d) (t - d)
    (t - (d + 1)) (L ^ (t - d)) _ _ _ hM hK' hS (by omega) (by omega) hn he' hq' hR rfl A' hA'
    ζ hζ

/-- WEAKER than the print, said first: the existential charge ceiling `ē` asked of the charge
`e_{k_*}` at the stop (that the print's `e √h ≤ ē₁ ≤ ē₀`, l.13380, l.13415, implies it is not
shown); the hypotheses of prop:rgfl-scales (l.13403–13431: the scale condition, `v_K^r > 31 L + 16`,
`𝔫_0 ≤ 0`, `K > s_*`), `v_K > 0`, `m ≥ 1` and odd `L ≥ 13` with `L^{3/4} ≥ 8/3` are hypotheses.
GENERALISATION: the ceiling depends only on `(L, ε, α, b, p₀)`, so it is chosen before `m` and
the data; every exponent `p₀` of the radius.

ORDER OF THE BINDERS: the fixed parameters and `p₀`; the ceiling `ē`; the data `m, r, T, K, v_K`
with their hypotheses; the stop level `t` with its equation `t = k_*` and `e_{k_*} ≤ ē`; the depth
`d < t`, the field `A'` and the box point.

**The photon domains along the trajectory are preserved by every downward step** (QED3.tex
31a47c5 l.14166–14171 in the proof of thm:term-density, by prop:photon-domain-preservation
l.6254–6270 at "the fixed charge choice" `e_{j+1} = √L e_j`, l.13421): below the stop
`t = k_*`, on the tower of tori above the terminal side `N_t = L (L^m K'_t)` (the level `t - d` on
`towerSize L N_t d`), for every depth `d < t`, every `A' ∈ Dom_{t-d}` at the charge `e_{t-d}` and
every `ζ ∈ Box_{t-1-d}` of radius `p_{0,t-1-d} = v̂_{K-(t-1-d)}^{p₀}`, the block field
`A_{t-1-d}(ζ)` lies in `Dom_{t-d-1}` at the charge `e_{t-d-1}`, with cube side `L^m`. This is the
premise `hP` of `towerFineDensity_eq_of_integratedStep` at `Dom d = Dom_{t-d}` and
`r d = p_{0,t-1-d}`. Proof: the case `t = k_*` of the `_of_le` form, by
`exists_chargeCeiling_mem_chamberPhotonDomain_chamberBlockField_of_eq`
at `q = e_{t-1-d} ≤ e_{k_*} ≤ ē` (`exp_neg_depthLogCharge_le`), `M = L^m ≥ 9`,
`K' = K'_{t-1-d} ≥ 13` and `towerSize L N_t d = L^m K'_{t-1-d}`
(`chamberFlowSide_data_of_stopDepth_lt`), `e_{t-d} = √L e_{t-1-d}`
(`exp_neg_depthLogCharge_succ_mul_sqrt`) and `-log e_j = v̂_{K-j}`. -/
theorem exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow (L : ℕ)
    [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L) (hL38 : (8 / 3 : ℝ) ≤ (L : ℝ) ^ (3 / 4 : ℝ))
    {ε α : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 200) (hα0 : 0 ≤ α) (hα1 : α < 1) {κb : Type*}
    [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p0 : ℝ) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (m r T K : ℕ) (vK : ℝ), 1 ≤ m → 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      ∀ t, t = stopLevel L m r T K vK → Real.exp (-depthLogCharge L vK (K - t)) ≤ ē →
      ∀ d, d < t →
      ∀ A' ∈ chamberPhotonDomain L (t - d)
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
          (L ^ (t - d)) rfl (L ^ m)
          (Real.exp (-depthLogCharge L vK (K - (t - d)))) ε α,
      ∀ ζ ∈ Set.univ.pi fun _ ↦
          Set.Icc (-(depthLogCharge L vK (K - (t - 1 - d)) ^ p0))
            (depthLogCharge L vK (K - (t - 1 - d)) ^ p0),
        chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
            (t - 1 - d) bE A' ζ ∈
          chamberPhotonDomain L (t - (d + 1))
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) (d + 1))
            (L ^ (t - (d + 1))) rfl (L ^ m)
            (Real.exp (-depthLogCharge L vK (K - (t - (d + 1))))) ε α := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow_of_le
    L hL hL13 hL38 hε hε' hα0 hα1 bE p0
  exact ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht ↦
    H m r T K vK hm hvK hscale h31 hT hK t ht.le⟩

/-- **REDUCTION of QED3.tex 31a47c5 thm:term-density, eq:term-iterated-density (l.14140–14148),
along the trajectory: the domain preservation discharged.** PREMISES, named first: `hIN` (the
integrated step at the levels `t - 1 - d ≥ 1`, l.14175–14181, in the shape of the frozen typing),
`hIN₀` (the level-zero integrated step that integrates the `192 n³` weighted chamber pairs,
l.14185–14186) and `hY₀` (`y_0 = w_N` on the fine level, l.14092–14095, l.14193), on an ABSTRACT
family `Y d` of densities on the tower sides; NOT the source statement: the identification of
`Y d` with the integrated density `y_{t-d}^x` of the trajectory at the level `t - d` (its coupling
maps the trajectory's, its vacuum with the box normalisation, l.14182–14184) is not stated here.
A reduction is not a witness.

WEAKER than the print, said next: the premises; the existential charge ceiling asked of
`e_{k_*}`; the hypotheses of prop:rgfl-scales (l.13403–13431), `v_K > 0`, `m ≥ 1`, odd `L ≥ 13`
with `L^{3/4} ≥ 8/3`. The domains `Dom d = Dom_{t-d}` (at the charge `e_{t-d}`, cube side `L^m`)
and the radii `p_{0,t-1-d} = v̂_{K-(t-1-d)}^{p₀}` are those of the flow, given by equations; the
premise `hP` of `towerFineDensity_eq_of_integratedStep` (the domain preservation, l.14166–14171)
is DISCHARGED by `exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow`.

ORDER OF THE BINDERS: the fixed parameters and `p₀`; the ceiling `ē` (before `m` and the data);
the data `m, r, T, K, v_K` and their hypotheses; the stop level `t` with its equation `t = k_*`
and `e_{k_*} ≤ ē`; the domain family and the radii with their equations; the density family `Y`,
the fine weight's data and the external field `a`; the premises `hIN`, `hIN₀`, `hY₀`.
CONCLUSION: for every terminal `A ∈ Dom_t`,
`Y_0(A) = Y_{t, N_t}((L^t)^{1/2} A)`, the iterated box density `towerFineDensity` of the print's
right side at the tower field of `A`. -/
theorem exists_chargeCeiling_towerFineDensity_eq_of_integratedStep_of_flow {s : Type*}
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
      ∀ (Y : ∀ d : ℕ, (LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)) (Fin 3) → ℝ) → ℂ)
        (εv q Mf mf : ℝ) (a : LatticeLink (Fin 3 → ZMod
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t)) (Fin 3) → ℂ),
      (∀ d, d + 1 < t → ∀ A' ∈ Dom d,
        Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          Y (d + 1) (chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) (t - 1 - d) bE A' ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ d, d + 1 = t → ∀ A' ∈ Dom d,
        Y d A' = ∫ ζ in Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
          Y (d + 1) (chamberBlockField L
            (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d) 0 bE A' ζ)
          ∂(Measure.pi fun _ ↦ gaussianReal 0 1)) →
      (∀ B ∈ Dom t, Y t B =
        fineWeight (ZMod.torusCast
          (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) t)) γ w ρ εv q Mf mf
          ((fun l ↦ (B l : ℂ)) + a)) →
      ∀ A ∈ Dom 0, Y 0 A = towerFineDensity L γ w ρ bE t
        (L * (L ^ m * chamberFlowSide L m T K t)) (fun j ↦ pb j) εv q Mf mf a
        (((L : ℝ) ^ t) ^ (1 / 2 : ℝ) • A) := by
  obtain ⟨ē, hē, H⟩ := exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow L hL
    hL13 hL38 hε hε' hα0 hα1 bE p0
  refine ⟨ē, hē, fun m r T K vK hm hvK hscale h31 hT hK t ht hstop Dom pb hDom hpb Y εv q Mf mf a
    hIN hIN₀ hY₀ ↦ ?_⟩
  have hP : ∀ d, d < t → ∀ A' ∈ Dom d, ∀ ζ ∈ Set.univ.pi fun _ ↦ Set.Icc (-pb d) (pb d),
      chamberBlockField L (towerSize L (L * (L ^ m * chamberFlowSide L m T K t)) d)
        (t - 1 - d) bE A' ζ ∈ Dom (d + 1) := by
    intro d hd A' hA' ζ hζ
    rw [hDom] at hA' ⊢
    rw [hpb] at hζ
    exact H m r T K vK hm hvK hscale h31 hT hK t ht hstop d hd A' hA' ζ hζ
  exact towerFineDensity_eq_of_integratedStep γ w ρ bE t
    (L * (L ^ m * chamberFlowSide L m T K t)) Y Dom pb εv q Mf mf a hIN hIN₀ hY₀ hP

end TowerDomain

/-! ### Axiom guards -/

/-- info: 'AbelianGauge.exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_chargeCeiling_mem_chamberPhotonDomain_towerBlockField_of_flow_of_le

end AbelianGauge
