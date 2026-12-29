/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMarkedPolymerBound
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermMembership
public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminantLocal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedMembership
public import GibbsMeasure.Model.ChamberDirac.DeterminantSmallFieldGain
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# The analyticity in the mark of the determinant part of the one-cell logarithm

QED3.tex 31a47c5 l.17963–17969: "`𝔓_j(X, ·)` is analytic on `𝔛_j`"; used at one cell for the
probe `t ĉ_c` in one complex variable (prop:interacting-one-cell, l.18198–18200: analytic on
`|t| < t_x^+`), by the Cauchy estimate l.18415–18420 and the Schwarz step l.19192–19193 on the
closed disc `|t| ≤ t_x`. At the carrier objects the level spaces are the open sup balls
`{L^j ‖A‖_∞ < rad_j}` inside the input balls `e_j^{-1+ε}`
(`isLocallyGaugeBounded_of_forall_norm_le`: `𝒢_k ⊆ G̃_k`, l.8490–8492), where every `E^d_j(X, ·)` is
complex differentiable (`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`), hence
analytic by Osgood's lemma
(`DifferentiableOn.analyticOnNhd_of_finiteDimensional`).

* `Extraction.analyticOnNhd_accumulatedDeterminant_of_le`: the analyticity of the accumulated
  activities with its hypotheses asked only below a level `k`.
* `exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides`: every `𝔓_k(X, ·)` is
  analytic on the open sup ball `{L^k ‖A‖_∞ < rad_k}`, at every cube side and every sequence of
  torus sides with the side relations (the sides as binders); the flow's side data
  `chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le`.
* `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul`: `t ↦ ∑_X 𝔓_k(X, t ĉ)` is
  analytic on the open disc `|t| < ρ_x`, for every radius `ρ_x` with `ρ_x L^k |ĉ| ≤ rad_k` (its
  corollary at the flow sides).
-/

@[expose] public section

noncomputable section

open Finset Set SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff

namespace AbelianGauge.Extraction

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **The accumulated activities are analytic, with the hypotheses below a level** (QED3.tex
31a47c5 l.17963–17964, l.17968–17969), the form of `analyticOnNhd_accumulatedDeterminant` that
asks the analyticity of `E_j^d(X, ·)`, `X ∈ 𝒳_j`, and of the scaling only for `j < k`: then every
`𝔓_j(X, ·)`, `j ≤ k`, is analytic on `𝔛_j`. -/
theorem analyticOnNhd_accumulatedDeterminant_of_le [∀ j, NormedSpace ℂ (A j)]
    (𝒳 : ∀ j, Finset (Finset (C j))) (cls : ∀ j, Finset (C j) → Finset (C (j + 1)))
    (scale : ∀ j, A (j + 1) → A j) (Ed : ∀ j, Finset (C j) → A j → ℂ) (𝔛 : ∀ j, Set (A j))
    (k : ℕ) (hEd : ∀ j < k, ∀ X ∈ 𝒳 j, AnalyticOnNhd ℂ (Ed j X) (𝔛 j))
    (hs : ∀ j < k, AnalyticOnNhd ℂ (scale j) (𝔛 (j + 1)))
    (hmaps : ∀ j < k, MapsTo (scale j) (𝔛 (j + 1)) (𝔛 j)) :
    ∀ j ≤ k, ∀ X, AnalyticOnNhd ℂ (accumulatedDeterminant 𝒳 cls scale Ed j X) (𝔛 j) := by
  intro j
  induction j with
  | zero => exact fun _ _ ↦ analyticOnNhd_const
  | succ j ih =>
    intro hj Y
    have hjk : j < k := hj
    rw [accumulatedDeterminant_succ]
    exact Finset.analyticOnNhd_fun_sum _ fun X hX ↦
      ((ih hjk.le X).comp (hs j hjk) (hmaps j hjk)).fun_add
        (((hEd j hjk X (mem_filter.1 hX).1).comp (hs j hjk) (hmaps j hjk)).fun_sub
          analyticOnNhd_const)

end AbelianGauge.Extraction

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

section MarkAnalytic

/-- **The open sup balls are open.** -/
theorem isOpen_setOf_forall_mul_norm_lt {ι : Type*} [Finite ι] (c r : ℝ) :
    IsOpen {A : ι → ℂ | ∀ l, c * ‖A l‖ < r} := by
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun l ↦
    isOpen_lt (continuous_const.mul (continuous_norm.comp (continuous_apply l))) continuous_const

/-- **The sides of the flow read by the analyticity of the accumulated determinant** (the side
data of `exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul`): when every level
`j < k` has `j + 1 ≤ K` and `m + 2 ≤ T + (K - (j + 1))`, the flow sides have `K'_j = L K'_{j+1}`,
`K'_j` odd and `13 ≤ K'_j` below `k`, for odd `L ≥ 5`. The hypothesis holds at the stop of the
flow (`chamberFlowSide_data_witness`, `L = 13`). -/
theorem chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le {L : ℕ} (hL : Odd L) (hL5 : 5 ≤ L)
    {m T K k : ℕ} (hlev : ∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) :
    ∀ j < k, chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) ∧
      Odd (chamberFlowSide L m T K j) ∧ 13 ≤ chamberFlowSide L m T K j := by
  intro j hj
  have h1 := (hlev j hj).1
  have h2 := (hlev j hj).2
  refine ⟨chamberFlowSide_eq_mul_succ h1 h2, ?_⟩
  unfold chamberFlowSide
  refine ⟨hL.pow, ?_⟩
  calc 13 ≤ L ^ 2 := by nlinarith
    _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)

/-- WEAKER than the print, said first: as
`exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul` (real characters; masses
`0 ≤ m_j ≤ L^{-j}`; the existential `a'` and `ē₀`).
**The accumulated determinant activities are analytic on the level space, the sides as binders**
(QED3.tex 31a47c5 l.17963–17969), a THEOREM: for every cube side `M` with the fermion conditions,
every sequence of torus sides `K'_j` with `K'_j = L K'_{j+1}`, `K'_j` odd and `13 ≤ K'_j` below `k`
(the native flow sides `chamberFlowSide L m T K`, or the sides of any other trajectory), and radii
`rad_j ≤ e_j^{-1+ε}` below `k`, decreasing, every `𝔓_k(X, ·)` is analytic on the open sup ball
`{A | ∀ l, L^k ‖A l‖ < rad_k}` (the print's `𝔛_k`, l.8422–8424, l.8728–8730, also bounds the
first differences; that clause is not used). `a'` and `ē₀` are those of
`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`: uniform in `M`, the sides and the
levels. -/
theorem exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M : ℕ) [NeZero M] (side : ℕ → ℕ) [∀ j, NeZero (side j)] (k : ℕ), L ∣ M →
      Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) →
      (∀ j < k, side j = L * side (j + 1) ∧ Odd (side j) ∧ 13 ≤ side j) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) →
      ∀ X, AnalyticOnNhd ℂ (accumulatedDeterminant
          (C := fun j ↦ Fin 3 → ZMod (L * side j))
          (A := fun j ↦ LatticeLink
            (Fin 3 → ZMod (L ^ j * (L * (M * side j)))) (Fin 3) → ℂ)
          (fun j ↦ connectedPolymers (L * side j))
          (fun j X ↦ if h : side j = L * side (j + 1) then
            (X.image (torusCoarse L (side j))).map (siteCast h).toEmbedding
            else ∅)
          (fun j c ↦ if h : side j = L * side (j + 1) then
            (connectionScale L (L ^ j) (M * side j)
              ((fun l : LatticeLink
                  (Fin 3 → ZMod (L * L ^ j * (M * side j))) (Fin 3) ↦
                c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M h))
                  (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
          (fun j ↦ chamberDeterminantTerm ρ L M (side j) j (mj j) (ej j) (αχ j))
          k X)
        {A | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < rad k} := by
  obtain ⟨a', ha', ē₀, hē₀, D⟩ :=
    exists_chargeCeiling_differentiableAt_chamberDeterminantTerm hρ hρ1 L hL hL5 hε hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun M _ side _ k hLM hoddM h4 hthr hsides mj ej αχ hdata rad hrad X ↦
    ?_⟩
  have hside : ∀ j < k, side j = L * side (j + 1) := fun j hj ↦ (hsides j hj).1
  refine analyticOnNhd_accumulatedDeterminant_of_le
    (C := fun j ↦ Fin 3 → ZMod (L * side j))
    (A := fun j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (M * side j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun j ↦ {A | ∀ l, ((L ^ j : ℕ) : ℝ) * ‖A l‖ < rad j}) k ?hEd ?hs ?hmaps k le_rfl X
  case hEd =>
    intro j hj X hX
    obtain ⟨hm0, hm1, he0, he₀, hχ⟩ := hdata j hj
    refine DifferentiableOn.analyticOnNhd_of_finiteDimensional (fun A hA ↦ ?_)
      (isOpen_setOf_forall_mul_norm_lt _ _)
    simp only [Set.mem_ofPred_eq] at hA
    refine (D M (side j) hLM hoddM h4 hthr (hsides j hj).2.1 (hsides j hj).2.2 j (mj j) hm0 hm1
      (ej j) he0 he₀ A ?_ (αχ j) hχ X (mem_connectedPolymers.1 hX)).differentiableWithinAt
    exact isLocallyGaugeBounded_of_forall_norm_le fun l ↦ (hA l).le.trans (hrad j hj).1
  case hs =>
    intro j hj
    simp only [dite_eq_left (hside j hj)]
    have hcs := differentiable_connectionScale (ι := Fin 3) L (L ^ j) (M * side j)
    have hd : Differentiable ℂ (fun c : LatticeLink
        (Fin 3 → ZMod (L ^ (j + 1) * (L * (M * side (j + 1))))) (Fin 3) → ℂ ↦
          (connectionScale L (L ^ j) (M * side j)
            ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (M * side j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M (hside j hj)))
                (Equiv.refl (Fin 3)) l)), 0)).1) := by
      fun_prop
    exact hd.differentiableOn.analyticOnNhd_of_finiteDimensional
      (isOpen_setOf_forall_mul_norm_lt _ _)
  case hmaps =>
    intro j hj a ha
    simp only [dite_eq_left (hside j hj)]
    simp only [Set.mem_ofPred_eq] at ha ⊢
    intro l
    refine mul_norm_connectionScale_fst_lt L (L ^ j) (M * side j) (Nat.cast_nonneg _) _
      (fun l' ↦ ?_) l
    have h := ha (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j M (hside j hj)))
      (Equiv.refl (Fin 3)) l')
    have hc : ((L ^ (j + 1) : ℕ) : ℝ) = (L : ℝ) * ((L ^ j : ℕ) : ℝ) := by
      push_cast
      ring
    rw [hc] at h
    exact h.trans_le (hrad j hj).2

/-- **T2: the determinant part of the one-cell logarithm is analytic in the mark** (QED3.tex
31a47c5 l.18198–18200 "analytic on `|t| < t_x^+`" with l.17963–17969, at the determinant part
`∑_X 𝔓_k(X, t ĉ)` of `ℓ_0`; used by the Cauchy estimate l.18415–18420 and the Schwarz step
l.19192–19193 on the closed disc), a THEOREM: no premise is another statement's conclusion. WEAKER
than the print, said first: the determinant part only (not the free ratio `g_D^θ - g_D^0` of
`ℓ_0`); the radius is any `ρ_x > 0` with `ρ_x L^k |ĉ| ≤ rad_k` on every link (the print's
`t_x^+` from the stop clause, l.17253–17255, is not computed here); real characters; masses
`0 ≤ m_j ≤ L^{-j}`; the existential `a'` and `ē₀` (those of
`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`). For radii `rad_j ≤ e_j^{-1+ε}`
below `k`, decreasing, `0 < rad_k`, every real link field `ĉ` on the stop torus and `ρ_x` as
above: `t ↦ ∑_{X ∈ 𝒫_k} 𝔓_k(X, t ĉ)` is analytic on the open disc `|t| < ρ_x` (hence on a complex
neighbourhood of every closed disc `|t| ≤ t_x < ρ_x`). BINDER ORDER: `ρ L ε α_h`; `∃ a'`; `∃ ē₀`;
`∀ m T K k` with the side data; `∀ m_j e_j α_χ` with their data; `∀ rad`; `∀ ĉ ρ_x`: `a'` and
`ē₀` are uniform in the torus, the levels, the probe and the radius. -/
theorem exists_chargeCeiling_analyticOnNhd_sum_accumulatedDeterminant_mul {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε)
    {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ rad : ℕ → ℝ, (∀ j < k, rad j ≤ ej j ^ (-1 + ε) ∧ rad (j + 1) ≤ rad j) → 0 < rad k →
      ∀ (ĉ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
        (Fin 3) → ℝ) (ρx : ℝ),
      (∀ l, ρx * (((L ^ k : ℕ) : ℝ) * |ĉ l|) ≤ rad k) →
      AnalyticOnNhd ℂ (fun t : ℂ ↦ ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
            (ej j) (αχ j))
          k X (fun l ↦ t * (ĉ l : ℂ)))
        (Metric.ball 0 ρx) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides hρ hρ1 L hL hL5 hε hαh0
      hαh1
  refine ⟨a', ha', ē₀, hē₀, fun m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata rad hrad hradk
    ĉ ρx hρx ↦ ?_⟩
  have hgd : Differentiable ℂ fun t : ℂ ↦ fun l ↦ t * (ĉ l : ℂ) := by fun_prop
  have hg : AnalyticOnNhd ℂ (fun t : ℂ ↦ fun l ↦ t * (ĉ l : ℂ)) (Metric.ball 0 ρx) :=
    hgd.differentiableOn.analyticOnNhd_of_finiteDimensional Metric.isOpen_ball
  have hmapsT : MapsTo (fun t : ℂ ↦ fun l ↦ t * (ĉ l : ℂ)) (Metric.ball 0 ρx)
      {A | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖A l‖ < rad k} := by
    intro t ht
    simp only [Set.mem_ofPred_eq]
    intro l
    rw [mem_ball_zero_iff] at ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx : 0 ≤ ((L ^ k : ℕ) : ℝ) * |ĉ l| := by positivity
    rcases hx.eq_or_lt with h0 | hpos
    · have e0 : ((L ^ k : ℕ) : ℝ) * (‖t‖ * |ĉ l|) = ‖t‖ * (((L ^ k : ℕ) : ℝ) * |ĉ l|) := by
        ring
      rw [e0, ← h0, mul_zero]
      exact hradk
    · calc ((L ^ k : ℕ) : ℝ) * (‖t‖ * |ĉ l|) = ‖t‖ * (((L ^ k : ℕ) : ℝ) * |ĉ l|) := by ring
        _ < ρx * (((L ^ k : ℕ) : ℝ) * |ĉ l|) := mul_lt_mul_of_pos_right ht hpos
        _ ≤ rad k := hρx l
  exact Finset.analyticOnNhd_fun_sum _ fun X _ ↦
    (H (L ^ m) (chamberFlowSide L m T K) k hLM hoddM h4 hthr
      (chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le hL hL5 hlev) mj ej αχ hdata rad hrad
      X).comp hg hmapsT

end MarkAnalytic

end AbelianGauge

/-- info: 'AbelianGauge.chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.chamberFlowSide_eq_mul_succ_and_odd_and_thirteen_le

/-- info: 'AbelianGauge.exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_analyticOnNhd_accumulatedDeterminant_of_sides
