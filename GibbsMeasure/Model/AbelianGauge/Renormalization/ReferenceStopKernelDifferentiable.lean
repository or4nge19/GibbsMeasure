/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepIntegrable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The coarse kernel and the field map at the stop are holomorphic in the marks

QED3.tex 31a47c5 eq:interacting-tree-interaction (l.18499–18508): `K(t) = D_*(𝒜 + 𝒞(t)) - D_*(𝒜)`
and the substitution `H_*^#(𝒜 + 𝒞(t))`, with the probe field `𝒞(t) = ∑_c t_c ĉ_c`; "It is even and
analytic" where the fine block operator `F_*(𝒜 + 𝒞(t))` is invertible (l.17697–17699). These are
the premises `hKc` (the coarse kernel on its barred rows, relabelled) and, through
`differentiableOn_pairMap_apply`, `hHf` (the entries of the field map) of
`analyticOnNhd_and_treeMixed_of_tsum_connectedTree_of_circle`.

* `AbelianGauge.differentiableOn_barredRows_coarseOperatorC_sub_and_meanFieldC`: along connection
  data analytic on a set where the fine block operator is invertible.
* `AbelianGauge.analyticOnNhd_sum_smul_add`: the probe field `t ↦ ∑_c t_c ĉ_c + 𝒜` is entire;
  `AbelianGauge.analyticOnNhd_linkPhaseC_comp`, `AbelianGauge.analyticOnNhd_chamberSitePhase_comp`:
  the link and block phases of an analytic connection are analytic.
* `AbelianGauge.differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC`: the same at
  the chamber connection `linkPhaseC q (𝒜 + 𝒞(t))`, `chamberSitePhase L k q (𝒜 + 𝒞(t))`, a
  REDUCTION on the invertibility of the fine block operator on the set of marks.
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The coarse kernel on its barred rows and the field map are holomorphic** (QED3.tex 31a47c5
l.18499–18508, l.17697–17699): along connection data `z`, averaging phases `ψ` analytic on `S`,
`z` nonvanishing, with the fine block operator invertible on `S`, the entries of the kernel
`K̂ j j' = (D_*(z, ψ) - D₀)(k, k')` at `j = (k, 1)`, `j' = (k', 0)` (zero elsewhere), relabelled
along an equivalence `eY` of an ordered index type with the coarse spinor sites, and the entries of
the field map `H_* = meanFieldC` are complex differentiable on `S`. -/
theorem differentiableOn_barredRows_coarseOperatorC_sub_and_meanFieldC {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Set E} {n : ℕ} {X : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) (η b μ : ℝ)
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun x ↦ z x l) S) (hz0 : ∀ x ∈ S, ∀ l, z x l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun x ↦ (ψ x v : ℂ)) S)
    (hF : ∀ x ∈ S, (blockedOperatorC p γ w ρ β η b μ (z x) (ψ x)).det ≠ 0)
    (D₀ : Matrix (B × s) (B × s) ℂ) {Y : Type*} [LinearOrder Y] (eY : Y ≃ B × s) :
    (∀ j j' : Y ×ₗ Fin 2, DifferentiableOn ℂ (fun x ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (coarseOperatorC p γ w ρ β η b μ (z x) (ψ x) - D₀) (eY (ofLex j).1) (eY (ofLex j').1)
      else 0) S) ∧
    ∀ a c, DifferentiableOn ℂ (fun x ↦ meanFieldC p γ w ρ β η b μ (z x) (ψ x) a c) S := by
  refine ⟨fun j j' ↦ ?_, fun a c ↦
    (analyticOnNhd_meanFieldC_apply p γ w ρ β η b μ hz hz0 hψ hF a c).differentiableOn⟩
  by_cases h : (ofLex j).2 = 1 ∧ (ofLex j').2 = 0
  · simp only [ite_eq_left h, Matrix.sub_apply]
    exact ((analyticOnNhd_coarseOperatorC_apply p γ w ρ β η b μ hz hz0 hψ hF _ _).sub
      analyticOnNhd_const).differentiableOn
  · simp only [ite_eq_right h]
    exact differentiableOn_const _

/-- **The probe field is entire in the marks**: `t ↦ ∑_c t_c v_c + A` on `σ → ℂ`. -/
theorem analyticOnNhd_sum_smul_add {σ F : Type*} [Fintype σ] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (v : σ → F) (A : F) (S : Set (σ → ℂ)) :
    AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ c, t c • v c + A) S :=
  (Finset.analyticOnNhd_fun_sum _ fun c _ x _ ↦
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ ↦ ℂ) c).analyticAt x).fun_smul
      analyticAt_const).add analyticOnNhd_const

/-- **The link phases of an analytic connection are analytic**: `x ↦ e^{i q g(x)(l)}`. -/
theorem analyticOnNhd_linkPhaseC_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {S : Set E} {T : ℕ} [NeZero T] (q : ℝ) {g : E → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ}
    (hg : AnalyticOnNhd ℂ g S) (l : CubicalCell (Fin 3 → ZMod T) (Fin 3) 1) :
    AnalyticOnNhd ℂ (fun x ↦ linkPhaseC q (g x) l) S := fun x hx ↦
  analyticAt_cexp_linear_comp q
    (LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (Fin 3 → ZMod T) (Fin 3) ↦ ℂ)
      (LatticeLink.equivCubicalCell.symm l)) (hg x hx)

/-- **The block phases of an analytic connection are analytic**. -/
theorem analyticOnNhd_chamberSitePhase_comp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {S : Set E} {T : ℕ} [NeZero T] (L : ℕ) [NeZero L] (k : ℕ) (q : ℝ)
    {g : E → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hg : AnalyticOnNhd ℂ g S)
    (v : Fin 3 → ZMod T) :
    AnalyticOnNhd ℂ (fun x ↦ (chamberSitePhase L k q (g x) v : ℂ)) S := fun x hx ↦
  analyticAt_cexp_linear_comp q
    ((LinearMap.proj (R := ℂ) (φ := fun _ : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦ ℂ)
      (v, 1)) ∘ₗ nestedPhaseMap (ZMod.torusCast T) L k ZMod.torusLift ∘ₗ
      LinearMap.funLeft ℂ ℂ LatticeLink.equivCubicalCell.symm) (hg x hx)

/-- **The coarse kernel and the field map at the stop are holomorphic in the marks: a REDUCTION on
the invertibility of the fine block operator** (QED3.tex 31a47c5 eq:interacting-tree-interaction,
l.18499–18508, with l.17697–17699). On the torus `(ℤ/T)³`, `T = L^k N'`, with the probe field
`𝒞(t) = ∑_c t_c ĉ_c` of real copies `ĉ_c` and a background `𝒜`, at the chamber connection
`linkPhaseC q (𝒞(t) + 𝒜)` and phases `chamberSitePhase L k q (𝒞(t) + 𝒜)`: on every set `S` of
marks where the fine block operator is invertible (PREMISE `hF`, the print's l.17697–17699), the
entries of `K̂(t)` (the barred rows of `D_*(t) - D₀`, relabelled along `eY`) and of the field map
are complex differentiable on `S`: the premise `hKc` and the input of `hHf`. -/
theorem differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC {σ : Type*}
    [Fintype σ] {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (k : ℕ) {T N' : ℕ} [NeZero T] [NeZero N']
    (hT : T = L ^ k * N') (μ q : ℝ) (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {S : Set (σ → ℂ)}
    (hF : ∀ t ∈ S, (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A))
      (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A))).det ≠ 0)
    (D₀ : Matrix ((Fin 3 → ZMod N') × s) ((Fin 3 → ZMod N') × s) ℂ) {Y : Type*} [LinearOrder Y]
    (eY : Y ≃ (Fin 3 → ZMod N') × s) :
    (∀ j j' : Y ×ₗ Fin 2, DifferentiableOn ℂ (fun t ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A))
        (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A)) - D₀)
        (eY (ofLex j).1) (eY (ofLex j').1) else 0) S) ∧
    ∀ a c, DifferentiableOn ℂ (fun t ↦ meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A))
      (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A)) a c) S := by
  have hg : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A) S :=
    analyticOnNhd_sum_smul_add _ A S
  have hz : ∀ l, AnalyticOnNhd ℂ (fun t : σ → ℂ ↦
      linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A) l) S := fun l ↦
    analyticOnNhd_linkPhaseC_comp q hg l
  have hψ : ∀ v, AnalyticOnNhd ℂ (fun t : σ → ℂ ↦
      (chamberSitePhase L k q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A) v : ℂ)) S := fun v ↦
    analyticOnNhd_chamberSitePhase_comp L k q hg v
  have hz0 : ∀ t ∈ S, ∀ l,
      linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + A) l ≠ 0 := fun _ _ _ ↦
    Complex.exp_ne_zero _
  exact differentiableOn_barredRows_coarseOperatorC_sub_and_meanFieldC (ZMod.torusCast T) γ w ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μ hz hz0 hψ hF D₀ eY

/-- **Witness at non-constant data** for
`differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC`: at the chamber `γ`, the
standard weights, `ρ = 1`, `L = 3`, `k = 1`, `μ = 1`, any real copies `ĉ_c`, any real background
`𝒜` and the set of REAL marks, the premise `hF` holds (`isUnit_det_chamberOperators_of_im_eq_zero`)
and the conclusion follows. -/
theorem differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC_witness {σ : Type*}
    [Fintype σ] (N' : ℕ) [NeZero N'] [NeZero (3 ^ 1 * N')] (q : ℝ)
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) → ℝ)
    (A : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N')) (Fin 3) → ℝ)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ)
    {Y : Type*} [LinearOrder Y] (eY : Y ≃ (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) :
    ∀ j j' : Y ×ₗ Fin 2, DifferentiableOn ℂ (fun t ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] 1
        (fun x ↦ torusBlockIndex (3 ^ 1) N' (siteCast rfl x)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff 3 1) 1
        (linkPhaseC q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + fun l ↦ (A l : ℂ)))
        (chamberSitePhase 3 1 q (∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + fun l ↦ (A l : ℂ))) - D₀)
        (eY (ofLex j).1) (eY (ofLex j').1) else 0) {t : σ → ℂ | ∀ c, (t c).im = 0} := by
  refine (differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC chamberGamma
    ![6, 6 * √2, 6 * √2, 6] 1 3 1 rfl 1 q ĉ (fun l ↦ (A l : ℂ)) (fun t ht ↦ ?_) D₀ eY).1
  have ht' : ∀ c, (t c).im = 0 := ht
  have hB : ∀ l, ((∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + fun l ↦ (A l : ℂ)) l).im = 0 := fun l ↦ by
    simp [Finset.sum_apply, Complex.im_sum, ht']
  exact (isUnit_det_chamberOperators_of_im_eq_zero isHermitian_chamberGamma
    (fun i ↦ (standardWeights_pos i).le) sum_smul_bondDirection_standard zero_le_one 3
    (by norm_num) 1 le_rfl rfl one_pos q _ hB).1.ne_zero

end AbelianGauge

/-- info:
'AbelianGauge.differentiableOn_barredRows_coarseOperatorC_sub_and_meanFieldC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_barredRows_coarseOperatorC_sub_and_meanFieldC

/-- info:
'AbelianGauge.analyticOnNhd_sum_smul_add'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_sum_smul_add

/-- info:
'AbelianGauge.analyticOnNhd_linkPhaseC_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_linkPhaseC_comp

/-- info:
'AbelianGauge.analyticOnNhd_chamberSitePhase_comp'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.analyticOnNhd_chamberSitePhase_comp

/-- info:
'AbelianGauge.differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC

/-- info:
'AbelianGauge.differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.differentiableOn_barredRows_coarseOperatorC_probe_sub_and_meanFieldC_witness
