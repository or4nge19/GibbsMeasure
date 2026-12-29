/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeSeveralMarksFineInverse
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.SymmetricUpdate
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood

/-!
# The mark derivatives of the stop's leg substitution

QED3.tex 31a47c5, eq:interacting-tree-interaction (l.18499–18508): the substitution
`H_*^#(𝒜 + 𝒞(t))` of the fine generators (a site generator through a row of `H_*`, a Hölder pair
through a row of `δ_{α, A} H_*`, a barred generator through the barred map, l.17452–17459,
l.17610–17611) along the probe field `𝒞(t) = ∑_c t_c ĉ_c` (eq:interacting-marked-connections
l.17155–17158) is analytic where the fine block operator is invertible (l.17697–17699); at the
stop the fine block operator is invertible on the polydisc `𝔻(t_x^+)` (l.17919–17935, l.18190).
The reference frame (`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`) takes
the substitution `Hf`, its mark derivative `gF` and its mixed mark derivative `GF` as binders, with
the premises `B_hF`, `B_hF'`, `B_hG'` on `|t|_∞ ≤ t_x/2`; the derivative lines of
eq:interacting-leg-first and eq:interacting-leg-mixed (l.17494–17503) bound these elements.

* `AbelianGauge.referenceTail_hF_hF'_hG'_of_differentiableOn`: if the coefficients of `Hf` are
  holomorphic on an open polydisc of radius `R > t_x/2`, derivative elements `gF`, `GF` with
  `B_hF`, `B_hF'`, `B_hG'` exist; `..._witness` at a non-constant substitution.
* `AbelianGauge.differentiableOn_repr_pairMap_evalMatrix_meanFieldC`: the coefficients of the
  substitution `pairMap (ev(H_k, δ_U)) (ev(H̄_k, δ_Ū))` are holomorphic where the fine block
  operator is invertible and the transports of the pairs are holomorphic.
* `AbelianGauge.differentiableOn_repr_stopLegMap_of_det_ne_zero`: the coefficients of the stop's
  substitution along `𝒜 + 𝒞(t) + A_χ` at any base `𝒜` are holomorphic on every set of marks where
  the fine block operator is invertible.
* `AbelianGauge.referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero`: at the stop's substitution
  along `𝒜 x + 𝒞(t) + A_χ` at every base `𝒜 x`, `B_hF`, `B_hF'`, `B_hG'`, a REDUCTION on the
  invertibility of the fine block operator there; `..._witness`: the premise at the seam base.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17452–17459, l.17494–17503, l.17610–17611, l.17697–17699,
  l.17919–17935, l.18190, l.18499–18508.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Matrix ExteriorAlgebra ChamberDirac AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian
open AbelianGauge.Extraction

universe u

namespace AbelianGauge

/-- **The derivative premises `B_hF`, `B_hF'`, `B_hG'` of the reference frame from holomorphy on a
larger polydisc** (QED3.tex 31a47c5 l.17697–17699, l.18499–18508: the substitution is analytic in
the marks), a THEOREM in the text of the frame's premises. PREMISES, named first: `t_x/2 < R`, and
every coefficient `bN.repr (Hf x u (bM i)) j` is holomorphic on the open polydisc of radius `R`
for `x ∈ Ω`. CONCLUSION: there are derivative elements `gF` (coefficientwise the derivative in
`t_c`) and `GF` (that of `gF` in `t_{c'}`) with `B_hF`, `B_hF'`, `B_hG'` on `|t|_∞ ≤ t_x/2`.
Proof: the coefficients are `C²` on the open polydisc (Osgood's lemma,
`DifferentiableOn.contDiffOn_of_finiteDimensional`); along the line `w ↦ update t c w` the
derivative is `fderiv · t (e_c)` (`DifferentiableAt.hasDerivAt_update_apply`). -/
theorem referenceTail_hF_hF'_hG'_of_differentiableOn {Θ C Mg Ng Ig Jg : Type*}
    [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] [Finite C]
    [DecidableEq C] [Finite Jg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng)
    {Ω : Set Θ} {Hf : Θ → (C → ℂ) → Mg →ₗ[ℂ] Ng} {tx R : ℝ} (htxR : tx / 2 < R)
    (hHf : ∀ x ∈ Ω, ∀ i j, DifferentiableOn ℂ (fun u ↦ bN.repr (Hf x u (bM i)) j)
      (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R)) :
    ∃ (gF : Θ → C → (C → ℂ) → Mg →ₗ[ℂ] Ng) (GF : Θ → C → C → (C → ℂ) → Mg →ₗ[ℂ] Ng),
      (∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt
          (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c z) (bM i)) j)
          (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) ∧
      (∀ x ∈ Ω, ∀ c : C, ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
        HasDerivAt (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j)
          (bN.repr (gF x c t (bM i)) j) (t c)) ∧
      ∀ x ∈ Ω, ∀ c c' : C, c ≠ c' → ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
        HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
          (bN.repr (GF x c c' t (bM i)) j) (t c') := by
  have : Fintype C := Fintype.ofFinite C
  have hU : IsOpen (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R) :=
    isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball
  have hmem : ∀ t : C → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      t ∈ Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R :=
    fun t ht ↦ Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ((ht b).trans_lt htxR)
  have hrep : ∀ (f : Jg → ℂ) (j : Jg), bN.repr (bN.equivFun.symm f) j = f j :=
    fun f j ↦ by rw [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  have hfd : ∀ x ∈ Ω, ∀ i j, DifferentiableOn ℂ
      (fderiv ℂ (fun u ↦ bN.repr (Hf x u (bM i)) j))
      (Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R) := fun x hx i j ↦
    (((hHf x hx i j).contDiffOn_of_finiteDimensional (n := 1 + 1) hU).fderiv_of_isOpen hU
      le_rfl).differentiableOn one_ne_zero
  refine ⟨fun x c t ↦ bM.constr ℂ fun i ↦ bN.equivFun.symm fun j ↦
      fderiv ℂ (fun u ↦ bN.repr (Hf x u (bM i)) j) t (Pi.single c 1),
    fun x c c' t ↦ bM.constr ℂ fun i ↦ bN.equivFun.symm fun j ↦
      fderiv ℂ (fun u ↦ fderiv ℂ (fun u ↦ bN.repr (Hf x u (bM i)) j) u (Pi.single c 1)) t
        (Pi.single c' 1), ?_, ?_, ?_⟩
  · intro x hx c c' hcc t ht
    have hcont : Continuous fun w : ℂ ↦ Function.update t c' w :=
      continuous_const.update c' continuous_id
    have hev : ∀ᶠ w in 𝓝 (t c'), Function.update t c' w ∈
        Set.univ.pi fun _ : C ↦ Metric.ball (0 : ℂ) R :=
      (hcont.tendsto' (t c') t (Function.update_eq_self c' t)).eventually_mem
        (hU.mem_nhds (hmem t ht))
    refine hev.mono fun w hw i j ↦ ?_
    simp only [Module.Basis.constr_basis, hrep]
    have h := ((hHf x hx i j).differentiableAt (hU.mem_nhds hw)).hasDerivAt_update_apply c
    rw [Function.update_of_ne hcc] at h
    exact h
  · intro x hx c t ht i j
    simp only [Module.Basis.constr_basis, hrep]
    exact ((hHf x hx i j).differentiableAt (hU.mem_nhds (hmem t ht))).hasDerivAt_update_apply c
  · intro x hx c c' _ t ht i j
    simp only [Module.Basis.constr_basis, hrep]
    exact (((hfd x hx i j).differentiableAt (hU.mem_nhds (hmem t ht))).clm_apply
      (differentiableAt_const _)).hasDerivAt_update_apply c'

/-- **Witness at a non-constant substitution** for
`referenceTail_hF_hF'_hG'_of_differentiableOn`: with two marks, `Hf(u) = u_0 · id` on `ℂ¹`
(non-constant), `t_x = 1` and `R = 1`, the hypotheses hold. -/
theorem referenceTail_hF_hF'_hG'_of_differentiableOn_witness :
    let Hf : Unit → (Fin 2 → ℂ) → (Fin 1 → ℂ) →ₗ[ℂ] (Fin 1 → ℂ) := fun _ u ↦ u 0 • LinearMap.id
    Hf () (Pi.single 0 1) ≠ Hf () 0 ∧ (1 : ℝ) / 2 < 1 ∧
    ∀ x ∈ (Set.univ : Set Unit), ∀ i j, DifferentiableOn ℂ
      (fun u ↦ (Pi.basisFun ℂ (Fin 1)).repr (Hf x u (Pi.basisFun ℂ (Fin 1) i)) j)
      (Set.univ.pi fun _ : Fin 2 ↦ Metric.ball (0 : ℂ) 1) := by
  intro Hf
  refine ⟨fun h ↦ ?_, by norm_num, fun x _ i j ↦ ?_⟩
  · have h1 := congr_fun (LinearMap.congr_fun h (Pi.single 0 1)) 0
    simp [Hf] at h1
  · have e : (fun u : Fin 2 → ℂ ↦
        (Pi.basisFun ℂ (Fin 1)).repr (Hf x u (Pi.basisFun ℂ (Fin 1) i)) j) =
        fun u ↦ u 0 * (Pi.single i (1 : ℂ) : Fin 1 → ℂ) j := by
      funext u
      simp [Hf]
    rw [e]
    exact ((differentiable_apply (𝕜 := ℂ) (0 : Fin 2)).mul_const _).differentiableOn

section Generic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {U : Set E}
  {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {Q : Type*} [Fintype Q]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The coefficients of the leg substitution are holomorphic** (QED3.tex 31a47c5 l.17697–17699,
l.18499–18502): where the fine block operator is invertible and the link phases, the block phases
and the transports `U`, `Ū` of the pairs are holomorphic, the coefficients of
`pairMap (ev(H_k, δ_U)) (ev(H̄_k, δ_Ū))` on the standard bases are holomorphic: `H_k`
(`analyticOnNhd_meanFieldC_apply`), `H̄_k(γ) = H_k(-γᵀ)` at the reversed data
(`barMeanFieldC_eq_meanFieldC`, `transpose_blockedOperatorC`), the evaluation matrices
(`differentiableOn_evalMatrix_holderQuotient_apply`) and the substitution
(`differentiableOn_pairMap_apply`). -/
theorem differentiableOn_repr_pairMap_evalMatrix_meanFieldC
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {fst snd : Q → X × SignedPerm (Fin (n + 1))} {D : Q → ℝ} {Ut Utb : E → Q → ℂ}
    {z : E → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : E → X → ℂˣ}
    (hz : ∀ l, AnalyticOnNhd ℂ (fun e ↦ z e l) U) (hz0 : ∀ e ∈ U, ∀ l, z e l ≠ 0)
    (hψ : ∀ v, AnalyticOnNhd ℂ (fun e ↦ (ψ e v : ℂ)) U)
    (hF : ∀ e ∈ U, (blockedOperatorC p γ w ρ β η b μ (z e) (ψ e)).det ≠ 0)
    (hU : ∀ q, DifferentiableOn ℂ (fun e ↦ Ut e q) U)
    (hUb : ∀ q, DifferentiableOn ℂ (fun e ↦ Utb e q) U)
    (i : (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2) (j : (B × s) ×ₗ Fin 2) :
    DifferentiableOn ℂ (fun e ↦ (Pi.basisFun ℂ ((B × s) ×ₗ Fin 2)).repr
      (pairMap (evalMatrix (meanFieldC p γ w ρ β η b μ (z e) (ψ e))
          (Matrix.holderQuotient (s := s) fst snd D (Ut e)))
        (evalMatrix (barMeanFieldC p γ w ρ β η b μ (z e) (ψ e))
          (Matrix.holderQuotient (s := s) fst snd D (Utb e)))
        (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2) i)) j) U := by
  have hH := analyticOnNhd_meanFieldC_apply p γ w ρ β η b μ hz hz0 hψ hF
  have hHb : ∀ a c, AnalyticOnNhd ℂ
      (fun e ↦ barMeanFieldC p γ w ρ β η b μ (z e) (ψ e) a c) U := by
    intro a c
    simp only [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ _ _ hw]
    refine analyticOnNhd_meanFieldC_apply p _ w ρ β η b μ (fun l e he ↦ ?_)
      (fun e he l ↦ ?_) (fun v e he ↦ ?_) (fun e he ↦ ?_) a c
    · exact (hz l e he).inv (hz0 e he l)
    · exact inv_ne_zero (hz0 e he l)
    · simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
      exact (hψ v e he).inv (Units.ne_zero _)
    · rw [← transpose_blockedOperatorC p γ w ρ β η b μ _ _ hw, det_transpose]
      exact hF e he
  simpa only [Pi.basisFun_repr] using differentiableOn_pairMap_apply
    (fun a i ↦ differentiableOn_evalMatrix_holderQuotient_apply hU
      (fun i j ↦ (hH i j).differentiableOn) a i)
    (fun a i ↦ differentiableOn_evalMatrix_holderQuotient_apply hUb
      (fun i j ↦ (hHb i j).differentiableOn) a i)
    (Pi.basisFun ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2) i) j

end Generic

/-- **The coefficients of the stop's leg substitution are holomorphic where the fine block operator
is invertible** (QED3.tex 31a47c5 l.17697–17699, l.18499–18502): on the torus `(ℤ/T)³`,
`T = L^k N'`, at a base `𝒜` and the probe field `𝒞(t) = ∑_c t_c ĉ_c`, for the substitution
`Hf t = pairMap (ev(H_k(B), δ_{α, B})) (ev(H̄_k(B), δ_{α, -B}))` at `B = 𝒜 + 𝒞(t) + A_χ`: on every
set `S` of marks where the fine block operator at `B` is invertible, every coefficient of `Hf t`
on the standard bases is complex differentiable. Proof:
`differentiableOn_repr_pairMap_evalMatrix_meanFieldC` with the link phases, the block phases and
the transports of the pairs analytic in the marks. -/
theorem differentiableOn_repr_stopLegMap_of_det_ne_zero (ρ μ q α : ℝ) (L : ℕ) [NeZero L]
    (k : ℕ) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N')
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ)
    (𝒜 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {S : Set (σ → ℂ)}
    (hF : ∀ t ∈ S,
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
        (chamberSitePhase L k q
          (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))).det ≠ 0)
    (Hf : (σ → ℂ) → (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hHf : ∀ t, Hf t = pairMap
      (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
          (chamberSitePhase L k q
            (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α
          (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
      (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
          (chamberSitePhase L k q
            (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α
          (-(𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))))
    (i : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)
    (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) :
    DifferentiableOn ℂ (fun t ↦
      (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
        (Hf t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) S := by
  have hg : AnalyticOnNhd ℂ (fun t : σ → ℂ ↦ 𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
      chamberSeamField T αχ) S := by
    have e : (fun t : σ → ℂ ↦ 𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        chamberSeamField T αχ) = fun t ↦ ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
          (𝒜 + chamberSeamField T αχ) := funext fun t ↦ by abel
    rw [e]
    exact analyticOnNhd_sum_smul_add _ _ _
  have hU : ∀ r : HolderPair T sc, DifferentiableOn ℂ
      (fun t : σ → ℂ ↦ pairTransport q (𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        chamberSeamField T αχ) r.1.1.1 r.1.2.1) S := fun r ↦
    AnalyticOnNhd.differentiableOn fun t ht ↦ analyticAt_cexp_linear_comp q
      (contourSumₗ (Pi.single · (1 : ZMod T)) r.1.1.1
        (torusOffset r.1.1.1 r.1.2.1)).complexExtend (hg t ht)
  have hUb : ∀ r : HolderPair T sc, DifferentiableOn ℂ
      (fun t : σ → ℂ ↦ pairTransport q (-(𝒜 + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) +
        chamberSeamField T αχ)) r.1.1.1 r.1.2.1) S := fun r ↦
    AnalyticOnNhd.differentiableOn fun t ht ↦ analyticAt_cexp_linear_comp q
      (contourSumₗ (Pi.single · (1 : ZMod T)) r.1.1.1
        (torusOffset r.1.1.1 r.1.2.1)).complexExtend (hg t ht).neg
  simp only [hHf, chamberPairQuotient]
  exact differentiableOn_repr_pairMap_evalMatrix_meanFieldC (n := 2) (ZMod.torusCast T)
    chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ sum_smul_bondDirection_standard
    (fun l ↦ analyticOnNhd_linkPhaseC_comp q hg l) (fun _ _ _ ↦ Complex.exp_ne_zero _)
    (fun v ↦ analyticOnNhd_chamberSitePhase_comp L k q hg v) hF hU hUb i j

/-- WEAKER THAN THE PRINT, said first: a REDUCTION on ONE premise, the invertibility of the fine
block operator along `𝒞(t)` at every base `𝒜 x` on an open polydisc of radius `R > t_x/2`
(l.17697–17699 on `𝒲`, l.17416–17422; the print derives it from eq:interacting-terminal-input on
`𝒲` and the enlarged inverse, l.17409–17413, l.17686–17699); at the seam base `𝒜 x = 0` the premise
holds on `𝔻(t_x^+)` (`exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc`, witness
`referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero_witness`); the derivative elements are given by
an existence statement (`B_hF'` ties them to the coefficientwise derivatives of the substitution).
**The derivative premises of the stop's leg substitution at every base** (QED3.tex 31a47c5
eq:interacting-tree-interaction l.18499–18508 at the base `A`, analytic where the fine block
operator is invertible, l.17697–17699): on the torus `(ℤ/T)³`, `T = L^k N'`, for a map `𝒜` from the
fields `x ∈ Ω` to bases (at the reference frame the photon field of the stop's `P θ A`), at every
mass `μ`, charge `q`, Hölder exponent `α`, character `α_χ` and window `sc`, for the substitution
`Hf x t = pairMap (ev(H_k(B), δ_{α, B})) (ev(H̄_k(B), δ_{α, -B}))` of the fine generators of the
activity legs `ActivityLeg T sc` by the coarse generators at `B = 𝒜 x + 𝒞(t) + A_χ` (the connection
of `chamberStepInteraction`; `chamberPairQuotient` the Hölder quotients of the pairs): if the fine
block operator at `B` is invertible for every `x ∈ Ω` and every `t` of the open polydisc of radius
`R > t_x/2`, there are `gF`, `GF` with the premises `B_hF`, `B_hF'`, `B_hG'` of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement` on `|t|_∞ ≤ t_x/2`. Proof:
`referenceTail_hF_hF'_hG'_of_differentiableOn`, the coefficients holomorphic by
`differentiableOn_repr_stopLegMap_of_det_ne_zero`. -/
theorem referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero (ρ μ q α : ℝ) (L : ℕ) [NeZero L]
    (k : ℕ) {T N' : ℕ} [NeZero T] [NeZero N'] (hT : T = L ^ k * N')
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (sc : ℕ)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {σ : Type*} [Fintype σ]
    [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) {Θ : Type*} (Ω : Set Θ)
    (𝒜 : Θ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {tx R : ℝ} (htxR : tx / 2 < R)
    (hF : ∀ x ∈ Ω, ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) R,
      (blockedOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
        (chamberSitePhase L k q
          (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))).det ≠ 0)
    (Hf : Θ → (σ → ℂ) → (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hHf : ∀ x t, Hf x t = pairMap
      (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y)) ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ
          (linkPhaseC q (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
          (chamberSitePhase L k q
            (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α
          (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
      (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast hT y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC q (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))
          (chamberSitePhase L k q
            (𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ)))
        (chamberPairQuotient L k sc q α
          (-(𝒜 x + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField T αχ))))) :
    ∃ (gF : Θ → σ → (σ → ℂ) → (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (GF : Θ → σ → σ → (σ → ℂ) → (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
          (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)),
      (∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update (Function.update t c' w) c z)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) ∧
      (∀ x ∈ Ω, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (Hf x (Function.update t c w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j) (t c)) ∧
      ∀ x ∈ Ω, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j,
        HasDerivAt (fun w ↦
          (Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (gF x c (Function.update t c' w)
              (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          ((Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
            (GF x c c' t (Pi.basisFun ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j)
          (t c') := by
  exact referenceTail_hF_hF'_hG'_of_differentiableOn (Pi.basisFun ℂ _) (Pi.basisFun ℂ _) htxR
    fun x hx i j ↦ differentiableOn_repr_stopLegMap_of_det_ne_zero ρ μ q α L k hT αχ sc ĉ (𝒜 x)
      (hF x hx) (Hf x) (hHf x) i j

/-- **Witness at a nonzero probe field** for `referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero`:
its premise holds at the seam base `𝒜 = 0` (the field `x = (0, 0)` of the frame) at `ρ = 1`,
`L = 3`, `k = 1`, `N' = 3 (2M)`, `M = 3 (2 ⌈M₀⌉₊ + 5)` for the constant `M₀` of
`exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc`, `μ = 1`, one mark with the copy
`ĉ = 1` on every link (the probe field `𝒞(t) = t ĉ` is nonzero for `t ≠ 0`), the antiperiodic
character and the charge `q = e_*` of `sum_mark_polydisc_hypotheses_witness`, at
`t_x = e_*^{3/2}/(1 + 3) > 0` and `R = t_x^+ = e_*^{3/2}/3 > t_x/2`. -/
theorem referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero_witness :
    ∃ M : ℕ, ∃ _ : NeZero M, ∃ q tx R : ℝ, q ≠ 0 ∧ 0 < tx ∧ tx / 2 < R ∧
      ∀ x ∈ (Set.univ : Set Unit), ∀ t ∈ Set.univ.pi fun _ : Fin 1 ↦ Metric.ball (0 : ℂ) R,
        (blockedOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * (3 * (M * 2)))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] 1
          (fun y ↦ torusBlockIndex (3 ^ 1) (3 * (M * 2)) (siteCast rfl y)) ((3 ^ 1 : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff 3 1) 1
          (linkPhaseC q ((fun _ : Unit ↦
              (0 : LatticeLink (Fin 3 → ZMod (3 ^ 1 * (3 * (M * 2)))) (Fin 3) → ℂ)) x +
            ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * (3 * (M * 2)))) (Fin 3) ↦
              ((1 : ℝ) : ℂ)) +
            chamberSeamField (3 ^ 1 * (3 * (M * 2))) fun _ ↦ Real.pi / q))
          (chamberSitePhase 3 1 q ((fun _ : Unit ↦
              (0 : LatticeLink (Fin 3 → ZMod (3 ^ 1 * (3 * (M * 2)))) (Fin 3) → ℂ)) x +
            ∑ c, t c • (fun _ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * (3 * (M * 2)))) (Fin 3) ↦
              ((1 : ℝ) : ℂ)) +
            chamberSeamField (3 ^ 1 * (3 * (M * 2))) fun _ ↦ Real.pi / q))).det ≠ 0 := by
  obtain ⟨𝒮, h𝒮, M₀, H⟩ :=
    exists_det_blockedOperatorC_sum_mark_ne_zero_of_mem_polydisc.{0} (ρ := 1) one_pos le_rfl 3
      ⟨1, by norm_num⟩ (by norm_num)
  have hM0 : 0 < 3 * (2 * ⌈M₀⌉₊ + 5) := by omega
  have : NeZero (3 * (2 * ⌈M₀⌉₊ + 5)) := ⟨hM0.ne'⟩
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, hr, hĉ⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 (3 * (3 * (2 * ⌈M₀⌉₊ + 5) * 2)) (by norm_num)
      (μm := 1) one_pos h𝒮
  have hodd : Odd (3 * (2 * ⌈M₀⌉₊ + 5) / 3) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num : 0 < 3)]
    exact ⟨⌈M₀⌉₊ + 2, by ring⟩
  have hM : M₀ ≤ ((3 * (2 * ⌈M₀⌉₊ + 5) : ℕ) : ℝ) :=
    (Nat.le_ceil M₀).trans (by exact_mod_cast (by omega : ⌈M₀⌉₊ ≤ 3 * (2 * ⌈M₀⌉₊ + 5)))
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  have hE : 0 < es ^ (3 * (1 / 2 : ℝ)) := Real.rpow_pos_of_pos hes0 _
  have ha : 0 < √1 * ((3 ^ 1 : ℕ) : ℝ) := by positivity
  refine ⟨3 * (2 * ⌈M₀⌉₊ + 5), inferInstance, es, es ^ (3 * (1 / 2 : ℝ)) /
    (1 + √1 * ((3 ^ 1 : ℕ) : ℝ)), es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)),
    hes0.ne', hr, (half_le_self hr.le).trans_lt (div_lt_div_of_pos_left hE ha (by linarith)),
    fun x _ t ht ↦ ?_⟩
  simp only [zero_add]
  exact H 1 le_rfl (3 * (2 * ⌈M₀⌉₊ + 5)) 2 ⟨2 * ⌈M₀⌉₊ + 5, rfl⟩ hodd (by omega) hM le_rfl 1 1
    one_pos le_rfl le_rfl es (fun _ ↦ Real.pi / es) (Fin 1) (fun _ _ ↦ 1) 1 es 1
    ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh (by norm_num) hqe hĉ hcond t ht

end AbelianGauge

/-- info:
'AbelianGauge.referenceTail_hF_hF'_hG'_of_differentiableOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hF_hF'_hG'_of_differentiableOn

/-- info:
'AbelianGauge.referenceTail_hF_hF'_hG'_of_differentiableOn_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hF_hF'_hG'_of_differentiableOn_witness

/-- info:
'AbelianGauge.differentiableOn_repr_pairMap_evalMatrix_meanFieldC'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_repr_pairMap_evalMatrix_meanFieldC

/-- info:
'AbelianGauge.differentiableOn_repr_stopLegMap_of_det_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.differentiableOn_repr_stopLegMap_of_det_ne_zero

/-- info:
'AbelianGauge.referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero

/-- info:
'AbelianGauge.referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hF_hF'_hG'_stopLegMap_of_det_ne_zero_witness
