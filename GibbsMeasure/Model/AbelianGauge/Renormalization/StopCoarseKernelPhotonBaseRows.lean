/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelPhotonBaseRegime

/-!
# The coarse-kernel rows of the stop at the photon base in the frame's function form

QED3.tex 31a47c5 l.17382–17384, l.17438–17442, l.17471–17488 (the coarse kernel rows, U6.4) at the
photon base `𝒜_x = H_k^ph(A + c_θ) + A_χ` of every field `x = (θ, A)` of the small-field set
(eq:terminal-common-gauge l.14871–14875). The merged statement
`eventually_photonBase_stopCoarseKernel_treeConstants` gives, per field, per probe point and per
mark, MATRICES (`K₁` for the first coarse derivative, `K₂` for the mixed one) with their rows; the
frame asks FUNCTIONS of the field, the mark and the probe point: the first derivative `A₁f`, the
mixed derivative `A₂f` and the row supports `J_r`. This file states the rows in that function form
as a corollary of the merged statement:

* `AbelianGauge.abs_le_div_of_norm_sum_smul_le`: a sup bound on the marks from the bound on their
  combinations.
* `AbelianGauge.disjoint_coarseMarkSupports_of_admittedPlacement`: the coarse supports of distinct
  marks are disjoint at an admitted placement (the disjointness hypothesis of the rows below).
* `AbelianGauge.exists_stopKernelRows_functionForm_photonBase`: the tree-root bound of the kernel
  and the first and mixed derivative rows of the coarse kernel at the photon base, with
  `A₁f = ∂_{t_c} K`, `A₂f = ∂_{t_{c'}} A₁f` and `J_r` the barred generators.
* `AbelianGauge.exists_stopKernelRows_functionForm_photonBase_witness`: its hypotheses together at
  the two-mark data, the marks' coarse supports nonempty and disjoint.

## References

* QED3.tex 31a47c5: l.14871–14875, l.17347–17349, l.17382–17384, l.17438–17442, l.17471–17488.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction ExteriorAlgebra Filter Topology
open scoped NNReal

namespace AbelianGauge

open SimpleGraph EuclideanSpace Polymer CubicalCochain

/-- **A sup bound on the marks from the bound on their combinations**: if
`a ‖(∑_c t_c ĉ_c)(l)‖ ≤ ‖t‖ B` for every `t` and `a > 0`, then `|ĉ_c(l)| ≤ B / a` for every mark
`c` (at `t = δ_c`, `Pi.norm_single`). -/
theorem abs_le_div_of_norm_sum_smul_le {σ Λ : Type*} [Fintype σ] (ĉ : σ → Λ → ℝ) {a B : ℝ}
    (ha : 0 < a)
    (h : ∀ (t : σ → ℂ) l, a * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * B) (c : σ)
    (l : Λ) : |ĉ c l| ≤ B / a := by
  classical
  have h1 := h (Pi.single c 1) l
  have hs : (∑ c', (Pi.single c (1 : ℂ) : σ → ℂ) c' • (fun l ↦ (ĉ c' l : ℂ))) l = ĉ c l := by
    rw [Finset.sum_apply, Finset.sum_eq_single c (fun b _ hb ↦ by
      rw [Pi.single_eq_of_ne hb, zero_smul, Pi.zero_apply]) (fun h ↦ absurd (Finset.mem_univ c) h),
      Pi.single_eq_same, one_smul]
  rw [hs, Pi.norm_single, norm_one, one_mul, Complex.norm_real, Real.norm_eq_abs] at h1
  rw [le_div_iff₀ ha, mul_comm]
  exact h1

open Classical in
/-- **The coarse supports of distinct marks are disjoint at an admitted placement** (QED3.tex
31a47c5 l.17242–17251, l.17279–17281, with `ℓ_* > 8L`): on the fine torus `(ℤ/t N₁)³`,
`t N₁ = L p`, for marks `ĉ_c = κ₀ S_c` (`S_c` the periodized source of `referenceCellForm p η v β
c`) at an admitted placement `v`, cells `c ≠ c'` of a set `F ⊆ {0, …, 2L - 1}³` and `8 L < N₁`,
the coarse blocks `Q_c` (the images under `torusCoarse t N₁` of the sites where `ĉ_c` or its
backward shift does not vanish) are disjoint: the hypothesis `Disjoint (Q c) (Q c')` of
`exists_stopKernelRows_functionForm_photonBase` at the frame's marks. Proof: a zero mark has an
empty support; otherwise `N₁/(8L) - 1 ≤ d(Q_c, Q_{c'})`
(`div_sub_one_le_setTorusSupDist_of_admittedPlacement`) is positive, and a common block would
give distance `0`. -/
theorem disjoint_coarseMarkSupports_of_admittedPlacement {L p t N₁ : ℕ} [NeZero t] [NeZero N₁]
    (hnp : t * N₁ = L * p) (hL : 0 < L) (h8 : 8 * L < N₁) {η r : ℝ} (hη : 0 < η) (hη1 : η ≤ 1)
    (hr : 0 ≤ r) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ} {z : ProbeSpace}
    (hβz : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) (v : ProbeSpace)
    (hadm : ∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
      ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8)
    {κ₀ : ℝ} (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = κ₀ * periodizedSource (fun _ ↦ t * N₁) η
      (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l))
    (F : Finset (Fin 3 → ℕ)) (hF : ∀ c ∈ F, ∀ μ, c μ < 2 * L) (c c' : ↥F) (hcc : c ≠ c') :
    Disjoint
      (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun y ↦
        ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁))
      (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun y ↦
        ∃ μ, ĉ c' ⟨y, μ⟩ ≠ 0 ∨ ĉ c' ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁)) := by
  have hempty : ∀ c₁ : Fin 3 → ℕ, ĉ c₁ = 0 →
      ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun y ↦
        ∃ μ, ĉ c₁ ⟨y, μ⟩ ≠ 0 ∨ ĉ c₁ ⟨y - Pi.single μ 1, μ⟩ ≠ 0) = ∅ := by
    intro c₁ h0
    refine Finset.filter_eq_empty_iff.2 fun y _ ↦ ?_
    rintro ⟨μ, h1 | h1⟩ <;> exact h1 (by rw [h0]; rfl)
  by_cases h0 : ĉ c = 0
  · rw [hempty c h0, Finset.image_empty]
    exact Finset.disjoint_empty_left _
  by_cases h0' : ĉ c' = 0
  · rw [hempty c' h0', Finset.image_empty]
    exact Finset.disjoint_empty_right _
  have hd := div_sub_one_le_setTorusSupDist_of_admittedPlacement hnp hL hη hη1 hr hβz v hadm ĉ hĉ
    (hF c c.2) (hF c' c'.2) (fun h ↦ hcc (Subtype.ext h)) h0 h0'
  refine Finset.disjoint_left.2 fun a ha ha' ↦ ?_
  have h1 := ZMod.setTorusSupDist_le ha ha'
  rw [ZMod.torusSupDist_self] at h1
  have h2 : ZMod.setTorusSupDist
      (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun y ↦
        ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁))
      (((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun y ↦
        ∃ μ, ĉ c' ⟨y, μ⟩ ≠ 0 ∨ ĉ c' ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse t N₁)) = 0 :=
    Nat.le_zero.1 h1
  rw [h2, Nat.cast_zero] at hd
  have hL8 : (0 : ℝ) < 8 * L := by positivity
  have h3 : (1 : ℝ) < (N₁ : ℝ) / (8 * L) := by
    rw [lt_div_iff₀ hL8, one_mul]
    exact_mod_cast h8
  linarith

open Classical in
/-- WEAKER THAN THE PRINT, said first: as `eventually_photonBase_stopCoarseKernel_treeConstants`
(`M₀`, `c_δ` existential, the constants not the calibrated ones, the kernel clause of the photon
constants a hypothesis, the fourth stop condition with `≤`, the carrier's window), and the
separation of the marks enters as the disjointness of their block supports `Q_c`, implied at the
frame's marks by `disjoint_coarseMarkSupports_of_admittedPlacement` (an admitted placement and
`8L < N'`; the frame's `B_hsepQ` with `6M + 8 ≤ d_sep` by `disjoint_of_le_torusSupDist` is an
alternative route); the mixed row `B_hdA₁` reads it.
**The coarse-kernel rows of the stop at the photon base in the frame's function form** (QED3.tex
31a47c5 l.17382–17384, l.17438–17442, l.17471–17488, at `𝒜_x = H_k^ph(A + c_θ) + A_χ`,
l.14871–14875, `c_θ = θ/(Q₀ N')`): for `0 < ρ ≤ 1` there are `M₀`, `c_δ > 0` such that for every
large enough
`C^F₀` and then every small enough `γ^F₀ > 0`, at the frame's constants `C^F = 3 S(C^F₀, γ^F₀)`,
`γ^F = γ^F₀/2`, `C_H = 203 L^m (C^F)²`, `C₁ = 226 (C^F)²`, `ε_c = ε_c' = √h C_β`, on the torus
`(ℤ/L^k N')³`, with the marks' block supports `Q_c` (the blocks of the sites of the links where
`ĉ_c` or its shift does not vanish) pairwise disjoint: the tree-root bound `B_hQ` of the kernel
`K_x(t) = D_*(𝒜_x + 𝒞(t)) - D_*(𝒜_x)` for `|t|_∞ ≤ t_x`, and, with
`A₁f x c t = ∂_{t_c} K_x(t)`, `A₂f x c c' t = ∂_{t_{c'}} A₁f x c t` and `J_r` the generators of
the barred type, the rows `B_hK`, `B_hdA₁`, `B_hJr₁`, `B_hJr₂`, `B_hfib₁`, `B_hfib₂`, `B_hrow₁`,
`B_hcol₁`, `B_hrow₂` of the frame at `|t|_∞ ≤ t_x/2`, in the frame's text with the stop's data as
binders (`μ`, `q_k`, `α_χ`, the marks `ĉ`); the frame's rows are the instance at the reference
stop. PROOF: (Q), (R) and (M) of the merged statement at `D₀ = D_*(𝒜_x)`, `P = Q_c`
(`torusBlockIndex_mem_image_torusCoarse_of_ne_zero`), the sup bound of the marks
`|ĉ_c| ≤ C_β/(e L^k)` (`abs_le_div_of_norm_sum_smul_le`) with `L^k q_k C_β/(e L^k) ≤ √h C_β`; the
derivatives are the matrices by uniqueness (`HasDerivAt.deriv`), at `t' = t + (w - t_{c'}) δ_{c'}`
inside the polydisc of radius `t_x^+` for `w` near `t_{c'}` (`markRadius_lt_markRadiusPlus`); off
the barred type the kernel entry is `0`, so are its derivatives; the fibres of `J_r` have four
elements (`barredRows_rowSupport_and_card_fiber_le_four`). REGIME-DEPENDENT HYPOTHESES (ruling
454): those of the merged statement (named there, with their corollaries in
StopCoarseKernelPhotonBaseRegime) and the disjointness of the `Q_c` (its compiled implication at
the frame's marks: `disjoint_coarseMarkSupports_of_admittedPlacement`). No mass gap is claimed. -/
theorem exists_stopKernelRows_functionForm_photonBase {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ M₀ cδ : ℝ, 0 < cδ ∧
    ∀ᶠ CF₀ in (atTop : Filter ℝ), ∀ᶠ γF₀ in 𝓝[>] (0 : ℝ),
    ∀ {CP γP : ℝ}, 0 ≤ CP → 0 < γP →
      (∀ (n N : ℕ) [NeZero n] [NeZero N], Odd n →
        ∀ (z' : Fin 3 → ZMod N) (ν : Fin 3) (y : Fin 3 → ZMod (n * N)) (μ : Fin 3),
          |(lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
              LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℝ) ⟨y, μ⟩| ≤
            CP * (n : ℝ)⁻¹ *
              Real.exp (-(γP * ‖fun σ ↦ (torusBlockIndex n N y σ - z' σ).valMinAbs‖))) →
    ∀ (Cc γc : ℝ) (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, 1 ≤ k →
    ∀ (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')],
    ∀ μ μm : ℝ, 0 < μm → μm ≤ μ → μ ≤ 1 →
    ∀ (sc K' : ℕ) [NeZero K'], sc * K' = L ^ k * N' → L ^ k ∣ sc → Odd (sc / L ^ k) →
      3 * sc + L ^ k ≤ L ^ k * N' → 4 * L ^ k < sc → M₀ * ((L ^ k : ℕ) : ℝ) ≤ sc →
    ∀ (qk Q₀ pt : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (σ : Type) [Fintype σ]
      [DecidableEq σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
      (e h Cβ ε : ℝ),
    0 < qk → qk ≤ 1 → 0 < h → 0 < Cβ → qk ≤ e * √h → 0 ≤ ε →
    (∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
    2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF₀ γF₀ ^ 2) *
      qk ^ (2 * ε) ≤ 1 / 2 →
    0 ≤ pt → 4 * terminalCalibConst CP γP Cc γc * (N' : ℝ) ^ 2 * pt ≤ qk ^ (-ε) →
    qk ^ (1 - ε) ≤ 2 * cδ →
    ∀ [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))],
    let CFc : ℝ := 3 * responseScaleConst CF₀ γF₀
    let γF : ℝ := γF₀ / 2
    let M : ℝ := ((L ^ m : ℕ) : ℝ)
    let CH : ℝ := legDerivConst M CFc
    let CK : ℝ := 226 * responseScaleConst CFc γF ^ 2
    let C₁ : ℝ := 226 * CFc ^ 2
    let h_G : ℝ := 1 + √((1 - (L : ℝ)⁻¹)⁻¹ + ((L : ℝ)⁻¹ ^ 3)⁻¹)
    let ϑ₀ : ℝ := min ((L : ℝ)⁻¹ ^ 3 / (12 * Real.exp 1) / 2) (min (γF / 8) (1 / M))
    let tx : ℝ := qk ^ (3 * ε) / (1 + √h * Cβ)
    let εc : ℝ := √h * Cβ
    let εc' : ℝ := √h * Cβ
    let eV : ℝ := qk
    let εV : ℝ := ε
    let bN := Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
    let π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → (((Fin 3 → ZMod N') ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (Fin 3 → ZMod N') := fun _ j ↦ (ofLex j).1.1
    let dY : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → (Fin 3 → ZMod N') → (Fin
        3 → ZMod N') → ℝ := fun _ y y' ↦
      (ZMod.torusSupDist y y' : ℝ)
    let dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → (((Fin 3 → ZMod N') ×
        (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℕ := fun x
        i j ↦ ZMod.torusSupDist (π' x i) (π' x j)
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ) →
        LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod N') (Fin 3) ↦ θ l.dir / (Q₀ * (N' : ℝ))
    let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) :=
      (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ terminalSmall (Fin 3) N' pt
    let Q : σ → Finset (Fin 3 → ZMod N') := fun c ↦
      ((univ : Finset (Fin 3 → ZMod (L ^ k * N'))).filter fun y ↦
        ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse (L ^ k) N')
    let Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → σ → Finset (Fin 3 → ZMod
        N') := fun _ c ↦ Q c
    let Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → (σ → ℂ) → (((Fin 3 →
        ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) →
        ℂ := fun x t j j' ↦
      if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        ((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC qk (chamberPhotonField L k N' rfl (P x.1 x.2) +
            ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))
          (chamberSitePhase L k qk (chamberPhotonField L k N' rfl (P x.1 x.2) +
            ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)) + chamberSeamField (L ^ k * N') αχ))) -
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
          (linkPhaseC qk (chamberPhotonField L k N' rfl (P x.1 x.2) +
            chamberSeamField (L ^ k * N') αχ))
          (chamberSitePhase L k qk (chamberPhotonField L k N' rfl (P x.1 x.2) +
            chamberSeamField (L ^ k * N') αχ))))
          (ofLex j).1 (ofLex j').1 else 0
    (∀ c c' : σ, c ≠ c' → Disjoint (Q c) (Q c')) →
    (∀ x ∈ Ωsf, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx) →
      ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.diamWeight ϑ₀ (dJ x))
        (∑ j, ∑ j', Kc x t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤
        4 * h_G ^ 2 * CK * eV ^ (2 * εV)) ∧
    (∃ (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → σ → (σ → ℂ) → (((Fin 3
        → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)
        → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → σ → σ → (σ → ℂ) →
        (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
        ×ₗ Fin 2) → ℂ)
      (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) → σ → (σ → ℂ) → Finset
          (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin
          3 → ZMod N') (Fin 3) → ℝ)) → σ → σ → (σ → ℂ) → Finset (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin
          2)) ×ₗ Fin 2)),
      (∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ∀ᶠ w in 𝓝 (t c'), ∀ j j', HasDerivAt
          (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
          (A₁f x c (Function.update t c' w) j j') (t c)) ∧
      (∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
        HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j') (t c')) ∧
      (∀ x ∈ Ωsf, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 →
        j ∈ Jr₁ x c t) ∧
      (∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j',
        A₂f x c c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t) ∧
      (∀ x ∈ Ωsf, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
        (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
      (∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y,
        (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) ∧
      (∀ x ∈ Ωsf, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y',
        ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤
          C₁ * εc * ∑ z ∈ Qz x c,
            Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y'))) ∧
      (∀ x ∈ Ωsf, ∀ c : σ, ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y,
        ∑ j ∈ univ.filter (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤
          C₁ * εc * ∑ z ∈ Qz x c,
            Real.exp (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j')))) ∧
      (∀ x ∈ Ωsf, ∀ c c' : σ, c ≠ c' → ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y',
        ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤
          CH ^ 2 * εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x c',
            (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z z')) *
              Real.exp (-(γF * dY x z' y')) +
            Real.exp (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x z' z)) *
              Real.exp (-(γF * dY x z y'))))) := by
  obtain ⟨M₀, cδ, hcδ, H⟩ := eventually_photonBase_stopCoarseKernel_treeConstants.{0} hρ hρ1
  refine ⟨M₀, cδ, hcδ, ?_⟩
  filter_upwards [H] with CF₀ H1
  filter_upwards [H1] with γF₀ H2
  obtain ⟨-, hγ0, -, -, HP, hV, -⟩ := H2
  intro CP γP hCP hγP hKer Cc γc L _ hLo hL m hm k hk N' _ _ μ μm hμm0 hμm hμ1 sc K' _ hNK hdvd
    hodd hN3 h4 hM qk Q₀ pt αχ σ _ _ ĉ e h Cβ ε hq0 hq1 hh hCβ hesh hε hĉ hcond hpt hs₄ hecδ _
    CFc γF M CH CK C₁ h_G ϑ₀ tx εc εc' eV εV bN π' dY dJ P Ωsf Q Qz Kc hdisj
  obtain ⟨hCK, -, hϑ0, -, -, -, hG1, -, hϑγ, -⟩ := hV hL hm
  have htx : tx < qk ^ (3 * ε) / (√h * Cβ) := markRadius_lt_markRadiusPlus hq0 hh hCβ
  have HPx := HP hCP hγP hKer Cc γc L hLo hL k hk N' rfl μ μm hμm0 hμm hμ1 sc K' hNK hdvd hodd
    hN3 h4 hM qk pt αχ σ ĉ e qk h Cβ ε tx hq0 hq1 hh hCβ hesh hε (abs_of_pos hq0).le hĉ hcond
    hpt hs₄ hecδ htx (fun θ ν ↦ θ ν / (Q₀ * (N' : ℝ))) Ωsf (fun x hx ↦ hx.2)
  have HQ := HPx.2.1
  have HR := HPx.2.2.1
  have HM := HPx.2.2.2
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by positivity
  have he : 0 < e := (mul_pos_iff_of_pos_right (Real.sqrt_pos.2 hh)).1 (hq0.trans_le hesh)
  have hMc : ∀ c l, |ĉ c l| ≤ Cβ / e / ((L ^ k : ℕ) : ℝ) := fun c l ↦
    abs_le_div_of_norm_sum_smul_le ĉ hLk hĉ c l
  have hMc0 : 0 ≤ (L : ℝ) ^ k * |qk| * (Cβ / e / ((L ^ k : ℕ) : ℝ)) :=
    mul_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
      (div_nonneg (div_nonneg hCβ.le he.le) hLk.le)
  have hεc : (L : ℝ) ^ k * |qk| * (Cβ / e / ((L ^ k : ℕ) : ℝ)) ≤ √h * Cβ := by
    have e1 : (L : ℝ) ^ k * |qk| * (Cβ / e / ((L ^ k : ℕ) : ℝ)) = qk * (Cβ / e) := by
      have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
      have he0 : e ≠ 0 := he.ne'
      rw [abs_of_pos hq0, Nat.cast_pow]
      field_simp
    rw [e1]
    calc qk * (Cβ / e) ≤ e * √h * (Cβ / e) :=
          mul_le_mul_of_nonneg_right hesh (div_nonneg hCβ.le he.le)
      _ = √h * Cβ := by
          have he0 : e ≠ 0 := he.ne'
          field_simp
  have htx0 : 0 < tx := by
    change 0 < qk ^ (3 * ε) / (1 + √h * Cβ)
    positivity
  have hpoly : ∀ t : σ → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (qk ^ (3 * ε) / (√h * Cβ)) :=
    fun t ht ↦ Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ((ht b).trans_lt (by linarith))
  have hsupp : ∀ c l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ Q c ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ Q c :=
    fun c l hl ↦ torusBlockIndex_mem_image_torusCoarse_of_ne_zero (ĉ c) l hl
  have hM1 : (1 : ℝ) ≤ M := by
    have h1 : 1 ≤ L ^ m := Nat.one_le_pow _ _ (by omega)
    change (1 : ℝ) ≤ ((L ^ m : ℕ) : ℝ)
    exact_mod_cast h1
  let Kb : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod N') (Fin 3) → ℝ)) →
      Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ :=
    fun x ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N' (siteCast rfl y))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
      (linkPhaseC qk (chamberPhotonField L k N' rfl (P x.1 x.2) +
        chamberSeamField (L ^ k * N') αχ))
      (chamberSitePhase L k qk (chamberPhotonField L k N' rfl (P x.1 x.2) +
        chamberSeamField (L ^ k * N') αχ))
  refine ⟨fun x hx t ht ↦ HQ h_G ϑ₀ CK ε (zero_le_one.trans hG1) hϑ0.le
    (hϑγ.trans (by linarith : γF₀ / 2 / 8 ≤ γF₀ / 2)) hCK (by linarith) x hx t ht,
    fun x c t j j' ↦ deriv (fun z ↦ Kc x (Function.update t c z) j j') (t c),
    fun x c c' t j j' ↦ deriv (fun w ↦ deriv (fun z ↦
      Kc x (Function.update (Function.update t c' w) c z) j j') (Function.update t c' w c)) (t c'),
    fun _ _ _ ↦ univ.filter fun j ↦ (ofLex j).2 = 1,
    fun _ _ _ _ ↦ univ.filter fun j ↦ (ofLex j).2 = 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx c c' hcc' t ht
    have hR2 : tx / 2 < qk ^ (3 * ε) / (√h * Cβ) := by linarith
    filter_upwards [Metric.ball_mem_nhds (t c') (sub_pos.2 hR2)] with w hw j j'
    have hw' : Function.update t c' w ∈
        Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (qk ^ (3 * ε) / (√h * Cβ)) := by
      refine Set.mem_univ_pi.2 fun b ↦ mem_ball_zero_iff.2 ?_
      by_cases hb : b = c'
      · rw [hb, Function.update_self]
        have h2 : ‖w - t c'‖ < qk ^ (3 * ε) / (√h * Cβ) - tx / 2 := mem_ball_iff_norm.1 hw
        have h3 : ‖w‖ ≤ ‖w - t c'‖ + ‖t c'‖ := by
          calc ‖w‖ = ‖(w - t c') + t c'‖ := by rw [sub_add_cancel]
            _ ≤ ‖w - t c'‖ + ‖t c'‖ := norm_add_le _ _
        linarith [ht c']
      · rw [Function.update_of_ne hb]
        exact (ht b).trans_lt (by linarith)
    obtain ⟨K₁, hK₁, -, -⟩ := HR x hx (Function.update t c' w) hw' c _ (hMc c) (Q c) (hsupp c)
      (Kb x)
    have hd : DifferentiableAt ℂ
        (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
        (Function.update t c' w c) := (hK₁ j j').differentiableAt
    rw [Function.update_of_ne hcc'] at hd
    rw [Function.update_of_ne hcc']
    exact hd.hasDerivAt
  · intro x hx c c' hcc' t ht j j'
    beta_reduce
    have heq : (fun w ↦ deriv (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
        (Function.update t c' w c)) = fun w ↦
          deriv (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j') (t c) :=
      funext fun w ↦ by rw [Function.update_of_ne hcc']
    obtain ⟨K₂, hK₂, -⟩ := HM x hx t (hpoly t ht) c c' hcc' _ _ (hMc c) (hMc c') (Q c) (Q c')
      (hdisj c c' hcc') (hsupp c) (hsupp c') M hM1 (Kb x)
    have hd : DifferentiableAt ℂ (fun w ↦
        deriv (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j') (t c)) (t c') :=
      (hK₂ j j').differentiableAt
    rw [← heq] at hd
    exact hd.hasDerivAt
  · intro x hx c t ht j j' hA
    beta_reduce at hA ⊢
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hj
    apply hA
    have h0 : (fun z ↦ Kc x (Function.update t c z) j j') = fun _ ↦ 0 :=
      funext fun z ↦ ite_eq_right fun hc ↦ hj hc.1
    rw [h0, deriv_const]
  · intro x hx c c' hcc' t ht j j' hA
    beta_reduce at hA ⊢
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    by_contra hj
    apply hA
    have h0 : (fun w ↦ deriv (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j')
        (Function.update t c' w c)) = fun _ ↦ 0 := funext fun w ↦ by
      have h1 : (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j') =
          fun _ ↦ 0 := funext fun z ↦ ite_eq_right fun hc ↦ hj hc.1
      rw [h1, deriv_const]
    rw [h0, deriv_const]
  · intro x hx c t ht y
    exact (barredRows_rowSupport_and_card_fiber_le_four _ 0).2 y
  · intro x hx c c' hcc' t ht y
    exact (barredRows_rowSupport_and_card_fiber_le_four _ 0).2 y
  · intro x hx c t ht j y'
    beta_reduce
    obtain ⟨K₁, hK₁, hrow, -⟩ := HR x hx t (hpoly t ht) c _ (hMc c) (Q c) (hsupp c) (Kb x)
    have hA : ∀ j₁ j₂, deriv (fun z ↦ Kc x (Function.update t c z) j₁ j₂) (t c) =
        if (ofLex j₁).2 = 1 ∧ (ofLex j₂).2 = 0 then K₁ (ofLex j₁).1 (ofLex j₂).1 else 0 :=
      fun j₁ j₂ ↦ (hK₁ j₁ j₂).deriv
    simp only [hA]
    exact (hrow j y').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hεc (by positivity))
      (Finset.sum_nonneg fun z _ ↦ by positivity))
  · intro x hx c t ht j' y
    beta_reduce
    obtain ⟨K₁, hK₁, -, hcol⟩ := HR x hx t (hpoly t ht) c _ (hMc c) (Q c) (hsupp c) (Kb x)
    have hA : ∀ j₁ j₂, deriv (fun z ↦ Kc x (Function.update t c z) j₁ j₂) (t c) =
        if (ofLex j₁).2 = 1 ∧ (ofLex j₂).2 = 0 then K₁ (ofLex j₁).1 (ofLex j₂).1 else 0 :=
      fun j₁ j₂ ↦ (hK₁ j₁ j₂).deriv
    simp only [hA]
    exact (hcol j' y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hεc (by positivity))
      (Finset.sum_nonneg fun z _ ↦ by positivity))
  · intro x hx c c' hcc' t ht j y'
    beta_reduce
    obtain ⟨K₂, hK₂, hrow⟩ := HM x hx t (hpoly t ht) c c' hcc' _ _ (hMc c) (hMc c') (Q c) (Q c')
      (hdisj c c' hcc') (hsupp c) (hsupp c') M hM1 (Kb x)
    have hA : ∀ j₁ j₂, deriv (fun w ↦ deriv (fun z ↦
        Kc x (Function.update (Function.update t c' w) c z) j₁ j₂) (Function.update t c' w c))
        (t c') =
        if (ofLex j₁).2 = 1 ∧ (ofLex j₂).2 = 0 then K₂ (ofLex j₁).1 (ofLex j₂).1 else 0 :=
      fun j₁ j₂ ↦ by
        have heq : (fun w ↦ deriv (fun z ↦
            Kc x (Function.update (Function.update t c' w) c z) j₁ j₂) (Function.update t c' w c)) =
            fun w ↦ deriv (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j₁ j₂)
              (t c) := funext fun w ↦ by rw [Function.update_of_ne hcc']
        rw [heq]
        exact (hK₂ j₁ j₂).deriv
    simp only [hA]
    have hεc0 : 0 ≤ √h * Cβ := mul_nonneg (Real.sqrt_nonneg _) hCβ.le
    exact (hrow j y').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hεc (by positivity)) hεc hMc0
        (mul_nonneg (sq_nonneg _) hεc0))
      (Finset.sum_nonneg fun z _ ↦ Finset.sum_nonneg fun z' _ ↦ by positivity))

open Classical in
/-- **Witness** for `exists_stopKernelRows_functionForm_photonBase` (D3) at the two-mark data of
`eventually_photonBase_stopCoarseKernel_treeConstants_witness_two_marks`: at `ρ = 1`, one pair
`(C^F₀, γ^F₀)` of the eventual statement, the photon constants of `exists_photonConstants`,
`C_c = γ_c = 1`, `L = 3`, `m = k = 1`, the window `sc = 3 (2c + 1)`, `K' = 4`, `N' = 4 (2c + 1)`
with `c = ⌈max(M₀, 5)⌉`, `μ = μ_m = 1`, `e = h = 1`, `C_β = 3`, `ε = 1/2`, the stop charge
`q_k = Q₀ = min(1/(22 · 1328 (S² + 1)), c_δ²)` with `S = responseScaleConst C^F₀ γ^F₀`, the seam
`π/q_k`, the curvature bound `p_t = 4 t₀ > 0` with the two-link field (curl `2 t₀ ≠ 0`; the fourth
stop condition is exercised) and two marks `ĉ_0`, `ĉ_1`, the indicators of the links `(0, 0)` and
`(9 e_0, 0)`: every hypothesis of D3 is discharged, among them its own, the disjointness of the
marks' coarse supports (`Q_0 ∋ 0`, `Q_1 ∋ 3 e_0`, both nonempty), and D3's conclusion (the
tree-root bound and the nine rows) is instantiated at this instance inside the proof. The
statement records the field, the two nonzero marks and the disjointness of their supports in
D3's form. -/
theorem exists_stopKernelRows_functionForm_photonBase_witness :
    ∀ [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))],
    ∃ (N : ℕ) (_ : NeZero N) (_ : NeZero (3 ^ 1 * N)) (t₀ : ℝ)
      (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
      (ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ),
      0 < t₀ ∧ A ∈ terminalSmall (Fin 3) N (4 * t₀) ∧
      (∃ Q, Abelian.curl (Pi.single · 1) A Q ≠ 0) ∧ (∀ c, ĉ c ≠ 0) ∧
      ∀ c c' : Fin 2, c ≠ c' → Disjoint
        (((univ : Finset (Fin 3 → ZMod (3 ^ 1 * N))).filter fun y ↦
          ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse (3 ^ 1) N))
        (((univ : Finset (Fin 3 → ZMod (3 ^ 1 * N))).filter fun y ↦
          ∃ μ, ĉ c' ⟨y, μ⟩ ≠ 0 ∨ ĉ c' ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
            (torusCoarse (3 ^ 1) N)) := by
  intro _
  obtain ⟨M₀, cδ, hcδ, H⟩ := exists_stopKernelRows_functionForm_photonBase (ρ := 1) one_pos le_rfl
  obtain ⟨CF₀, H⟩ := H.exists
  obtain ⟨γF₀, H⟩ := H.exists
  obtain ⟨CP, γP, hCP, hγP, -, hKer, -⟩ := exists_photonConstants (ι := Fin 3) (θ := 0) le_rfl
    zero_lt_one 3 ⟨1, by norm_num⟩ (stdOrthonormalBasis ℝ (blockAxialKernel (Fin 3) 3))
  have hCP0 : 0 ≤ CP := le_trans (by positivity) hCP
  -- the carrier window, as in the two-mark witness of the merged statement
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = ⌈max M₀ 5⌉₊ := ⟨_, rfl⟩
  have hc5 : 5 ≤ c := by
    have h1 : (5 : ℝ) ≤ c := by rw [hc]; exact (le_max_right _ _).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hcM : M₀ ≤ c := by rw [hc]; exact (le_max_left _ _).trans (Nat.le_ceil _)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = (2 * c + 1) * 4 := ⟨_, rfl⟩
  have hN44 : 44 ≤ N := by rw [hN]; omega
  have hN0 : NeZero N := ⟨by omega⟩
  have hTN : NeZero (3 ^ 1 * N) := ⟨by omega⟩
  have hK4 : NeZero (4 : ℕ) := ⟨by norm_num⟩
  have hNK : 3 ^ 1 * (2 * c + 1) * 4 = 3 ^ 1 * N := by rw [hN]; ring
  have hdvd : 3 ^ 1 ∣ 3 ^ 1 * (2 * c + 1) := Dvd.intro _ rfl
  have hodd : Odd (3 ^ 1 * (2 * c + 1) / 3 ^ 1) := by
    rw [Nat.mul_div_cancel_left _ (by norm_num)]
    exact ⟨c, rfl⟩
  have hN3 : 3 * (3 ^ 1 * (2 * c + 1)) + 3 ^ 1 ≤ 3 ^ 1 * N := by
    rw [hN]
    simp only [pow_one]
    omega
  have h4 : 4 * 3 ^ 1 < 3 ^ 1 * (2 * c + 1) := by
    simp only [pow_one]
    omega
  have hM : M₀ * ((3 ^ 1 : ℕ) : ℝ) ≤ ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) := by
    rw [show ((3 ^ 1 : ℕ) : ℝ) = 3 by norm_num,
      show ((3 ^ 1 * (2 * c + 1) : ℕ) : ℝ) = 3 * (2 * c + 1) by push_cast; ring]
    linarith [hcM, (Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
  -- the stop charge
  obtain ⟨R, hR⟩ : ∃ R : ℝ, R = responseScaleConst CF₀ γF₀ := ⟨_, rfl⟩
  have hR2 : 0 ≤ R ^ 2 := sq_nonneg R
  have hX : (0 : ℝ) < 22 * 1328 * (R ^ 2 + 1) := by positivity
  obtain ⟨es, hes⟩ : ∃ es : ℝ, es = min (1 / (22 * 1328 * (R ^ 2 + 1))) (cδ ^ 2) := ⟨_, rfl⟩
  have hes0 : 0 < es := by rw [hes]; exact lt_min (one_div_pos.2 hX) (pow_pos hcδ 2)
  have hesS : es ≤ 1 / (22 * 1328 * (R ^ 2 + 1)) := by rw [hes]; exact min_le_left _ _
  have hes1 : es ≤ 1 := hesS.trans ((div_le_one hX).2 (by linarith))
  have hesh : es ≤ 1 * √1 := by rw [Real.sqrt_one, one_mul]; exact hes1
  have hcond : 2 * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) * (1328 * responseScaleConst CF₀ γF₀ ^ 2) *
      es ^ (2 * (1 / 2 : ℝ)) ≤ 1 / 2 := by
    have e1 : (2 : ℝ) * ((1 - ((3 : ℕ) : ℝ)⁻¹)⁻¹ + 4 / 1) = 11 := by norm_num
    have e2 : es ^ (2 * (1 / 2 : ℝ)) = es := by norm_num
    rw [e1, e2, ← hR]
    calc 11 * (1328 * R ^ 2) * es ≤ 11 * (1328 * (R ^ 2 + 1)) * es :=
          mul_le_mul_of_nonneg_right (by linarith) hes0.le
      _ ≤ 11 * (1328 * (R ^ 2 + 1)) * (1 / (22 * 1328 * (R ^ 2 + 1))) :=
          mul_le_mul_of_nonneg_left hesS (by positivity)
      _ = 1 / 2 := by
          rw [mul_one_div, div_eq_iff hX.ne']
          ring
  have hecδ : es ^ (1 - 1 / 2 : ℝ) ≤ 2 * cδ := by
    have h1 : es ^ (1 - 1 / 2 : ℝ) ≤ (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) :=
      Real.rpow_le_rpow hes0.le (by rw [hes]; exact min_le_right _ _) (by norm_num)
    have h2 : (cδ ^ 2) ^ (1 - 1 / 2 : ℝ) = cδ := by
      rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow, Real.sqrt_sq hcδ.le]
    rw [h2] at h1
    linarith
  -- the positive curvature bound and the fourth stop condition, exercised
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = terminalCalibConst CP γP 1 1 := ⟨_, rfl⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = 1 / (16 * (|C₀| + 1) * (N : ℝ) ^ 2) := ⟨_, rfl⟩
  have ht₀pos : 0 < t₀ := by rw [ht₀]; positivity
  have hs₄ : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * (4 * t₀) ≤
      es ^ (-(1 / 2 : ℝ)) := by
    have hC1 : (|C₀| + 1) ≠ 0 := by positivity
    have hN2 : (N : ℝ) ^ 2 ≠ 0 := by positivity
    have h1 : 4 * terminalCalibConst CP γP 1 1 * (N : ℝ) ^ 2 * (4 * t₀) = C₀ / (|C₀| + 1) := by
      rw [ht₀, ← hC₀]
      field_simp
      ring
    have h2 : C₀ / (|C₀| + 1) ≤ 1 :=
      (div_le_one (by positivity)).2 (by linarith [le_abs_self C₀])
    have h3 : 1 ≤ es ^ (-(1 / 2 : ℝ)) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hes0 hes1 (by norm_num)
    linarith
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hA, -, hcurl⟩ := twoLink_mem_terminalSmall_and_curl N hN2 ht₀pos
  obtain ⟨A, hAdef⟩ : ∃ A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      A = fun l ↦ (if l = ⟨0, 0⟩ then t₀ else 0) -
        if l = ⟨(Pi.single 1 1 : Fin 3 → ZMod N), 0⟩ then t₀ else 0 := ⟨_, rfl⟩
  have hAs : A ∈ terminalSmall (Fin 3) N (4 * t₀) := by rw [hAdef]; exact hA
  have hAc : Abelian.curl (Pi.single · 1) A ⟨0, 0, 1, by decide⟩ ≠ 0 := by
    rw [hAdef, hcurl]
    positivity
  -- two nonzero marks: the indicators of the links `(0, 0)` and `(9 e_0, 0)`
  have h1lt : 1 < 3 ^ 1 * N := by omega
  have h9lt : 9 < 3 ^ 1 * N := by omega
  have h10lt : 10 < 3 ^ 1 * N := by omega
  have h9 : ((9 : ℕ) : ZMod (3 ^ 1 * N)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  obtain ⟨l₀, hl₀⟩ : ∃ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3), l = ⟨0, 0⟩ :=
    ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3),
      l = ⟨Pi.single 0 ((9 : ℕ) : ZMod (3 ^ 1 * N)), 0⟩ := ⟨_, rfl⟩
  have hne : l₀ ≠ l₁ := by
    rw [hl₀, hl₁]
    intro h
    have h' := congrArg (fun l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) ↦ l.site 0) h
    simp only [Pi.zero_apply, Pi.single_eq_same] at h'
    exact h9 h'.symm
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3) → ℝ,
      ĉ = fun c l ↦ if l = ![l₀, l₁] c then 1 else 0 := ⟨_, rfl⟩
  have hĉ0 : ∀ l, ĉ 0 l = if l = l₀ then 1 else 0 := fun l ↦ by
    rw [hĉ]
    rfl
  have hĉ1 : ∀ l, ĉ 1 l = if l = l₁ then 1 else 0 := fun l ↦ by
    rw [hĉ]
    rfl
  have hĉ0ne : ĉ 0 ≠ 0 := fun h ↦ by
    have h1 := congrFun h l₀
    rw [hĉ0, ite_eq_left rfl, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hĉ1ne : ĉ 1 ≠ 0 := fun h ↦ by
    have h1 := congrFun h l₁
    rw [hĉ1, ite_eq_left rfl, Pi.zero_apply] at h1
    exact one_ne_zero h1
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  have hstop : ∀ (t : Fin 2 → ℂ) (l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3)),
      ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by
    intro t l
    have key : ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ := by
      rw [Finset.sum_apply, Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, hĉ0, hĉ1]
      by_cases h0 : l = l₀
      · have h1 : ¬ l = l₁ := fun h ↦ hne (h0.symm.trans h)
        rw [ite_eq_left h0, ite_eq_right h1]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero]
        exact norm_le_pi_norm t 0
      · by_cases h1 : l = l₁
        · rw [ite_eq_right h0, ite_eq_left h1]
          simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add]
          exact norm_le_pi_norm t 1
        · rw [ite_eq_right h0, ite_eq_right h1]
          simp only [Complex.ofReal_zero, mul_zero, add_zero, norm_zero]
          exact norm_nonneg _
    calc ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ((3 ^ 1 : ℕ) : ℝ) * ‖t‖ := mul_le_mul_of_nonneg_left key hCβ.le
      _ = ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by ring
  -- the coarse supports: first coordinate `0` for the first mark and `3` for the second
  have hs0 : ∀ y : Fin 3 → ZMod (3 ^ 1 * N),
      (∃ μ, ĉ 0 ⟨y, μ⟩ ≠ 0 ∨ ĉ 0 ⟨y - Pi.single μ 1, μ⟩ ≠ 0) → (y 0).val / 3 ^ 1 = 0 := by
    rintro y ⟨μ, h | h⟩
    · have hl : (⟨y, μ⟩ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3)) = l₀ := by
        by_contra hl
        rw [hĉ0, ite_eq_right hl] at h
        exact h rfl
      rw [hl₀] at hl
      have hy : y = 0 := congrArg LatticeLink.site hl
      have hv : (y 0).val = 0 := by rw [hy, Pi.zero_apply, ZMod.val_zero]
      omega
    · have hl : (⟨y - Pi.single μ 1, μ⟩ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3)) =
          l₀ := by
        by_contra hl
        rw [hĉ0, ite_eq_right hl] at h
        exact h rfl
      rw [hl₀] at hl
      have hμ : μ = 0 := congrArg LatticeLink.dir hl
      have hy : y - Pi.single μ 1 = 0 := congrArg LatticeLink.site hl
      rw [hμ, sub_eq_zero] at hy
      have hv : (y 0).val = 1 := by
        rw [hy, Pi.single_eq_same, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1lt]
      omega
  have e10 : ((9 : ℕ) : ZMod (3 ^ 1 * N)) + 1 = ((10 : ℕ) : ZMod (3 ^ 1 * N)) := by
    push_cast
    norm_num
  have hs1 : ∀ y : Fin 3 → ZMod (3 ^ 1 * N),
      (∃ μ, ĉ 1 ⟨y, μ⟩ ≠ 0 ∨ ĉ 1 ⟨y - Pi.single μ 1, μ⟩ ≠ 0) → (y 0).val / 3 ^ 1 = 3 := by
    rintro y ⟨μ, h | h⟩
    · have hl : (⟨y, μ⟩ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3)) = l₁ := by
        by_contra hl
        rw [hĉ1, ite_eq_right hl] at h
        exact h rfl
      rw [hl₁] at hl
      have hy : y = Pi.single 0 ((9 : ℕ) : ZMod (3 ^ 1 * N)) := congrArg LatticeLink.site hl
      have hv : (y 0).val = 9 := by
        rw [hy, Pi.single_eq_same, ZMod.val_natCast, Nat.mod_eq_of_lt h9lt]
      omega
    · have hl : (⟨y - Pi.single μ 1, μ⟩ : LatticeLink (Fin 3 → ZMod (3 ^ 1 * N)) (Fin 3)) =
          l₁ := by
        by_contra hl
        rw [hĉ1, ite_eq_right hl] at h
        exact h rfl
      rw [hl₁] at hl
      have hμ : μ = 0 := congrArg LatticeLink.dir hl
      have hy : y - Pi.single μ 1 = Pi.single 0 ((9 : ℕ) : ZMod (3 ^ 1 * N)) :=
        congrArg LatticeLink.site hl
      rw [hμ, sub_eq_iff_eq_add] at hy
      have hv : (y 0).val = 10 := by
        rw [hy, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same, e10, ZMod.val_natCast,
          Nat.mod_eq_of_lt h10lt]
      omega
  have hdisj : ∀ c c' : Fin 2, c ≠ c' → Disjoint
      (((univ : Finset (Fin 3 → ZMod (3 ^ 1 * N))).filter fun y ↦
        ∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image (torusCoarse (3 ^ 1) N))
      (((univ : Finset (Fin 3 → ZMod (3 ^ 1 * N))).filter fun y ↦
        ∃ μ, ĉ c' ⟨y, μ⟩ ≠ 0 ∨ ĉ c' ⟨y - Pi.single μ 1, μ⟩ ≠ 0).image
          (torusCoarse (3 ^ 1) N)) := by
    have hcoarse : ∀ (c : Fin 2) (y : Fin 3 → ZMod (3 ^ 1 * N)),
        (∃ μ, ĉ c ⟨y, μ⟩ ≠ 0 ∨ ĉ c ⟨y - Pi.single μ 1, μ⟩ ≠ 0) →
          (y 0).val / 3 ^ 1 = 3 * c.val :=
      Fin.forall_fin_two.2 ⟨fun y hy ↦ (hs0 y hy).trans rfl, fun y hy ↦ (hs1 y hy).trans rfl⟩
    intro c c' hcc'
    rw [Finset.disjoint_left]
    intro z hz hz'
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨y', hy', hyy⟩ := hz'
    have e1 : (((y' 0).val / 3 ^ 1 : ℕ) : ZMod N) = (((y 0).val / 3 ^ 1 : ℕ) : ZMod N) :=
      congrFun hyy 0
    rw [hcoarse c y hy, hcoarse c' y' hy', ZMod.natCast_eq_natCast_iff'] at e1
    have hc2 := c.isLt
    have hc2' := c'.isLt
    have hne' : c.val ≠ c'.val := fun h ↦ hcc' (Fin.ext h)
    rw [Nat.mod_eq_of_lt (show 3 * c'.val < N by omega),
      Nat.mod_eq_of_lt (show 3 * c.val < N by omega)] at e1
    omega
  -- D3 at this instance: every hypothesis discharged, the conclusion instantiated
  have HB := H hCP0 hγP hKer 1 1 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl 1 le_rfl N 1 1
    one_pos le_rfl le_rfl (3 ^ 1 * (2 * c + 1)) 4 hNK hdvd hodd hN3 h4 hM es es (4 * t₀)
    (fun _ ↦ Real.pi / es) (Fin 2) ĉ 1 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh
    (by norm_num) hstop hcond (by positivity) hs₄ hecδ
  have _hD3 := HB hdisj
  exact ⟨N, hN0, hTN, t₀, A, ĉ, ht₀pos, hAs, ⟨_, hAc⟩, Fin.forall_fin_two.2 ⟨hĉ0ne, hĉ1ne⟩,
    hdisj⟩

end AbelianGauge

/-- info: 'AbelianGauge.abs_le_div_of_norm_sum_smul_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.abs_le_div_of_norm_sum_smul_le

/-- info: 'AbelianGauge.disjoint_coarseMarkSupports_of_admittedPlacement' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.disjoint_coarseMarkSupports_of_admittedPlacement

/-- info: 'AbelianGauge.exists_stopKernelRows_functionForm_photonBase' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_stopKernelRows_functionForm_photonBase

/-- info: 'AbelianGauge.exists_stopKernelRows_functionForm_photonBase_witness' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_stopKernelRows_functionForm_photonBase_witness
