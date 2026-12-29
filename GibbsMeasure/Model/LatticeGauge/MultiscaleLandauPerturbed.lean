/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauSolve
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSup
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.ProjectedSystemFixedPoint

/-!
# The perturbed multiscale Landau system

The multiscale Green function `G′ = B⁻¹` (`multiscaleOperatorOn`), the averaging `Q′`
(`averageOn`), the Landau projection `R` and the right inverse `H′` of the averaging
(`multiscaleLandauMinimizer`) satisfy the identities that turn the system
`R (Δ λ + V Δ λ + a) = f`, `Q′ λ + 𝒞 = r` into a fixed-point equation
(`eq_add_apply_iff_of_projected`): `R² = R`, `Q′ H′ = 1`, and on the range of `R`,
`Q′ G′ = 0` and `Δ G′ = 1`, while on the kernel of `Q′`, `R Δ = Δ` and `G′ Δ = 1`.

## Main results

* `existsUnique_multiscaleLandauSystem_perturbed`: the perturbed system has exactly one small
  solution, in scaled supremum norms (`existsUnique_projected_of_lipschitz` at these objects).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
  (S : Finset (ι → ZMod n))
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

open Metric in
/-- **The perturbed multiscale Landau system** (the contraction argument of T. Bałaban, CMP 99
(1985), 75, Proposition 5, at the multiscale Landau objects): in scaled supremum norms on the
fields (`SE`), the sources (`SY`) and the coarse data (`SZ`), with continuous representatives
`G`, `H`, `P`, `K` of `G′`, `H′`, `R`, `Δ H′`, the numeric conditions of
`existsUnique_projected_of_lipschitz` give exactly one `λ` in the closed ball of radius `α` with
`R (Δ λ + V(λ) Δ λ + a(λ)) = f` and `Q′ λ + 𝒞(λ) = r₀`. -/
theorem existsUnique_multiscaleLandauSystem_perturbed (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1)
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) {κE κY κZ : Type*} [Fintype κE] [Fintype κY]
    [Fintype κZ] {SE : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κE ℂ}
    {SY : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ S} κY ℂ}
    {SZ : ScaledSupData ℂ (CornerIndex L k Ω S κ) κZ ℂ}
    {G : ScaledSup SY →L[ℂ] ScaledSup SE} {H : ScaledSup SZ →L[ℂ] ScaledSup SE}
    {P : ScaledSup SY →L[ℂ] ScaledSup SY} {K : ScaledSup SZ →L[ℂ] ScaledSup SY}
    (hGd : ∀ g, ScaledSup.toFun (G g) =
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ScaledSup.toFun g)
    (hHd : ∀ r, ScaledSup.toFun (H r) =
      multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r)
    (hPd : ∀ y, ScaledSup.toFun (P y) =
      multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun y)
    (hKd : ∀ r, ScaledSup.toFun (K r) =
      laplacianOn S U *ᵥ (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ ScaledSup.toFun r))
    {𝒞 : ScaledSup SE → ScaledSup SZ} {aE : ScaledSup SE → ScaledSup SY}
    {V : ScaledSup SE → ScaledSup SY →L[ℂ] ScaledSup SY} {f : ScaledSup SY}
    (hf : multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun f = ScaledSup.toFun f)
    {r₀ : ScaledSup SZ} {α cG cH cP cK v ℓr ℓa ℓV br ba : ℝ} (hα : 0 ≤ α) (hG : ‖G‖ ≤ cG)
    (hH : ‖H‖ ≤ cH) (hPn : ‖P‖ ≤ cP) (hKn : ‖K‖ ≤ cK)
    (hr : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ∀ m ∈ closedBall (0 : ScaledSup SE) α,
      ‖(r₀ - 𝒞 l) - (r₀ - 𝒞 m)‖ ≤ ℓr * ‖l - m‖)
    (ha : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ∀ m ∈ closedBall (0 : ScaledSup SE) α,
      ‖aE l - aE m‖ ≤ ℓa * ‖l - m‖)
    (hV : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ∀ m ∈ closedBall (0 : ScaledSup SE) α,
      ‖V l - V m‖ ≤ ℓV * ‖l - m‖)
    (hVb : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ‖V l‖ ≤ v)
    (hrb : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ‖r₀ - 𝒞 l‖ ≤ br)
    (hab : ∀ l ∈ closedBall (0 : ScaledSup SE) α, ‖aE l‖ ≤ ba) (hN : cP ^ 2 * v ≤ 1 / 2)
    (hL : cH * ℓr + cG * (2 * (cP * (cK * ℓr + v * cK * ℓr + ℓV * cK * br + ℓa)) +
      4 * (cP ^ 2 * ℓV) * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ 1 / 2)
    (hM : cH * br + cG * (2 * (‖f‖ + cP * (cK * br + v * cK * br + ba))) ≤ α) :
    ∃! l : ScaledSup SE, l ∈ closedBall (0 : ScaledSup SE) α ∧
      multiscaleLandauProjection S L k Ω U Q a *ᵥ (laplacianOn S U *ᵥ ScaledSup.toFun l +
        ScaledSup.toFun (V l (ScaledSup.ofFun SY (laplacianOn S U *ᵥ ScaledSup.toFun l))) +
          ScaledSup.toFun (aE l)) = ScaledSup.toFun f ∧
      averageOn S L k Ω Q *ᵥ ScaledSup.toFun l + ScaledSup.toFun (𝒞 l) = ScaledSup.toFun r₀ := by
  have hinjY : ∀ x y : ScaledSup SY, ScaledSup.toFun x = ScaledSup.toFun y → x = y :=
    fun x y h ↦ (ScaledSup.equiv SY).injective (by simpa only [ScaledSup.equiv_apply] using h)
  have hinjE : ∀ x y : ScaledSup SE, ScaledSup.toFun x = ScaledSup.toFun y → x = y :=
    fun x y h ↦ (ScaledSup.equiv SE).injective (by simpa only [ScaledSup.equiv_apply] using h)
  have hinjZ : ∀ x y : ScaledSup SZ, ScaledSup.toFun x = ScaledSup.toFun y → x = y :=
    fun x y h ↦ (ScaledSup.equiv SZ).injective (by simpa only [ScaledSup.equiv_apply] using h)
  obtain ⟨Δl, hΔl⟩ : ∃ Δl : ScaledSup SE →ₗ[ℂ] ScaledSup SY,
      ∀ l, ScaledSup.toFun (Δl l) = laplacianOn S U *ᵥ ScaledSup.toFun l :=
    ⟨{ toFun := fun l ↦ ScaledSup.ofFun SY (laplacianOn S U *ᵥ ScaledSup.toFun l)
       map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
         (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
       map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
         (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨Ql, hQl⟩ : ∃ Ql : ScaledSup SE →ₗ[ℂ] ScaledSup SZ,
      ∀ l, ScaledSup.toFun (Ql l) = averageOn S L k Ω Q *ᵥ ScaledSup.toFun l :=
    ⟨{ toFun := fun l ↦ ScaledSup.ofFun SZ (averageOn S L k Ω Q *ᵥ ScaledSup.toFun l)
       map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SZ)
         (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
       map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SZ)
         (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  have hΔo : ∀ l, Δl l = ScaledSup.ofFun SY (laplacianOn S U *ᵥ ScaledSup.toFun l) :=
    fun l ↦ hinjY _ _ (by rw [hΔl, ScaledSup.toFun_ofFun])
  have hPe : ∀ g, P g = g → multiscaleLandauProjection S L k Ω U Q a *ᵥ ScaledSup.toFun g =
      ScaledSup.toFun g := fun g hg ↦ (hPd g).symm.trans (congrArg ScaledSup.toFun hg)
  have hR2 := (isStarProjection_multiscaleLandauProjection S hK).isIdempotentElem.eq
  have hP2 : ∀ y, P (P y) = P y := fun y ↦ hinjY _ _ (by rw [hPd, hPd, mulVec_mulVec, hR2])
  have hQH : ∀ r, Ql (H r) = r := fun r ↦ hinjZ _ _ (by
    rw [hQl, hHd, mulVec_mulVec, averageOn_mul_multiscaleLandauMinimizer S hK, one_mulVec])
  have hQG : ∀ g, P g = g → Ql (G g) = 0 := fun g hg ↦ hinjZ _ _ (by
    rw [hQl, hGd, ← hPe g hg, mulVec_mulVec, mulVec_mulVec,
      averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection S U Q a hK,
      zero_mulVec, ScaledSup.toFun_zero])
  have hΔG : ∀ g, P g = g → Δl (G g) = g := fun g hg ↦ hinjY _ _ (by
    rw [hΔl, hGd, ← hPe g hg, mulVec_mulVec, mulVec_mulVec,
      laplacianOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection hgeom hsupp S hS
        hB hK])
  have hker : ∀ μ, Ql μ = 0 → P (Δl μ) = Δl μ ∧ G (Δl μ) = μ := fun μ hμ ↦ by
    have hμ' : averageOn S L k Ω Q *ᵥ ScaledSup.toFun μ = 0 :=
      (hQl μ).symm.trans ((congrArg ScaledSup.toFun hμ).trans ScaledSup.toFun_zero)
    have h1 := (multiscaleLandauProjection_mulVec_eq_self_iff hgeom hsupp S hS hB hK
      (laplacianOn S U *ᵥ ScaledSup.toFun μ)).2 ⟨_, hμ', rfl⟩
    have hg : ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
        ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ ScaledSup.toFun μ) =
          laplacianOn S U *ᵥ ScaledSup.toFun μ := by
      rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec]
    have h2 := eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp S hS hB hμ' hg
    exact ⟨hinjY _ _ (by rw [hPd, hΔl, h1]), hinjE _ _ (by rw [hGd, hΔl]; exact h2.symm)⟩
  have hKH : ∀ r, Δl (H r) = K r := fun r ↦ hinjY _ _ (by rw [hΔl, hHd, hKd])
  have hfP : P f = f := hinjY _ _ ((hPd f).trans hf)
  have key := existsUnique_projected_of_lipschitz hP2 hQH hQG hΔG hker hKH hfP hα hG hH hPn
    hKn hr ha hV hVb hrb hab hN hL hM
  refine (existsUnique_congr fun l ↦ and_congr Iff.rfl (and_congr ?_ ?_)).1 key
  · rw [hΔo]
    constructor
    · intro h
      have h' := congrArg ScaledSup.toFun h
      rwa [hPd, ScaledSup.toFun_add, ScaledSup.toFun_add, ScaledSup.toFun_ofFun] at h'
    · intro h
      refine hinjY _ _ ?_
      rwa [hPd, ScaledSup.toFun_add, ScaledSup.toFun_add, ScaledSup.toFun_ofFun]
  · constructor
    · intro h
      have h' := congrArg ScaledSup.toFun h
      rwa [ScaledSup.toFun_add, hQl] at h'
    · intro h
      refine hinjZ _ _ ?_
      rwa [ScaledSup.toFun_add, hQl]

open Metric in
/-- **A joint witness of `existsUnique_multiscaleLandauSystem_perturbed`** on the flat torus
`(ℤ/2)^1` with one colour, depth `1`, the cell sums as the averaging and `a = 1`: for every choice
of scaled supremum norms and every coarse datum `r₀`, with `G`, `H`, `P`, `K` the continuous linear
maps of `G′`, `H′`, `R`, `Δ H′` and zero perturbations, all the premises hold together.
Exercises: (i) premise satisfiability; the perturbations are zero (nonzero perturbations:
`existsUnique_projected_of_lipschitz_witness`). -/
theorem existsUnique_multiscaleLandauSystem_perturbed_witness {κE κY : Type*} [Fintype κE]
    [Fintype κY]
    (U : LatticeLink (Fin 1 → ZMod 2) (Fin 1) →
      unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) (hU : U = 1)
    (Q : Matrix ((Fin 1 → ZMod 2) × Fin 1) ((Fin 1 → ZMod 2) × Fin 1) ℂ)
    (hQ : Q = layerCellSumMatrix [0] 2 1 (fun _ ↦ univ) U)
    (SE : ScaledSupData ℂ {x : (Fin 1 → ZMod 2) × Fin 1 // x.1 ∈ (univ : Finset _)} κE ℂ)
    (SY : ScaledSupData ℂ {x : (Fin 1 → ZMod 2) × Fin 1 // x.1 ∈ (univ : Finset _)} κY ℂ)
    (SZ : ScaledSupData ℂ (CornerIndex 2 1 (fun _ ↦ univ) univ (Fin 1)) Empty ℂ)
    (r₀ : ScaledSup SZ) :
    ∃ α : ℝ, ∃! l : ScaledSup SE, l ∈ closedBall (0 : ScaledSup SE) α ∧
      multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ
        (laplacianOn univ U *ᵥ ScaledSup.toFun l +
          ScaledSup.toFun ((0 : ScaledSup SE → ScaledSup SY →L[ℂ] ScaledSup SY) l
            (ScaledSup.ofFun SY (laplacianOn univ U *ᵥ ScaledSup.toFun l))) +
          ScaledSup.toFun ((0 : ScaledSup SE → ScaledSup SY) l)) =
        ScaledSup.toFun (0 : ScaledSup SY) ∧
      averageOn univ 2 1 (fun _ ↦ univ) Q *ᵥ ScaledSup.toFun l +
        ScaledSup.toFun ((0 : ScaledSup SE → ScaledSup SZ) l) = ScaledSup.toFun r₀ := by
  have hgeom : IsMultiscaleGeometry 2 1 (fun _ ↦ (univ : Finset (Fin 1 → ZMod 2))) :=
    isMultiscaleGeometry_const_univ (by norm_num) (by norm_num)
  have hB : IsUnit (multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1) := by
    subst hU hQ
    exact isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos hgeom [0] univ one_pos
  have hK : IsUnit (cornerGreenSq univ 2 1 (fun _ ↦ univ) U Q 1) := by
    subst hQ
    exact isUnit_cornerGreenSq_layerCellSumMatrix univ hB
  have hsupp : ∀ b y, Q b y ≠ 0 → layerCorner 2 1 (fun _ ↦ univ) y.1 = b.1 := fun b y h ↦ by
    subst hQ
    exact layerCellSumMatrix_apply_ne_zero h
  obtain ⟨G, hGd⟩ : ∃ G : ScaledSup SY →L[ℂ] ScaledSup SE, ∀ g, ScaledSup.toFun (G g) =
      (multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1)⁻¹ *ᵥ ScaledSup.toFun g :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun g ↦ ScaledSup.ofFun SE
          ((multiscaleOperatorOn univ 2 1 (fun _ ↦ univ) U Q 1)⁻¹ *ᵥ ScaledSup.toFun g)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨H, hHd⟩ : ∃ H : ScaledSup SZ →L[ℂ] ScaledSup SE, ∀ r, ScaledSup.toFun (H r) =
      multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ ScaledSup.ofFun SE
          (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SE)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨P, hPd⟩ : ∃ P : ScaledSup SY →L[ℂ] ScaledSup SY, ∀ y, ScaledSup.toFun (P y) =
      multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun y :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun y ↦ ScaledSup.ofFun SY
          (multiscaleLandauProjection univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun y)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun _ ↦ rfl⟩
  obtain ⟨K, hKd⟩ : ∃ K : ScaledSup SZ →L[ℂ] ScaledSup SY, ∀ r, ScaledSup.toFun (K r) =
      laplacianOn univ U *ᵥ
        (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1 *ᵥ ScaledSup.toFun r) :=
    ⟨LinearMap.toContinuousLinearMap
      { toFun := fun r ↦ ScaledSup.ofFun SY ((laplacianOn univ U *
          multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1) *ᵥ ScaledSup.toFun r)
        map_add' := fun x y ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_add _ (ScaledSup.toFun x) (ScaledSup.toFun y))
        map_smul' := fun c x ↦ congrArg (ScaledSup.ofFun SY)
          (mulVec_smul _ c (ScaledSup.toFun x)) }, fun r ↦ (mulVec_mulVec (ScaledSup.toFun r)
        (laplacianOn univ U) (multiscaleLandauMinimizer univ 2 1 (fun _ ↦ univ) U Q 1)).symm⟩
  refine ⟨_, existsUnique_multiscaleLandauSystem_perturbed (𝒞 := 0) (aE := 0) (V := 0) (f := 0)
    (r₀ := r₀) (cG := ‖G‖) (cH := ‖H‖) (cP := ‖P‖) (cK := ‖K‖) (v := 0) (ℓr := 0) (ℓa := 0)
    (ℓV := 0) (br := ‖r₀‖) (ba := 0) univ hgeom hsupp (fun _ _ ↦ mem_univ _) hB hK hGd hHd hPd
    hKd (by rw [ScaledSup.toFun_zero, mulVec_zero])
    (by positivity) le_rfl le_rfl le_rfl le_rfl (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
    (by norm_num) (by norm_num) le_rfl⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed

/-- info:
'LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed_witness' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.existsUnique_multiscaleLandauSystem_perturbed_witness
