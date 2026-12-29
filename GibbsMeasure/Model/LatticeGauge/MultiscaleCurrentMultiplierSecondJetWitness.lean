/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PauliCommutant
public import GibbsMeasure.Mathlib.Analysis.Matrix.MulVecPerturbation
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplierSecondJetColumn
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerCurrentWitness

/-!
# The columns of `H₁` at a current-carrying curved background

T. Bałaban, CMP 99 (1985), 389, (3.128)–(3.136). The pulled form of `H₁` is
`(1 - P D*)ᴴ (H - Ξ) (1 - P D*)` with `P = D G' R`. On a gauge function `λ` with `Q' λ = 0`,
`P (Δ λ) = D λ` (`inv_mulVec_multiscaleLandauProjection_mulVec_laplacianOn`),
so `(H - Ξ) P ≠ 0` as soon as `(H - Ξ) D λ ≠ 0` for one such `λ`. The entry of `H D` at the start
of a link is the commutator of the current with the colour
(`torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_of_eq`); at a link where the traceless
part of the current does not vanish, some entry is nonzero
(`exists_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_ne_zero`).

* `contourFamily_zero`, `gaugeAverageKernel_one_torusBlockCenter`: at depth one the kernel of the
  average of gauge transformations is `1` at a block centre.
* `averageOn_cellKernelMatrix_mulVec_single_sub_single_eq_zero`: a gauge function in `N(Q')`.
* `torusHessianMatrix_mul_torusDiffMatrix_mulVec_single_sub_single_apply`: its row of `H D λ`.
* `exists_curved_plaquette_tracelessCurrent_ne_depth_one`: the depth-one curved background with a
  nonzero traceless current; `exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero`:
  `H P v ≠ 0` there.
* `pullbackGauge_constrainedMinimizer_sub_single_current_witness`: the joint witness of the two
  column bounds of `H₁` at one datum, with `(H - Ξ) P ≠ 0` for every small real multiplier.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The contour family at offset `0` is the empty path alone. -/
theorem contourFamily_zero : contourFamily (0 : ι → ℤ) = {[]} := by
  ext w
  rw [mem_contourFamily, Finset.mem_singleton]
  constructor
  · rintro ⟨o, -, -, rfl⟩
    exact axialWord_zero o
  · rintro rfl
    exact ⟨(univ : Finset ι).toList, nodup_toList _, fun μ ↦ mem_toList.2 (mem_univ μ),
      axialWord_zero _⟩

omit [Fintype ι] [LinearOrder ι] in
/-- The centre of the block `0` of side `L` has the corner `0`. -/
theorem blockCorner_one_torusBlockCenter_zero {L M : ℕ} [NeZero L] [NeZero M] :
    blockCorner L 1 (torusBlockCenter L M (0 : ι → ZMod M)) = 0 := by
  funext μ
  simp only [blockCorner, Pi.zero_apply, pow_one, val_torusBlockCenter, ZMod.val_zero, mul_zero,
    zero_add, Nat.div_eq_of_lt (Nat.div_lt_self (NeZero.pos L) one_lt_two), zero_mul,
    Nat.cast_zero]

omit [Fintype ι] [LinearOrder ι] in
/-- Every coordinate of the centre of the block `0` of side `L ≥ 2` is nonzero. -/
theorem torusBlockCenter_zero_apply_ne_zero {L M : ℕ} [NeZero L] [NeZero M] (hL : 2 ≤ L)
    (μ : ι) : torusBlockCenter L M (0 : ι → ZMod M) μ ≠ 0 := by
  intro h
  have hv := val_torusBlockCenter (L := L) (N := M) (0 : ι → ZMod M) μ
  simp only [h, ZMod.val_zero, Pi.zero_apply, mul_zero, zero_add] at hv
  omega

section Entry

variable {A : Type*} [CStarAlgebra A] {n : ℕ} [NeZero n]

/-- **An entry of `𝒦 = H D` at the start of its link**: for a trace `τ` with `τ (a⋆) = τ a`,
`b` orthonormal and `proj` admissible, the entry at the row `(⟨x, μ⟩, c)` and the column `(x, a)`
is `τ (b_c (i/2) ⁅J(⟨x, μ⟩), b_a⁆)` when `x + e_μ ≠ x`, `J = current e proj 1 W`. -/
theorem torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_of_eq
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (proj : A →L[ℂ] A)
    (hproj : ∀ x y z : A, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {p : ((ι → ZMod n) × ι) × κ}
    {g : (ι → ZMod n) × κ} (h₁ : g.1 = p.1.1) (h₂ : p.1.1 + Pi.single p.1.2 1 ≠ g.1) :
    (torusHessianMatrix b τ W *
        torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (W l))) p g =
      ((τ ((b p.2 : A) * ((Complex.I / 2) • ⁅current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        proj 1 W ⟨p.1.1, p.1.2⟩, (b g.2 : A)⁆)) : ℝ) : ℂ) := by
  obtain ⟨⟨x, μ⟩, c⟩ := p
  obtain ⟨y, a⟩ := g
  dsimp only at h₁ h₂ ⊢
  subst y
  rw [torusHessianMatrix_mul_torusDiffMatrix_adjointColour b hτ hb W, of_apply]
  dsimp only
  rw [fderiv_plaquetteAction_selfAdjointPart_gaugeChartCross (Pi.single · 1) τ hτ hτs proj hproj W
      (Pi.single ⟨x, μ⟩ (b c)) (Pi.single x (b a)),
    sum_trace_gaugeChartCross_mul τ hτ, Finset.sum_eq_single (⟨x, μ⟩ : LatticeLink _ ι)]
  · simp only [Pi.single_eq_same, currentLinkInsertion, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.single_eq_of_ne (show LatticeLink.target (Pi.single · 1)
        (⟨x, μ⟩ : LatticeLink (ι → ZMod n) ι) ≠ x from h₂),
      ZeroMemClass.coe_zero, mul_zero, zero_mul, add_zero]
  · intro l _ hl
    simp [Pi.single_eq_of_ne hl]
  · exact fun h ↦ absurd (mem_univ _) h

/-- **The row of `H D λ` at a link of `λ = δ_x e - δ_z u`**: if `z` is not an end of `⟨x, μ⟩`,
the entry of `H D λ` at `(⟨x, μ⟩, c)` is `∑_a (H D)_{(⟨x, μ⟩, c), (x, a)} e_a`. -/
theorem torusHessianMatrix_mul_torusDiffMatrix_mulVec_single_sub_single_apply
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (W : LatticeLink (ι → ZMod n) ι → unitary A) {x z : ι → ZMod n} {μ : ι} (hz₁ : z ≠ x)
    (hz₂ : x + Pi.single μ 1 ≠ z) (c : κ) (e u : EuclideanSpace ℂ κ) :
    ((torusHessianMatrix b τ W * (torusDiffMatrix (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
        (W l))).submatrix id (Subtype.val : {y : (ι → ZMod n) × κ // y.1 ∈
          (univ : Finset (ι → ZMod n))} → _)) *ᵥ
      fun w ↦ (Pi.single x e - Pi.single z u : (ι → ZMod n) → EuclideanSpace ℂ κ) w.1.1 w.1.2)
        ((x, μ), c) =
      ∑ a, (torusHessianMatrix b τ W * torusDiffMatrix (fun l ↦
        selfAdjoint.adjointColour b τ hτ hb (W l))) ((x, μ), c) (x, a) * e a := by
  have hsum : ((torusHessianMatrix b τ W * (torusDiffMatrix (fun l ↦
        selfAdjoint.adjointColour b τ hτ hb (W l))).submatrix id (Subtype.val :
          {y : (ι → ZMod n) × κ // y.1 ∈ (univ : Finset (ι → ZMod n))} → _)) *ᵥ
      fun w ↦ (Pi.single x e - Pi.single z u : (ι → ZMod n) → EuclideanSpace ℂ κ) w.1.1 w.1.2)
        ((x, μ), c) =
      ∑ y : (ι → ZMod n) × κ, (torusHessianMatrix b τ W * torusDiffMatrix (fun l ↦
        selfAdjoint.adjointColour b τ hτ hb (W l))) ((x, μ), c) y *
          (Pi.single x e - Pi.single z u : (ι → ZMod n) → EuclideanSpace ℂ κ) y.1 y.2 :=
    Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun y : (ι → ZMod n) × κ ↦ mem_univ y.1) _ _
      fun _ ↦ rfl
  rw [hsum, Fintype.sum_prod_type, Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [Pi.single_eq_of_ne hz₁.symm]
  · intro y _ hy
    by_cases hyz : y = z
    · subst hyz
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_eq_zero b hτ hb W
        (p := ((x, μ), c)) (g := (y, a)) hz₁.symm hz₂, zero_mul]
    · refine Finset.sum_eq_zero fun a _ ↦ ?_
      simp [Pi.single_eq_of_ne hy, Pi.single_eq_of_ne hyz]
  · exact fun h ↦ absurd (mem_univ _) h

end Entry

open scoped Matrix.Norms.L2Operator in
/-- **Some entry of `H D` at the start of a link is nonzero where the traceless part of the
current is**, at `2 × 2` matrices, for every orthonormal basis; then the current of every admissible
`proj` is nonzero there. -/
theorem exists_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_ne_zero {n : ℕ}
    [NeZero n] (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hτs : ∀ x, τ (star x) = τ x)
    (hb : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τ (⁅x, y⁆ * proj z) = τ (⁅x, y⁆ * z))
    (W : LatticeLink (ι → ZMod n) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    {x : ι → ZMod n} {μ : ι} (hx : x + Pi.single μ 1 ≠ x)
    (hJ : current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (Matrix.tracelessPartCLM (Fin 2)) 1 W
      ⟨x, μ⟩ ≠ 0) :
    (∃ c a, (torusHessianMatrix b τ W * torusDiffMatrix (fun l ↦
      selfAdjoint.adjointColour b τ hτ hb (W l))) ((x, μ), c) (x, a) ≠ 0) ∧
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) proj 1 W ⟨x, μ⟩ ≠ 0 := by
  obtain ⟨J, hJdef⟩ : ∃ J, J = current (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
      (Matrix.tracelessPartCLM (Fin 2)) 1 W ⟨x, μ⟩ := ⟨_, rfl⟩
  rw [← hJdef] at hJ
  have hJsa : IsSelfAdjoint J := hJdef ▸ EffectiveActionData.isSelfAdjoint_current
    (fun _ ha ↦ Matrix.isSelfAdjoint_tracelessPartCLM ha) 1 W ⟨x, μ⟩
  have hJtr : J.trace = 0 := by
    rw [hJdef]
    simp [current, Matrix.trace_sum, Matrix.trace_tracelessPartCLM]
  obtain ⟨a, ha⟩ := Matrix.exists_lie_ne_zero_of_trace_eq_zero b hJtr hJ
  have hB : IsSelfAdjoint (b a : Matrix (Fin 2) (Fin 2) ℂ) := (b a).2
  have hYsa : IsSelfAdjoint ((Complex.I / 2) • ⁅J, (b a : Matrix (Fin 2) (Fin 2) ℂ)⁆) := by
    rw [IsSelfAdjoint, star_smul, Ring.lie_def, star_sub, star_mul, star_mul, hJsa.star_eq,
      hB.star_eq, ← neg_sub (J * (b a : Matrix (Fin 2) (Fin 2) ℂ))
        ((b a : Matrix (Fin 2) (Fin 2) ℂ) * J), smul_neg, ← neg_smul]
    congr 1
    simp [Complex.ext_iff]
    norm_num
  have hY0 : (Complex.I / 2) • ⁅J, (b a : Matrix (Fin 2) (Fin 2) ℂ)⁆ ≠ 0 :=
    smul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero) ha
  obtain ⟨c, hc⟩ : ∃ c, b.repr ⟨_, hYsa⟩ c ≠ 0 := by
    by_contra h
    have h0 : (⟨_, hYsa⟩ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) = 0 :=
      b.repr.injective (Finsupp.ext fun c ↦ by simpa using not_not.1 (not_exists.1 h c))
    exact hY0 (congrArg Subtype.val h0)
  have hval : τ ((b c : Matrix (Fin 2) (Fin 2) ℂ) *
      ((Complex.I / 2) • ⁅J, (b a : Matrix (Fin 2) (Fin 2) ℂ)⁆)) = b.repr ⟨_, hYsa⟩ c :=
    (selfAdjoint.repr_eq_trace_mul b hb ⟨_, hYsa⟩ c).symm
  have h0 := torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_of_eq b hτ hτs hb
    (Matrix.tracelessPartCLM (Fin 2)) (Matrix.map_lie_mul_tracelessPartCLM τ hτ) W
    (p := ((x, μ), c)) (g := (x, a)) rfl hx
  dsimp only at h0
  rw [← hJdef, hval] at h0
  have hne : (torusHessianMatrix b τ W * torusDiffMatrix (fun l ↦
      selfAdjoint.adjointColour b τ hτ hb (W l))) ((x, μ), c) (x, a) ≠ 0 := by
    rw [h0]
    exact Complex.ofReal_ne_zero.2 hc
  refine ⟨⟨c, a, hne⟩, fun hJp ↦ hne ?_⟩
  have h1 := torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_of_eq b hτ hτs hb proj
    hproj W (p := ((x, μ), c)) (g := (x, a)) rfl hx
  dsimp only at h1
  rw [h1, hJp]
  simp [Ring.lie_def]

namespace Multiscale

attribute [local instance] instDecidableEqLevelBondRows

omit [DecidableEq κ] in
/-- **At depth one the kernel of the average of gauge transformations is `1` at a block centre**
(the contours from the centre to itself are the empty path, `contourFamily_zero`). -/
theorem gaugeAverageKernel_one_torusBlockCenter {B : Type*} [CStarAlgebra B] {L N : ℕ}
    [NeZero L] [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary B)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c : ι → ZMod (towerSize L N 1)) (z : ι → ZMod (towerSize L N 0)) :
    gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U c
      (torusBlockCenter L (towerSize L N 0) z) ρ = 1 := by
  have hl : layer 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) c = 1 :=
    layer_const_univ 1 c
  have hoff : torusBlockOffset L (towerSize L N 0)
      (towerIndex L N 1 (0 + 1) (torusBlockCenter L (towerSize L N 0) z)) = 0 :=
    (congrArg (torusBlockOffset L (towerSize L N 0)) (towerIndex_self _)).trans
      (torusBlockOffset_torusBlockCenter z)
  simp only [gaugeAverageKernel, hl]
  change contourStep (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) L N 1 contourFamily U 0
    (torusBlockCenter L (towerSize L N 0) z) ρ * 1 = 1
  refine (mul_one _).trans ?_
  unfold contourStep
  simp only [hoff, contourFamily_zero, card_singleton, sum_singleton, Nat.cast_one, inv_one,
    one_smul]
  exact congrArg Subtype.val ((congrArg ρ (pathHolonomy_nil _ _)).trans (map_one ρ))

/-- **A gauge function in `N(Q')` at depth one**: in the uniform geometry of depth one, if the
kernel `M` of the average of gauge transformations is `1` at a site `x*` of the block of `0`, the
field `δ_0 e - δ_{x*} (M_{0 0} e)` has vanishing averages (`x*` a block centre,
`gaugeAverageKernel_one_torusBlockCenter`). -/
theorem averageOn_cellKernelMatrix_mulVec_single_sub_single_eq_zero {B : Type*} [CStarAlgebra B]
    {L N : ℕ} [NeZero L] [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary B)
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {xc : ι → ZMod (towerSize L N 1)}
    (hxc : gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U 0 xc ρ = 1)
    (hcc : layerCorner L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) xc = 0)
    (e : EuclideanSpace ℂ κ) :
    averageOn univ L 1 (fun _ ↦ univ) (cellKernelMatrix L 1 (fun _ ↦ univ)
      (fun c x ↦ gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U c x ρ)) *ᵥ
      (fun w ↦ (Pi.single 0 e - Pi.single xc
        (gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U 0 0 ρ e) :
          (ι → ZMod (towerSize L N 1)) → EuclideanSpace ℂ κ) w.1.1 w.1.2) = 0 := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hgeom : IsMultiscaleGeometry L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨N, towerSize_eq 1⟩
  obtain ⟨u, hu⟩ : ∃ u, u = gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U 0 0 ρ e :=
    ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : (ι → ZMod (towerSize L N 1)) → EuclideanSpace ℂ κ,
      G = Pi.single 0 e - Pi.single xc u := ⟨_, rfl⟩
  rw [← hu, ← hG]
  refine (averageOn_univ_mulVec_eq_zero_iff hgeom (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h)
    (fun y : (ι → ZMod (towerSize L N 1)) × κ ↦ G y.1 y.2)).2 ?_
  funext ⟨c, i⟩
  rw [cellKernelMatrix_mulVec]
  have hkey (y : ι → ZMod (towerSize L N 1)) (v : EuclideanSpace ℂ κ) :
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L 1 (fun _ ↦ univ) x = c),
        gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U c x ρ
          ((Pi.single y v : (ι → ZMod (towerSize L N 1)) → EuclideanSpace ℂ κ) x) =
      if layerCorner L 1 (fun _ ↦ univ) y = c then
        gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U c y ρ v else 0 := by
    split_ifs with hy
    · rw [Finset.sum_eq_single y (fun x _ hx ↦ by rw [Pi.single_eq_of_ne hx, map_zero])
        (fun h ↦ absurd (mem_filter.2 ⟨mem_univ y, hy⟩) h), Pi.single_eq_same]
    · exact Finset.sum_eq_zero fun x hx ↦ by
        rw [Pi.single_eq_of_ne (fun h : x = y ↦ hy (h ▸ (mem_filter.1 hx).2)), map_zero]
  have hc0 : layerCorner L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) 0 = 0 := by
    rw [layerCorner_const_univ]
    funext μ
    simp [blockCorner]
  have hsum : ∑ x ∈ univ.filter (fun x ↦ layerCorner L 1 (fun _ ↦ univ) x = c),
      gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U c x ρ (G x) = 0 := by
    simp only [hG, Pi.sub_apply, map_sub, Finset.sum_sub_distrib, hkey, hc0, hcc]
    split_ifs with h
    · subst h
      rw [hxc, hu]
      simp
    · simp
  have hsum' : ∑ x ∈ univ.filter (fun x ↦ layerCorner L 1 (fun _ ↦ univ) x = c),
      gaugeAverageKernel L N 1 contourFamily 1 (fun _ ↦ univ) U c x ρ
        (euclideanField (fun y : (ι → ZMod (towerSize L N 1)) × κ ↦ G y.1 y.2) x) = 0 := hsum
  simp only [hsum']
  rfl

/-- **`G' R (Δ λ) = λ` on `N(Q')`**: on a union of cells, with `G'` invertible, for `λ` with
`Q' λ = 0`, `R (Δ λ) = Δ λ` and `G' (Δ λ) = λ` (`eq_inv_multiscaleOperatorOn_mulVec`). -/
theorem inv_mulVec_multiscaleLandauProjection_mulVec_laplacianOn {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hl : averageOn S L k Ω Q *ᵥ l = 0) :
    (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
      (multiscaleLandauProjection S L k Ω U Q a *ᵥ (laplacianOn S U *ᵥ l)) = l := by
  have hG : l = (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ (laplacianOn S U *ᵥ l) :=
    eq_inv_multiscaleOperatorOn_mulVec hgeom hsupp S hS hB hl
      (by rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec])
  have h0 : (averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹) *ᵥ
      (laplacianOn S U *ᵥ l) = 0 := by
    rw [← mulVec_mulVec, ← hG, hl]
  rw [multiscaleLandauProjection, sub_mulVec, one_mulVec, ← mulVec_mulVec _ _
    (averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹), h0, mulVec_zero, sub_zero,
    ← hG]

/-- **`P (Δ λ) = D λ` on `N(Q')`** for `P = D G' R`:
`inv_mulVec_multiscaleLandauProjection_mulVec_laplacianOn` read through any `D`. -/
theorem mul_inv_mul_multiscaleLandauProjection_mulVec_laplacianOn {n : ℕ}
    [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (hB : IsUnit (multiscaleOperatorOn S L k Ω U Q a))
    {l : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hl : averageOn S L k Ω Q *ᵥ l = 0) {m : Type*}
    (D : Matrix m {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ) :
    (D * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * multiscaleLandauProjection S L k Ω U Q a) *ᵥ
      (laplacianOn S U *ᵥ l) = D *ᵥ l := by
  rw [← mulVec_mulVec, ← mulVec_mulVec,
    inv_mulVec_multiscaleLandauProjection_mulVec_laplacianOn hgeom hsupp S hS
      hB hl]

section Background

open scoped Real Matrix.Norms.L2Operator

/-- **A depth-one curved background with a nonzero traceless current**, in the uniform geometry:
the field with the values `e^{isσ¹}`, `e^{isσ²}` along `μ₀`, `ν₀` and `1` along the other
directions, at a small `s > 0`, has its plaquettes within `ε_* ℓ⁻²` of `1`, the plaquette in the
plane `(μ₀, ν₀)` different from `1`, and the traceless part `4 cos s sin³ s σ¹` of its current
along `μ₀` nonzero (`current_dir_pauliChar_apply`). -/
theorem exists_curved_plaquette_tracelessCurrent_ne_depth_one {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (N : ℕ) [NeZero N] {εs : ℝ} (hεs : 0 < εs) :
    ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          εs / layerScale L 1 (fun _ ↦ univ) p.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      ∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
        (Matrix.tracelessPartCLM (Fin 2)) 1 W ⟨x, μ₀⟩ ≠ 0 := by
  obtain ⟨η, hη, hηdef⟩ : ∃ η : ℝ, 0 < η ∧ η = εs / ((L : ℝ) ^ 1) ^ 2 :=
    ⟨_, div_pos hεs (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2), rfl⟩
  obtain ⟨s, hs0, hs1, hsη⟩ : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s ≤ η / 8 :=
    ⟨min 1 (η / 8), lt_min one_pos (div_pos hη (by norm_num)), min_le_left _ _,
      min_le_right _ _⟩
  have hsin : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 (by linarith [Real.pi_gt_three])
  have hcos : 0 < Real.cos s :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
  let g : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 (Matrix.pauliChar 0 s).2).1⟩
  let h : unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨_, (Matrix.mem_specialUnitaryGroup_iff.1 (Matrix.pauliChar 1 s).2).1⟩
  let F : ι → unitary (Matrix (Fin 2) (Fin 2) ℂ) := fun γ ↦
    if γ = μ₀ then g else if γ = ν₀ then h else 1
  have hν : ν₀ ≠ μ₀ := hμν.ne'
  have hFμ : F μ₀ = g := ite_eq_left rfl
  have hFν : F ν₀ = h := (ite_eq_right hν).trans (ite_eq_left rfl)
  have hF1 : ∀ γ, γ ≠ μ₀ → γ ≠ ν₀ → F γ = 1 := fun γ h1 h2 ↦
    (ite_eq_right h1).trans (ite_eq_right h2)
  have hF : ∀ γ, ‖((F γ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * s := by
    intro γ
    by_cases h1 : γ = μ₀
    · rw [show F γ = g from ite_eq_left h1]
      exact Matrix.norm_pauliChar_sub_one_le 0 hs0.le hs1
    · by_cases h2 : γ = ν₀
      · rw [show F γ = h from (ite_eq_right h1).trans (ite_eq_left h2)]
        exact Matrix.norm_pauliChar_sub_one_le 1 hs0.le hs1
      · rw [hF1 γ h1 h2, OneMemClass.coe_one, sub_self, norm_zero]
        positivity
  have hls : ∀ x, layerScale L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) x = (L : ℝ) ^ 1 :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  have hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ F l.dir) p : unitary _) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εs / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) p.site ^ 2 := by
    intro p
    rw [hls, ← hηdef]
    refine (norm_plaquetteHolonomy_const_sub_one_le _ F hF p).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs1 hs0.le]
  have hne : ((g : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * h ≠ h * g :=
    Matrix.pauliChar_zero_mul_pauliChar_one_ne hsin.ne'
  have hcurv : ∀ x : ι → ZMod (towerSize L N 1),
      plaquetteHolonomy (Pi.single · 1) (fun l ↦ F l.dir) ⟨x, μ₀, ν₀, hμν⟩ ≠ 1 := by
    intro x hx
    have hP : plaquetteHolonomy (Pi.single · 1) (fun l ↦ F l.dir) ⟨x, μ₀, ν₀, hμν⟩ =
        g * h * g⁻¹ * h⁻¹ := by
      simp only [plaquetteHolonomy, squareHolonomy]
      rw [hFμ, hFν]
    rw [hP] at hx
    have hgh : g * h = h * g := by
      calc g * h = g * h * g⁻¹ * h⁻¹ * (h * g) := by group
        _ = h * g := by rw [hx, one_mul]
    exact hne (by rw [← Submonoid.coe_mul, hgh, Submonoid.coe_mul])
  have hcs : 4 * Real.cos s * Real.sin s ^ 3 ≠ 0 :=
    (mul_pos (mul_pos four_pos hcos) (pow_pos hsin 3)).ne'
  have hp0 : Matrix.pauli 0 ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [Matrix.pauli] at h01
  refine ⟨fun l ↦ F l.dir, hW, hcurv, fun x ↦ ?_⟩
  rw [current_dir_pauliChar_apply _ (μ₀ := μ₀) (ν₀ := ν₀) (Matrix.tracelessPartCLM (Fin 2)) s F
    (congrArg Subtype.val hFμ) (congrArg Subtype.val hFν) hF1 x,
    Matrix.tracelessPartCLM_of_trace_eq_zero (Matrix.trace_pauli 0)]
  exact smul_ne_zero (Complex.ofReal_ne_zero.2 hcs) hp0

end Background

section Witness

open scoped Real Matrix.Norms.L2Operator MatrixOrder

variable (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
  (τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))
      ((b c : Matrix (Fin 2) (Fin 2) ℂ) * b c') = if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
  (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **`H P ≠ 0` at a current-carrying curved background**: for `L ≥ 3` and `a > 0` there are `ν₀`
and `ε₁ > 0` such that for every `N` with `ν₀ ≤ N + 1` and every `0 < ε ≤ ε₁` there is a
background on the torus `(ℤ/L(N+1))^d` of depth one, in the uniform geometry, with its plaquettes
within `ε ℓ⁻²` of `1`, a plaquette in the plane `(μ₀, ν₀)` different from `1` at every site, the
current of the admissible `π` nonzero at every link along `μ₀`, and a vector `v` with
`(H P v)_p ≠ 0`, `P = D G' R` at those objects. -/
theorem exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ ν₀' : ℕ, ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ N : ℕ, ν₀' ≤ N + 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
      ∃ W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 (fun _ ↦ univ) p.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ∃ (v : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → ℂ)
        (p : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ),
        (torusHessianMatrix b τᵣ W *ᵥ
          (((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id
            (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
              x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} → _) *
            (multiscaleOperatorOn univ L 1 (fun _ ↦ univ) (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦
                gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W c z 𝒜)) a)⁻¹ *
            multiscaleLandauProjection univ L 1 (fun _ ↦ univ) (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 (fun _ ↦ univ) (fun c z ↦
                gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W c z 𝒜)) a) *ᵥ
            v)) p ≠ 0 := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  have hτs : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (star x)).re = ((PositiveContinuousLinearMap.ofClass τ :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  obtain ⟨ϱ₀, ε₁, ν₀', hε₁, HU⟩ := exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette
    b τ htr hb (ι := ι) (κ := κ) hL ha
  refine ⟨ν₀', ε₁, hε₁, fun N hN ε hε hεε₁ ↦ ?_⟩
  obtain ⟨W, hW, hcurv, hJ0⟩ := exists_curved_plaquette_tracelessCurrent_ne_depth_one (L := L) hμν
    (N + 1) hε
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨N + 1, towerSize_eq 1⟩
  have hWε₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        ε₁ / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))))
          p.site ^ 2 := fun p ↦ (hW p).trans (div_le_div_of_nonneg_right hεε₁
      (pow_nonneg (layerScale_pos (k := 1)
        (Ω := fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) hL1 _).le 2))
  have hB := (HU (N + 1) 1 hN 1 (fun _ ↦ univ) le_rfl hgeom ϱ₀ le_rfl
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W hWε₁ _ rfl).1
  have h2 : 2 ≤ towerSize L (N + 1) 1 := by
    rw [towerSize_eq]
    nlinarith
  have hx : ∀ x : ι → ZMod (towerSize L (N + 1) 1), x + Pi.single μ₀ 1 ≠ x := fun x h ↦
    pi_single_ne_zero h2 μ₀ (by simpa using h)
  have hL2 : 2 ≤ L := by omega
  obtain ⟨xc, hxcdef⟩ : ∃ xc : ι → ZMod (towerSize L (N + 1) 1),
      xc = torusBlockCenter L (towerSize L (N + 1) 0) 0 := ⟨_, rfl⟩
  have hz₁ : xc ≠ 0 := by
    subst hxcdef
    exact fun h ↦ torusBlockCenter_zero_apply_ne_zero (M := towerSize L (N + 1) 0) hL2 ν₀
      (congrFun h ν₀)
  have hz₂ : (0 : ι → ZMod (towerSize L (N + 1) 1)) + Pi.single μ₀ 1 ≠ xc := by
    subst hxcdef
    exact fun h ↦ torusBlockCenter_zero_apply_ne_zero (M := towerSize L (N + 1) 0) hL2 ν₀
      ((congrFun h ν₀).symm.trans (by
        simp only [Pi.add_apply, Pi.zero_apply, Pi.single_eq_of_ne hμν.ne', add_zero]
        rfl))
  have hcc : layerCorner L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) xc =
      0 := by
    subst hxcdef
    exact (layerCorner_const_univ L 1 _).trans blockCorner_one_torusBlockCenter_zero
  have hxc1 : gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W 0 xc 𝒜 = 1 := by
    subst hxcdef
    exact gaugeAverageKernel_one_torusBlockCenter W 𝒜 0 0
  have hent (x : ι → ZMod (towerSize L (N + 1) 1)) :=
    exists_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_ne_zero b
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj W (hx x) (hJ0 x)
  obtain ⟨⟨c₀, a₀, hca⟩, -⟩ := hent 0
  have hQ := averageOn_cellKernelMatrix_mulVec_single_sub_single_eq_zero W 𝒜
    hxc1 hcc (EuclideanSpace.single a₀ 1)
  have hP := mul_inv_mul_multiscaleLandauProjection_mulVec_laplacianOn hgeom
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB hQ
    ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)
  have hrow := torusHessianMatrix_mul_torusDiffMatrix_mulVec_single_sub_single_apply b
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W hz₁ hz₂ c₀ (EuclideanSpace.single a₀ 1)
    (gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W 0 0 𝒜
      (EuclideanSpace.single a₀ 1))
  refine ⟨W, hW, hcurv, fun x ↦ (hent x).2,
    laplacianOn univ (fun l ↦ 𝒜 (W l)) *ᵥ fun w ↦
      ((Pi.single (0 : ι → ZMod (towerSize L (N + 1) 1)) (EuclideanSpace.single a₀ (1 : ℂ)) :
          (ι → ZMod (towerSize L (N + 1) 1)) → EuclideanSpace ℂ κ) -
        (Pi.single xc (gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W 0 0 𝒜
          (EuclideanSpace.single a₀ (1 : ℂ))) :
          (ι → ZMod (towerSize L (N + 1) 1)) → EuclideanSpace ℂ κ)) w.1.1 w.1.2,
    ((0, μ₀), c₀), ?_⟩
  rw [hP, mulVec_mulVec, hrow]
  simpa [PiLp.single_apply] using hca

/-- **The joint witness of the columns of `H₁` at a current-carrying curved background**: the
hypotheses of `exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le` and of
`exists_norm_pullbackGauge_constrainedMinimizer_sub_single_le_of_current` hold together at one
datum (`2 × 2` matrices, depth `K = k = 1`, the uniform geometry, the background of
`exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero`, each theorem at its rate
`μ₀`), with `ε > 0`, `ε_J > 0` the bound of the current read off the plaquettes, and both
conclusions hold there; for every real multiplier of class `B_φ ≤ B₀` the pulled form does not
reduce to `H - Ξ`: `(H - Ξ) P ≠ 0`.

Exercises: (i) premise satisfiability, jointly; (iii) the curvature, `ε_J > 0`, the current
nonzero at every link along `μ₀`, a nonzero real multiplier of the class and `(H - Ξ) P ≠ 0` for
every multiplier of the class are stated in the same example. Not (ii). NOT shown: `Ξ ≠ 0`;
`(H - Ξ) P ≠ 0` at the print's multiplier `φ_J`; a lower bound of the columns. -/
theorem pullbackGauge_constrainedMinimizer_sub_single_current_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r₀ r₁ C₀ C₁ C₂ D₀ D₁ : ℝ, 0 < r₀ ∧ 0 < r₁ ∧ ∃ (N : ℕ)
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ B₀ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun _ ↦ univ
      0 < ε ∧ 0 < εJ ∧ 0 < B₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (∃ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ,
        (∀ c i, φm c i ≠ 0) ∧ (∀ c i, star (φm c i) = φm c i) ∧
        ∀ c i, ‖φm c i‖ ≤ B₀ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧
      let Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
            (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
              (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ))
      let Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ :=
        diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))
      let Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
          ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ :=
        cellKernelMatrix L 1 Ω (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜)
      let D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val
      let Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a
      let P : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ :=
        D * (multiscaleOperatorOn univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a)⁻¹ * Rℓ
      (∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ)
          (Bφ : ℝ), 0 ≤ Bφ → Bφ ≤ B₀ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^
            (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) → (∀ c i, star (φm c i) = φm c i) →
        let Ξ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
            (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
          Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ
              (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
                (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                  towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                    ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ))
        (torusHessianMatrix b τᵣ W - Ξ) * P ≠ 0 ∧
        ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
          (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
          ‖euclideanField ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
              (torusHessianMatrix b τᵣ W - Ξ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
              Qb * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
                L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
            (C₀ + C₁ * εJ + C₂ * Bφ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
              Real.exp (-(r₀ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x
                (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                  else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                    (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1)))))) ∧
      let φJ : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω → κ → ℂ :=
        fun c i ↦ (((star (constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qb *ᵥ
            Pi.single (c, i) ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) ⬝ᵥ
          (fun q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
            ((τᵣ ((b q.2 : Matrix (Fin 2) (Fin 2) ℂ) *
              current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
                ⟨q.1.1, q.1.2⟩) : ℝ) : ℂ))).re : ℝ) : ℂ)
      let ΞJ : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ :=
        Matrix.of (fun p q : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φJ c i * ((b.repr (fderiv ℝ
            (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦ fderiv ℝ
              (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (N + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (N + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
              0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                ℝ) : ℂ))
      ∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (x : ι → ZMod (towerSize L (N + 1) 1)) (ν : ι),
        ‖euclideanField ((constrainedMinimizer ((1 - P * Dᴴ)ᴴ *
            (torusHessianMatrix b τᵣ W - ΞJ) * (1 - P * Dᴴ) + D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹
            Qb * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))
              L 1 Ω × κ ↦ (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ Pi.single c 1) (x, ν)‖ ≤
          (D₀ + D₁ * εJ) * (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
            Real.exp (-(r₁ / 8 / 32 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x
              (if layer 1 Ω c.1.1.1.2 = c.1.1.1.1 then c.1.1.1.2
                else c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) •
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  obtain ⟨r₀, hr₀, H4⟩ := exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le b
    τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, C₂, Bs, εs, εJs, ϱs, νs, -, -, -, hBs, hεs, hεJs, H⟩ := H4 r₀ hr₀ le_rfl
  obtain ⟨r₁, hr₁, H5⟩ := exists_norm_pullbackGauge_constrainedMinimizer_sub_single_le_of_current b
    τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨D₀, D₁, εs', εJs', ϱs', νs', -, -, hεs', hεJs', H'⟩ := H5 r₁ hr₁ le_rfl
  obtain ⟨ν₀', ε₁, hε₁, HP⟩ := exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero b
    τ htr hb hL hμν ha proj hproj
  have hpz : proj (Matrix.pauli 0) ≠ 0 := proj_pauli_zero_ne_zero b τ hb proj hproj
  have hpr : 0 < ‖proj‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ hpz ?_)
    rw [(ContinuousLinearMap.opNorm_zero_iff (f := proj)).1 h0]
    exact _root_.zero_apply _
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨μ₀⟩)
  have hc0 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) :=
    mul_pos (mul_pos (mul_pos two_pos hι) hpr) (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  have hm : 0 < min εJs εJs' := lt_min hεJs hεJs'
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min (min εs εs') (min ε₁ (min εJs εJs' /
      (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1))) := ⟨_, rfl⟩
  have hεt : 0 < ε := by
    rw [hεdef]
    exact lt_min (lt_min hεs hεs') (lt_min hε₁ (div_pos hm (by linarith)))
  have hε₁' : ε ≤ ε₁ := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεs₁ : ε ≤ εs := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hεs₂ : ε ≤ εs' := by
    rw [hεdef]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have h1 : ε ≤ min εJs εJs' / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, hW, hcurv, hJ, v, p, hv⟩ := HP (max (max νs νs') ν₀')
    ((le_max_right _ _).trans (Nat.le_succ _)) ε hεt hε₁'
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (max (max νs νs') ν₀' + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  have hcur := fun l ↦ norm_current_le_of_plaquette_layerScale_pow hL1 hgeom.nested
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) le_rfl proj W hεt.le hW l
  have hεJm : 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε ≤ min εJs εJs' := by
    calc 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε ≤
          (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hεt.le
      _ ≤ (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) *
          (min εJs εJs' / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = min εJs εJs' := mul_div_cancel₀ _ (by linarith)
  have hω : ∀ c : LevelBond (univ : Finset (ι → ZMod
      (towerSize L (max (max νs νs') ν₀' + 1) 1))) L 1 (fun _ ↦ univ),
      0 ≤ ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 :=
    fun _ ↦ by positivity
  obtain ⟨B₁, hB₁, HB⟩ := Matrix.exists_pos_forall_sub_mulVec_apply_ne_zero
    (torusHessianMatrix b τᵣ W)
    (fun (c : LevelBond (univ : Finset (ι → ZMod
      (towerSize L (max (max νs νs') ν₀' + 1) 1))) L 1 (fun _ ↦ univ)) (i : κ) ↦
      Matrix.of fun p q : ((ι → ZMod (towerSize L (max (max νs νs') ν₀' + 1) 1)) × ι) × κ ↦
        ((b.repr (fderiv ℝ
          (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (max (max νs νs') ν₀' + 1) 1 ↦
            fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L
              (max (max νs νs') ν₀' + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (max (max νs νs') ν₀' + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
            Yf) 0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
              ℝ) : ℂ))
    hω _ hv
  have hB : 0 < min B₁ Bs := lt_min hB₁ hBs
  refine ⟨r₀, r₁, C₀, C₁, C₂, D₀, D₁, hr₀, hr₁, max (max νs νs') ν₀', W, ε,
    2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε, min B₁ Bs, ?_⟩
  intro Ω
  refine ⟨hεt, mul_pos hc0 hεt, hB, hW, hcur, hcurv, hJ, ⟨fun c _ ↦
    ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ), fun c _ ↦ ?_, fun c _ ↦ ?_, fun c _ ↦ ?_⟩, ?_⟩
  · have hLr : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
    have hω' : 0 < ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 :=
      div_pos (pow_pos (pow_pos hLr _) _) (pow_pos (pow_pos hLr _) _)
    exact Complex.ofReal_ne_zero.2 (mul_pos hB hω').ne'
  · exact Complex.conj_ofReal _
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    exact (abs_of_nonneg (mul_nonneg hB.le (hω c))).le
  refine ⟨fun φm Bφ hBφ0 hBφ hφ hφr ↦
    ⟨fun hFP ↦ HB Bφ φm (hBφ.trans (min_le_left _ _)) hφ ?_, fun c x ν ↦
      H (max (max νs νs') ν₀' + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl ((le_max_left _ _).trans
        (le_max_left _ _) |>.trans (Nat.le_succ _)) ϱs le_rfl
        (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hεt.le hεs₁ hW _
        (mul_pos hc0 hεt).le (hεJm.trans (min_le_left _ _)) hcur _ rfl _ rfl _ rfl _ rfl _ rfl
        _ rfl φm Bφ hBφ0 (hBφ.trans (min_le_right _ _)) hφ hφr _ rfl c x ν⟩,
    fun c x ν ↦ H' (max (max νs νs') ν₀' + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl
      ((le_max_right _ _).trans (le_max_left _ _) |>.trans (Nat.le_succ _)) ϱs' le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hεt.le hεs₂ hW _
      (mul_pos hc0 hεt).le (hεJm.trans (min_le_right _ _)) hcur _ rfl _ rfl _ rfl _ rfl _ rfl
      _ rfl _ rfl _ rfl c x ν⟩
  have h1 := congrArg (fun M ↦ (M *ᵥ v) p) hFP
  simp only [zero_mulVec, Pi.zero_apply] at h1
  rw [← mulVec_mulVec] at h1
  exact h1

end Witness

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.contourFamily_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.contourFamily_zero

/-- info:
'LatticeGauge.blockCorner_one_torusBlockCenter_zero'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.blockCorner_one_torusBlockCenter_zero

/-- info:
'LatticeGauge.torusBlockCenter_zero_apply_ne_zero'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusBlockCenter_zero_apply_ne_zero

/-- info:
'LatticeGauge.torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_of_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_of_eq

/-- info:
'LatticeGauge.torusHessianMatrix_mul_torusDiffMatrix_mulVec_single_sub_single_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.torusHessianMatrix_mul_torusDiffMatrix_mulVec_single_sub_single_apply

/-- info:
'LatticeGauge.exists_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.gaugeAverageKernel_one_torusBlockCenter'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.gaugeAverageKernel_one_torusBlockCenter

/-- info:
'LatticeGauge.Multiscale.averageOn_cellKernelMatrix_mulVec_single_sub_single_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.averageOn_cellKernelMatrix_mulVec_single_sub_single_eq_zero

/-- info:
'LatticeGauge.Multiscale.inv_mulVec_multiscaleLandauProjection_mulVec_laplacianOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.inv_mulVec_multiscaleLandauProjection_mulVec_laplacianOn

/-- info:
'LatticeGauge.Multiscale.mul_inv_mul_multiscaleLandauProjection_mulVec_laplacianOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_inv_mul_multiscaleLandauProjection_mulVec_laplacianOn

/-- info:
'LatticeGauge.Multiscale.exists_curved_plaquette_tracelessCurrent_ne_depth_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_curved_plaquette_tracelessCurrent_ne_depth_one

/-- info:
'LatticeGauge.Multiscale.exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_torusHessianMatrix_mulVec_mul_inv_mul_landau_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_single_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_single_current_witness
