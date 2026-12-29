/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageSecondJetFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCurrentMultiplierSecondJetWitness
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewCoordSecondJetLayer
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerNewAverageRebase
public import GibbsMeasure.Model.LatticeGauge.TwistExpansion

/-!
# The columns of `H₁` with a nonzero second-jet matrix and a nonzero current

T. Bałaban, CMP 99 (1985), 389, (3.128)–(3.136), at CMP 109's average (0.4). A joint witness of
the column bound of `H₁` (`exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le`)
at which the current, the second-jet matrix `Ξ` of the multiplier and `(H - Ξ) P` are nonzero
together. The background is curved near `0` and flat on the two blocks of a coarse link `c`; on
`c` the coordinate of the new average reads the flat field only
(`towerNewCoord_apply_congr_of_towerIndex`), whose second jet is the second-order
Baker–Campbell–Hausdorff term of a pure gauge
(`exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero`).

* `exists_curved_plaquette_tracelessCurrent_ne_of_slab`: a background curved near `0` only.
* `exists_torusHessianMatrix_mul_landau_apply_ne_zero_of_current`: `H P ≠ 0` at every
  background with a nonzero traceless current at `⟨0, μ₀⟩`.
* `pullbackGauge_constrainedMinimizer_sub_single_nondegenerate_witness`: the joint witness.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge

open Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]



section Background

open scoped Real Matrix.Norms.L2Operator

omit [Fintype ι] in
/-- The transverse staples from `0` along `μ₀` sit at sites of `μ₀`-coordinate `0` or `1`. -/
theorem site_apply_eq_zero_or_one_of_mem_pathLinks_stapleWord {n : ℕ} {μ₀ ν : ι} (hν : ν ≠ μ₀)
    (b : Bool) {m : LatticeLink (ι → ZMod n) ι}
    (hm : m ∈ pathLinks (Pi.single · 1) (0 : ι → ZMod n) (stapleWord μ₀ ν b)) :
    m.site μ₀ = 0 ∨ m.site μ₀ = 1 := by
  cases b <;>
    simp only [stapleWord, pathLinks, stepLink, stepTarget, List.mem_cons, List.not_mem_nil,
      or_false, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hm <;>
    rcases hm with rfl | rfl | rfl | rfl <;> simp [hν.symm]

/-- **A depth-one curved background, flat away from a slab, with a nonzero traceless current**:
the field with the values `e^{isσ¹}`, `e^{isσ²}` along `μ₀`, `ν₀` (and `1` along the other
directions) on the links based at the sites of `μ₀`-coordinate `0` or `1`, and `1` on all other
links, at a small `s > 0`, has its plaquettes within `ε_* ℓ⁻²` of `1` and the traceless part
`4 cos s sin³ s σ¹` of its current at `⟨0, μ₀⟩` nonzero (`current_dir_pauliChar_apply` through
`current_congr_of_transverse_staples`). -/
theorem exists_curved_plaquette_tracelessCurrent_ne_of_slab {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (N : ℕ) [NeZero N] {εs : ℝ} (hεs : 0 < εs) :
    ∃ W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          εs / layerScale L 1 (fun _ ↦ univ) p.site ^ 2) ∧
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
        (Matrix.tracelessPartCLM (Fin 2)) 1 W ⟨0, μ₀⟩ ≠ 0 ∧
      ∀ l : LatticeLink (ι → ZMod (towerSize L N 1)) ι, l.site μ₀ ≠ 0 → l.site μ₀ ≠ 1 →
        W l = 1 := by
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
  let W : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
    fun l ↦ if l.site μ₀ = 0 ∨ l.site μ₀ = 1 then F l.dir else 1
  have hW : ∀ l, ‖((W l : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ 2 * s := by
    intro l
    by_cases hl : l.site μ₀ = 0 ∨ l.site μ₀ = 1
    · rw [show W l = F l.dir from ite_eq_left hl]
      exact hF l.dir
    · rw [show W l = 1 from ite_eq_right hl, OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have hls : ∀ x, layerScale L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L N 1)))) x = (L : ℝ) ^ 1 :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  have hcs : 4 * Real.cos s * Real.sin s ^ 3 ≠ 0 :=
    (mul_pos (mul_pos four_pos hcos) (pow_pos hsin 3)).ne'
  have hp0 : Matrix.pauli 0 ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [Matrix.pauli] at h01
  have hJ : current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
      (Matrix.tracelessPartCLM (Fin 2)) 1 W ⟨0, μ₀⟩ =
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N 1)))
        (Matrix.tracelessPartCLM (Fin 2)) 1 (fun l ↦ F l.dir) ⟨0, μ₀⟩ :=
    current_congr_of_transverse_staples _ _ _ _ fun ν hνμ b' m hm ↦
      ite_eq_left (site_apply_eq_zero_or_one_of_mem_pathLinks_stapleWord hνμ b' hm)
  refine ⟨W, fun p ↦ ?_, ?_, fun l h0 h1 ↦ ite_eq_right (by rintro (h | h) <;> contradiction)⟩
  · rw [hls, ← hηdef]
    exact (norm_plaquetteHolonomy_sub_one_le_four_mul _ _ hW p).trans (by linarith)
  · rw [hJ, current_dir_pauliChar_apply _ (μ₀ := μ₀) (ν₀ := ν₀) (Matrix.tracelessPartCLM (Fin 2))
      s F (congrArg Subtype.val hFμ) (congrArg Subtype.val hFν) hF1 0,
      Matrix.tracelessPartCLM_of_trace_eq_zero (Matrix.trace_pauli 0)]
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 hcs) hp0

end Background

namespace Multiscale

attribute [local instance] instDecidableEqLevelBondRows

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

/-- **`H P ≠ 0` at every curved background with a nonzero traceless current at `⟨0, μ₀⟩`**: for
`L ≥ 3` and `a > 0` there are `ν₀` and `ε₁ > 0` such that on every torus `(ℤ/L(N+1))^d`,
`ν₀ ≤ N + 1`, in the uniform geometry of depth one, at every background with its plaquettes within
`ε₁ ℓ⁻²` of `1` and a nonzero traceless current at `⟨0, μ₀⟩`, the current of the admissible `π` is
nonzero there and `(H P v)_p ≠ 0` for some `v`, `p`, `P = D G' R`. -/
theorem exists_torusHessianMatrix_mul_landau_apply_ne_zero_of_current [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ ν₀' : ℕ, ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ N : ℕ, ν₀' ≤ N + 1 →
      ∀ W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε₁ / layerScale L 1 (fun _ ↦ univ) p.site ^ 2) →
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))
        (Matrix.tracelessPartCLM (Fin 2)) 1 W ⟨0, μ₀⟩ ≠ 0 →
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W ⟨0, μ₀⟩ ≠ 0 ∧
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
  refine ⟨ν₀', ε₁, hε₁, fun N hN W hWε₁ hJ0 ↦ ?_⟩
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨N + 1, towerSize_eq 1⟩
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
  have hent := exists_torusHessianMatrix_mul_torusDiffMatrix_adjointColour_apply_ne_zero b
    (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj W (hx 0) hJ0
  obtain ⟨⟨c₀, a₀, hca⟩, hJ⟩ := hent
  have hQ := averageOn_cellKernelMatrix_mulVec_single_sub_single_eq_zero W 𝒜
    hxc1 hcc (EuclideanSpace.single a₀ 1)
  have hP := mul_inv_mul_multiscaleLandauProjection_mulVec_laplacianOn hgeom
    (fun _ _ h ↦ cellKernelMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB hQ
    ((torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val)
  have hrow := torusHessianMatrix_mul_torusDiffMatrix_mulVec_single_sub_single_apply b
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W hz₁ hz₂ c₀ (EuclideanSpace.single a₀ 1)
    (gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W 0 0 𝒜
      (EuclideanSpace.single a₀ 1))
  refine ⟨hJ,
    laplacianOn univ (fun l ↦ 𝒜 (W l)) *ᵥ fun w ↦
      ((Pi.single (0 : ι → ZMod (towerSize L (N + 1) 1)) (EuclideanSpace.single a₀ (1 : ℂ)) :
          (ι → ZMod (towerSize L (N + 1) 1)) → EuclideanSpace ℂ κ) -
        (Pi.single xc (gaugeAverageKernel L (N + 1) 1 contourFamily 1 (fun _ ↦ univ) W 0 0 𝒜
          (EuclideanSpace.single a₀ (1 : ℂ))) :
          (ι → ZMod (towerSize L (N + 1) 1)) → EuclideanSpace ℂ κ)) w.1.1 w.1.2,
    ((0, μ₀), c₀), ?_⟩
  rw [hP, mulVec_mulVec, hrow]
  simpa [PiLp.single_apply] using hca


/-- **A second jet of the new average at the flat field has a nonzero coordinate**: for `L ≥ 2`
there is `ν₁` such that on every torus `(ℤ/LN)^d`, `N ≥ ν₁`, for every coarse link `c` of depth one
and every real basis `b` of the self-adjoint `2 × 2` matrices, some coordinate of
`D²Q_c(1, ·)(0)[δ_l b_α, δ_{l'} b_β]` is nonzero: at the corners of the blocks of `c` the mixed
second jet is `(i / 2) [L^{-d} σ¹, -L^{-d} b_β] ≠ 0`
(`deriv_deriv_towerNewCoord_one_gaugeDirection`,
`AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv`, `Matrix.exists_lie_ne_zero_of_trace_eq_zero`). -/
theorem exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ ν₁ : ℕ, ∀ (N : ℕ) [NeZero N], ν₁ ≤ N → ∀ c : LatticeLink (ι → ZMod (towerSize L N 0)) ι,
      ∃ (l l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (α β i : κ),
        b.repr (fderiv ℝ (fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1 ↦
          towerNewCoord contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 Y c)) 0
            (Pi.single l (b α)) (Pi.single l' (b β))) i ≠ 0 := by
  obtain ⟨α₀, hα₀, C, -, ν₁, H⟩ := exists_norm_fderiv_fderiv_towerNewCoord_apply_le_of_layer
    (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) hL
  refine ⟨max ν₁ 2, fun N _ hN c ↦ ?_⟩
  obtain ⟨G, hG⟩ : ∃ G : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1 →
      selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      G = fun Y ↦ towerNewCoord contourFamily (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 Y c := ⟨_, rfl⟩
  rw [← hG]
  have hGa : AnalyticAt ℝ G 0 := by
    rw [hG]
    exact (H N 1 (le_of_max_le_left hN) 1 (fun _ ↦ univ)
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) _ le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) 1 0 le_rfl hα₀.le 0
      (Nat.zero_le 1) c _ (Or.inl rfl) (by simp [layer_const_univ])
      (fun p _ ↦ by simp [plaquetteHolonomy, squareHolonomy])).1
  have hp0 : Matrix.pauli 0 ≠ 0 := fun h0 ↦ by
    have h01 := congrFun (congrFun h0 0) 1
    simp [Matrix.pauli] at h01
  obtain ⟨β₀, hβ₀⟩ := Matrix.exists_lie_ne_zero_of_trace_eq_zero b (Matrix.trace_pauli 0) hp0
  let a₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 (Matrix.isHermitian_pauli 0)⟩
  have hD := deriv_deriv_towerNewCoord_one_gaugeDirection (A := Matrix (Fin 2) (Fin 2) ℂ) hL
    (le_of_max_le_right hN) c a₀ (b β₀)
  obtain ⟨va, hva⟩ : ∃ va : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1,
      va = gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
          (Pi.single (torusBlockSite L (towerSize L N 0) c.site 0) a₀) := ⟨_, rfl⟩
  obtain ⟨vb, hvb⟩ : ∃ vb : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1,
      vb = gaugeDirection (Pi.single · 1) (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ))
          (Pi.single (torusBlockSite L (towerSize L N 0) (c.target (Pi.single · 1)) 0) (b β₀)) :=
    ⟨_, rfl⟩
  rw [← hva, ← hvb] at hD
  have hD' : deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦
      (G (s • va + t • vb) : Matrix (Fin 2) (Fin 2) ℂ)) 0) 0 =
      (Complex.I / 2) • ⁅((((L : ℝ) ^ Fintype.card ι)⁻¹ • a₀ :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ),
        ((-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b β₀) : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ)⁆ := by
    rw [hG]
    exact hD
  let o : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    (selfAdjoint.submodule ℝ (Matrix (Fin 2) (Fin 2) ℂ)).subtypeL
  have hplane := AnalyticAt.deriv_deriv_plane_eq_fderiv_fderiv
    ((o.analyticAt (G 0)).comp hGa) va vb
  have hclm := ContDiffAt.fderiv_fderiv_clm_comp_comp_apply (𝕜' := ℝ) (f := G) ℝ
    (ContinuousLinearMap.id ℝ (FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L N 1)) o (x := 0)
    (by simpa using hGa.contDiffAt (n := 2)) va vb
  simp only [zero_add, Function.comp_def, ContinuousLinearMap.id_apply] at hplane hclm
  have hval : (fderiv ℝ (fderiv ℝ G) 0 va vb : Matrix (Fin 2) (Fin 2) ℂ) =
      (Complex.I / 2) • ⁅((((L : ℝ) ^ Fintype.card ι)⁻¹ • a₀ :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ),
        ((-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b β₀) : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ)⁆ := by
    rw [← hD']
    exact hclm.symm.trans hplane.symm
  have hc : ((L : ℝ) ^ Fintype.card ι)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L)))
  have hne : fderiv ℝ (fderiv ℝ G) 0 va vb ≠ 0 := by
    intro h0
    rw [h0, ZeroMemClass.coe_zero] at hval
    have e : ⁅((((L : ℝ) ^ Fintype.card ι)⁻¹ • a₀ :
        selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ),
        ((-(((L : ℝ) ^ Fintype.card ι)⁻¹ • b β₀) : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
          Matrix (Fin 2) (Fin 2) ℂ)⁆ = -((((L : ℝ) ^ Fintype.card ι)⁻¹ *
            ((L : ℝ) ^ Fintype.card ι)⁻¹) •
              ⁅Matrix.pauli 0, (b β₀ : Matrix (Fin 2) (Fin 2) ℂ)⁆) := by
      simp only [NegMemClass.coe_neg, selfAdjoint.val_smul, Ring.lie_def, mul_neg, neg_mul,
        smul_mul_smul_comm, smul_sub, a₀]
      abel
    rw [e, smul_neg, eq_comm, neg_eq_zero] at hval
    exact smul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero)
      (smul_ne_zero (mul_ne_zero hc hc) hβ₀) hval
  by_contra hall
  have hz : ∀ (l l' : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (α β : κ),
      fderiv ℝ (fderiv ℝ G) 0 (Pi.single l (b α)) (Pi.single l' (b β)) = 0 := by
    intro l l' α β
    refine b.repr.injective ?_
    ext i
    by_contra h
    exact hall ⟨l, l', α, β, i, by simpa using h⟩
  have hB : fderiv ℝ (fderiv ℝ G) 0 = 0 := by
    let PB := Pi.basis (fun _ : LatticeLink (ι → ZMod (towerSize L N 1)) ι ↦ b)
    refine ContinuousLinearMap.coe_injective (PB.ext fun j ↦ ?_)
    refine ContinuousLinearMap.coe_injective (PB.ext fun k ↦ ?_)
    simp [PB, hz]
  exact hne (by rw [hB]; rfl)

section Bond

omit [Fintype ι] [LinearOrder ι] in
/-- On the torus of depth one, a site of `μ₀`-coordinate `0` or `1` lies in a block of
`μ₀`-coordinate `0` (`L ≥ 2`). -/
theorem towerIndex_apply_eq_zero_of_apply_eq_zero_or_one {L N : ℕ} [NeZero L] [NeZero N]
    (hL : 2 ≤ L) (hN : 2 ≤ N) {μ₀ : ι} {x : ι → ZMod (towerSize L N 1)}
    (hx : x μ₀ = 0 ∨ x μ₀ = 1) : towerIndex L N 1 0 x μ₀ = 0 := by
  have hn : 1 < towerSize L N 1 := by
    rw [towerSize_eq, pow_one]
    nlinarith
  have hv : (x μ₀).val / L ^ (1 - 0) = 0 := by
    rcases hx with h | h
    · rw [h, ZMod.val_zero, Nat.zero_div]
    · rw [h, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn, Nat.sub_zero, pow_one,
        Nat.div_eq_of_lt (by omega)]
  simp only [towerIndex, hv, Nat.cast_zero]

omit [Fintype ι] in
/-- **A bond site of level one at `μ₀`-distance `2 L` from the origin**: the site
`2 L e_{μ₀}` is a block corner of side `L` and lies in the block `2 e_{μ₀}`. -/
theorem blockCorner_pi_single_two_mul_and_towerIndex {L N : ℕ} [NeZero L] [NeZero N]
    (hN : 3 ≤ N) (μ₀ : ι) :
    blockCorner L 1 (Pi.single μ₀ ((2 * L : ℕ) : ZMod (towerSize L N 1))) =
        Pi.single μ₀ ((2 * L : ℕ) : ZMod (towerSize L N 1)) ∧
      towerIndex L N 1 0 (Pi.single μ₀ ((2 * L : ℕ) : ZMod (towerSize L N 1))) =
        Pi.single μ₀ (2 : ZMod (towerSize L N 0)) := by
  have hL : 0 < L := NeZero.pos L
  have hlt : 2 * L < towerSize L N 1 := by
    rw [towerSize_eq, pow_one]
    nlinarith
  have hv : ((2 * L : ℕ) : ZMod (towerSize L N 1)).val = 2 * L := ZMod.val_cast_of_lt hlt
  constructor
  · funext ν
    by_cases hν : ν = μ₀
    · subst hν
      simp only [blockCorner, Pi.single_eq_same, hv, pow_one, Nat.mul_div_cancel _ hL]
    · simp only [blockCorner, Pi.single_eq_of_ne hν, ZMod.val_zero, Nat.zero_div, zero_mul,
        Nat.cast_zero]
  · funext ν
    by_cases hν : ν = μ₀
    · subst hν
      simp only [towerIndex, Pi.single_eq_same, hv, Nat.sub_zero, pow_one,
        Nat.mul_div_cancel _ hL]
      norm_num
    · simp only [towerIndex, Pi.single_eq_of_ne hν, ZMod.val_zero, Nat.zero_div, Nat.cast_zero]

end Bond

section Joint

/-- **A joint witness of the columns of `H₁` with a nonzero current, a nonzero second-jet matrix
and `(H - Ξ) P ≠ 0`**: at one datum (`2 × 2` matrices, depth `K = k = 1`, the uniform geometry, the
background of `exists_curved_plaquette_tracelessCurrent_ne_of_slab`, the theorem at its rate `μ₀`)
the hypotheses of `exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le` hold
with
`ε > 0`, `ε_J > 0`, the current nonzero at `⟨0, μ₀⟩`, a real multiplier of class `B_φ > 0` whose
second-jet matrix `Ξ` is nonzero (the multiplier sits at the bond of level one at `2 L e_{μ₀}`,
where the background is flat on both blocks and the second jet is that of the flat field,
`exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero`), `(H - Ξ) P ≠ 0`, and the conclusion.

Exercises: (i) premise satisfiability, jointly; (iii) the current, `Ξ` and `(H - Ξ) P` are nonzero
in the same example, with `ε, ε_J, B_φ > 0`. Not (ii). -/
theorem pullbackGauge_constrainedMinimizer_sub_single_nondegenerate_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ r₀ C₀ C₁ C₂ : ℝ, 0 < r₀ ∧ ∃ (N : ℕ)
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ Bφ : ℝ)
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 (fun _ ↦ univ) →
        κ → ℂ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun _ ↦ univ
      0 < ε ∧ 0 < εJ ∧ 0 < Bφ ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨0, μ₀⟩ ≠ 0 ∧
      (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) ∧ (∀ c i, star (φm c i) = φm c i) ∧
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
      Ξ ≠ 0 ∧ (torusHessianMatrix b τᵣ W - Ξ) * P ≠ 0 ∧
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
                  (Pi.single c.1.1.2 1 : ι → ZMod (towerSize L (N + 1) 1))))) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL1 : 1 ≤ L := by omega
  have hL2 : 2 ≤ L := by omega
  obtain ⟨r₀, hr₀, H4⟩ := exists_norm_pullbackGauge_constrainedMinimizer_sub_mul_mulVec_single_le b
    τ htr hb (ι := ι) (κ := κ) hL ha proj hproj
  obtain ⟨C₀, C₁, C₂, Bs, εs, εJs, ϱs, νs, -, -, -, hBs, hεs, hεJs, H⟩ := H4 r₀ hr₀ le_rfl
  obtain ⟨ν₀', ε₁, hε₁, HP⟩ :=
    exists_torusHessianMatrix_mul_landau_apply_ne_zero_of_current b τ htr hb hL hμν
      ha proj hproj
  obtain ⟨ν₁, HJ⟩ := exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero (ι := ι) b hL2
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max (max νs ν₀') (max ν₁ 5) := ⟨_, rfl⟩
  have hM1 : νs ≤ M + 1 := by omega
  have hM2 : ν₀' ≤ M + 1 := by omega
  have hM3 : ν₁ ≤ M + 1 := by omega
  have hM4 : 5 ≤ M + 1 := by omega
  have hpz : proj (Matrix.pauli 0) ≠ 0 := proj_pauli_zero_ne_zero b τ hb proj hproj
  have hpr : 0 < ‖proj‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) (Ne.symm fun h0 ↦ hpz ?_)
    rw [(ContinuousLinearMap.opNorm_zero_iff (f := proj)).1 h0]
    exact _root_.zero_apply _
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨μ₀⟩)
  have hc0 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) :=
    mul_pos (mul_pos (mul_pos two_pos hι) hpr) (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = min εs (min ε₁ (εJs /
      (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1))) := ⟨_, rfl⟩
  have hεt : 0 < ε := by
    rw [hεdef]
    exact lt_min hεs (lt_min hε₁ (div_pos hεJs (by linarith)))
  have hεs₁ : ε ≤ εs := by
    rw [hεdef]
    exact min_le_left _ _
  have hε₁' : ε ≤ ε₁ := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have h1 : ε ≤ εJs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨W, hW, hJ0, hflat⟩ := exists_curved_plaquette_tracelessCurrent_ne_of_slab (L := L) hμν
    (M + 1) hεt
  have hls : ∀ x, 0 < layerScale L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (M + 1) 1)))) x :=
    fun x ↦ layerScale_pos (k := 1) hL1 x
  have hWε₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (M + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        ε₁ / layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (M + 1) 1))))
          p.site ^ 2 := fun p ↦
    (hW p).trans (div_le_div_of_nonneg_right hε₁' (pow_nonneg (hls _).le 2))
  obtain ⟨hJ, v, p, hv⟩ := HP M hM2 W hWε₁ hJ0
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (M + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨_, towerSize_eq 1⟩
  have hcur := fun l ↦ norm_current_le_of_plaquette_layerScale_pow hL1 hgeom.nested
    (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) le_rfl proj W hεt.le hW l
  have hεJm : 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε ≤ εJs := by
    calc 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε ≤
          (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) * ε :=
        mul_le_mul_of_nonneg_right (by linarith) hεt.le
      _ ≤ (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) *
          (εJs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = εJs := mul_div_cancel₀ _ (by linarith)
  have hω : ∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L (M + 1) 1))) L 1
      (fun _ ↦ univ), 0 ≤ ((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4 := fun _ ↦ by positivity
  obtain ⟨B₁, hB₁, HB⟩ := Matrix.exists_pos_forall_sub_mulVec_apply_ne_zero
    (torusHessianMatrix b τᵣ W)
    (fun (c : LevelBond (univ : Finset (ι → ZMod (towerSize L (M + 1) 1))) L 1 (fun _ ↦ univ))
      (i : κ) ↦
      Matrix.of fun p q : ((ι → ZMod (towerSize L (M + 1) 1)) × ι) × κ ↦
        ((b.repr (fderiv ℝ
          (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
            fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
                towerNewCoord contourFamily W (1 - (c.1.1.1 : ℕ)) Y
                  ⟨towerIndex L (M + 1) 1 (1 - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩)
            Yf) 0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
              ℝ) : ℂ))
    hω _ hv
  have hB : 0 < min B₁ Bs := lt_min hB₁ hBs
  -- the bond of level one at `2 L e_{μ₀}` and its coarse link `⟨2 e_{μ₀}, μ₀⟩`
  obtain ⟨hys, htow⟩ := blockCorner_pi_single_two_mul_and_towerIndex (L := L) (N := M + 1)
    (by omega) μ₀
  let cs : LevelBond (univ : Finset (ι → ZMod (towerSize L (M + 1) 1))) L 1 (fun _ ↦ univ) :=
    ⟨((⟨1, Nat.lt_succ_self 1⟩, Pi.single μ₀ ((2 * L : ℕ) : ZMod (towerSize L (M + 1) 1))), μ₀),
      hys, fun x _ ↦ (layer_const_univ 1 x).le, fun x _ ↦ (layer_const_univ 1 x).le,
      Or.inl (layer_const_univ 1 _), Or.inl (mem_univ _)⟩
  obtain ⟨l, l', α, β, i, hent⟩ := HJ (M + 1) hM3 ⟨Pi.single μ₀ 2, μ₀⟩
  have h2ne : (2 : ZMod (towerSize L (M + 1) 0)) ≠ 0 := by
    have h : ((2 : ℕ) : ZMod (towerSize L (M + 1) 0)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd two_pos hd
      simp only [towerSize_zero] at this
      omega
    exact_mod_cast h
  have h3ne : (3 : ZMod (towerSize L (M + 1) 0)) ≠ 0 := by
    have h : ((3 : ℕ) : ZMod (towerSize L (M + 1) 0)) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro hd
      have := Nat.le_of_dvd (by norm_num) hd
      simp only [towerSize_zero] at this
      omega
    exact_mod_cast h
  have h21ne : (2 + 1 : ZMod (towerSize L (M + 1) 0)) ≠ 0 := by
    norm_num
    exact h3ne
  have e2 : (Pi.single μ₀ (2 : ZMod (towerSize L (M + 1) 0)) : ι → ZMod (towerSize L (M + 1) 0))
      μ₀ = 2 := Pi.single_eq_same μ₀ 2
  have e3 : ((Pi.single μ₀ (2 : ZMod (towerSize L (M + 1) 0)) + Pi.single μ₀ 1 :
      ι → ZMod (towerSize L (M + 1) 0))) μ₀ = 2 + 1 := by
    rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_same]
  have hloc : (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
      towerNewCoord contourFamily W 0 Y ⟨Pi.single μ₀ 2, μ₀⟩) = fun Y ↦
        towerNewCoord contourFamily (1 : LatticeLink (ι → ZMod (towerSize L (M + 1) 1)) ι →
          unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 Y ⟨Pi.single μ₀ 2, μ₀⟩ := by
    funext Y
    refine towerNewCoord_apply_congr_of_towerIndex isContourChoice_contourFamily (Nat.zero_le 1)
      _ fun m hm _ ↦ ⟨hflat m (fun h0 ↦ ?_) (fun h0 ↦ ?_), rfl⟩
    · have hz := towerIndex_apply_eq_zero_of_apply_eq_zero_or_one hL2 (by omega) (Or.inl h0)
      rcases hm with hm | hm <;> rw [hm] at hz
      · exact h2ne (e2.symm.trans hz)
      · exact h21ne (e3.symm.trans hz)
    · have hz := towerIndex_apply_eq_zero_of_apply_eq_zero_or_one hL2 (by omega) (Or.inr h0)
      rcases hm with hm | hm <;> rw [hm] at hz
      · exact h2ne (e2.symm.trans hz)
      · exact h21ne (e3.symm.trans hz)
  -- the multiplier at the bond and the colour `i`
  let φs : LevelBond (univ : Finset (ι → ZMod (towerSize L (M + 1) 1))) L 1 (fun _ ↦ univ) →
      κ → ℂ := fun c j ↦ if c = cs ∧ j = i then
        ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (cs.1.1.1 : ℕ) /
          ((L : ℝ) ^ (cs.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ) else 0
  have hφ : ∀ c j, ‖φs c j‖ ≤ min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4) := by
    intro c j
    by_cases hcj : c = cs ∧ j = i
    · have e : φs c j = ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (cs.1.1.1 : ℕ) /
          ((L : ℝ) ^ (cs.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ) := ite_eq_left hcj
      rw [e, Complex.norm_real, Real.norm_eq_abs, hcj.1]
      exact (abs_of_nonneg (mul_nonneg hB.le (hω cs))).le
    · have e : φs c j = 0 := ite_eq_right hcj
      rw [e, norm_zero]
      exact mul_nonneg hB.le (hω c)
  have hφr : ∀ c j, star (φs c j) = φs c j := by
    intro c j
    by_cases hcj : c = cs ∧ j = i
    · have e : φs c j = ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (cs.1.1.1 : ℕ) /
          ((L : ℝ) ^ (cs.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ) := ite_eq_left hcj
      rw [e]
      exact Complex.conj_ofReal _
    · have e : φs c j = 0 := ite_eq_right hcj
      rw [e, star_zero]
  refine ⟨r₀, C₀, C₁, C₂, hr₀, M, W, ε, 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) * ε,
    min B₁ Bs, φs, ?_⟩
  intro Ω
  refine ⟨hεt, mul_pos hc0 hεt, hB, hW, hcur, hJ, hφ, hφr, ?_⟩
  intro Qb Wb Q' D Rℓ P Ξ
  refine ⟨?_, fun hFP ↦ HB (min B₁ Bs) φs (min_le_left _ _) hφ ?_, fun c x ν ↦
    H (M + 1) 1 1 (fun _ ↦ univ) hgeom le_rfl hM1 ϱs le_rfl
      (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) W ε hεt.le hεs₁ hW _
      (mul_pos hc0 hεt).le hεJm hcur _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl φs (min B₁ Bs) hB.le
      (min_le_right _ _) hφ hφr _ rfl c x ν⟩
  · intro hΞ
    have h0 := congrFun (congrFun hΞ ((l.site, l.dir), α)) ((l'.site, l'.dir), β)
    have hsum : ∀ X : LevelBond (univ : Finset (ι → ZMod (towerSize L (M + 1) 1))) L 1
        (fun _ ↦ univ) → κ → ℂ, ∑ c, ∑ j, φs c j * X c j =
          ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (cs.1.1.1 : ℕ) /
            ((L : ℝ) ^ (cs.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ) * X cs i := by
      intro X
      rw [Fintype.sum_eq_single cs fun c hc ↦ by simp [φs, hc],
        Fintype.sum_eq_single i fun j hj ↦ by simp [φs, hj]]
      simp [φs]
    simp only [Ξ, Matrix.of_apply, Matrix.zero_apply] at h0
    rw [hsum] at h0
    refine hent ?_
    have hr : ((min B₁ Bs * (((L : ℝ) ^ Fintype.card ι) ^ (cs.1.1.1 : ℕ) /
        ((L : ℝ) ^ (cs.1.1.1 : ℕ)) ^ 4) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (mul_pos hB (div_pos (pow_pos (pow_pos (Nat.cast_pos.2
        (NeZero.pos L)) _) _) (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) _))).ne'
    have h0' := (mul_eq_zero.1 h0).resolve_left hr
    rw [Complex.ofReal_eq_zero] at h0'
    have e1 : (fun Yf : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
        fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
          towerNewCoord contourFamily W (1 - (cs.1.1.1 : ℕ)) Y
            ⟨towerIndex L (M + 1) 1 (1 - (cs.1.1.1 : ℕ)) cs.1.1.2, cs.1.2⟩) Yf) =
        fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
          towerNewCoord contourFamily (1 : LatticeLink (ι → ZMod (towerSize L (M + 1) 1)) ι →
            unitary (Matrix (Fin 2) (Fin 2) ℂ)) 0 Y ⟨Pi.single μ₀ 2, μ₀⟩) := by
      change fderiv ℝ (fun Y : FineField ι (Matrix (Fin 2) (Fin 2) ℂ) L (M + 1) 1 ↦
          towerNewCoord contourFamily W 0 Y
            ⟨towerIndex L (M + 1) 1 0 (Pi.single μ₀ ((2 * L : ℕ) : ZMod (towerSize L (M + 1) 1))),
              μ₀⟩) = _
      rw [htow, hloc]
    rw [e1] at h0'
    exact h0'
  · have h1 := congrArg (fun M ↦ (M *ᵥ v) p) hFP
    simp only [zero_mulVec, Pi.zero_apply] at h1
    rw [← mulVec_mulVec] at h1
    exact h1

end Joint

end Witness

end Multiscale

end LatticeGauge

/-- info:
'LatticeGauge.site_apply_eq_zero_or_one_of_mem_pathLinks_stapleWord'
depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.site_apply_eq_zero_or_one_of_mem_pathLinks_stapleWord

/-- info:
'LatticeGauge.exists_curved_plaquette_tracelessCurrent_ne_of_slab'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_curved_plaquette_tracelessCurrent_ne_of_slab

/-- info:
'LatticeGauge.Multiscale.exists_torusHessianMatrix_mul_landau_apply_ne_zero_of_current'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_torusHessianMatrix_mul_landau_apply_ne_zero_of_current

/-- info:
'LatticeGauge.Multiscale.exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_repr_fderiv_fderiv_towerNewCoord_one_ne_zero

/-- info:
'LatticeGauge.Multiscale.towerIndex_apply_eq_zero_of_apply_eq_zero_or_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.towerIndex_apply_eq_zero_of_apply_eq_zero_or_one

/-- info:
'LatticeGauge.Multiscale.blockCorner_pi_single_two_mul_and_towerIndex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockCorner_pi_single_two_mul_and_towerIndex

/-- info:
'LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_single_nondegenerate_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.pullbackGauge_constrainedMinimizer_sub_single_nondegenerate_witness
