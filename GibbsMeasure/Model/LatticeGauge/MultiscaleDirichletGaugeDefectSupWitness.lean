/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectSup
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichletGaugeDefectAdjointSup
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerCurrentWitness
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness

/-!
# A curved witness of the gauge defect with Dirichlet conditions on a domain

The hypotheses of `IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le` and of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le` hold together on a
domain `S ≠ univ`: `2 × 2` matrices with the adjoint representation, the contour
frames, the depth-one geometry whose `Ω₁` is the block of side `L` of the origin, a centred box
`S` far from `Ω₁`, the curved background with a nonzero current of
`exists_curved_plaquette_current_ne_depth_one`, and `Ξ = 1`.

## Main statements

* `norm_euclideanField_smul_one_mulVec_le_iSup`: a real multiple of the identity is in the sup form;
  `norm_euclideanField_one_mulVec_le_iSup` is its case `η = 1`.
* `exists_curved_domain_datum_current_le`: the domain, the geometry and the curved background, with
  the current at most `ε_* L`; `exists_curved_domain_datum` without that bound.
* `norm_extend_gaugeDefect_on_zpow_le_domain_current_witness`: the joint witness of `𝒲_S`.
* `norm_extend_gaugeDefect_on_conjTranspose_zpow_le_domain_current_witness`: that of `𝒲_Sᴴ`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Identity

variable {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **A real multiple of the identity in the sup form**:
`‖(η v)(x)‖ ≤ η e ℓ(x)⁻² sup_{dist(y, x) ≤ r ℓ(x)} ‖v(y)‖` when `η ≥ 0`, `ℓ² ≤ e` at every site and
`r ≥ 0` (`norm_euclideanField_one_mulVec_le_iSup` is the case `η = 1`). -/
theorem norm_euclideanField_smul_one_mulVec_le_iSup {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hL : 0 < L) {r e η : ℝ} (hr : 0 ≤ r) (hη : 0 ≤ η) (he : ∀ x, layerScale L k Ω x ^ 2 ≤ e)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) :
    ‖euclideanField (((η : ℂ) •
        (1 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)) *ᵥ v) x‖ ≤
      η * e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖ := by
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL x.1
  have hmem : ((𝕋).dist x.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1 := by
    rw [SimpleGraph.dist_self, Nat.cast_zero]
    exact mul_nonneg hr hℓ.le
  have hs := le_ciSup (f := fun y : {y : (ι → ZMod n) × ι //
    ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1} ↦ ‖euclideanField v y.1‖)
    (Set.finite_range _).bddAbove ⟨x, hmem⟩
  have h1 : 1 ≤ e / layerScale L k Ω x.1 ^ 2 := (one_le_div (pow_pos hℓ 2)).2 (he x.1)
  have h : ‖euclideanField v x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
      ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
        ‖euclideanField v y.1‖ :=
    hs.trans (le_mul_of_one_le_left ((norm_nonneg _).trans hs) h1)
  have e1 : ((η : ℂ) •
      (1 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)) *ᵥ v = (η : ℂ) • v := by
    rw [Matrix.smul_mulVec, one_mulVec]
  have e2 : euclideanField ((η : ℂ) • v) x = (η : ℂ) • euclideanField v x := by
    ext i
    simp [euclideanField]
  rw [e1, e2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hη]
  refine (mul_le_mul_of_nonneg_left h hη).trans_eq ?_
  ring

/-- **The identity in the sup form**: `‖v(x)‖ ≤ e ℓ(x)⁻² sup_{dist(y, x) ≤ r ℓ(x)} ‖v(y)‖` when
`ℓ² ≤ e` at every site and `r ≥ 0`. -/
theorem norm_euclideanField_one_mulVec_le_iSup {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hL : 0 < L) {r e : ℝ} (hr : 0 ≤ r) (he : ∀ x, layerScale L k Ω x ^ 2 ≤ e)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι) :
    ‖euclideanField ((1 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) *ᵥ v)
        x‖ ≤
      e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // ((𝕋).dist y.1 x.1 : ℝ) ≤ r * layerScale L k Ω x.1},
          ‖euclideanField v y.1‖ := by
  have h := norm_euclideanField_smul_one_mulVec_le_iSup hL hr zero_le_one he v x
  rwa [Complex.ofReal_one, one_smul, one_mul] at h

end Identity

section Witness

open scoped Matrix.Norms.L2Operator MatrixOrder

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

omit [Fintype κ] in
include hb in
/-- **A curved datum on a domain `S ≠ univ` with a bounded current**: for every `ϱ₀`, `ε_* > 0`
and `ν_*` there are a torus of depth one with base `N + 1 ≥ ν_*` whose `Ω₁` is the block of side `L`
of the origin, a centred box `S ⊇ Ω₁`, `S ≠ univ`, with `Sᶜ` farther than `ϱ₀` from `Ω₁`, and a
background (`2 × 2` matrices) curved at every plaquette of the `(μ₀, ν₀)` planes with a current
nonzero at every link along `μ₀`, whose plaquettes are within `ε ℓ⁻²` of `1` (`0 < ε ≤ ε_*`) and
whose current is at most `ε_J ℓ⁻³`, `0 < ε_J ≤ ε_* L`. -/
theorem exists_curved_domain_datum_current_le [Nonempty κ] {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (ϱ₀ : ℝ) {εs : ℝ} (hεs : 0 < εs) (νs : ℕ) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      νs ≤ N + 1 ∧ 0 < ε ∧ ε ≤ εs ∧ 0 < εJ ∧ IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧ εJ ≤ εs * L := by
  have hL0 : 0 < L := NeZero.pos L
  have hL1 : 1 ≤ L := hL0
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌈ϱ₀⌉₊ := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = max νs (2 * (L + R) + 1) := ⟨_, rfl⟩
  obtain ⟨Ω', W, ε, εJ, -, -, hε, hεs', hεJ, hεJs, hW, hJ, hcurv, -, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b τ hb (L := L) hμν N
      (div_pos hεs (pow_pos hLpos 2)) proj hproj
  have hνN : νs ≤ N + 1 := ((le_max_left _ _).trans_eq hN.symm).trans (Nat.le_succ N)
  have hn : 2 * (L + R) < towerSize L (N + 1) 1 := by
    have h1 : 2 * (L + R) + 1 ≤ N := (le_max_right _ _).trans_eq hN.symm
    have h2 : 1 * (N + 1) ≤ L * (N + 1) := Nat.mul_le_mul hL1 le_rfl
    rw [towerSize_eq, pow_one]
    omega
  have hRϱ : ϱ₀ ≤ (R : ℝ) := hR ▸ Nat.le_ceil ϱ₀
  have key : ∀ (m : ℕ) (X t l l' : ℝ), 0 ≤ t → 1 ≤ l' → 0 < l → l ≤ L → X ≤ t / l' ^ m →
      X ≤ t * (L : ℝ) ^ m / l ^ m := fun m X t l l' ht hl' hl hlL h ↦
    calc X ≤ t / l' ^ m := h
      _ ≤ t := div_le_self ht (one_le_pow₀ hl')
      _ = t * (L : ℝ) ^ m / (L : ℝ) ^ m :=
        (mul_div_cancel_right₀ t (pow_ne_zero m hLpos.ne')).symm
      _ ≤ t * (L : ℝ) ^ m / l ^ m :=
        div_le_div_of_nonneg_left (mul_nonneg ht (pow_nonneg hLpos.le m)) (pow_pos hl m)
          (pow_le_pow_left₀ hl.le hlL m)
  refine ⟨N, torusBox (0 - fun _ ↦ ((L + R : ℕ) : ZMod (towerSize L (N + 1) 1))) (2 * (L + R)),
    W, ε * (L : ℝ) ^ 2, εJ * (L : ℝ) ^ 3, ?_⟩
  intro Ω
  have hgeom : IsMultiscaleGeometry L 1 Ω :=
    isMultiscaleGeometry_blockOfOrigin hL1 ⟨N + 1, by rw [towerSize_eq, pow_one]⟩
  have hℓL : ∀ x, layerScale L 1 Ω x ≤ L := fun x ↦
    (pow_le_pow_right₀ hL1R (layer_le 1 Ω x)).trans_eq (pow_one _)
  have hΩbox : ∀ y ∈ Ω 1,
      y ∈ torusBox (0 - fun _ ↦ (L : ZMod (towerSize L (N + 1) 1))) (2 * L) := by
    intro y hy
    have hy' : blockCorner L 1 y = 0 := by simpa [Ω] using hy
    rw [mem_torusBox_iff_val]
    intro ν
    have hv := congrArg (fun z : ι → ZMod (towerSize L (N + 1) 1) ↦ (z ν).val) hy'
    simp only [val_blockCorner, pow_one, Pi.zero_apply, ZMod.val_zero] at hv
    have hdiv : (y ν).val / L < 1 := by
      rw [(Nat.mul_eq_zero.1 hv).resolve_right (by omega)]
      exact zero_lt_one
    have hlt : (y ν).val < 1 * L := (Nat.div_lt_iff_lt_mul hL0).1 hdiv
    have hLv : (L : ZMod (towerSize L (N + 1) 1)).val = L := ZMod.val_natCast_of_lt (by omega)
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add]
    rw [ZMod.val_add_of_lt (by rw [hLv]; omega), hLv]
    omega
  have h0 : blockCorner L 1 (0 : ι → ZMod (towerSize L (N + 1) 1)) = 0 := by
    funext μ
    simp [blockCorner]
  have hsepS : ∀ x ∉ torusBox (0 - fun _ ↦ ((L + R : ℕ) : ZMod (towerSize L (N + 1) 1)))
      (2 * (L + R)), ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y := by
    intro x hx y hy
    have h := sub_lt_dist_of_notMem_torusBox (Nat.le_add_right L R) hx (hΩbox y hy)
    rw [Nat.add_sub_cancel_left] at h
    exact hRϱ.trans_lt (by exact_mod_cast h)
  have hSne : torusBox (0 - fun _ : ι ↦ ((L + R : ℕ) : ZMod (towerSize L (N + 1) 1)))
      (2 * (L + R)) ≠ univ := by
    intro hS
    have hx : (fun _ : ι ↦ ((L + R : ℕ) : ZMod (towerSize L (N + 1) 1))) ∈
        torusBox (0 - fun _ ↦ ((L + R : ℕ) : ZMod (towerSize L (N + 1) 1))) (2 * (L + R)) := by
      rw [hS]
      exact mem_univ _
    rw [mem_torusBox_iff_val] at hx
    have h := hx μ₀
    simp only [Pi.sub_apply, Pi.zero_apply, zero_sub, sub_neg_eq_add] at h
    rw [← Nat.cast_add, ZMod.val_natCast_of_lt (by omega)] at h
    omega
  refine ⟨hνN, mul_pos hε (pow_pos hLpos 2), (le_div_iff₀ (pow_pos hLpos 2)).1 hεs',
    mul_pos hεJ (pow_pos hLpos 3), hgeom, ⟨0, by simpa [Ω] using h0⟩,
    fun y hy ↦ torusBox_sub_subset (Nat.le_add_right L R) hn.le 0 (hΩbox y hy), hSne, hsepS,
    fun pl ↦ key 2 _ _ _ _ hε.le (one_le_layerScale (k := 1) (Ω := Ω') hL1 pl.site)
      (layerScale_pos hL0 _) (hℓL _) (hW pl), hcurv,
    fun l ↦ key 3 _ _ _ _ hεJ.le (one_le_layerScale (k := 1) (Ω := Ω') hL1 l.site)
      (layerScale_pos hL0 _) (hℓL _) (hJ l), hcur,
    (mul_le_mul_of_nonneg_right hεJs (pow_pos hLpos 3).le).trans_eq (by
      rw [div_mul_eq_mul_div, div_eq_iff (pow_pos hLpos 2).ne']
      ring)⟩

omit [Fintype κ] in
include hb in
/-- **A curved datum on a domain `S ≠ univ`**: for every `ϱ₀`, `ε_* > 0` and `ν_*` there are a
torus of depth one with base `N + 1 ≥ ν_*` whose `Ω₁` is the block of side `L` of the origin, a
centred box `S ⊇ Ω₁`, `S ≠ univ`, with `Sᶜ` farther than `ϱ₀` from `Ω₁`, and a background (`2 × 2`
matrices) curved at every plaquette of the `(μ₀, ν₀)` planes with a current nonzero at every link
along `μ₀`, whose plaquettes are within `ε ℓ⁻²` of `1` (`0 < ε ≤ ε_*`) and whose current is at most
`ε_J ℓ⁻³`, `ε_J > 0`. -/
theorem exists_curved_domain_datum [Nonempty κ] {L : ℕ} [NeZero L] {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (ϱ₀ : ℝ) {εs : ℝ} (hεs : 0 < εs) (νs : ℕ) :
    ∃ (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      νs ≤ N + 1 ∧ 0 < ε ∧ ε ≤ εs ∧ 0 < εJ ∧ IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) := by
  obtain ⟨N, S, W, ε, εJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, -⟩ :=
    exists_curved_domain_datum_current_le b τ hb (L := L) hμν proj hproj ϱ₀ hεs νs
  exact ⟨N, S, W, ε, εJ, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩

/-- **The joint witness of the gauge defect with Dirichlet conditions on a domain `S ≠ univ` at a
current-carrying curved background**: for the constants of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_zpow_le` at the contour frames of `2 × 2`
matrices (radius `r = 1`), there are a torus of depth `1` whose `Ω₁` is the block of side `L` of
the origin, a centred box `S ⊋ Ω₁` with `S^c` farther than `ϱ₀` from `Ω₁`, a curved background with
`ε, ε_J > 0` and a nonzero current, and `Ξ = 1` with `e = L²`, at which all its hypotheses hold and
its conclusion is stated for every ordering, contour choice, rate and source.

Exercises: (i) premise satisfiability, jointly; (iii) `S ≠ univ` with `Ω₁` nonempty and inside `S`,
the curvature at every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the current nonzero
at every link along `μ₀`, `Ξ ≠ 0` and `e > 0` are stated in the same example. Not (ii). NOT shown:
a nonzero left-hand side or a lower bound; a `Ξ` other than the identity (its sup form is used at
`y = x` only). -/
theorem norm_extend_gaugeDefect_on_zpow_le_domain_current_witness [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (p : ℤ) :
    ∃ (C CΞ lam₀ ϱ₀ : ℝ) (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C ∧ 0 ≤ CΞ ∧ 0 < lam₀ ∧ 0 < ε ∧ 0 < εJ ∧ IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField ((1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) *ᵥ v) x‖ ≤
          (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1))
        (s : (ι → ZMod (towerSize L (N + 1) 1)) × κ → ℂ) (A : ℝ),
      (∀ y, ‖euclideanField s y‖ ≤ A * layerScale L 1 Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω y c₀))) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
      ‖euclideanField (Function.extend Subtype.val
        (((torusHessianMatrix b τᵣ W - 1).submatrix
            (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
          (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
            (Subtype.val : BondOn S κ → _)
            (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)) *ᵥ
          ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
            (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                (layer 1 Ω c) z 𝒜)) a *ᵥ
                fun z : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} ↦ s z.1))) 0)
          (x, μ)‖ ≤
        (C * εJ + CΞ * (L : ℝ) ^ 2) * A * layerScale L 1 Ω x ^ (p - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω x c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτs : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (star x)).re = ((PositiveContinuousLinearMap.ofClass τ :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCρ
    (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
        (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, CΞ, lam₀, ϱ₀, ε₂, ν₁, hC0, hCΞ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_zpow_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL ha zero_le_one p
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν proj hproj ϱ₀ hε₂ ν₁
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  exact ⟨C, CΞ, lam₀, ϱ₀, N, S, W, ε, εJ, hC0, hCΞ, hlam₀, hε, hεJ, hgeom, hne, hΩS, hSne,
    hsepS, hU, hcurv, hJ, hcur, one_ne_zero,
    norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _),
    fun o ho ho' F hF lam hlam hlamle c₀ s A hs x μ ↦ H (N + 1) 1 1 _ hgeom le_rfl
      (Nat.zero_le _) hνN (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho'
      F hF W ε hε.le hεε hU εJ hεJ.le hJ 1 ((L : ℝ) ^ 2) (pow_pos hLpos 2).le
      (norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _)) lam hlam hlamle c₀ s A hs
      x μ⟩

/-- **The joint witness of the adjoint gauge defect with Dirichlet conditions on a domain
`S ≠ univ` at a current-carrying curved background**: the hypotheses of
`IsUniformAveragingFrame.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le` (radius `r = 1`)
hold together at the datum of `exists_curved_domain_datum` with the Hermitian `Ξ = 1`, `e = L²`, and
its conclusion is stated for every ordering, contour choice, rate and `1`-form on the links of `S`.

Exercises: (i) premise satisfiability, jointly; (iii) `S ≠ univ` with `Ω₁` nonempty and inside `S`,
the curvature at every plaquette of the `(μ₀, ν₀)` planes, `ε > 0`, `ε_J > 0`, the current nonzero
at every link along `μ₀`, `Ξ` Hermitian with `Ξ ≠ 0` and `e > 0` are stated in the same example.
Not (ii). NOT shown: a nonzero left-hand side or a lower bound; a `Ξ` other than the identity. -/
theorem norm_extend_gaugeDefect_on_conjTranspose_zpow_le_domain_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z))
    (q : ℤ) :
    ∃ (C CΞ lam₀ ϱ₀ : ℝ) (N : ℕ) (S : Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      let Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)) := fun j ↦
        if j = 1 then univ.filter (fun x ↦ blockCorner L 1 x = 0) else univ
      0 ≤ C ∧ 0 ≤ CΞ ∧ 0 < lam₀ ∧ 0 < ε ∧ 0 < εJ ∧ IsMultiscaleGeometry L 1 Ω ∧
      (Ω 1).Nonempty ∧ Ω 1 ⊆ S ∧ S ≠ univ ∧
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist x y) ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) :
          Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤ ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ).IsHermitian ∧
      (1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) ≠ 0 ∧
      (∀ (v : ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ → ℂ)
          (x : (ι → ZMod (towerSize L (N + 1) 1)) × ι),
        ‖euclideanField ((1 : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
          (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ) *ᵥ v) x‖ ≤
          (L : ℝ) ^ 2 / layerScale L 1 Ω x.1 ^ 2 *
            ⨆ y : {y : (ι → ZMod (towerSize L (N + 1) 1)) × ι // ((SimpleGraph.addCayley
              (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))).dist
                y.1 x.1 : ℝ) ≤ 1 * layerScale L 1 Ω x.1}, ‖euclideanField v y.1‖) ∧
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ lam : ℝ, 0 ≤ lam → lam ≤ lam₀ →
      ∀ (c₀ : ι → ZMod (towerSize L (N + 1) 1)) (a' : BondOn S κ → ℂ) (A : ℝ),
      (∀ l : (ι → ZMod (towerSize L (N + 1) 1)) × ι, ‖euclideanField (Function.extend
          (Subtype.val : BondOn S κ → ((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) a' 0) l‖ ≤
        A * layerScale L 1 Ω l.1 ^ q *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω l.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L (N + 1) 1),
      ‖euclideanField (Function.extend
        (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _)
        (multiscaleLandauProjection S L 1 Ω (fun l ↦ 𝒜 (W l))
          (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
            (layer 1 Ω c) z 𝒜)) a *ᵥ
          ((multiscaleOperatorOn S L 1 Ω (fun l ↦ 𝒜 (W l))
              (cellKernelMatrix L 1 Ω (fun c z ↦ contourFrame _ L (N + 1) 1 F W
                (layer 1 Ω c) z 𝒜)) a)⁻¹ *ᵥ
            (((torusHessianMatrix b τᵣ W - 1).submatrix
                (Subtype.val : BondOn S κ → _) (Subtype.val : BondOn S κ → _) *
              (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix
                (Subtype.val : BondOn S κ → _)
                (Subtype.val : {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ // x.1 ∈ S} → _))ᴴ *ᵥ
              a'))) 0) z‖ ≤
        (C * εJ + CΞ * (L : ℝ) ^ 2) * A * layerScale L 1 Ω z ^ (q - 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1)))) (L : ℝ) 1 Ω z c₀)) := by
  have : Nonempty ι := ⟨μ₀⟩
  have hL0 : 0 < L := by omega
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.2 hL0
  have hL1R : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hτs : ∀ x : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (star x) = τᵣ x := fun x ↦ by
    have h := map_star_of_forall_mul_star_nonneg
      (PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (fun y ↦ map_nonneg τ (mul_star_self_nonneg y)) x
    change ((PositiveContinuousLinearMap.ofClass τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ)
      (star x)).re = ((PositiveContinuousLinearMap.ofClass τ :
        Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ) x).re
    rw [h, Complex.conj_re]
  have hCρ : (0 : ℝ) ≤ 4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖ := by positivity
  obtain ⟨γ, ε₀, ϱ₁, hγ, hε₀, hΦ⟩ := exists_isUniformAveragingFrame_contourFrame (ι := ι) 𝒜 hCρ
    (fun u ↦ selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hb u) hL ha
  have hC : 0 ≤ (4 * ∑ i, ∑ j, ‖τᵣ‖ * ‖(b i : Matrix (Fin 2) (Fin 2) ℂ)‖ *
      ‖(b j : Matrix (Fin 2) (Fin 2) ℂ)‖) * gaugeAverageConst (Fintype.card ι) *
        (L : ℝ) ^ 2 := by
    have : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
    positivity
  obtain ⟨C, CΞ, lam₀, ϱ₀, ε₂, ν₁, hC0, hCΞ, hlam₀, hε₂, H⟩ :=
    hΦ.exists_norm_extend_gaugeDefect_on_conjTranspose_zpow_le b (τ := τᵣ)
      (fun x y ↦ congrArg Complex.re (htr x y)) hτs hb proj hproj hγ hε₀ hC hL ha zero_le_one q
  obtain ⟨N, S, W, ε, εJ, hνN, hε, hεε, hεJ, hgeom, hne, hΩS, hSne, hsepS, hU, hcurv, hJ, hcur⟩ :=
    exists_curved_domain_datum b τ hb (L := L) hμν proj hproj ϱ₀ hε₂ ν₁
  have hℓ : ∀ (Ω' : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (x : ι → ZMod (towerSize L (N + 1) 1)), layerScale L 1 Ω' x ^ 2 ≤ (L : ℝ) ^ 2 :=
    fun Ω' x ↦ pow_le_pow_left₀ (layerScale_pos hL0 x).le
      ((pow_le_pow_right₀ hL1R (layer_le 1 Ω' x)).trans_eq (pow_one _)) 2
  exact ⟨C, CΞ, lam₀, ϱ₀, N, S, W, ε, εJ, hC0, hCΞ, hlam₀, hε, hεJ, hgeom, hne, hΩS, hSne,
    hsepS, hU, hcurv, hJ, hcur, isHermitian_one, one_ne_zero,
    norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _),
    fun o ho ho' F hF lam hlam hlamle c₀ a' A ha' z ↦ H (N + 1) 1 1 _ hgeom le_rfl
      (Nat.zero_le _) hνN (fun _ h1 h2 ↦ absurd (h1.trans_lt h2) (lt_irrefl 1)) S hsepS o ho ho'
      F hF W ε hε.le hεε hU εJ hεJ.le hJ 1 ((L : ℝ) ^ 2) isHermitian_one (pow_pos hLpos 2).le
      (norm_euclideanField_one_mulVec_le_iSup hL0 zero_le_one (hℓ _)) lam hlam hlamle c₀ a' A
      ha' z⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_smul_one_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_smul_one_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_one_mulVec_le_iSup'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_one_mulVec_le_iSup

/-- info:
'LatticeGauge.Multiscale.exists_curved_domain_datum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_curved_domain_datum

/-- info:
'LatticeGauge.Multiscale.exists_curved_domain_datum_current_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_curved_domain_datum_current_le

/-- info:
'LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_zpow_le_domain_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_zpow_le_domain_current_witness

/-- info:
'LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_conjTranspose_zpow_le_domain_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_gaugeDefect_on_conjTranspose_zpow_le_domain_current_witness
