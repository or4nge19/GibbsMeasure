/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerGaugeDefect
public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauMinimizerOneSubLandau

/-!
# A curved background with a nonzero current

The witnesses of `LandauMinimizerLaplacian`, `LandauMinimizerOneSubLandau` and
`LandauMinimizerGaugeDefect` hold at a background whose current is only bounded. Here the background
of `exists_const_plaquetteHolonomy_le_and_ne` (the values `e^{isσ¹}`, `e^{isσ²}` along `μ₀`, `ν₀`)
is made explicit: along `μ₀` its current is `4 cos s sin³ s π(σ¹)`, and `π(σ¹) ≠ 0` for every `π`
admissible for the trace, so the current bound of those statements holds with `ε_J > 0` and a
current that vanishes at no link along `μ₀`.

## Main results

* `Matrix.imaginaryPart_pauliChar_commutator_add_imaginaryPart`: the two staples' imaginary parts.
* `current_comp_dir`: the current of a field constant along each direction.
* `exists_curved_plaquette_current_ne_depth_one`: the depth-one data with `ε_J > 0` and a nonzero
  current.
* `hessianCurlDefect_pullbackGauge_normalized_of_sup_current_witness`,
  `torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_current_witness`,
  `hessianGaugeDefect_pullbackGauge_normalized_of_sup_current_witness`: the joint witnesses.
-/

@[expose] public section

open Finset ComplexStarModule
open scoped ComplexOrder

namespace Matrix

/-- For `g = e^{isσ¹}`, `h = e^{isσ²}`: `ℑ(g h g⋆ h⋆) + ℑ(g h⋆ g⋆ h) = 4 cos s sin³ s σ¹`. -/
theorem imaginaryPart_pauliChar_commutator_add_imaginaryPart (s : ℝ) :
    (ℑ ((pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) * pauliChar 1 s *
        star (pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) *
        star (pauliChar 1 s : Matrix (Fin 2) (Fin 2) ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) +
      (ℑ ((pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) *
        star (pauliChar 1 s : Matrix (Fin 2) (Fin 2) ℂ) *
        star (pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) * pauliChar 1 s) :
          Matrix (Fin 2) (Fin 2) ℂ) =
      ((4 * Real.cos s * Real.sin s ^ 3 : ℝ) : ℂ) • pauli 0 := by
  have hg : (pauliChar 0 s : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos s : ℂ), Complex.I * Real.sin s; Complex.I * Real.sin s, Real.cos s] := by
    rw [coe_pauliChar]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauli] <;> ring
  have hh : (pauliChar 1 s : Matrix (Fin 2) (Fin 2) ℂ) =
      !![(Real.cos s : ℂ), Real.sin s; -Real.sin s, Real.cos s] := by
    rw [coe_pauliChar]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauli]
  rw [hg, hh, imaginaryPart_apply_coe, imaginaryPart_apply_coe]
  generalize Real.cos s = c
  generalize Real.sin s = S
  have hgs : star !![(c : ℂ), Complex.I * S; Complex.I * S, c] =
      !![(c : ℂ), -(Complex.I * S); -(Complex.I * S), c] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.star_apply]
  have hhs : star !![(c : ℂ), S; -S, c] = !![(c : ℂ), -S; S, c] := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.star_apply]
  simp only [star_mul, star_star]
  simp only [hgs, hhs, Matrix.mul_fin_two]
  ext a b
  fin_cases a <;> fin_cases b <;>
    (simp [pauli]; ring_nf <;> (try simp only [Complex.I_sq]) <;> ring_nf)

end Matrix

namespace LatticeGauge

/-- **The current of a field constant along each direction** (at `ξ = 1`): the staple from `x`
along `μ`, then `ν` forwards or backwards, has the holonomy `F μ (F ν)^{±1} (F μ)⁻¹ (F ν)^{∓1}`. -/
theorem current_comp_dir {ι X A : Type*} [Fintype ι] [AddCommGroup X] [CStarAlgebra A]
    (e : ι → X) (proj : A →L[ℂ] A) (F : ι → unitary A) (l : LatticeLink X ι) :
    current e proj 1 (fun l' : LatticeLink X ι ↦ F l'.dir) l = ∑ ν, ∑ b : Bool,
      proj (ℑ ((F l.dir * (if b then F ν else (F ν)⁻¹) * (F l.dir)⁻¹ *
        (if b then (F ν)⁻¹ else F ν) : unitary A) : A) : A) := by
  rw [current_unitary, one_pow, inv_one, one_smul]
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  cases b <;> simp [stapleWord, pathHolonomy_cons, stepTransport, mul_assoc]

open scoped Matrix.Norms.L2Operator in
/-- At the field with the values `e^{isσ¹}` along `μ₀`, `e^{isσ²}` along `ν₀` and `1` along the
other directions, the current (at `ξ = 1`) at every link along `μ₀` is `4 cos s sin³ s · π(σ¹)`. -/
theorem current_dir_pauliChar_apply {ι X : Type*} [Fintype ι] [AddCommGroup X] (e : ι → X)
    {μ₀ ν₀ : ι} (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ) (s : ℝ)
    (F : ι → unitary (Matrix (Fin 2) (Fin 2) ℂ))
    (hFμ : (F μ₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauliChar 0 s)
    (hFν : (F ν₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.pauliChar 1 s)
    (hF : ∀ γ, γ ≠ μ₀ → γ ≠ ν₀ → F γ = 1) (x : X) :
    current e proj 1 (fun l : LatticeLink X ι ↦ F l.dir) ⟨x, μ₀⟩ =
      ((4 * Real.cos s * Real.sin s ^ 3 : ℝ) : ℂ) • proj (Matrix.pauli 0) := by
  have h1 : ∀ ν, ν ≠ ν₀ → ∀ b : Bool, (F μ₀ * (if b then F ν else (F ν)⁻¹) * (F μ₀)⁻¹ *
      (if b then (F ν)⁻¹ else F ν) : unitary (Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
    intro ν hν b
    by_cases hνμ : ν = μ₀
    · rw [hνμ]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> group
    · rw [hF ν hνμ hν]
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> group
  rw [current_comp_dir]
  dsimp only
  rw [Finset.sum_eq_single ν₀]
  · rw [Fintype.sum_bool, ← map_add, ← map_smul]
    refine congrArg proj ?_
    simp only [Bool.false_eq_true, ↓reduceIte, ← Unitary.star_eq_inv, Submonoid.coe_mul,
      Unitary.coe_star, hFμ, hFν]
    exact Matrix.imaginaryPart_pauliChar_commutator_add_imaginaryPart s
  · intro ν _ hν
    simp only [h1 ν hν]
    simp [(IsSelfAdjoint.one (Matrix (Fin 2) (Fin 2) ℂ)).imaginaryPart]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

section Trace

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ)
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

omit [Fintype κ] in
include hb in
/-- If `re τ (b c b c') = δ_{c c'}` for a basis `b` of the self-adjoint part, then `re τ 1 > 0`. -/
theorem re_map_one_pos_of_basis [Nonempty κ] : 0 < (τ 1).re := by
  obtain ⟨c⟩ := ‹Nonempty κ›
  have h1 : (τ ((b c : A) * b c)).re = 1 := by
    have h := hb c c
    rw [ite_eq_left rfl] at h
    exact h
  have hx : 0 ≤ (b c : A) * b c := by
    have h := star_mul_self_nonneg (b c : A)
    rwa [selfAdjoint.star_val_eq] at h
  have hle := PositiveLinearMap.norm_apply_le_of_nonneg τ _ hx
  have h01 : (0 : A) ≤ 1 := by
    have h := star_mul_self_nonneg (1 : A)
    rwa [star_one, one_mul] at h
  rw [Complex.re_eq_norm.2 (τ.map_nonneg h01)]
  by_contra hcon
  have hz : ‖τ 1‖ = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
  have h2 := (Complex.re_le_norm _).trans hle
  rw [h1, hz, zero_mul] at h2
  linarith

end Trace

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

omit [Fintype κ] in
include hb in
/-- A map `π` with `τᵣ(⁅x, y⁆ π z) = τᵣ(⁅x, y⁆ z)` does not vanish at `σ¹`, as
`⁅iσ², σ³⁆ σ¹ = -2` and `re τ 1 > 0`. -/
theorem proj_pauli_zero_ne_zero [Nonempty κ]
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    proj (Matrix.pauli 0) ≠ 0 := by
  intro h0
  have hc : ⁅Complex.I • Matrix.pauli 1, Matrix.pauli 2⁆ * Matrix.pauli 0 = -(1 + 1) := by
    rw [Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.pauli, Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num [Complex.ext_iff]
  have h := hproj (Complex.I • Matrix.pauli 1) (Matrix.pauli 2) (Matrix.pauli 0)
  rw [h0, mul_zero, map_zero, hc, map_neg, map_add] at h
  have hpos := re_map_one_pos_of_basis b τ hb
  have h1 : τᵣ 1 = (τ 1).re := rfl
  linarith

omit [Fintype κ] in
include hb in
open scoped Matrix.Norms.L2Operator in
/-- **The depth-one data of `exists_curved_plaquette_current_depth_one` with a nonzero current**:
the same conclusions with `ε_J > 0` and a current that vanishes at no link `⟨x, μ₀⟩`, for every `π`
admissible for the trace. The background takes the values `e^{isσ¹}`, `e^{isσ²}` along `μ₀`, `ν₀`
(`current_dir_pauliChar_apply`: its current along `μ₀` is `4 cos s sin³ s π(σ¹)`). -/
theorem exists_curved_plaquette_current_ne_depth_one [Nonempty κ] {L : ℕ} [NeZero L] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) (ν₁ : ℕ) {εs : ℝ} (hεs : 0 < εs)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ (Ω : ℕ → Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      IsMultiscaleGeometry L 1 Ω ∧
      (∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < 1 → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1)))).dist x y : ℝ)) ∧
      0 < ε ∧ ε ≤ εs ∧ 0 < εJ ∧ εJ ≤ εs ∧
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω p.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1))) L 1 Ω) ∧
      ∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0 := by
  have hpz := proj_pauli_zero_ne_zero b τ hb proj hproj
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hproj0 : proj ≠ 0 := fun h0 ↦
    hpz ((DFunLike.congr_fun h0 (Matrix.pauli 0)).trans (_root_.zero_apply _))
  have hpr : 0 < ‖proj‖ := lt_of_le_of_ne (ContinuousLinearMap.opNorm_nonneg proj)
    (Ne.symm fun h ↦ hproj0 ((ContinuousLinearMap.opNorm_zero_iff (f := proj)).1 h))
  have hι : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨μ₀⟩)
  have hc0 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) :=
    mul_pos (mul_pos (mul_pos two_pos hι) hpr) (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
  have hc1 : 0 < 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1 := by linarith
  have hε' : 0 < εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) := div_pos hεs hc1
  obtain ⟨η, hη, hηdef⟩ : ∃ η : ℝ, 0 < η ∧
      η = εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) / ((L : ℝ) ^ 1) ^ 2 :=
    ⟨_, div_pos hε' (pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) 2), rfl⟩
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
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))) x = (L : ℝ) ^ 1 :=
    fun x ↦ by
      unfold layerScale
      rw [layer_const_univ]
  have hgeom : IsMultiscaleGeometry L 1
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))) :=
    isMultiscaleGeometry_const_univ hL1 ⟨ν₁ + 1, towerSize_eq 1⟩
  have hsep : ∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < 1 →
      ∀ x ∉ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))) j,
      ∀ y ∈ (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1)))) (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L (ν₁ + 1) 1)))).dist x y : ℝ) :=
    fun _ _ h1j hj1 ↦ absurd (h1j.trans_lt hj1) (lt_irrefl 1)
  have hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L (ν₁ + 1) 1)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ F l.dir) p : unitary _) :
        Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
        εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) /
          layerScale L 1 (fun _ ↦ (univ : Finset (ι → ZMod (towerSize L (ν₁ + 1) 1))))
            p.site ^ 2 := by
    intro p
    rw [hls, ← hηdef]
    refine (norm_plaquetteHolonomy_const_sub_one_le _ F hF p).trans ?_
    nlinarith [mul_le_mul_of_nonneg_left hs1 hs0.le]
  have hne : ((g : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) * h ≠ h * g :=
    Matrix.pauliChar_zero_mul_pauliChar_one_ne hsin.ne'
  have hcurv : ∀ x : ι → ZMod (towerSize L (ν₁ + 1) 1),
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
  have hb0 : blockCorner L 1 (0 : ι → ZMod (towerSize L (ν₁ + 1) 1)) = 0 := by
    funext μ
    simp [blockCorner]
  have hcs : 4 * Real.cos s * Real.sin s ^ 3 ≠ 0 :=
    (mul_pos (mul_pos four_pos hcos) (pow_pos hsin 3)).ne'
  refine ⟨fun _ ↦ univ, fun l ↦ F l.dir,
    εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1),
    2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) *
      (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)), hgeom, hsep, hε',
    div_le_self hεs.le (by linarith), mul_pos hc0 hε', ?_, hW,
    fun l ↦ norm_current_le_of_plaquette_layerScale_pow hL1 hgeom.nested (hsep (4 * L)) le_rfl
      proj _ hε'.le hW l, hcurv,
    ⟨⟨((⟨1, Nat.lt_succ_self 1⟩, 0), μ₀), hb0, fun x _ ↦ (layer_const_univ 1 x).le,
      fun x _ ↦ (layer_const_univ 1 x).le, Or.inl (layer_const_univ 1 _), Or.inl (mem_univ _)⟩⟩,
    fun x ↦ ?_⟩
  · calc 2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) *
          (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) ≤
        (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1) *
          (εs / (2 * Fintype.card ι * ‖proj‖ * (L : ℝ) ^ (1 + 2) + 1)) :=
        mul_le_mul_of_nonneg_right (by linarith) hε'.le
      _ = εs := mul_div_cancel₀ εs hc1.ne'
  · rw [current_dir_pauliChar_apply _ (μ₀ := μ₀) (ν₀ := ν₀) proj s F
      (congrArg Subtype.val hFμ) (congrArg Subtype.val hFν) hF1 x]
    exact smul_ne_zero (Complex.ofReal_ne_zero.2 hcs) hpz

open _root_.Matrix in
/-- The hypotheses of
`exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup`
hold together at the background of `exists_curved_plaquette_current_ne_depth_one` (`2 × 2`
matrices, depth `1`), with `ε_J > 0` and a current nonzero at every link along `μ₀`, and its
conclusion holds there for every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature, `ε > 0`, `ε_J > 0`, the nonzero current and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero left-hand side, or a lower bound of
either side. -/
theorem hessianCurlDefect_pullbackGauge_normalized_of_sup_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 < εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1)
        (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
      ‖euclideanField (hessianCurlDefect b τ htr hb W *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * ε * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_hessianCurlDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ)
      hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b τ hb (L := L) hμν νs (lt_min hεs hεJs) proj
      hproj
  exact ⟨C₀, C₁, hC₀, hC₁, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ, hcur,
    H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0.le (hJs'.trans (min_le_right _ _)) hJ⟩

open _root_.Matrix in
/-- The hypotheses of
`exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup`
hold together at the background of `exists_curved_plaquette_current_ne_depth_one` (`2 × 2`
matrices, depth `1`), with `ε_J > 0` and a current nonzero at every link along `μ₀`, and its
conclusion holds there for every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature, `ε > 0`, `ε_J > 0`, the nonzero current and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero left-hand side, or a lower bound of
either side. -/
theorem torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 < εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1)
        (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
      ‖euclideanField ((D * (1 - Rℓ) * Dᴴ) *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_torusDiff_one_sub_landau_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι)
      (κ := κ) hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b τ hb (L := L) hμν νs (lt_min hεs hεJs) proj
      hproj
  exact ⟨C₀, C₁, hC₀, hC₁, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ, hcur,
    H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0.le (hJs'.trans (min_le_right _ _)) hJ⟩

open _root_.Matrix in
/-- The hypotheses of
`exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup`
hold together at the background of `exists_curved_plaquette_current_ne_depth_one` (`2 × 2`
matrices, depth `1`), with `ε_J > 0` and a current nonzero at every link along `μ₀`, and its
conclusion holds there for every coarse field `B`.
Exercises: (i) premise satisfiability, jointly; the regime hypotheses are compiled implications
inside the theorem; (iii) the curvature, `ε > 0`, `ε_J > 0`, the nonzero current and a coarse bond
are stated in the same example. Not (ii). NOT shown: a nonzero left-hand side, or a lower bound of
either side. -/
theorem hessianGaugeDefect_pullbackGauge_normalized_of_sup_current_witness [Nonempty κ]
    {L : ℕ} [NeZero L] (hL : 3 ≤ L) {μ₀ ν₀ : ι} (hμν : μ₀ < ν₀) {a : ℝ} (ha : 0 < a)
    (proj : Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hproj : ∀ x y z : Matrix (Fin 2) (Fin 2) ℂ, τᵣ (⁅x, y⁆ * proj z) = τᵣ (⁅x, y⁆ * z)) :
    ∃ C₀ C₁ : ℝ, 0 ≤ C₀ ∧ 0 ≤ C₁ ∧
    ∃ (N : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L (N + 1) 1)))
      (W : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι →
        unitary (Matrix (Fin 2) (Fin 2) ℂ)) (ε εJ : ℝ),
      (∀ x, plaquetteHolonomy (Pi.single · 1) W ⟨x, μ₀, ν₀, hμν⟩ ≠ 1) ∧
      Nonempty (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω) ∧
      IsMultiscaleGeometry L 1 Ω ∧ 0 < ε ∧ 0 < εJ ∧
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W pl : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ ≤
          ε / layerScale L 1 Ω pl.site ^ 2) ∧
      (∀ l : LatticeLink (ι → ZMod (towerSize L (N + 1) 1)) ι,
        ‖current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W l‖ ≤
          εJ / layerScale L 1 Ω l.site ^ 3) ∧
      (∀ x, current (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L (N + 1) 1))) proj 1 W
        ⟨x, μ₀⟩ ≠ 0) ∧
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b 1) (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ Wb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ) ℂ,
      Wb = diagonal (fun r : LevelBond univ L 1 Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L (N + 1) 1)) × κ)
        ((ι → ZMod (towerSize L (N + 1) 1)) × κ) ℂ,
      Q' = cellKernelMatrix L 1 Ω
        (fun c z ↦ gaugeAverageKernel L (N + 1) 1 contourFamily 1 Ω W c z 𝒜) →
      ∀ D : Matrix (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ)
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      D = (torusDiffMatrix (fun l ↦ 𝒜 (W l))).submatrix id Subtype.val →
      ∀ Rℓ : Matrix {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))}
        {x : (ι → ZMod (towerSize L (N + 1) 1)) × κ //
          x.1 ∈ (univ : Finset (ι → ZMod (towerSize L (N + 1) 1)))} ℂ,
      Rℓ = multiscaleLandauProjection univ L 1 Ω (fun l ↦ 𝒜 (W l)) Q' a →
      ∀ Qp : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ)
        (((ι → ZMod (towerSize L (N + 1) 1)) × ι) × κ) ℂ,
      Qp = Matrix.of (fun r p ↦ ((LinearMap.toMatrix (levelBasis b 1)
        (levelBasis b (1 - r.1.1.1.1))
          (towerBlockSumAverageNormalized contourFamily W (1 - r.1.1.1.1))
            (⟨towerIndex L (N + 1) 1 (1 - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
              (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ)) →
    ∀ (B : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ → ℂ) (β : ℝ),
      0 ≤ β → (∀ u, √(∑ i, ‖B (u, i)‖ ^ 2) ≤ β) →
      ∀ (x : ι → ZMod (towerSize L (N + 1) 1)) (μ : ι),
      ‖euclideanField (hessianGaugeDefect L 1 Ω b τ htr hb W Q' a *ᵥ
        ((constrainedMinimizer (gaugeComplementHessian L 1 Ω b τ htr hb W Q' a +
            D * Rℓ * Dᴴ + Qbᴴ * Wb * Qb)⁻¹ Qp *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L (N + 1) 1))) L 1 Ω × κ ↦
            ((((L : ℝ) ^ (r.1.1.1.1 : ℕ))⁻¹ : ℝ) : ℂ))) *ᵥ B)) (x, μ)‖ ≤
        (C₀ + C₁ * εJ) * εJ * (layerScale L 1 Ω x ^ 3)⁻¹ * β := by
  have : Nonempty ι := ⟨μ₀⟩
  obtain ⟨C₀, C₁, hC₀, hC₁, εs, εJs, ϱs, νs, hεs, hεJs, H⟩ :=
    exists_norm_hessianGaugeDefect_pullbackGauge_normalized_le_of_sup b τ htr hb (ι := ι) (κ := κ)
      hL ha proj hproj
  obtain ⟨Ω, W, ε, εJ, hgeom, hsep, hε, hεs', hJ0, hJs', hW, hJ, hcurv, hne, hcur⟩ :=
    exists_curved_plaquette_current_ne_depth_one b τ hb (L := L) hμν νs (lt_min hεs hεJs) proj
      hproj
  exact ⟨C₀, C₁, hC₀, hC₁, νs, Ω, W, ε, εJ, hcurv, hne, hgeom, hε, hJ0, hW, hJ, hcur,
    H (νs + 1) 1 1 Ω hgeom le_rfl (Nat.le_succ νs) ϱs le_rfl (hsep ϱs) W ε hε.le
      (hεs'.trans (min_le_left _ _)) hW εJ hJ0.le (hJs'.trans (min_le_right _ _)) hJ⟩

end Witness

end LatticeGauge.Multiscale

/-- info:
'Matrix.imaginaryPart_pauliChar_commutator_add_imaginaryPart'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  Matrix.imaginaryPart_pauliChar_commutator_add_imaginaryPart

/-- info:
'LatticeGauge.current_comp_dir'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.current_comp_dir

/-- info:
'LatticeGauge.current_dir_pauliChar_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.current_dir_pauliChar_apply

/-- info:
'LatticeGauge.Multiscale.re_map_one_pos_of_basis'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_map_one_pos_of_basis

/-- info:
'LatticeGauge.Multiscale.proj_pauli_zero_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.proj_pauli_zero_ne_zero

/-- info:
'LatticeGauge.Multiscale.exists_curved_plaquette_current_ne_depth_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_curved_plaquette_current_ne_depth_one

/-- info:
'LatticeGauge.Multiscale.hessianCurlDefect_pullbackGauge_normalized_of_sup_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianCurlDefect_pullbackGauge_normalized_of_sup_current_witness

/-- info:
'LatticeGauge.Multiscale.torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDiff_one_sub_landau_pullbackGauge_normalized_of_sup_current_witness

/-- info:
'LatticeGauge.Multiscale.hessianGaugeDefect_pullbackGauge_normalized_of_sup_current_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.hessianGaugeDefect_pullbackGauge_normalized_of_sup_current_witness
