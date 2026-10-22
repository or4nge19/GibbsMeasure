/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.VolumeTransferPlacement
public import GibbsMeasure.Mathlib.Analysis.Calculus.ContDiff.Basic
public import GibbsMeasure.Mathlib.Topology.Algebra.Support

/-!
# The connected two-point function of the Wilson torus as a bilinear form

[Y] §6.1 defines `S^T(f₁, f₂) = ∂_{z₁} ∂_{z₂} log Z(z₁ f₁ + z₂ f₂)|_{z = 0}` and uses that it is
bilinear; [Y] Corollary 6.19 applies the averaging Lemma 6.18 to the difference
`D(F₁, F₂) = S^T_m(F₁^{(m)}, F₂^{(m)}) - S^T_{m'}(F₁^{(m')}, F₂^{(m')})` of the transported
correlations on two tori, which needs `D` bilinear and invariant under the lattice translations.

* `iteratedFDeriv_log_torusPartition_eq_of_sourceOf`: a linear reparametrisation of the sources
  reparametrises the mixed derivatives of `log Z`;
* `torusCorrelation`: `S^T(F₁, F₂)` on the torus `𝔫`; `torusCorrelationₗ`, the same as an
  `ℝ`-bilinear map of the sources (for all sources: the torus reads them at the barycentres);
* `torusCorrelation_comp_add`: invariance under the lattice translations, for periodic sources;
* `transferDefect`: `D` as an `ℝ`-bilinear map on all functions `ℝ^{d+1} → ℝ`, equal to the
  difference of the transported correlations on the compactly supported ones
  (`transferDefect_apply`, through a linear projection onto them), and invariant there under the
  translations by `εℤ^{d+1}` (`transferDefect_comp_add`).

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.1, Lemma 6.18, Corollary 6.19.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix Set

namespace LatticeGauge

variable {d : ℕ}

/-! ### Two-point evaluations of a bilinear map -/

section Vec2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem apply_vec2_add_smul_left (f : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ E) ℂ)
    (a b : ℂ) (x y w : E) : f ![a • x + b • y, w] = a * f ![x, w] + b * f ![y, w] := by
  change f (Fin.cons _ ![w]) = a * f (Fin.cons x ![w]) + b * f (Fin.cons y ![w])
  rw [f.cons_add, f.cons_smul, f.cons_smul, smul_eq_mul, smul_eq_mul]

theorem apply_vec2_add_smul_right (f : ContinuousMultilinearMap ℂ (fun _ : Fin 2 ↦ E) ℂ)
    (a b : ℂ) (x y w : E) : f ![w, a • x + b • y] = a * f ![w, x] + b * f ![w, y] := by
  have hv : ∀ u : E, (![w, u] : Fin 2 → E) = Fin.snoc (α := fun _ ↦ E) ![w] u := fun u ↦ by
    funext i
    fin_cases i <;> rfl
  rw [hv, hv, hv]
  have h₁ := f.toMultilinearMap.snoc_add ![w] (a • x) (b • y)
  have h₂ := f.toMultilinearMap.snoc_smul ![w] a x
  have h₃ := f.toMultilinearMap.snoc_smul ![w] b y
  simp only [ContinuousMultilinearMap.coe_coe] at h₁ h₂ h₃
  rw [h₁, h₂, h₃, smul_eq_mul, smul_eq_mul]

end Vec2

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ)
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  (ν : Measure G) [IsProbabilityMeasure ν] (ε : ℝ)

/-! ### Reparametrising the sources -/

section Torus

variable (𝔫 : Fin (d + 1) → ℕ) [∀ ν, NeZero (𝔫 ν)]

include hρ in
theorem torusPartition_sourceOf_zero_mem_slitPlane {n : ℕ}
    (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) :
    torusPartition ρ β ε (sourceOf F 0) ν 𝔫 ∈ Complex.slitPlane := by
  have h := re_torusPartition_zero_pos ρ β hρ ν 𝔫 ε
  rw [sourceOf_zero, torusPartition_zero (ρ := ρ) (β := β) (ν := ν) (𝔫 := 𝔫) ε]
  rw [torusPartition_zero (ρ := ρ) (β := β) (ν := ν) (𝔫 := 𝔫) ε, Complex.ofReal_re] at h
  exact Complex.ofReal_mem_slitPlane.2 h

include hρ in
/-- **Reparametrising the sources**: if `w_H(z) = w_F(L z)` for a linear `L`, the mixed
derivatives of `log Z(w_H)` at `0` are those of `log Z(w_F)` along the images under `L`. -/
theorem iteratedFDeriv_log_torusPartition_eq_of_sourceOf {n k : ℕ}
    (F : Fin n → (Fin (d + 1) → ℝ) → ℝ) (H : Fin k → (Fin (d + 1) → ℝ) → ℝ)
    (L : (Fin k → ℂ) →L[ℂ] (Fin n → ℂ)) (hL : ∀ z, sourceOf H z = sourceOf F (L z)) (j : ℕ)
    (v : Fin j → Fin k → ℂ) :
    iteratedFDeriv ℂ j (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf H z) ν 𝔫)) 0 v =
      iteratedFDeriv ℂ j (fun w ↦ Complex.log (torusPartition ρ β ε (sourceOf F w) ν 𝔫)) 0
        fun i ↦ L (v i) := by
  set s := {w : Fin n → ℂ | torusPartition ρ β ε (sourceOf F w) ν 𝔫 ∈ Complex.slitPlane}
  have hZ := analyticOnNhd_torusPartition ρ β hρ ν 𝔫 ε F
  have hs : IsOpen s :=
    Complex.isOpen_slitPlane.preimage (continuousOn_univ.1 hZ.continuousOn)
  have han : AnalyticOnNhd ℂ (fun w ↦ Complex.log (torusPartition ρ β ε (sourceOf F w) ν 𝔫)) s :=
    fun w hw ↦ (hZ w (mem_univ _)).clog hw
  have h0 : L 0 ∈ s := by
    rw [map_zero]
    exact torusPartition_sourceOf_zero_mem_slitPlane ρ β hρ ν ε 𝔫 F
  have hfun : (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf H z) ν 𝔫)) =
      (fun w ↦ Complex.log (torusPartition ρ β ε (sourceOf F w) ν 𝔫)) ∘ L :=
    funext fun z ↦ by rw [Function.comp_apply, hL]
  rw [hfun, L.iteratedFDeriv_comp_right_of_isOpen hs (han.contDiffOn hs.uniqueDiffOn (n := ⊤)) h0
    le_top, map_zero]
  rfl

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- **The connected two-point function** `S^T(F₁, F₂) = ∂_{z₁} ∂_{z₂} log Z(z₁ F₁ + z₂ F₂)|_{z=0}`
of the Wilson torus `𝔫` ([Y] §6.1). -/
def torusCorrelation (F₁ F₂ : (Fin (d + 1) → ℝ) → ℝ) : ℂ :=
  iteratedFDeriv ℂ 2 (fun z ↦ Complex.log (torusPartition ρ β ε (sourceOf ![F₁, F₂] z) ν 𝔫)) 0
    fun l ↦ Pi.single l 1

include hρ in
/-- `S^T` is linear in its first source. -/
theorem torusCorrelation_add_smul_left (a b : ℝ) (F₁ G₁ F₂ : (Fin (d + 1) → ℝ) → ℝ) :
    torusCorrelation ρ β ν ε 𝔫 (a • F₁ + b • G₁) F₂ =
      a * torusCorrelation ρ β ν ε 𝔫 F₁ F₂ + b * torusCorrelation ρ β ν ε 𝔫 G₁ F₂ := by
  set H : Fin 3 → (Fin (d + 1) → ℝ) → ℝ := ![F₁, G₁, F₂]
  set P₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  set P₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  set L := ContinuousLinearMap.pi ![(a : ℂ) • P₀, (b : ℂ) • P₀, P₁]
  set L₁ := ContinuousLinearMap.pi ![P₀, 0, P₁]
  set L₂ := ContinuousLinearMap.pi ![0, P₀, P₁]
  have e := fun (K : Fin 2 → (Fin (d + 1) → ℝ) → ℝ) (L' : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ))
      (hK : ∀ z, sourceOf K z = sourceOf H (L' z)) ↦
    iteratedFDeriv_log_torusPartition_eq_of_sourceOf ρ β hρ ν ε 𝔫 H K L' hK 2
      (fun l ↦ Pi.single l 1)
  unfold torusCorrelation
  rw [e ![a • F₁ + b • G₁, F₂] L ?_, e ![F₁, F₂] L₁ ?_, e ![G₁, F₂] L₂ ?_]
  · have hL : (fun i : Fin 2 ↦ L (Pi.single i 1)) =
        ![(a : ℂ) • Pi.single 0 1 + (b : ℂ) • Pi.single 1 1, Pi.single 2 1] := by
      funext i
      fin_cases i <;> funext j <;> fin_cases j <;> simp [L, P₀, P₁]
    have hL₁ : (fun i : Fin 2 ↦ L₁ (Pi.single i 1)) = ![Pi.single 0 1, Pi.single 2 1] := by
      funext i
      fin_cases i <;> funext j <;> fin_cases j <;> simp [L₁, P₀, P₁]
    have hL₂ : (fun i : Fin 2 ↦ L₂ (Pi.single i 1)) = ![Pi.single 1 1, Pi.single 2 1] := by
      funext i
      fin_cases i <;> funext j <;> fin_cases j <;> simp [L₂, P₀, P₁]
    rw [hL, hL₁, hL₂, apply_vec2_add_smul_left]
  all_goals
    intro z
    funext x
    simp [sourceOf, Fin.sum_univ_succ, H, L, L₁, L₂, P₀, P₁] <;> ring

include hρ in
/-- `S^T` is linear in its second source. -/
theorem torusCorrelation_add_smul_right (a b : ℝ) (F₁ F₂ G₂ : (Fin (d + 1) → ℝ) → ℝ) :
    torusCorrelation ρ β ν ε 𝔫 F₁ (a • F₂ + b • G₂) =
      a * torusCorrelation ρ β ν ε 𝔫 F₁ F₂ + b * torusCorrelation ρ β ν ε 𝔫 F₁ G₂ := by
  set H : Fin 3 → (Fin (d + 1) → ℝ) → ℝ := ![F₁, F₂, G₂]
  set P₀ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 0
  set P₁ : (Fin 2 → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj 1
  set L := ContinuousLinearMap.pi ![P₀, (a : ℂ) • P₁, (b : ℂ) • P₁]
  set L₁ := ContinuousLinearMap.pi ![P₀, P₁, 0]
  set L₂ := ContinuousLinearMap.pi ![P₀, 0, P₁]
  have e := fun (K : Fin 2 → (Fin (d + 1) → ℝ) → ℝ) (L' : (Fin 2 → ℂ) →L[ℂ] (Fin 3 → ℂ))
      (hK : ∀ z, sourceOf K z = sourceOf H (L' z)) ↦
    iteratedFDeriv_log_torusPartition_eq_of_sourceOf ρ β hρ ν ε 𝔫 H K L' hK 2
      (fun l ↦ Pi.single l 1)
  unfold torusCorrelation
  rw [e ![F₁, a • F₂ + b • G₂] L ?_, e ![F₁, F₂] L₁ ?_, e ![F₁, G₂] L₂ ?_]
  · have hL : (fun i : Fin 2 ↦ L (Pi.single i 1)) =
        ![Pi.single 0 1, (a : ℂ) • Pi.single 1 1 + (b : ℂ) • Pi.single 2 1] := by
      funext i
      fin_cases i <;> funext j <;> fin_cases j <;> simp [L, P₀, P₁]
    have hL₁ : (fun i : Fin 2 ↦ L₁ (Pi.single i 1)) = ![Pi.single 0 1, Pi.single 1 1] := by
      funext i
      fin_cases i <;> funext j <;> fin_cases j <;> simp [L₁, P₀, P₁]
    have hL₂ : (fun i : Fin 2 ↦ L₂ (Pi.single i 1)) = ![Pi.single 0 1, Pi.single 2 1] := by
      funext i
      fin_cases i <;> funext j <;> fin_cases j <;> simp [L₂, P₀, P₁]
    rw [hL, hL₁, hL₂, apply_vec2_add_smul_right]
  all_goals
    intro z
    funext x
    simp [sourceOf, Fin.sum_univ_succ, H, L, L₁, L₂, P₀, P₁] <;> ring

include hρ in
/-- **The connected two-point function as an `ℝ`-bilinear map** of the sources. -/
def torusCorrelationₗ :
    ((Fin (d + 1) → ℝ) → ℝ) →ₗ[ℝ] ((Fin (d + 1) → ℝ) → ℝ) →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (torusCorrelation ρ β ν ε 𝔫)
    (fun F G H ↦ by
      simpa using torusCorrelation_add_smul_left ρ β hρ ν ε 𝔫 1 1 F G H)
    (fun c F H ↦ by
      simpa [Complex.real_smul] using torusCorrelation_add_smul_left ρ β hρ ν ε 𝔫 c 0 F F H)
    (fun F G H ↦ by
      simpa using torusCorrelation_add_smul_right ρ β hρ ν ε 𝔫 1 1 F G H)
    (fun c F H ↦ by
      simpa [Complex.real_smul] using torusCorrelation_add_smul_right ρ β hρ ν ε 𝔫 c 0 F H H)

theorem torusCorrelationₗ_apply (F₁ F₂ : (Fin (d + 1) → ℝ) → ℝ) :
    torusCorrelationₗ ρ β hρ ν ε 𝔫 F₁ F₂ = torusCorrelation ρ β ν ε 𝔫 F₁ F₂ :=
  rfl

omit [MeasurableMul₂ G] [MeasurableInv G] in
/-- **`S^T` is invariant under the lattice translations** for sources of the periods `ε 𝔫_μ`. -/
theorem torusCorrelation_comp_add {F₁ F₂ : (Fin (d + 1) → ℝ) → ℝ}
    (hF₁ : ∀ x (m : Fin (d + 1) → ℤ), F₁ (fun μ ↦ x μ + ε * 𝔫 μ * m μ) = F₁ x)
    (hF₂ : ∀ x (m : Fin (d + 1) → ℤ), F₂ (fun μ ↦ x μ + ε * 𝔫 μ * m μ) = F₂ x)
    (k : Fin (d + 1) → ℤ) :
    torusCorrelation ρ β ν ε 𝔫 (fun x ↦ F₁ fun μ ↦ x μ + ε * k μ)
        (fun x ↦ F₂ fun μ ↦ x μ + ε * k μ) =
      torusCorrelation ρ β ν ε 𝔫 F₁ F₂ := by
  unfold torusCorrelation
  congr 2
  funext z
  congr 1
  have hW : ∀ x (m : Fin (d + 1) → ℤ), sourceOf ![F₁, F₂] z (fun μ ↦ x μ + ε * 𝔫 μ * m μ) =
      sourceOf ![F₁, F₂] z x := fun x m ↦ by
    simp only [sourceOf, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hF₁, hF₂]
  exact torusPartition_comp_add ρ β ε ν 𝔫 hW k

end Torus

/-! ### The transported correlations of two tori -/

section Transfer

variable {ε}

theorem periodise_add_hasCompactSupport_aux (hε : 0 < ε) (M : ℕ) [NeZero M]
    {F G : (Fin (d + 1) → ℝ) → ℝ} (hF : HasCompactSupport F) (hG : HasCompactSupport G) :
    periodise (ε * M) (F + G) = periodise (ε * M) F + periodise (ε * M) G :=
  periodise_add_of_hasCompactSupport (mul_pos hε (by exact_mod_cast Nat.pos_of_neZero M)) hF hG

/-- **The transported connected two-point function** on the cubic torus `(ℤ/M)^{d+1}`, on the
compactly supported sources: `S^T_M(F₁^{(M)}, F₂^{(M)})`, `F^{(M)}` the periodisation of period
`ε M`, an `ℝ`-bilinear map. -/
def transportedCorrelation (hε : 0 < ε) (M : ℕ) [NeZero M] :
    compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ →ₗ[ℝ]
      compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun F₁ F₂ : compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ ↦
      torusCorrelationₗ ρ β hρ ν ε (fun _ ↦ M) (periodise (ε * M) (F₁ : (Fin (d + 1) → ℝ) → ℝ))
        (periodise (ε * M) (F₂ : (Fin (d + 1) → ℝ) → ℝ)))
    (fun F G H ↦ by
      simp only [Submodule.coe_add, periodise_add_hasCompactSupport_aux hε M F.2 G.2,
        map_add, LinearMap.add_apply])
    (fun c F H ↦ by
      simp only [Submodule.coe_smul, periodise_smul, map_smul, LinearMap.smul_apply])
    (fun F G H ↦ by
      simp only [Submodule.coe_add, periodise_add_hasCompactSupport_aux hε M G.2 H.2,
        map_add])
    (fun c F H ↦ by
      simp only [Submodule.coe_smul, periodise_smul, map_smul])

/-- **The volume-transfer defect** of the tori `(ℤ/M₁)^{d+1}` and `(ℤ/M₂)^{d+1}` ([Y]
Corollary 6.19, `D`): an `ℝ`-bilinear map on all functions `ℝ^{d+1} → ℝ`, through a linear
projection onto the compactly supported ones, on which it is
`S^T_{M₁}(F₁^{(M₁)}, F₂^{(M₁)}) - S^T_{M₂}(F₁^{(M₂)}, F₂^{(M₂)})` (`transferDefect_apply`). -/
def transferDefect (hε : 0 < ε) (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂] :
    ((Fin (d + 1) → ℝ) → ℝ) →ₗ[ℝ] ((Fin (d + 1) → ℝ) → ℝ) →ₗ[ℝ] ℂ :=
  let S := compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ
  let π := S.projectionOnto _ (Classical.choose_spec S.exists_isCompl)
  (transportedCorrelation ρ β hρ ν hε M₁ - transportedCorrelation ρ β hρ ν hε M₂).compl₁₂ π π

/-- On compactly supported sources the defect is the difference of the transported connected
two-point functions. -/
theorem transferDefect_apply (hε : 0 < ε) (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
    {F₁ F₂ : (Fin (d + 1) → ℝ) → ℝ} (hF₁ : HasCompactSupport F₁) (hF₂ : HasCompactSupport F₂) :
    transferDefect ρ β hρ ν hε M₁ M₂ F₁ F₂ =
      torusCorrelation ρ β ν ε (fun _ ↦ M₁) (periodise (ε * M₁) F₁) (periodise (ε * M₁) F₂) -
        torusCorrelation ρ β ν ε (fun _ ↦ M₂) (periodise (ε * M₂) F₁) (periodise (ε * M₂) F₂) := by
  have h₁ : (compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ).projectionOnto _
      (Classical.choose_spec (compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ).exists_isCompl) F₁ =
        ⟨F₁, hF₁⟩ :=
    Submodule.projectionOnto_apply_left _
      (⟨F₁, hF₁⟩ : compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ)
  have h₂ : (compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ).projectionOnto _
      (Classical.choose_spec (compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ).exists_isCompl) F₂ =
        ⟨F₂, hF₂⟩ :=
    Submodule.projectionOnto_apply_left _
      (⟨F₂, hF₂⟩ : compactSupportSubmodule ℝ (Fin (d + 1) → ℝ) ℝ)
  simp only [transferDefect, LinearMap.compl₁₂_apply, LinearMap.sub_apply]
  rw [h₁, h₂]
  rfl

/-- **The defect is the difference of the mixed derivatives of [Y] Theorem 6.13** (`n = 2`): on
compactly supported sources, `D(F₁, F₂)` is the left side of (6.12) for the family `![F₁, F₂]`. -/
theorem transferDefect_eq_iteratedFDeriv_sub (hε : 0 < ε) (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
    {F₁ F₂ : (Fin (d + 1) → ℝ) → ℝ} (hF₁ : HasCompactSupport F₁) (hF₂ : HasCompactSupport F₂) :
    transferDefect ρ β hρ ν hε M₁ M₂ F₁ F₂ =
      iteratedFDeriv ℂ 2 (fun z ↦ Complex.log (torusPartition ρ β ε
          (sourceOf (fun i ↦ periodise (ε * M₁) (![F₁, F₂] i)) z) ν (fun _ ↦ M₁))) 0
          (fun l ↦ Pi.single l 1) -
        iteratedFDeriv ℂ 2 (fun z ↦ Complex.log (torusPartition ρ β ε
          (sourceOf (fun i ↦ periodise (ε * M₂) (![F₁, F₂] i)) z) ν (fun _ ↦ M₂))) 0
          (fun l ↦ Pi.single l 1) := by
  have h : ∀ M : ℕ, (fun i ↦ periodise (ε * M) (![F₁, F₂] i)) =
      ![periodise (ε * M) F₁, periodise (ε * M) F₂] := fun M ↦ by
    funext i
    fin_cases i <;> rfl
  rw [transferDefect_apply ρ β hρ ν hε M₁ M₂ hF₁ hF₂, h, h]
  rfl

include hρ in
/-- **The defect is invariant under the translations by `εℤ^{d+1}`** on compactly supported
sources ([Y] Lemma 6.18 (a)): the periodisation commutes with translations and the Wilson
measures of both tori are translation invariant. -/
theorem transferDefect_comp_add (hε : 0 < ε) (M₁ M₂ : ℕ) [NeZero M₁] [NeZero M₂]
    {F₁ F₂ : (Fin (d + 1) → ℝ) → ℝ} (hF₁ : HasCompactSupport F₁) (hF₂ : HasCompactSupport F₂)
    (k : Fin (d + 1) → ℤ) :
    transferDefect ρ β hρ ν hε M₁ M₂ (fun x ↦ F₁ fun μ ↦ x μ + ε * k μ)
        (fun x ↦ F₂ fun μ ↦ x μ + ε * k μ) =
      transferDefect ρ β hρ ν hε M₁ M₂ F₁ F₂ := by
  have hc : ∀ {F : (Fin (d + 1) → ℝ) → ℝ}, HasCompactSupport F →
      HasCompactSupport (fun x : Fin (d + 1) → ℝ ↦ F fun μ ↦ x μ + ε * k μ) := fun hF ↦
    hF.comp_homeomorph (Homeomorph.addRight fun μ ↦ ε * k μ)
  rw [transferDefect_apply ρ β hρ ν hε M₁ M₂ (hc hF₁) (hc hF₂),
    transferDefect_apply ρ β hρ ν hε M₁ M₂ hF₁ hF₂]
  have key : ∀ (M : ℕ) [NeZero M],
      torusCorrelation ρ β ν ε (fun _ ↦ M) (periodise (ε * M) fun x ↦ F₁ fun μ ↦ x μ + ε * k μ)
          (periodise (ε * M) fun x ↦ F₂ fun μ ↦ x μ + ε * k μ) =
        torusCorrelation ρ β ν ε (fun _ ↦ M) (periodise (ε * M) F₁) (periodise (ε * M) F₂) := by
    intro M _
    have hp : ∀ F : (Fin (d + 1) → ℝ) → ℝ, (periodise (ε * M) fun x ↦ F fun μ ↦ x μ + ε * k μ) =
        fun x ↦ periodise (ε * M) F fun μ ↦ x μ + ε * k μ := fun F ↦
      funext fun x ↦ periodise_comp_add (ε * M) F (fun μ ↦ ε * k μ) x
    have hper : ∀ (F : (Fin (d + 1) → ℝ) → ℝ) x (m : Fin (d + 1) → ℤ),
        periodise (ε * M) F (fun μ ↦ x μ + ε * ((fun _ ↦ M) μ : ℕ) * m μ) =
          periodise (ε * M) F x := fun F x m ↦ by
      rw [← periodise_add (ε * M) F x m]
    rw [hp, hp]
    exact torusCorrelation_comp_add ρ β ν ε (fun _ ↦ M) (hper F₁) (hper F₂) k
  rw [key M₁, key M₂]

end Transfer

end LatticeGauge
