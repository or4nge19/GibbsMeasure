/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FifthCutoff

/-!
# The smaller systems and the doubled system

`YM3/YM3_main.tex` @5d883a6 (YM3), the compressions of (I-63-64) (L17968–17975) at a complex
configuration (L19296–19340), and the doubled system of `sec:projected-propagator`
(L27334–27343), on the operator data of a background system:

* `BackgroundSystem.FourthSpace`: `𝒳^{[4]} = 𝒜 × 𝒮² × 𝒴 × 𝒮² × 𝒴`, `Ψ = (A; v, w, σ; p, q, r)`;
  `fourthIncl` (`ω = 0`) and `fourthProj` (drop `ω`); `fourthSystem S e0 e1 j = 𝕂^{[4]}`, "the
  coordinate compression obtained by removing `ω` and the last equation" of `𝕂^{[5]}`;
  `fourthForcingInjection` (`ι` on `𝓕^{[4]} = 𝒳^{[4]} × 𝒜`, L18011–18016: "For `i = 4` omit
  `ω, f₈`") and `fourthVertex` (the vertex `𝕎[𝗃']` of the fourth system);
* `secondSystem S`: `𝕂^{[2]}(v, w, σ) = (Δ'_a v + w, Δ'_a w - Q'ᵀ σ, Q' v)` on
  `𝒳^{[2]} = 𝒮² × 𝒴`; the first system `𝕂^{[1]} w = Δ'_a w` is `scalarOperator`; proved:
  `secondProj_comp_fifthSystem_comp_secondIncl`, `firstProj_comp_fifthSystem_comp_firstIncl` (they
  are the compressions of `𝕂^{[5]}`, L17968–17972);
* `doubledCoupling S`: `𝕁 Ψ' = e₁ D (Dᵀ A' - w')` and `doubledSystem S e0 e1 j`:
  `𝕂^d(Ψ, Ψ') = (𝕂 Ψ - 𝕁 Ψ', 𝕂 Ψ')` on `𝒳^{[4]} × 𝒳^{[4]}` (L27338–27343, "use only the system
  `[4]`", L27207).
-/

@[expose] public section

namespace LatticeGauge.LargeField

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ]

variable (n σ β τ) in
/-- **The unknowns of the fourth system** `𝒳^{[4]} = 𝒜 × 𝒮² × 𝒴 × 𝒮² × 𝒴` (YM3 L17968–17969),
`Ψ = (A; v, w, σ; p, q, r)`. -/
abbrev FourthSpace : Type _ :=
  (β → tracelessSubmodule n) × (σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) ×
    (τ → tracelessSubmodule n) × (σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) ×
      (τ → tracelessSubmodule n)

variable (n σ β τ ρ) in
/-- The inclusion `𝒳^{[4]} → 𝒳`, `ω = 0`. -/
noncomputable def fourthIncl : FourthSpace n σ β τ →ₗ[ℂ] FifthSpace n σ β τ ρ where
  toFun Ψ := (Ψ.1, Ψ.2.1, Ψ.2.2.1, Ψ.2.2.2.1, Ψ.2.2.2.2.1, Ψ.2.2.2.2.2.1, Ψ.2.2.2.2.2.2, 0)
  map_add' Ψ Ψ' := by simp
  map_smul' c Ψ := by simp

variable (n σ β τ ρ) in
/-- The projection `𝒳 → 𝒳^{[4]}` dropping `ω` (and, on outputs, the last equation). -/
noncomputable def fourthProj : FifthSpace n σ β τ ρ →ₗ[ℂ] FourthSpace n σ β τ where
  toFun Ψ := (Ψ.1, Ψ.2.1, Ψ.2.2.1, Ψ.2.2.2.1, Ψ.2.2.2.2.1, Ψ.2.2.2.2.2.1, Ψ.2.2.2.2.2.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (S : BackgroundSystem n σ β τ ρ)
  (e0 e1 : (σ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)

/-- **The fourth system** `𝕂^{[4]}[𝐔, 𝐉, 𝗃]` (YM3 L17968–17969: "the coordinate compression
obtained by removing `ω` and the last equation"). -/
noncomputable def fourthSystem (j : ρ → tracelessSubmodule n) :
    Module.End ℂ (FourthSpace n σ β τ) :=
  fourthProj n σ β τ ρ ∘ₗ S.fifthSystem e0 e1 j ∘ₗ fourthIncl n σ β τ ρ

/-- **The forcing injection of the fourth system** `ι g = (f₁, …, f₄, f₅ + Dᵀ X₅, f₆, f₇)` on
`𝓕^{[4]} = 𝒳^{[4]} × 𝒜` (YM3 L18011–18016, "For `i = 4` omit `ω, f₈`"). -/
noncomputable def fourthForcingInjection :
    (FourthSpace n σ β τ × (β → tracelessSubmodule n)) →ₗ[ℂ] FourthSpace n σ β τ :=
  fourthProj n σ β τ ρ ∘ₗ S.forcingInjection ∘ₗ (fourthIncl n σ β τ ρ).prodMap LinearMap.id

/-- **The vertex of the fourth system** `𝕎[𝗃']` (the components `f₁ = F`, `X₅ = -F`,
`F = Δ^{(2)}[𝗃'](A - Dv)`, YM3 L31067–31072). -/
noncomputable def fourthVertex (j' : ρ → tracelessSubmodule n) :
    FourthSpace n σ β τ →ₗ[ℂ] FourthSpace n σ β τ × (β → tracelessSubmodule n) :=
  (fourthProj n σ β τ ρ).prodMap LinearMap.id ∘ₗ S.multiplierVertex j' ∘ₗ fourthIncl n σ β τ ρ

/-- **The second system** `𝕂^{[2]}(v, w, σ) = (Δ'_a v + w, Δ'_a w - Q'ᵀ σ, Q' v)` (YM3
L17970–17972) on `𝒳^{[2]} = 𝒮 × 𝒮 × 𝒴`. -/
noncomputable def secondSystem :
    Module.End ℂ ((σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) ×
      (τ → tracelessSubmodule n)) where
  toFun x := (S.scalarOperator x.1 + x.2.1, S.scalarOperator x.2.1 - S.scalarMeanTranspose x.2.2,
    S.scalarMean x.1)
  map_add' x x' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq]
    split_ands <;> first | trivial | abel
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, smul_sub, RingHom.id_apply,
      Prod.smul_mk]

variable (n σ β τ ρ) in
/-- The inclusion `(v, w, σ) ↦ (0; v, w, σ; 0, 0, 0; 0)` of `𝒳^{[2]}`. -/
noncomputable def secondIncl :
    ((σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) × (τ → tracelessSubmodule n))
      →ₗ[ℂ] FifthSpace n σ β τ ρ where
  toFun x := (0, x.1, x.2.1, x.2.2, 0, 0, 0, 0)
  map_add' x x' := by simp
  map_smul' c x := by simp

variable (n σ β τ ρ) in
/-- The projection of `𝒳` on the components `(v, w, σ)` (the equations 2–4). -/
noncomputable def secondProj : FifthSpace n σ β τ ρ →ₗ[ℂ]
    (σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) × (τ → tracelessSubmodule n) where
  toFun Ψ := (Ψ.2.1, Ψ.2.2.1, Ψ.2.2.2.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The second system is the compression of the fifth** to `(v, w, σ)` and the equations 2–4
(YM3 L17970–17972). -/
theorem secondProj_comp_fifthSystem_comp_secondIncl (j : ρ → tracelessSubmodule n) :
    secondProj n σ β τ ρ ∘ₗ S.fifthSystem e0 e1 j ∘ₗ secondIncl n σ β τ ρ = S.secondSystem := by
  refine LinearMap.ext fun x ↦ ?_
  simp [secondProj, secondIncl, secondSystem, fifthSystem]

variable (n σ β τ ρ) in
/-- The inclusion `w ↦ (0; 0, w, 0; 0, 0, 0; 0)` of `𝒳^{[1]}`. -/
noncomputable def firstIncl : (σ → tracelessSubmodule n) →ₗ[ℂ] FifthSpace n σ β τ ρ where
  toFun w := (0, 0, w, 0, 0, 0, 0, 0)
  map_add' w w' := by simp
  map_smul' c w := by simp

variable (n σ β τ ρ) in
/-- The projection of `𝒳` on the component `w` (the equation 3). -/
noncomputable def firstProj : FifthSpace n σ β τ ρ →ₗ[ℂ] σ → tracelessSubmodule n where
  toFun Ψ := Ψ.2.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **The first system** `𝕂^{[1]} w = Δ'_a w` (YM3 L17972) **is the compression of the fifth** to
`w` and the equation 3. -/
theorem firstProj_comp_fifthSystem_comp_firstIncl (j : ρ → tracelessSubmodule n) :
    firstProj n σ β τ ρ ∘ₗ S.fifthSystem e0 e1 j ∘ₗ firstIncl n σ β τ ρ = S.scalarOperator := by
  refine LinearMap.ext fun x ↦ ?_
  simp [firstProj, firstIncl, fifthSystem]

/-- **The coupling of the doubled system** `𝕁 Ψ' = e₁ D f`, `f = Dᵀ A' - w'` (YM3 L27338–27341). -/
noncomputable def doubledCoupling : Module.End ℂ (FourthSpace n σ β τ) where
  toFun Ψ := (S.gradient (S.gradientTranspose Ψ.1 - Ψ.2.2.1), 0, 0, 0, 0, 0, 0)
  map_add' Ψ Ψ' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub, Prod.mk_add_mk, add_zero,
      Prod.mk.injEq, and_true]
    abel
  map_smul' c Ψ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, smul_sub, RingHom.id_apply,
      Prod.smul_mk, smul_zero]

/-- **The doubled system** `𝕂^d(Ψ, Ψ') = (𝕂 Ψ - 𝕁 Ψ', 𝕂 Ψ')` (YM3 L27338–27343) of two copies of the
fourth system at the multiplier `𝗃`. -/
noncomputable def doubledSystem (j : ρ → tracelessSubmodule n) :
    Module.End ℂ (FourthSpace n σ β τ × FourthSpace n σ β τ) :=
  (S.fourthSystem e0 e1 j ∘ₗ LinearMap.fst ℂ _ _ - S.doubledCoupling ∘ₗ LinearMap.snd ℂ _ _).prod
    (S.fourthSystem e0 e1 j ∘ₗ LinearMap.snd ℂ _ _)

end BackgroundSystem

end LatticeGauge.LargeField
