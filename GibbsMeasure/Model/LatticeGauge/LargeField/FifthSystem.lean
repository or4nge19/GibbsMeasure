/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.NonlinearResponse
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem

/-!
# The physical fifth system, its forcing injection and the multiplier vertex

`YM3/YM3_main.tex` @5d883a6 (YM3), the constrained system (I-63-64) of
`sec:trivial-constrained-system` (L17950–18016) at a complex configuration
(`sec:small-constrained-system`, L19296–19340), on the operator data of a background system
(`BackgroundSystem`: `Δ°`, `D`, `Q'`, `𝖺'`, `Q`, `𝗆`, the Hessian and mean-Hessian forms, `𝐉`):

* `BackgroundSystem.FifthSpace`: `𝒳 = 𝒜 × 𝒮² × 𝒴 × 𝒮² × 𝒴 × ℛ`,
  `Ψ = (A; v, w, σ; p, q, r; ω)`, and the forcing space `𝓕^{[5]} = 𝒳 × 𝒜`;
* `BackgroundSystem.fifthSystem S e0 e1 j`: `𝕂^{[5]}[𝐔, 𝐉, 𝗃]`, (I-63-64) with its operators at
  `𝐔` (`𝖫₁ = Δ_Y(𝐔) + D Dᵀ + Qᵀ 𝗆⁻² Q`, `Δ'_a`, `Q'`, `Q`, `D`) and the subtractions
  `𝗆_J(v) + Δ^{(2)}[𝗃](A - Dv)` in the first slot and `𝗀₀(A, v) + Dᵀ 𝗑(A, v)` in the fifth
  (I-63-63, L19317–19336); `e0 v = v₋`, `e1 v = v₊ = Ad 𝐔(b) v(b₊)` are the bond end maps;
* `BackgroundSystem.forcingInjection`: `ι g = (f₁, f₂, f₃, f₄, f₅ + Dᵀ X₅, f₆, f₇, f₈)` (L18013);
* `BackgroundSystem.multiplierVertex S j'`: the vertex `𝕎[𝗃']` (L31067–31072): components
  `f₁ = F`, `X₅ = -F`, `F = Δ^{(2)}[𝗃'](A - Dv)`, all others zero.

At a region sequence: `bondStartOp`, `bondEndOp` (the end maps `v₋`, `v₊ = Ad 𝐔(b) v(b₊)` of the
inner bonds; `regionGradientOp_eq_smul_sub`: `D = ξ⁻¹ (e1 - e0)`) and
`regionFifthSystem L N K Ω P j`, the physical fifth system of the background system of `Ω` at
the pair `P = (𝐔, 𝐉)` (ambient region `𝖠 = Y = Ω₀`, L25888).

Proved: **the vertex identity** `𝕂[𝗃 + 𝗃'] = 𝕂[𝗃] - ι 𝕎[𝗃']` (YM3 L31073–31076,
`fifthSystem_add`), from the additivity of the mean Hessian in the multiplier
(`secondMeanOperator_add`, `pairingOperator_add`).

`E₋ᵀ`, `Eᵀ` of I-63-63 are the unit-weight transposes of `e0` and `e0 + e1` (their displayed sums
over `b₋ = x`, `b₊ = x` with `Ad 𝐔(b)⁻¹`; the transpose of `Ad 𝐔(b)` for `½ tr` is `Ad 𝐔(b)⁻¹`).
The inverse `𝔼^{[5]} = 𝕂^{[5]}⁻¹` is `Ring.inverse`; its existence on the source domain is
Proposition I-65-40 / I-65-83 (owed, Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

section Additivity

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} [Fintype α]

/-- **The operator of a bilinear form is additive in the form.** -/
theorem pairingOperator_add (w : α → ℝ) (B B' : LinearMap.BilinForm ℂ (α → tracelessSubmodule n)) :
    pairingOperator w (B + B') = pairingOperator w B + pairingOperator w B' := by
  refine LinearMap.ext fun f ↦ ?_
  simp only [pairingOperator, LinearMap.add_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    ← map_add]
  congr 2
  refine LinearMap.ext fun g ↦ ?_
  simp
  ring

end Additivity

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ]

omit [Fintype σ] [Fintype τ] in
/-- **The mean Hessian is additive in the multiplier**: `Δ^{(2)}[𝗃 + 𝗃'] = Δ^{(2)}[𝗃] + Δ^{(2)}[𝗃']`
(eq:small-system-quadratic-operators: `(A, Δ^{(2)}[𝗃] A)_ξ = 2 (C^{(2)}(A), 𝗃)_𝐁` is linear in
`𝗃`). -/
theorem secondMeanOperator_add (S : BackgroundSystem n σ β τ ρ) (j j' : ρ → tracelessSubmodule n) :
    S.secondMeanOperator (j + j') = S.secondMeanOperator j + S.secondMeanOperator j' := by
  rw [secondMeanOperator, secondMeanOperator, secondMeanOperator, ← pairingOperator_add]
  congr 1
  refine LinearMap.ext fun A ↦ LinearMap.ext fun A' ↦ ?_
  simp only [LinearMap.compr₂_apply, LinearMap.add_apply, map_add]

variable (n σ β τ ρ) in
/-- **The unknowns of the fifth system** `𝒳 = 𝒜 × 𝒮² × 𝒴 × 𝒮² × 𝒴 × ℛ` (YM3 L17950–17954):
`Ψ = (A; v, w, σ; p, q, r; ω)`, the bond field `A`, the site fields `v, w, p, q`, the top fields
`σ, r` and the row field `ω`. -/
abbrev FifthSpace : Type _ :=
  (β → tracelessSubmodule n) × (σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) ×
    (τ → tracelessSubmodule n) × (σ → tracelessSubmodule n) × (σ → tracelessSubmodule n) ×
      (τ → tracelessSubmodule n) × (ρ → tracelessSubmodule n)

variable (S : BackgroundSystem n σ β τ ρ)

/-- The bondwise adjoint action `k ↦ (b ↦ [𝐉(b), k(b)])` of the current. -/
noncomputable def currentAd : Module.End ℂ (β → tracelessSubmodule n) :=
  LinearMap.pi fun b ↦ tracelessAd n (S.current b : Matrix n n ℂ) ∘ₗ LinearMap.proj b

variable (e0 e1 : (σ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)

/-- **The first-slot current term** `𝗆_J(v) = (i/2) [𝐉, v₋ + v₊]` (I-63-63), for the bond end maps
`e0 v = v₋`, `e1 v = v₊ = Ad 𝐔(b) v(b₊)`. -/
noncomputable def currentMultiplier : (σ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n :=
  (Complex.I / 2) • S.currentAd ∘ₗ (e0 + e1)

/-- The bond part `A ↦ ½ Eᵀ(i[A, 𝐉])` of `𝗀₀` (I-63-63): `Eᵀ` the unit-weight transpose of
`e0 + e1`, `i[X, 𝐉] = -i [𝐉, X]`. -/
noncomputable def currentSiteBond : (β → tracelessSubmodule n) →ₗ[ℂ] σ → tracelessSubmodule n :=
  (2 : ℂ)⁻¹ • pairingTranspose (fun _ ↦ 1) (fun _ ↦ 1) (e0 + e1) ∘ₗ ((-Complex.I) • S.currentAd)

/-- The site part `v ↦ ½ E₋ᵀ(i[Dv, 𝐉])` of `𝗀₀` (I-63-63): `E₋ᵀ` the unit-weight transpose of
`e0`. -/
noncomputable def currentSiteSite : Module.End ℂ (σ → tracelessSubmodule n) :=
  (2 : ℂ)⁻¹ • pairingTranspose (fun _ ↦ 1) (fun _ ↦ 1) e0 ∘ₗ
    ((-Complex.I) • S.currentAd) ∘ₗ S.gradient

/-- **The fifth-slot current term** `𝗀₀(A, v) = ½ Eᵀ(i[A, 𝐉]) - ½ E₋ᵀ(i[Dv, 𝐉])` (I-63-63). -/
noncomputable def currentSite (A : β → tracelessSubmodule n) (v : σ → tracelessSubmodule n) :
    σ → tracelessSubmodule n :=
  S.currentSiteBond e0 e1 A - S.currentSiteSite e0 v

/-- **The bond term** `𝗑(A, v) = -(i/2)[𝐉, v₋] - Δ^{(2)}[𝗃](A - Dv)` (I-63-63). -/
noncomputable def currentBond (j : ρ → tracelessSubmodule n) (A : β → tracelessSubmodule n)
    (v : σ → tracelessSubmodule n) : β → tracelessSubmodule n :=
  -((Complex.I / 2) • S.currentAd ∘ₗ e0) v - S.secondMeanOperator j (A - S.gradient v)

/-- The operator `𝖫₁ = Δ_Y(𝐔) + D Dᵀ + Qᵀ 𝗆⁻² Q` of the first slot (L19304–19306). -/
noncomputable def firstSlotOperator : Module.End ℂ (β → tracelessSubmodule n) :=
  S.hessian + S.gradient ∘ₗ S.gradientTranspose +
    S.physicalMeanTranspose ∘ₗ weightMul n (fun c ↦ ((S.rowScale c : ℂ) ^ 2)⁻¹) ∘ₗ S.physicalMean

/-- **The physical fifth system** `𝕂^{[5]}[𝐔, 𝐉, 𝗃]` (I-63-64 at `𝐔`, L19333–19336): on
`Ψ = (A; v, w, σ; p, q, r; ω)`,
`(𝖫₁A - D(w + p) - Qᵀω - 𝗆_J(v) - Δ^{(2)}[𝗃](A - Dv), Δ'_a v + w - DᵀA, Δ'_a w - Q'ᵀσ, Q'v,`
`Δ'_a p + Q'ᵀ r - 𝗀₀(A, v) - Dᵀ𝗑(A, v), p + Δ'_a q, -Q'q, QA)`. -/
noncomputable def fifthSystem (j : ρ → tracelessSubmodule n) :
    Module.End ℂ (FifthSpace n σ β τ ρ) where
  toFun Ψ :=
    (S.firstSlotOperator Ψ.1 - S.gradient (Ψ.2.2.1 + Ψ.2.2.2.2.1) -
        S.physicalMeanTranspose Ψ.2.2.2.2.2.2.2 -
        (S.currentMultiplier e0 e1 Ψ.2.1 + S.secondMeanOperator j (Ψ.1 - S.gradient Ψ.2.1)),
      S.scalarOperator Ψ.2.1 + Ψ.2.2.1 - S.gradientTranspose Ψ.1,
      S.scalarOperator Ψ.2.2.1 - S.scalarMeanTranspose Ψ.2.2.2.1,
      S.scalarMean Ψ.2.1,
      S.scalarOperator Ψ.2.2.2.2.1 + S.scalarMeanTranspose Ψ.2.2.2.2.2.2.1 -
        (S.currentSite e0 e1 Ψ.1 Ψ.2.1 + S.gradientTranspose (S.currentBond e0 j Ψ.1 Ψ.2.1)),
      Ψ.2.2.2.2.1 + S.scalarOperator Ψ.2.2.2.2.2.1,
      -S.scalarMean Ψ.2.2.2.2.2.1,
      S.physicalMean Ψ.1)
  map_add' Ψ Ψ' := by
    simp only [currentSite, currentBond, Prod.fst_add, Prod.snd_add, map_add, map_sub, map_neg,
      Prod.mk_add_mk, Prod.mk.injEq]
    split_ands <;> first | trivial | abel
  map_smul' c Ψ := by
    simp only [currentSite, currentBond, Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, map_add,
      map_neg, smul_sub, smul_add, smul_neg, RingHom.id_apply, Prod.smul_mk]

/-- **The forcing injection** `ι g = (f₁, f₂, f₃, f₄, f₅ + Dᵀ X₅, f₆, f₇, f₈)` on the forcing space
`𝓕^{[5]} = 𝒳 × 𝒜`, `g = (f₁, …, f₈; X₅)` (L18011–18014). -/
noncomputable def forcingInjection :
    (FifthSpace n σ β τ ρ × (β → tracelessSubmodule n)) →ₗ[ℂ] FifthSpace n σ β τ ρ where
  toFun g := (g.1.1, g.1.2.1, g.1.2.2.1, g.1.2.2.2.1, g.1.2.2.2.2.1 + S.gradientTranspose g.2,
    g.1.2.2.2.2.2.1, g.1.2.2.2.2.2.2.1, g.1.2.2.2.2.2.2.2)
  map_add' g g' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq]
    split_ands <;> first | trivial | abel
  map_smul' c g := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply, Prod.smul_mk]

/-- **The multiplier vertex** `𝕎[𝗃']` (YM3 L31067–31072): `𝕎[𝗃']Ψ` has the components
`f₁ = F`, `X₅ = -F`, `F = Δ^{(2)}[𝗃'](A - Dv)`, and all other components zero. -/
noncomputable def multiplierVertex (j' : ρ → tracelessSubmodule n) :
    FifthSpace n σ β τ ρ →ₗ[ℂ] FifthSpace n σ β τ ρ × (β → tracelessSubmodule n) where
  toFun Ψ := ((S.secondMeanOperator j' (Ψ.1 - S.gradient Ψ.2.1), 0, 0, 0, 0, 0, 0, 0),
    -S.secondMeanOperator j' (Ψ.1 - S.gradient Ψ.2.1))
  map_add' Ψ Ψ' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, map_sub, Prod.mk_add_mk, Prod.mk.injEq,
      add_zero]
    split_ands <;> first | trivial | abel
  map_smul' c Ψ := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, map_sub, smul_sub, smul_neg,
      RingHom.id_apply, Prod.smul_mk, smul_zero]

/-- **The vertex identity** `𝕂[𝗃 + 𝗃'] = 𝕂[𝗃] - ι 𝕎[𝗃']` (YM3 L31073–31076): `ι 𝕎[𝗃']Ψ =
(F, 0, 0, 0, -DᵀF, 0, 0, 0)` and the multiplier enters the system only through `Δ^{(2)}[𝗃]`. -/
theorem fifthSystem_add (j j' : ρ → tracelessSubmodule n) :
    S.fifthSystem e0 e1 (j + j') =
      S.fifthSystem e0 e1 j - S.forcingInjection ∘ₗ S.multiplierVertex j' := by
  refine LinearMap.ext fun Ψ ↦ ?_
  simp only [fifthSystem, forcingInjection, multiplierVertex, currentBond, LinearMap.coe_mk,
    AddHom.coe_mk, LinearMap.sub_apply, LinearMap.comp_apply, secondMeanOperator_add,
    LinearMap.add_apply, map_sub, map_neg, map_add, Prod.mk_sub_mk, Prod.mk.injEq]
  split_ands <;> first | trivial | abel

end BackgroundSystem

section Region

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

variable (n) in
/-- **The initial-point map** `v ↦ v₋`, `v₋(b) = v(b₋)`, on the inner bonds of `Y` (I-63-63). -/
noncomputable def bondStartOp (Y : Finset X) :
    (↥Y → tracelessSubmodule n) →ₗ[ℂ] ↥(innerBonds e Y) → tracelessSubmodule n :=
  LinearMap.pi fun b ↦ LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondStart e b)

/-- **The transported final-point map** `v ↦ v₊`, `v₊(b) = Ad 𝐔(b) v(b₊)` (I-63-63). -/
noncomputable def bondEndOp (Y : Finset X) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    (↥Y → tracelessSubmodule n) →ₗ[ℂ] ↥(innerBonds e Y) → tracelessSubmodule n :=
  LinearMap.pi fun b ↦ tracelessConj n (U b.1 : Matrix n n ℂ) ∘ₗ
    LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (innerBondEnd e b)

omit [DecidableEq ι] in
/-- **The gradient is the difference of the end maps**: `D = ξ⁻¹ (e1 - e0)` (L19256–19258). -/
theorem regionGradientOp_eq_smul_sub (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) :
    regionGradientOp e Y ξ U = ((ξ⁻¹ : ℝ) : ℂ) • (bondEndOp e Y U - bondStartOp n e Y) := by
  refine LinearMap.ext fun f ↦ funext fun b ↦ ?_
  simp [regionGradientOp, bondEndOp, bondStartOp]

end Region

section Tower

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L N K : ℕ)
  [NeZero L] [NeZero N]

/-- **The physical fifth system of a region sequence** `𝕂^{[5]}[𝐔, 𝐉, 𝗃]` (YM3 I-63-64 with
L19296–19336) at the pair `P = (𝐔, 𝐉)` and the row multiplier `𝗃`: the fifth system of the
background system of `Ω` (ambient region `𝖠 = Y = Ω₀`, L25888) with the end maps of its inner
bonds. -/
noncomputable def regionFifthSystem (Ω : ℕ → Finset (BareSite ι L N K))
    (P : Pair ι n (BareSite ι L N K)) (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) :
    Module.End ℂ (BackgroundSystem.FifthSpace n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0))
      (TopIndex ι L N K Ω) (RowIndex (reducedRows L N K Ω))) :=
  (backgroundSystem L N K Ω P).fifthSystem (bondStartOp n (Pi.single · 1) (Ω 0))
    (bondEndOp (Pi.single · 1) (Ω 0) P.1) j

end Tower

end LatticeGauge.LargeField
