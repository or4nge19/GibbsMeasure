/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FifthSystem

/-!
# Cutoffs on the fifth system: multiplication, the lifted forcing cutoff, the commutator

`YM3/YM3_main.tex` @5d883a6 (YM3), subsec:regular-cutoff (L21724–21907), on the operator data of a
background system (`BackgroundSystem`) and its fifth system (`BackgroundSystem.fifthSystem`):

* `BackgroundSystem.fifthMul cσ cβ cτ cρ`: multiplication of the unknowns `𝒳` by functions on the
  four index kinds (bonds, sites, tops, rows); a real cutoff `h` "is always evaluated at index base
  points" (L21724–21725), the region instance is `regionBaseMul`;
* `BackgroundSystem.forcingCutoff`: the lifted forcing cutoff `h ⋆ g` of eq:regular-forcing-cutoff
  (L21900–21907): `h g` on `𝓕^{[5]} = 𝒳 × 𝒜` except `(h ⋆ g)_5 = h f₅ - [Dᵀ, h] X₅`; proved:
  `forcingInjection_forcingCutoff`, `ι (h ⋆ g) = h ι g` (the identity displayed there);
* `BackgroundSystem.cutoffCommutator`: `ℂ_h` (L21751–21762): the components of
  `[𝕂, h] Ψ = ⁅𝕂, h⁆ Ψ` in every slot but `f₅`, and (eq:regular-cutoff-fifth-slot)
  `f₅ = 𝖼^h p + [Q'ᵀ 𝖺' Q', h] p + [Q'ᵀ, h] r - 𝗀₀^h(A, v) - [Dᵀ, h] 𝗑(A, v)`,
  `X₅ = X^{h[p]} - 𝗑^h(A, v)`, `𝗍^h(A, v) = 𝗍(hA, hv) - h 𝗍(A, v)`; the slope `k` of the cutoff on
  the bonds (`X^{h[f]} = k ⊙ (f₋ + f₊)`, L21734–21739) and its curvature `𝖼^h` on the sites are
  arguments (their region values are `regionCutoffSlope`, `regionCutoffCurvature`);
* `lie_fifthSystem_fifthMul`: **reduction** of `[𝕂, h] = ι ℂ_h` (lem:regular-cutoff,
  eq:regular-cutoff-bound, first identity) to eq:regular-laplacian-cutoff
  `[Δ°, h] f = Dᵀ X^{h[f]} + 𝖼^h f` (L21746–21750), a hypothesis of this abstract lemma; at a
  region it is the theorem `regionLaplacian_cutoff` and the identity is
  `lie_fifthSystem_regionBaseMul` (`PieceLift`);
* the slot maps `rowSource` (an eighth-slot source `e_c`) and `rowOutput` (the last component),
  for the blocks `[𝔼]_{A,8}`, `[𝔼]_{ω,8}` of L30979, L32511–32513.

Not here: the estimates of lem:regular-cutoff (owed, Divergences row YM3-STEP-PROGRAMME
[LOCAL-TREES]).
-/

@[expose] public section

namespace LatticeGauge.LargeField

namespace BackgroundSystem

variable {n σ β τ ρ : Type*} [Fintype n] [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ]
  [Fintype ρ]

variable (n) in
/-- **Multiplication of the unknowns by functions on the index kinds**: `h Ψ` with `cβ` on the bond
field `A`, `cσ` on the site fields `v, w, p, q`, `cτ` on the top fields `σ, r` and `cρ` on the row
field `ω` (YM3 L21724–21725, the values of `h` at the base points). -/
noncomputable def fifthMul (cσ : σ → ℂ) (cβ : β → ℂ) (cτ : τ → ℂ) (cρ : ρ → ℂ) :
    Module.End ℂ (FifthSpace n σ β τ ρ) :=
  (weightMul n cβ).prodMap ((weightMul n cσ).prodMap ((weightMul n cσ).prodMap
    ((weightMul n cτ).prodMap ((weightMul n cσ).prodMap ((weightMul n cσ).prodMap
      ((weightMul n cτ).prodMap (weightMul n cρ)))))))

omit [DecidableEq n] [Fintype σ] [Fintype β] [Fintype τ] [Fintype ρ] in
/-- Multiplication by the constant functions `1` is the identity. -/
theorem fifthMul_one : fifthMul n (1 : σ → ℂ) (1 : β → ℂ) (1 : τ → ℂ) (1 : ρ → ℂ) = 1 := by
  refine LinearMap.ext fun Ψ ↦ ?_
  simp [fifthMul, weightMul]

variable (S : BackgroundSystem n σ β τ ρ) (cσ : σ → ℂ) (cβ : β → ℂ) (cτ : τ → ℂ) (cρ : ρ → ℂ)

/-- **The lifted forcing cutoff** `h ⋆ g` (eq:regular-forcing-cutoff, YM3 L21900–21905) on the
forcing space `𝓕^{[5]} = 𝒳 × 𝒜`, `g = (f₁, …, f₈; X₅)`: it agrees with `h g` except in the fifth
scalar component, `(h ⋆ g)_5 = h f₅ - [Dᵀ, h] X₅`, `[Dᵀ, h] X = Dᵀ (h X) - h Dᵀ X`. -/
noncomputable def forcingCutoff :
    Module.End ℂ (FifthSpace n σ β τ ρ × (β → tracelessSubmodule n)) where
  toFun g := ((weightMul n cβ g.1.1, weightMul n cσ g.1.2.1, weightMul n cσ g.1.2.2.1,
      weightMul n cτ g.1.2.2.2.1,
      weightMul n cσ g.1.2.2.2.2.1 -
        (S.gradientTranspose (weightMul n cβ g.2) - weightMul n cσ (S.gradientTranspose g.2)),
      weightMul n cσ g.1.2.2.2.2.2.1, weightMul n cτ g.1.2.2.2.2.2.2.1,
      weightMul n cρ g.1.2.2.2.2.2.2.2), weightMul n cβ g.2)
  map_add' g g' := by
    simp only [Prod.fst_add, Prod.snd_add, map_add, Prod.mk_add_mk, Prod.mk.injEq]
    split_ands <;> first | trivial | abel
  map_smul' c g := by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, RingHom.id_apply, Prod.smul_mk]

omit [Fintype τ] [Fintype ρ] in
/-- **`ι (h ⋆ g) = h ι g`** (eq:regular-forcing-cutoff, YM3 L21905–21907: "The identity follows by
adding `Dᵀ(h X₅)` to the displayed component"). -/
theorem forcingInjection_forcingCutoff (g : FifthSpace n σ β τ ρ × (β → tracelessSubmodule n)) :
    S.forcingInjection (S.forcingCutoff cσ cβ cτ cρ g) =
      fifthMul n cσ cβ cτ cρ (S.forcingInjection g) := by
  simp only [forcingCutoff, forcingInjection, fifthMul, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.prodMap_apply, map_add, Prod.mk.injEq]
  split_ands <;> first | trivial | abel

variable (e0 e1 : (σ → tracelessSubmodule n) →ₗ[ℂ] β → tracelessSubmodule n)

/-- **The cutoff commutator** `ℂ_h Ψ ∈ 𝓕^{[5]}` (YM3 L21751–21762) of the fifth system
`𝕂 = 𝕂^{[5]}[𝐔, 𝐉, 𝗃]` and the multiplication `h = fifthMul cσ cβ cτ cρ`: the components of
`⁅𝕂, h⁆ Ψ = 𝕂 (h Ψ) - h (𝕂 Ψ)` in every slot but `f₅`, and (eq:regular-cutoff-fifth-slot)
`f₅ = 𝖼^h p + [Q'ᵀ 𝖺' Q', h] p + [Q'ᵀ, h] r - 𝗀₀^h(A, v) - [Dᵀ, h] 𝗑(A, v)`,
`X₅ = X^{h[p]} - 𝗑^h(A, v)`, with `𝗍^h(A, v) = 𝗍(h A, h v) - h 𝗍(A, v)`,
`X^{h[p]} = k ⊙ (p₋ + p₊)` for the slope `k` of the cutoff on the bonds, and `𝖼^h = ch` its
curvature on the sites. -/
noncomputable def cutoffCommutator (j : ρ → tracelessSubmodule n) (k : β → ℂ) (ch : σ → ℂ) :
    FifthSpace n σ β τ ρ →ₗ[ℂ] FifthSpace n σ β τ ρ × (β → tracelessSubmodule n) where
  toFun Ψ :=
    (((⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).1,
      (⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).2.1,
      (⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).2.2.1,
      (⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).2.2.2.1,
      weightMul n ch Ψ.2.2.2.2.1 +
          ((S.scalarMeanTranspose ∘ₗ weightMul n (fun y ↦ (S.topCoefficient y : ℂ)) ∘ₗ
              S.scalarMean) (weightMul n cσ Ψ.2.2.2.2.1) -
            weightMul n cσ ((S.scalarMeanTranspose ∘ₗ
              weightMul n (fun y ↦ (S.topCoefficient y : ℂ)) ∘ₗ S.scalarMean) Ψ.2.2.2.2.1)) +
          (S.scalarMeanTranspose (weightMul n cτ Ψ.2.2.2.2.2.2.1) -
            weightMul n cσ (S.scalarMeanTranspose Ψ.2.2.2.2.2.2.1)) -
          (S.currentSite e0 e1 (weightMul n cβ Ψ.1) (weightMul n cσ Ψ.2.1) -
            weightMul n cσ (S.currentSite e0 e1 Ψ.1 Ψ.2.1)) -
          (S.gradientTranspose (weightMul n cβ (S.currentBond e0 j Ψ.1 Ψ.2.1)) -
            weightMul n cσ (S.gradientTranspose (S.currentBond e0 j Ψ.1 Ψ.2.1))),
      (⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).2.2.2.2.2.1,
      (⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).2.2.2.2.2.2.1,
      (⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ Ψ).2.2.2.2.2.2.2),
    weightMul n k ((e0 + e1) Ψ.2.2.2.2.1) -
      (S.currentBond e0 j (weightMul n cβ Ψ.1) (weightMul n cσ Ψ.2.1) -
        weightMul n cβ (S.currentBond e0 j Ψ.1 Ψ.2.1)))
  map_add' Ψ Ψ' := by
    simp only [currentSite, currentBond, Prod.fst_add, Prod.snd_add, map_add, map_sub, map_neg,
      LinearMap.add_apply, Prod.mk_add_mk, Prod.mk.injEq]
    split_ands <;> first | trivial | abel
  map_smul' c Ψ := by
    simp only [currentSite, currentBond, Prod.smul_fst, Prod.smul_snd, map_smul, map_sub,
      map_add, map_neg, LinearMap.add_apply, smul_sub, smul_add, smul_neg, RingHom.id_apply,
      Prod.smul_mk]

/-- **Reduction of the commutator identity** `[𝕂, h] = ι ℂ_h` (lem:regular-cutoff,
eq:regular-cutoff-bound, first identity, YM3 L21772–21774) to eq:regular-laplacian-cutoff
`[Δ°, h] f = Dᵀ X^{h[f]} + 𝖼^h f` (L21746–21750, "Direct expansion of (I-63-28)"), here the
hypothesis `hΔ`: the other slots of `ι ℂ_h` are those of `[𝕂, h]` by definition, and the fifth is
`[Δ'_a, h] p + [Q'ᵀ, h] r - 𝗀₀^h - (Dᵀ 𝗑)^h` with `(Dᵀ 𝗑)^h = Dᵀ 𝗑^h + [Dᵀ, h] 𝗑`
(L21890–21894). -/
theorem lie_fifthSystem_fifthMul (j : ρ → tracelessSubmodule n) (k : β → ℂ) (ch : σ → ℂ)
    (hΔ : ∀ f, S.laplacian (weightMul n cσ f) - weightMul n cσ (S.laplacian f) =
      S.gradientTranspose (weightMul n k ((e0 + e1) f)) + weightMul n ch f) :
    ⁅S.fifthSystem e0 e1 j, fifthMul n cσ cβ cτ cρ⁆ =
      S.forcingInjection ∘ₗ S.cutoffCommutator cσ cβ cτ cρ e0 e1 j k ch := by
  refine LinearMap.ext fun Ψ ↦ ?_
  have h5 := hΔ Ψ.2.2.2.2.1
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))
  simp only [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.comp_apply,
    forcingInjection, cutoffCommutator, fifthSystem, fifthMul, scalarOperator,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.add_apply, map_add,
    map_sub, Prod.fst_sub, Prod.snd_sub] at h5 ⊢
  rw [← sub_eq_zero]
  rw [← sub_eq_zero] at h5
  rw [← h5]
  abel

variable (n σ β τ ρ) in
/-- **The eighth-slot source** `ω ↦ (0; 0, 0, 0; 0, 0, 0; ω)` (a row source `e_c`, L30979). -/
noncomputable def rowSource : (ρ → tracelessSubmodule n) →ₗ[ℂ] FifthSpace n σ β τ ρ where
  toFun ω := (0, 0, 0, 0, 0, 0, 0, ω)
  map_add' ω ω' := by simp
  map_smul' c ω := by simp

variable (n σ β τ ρ) in
/-- **The last component** `Ψ ↦ ω` of the unknowns (the output of the block `[𝔼]_{ω,8}`). -/
noncomputable def rowOutput : FifthSpace n σ β τ ρ →ₗ[ℂ] ρ → tracelessSubmodule n where
  toFun Ψ := Ψ.2.2.2.2.2.2.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BackgroundSystem

end LatticeGauge.LargeField
