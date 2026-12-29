/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMixedLogarithmRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionScalarMixed
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeOneCellStopPremisesFrame
public import GibbsMeasure.Mathlib.Analysis.Complex.Osgood
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffRestrict

/-!
# The mixed logarithm at the depth data of the flow with `V_0` the scalar part

QED3.tex 31a47c5, prop:interacting-mixed-logarithm (l.18969–18989) at the level data of the depth
flow (`m_j = μ̂_K`, `e_j = e^{-v̂_{K-j}}`, `α_χ = π/e_j`), at the radius
`t_x = e_k^{3ε}/(1 + √h C_β)` of eq:interacting-mark-radii (l.17920–17925), with `V_0` the scalar
part `∑_X E^a_{00}(X; t)` of the activities (l.18505): a REDUCTION, the Wilson parameter `ρ` a
binder with `0 < ρ ≤ 1`.

* `AbelianGauge.exists_forall_mem_norm_variableSetComponent_le_of_depthCharge_scalarPart`.

## References

* QED3.tex 31a47c5: l.17920–17925, l.18505, l.18969–19028.
-/

@[expose] public section

noncomputable section

universe u v

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff Topology

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_rowSupport` (its premises on
`𝒢`, `W`, the activities, the coarse kernel and the geometry stay premises, its constants of the
differentiated norms stay parameters); the cube exponent `m` is taken eventually; the level data
are the carrier's depth data `m_j = μ̂_K` at every level `j < k` with `L^j μ̂_K ≤ 1`,
`e_j = e^{-v̂_{K-j}}` and `α_χ = π/e_j`, with `e_* = e_k ≤ ē₀` and the level conditions
`j + 1 ≤ K`, `m + 2 ≤ T + (K - (j + 1))` for `j < k` as premises; the probe count is
`p_β = (D_β/(η L^k) + 2 L^m + 4)³` with `2r + 4 ≤ D_β`.
**prop:interacting-mixed-logarithm at the depth data of the flow, with `V_0` the scalar part**
(QED3.tex 31a47c5 l.18969–18989, proof l.18991–19028; `V_0 = ∑_X E^a_{00}(X; t)`, l.18505; the
radius `t_x = e_k^{3ε}/(1 + √h C_β)` of eq:interacting-mark-radii, l.17920–17925), a REDUCTION.
PREMISES, named first: those of that statement other than its two premises on `V_0` (the
holomorphy of `V_0` on the polydisc of radius `t_x` and the bound of its mixed derivative by the
scalar part of the derivatives of the activities), with the premise on `∂_c ∂_{c'} (W - V_0)` at
`V_0 = ∑_X E^a_{00}(X; ·)`; the probe frame `e_k ≤ 1`, `e_k = e √(η L^k)`, `η L^k = h/L` or
`h/L²`, `C_β = 2 √h (1 + h + 3h²) B`. DISCHARGED: the four conditions on the cube side `L^m`
(eventually in `m`); the level data; `e_j L^{(k-j)/2} = e_k`; `e_k ≤ e √h` and `η L^k ≤ h`; the
radius `τ = t_x/2`, with `0 < t_x` and `(t_x/2) √h C_β < e_k^{3ε}`; the lower bound of `p_β`; the
holomorphy of `V_0` on the polydisc of radius `t_x` (Osgood's lemma, from the holomorphy of the
coefficients of the activities on the closed polydisc) and the bound of its mixed derivative
(from the derivatives of the activities). The Wilson parameter `ρ` is a binder, `0 < ρ ≤ 1`, as
in that statement. BINDER ORDER: `ρ`, `L`, `ε`, `α_h`; `∃ a`; `κ`; `∃ ē₀`; `C^F`, `C^ph`, `γ_w`;
`∀ᶠ m`; `T`, `K`, `k`, `v_K`, `m̄` and the level conditions; `q` with its equation and
`q k ≤ ē₀`; `α_χ`; `C_d`; the probe; `F`; `h`, `e`, `C_β`, `D_β`; `ĉ`; the let-bound `p_β`, `t_x`;
then as that statement without `V_0`, `p_β`, `t_x`, `τ`. Conclusion: eq:interacting-mixed-logarithm
(l.18974–18978) at every field of `Ω_sf`, `sup_{|t|_∞ ≤ t_x/2} |𝒢_S(t; x)| ≤ ϖ_sep ≤ ϖ_sep^+` for
`|S| ≥ 2`. -/
theorem exists_forall_mem_norm_variableSetComponent_le_of_depthCharge_scalarPart {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ᶠ m in Filter.atTop, ∀ (T K k : ℕ) (vK mbar : ℝ), 0 < mbar →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      (∀ j < k, (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) → q k ≤ ē₀ →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q k ≤ 1 → q k = e * √(η * ((L ^ k : ℕ) : ℝ)) →
      (η * ((L ^ k : ℕ) : ℝ) = h / L ∨ η * ((L ^ k : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      let pβ : ℝ := (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
      let tx : ℝ := q k ^ (3 * ε) / (1 + √h * Cβ)
      ∀ (Ω : Type u) (Ωsf : Set Ω) (G : (↥F → ℂ) → Ω → ℂ) (D : (↥F → ℂ) → ℂ)
        (W : Ω → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ)
        (αG ϑ₀ dsep qx CV h_G M Kpol rs CW ϖ ϖp : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg]
        (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : Ω → (↥F → ℂ) → Mg →ₗ[ℂ] Ng)
        (gF : Ω → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : Ω → ↥F → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : Ω →
        Finset Pg) (𝒳P : Ω → ↥F → Finset Pg) (E : Ω → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : Ω
        → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DDEf : Ω → ↥F → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (Kc : Ω → (↥F → ℂ) → Jg → Jg → ℂ) (supp : Ω → Pg → Finset Ig) (dJ : Ω
        → Jg → Jg → ℕ) (eX : Ω → Pg → Jg → ℕ) (DX dM : Ω → Pg → ℝ) (dXP dPX : Ω → ↥F → Pg → ℝ) (dP :
        Ω → ↥F → Jg → ℕ) (Pz Qz : Ω → ↥F → Finset Zg) (dZ : Ω → Zg → Pg → ℝ) (π' : Ω → Jg → Zg) (pos
        : Ω → Ig → Fin 2 → Zg) (dY : Ω → Zg → Zg → ℝ) (A₁f : Ω → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f :
        Ω → ↥F → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (DVf : Ω → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf
        : Ω → ↥F → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : Ω → ↥F → Zg → ℕ) (d₀f : Ω → ↥F → ↥F
        → ℝ) (Jr₁ : Ω → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : Ω → ↥F → ↥F → (↥F → ℂ) → Finset Jg) (hLc
        γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
          accumulatedDeterminant
              (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
              (A := fun j ↦ LatticeLink
                (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
              (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
              (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
                else ∅)
              (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
                (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
                  ((fun l : LatticeLink
                      (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
                    c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                      (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
              (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j
                (depthMass L mbar K) (q j) (αχ j))
          k X (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖iteratedFDeriv ℂ 2 (W x - fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) t
          ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun
        _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G) (E x X u) ≤ eV ^ (1 / 4 - 7 *
        εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ s, bM.ExteriorAlgebra.repr (E x
        X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr (Hf
        x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j, ‖bN.repr (Hf
        x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF / 4 * eX x X j)) * hLc) →
      (∀ x ∈ Ωsf, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) * Real.exp (-((κV - 1) * dM x X))
        ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ExteriorAlgebra.treeRootNorm bN h_G
        (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' • (ExteriorAlgebra.ι ℂ (bN j)
        * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^ (2 * εV)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X
        t = 0) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s,
        bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM x X)) ≤ KV * pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j
        j', HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j') (A₁f x c
        (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i
        j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c z) (bM i))
        j) (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S,
        HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', Kc x (Function.update
        (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN
        j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
        (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ (ExteriorAlgebra ℂ Ng)
        (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X (Function.update (Function.update t c' w) c
        z)))) S) (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ Ωsf, ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ Ωsf, ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑
        j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈
        Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤ dY x (pos x i k) (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dXP x c X ≤ dY x (pos x i
        k) z + (M + 1)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dZ x z X ≤ dY x (pos x i
        k) z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X + dXP x c X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 2 * dZ x z X)) * Real.exp
        (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', HasDerivAt
        (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j') (t c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr
        (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t (bM i)) j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun
        w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j) (bN.repr (GF x c c' t (bM i)) j) (t
        c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w
        ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S) (bM.ExteriorAlgebra.repr (DEf x
        c X t) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
        (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt (fun w
        ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (bN.ExteriorAlgebra.repr
        (DDVf x c c' t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c
        ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s,
        bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ z ∈
        Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
        (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑
        j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈
        Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp
        x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (GF x c c' t (bM i)) j‖ ≤ CH ^
        2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp (-(γF * dY x (pos x i k) z)) *
        Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x
        i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dPX x c X ≤ dY x (pos x i
        k) z) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x c', d₀f x c c' ≤ dY x z z' ∧ d₀f x
        c c' ≤ dY x z' z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX x c X + dPX x c' X + M * dM x X
        + 2 * M + 2) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c c') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * dZ x z X)) * Real.exp
        (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 → j ∈
        Jr₁ x c t) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c c' t j
        j' ≠ 0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y, (((Jr₁ x c t).filter fun j ↦
        π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y, (((Jr₂ x c c'
        t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY x y z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j'
        ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp (-(γF * dY x (π' x j)
        z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter (fun j ↦
        π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp (-(γF * dY x y z)) *
        Real.exp (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
        univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈ Qz x c,
        ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z z')) *
        Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x
        z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x c', dsep ≤ dY x z z') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      2 ≤ Fintype.card ↥F →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
      (∀ x ∈ Ωsf, ∀ S : Finset ↥F, 2 ≤ S.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) ∧ ϖ ≤ ϖp := by
  refine (exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_rowSupport hρ hρ1 L
    hL hL5 hε hε1 hαh0 hαh1).elim fun a ha ↦ ?_
  refine ⟨a, ha.1, fun κ hκL hrate ↦ ?_⟩
  refine (ha.2 κ hκL hrate).elim fun ē₀ hē ↦ ?_
  refine ⟨ē₀, hē.1, ?_⟩
  intro CF CPph γw hγw hCF
  have hL1 : 1 < L := by omega
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hL1r : (1 : ℝ) ≤ L := by exact_mod_cast hL1.le
  have hT : Filter.Tendsto (fun n : ℕ ↦ (L : ℝ) ^ n) Filter.atTop Filter.atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 hL1)
  refine ((Filter.eventually_ge_atTop 3).and (hT.eventually_ge_atTop
    (fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2)))).mono fun m hm ↦ ?_
  have hm3 : 3 ≤ m := hm.1
  have hmF := hm.2
  have hm0 : m ≠ 0 := by omega
  have hoddM : Odd (L ^ m / L) := by
    have h := Nat.pow_div (show 1 ≤ m by omega) (NeZero.pos L)
    rw [pow_one] at h
    rw [h]
    exact hL.pow
  have h4M : 4 * L < L ^ m := by
    have h25 : 25 * L ≤ L ^ 3 := by
      calc 25 * L = 5 * 5 * L := by norm_num
        _ ≤ L * L * L := Nat.mul_le_mul (Nat.mul_le_mul hL5 hL5) le_rfl
        _ = L ^ 3 := by ring
    have h3m : L ^ 3 ≤ L ^ m := Nat.pow_le_pow_right (NeZero.pos L) hm3
    omega
  have hthr : fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤
      ((L ^ m : ℕ) : ℝ) := by
    rw [Nat.cast_pow]
    exact hmF
  intro T K k vK mbar hmbar hlev hmass q hqv hqk αχ hαχ Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂
    p v hp hadm F hF h e Cβ Dβ hh he hq1 hqe hηh hCβ hDβ ĉ hĉ pβ tx Ω Ωsf G D W d αG ϑ₀ dsep qx CV
    h_G M Kpol rs CW ϖ ϖp N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc
    supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV
    εV KV αV CH sF εc εc' C₁ hD hrep hmixed B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX
    B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri
    B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE
    B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0
    B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁
    B_hrow₂ B_hsepQ B_hQc hW hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hN hCW hϖ hϖp hcard
    B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ
    B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqv i]
    exact Real.exp_pos _
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) hB
  have hs0 : 0 < √h * Cβ := mul_pos (Real.sqrt_pos.2 hh) hCβ0
  have xmr := (markRadii_pos_and_radius_conditions (ε := ε) (hqpos k) hh hCβ0).1
  have xtx : 0 < tx := xmr.1
  have xrad1 : tx * (√h * Cβ) ≤ q k ^ (3 * ε) := xmr.2
  have xτ0 : 0 ≤ tx / 2 := (half_pos xtx).le
  have xpoly : tx / 2 * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < q k ^ (3 * ε) := by
    rw [← hCβ]
    have h1 : 0 < tx * (√h * Cβ) := mul_pos xtx hs0
    linarith only [xrad1, h1]
  have xηh : η * ((L ^ k : ℕ) : ℝ) ≤ h := by
    rcases hηh with e5 | e5 <;> rw [e5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have xesh : q k ≤ e * √h := by
    rw [hqe]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xηh) he.le
  have xej : ∀ j < k, q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = q k := by
    intro j hj
    have hkK : k ≤ K := by
      have h1 := (hlev (k - 1) (by omega)).1
      omega
    rw [hqv j, hqv k, Real.rpow_def_of_pos hL0, ← Real.exp_add]
    congr 1
    simp only [depthLogCharge]
    rw [Nat.cast_sub (hj.le.trans hkK), Nat.cast_sub hkK, Nat.cast_sub hj.le]
    ring
  have xdata : ∀ j < k, 0 ≤ depthMass L mbar K ∧ depthMass L mbar K ≤ 1 / (L ^ j : ℕ) ∧
      0 < q j ∧ q j ≤ ē₀ ∧ ∀ I, Complex.exp (Complex.I * q j * αχ j I) ^ 2 = 1 := by
    intro j hj
    have hm0 : 0 < depthMass L mbar K := depthMass_pos hL1 hmbar K
    have hqj : q j ≤ q k := by
      have h2 : (1 : ℝ) ≤ (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) :=
        Real.one_le_rpow hL1r (by positivity)
      calc q j ≤ q j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) :=
            le_mul_of_one_le_right (hqpos j).le h2
        _ = q k := xej j hj
    refine ⟨hm0.le, ?_, hqpos j, hqj.trans hqk, fun I ↦ ?_⟩
    · rw [Nat.cast_pow, le_div_iff₀ (pow_pos hL0 j), mul_comm]
      exact hmass j hj
    · rw [hαχ j]
      have hne : ((q j : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hqpos j).ne'
      have hpi : ((q j : ℝ) : ℂ) * ((Real.pi : ℂ) / (q j : ℂ)) = Real.pi := by field_simp
      have hexp : Complex.exp (Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ)) = -1 := by
        rw [Complex.ofReal_div, mul_assoc, hpi, mul_comm]
        exact Complex.exp_pi_mul_I
      change Complex.exp (Complex.I * (q j : ℂ) * ((Real.pi / q j : ℝ) : ℂ)) ^ 2 = 1
      rw [hexp]
      norm_num
  have xpβ : ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ := by
    have hηL : 0 < η * (L : ℝ) ^ k := mul_pos hη (pow_pos hL0 k)
    have h1 : (2 * r + 4) / (η * (L : ℝ) ^ k) ≤ Dβ / (η * (L : ℝ) ^ k) :=
      div_le_div_of_nonneg_right hDβ hηL.le
    have h0 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) := div_nonneg (by linarith only [hr]) hηL.le
    have hM0 : 0 ≤ M := by
      rw [hM]
      positivity
    change _ ≤ (Dβ / (η * ((L ^ k : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    rw [← hM, Nat.cast_pow]
    exact pow_le_pow_left₀ (by linarith only [h0, hM0]) (by linarith only [h1]) 3
  have hV₀ : ∀ x ∈ Ωsf, AnalyticOnNhd ℂ (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv
      (E x X u)) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx) := by
    intro x hx
    have hd : DifferentiableOn ℂ (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u))
        (Set.univ.pi fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx) :=
      DifferentiableOn.fun_sum (u := 𝒳 x) fun X hX ↦ (B_hEan x hx X hX ∅).congr fun u _ ↦
        (ExteriorAlgebra.repr_empty_eq_algebraMapInv bM (E x X u)).symm
    exact DifferentiableOn.analyticOnNhd_of_finiteDimensional
      (hd.mono (Set.pi_mono fun _ _ ↦ Metric.ball_subset_closedBall))
      (isOpen_set_pi Set.finite_univ fun _ _ ↦ Metric.isOpen_ball)
  have hV₀DD : ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ‖iteratedFDeriv ℂ 2 (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) t
        ![Pi.single c 1, Pi.single c' 1]‖ ≤
        ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf x c c' X t)‖ :=
    forall_mem_norm_iteratedFDeriv_two_le_of_eq_sum_algebraMapInv bM Ωsf 𝒳
      (fun x u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) E DEf DDEf xtx hV₀
      (fun _ _ _ _ ↦ rfl)
      (fun x hx c c' hcc t ht z hz X hX ↦ B_hDEb x hx c c' hcc t ht z hz X hX ∅)
      (fun x hx c c' hcc t ht X hX ↦ B_hDDE x hx c c' hcc t ht X hX ∅)
  exact hē.2 CF CPph γw hγw hCF m T K k (dvd_pow_self L hm0) hoddM h4M hthr hlev
    (fun _ ↦ depthMass L mbar K) q αχ xdata Cd hCd β z η r B hη hη1 hr hB hβ hβz hB₁ hB₂ p v hp hadm
    F hF (tx / 2) h e (q k) xτ0 he (hqpos k) hq1 xesh xηh xpoly xej ĉ hĉ Ω Ωsf G D W
    (fun x u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X u)) d αG ϑ₀ dsep qx CV h_G pβ M Kpol
    rs tx CW ϖ ϖp N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
    Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD
    hrep hmixed hV₀DD B_hEan B_hE B_hsupp B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c
    B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP
    B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD
    B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁
    B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hV₀
    xtx le_rfl hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep xpβ hN hCW hϖ hϖp hcard B__hsmall₁
    B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0
    B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁

end AbelianGauge
