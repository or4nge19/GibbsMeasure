/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TopSystem
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedPrimitivePolymer
public import GibbsMeasure.Model.ChamberDirac.WeakenedLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveContour

/-!
# The fermion families of the top system

[CV1, §4.3] (`subsec:rgcov-top-system`): on a chosen top torus the local fermion families of
FBM1 eq:local-coarse-families, with their constants `(C^F, γ^F)`, project to every odd smaller
torus at the common constants `(C_w, γ_w)` of eq:rgcov-top-constants. Each theorem here composes
one fermion instance of `Renormalization/PrimitiveChamber` (at `n = 2`, on the top torus
`(ℤ/J N)³`) with `IsPrimitiveKernel.fermionProjection_top`.

The fermion constants stay existential at source strength: FBM1's `thm:chamber-locality` gives
"`a' > 0` and `0 < γ ≤ (6L)⁻¹` depending only on `ρ, L, α`", so `C^F` and `γ^F = ϑ / ℓ₁` are the
constants of each instance, quantified before the tori, the blocks and the photon data
`(C^P, γ_P, M)`. The common rate is `γ_w = topRate γ^F γ_P = min(γ^F, γ_P / 2)` and the common
constant `C_w = topConst C^F C^P γ_w M`.

* `isPrimitiveKernel_fermionProjection_weakenedSum_polymerKernel_blockedChamberDirac`: the
  weakened walk expansion `S(s)`, `|s_□| ≤ r`, with `C^F = 2⁵ r^{K_c} C ℓ₁`.
* `isPrimitiveKernel_fermionProjection_weakenedSum_polymerKernelSym_blockedChamberDirac`: the
  symmetrized weakened family `S^{sy}(s)`, same constants.
* `isPrimitiveKernel_fermionProjection_blockedChamberDirac_inv_of_small`: the blocked inverse at
  small connections, `C^F = 2 C ℓ₁` (a reduction of FBM1 Proposition 3.2, the first bound at
  `k ≥ 1`, NOT the source statement: the differences of
  `isPrimitiveKernel_blockedChamberDirac_inv_of_small`).
* `isPrimitiveKernel_fermionProjection_levelZeroDirac_inv`: the level-zero resolvent, which
  keeps the factor `(1 + |y|)⁻¹` ([CV1, Proposition 4.2]: "at zero the resolvent estimate retains
  `(1 + y)⁻¹`").
* `norm_sum_fermionProjection_polymerKernel_blockedChamberDirac_le_top`,
  `norm_sum_fermionProjection_polymerKernelSym_blockedChamberDirac_le_top`,
  `norm_sum_fermionProjection_levelZeroPolymerKernel_le_top`: the polymer families `S(Z)`,
  `S^{sy}(Z)`, `S_{0,y}(Z)` at the parameter cubes `X'_k = □_k^{~1}` of the `M`-cube torus and the
  polymer rate `κ' = κ_w + κ₀` ([CV1, §4.3]: "take the polymer decay rate `κ' = κ_w + κ₀`"),
  `r = e^{κ'}`: `|∑_{p Z = X} A(Z)(b, a)| ≤ C_w e^{-γ_w d(b, a)} e^{-κ_w d_M(X)}` with
  `C^F = 2⁵ e^{26 κ'} C ℓ₁` (resp. `2⁵ e^{26 κ'} G₀ (1 + |y|)⁻¹`). Connectivity of the polymers and
  the support map of the rows are discharged (`preconnected_of_polymerKernel_apply_ne_zero`, the
  cutoff support lemmas), so the only hypotheses are those of the instances.

* `isPrimitiveKernel_spinorProjection_coarseCovariance_torus_top`: the coarse families `Γ(s)` and
  `M(Z)` of `isPrimitiveKernel_coarseCovariance_torus` live on the unit-lattice spinor indices;
  they project by the odd-cover projection of unit spinors (`OddCover.spinorProjection`, the same
  antiperiodic character as chamber spinors), `IsPrimitiveKernel.spinorProjection_top`.

* `norm_sum_spinorProjection_weakenedDiracPrimitive_le_top`: the polymer-sum form of the coarse
  polymers `M(X)` at a complex connection (FBM1 eq:local-coarse-families, the setting of
  `exists_weakenedFamiliesC_spec` on native torus blocks): `|∑_{p Z = X} M(Z)(y, y')| ≤
  C_w e^{-γ_w d(y, y')} e^{-κ_w d_M(X)}`, from the generic `norm_sum_univ_spinorProjection_le_top`,
  the row support `Polymer.cube_mem_of_weakenedDiracPrimitive_apply_ne_zero` and the
  connectivity `connected_of_weakenedDiracPrimitive_apply_ne_zero`.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), §4.3, eq:rgcov-top-constants.
* FBM1: *Chamber fermion locality and local integration*, Propositions 3.2, 4.1, and
  (level-zero-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge

/-! ### The blocked families -/

section Blocked

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
  (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ)

include hγ hγγ hw hρ hw0 hb hκ

/-- **The weakened walk expansion in the top system** ([CV1, §4.3] for FBM1's `S(s)`): the
weakened family `S(s)`, `|s_□| ≤ r`, of the top torus `(ℤ/J N)³` projects to the odd smaller
torus `(ℤ/N)³` as a primitive kernel with the common constants, `C^F = 2⁵ r^{K_c} C ℓ₁`,
`γ^F = ϑ / ℓ₁` (`isPrimitiveKernel_weakenedSum_polymerKernel_blockedChamberDirac`). -/
theorem isPrimitiveKernel_fermionProjection_weakenedSum_polymerKernel_blockedChamberDirac :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (J * N)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod (J * N)) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = J * N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ J * N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ 5 * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (J * N)) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod (J * N)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ CP γP M : ℝ, 0 ≤ γP →
      6 ≤ topRate (ϑ / ℓ₁) γP * N → IsPrimitiveKernel (OddCover.fermionProjection J N
            (weakenedSum (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦
                X' (ω.2 0) ∪ walkSupport X' ω.2)
              (1 : Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
                (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ)
              (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
                L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ
                  φ₁' φL c * cutoffMatrix sc k)
              (fun k ↦ ⁅cutoffMatrix (s := s) (N := J * N) sc k,
                blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                  (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
                blockedLocalInverse γ w ρ L ℓ₁
                  (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                  cutoffMatrix sc k)) t))
        (topConst (2 ^ 5 * r ^ Kc * (C * ℓ₁)) CP (topRate (ϑ / ℓ₁) γP) M)
        (topRate (ϑ / ℓ₁) γP) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    isPrimitiveKernel_weakenedSum_polymerKernel_blockedChamberDirac (n := 2) γ w ρ (by norm_num)
      hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ J N _ _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r
      hr hM' u
    φ₁' φL g δ hδ hu hφ₁ hφL hsmall t ht CP γP M hγP hgap ↦ ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hA := h (J * N) p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc
    K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall t ht
  exact hA.fermionProjection_top J N (by positivity) CP γP M
    (le_min (by positivity) (by linarith)) hgap

/-- **The symmetrized weakened walk expansion in the top system** ([CV1, §4.3] for FBM1's
`S^{sy}(s)`): projected with the common constants, `C^F = 2⁵ r^{K_c} C ℓ₁`, `γ^F = ϑ / ℓ₁`
(`isPrimitiveKernel_polymerKernelSym_blockedChamberDirac`). -/
theorem isPrimitiveKernel_fermionProjection_weakenedSum_polymerKernelSym_blockedChamberDirac :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (J * N)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod (J * N)) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = J * N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ J * N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ 5 * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (J * N)) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod (J * N)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := J * N) sc k, F⁆ * G k * cutoffMatrix sc k) Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := J * N) sc k⁆) Z)
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) → ∀ CP γP M : ℝ, 0 ≤ γP →
      6 ≤ topRate (ϑ / ℓ₁) γP * N →
      IsPrimitiveKernel (OddCover.fermionProjection J N (weakenedSum Ssy t))
        (topConst (2 ^ 5 * r ^ Kc * (C * ℓ₁)) CP (topRate (ϑ / ℓ₁) γP) M)
        (topRate (ϑ / ℓ₁) γP) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    isPrimitiveKernel_polymerKernelSym_blockedChamberDirac (n := 2) γ w ρ (by norm_num)
      hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ J N _ _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r
      hr hM' u
    φ₁' φL g δ hδ hu hφ₁ hφL hsmall t ht CP γP M hγP hgap ↦ ?_⟩
  have hr0 : 0 ≤ r := by linarith
  have hA := (h (J * N) p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc
    K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall).2 t ht
  exact hA.fermionProjection_top J N (by positivity) CP γP M
    (le_min (by positivity) (by linarith)) hgap

/-- **The blocked inverse at small connections in the top system** ([CV1, §4.3]; a reduction of
FBM1 Proposition 3.2, QED3.tex 31a47c5 `prop:small-connection-inverse` l.7164–7173, the first
bound at `k ≥ 1`, NOT the source statement, with the differences of
`isPrimitiveKernel_blockedChamberDirac_inv_of_small`, Divergences DEF-W111-SCALE (13)): `F⁻¹`
projects with the common constants, `C^F = 2 C ℓ₁`, `γ^F = ϑ / ℓ₁`. -/
theorem isPrimitiveKernel_fermionProjection_blockedChamberDirac_inv_of_small :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (J * N)) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod (J * N)) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (u : CubicalCell (Fin 3 → ZMod (J * N)) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
        ∀ CP γP M : ℝ, 0 ≤ γP → 6 ≤ topRate (ϑ / ℓ₁) γP * N →
        IsPrimitiveKernel (OddCover.fermionProjection J N
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹)
          (topConst (2 * (C * ℓ₁)) CP (topRate (ϑ / ℓ₁) γP) M) (topRate (ϑ / ℓ₁) γP) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, h⟩ :=
    isPrimitiveKernel_blockedChamberDirac_inv_of_small (n := 2) γ w ρ (by norm_num)
      hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, fun {B B₁} _ _ J N _ _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ
    hΓΓ c hdisk hfine hcoarse m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  obtain ⟨hU, hK⟩ := h (J * N) p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall
  exact ⟨hU, fun CP γP M hγP hgap ↦ hK.fermionProjection_top J N (by positivity) CP γP M
    (le_min (by positivity) (by linarith)) hgap⟩

end Blocked

/-! ### The level-zero resolvent -/

section LevelZero

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **The level-zero resolvent in the top system** ([CV1, §4.3] for FBM1 (level-zero-kernel)):
`F_y(0)⁻¹` projects with the common constants, `C^F = C₀₀ (1 + |y|)⁻¹`, `γ^F = a_z`; the
projected bound keeps the factor `(1 + |y|)⁻¹` ([CV1, Proposition 4.2]); the constants are
uniform in `γ₅` (`isPrimitiveKernel_levelZeroDirac_inv`). -/
theorem isPrimitiveKernel_fermionProjection_levelZeroDirac_inv (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) :
    ∃ C₀₀, 0 ≤ C₀₀ ∧ ∃ az > 0, ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ {B : Type*} [DecidableEq B] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin 3 → ZMod (J * N)) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m → ∀ y : ℝ,
      IsUnit (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1)
            bL y) ∧
        ∀ CP γP M : ℝ, 0 ≤ γP → 6 ≤ topRate az γP * N →
        IsPrimitiveKernel (OddCover.fermionProjection J N (levelZeroDirac p γ w ρ
          (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1) bL y)⁻¹)
          (topConst (C₀₀ * (1 + |y|)⁻¹) CP (topRate az γP) M) (topRate az γP) := by
  obtain ⟨C₀₀, hC₀₀, az, haz, h⟩ := isPrimitiveKernel_levelZeroDirac_inv (n := 2) γ w ρ hγ hγγ hρ
    hw0 ℓ hbL
  refine ⟨C₀₀, hC₀₀, az, haz, fun Γ hΓ hΓΓ hanti {B} _ J N _ _ p hp β hβ m hm y ↦ ?_⟩
  obtain ⟨hU, hK⟩ := h Γ hΓ hΓΓ hanti (J * N) p hp β hβ m hm y
  exact ⟨hU, fun CP γP M hγP hgap ↦ hK.fermionProjection_top J N (by positivity) CP γP M
    (le_min haz.le (by linarith)) hgap⟩

end LevelZero

/-! ### Polymer families -/

section Polymer

variable (J N : ℕ) [NeZero J] [NeZero N]

/-- **Projected polymer sums over all polymers**: `norm_sum_fermionProjection_le_top` for a
family vanishing off the wall-connected polymers, summed over every `X'` with `p X' = X`. -/
theorem norm_sum_univ_fermionProjection_le_top {M' : ℕ} [NeZero M'] {s : Type*} [Fintype s]
    [DecidableEq s]
    (A : Finset (Fin 3 → ZMod (J * M')) →
      Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ)
    (hconn : ∀ X' a e, A X' a e ≠ 0 → ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
      (X' : Set (Fin 3 → ZMod (J * M')))).Connected)
    {CF γF κw κ₀ : ℝ} (hCF : 0 ≤ CF) (CP γP M : ℝ) (hγ : 0 ≤ topRate γF γP)
    (hgap : 6 ≤ topRate γF γP * N) (hκw : 0 ≤ κw) (hκ₀ : Polymer.decay₀ ≤ κ₀)
    (hA : ∀ X' : Finset (Fin 3 → ZMod (J * M')),
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
      (X' : Set (Fin 3 → ZMod (J * M')))).Connected →
      IsPrimitiveKernel (A X') (CF * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X')) γF)
    (q : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → Fin 3 → ZMod (J * M'))
    (hsupp : ∀ X' b t, A X' (OddCover.chamberLift J N b) t ≠ 0 → q b ∈ X')
    (X : Finset (Fin 3 → ZMod M')) (b a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) :
    ‖∑ X' with X'.image (OddCover.siteProj J M') = X,
        OddCover.fermionProjection J N (A X') b a‖ ≤
      topConst CF CP (topRate γF γP) M * Real.exp (-topRate γF γP * indexDist b a) *
        Real.exp (-κw * Polymer.size M' X) := by
  classical
  set 𝒮 := ({X' | ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
    (X' : Set (Fin 3 → ZMod (J * M')))).Connected} : Finset (Finset (Fin 3 → ZMod (J * M'))))
  have h0 : ∀ X' ∉ 𝒮, A X' = 0 := fun X' hX' ↦ by
    ext a e
    by_contra h
    exact hX' (by simpa [𝒮] using hconn X' a e h)
  have hsum : ∑ X' with X'.image (OddCover.siteProj J M') = X,
      OddCover.fermionProjection J N (A X') b a =
      ∑ X' ∈ 𝒮 with X'.image (OddCover.siteProj J M') = X,
        OddCover.fermionProjection J N (A X') b a := by
    refine (sum_subset (fun X' hX' ↦ ?_) fun X' hU hX' ↦ ?_).symm
    · rw [mem_filter] at hX' ⊢
      exact ⟨mem_univ _, hX'.2⟩
    · have hS : X' ∉ 𝒮 := fun h ↦ hX' (mem_filter.2 ⟨h, (mem_filter.1 hU).2⟩)
      rw [h0 X' hS, OddCover.fermionProjection, Matrix.periodize_zero, Matrix.zero_apply]
  rw [hsum]
  exact norm_sum_fermionProjection_le_top J N A 𝒮 (fun X' hX' ↦ by simpa [𝒮] using hX') hCF CP
    γP M hγ hgap hκw hκ₀ (fun X' hX' ↦ hA X' (by simpa [𝒮] using hX')) q
    (fun X' _ ↦ hsupp X') X b a

omit [NeZero J] [NeZero N] in
/-- **The polymer setting of the top torus**: with `s M' = N` and FBM1's `4 L ℓ₁ < s`, the corner
torus `(ℤ/J M')³` has `s (J M') = J N`, the margin `2 L ℓ₁ ≤ s` (twice the sup range of the
blocked operator), at most `27` neighbouring corners, and `r = e^{κ_w + κ₀} ≥ 1`. -/
theorem polymerSetup (L : ℕ) [NeZero L] {ℓ₁ sc M' : ℕ} [NeZero ℓ₁] (hNM : sc * M' = N)
    (hsc : 4 * (L * ℓ₁) < sc) {κw κ₀ : ℝ} (hκw : 0 ≤ κw) (hκ₀ : Polymer.decay₀ ≤ κ₀) :
    sc * (J * M') = J * N ∧ 0 < sc ∧ 2 * (L * ℓ₁) ≤ sc ∧
      (∀ k : Fin 3 → ZMod (J * M'), #(cubeNeighbours k) ≤ 27) ∧ 1 ≤ Real.exp (κw + κ₀) := by
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hd : 0 ≤ Polymer.decay₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨by rw [← hNM]; ring, ?_, ?_, fun k ↦ (card_cubeNeighbours_le k).trans (by simp),
    Real.one_le_exp (by linarith)⟩ <;>
  · generalize L * ℓ₁ = t at hLℓ hsc ⊢
    omega

/-- **The weakening factor at the polymer rate**: for `r = e^{κ'}`, `κ' = κ_w + κ₀`, and a
wall-connected `Z`, `2⁵ r^{27} K / r^{#Z} ≤ 2⁵ r^{26} K e^{-κ' d_M(Z)}`
(`Polymer.inv_pow_card_le_exp_neg_size`). -/
theorem polymerWeight_le {M : ℕ} {Z : Finset (Fin 3 → ZMod M)}
    (hZ : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod M)).induce
      (Z : Set (Fin 3 → ZMod M))).Connected)
    {κw κ₀ : ℝ} (hκw : 0 ≤ κw) (hκ₀ : Polymer.decay₀ ≤ κ₀) {K : ℝ} (hK₀ : 0 ≤ K) :
    2 ^ 5 * Real.exp (κw + κ₀) ^ 27 * K / Real.exp (κw + κ₀) ^ #Z ≤
      2 ^ 5 * Real.exp (κw + κ₀) ^ 26 * K * Real.exp (-(κw + κ₀) * Polymer.size M Z) := by
  have hd : 0 ≤ Polymer.decay₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  set r := Real.exp (κw + κ₀) with hrdef
  have hr : 1 ≤ r := Real.one_le_exp (by linarith)
  have hr0 : 0 < r := Real.exp_pos _
  have hinv := Polymer.inv_pow_card_le_exp_neg_size hZ hr
  have hlog : Real.log r = κw + κ₀ := Real.log_exp _
  rw [hlog] at hinv
  have hK : 0 ≤ 2 ^ 5 * r ^ 27 * K := by positivity
  calc 2 ^ 5 * r ^ 27 * K / r ^ #Z = 2 ^ 5 * r ^ 27 * K * (r ^ #Z)⁻¹ :=
        div_eq_mul_inv _ _
    _ ≤ 2 ^ 5 * r ^ 27 * K * (r⁻¹ * Real.exp (-(κw + κ₀) * Polymer.size M Z)) :=
        mul_le_mul_of_nonneg_left hinv hK
    _ = 2 ^ 5 * (r ^ 26 * (r * r⁻¹)) * K * Real.exp (-(κw + κ₀) * Polymer.size M Z) := by
        ring
    _ = _ := by rw [mul_inv_cancel₀ hr0.ne', mul_one]

end Polymer


/-! ### The blocked polymer families -/

section BlockedPolymer

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
  (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ)

include hγ hγγ hw hρ hw0 hb hκ

/-- **The polymer propagators in the top system** ([CV1, §4.3] and [CV1, Proposition 4.2] for
FBM1 Proposition 4.1): at the parameter cubes `X'_k = □_k^{~1}` of the `M`-cube torus
`(ℤ/J M')³` and the polymer rate `κ' = κ_w + κ₀` (`r = e^{κ'}`), the polymer propagators `S(Z)`
of the top torus project to the odd smaller torus with
`|∑_{p Z = X} S(Z)(b, a)| ≤ C_w e^{-γ_w d(b, a)} e^{-κ_w d_M(X)}`, at the common constants with
`C^F = 2⁵ e^{26 κ'} C ℓ₁`, `γ^F = ϑ / ℓ₁`. -/
theorem norm_sum_fermionProjection_polymerKernel_blockedChamberDirac_le_top :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (J * N)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod (J * N)) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc M' : ℕ) [NeZero M'], sc * M' = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ J * N → 4 * (L * ℓ₁) < sc →
      ∀ κw κ₀ : ℝ, 0 ≤ κw → Polymer.decay₀ ≤ κ₀ →
      (2 : ℝ) ^ 5 * CC * (C * ℓ₁) * Real.exp (κw + κ₀) ^ 27 ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (J * N)) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod (J * M')) → (Fin 3 → ZMod (J * N)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc (J * M') (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc (J * M') (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc (J * M') (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ CP γP M : ℝ, 0 ≤ γP → 6 ≤ topRate (ϑ / ℓ₁) γP * N →
      ∀ (X : Finset (Fin 3 → ZMod M')) (b' a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      ‖∑ Z with Z.image (OddCover.siteProj J M') = X, OddCover.fermionProjection J N
          (polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod (J * M'))) ↦
              cubeNeighbours (ω.2 0) ∪ walkSupport cubeNeighbours ω.2)
            (1 : Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
              (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ)
            (fun k ↦ cutoffMatrix sc k * blockedLocalInverse γ w ρ
              L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ
                φ₁' φL c * cutoffMatrix sc k)
            (fun k ↦ ⁅cutoffMatrix (s := s) (N := J * N) sc k,
              blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ *
              blockedLocalInverse γ w ρ L ℓ₁
                (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c *
                cutoffMatrix sc k) Z) b' a‖ ≤
        topConst (2 ^ 5 * Real.exp (κw + κ₀) ^ 26 * (C * ℓ₁)) CP (topRate (ϑ / ℓ₁) γP) M *
          Real.exp (-topRate (ϑ / ℓ₁) γP * indexDist b' a) *
          Real.exp (-κw * Polymer.size M' X) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    isPrimitiveKernel_polymerKernel_blockedChamberDirac (n := 2) γ w ρ (by norm_num)
      hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ J N _ _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc M' _ hNM hdvd hodd hN3 hsc κw κ₀ hκw hκ₀ hM'
      u φ₁'
    φL g δ hδ hu hφ₁ hφL hsmall CP γP M hγP hgap X b' a ↦ ?_⟩
  classical
  obtain ⟨hNK, hsc0, hR, hX', hr⟩ := polymerSetup J N L hNM hsc hκw hκ₀
  have hK : 2 ≤ J * M' := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  have hS := h (J * N) p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
    sc (J * M') hNK hdvd hodd hN3 hsc (Fin 3 → ZMod (J * M')) cubeNeighbours 27 hX'
    (Real.exp (κw + κ₀)) hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hrange := fun d e (hde : blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
      (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c d e ≠ 0) ↦
    torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ _ u (ℓ := L * ℓ₁)
      (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))) hβ hnest Γ φ₁' φL c hde
  refine norm_sum_univ_fermionProjection_le_top J N _ (fun Z d e hde ↦ ?_) (by positivity) CP γP
    M (le_min (by positivity) (by linarith)) hgap hκw hκ₀
    (fun Z hZ ↦ (hS Z).mono (polymerWeight_le hZ hκw hκ₀ (mul_nonneg hC (Nat.cast_nonneg ℓ₁)))
      (by positivity) le_rfl)
    (fun b ↦ (exists_cosCubePartition_ne_zero hNK hsc0 hK (OddCover.chamberLift J N b).1.1).choose)
    (fun Z b t hbt ↦ ?_) X b' a
  · obtain ⟨⟨k, hkZ, -⟩, -⟩ :=
      exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero _ Z hde
    exact (SimpleGraph.connected_iff _).2 ⟨preconnected_of_polymerKernel_apply_ne_zero hNK hsc0
      hrange (by omega) Z hde, ⟨⟨k, hkZ (self_mem_cubeNeighbours k)⟩⟩⟩
  · obtain ⟨⟨k, hkZ, hk⟩, -⟩ :=
      exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero _ Z hbt
    exact hkZ (mem_cubeNeighbours_of_cosCubePartition_ne_zero_of_ne_zero hNK hsc0 hk
      (exists_cosCubePartition_ne_zero hNK hsc0 hK (OddCover.chamberLift J N b).1.1).choose_spec)

/-- **The symmetrized polymer propagators in the top system** ([CV1, §4.3] and [CV1, Proposition
4.2] for FBM1's `S^{sy}(Z)`): at `X'_k = □_k^{~1}` on `(ℤ/J M')³` and `κ' = κ_w + κ₀`, the
symmetrized propagators project with `|∑_{p Z = X} S^{sy}(Z)(b, a)| ≤ C_w e^{-γ_w d(b, a)}
e^{-κ_w d_M(X)}` at the common constants, `C^F = 2⁵ e^{26 κ'} C ℓ₁`, `γ^F = ϑ / ℓ₁`. -/
theorem norm_sum_fermionProjection_polymerKernelSym_blockedChamberDirac_le_top :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod (J * N)) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin 3 → ZMod (J * N)) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc M' : ℕ) [NeZero M'], sc * M' = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ J * N → 4 * (L * ℓ₁) < sc →
      ∀ κw κ₀ : ℝ, 0 ≤ κw → Polymer.decay₀ ≤ κ₀ →
      (2 : ℝ) ^ 5 * CC * (C * ℓ₁) * Real.exp (κw + κ₀) ^ 27 ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (J * N)) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod (J * M')) → (Fin 3 → ZMod (J * N)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc (J * M') (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc (J * M') (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc (J * M') (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ φ₁' φL c
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod (J * M'))) ↦
        cubeNeighbours (ω.2 0) ∪ walkSupport cubeNeighbours ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := J * N) sc k, F⁆ * G k * cutoffMatrix sc k) Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := J * N) sc k⁆) Z)
      ∀ CP γP M : ℝ, 0 ≤ γP → 6 ≤ topRate (ϑ / ℓ₁) γP * N →
      ∀ (X : Finset (Fin 3 → ZMod M')) (b' a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      ‖∑ Z with Z.image (OddCover.siteProj J M') = X, OddCover.fermionProjection J N (Ssy Z) b' a‖ ≤
        topConst (2 ^ 5 * Real.exp (κw + κ₀) ^ 26 * (C * ℓ₁)) CP (topRate (ϑ / ℓ₁) γP) M *
          Real.exp (-topRate (ϑ / ℓ₁) γP * indexDist b' a) *
          Real.exp (-κw * Polymer.size M' X) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    isPrimitiveKernel_polymerKernelSym_blockedChamberDirac (n := 2) γ w ρ (by norm_num)
      hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ J N _ _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc M' _ hNM hdvd hodd hN3 hsc κw κ₀ hκw hκ₀ hM'
      u φ₁'
    φL g δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  intro F G supp Ssy CP γP M hγP hgap X b' a
  classical
  obtain ⟨hNK, hsc0, hR, hX', hr⟩ := polymerSetup J N L hNM hsc hκw hκ₀
  have hK : 2 ≤ J * M' := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  have hS := (h (J * N) p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
    sc (J * M') hNK hdvd hodd hN3 hsc (Fin 3 → ZMod (J * M')) cubeNeighbours 27 hX'
    (Real.exp (κw + κ₀)) hr hM' u φ₁' φL g δ hδ hu hφ₁ hφL hsmall).1
  have hrange := fun d e (hde : F d e ≠ 0) ↦
    torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ _ u (ℓ := L * ℓ₁)
      (Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))) hβ hnest Γ φ₁' φL c hde
  -- a nonzero entry of `S^{sy}(Z)` is a nonzero entry of the right or the left propagator
  have hor : ∀ Z d e, Ssy Z d e ≠ 0 →
      polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ ⁅cutoffMatrix (s := s) (N := J * N) sc k, F⁆ * G k * cutoffMatrix sc k) Z d e ≠ 0 ∨
      polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
        (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := J * N) sc k⁆) Z d e ≠
          0 :=
    fun Z d e hde ↦ by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hde (by simp only [Ssy, Matrix.smul_apply, Matrix.add_apply, hc.1, hc.2, add_zero,
        smul_zero])
  refine norm_sum_univ_fermionProjection_le_top J N _ (fun Z d e hde ↦ ?_) (by positivity) CP γP
    M (le_min (by positivity) (by linarith)) hgap hκw hκ₀
    (fun Z hZ ↦ (hS Z).mono (polymerWeight_le hZ hκw hκ₀ (mul_nonneg hC (Nat.cast_nonneg ℓ₁)))
      (by positivity) le_rfl)
    (fun b ↦ (exists_cosCubePartition_ne_zero hNK hsc0 hK (OddCover.chamberLift J N b).1.1).choose)
    (fun Z b t hbt ↦ ?_) X b' a
  · rcases hor Z d e hde with h1 | h1
    · obtain ⟨⟨k, hkZ, -⟩, -⟩ :=
        exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero _ Z h1
      exact (SimpleGraph.connected_iff _).2 ⟨preconnected_of_polymerKernel_apply_ne_zero hNK
        hsc0 hrange (by omega) Z h1, ⟨⟨k, hkZ (self_mem_cubeNeighbours k)⟩⟩⟩
    · obtain ⟨⟨k, hkZ, -⟩, -⟩ :=
        exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero _ Z h1
      exact (SimpleGraph.connected_iff _).2 ⟨preconnected_of_polymerKernelLeft_apply_ne_zero hNK
        hsc0 hrange (by omega) Z h1, ⟨⟨k, hkZ (self_mem_cubeNeighbours k)⟩⟩⟩
  · have hq := (exists_cosCubePartition_ne_zero hNK hsc0 hK (OddCover.chamberLift J N b).1.1)
    rcases hor Z _ t hbt with h1 | h1
    · obtain ⟨⟨k, hkZ, hk⟩, -⟩ :=
        exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero _ Z h1
      exact hkZ (mem_cubeNeighbours_of_cosCubePartition_ne_zero_of_ne_zero hNK hsc0 hk
        hq.choose_spec)
    · obtain ⟨⟨k, hkZ, hk⟩, -⟩ :=
        exists_cosCubePartition_ne_zero_of_polymerKernelLeft_apply_ne_zero _ Z h1
      exact hkZ (mem_cubeNeighbours_of_cosCubePartition_ne_zero_of_ne_zero hNK hsc0 hk
        hq.choose_spec)

end BlockedPolymer

/-! ### The level-zero polymer family -/

section LevelZeroPolymer

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **The level-zero polymer propagators in the top system** ([CV1, §4.3] and [CV1, Proposition
4.2] for FBM1's `S_{0,y}(Z, A)`): at `X'_k = □_k^{~1}` on `(ℤ/J M')³` and `κ' = κ_w + κ₀`, they
project with `|∑_{p Z = X} S_{0,y}(Z)(b, a)| ≤ C_w e^{-γ_w d(b, a)} e^{-κ_w d_M(X)}` at the common
constants, `C^F = 2⁵ e^{26 κ'} G₀ (1 + |y|)⁻¹`, `γ^F = α`, uniform in `γ₅`. -/
theorem norm_sum_fermionProjection_levelZeroPolymerKernel_le_top (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (J N : ℕ) [NeZero J] [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (J * N))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin 3 → ZMod (J * N)) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc M' : ℕ) [NeZero M'], sc * M' = N → ℓ ∣ sc → Odd (sc / ℓ) →
      3 * sc + ℓ ≤ J * N → 4 * ℓ < sc →
      ∀ κw κ₀ : ℝ, 0 ≤ κw → Polymer.decay₀ ≤ κ₀ →
      (2 : ℝ) ^ 5 * Real.exp (κw + κ₀) ^ 27 * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (J * N)) (Fin 3) 1 → ℂ)
        (φL : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3) → ℂˣ)
        (g : (Fin 3 → ZMod (J * M')) → (Fin 3 → ZMod (J * N)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc (J * M') (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc (J * M') (cubeNeighbours k) →
          v'.1 ∈ cubeSites sc (J * M') (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last 3)‖ ≤ c) →
      (∀ v v' : (Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ (y : ℝ) (CP γP M : ℝ), 0 ≤ γP → 6 ≤ topRate α γP * N →
      ∀ (X : Finset (Fin 3 → ZMod M')) (b' a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s),
      ‖∑ Z with Z.image (OddCover.siteProj J M') = X, OddCover.fermionProjection J N
          (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL
            cubeNeighbours Z y) b' a‖ ≤
        topConst (2 ^ 5 * Real.exp (κw + κ₀) ^ 26 * (G₀ * (1 + |y|)⁻¹)) CP (topRate α γP) M *
          Real.exp (-topRate α γP * indexDist b' a) * Real.exp (-κw * Polymer.size M' X) := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, h⟩ := isPrimitiveKernel_levelZeroPolymerKernel (n := 2)
    γ w ρ (by norm_num) hγ hγγ hρ hw0 ℓ hbL hc
  refine ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ J N _ _ p hp β hβ m hm sc M' _
    hNM hdvd hodd hN3 hsc κw κ₀ hκw hκ₀ hM u φL g δ hδ hu hφL hcu hcφ hsmall y CP γP M hγP hgap X b'
    a ↦ ?_⟩
  classical
  obtain ⟨hNK, hsc0, hR, hX', hr⟩ := polymerSetup J N 1 (ℓ₁ := ℓ) hNM (by simpa using hsc) hκw hκ₀
  have hK : 2 ≤ J * M' := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hS := h Γ hΓ hΓΓ hanti (J * N) p hp β hβ m hm sc (J * M') hNK hdvd hodd hN3 hsc
    (Fin 3 → ZMod (J * M')) cubeNeighbours 27 hX' (Real.exp (κw + κ₀)) hr hM u φL g δ hδ hu hφL hcu
    hcφ hsmall y
  have hrange := fun d e (hde : levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
      (blockMeanUnits (fun v ↦ β v.1) φL) bL y d e ≠ 0) ↦
    torusSupDist_le_of_levelZeroDiracAt_ne_zero hp γ w ρ _ u Γ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) (fun x ↦ hβ.exists_photonCube
        (NeZero.pos ℓ) hp x) φL bL y hde
  have hy : 0 ≤ G₀ * (1 + |y|)⁻¹ := by positivity
  refine norm_sum_univ_fermionProjection_le_top J N _ (fun Z d e hde ↦ ?_) (by positivity) CP γP
    M (le_min hα.le (by linarith)) hgap hκw hκ₀
    (fun Z hZ ↦ (hS Z).mono ((le_of_eq (by ring)).trans (polymerWeight_le hZ hκw hκ₀ hy))
      (by positivity) le_rfl)
    (fun b ↦ (exists_cosCubePartition_ne_zero hNK hsc0 hK (OddCover.chamberLift J N b).1.1).choose)
    (fun Z b t hbt ↦ ?_) X b' a
  · obtain ⟨⟨k, hkZ, -⟩, -⟩ := exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (sc := sc) (G := fun k ↦ chartInverse
        (cornerChart (s := s) (N := J * N) ℓ (3 * (sc / ℓ) / 2) sc k)
        (levelZeroLocalOperator γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL (3 * (sc / ℓ) / 2) sc u φL
          y k))
      (A := levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ (blockMeanUnits (fun v ↦ β v.1) φL)
        bL y) cubeNeighbours Z hde
    exact (SimpleGraph.connected_iff _).2 ⟨preconnected_of_polymerKernel_apply_ne_zero hNK hsc0
      (G := fun k ↦ chartInverse
        (cornerChart (s := s) (N := J * N) ℓ (3 * (sc / ℓ) / 2) sc k)
        (levelZeroLocalOperator γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL (3 * (sc / ℓ) / 2) sc u φL
          y k)) hrange
      (by omega) Z hde,
      ⟨⟨k, hkZ (self_mem_cubeNeighbours k)⟩⟩⟩
  · obtain ⟨⟨k, hkZ, hk⟩, -⟩ := exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (sc := sc) (G := fun k ↦ chartInverse
        (cornerChart (s := s) (N := J * N) ℓ (3 * (sc / ℓ) / 2) sc k)
        (levelZeroLocalOperator γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL (3 * (sc / ℓ) / 2) sc u φL
          y k))
      (A := levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ (blockMeanUnits (fun v ↦ β v.1) φL)
        bL y) cubeNeighbours Z hbt
    exact hkZ (mem_cubeNeighbours_of_cosCubePartition_ne_zero_of_ne_zero hNK hsc0 hk
      (exists_cosCubePartition_ne_zero hNK hsc0 hK (OddCover.chamberLift J N b).1.1).choose_spec)

end LevelZeroPolymer

/-! ### The coarse families -/

section Coarse

variable (J N : ℕ) [NeZero J] [NeZero N]

/-- **The unit-spinor families of the top system project at the common constants** ([CV1, §4.3]):
a unit-spinor kernel of the top torus with constants `(C^F, γ^F)` projects to every odd smaller
torus with `(C_w, γ_w)`. -/
theorem IsPrimitiveKernel.spinorProjection_top {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix ((Fin 3 → ZMod (J * N)) × s) ((Fin 3 → ZMod (J * N)) × s) ℂ} {CF γF : ℝ}
    (hA : IsPrimitiveKernel A CF γF) (hCF : 0 ≤ CF) (CP γP M : ℝ)
    (hγ : 0 ≤ topRate γF γP) (hgap : 6 ≤ topRate γF γP * N) :
    IsPrimitiveKernel (OddCover.spinorProjection J N A) (topConst CF CP (topRate γF γP) M)
      (topRate γF γP) := by
  have h0 : 0 ≤ topConst₁ CF CP (topRate γF γP) M := hCF.trans (le_topConst₁_left _ _ _ _)
  have h64 := topConst₁_le_topConst (CP := CP) (γw := topRate γF γP) (M := M) hCF
  exact ((hA.mono (le_topConst₁_left _ _ _ _) h0 (topRate_le_left _ _)).spinorProjection J N
    h0 hγ hgap).mono h64 (by linarith) le_rfl

/-- **Projected unit-spinor polymer sums over all polymers** ([CV1, Proposition 4.2] at
[CV1, eq:rgcov-top-constants]): for a unit-spinor polymer family vanishing off the wall-connected
polymers, primitive with `C^F e^{-(κ_w + κ₀) d_M(X')}` and rate `γ^F`, whose row at the lift of
`b` vanishes unless `X'` contains the cube `q b`, `|∑_{p X' = X} A(X')(b, a)| ≤
C_w e^{-γ_w d(b, a)} e^{-κ_w d_M(X)}`. -/
theorem norm_sum_univ_spinorProjection_le_top {M' : ℕ} [NeZero M'] {s : Type*} [Fintype s]
    [DecidableEq s]
    (A : Finset (Fin 3 → ZMod (J * M')) →
      Matrix ((Fin 3 → ZMod (J * N)) × s) ((Fin 3 → ZMod (J * N)) × s) ℂ)
    (hconn : ∀ X' a e, A X' a e ≠ 0 → ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
      (X' : Set (Fin 3 → ZMod (J * M')))).Connected)
    {CF γF κw κ₀ : ℝ} (hCF : 0 ≤ CF) (CP γP M : ℝ) (hγ : 0 ≤ topRate γF γP)
    (hgap : 6 ≤ topRate γF γP * N) (hκw : 0 ≤ κw) (hκ₀ : Polymer.decay₀ ≤ κ₀)
    (hA : ∀ X' : Finset (Fin 3 → ZMod (J * M')),
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
        (X' : Set (Fin 3 → ZMod (J * M')))).Connected →
      IsPrimitiveKernel (A X') (CF * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X')) γF)
    (q : (Fin 3 → ZMod N) × s → Fin 3 → ZMod (J * M'))
    (hsupp : ∀ X' b t, A X' (OddCover.spinorLift J N b) t ≠ 0 → q b ∈ X')
    (X : Finset (Fin 3 → ZMod M')) (b a : (Fin 3 → ZMod N) × s) :
    ‖∑ X' with X'.image (OddCover.siteProj J M') = X,
        OddCover.spinorProjection J N (A X') b a‖ ≤
      topConst CF CP (topRate γF γP) M * Real.exp (-topRate γF γP * indexDist b a) *
        Real.exp (-κw * Polymer.size M' X) := by
  classical
  set 𝒮 := ({X' | ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
    (X' : Set (Fin 3 → ZMod (J * M')))).Connected} : Finset (Finset (Fin 3 → ZMod (J * M'))))
  have h0 : ∀ X' ∉ 𝒮, A X' = 0 := fun X' hX' ↦ by
    ext a e
    by_contra h
    exact hX' (by simpa [𝒮] using hconn X' a e h)
  have hsum : ∑ X' with X'.image (OddCover.siteProj J M') = X,
      OddCover.spinorProjection J N (A X') b a =
      ∑ X' ∈ 𝒮 with X'.image (OddCover.siteProj J M') = X,
        OddCover.spinorProjection J N (A X') b a := by
    refine (sum_subset (fun X' hX' ↦ ?_) fun X' hU hX' ↦ ?_).symm
    · rw [mem_filter] at hX' ⊢
      exact ⟨mem_univ _, hX'.2⟩
    · have hS : X' ∉ 𝒮 := fun h ↦ hX' (mem_filter.2 ⟨h, (mem_filter.1 hU).2⟩)
      rw [h0 X' hS, OddCover.spinorProjection, Matrix.periodize_zero, Matrix.zero_apply]
  rw [hsum]
  set C₁ := topConst₁ CF CP (topRate γF γP) M
  have hC₁ : 0 ≤ C₁ := hCF.trans (le_topConst₁_left _ _ _ _)
  have h := OddCover.norm_sum_spinorProjection_le J N A 𝒮 (fun X' hX' ↦ by simpa [𝒮] using hX')
    hC₁ hγ hgap hκw hκ₀ (fun X' hX' ↦ (hA X' (by simpa [𝒮] using hX')).mono
      (mul_le_mul_of_nonneg_right (le_topConst₁_left _ _ _ _) (Real.exp_pos _).le)
      (mul_nonneg hC₁ (Real.exp_pos _).le) (topRate_le_left _ _)) q
    (fun X' _ ↦ hsupp X') X b a
  refine h.trans (le_of_eq ?_)
  rw [topConst]

end Coarse

section CoarseTorus

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
  (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ)

include hγ hγγ hw hρ hw0 hb hκ

/-- **The coarse families in the top system** ([CV1, §4.3] for FBM1 Proposition 4.3): on the
native torus blocks of the top torus, with unit lattice `(ℤ/J N)³`, the weakened coarse
covariance `Γ(s)` and the coarse polymers `M(Z)` of `isPrimitiveKernel_coarseCovariance_torus`
project to the unit lattice `(ℤ/N)³` (`OddCover.spinorProjection`) as primitive kernels with the
common constants, `γ^F = ϑ` and `C^F` the constants of that instance. -/
theorem isPrimitiveKernel_spinorProjection_coarseCovariance_torus_top :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B Bc : Type*} [DecidableEq B] [DecidableEq Bc] (J N : ℕ) [NeZero J] [NeZero N]
      (ℓ₁ : ℕ) [NeZero ℓ₁]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (ℓ₁ * (J * N)))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin 3 → ZMod (ℓ₁ * (J * N))) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (φ₁ : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusBlockIndex ℓ₁ (J * N) v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = ℓ₁ * (J * N) → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ ℓ₁ * (J * N) → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin 3 → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ 5 * CC * (C * ℓ₁) * r ^ Kc ≤ sc →
      ∀ (u : CubicalCell (Fin 3 → ZMod (ℓ₁ * (J * N))) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod K) → (Fin 3 → ZMod (ℓ₁ * (J * N))) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin 3 → ZMod (J * N)) → Circle,
        ∀ v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3), v.1 ∈ cubeSites sc K
            (cubeNeighbours k) →
          ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 * c₁ (torusBlockIndex ℓ₁ (J * N) v.1) : Circle)‖ ≤
            ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
      ∀ (π : (Fin 3 → ZMod (J * N)) → Bc) (ψ : (Fin 3 → ZMod (J * N)) → Circle) (R : ℝ),
      (∀ z z', π z = π z' → torusDist z z' ≤ R) →
      ∀ (Su : Matrix ((Fin 3 → ZMod (J * N)) × s) ((Fin 3 → ZMod (J * N)) × s) ℂ)
        (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      let F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
        (blockMean (fun v ↦ torusBlockIndex ℓ₁ (J * N) v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c
      let G := fun k ↦ blockedLocalInverse γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc k u Γ
          φ₁' φL c
      let supp := fun ω : (j : ℕ) × (Fin (j + 1) → (Fin 3 → ZMod K)) ↦
        X' (ω.2 0) ∪ walkSupport X' ω.2
      let Ssy := fun Z ↦ (1 / 2 : ℂ) •
        (polymerKernel supp 1 (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ ⁅cutoffMatrix (s := s) (N := ℓ₁ * (J * N)) sc k, F⁆ * G k * cutoffMatrix sc k)
            Z +
        polymerKernelLeft supp (fun k ↦ cutoffMatrix sc k * G k * cutoffMatrix sc k)
          (fun k ↦ cutoffMatrix sc k * G k * ⁅F, cutoffMatrix (s := s) (N := ℓ₁ * (J * N)) sc k⁆) Z)
      let Q := blockAverage (s := s)
        (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦
          torusBlockIndex ℓ₁ (J * N) v.1) φ₁'
      let Q' := blockLift (s := s)
        (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦
          torusBlockIndex ℓ₁ (J * N) v.1) φ₁'
      let 𝓑 := coarsePenaltyInverse Su (blockMean (s := s) π ψ) b' c' 0
      ∀ CP γP M : ℝ, 0 ≤ γP → 6 ≤ topRate ϑ γP * N →
      IsPrimitiveKernel (OddCover.spinorProjection J N
          (𝓑 + 𝓑 * Q * weakenedSum Ssy t * (((a * b' ^ 2 : ℝ) : ℂ) • Q') * 𝓑))
          (topConst (2 / b' * Real.exp (ϑ * R) + 4 * |a| * (2 ^ 5 * r ^ Kc * (C * ℓ₁)) *
            Real.exp (ϑ / ℓ₁ * (3 * ((ℓ₁ : ℝ) - 1))) * Real.exp (ϑ * (R + R))) CP
            (topRate ϑ γP) M) (topRate ϑ γP) ∧
        ∀ Z, IsPrimitiveKernel (OddCover.spinorProjection J N
          (((b' ^ 2 : ℝ) : ℂ) • (Q * Ssy Z * Q')))
          (topConst (b' ^ 2 * (2 ^ 5 * r ^ Kc * (C * ℓ₁) / r ^ #Z) *
            Real.exp (ϑ / ℓ₁ * (3 * ((ℓ₁ : ℝ) - 1)))) CP (topRate ϑ γP) M) (topRate ϑ γP) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, h⟩ :=
    isPrimitiveKernel_coarseCovariance_torus (n := 2) γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hb
      hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B Bc} _ _ J N _ _ ℓ₁ _ p hp β hβt φ₁ hL₁ Γ hΓ
    hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φ₁'
      φL g δ hδ
    hu hφ₁ hφL hsmall t ht π ψ R hπ Su a b' c' hb' hc' ↦ ?_⟩
  intro F G supp Ssy Q Q' 𝓑 CP γP M hγP hgap
  obtain ⟨h1, h2⟩ := h (J * N) ℓ₁ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
    sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM u φ₁' φL g δ hδ hu hφ₁ hφL hsmall t ht π ψ R hπ
      Su a b'
    c' hb' hc'
  have hr0 : 0 ≤ r := by linarith
  have hℓ : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have h3 : ((2 : ℕ) + 1 : ℝ) = 3 := by norm_num
  have hrate : 0 ≤ topRate ϑ γP := le_min hϑ.le (by linarith)
  refine ⟨?_, fun Z ↦ ?_⟩
  · rw [h3] at h1
    exact h1.spinorProjection_top J N (by positivity) CP γP M hrate hgap
  · have h2Z := h2 Z
    rw [h3] at h2Z
    exact h2Z.spinorProjection_top J N (by positivity) CP γP M hrate hgap

end CoarseTorus

/-! ### The coarse polymers at a complex connection -/

section CoarsePolymer

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
  (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ)

include hγ hγγ hw hρ hw0 hb hκ

/-- **The coarse polymers `M(X)` in the top system, polymer-sum form** ([CV1, §4.3] and
[CV1, Proposition 4.2] for FBM1's `M(X) = a b'² 𝒬 S^{sy}(X) 𝒬♯` at a complex connection): on the
native torus blocks of the top torus (unit lattice `(ℤ/J N)³`, `M`-cubes of side `M_c` unit blocks
on the corner torus `(ℤ/J M')³`, `X'_k = □_k^{~1}`, polymer rate `κ' = κ_w + κ₀`, `r = e^{κ'}`),
in the setting of `exists_weakenedFamiliesC_spec`, the unit-spinor projections of the local Dirac
primitives obey `|∑_{p Z = X} M(Z)(y, y')| ≤ C_w e^{-γ_w d(y, y')} e^{-κ_w d_M(X)}` at the common
constants, `C^F = |a| b'² c₀ c₁ 2⁶ e^{26 κ'} C ℓ₁ e^{3 ϑ (ℓ₁ - 1)/ℓ₁}`, `γ^F = ϑ`. The rows and
columns of `M(Z)` lie over `Z` (`Polymer.cube_mem_of_weakenedDiracPrimitive_apply_ne_zero`) and
nonzero `M(Z)` have face-connected `Z` (`connected_of_weakenedDiracPrimitive_apply_ne_zero`). -/
theorem norm_sum_spinorProjection_weakenedDiracPrimitive_le_top :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B Bc : Type*} [DecidableEq B] [DecidableEq Bc] (J N : ℕ) [NeZero J] [NeZero N]
      (ℓ₁ : ℕ) [NeZero ℓ₁] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (ℓ₁ * (J * N)))),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (β : (Fin 3 → ZMod (ℓ₁ * (J * N))) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (φ₁ : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s)
          (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ torusBlockIndex ℓ₁ (J * N) v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (a b' c' : ℝ), 0 < b' → 0 ≤ c' →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ^ 2 ≤ b / ℓ₁ * (blockPenaltyCoeffs a b' c' 0 x).re) →
      (∀ σ, 0 ≤ (blockPenaltyCoeffs a b' c' 0 (σ, false)).re) →
      (∀ σ, κ / ℓ₁ ≤ (blockPenaltyCoeffs a b' c' 0 (σ, true)).re) →
      ‖((a * b' : ℝ) : ℂ)‖ ^ 2 ≤ b / ℓ₁ * (a * b') → 0 ≤ a * b' → κ / ℓ₁ ≤ a * b' →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (Mc M' : ℕ) [NeZero M'], Mc * M' = N → L * ℓ₁ ∣ Mc * ℓ₁ →
      Odd (Mc * ℓ₁ / (L * ℓ₁)) → 3 * (Mc * ℓ₁) + L * ℓ₁ ≤ ℓ₁ * (J * N) →
      4 * (L * ℓ₁) < Mc * ℓ₁ → ∀ κw κ₀ : ℝ, 0 ≤ κw → Polymer.decay₀ ≤ κ₀ →
      ∀ (u : CubicalCell (Fin 3 → ZMod (ℓ₁ * (J * N))) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) → Circle)
        (g : (Fin 3 → ZMod (J * M')) → (Fin 3 → ZMod (ℓ₁ * (J * N))) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites (Mc * ℓ₁) (J * M') (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : (Fin 3 → ZMod (J * N)) → Circle, ∀ v : (Fin 3 → ZMod (ℓ₁ * (J * N))) ×
        SignedPerm (Fin 3),
        v.1 ∈ cubeSites (Mc * ℓ₁) (J * M') (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (torusBlockIndex ℓ₁ (J * N)
          v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3),
        v.1 ∈ cubeSites (Mc * ℓ₁) (J * M') (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (π : (Fin 3 → ZMod (J * N)) → Bc) (ψL : (Fin 3 → ZMod (J * N)) → ℂˣ),
      let P := blockMeanUnits (s := s) π ψL
      ∀ (z : CubicalCell (Fin 3 → ZMod (ℓ₁ * (J * N))) (Fin 3) 1 → ℂ)
        (ψ : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) → ℂˣ) (e ε₁ h v₁ v₂ : ℝ),
      0 ≤ ε₁ → 0 ≤ h → (∀ l, ‖z l - u l‖ ≤ ε₁ ∧ ‖(z l)⁻¹ - ((u l : ℂ))⁻¹‖ ≤ ε₁) →
      (∀ (r : SignedPerm (Fin 3)) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last 3) σ τ‖ ≤ h) →
      Real.exp (ϑ / ℓ₁) * (ε₁ * h) ≤ v₁ →
      (∀ a, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (penaltyPiece (1 ⊗ₖ Γ)
            (blockLiftUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦
              torusBlockIndex ℓ₁ (J * N) v.1)
              ψ * blockAverageUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) ×
                SignedPerm (Fin 3) ↦ torusBlockIndex ℓ₁ (J * N) v.1) ψ)
            (blockLiftUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦
              torusBlockIndex ℓ₁ (J * N) v.1)
              ψ * P * blockAverageUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) ×
                SignedPerm (Fin 3) ↦ torusBlockIndex ℓ₁ (J * N) v.1) ψ) a -
            penaltyPiece (1 ⊗ₖ Γ) (blockMean (fun v ↦ torusBlockIndex ℓ₁ (J * N) v.1) φ₁')
              (blockMean (fun v ↦ β v.1) φL) a) : ℝ) ≤ v₂) →
      (∀ x, ‖blockPenaltyCoeffs a b' c' 0 x‖ ≤ e) → ‖((a * b' : ℝ) : ℂ)‖ ≤ e →
      (∀ a x e', penaltyPiece (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex ℓ₁ (J * N) v.1)
            ψ * blockAverageUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) ×
              SignedPerm (Fin 3) ↦ torusBlockIndex ℓ₁ (J * N) v.1) ψ)
          (blockLiftUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) × SignedPerm (Fin 3) ↦
            torusBlockIndex ℓ₁ (J * N) v.1)
            ψ * P * blockAverageUnits (fun v : (Fin 3 → ZMod (ℓ₁ * (J * N))) ×
              SignedPerm (Fin 3) ↦ torusBlockIndex ℓ₁ (J * N) v.1) ψ) a x e' ≠ 0 →
        ZMod.torusSupDist x.1.1 e'.1.1 ≤ L * ℓ₁) →
      2 * (v₁ + 4 * e * v₂) * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (2 + 3) * Real.exp (κw + κ₀) ^ 27 * (CC / ((Mc * ℓ₁ : ℕ) : ℝ) +
        (v₁ + 4 * e * v₂)) * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (c₀ c₁ : ℝ), 0 ≤ c₀ →
      0 ≤ c₁ → (∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) → (∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁) →
      ∀ (cL₀ cL₁ : ℝ), 0 ≤ cL₀ → 0 ≤ cL₁ →
      (∀ z, ‖(ψL z : ℂ)‖ ≤ cL₀) → (∀ z, ‖(((ψL z)⁻¹ : ℂˣ) : ℂ)‖ ≤ cL₁) →
      ∀ R : ℝ, (∀ z z', π z = π z' → torusDist z z' ≤ R) →
      ∀ CP γP M : ℝ, 0 ≤ γP → 6 ≤ topRate ϑ γP * N →
      ∀ (X : Finset (Fin 3 → ZMod M')) (y y' : (Fin 3 → ZMod N) × s),
      ‖∑ Z with Z.image (OddCover.siteProj J M') = X, OddCover.spinorProjection J N
          (weakenedDiracPrimitive γ w ρ p L ℓ₁ (torusBlockIndex ℓ₁ (J * N)) (m + ρ / 2 * ∑ i, w i)
            (Mc * ℓ₁) Γ cubeNeighbours π ψL a b' z ψ Z) y y'‖ ≤
        topConst (|a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (2 + 4) * Real.exp (κw + κ₀) ^ 26 * (C * ℓ₁))) *
            Real.exp (ϑ / ℓ₁ * ((2 + 1) * ((ℓ₁ : ℝ) - 1)))) CP (topRate ϑ γP) M *
          Real.exp (-topRate ϑ γP * indexDist y y') * Real.exp (-κw * Polymer.size M' X) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ := exists_weakenedFamiliesC_spec (n := 2) γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, ?_⟩
  intro B Bc _ _ J N _ _ ℓ₁ _ p hp β hβt φ₁ hL₁ Γ hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi
    hci m hm0 hm1 Mc M' _ hNM hdvd hodd hN3 hsc κw κ₀ hκw hκ₀ u φ₁' φL g δ hδ hu hφ₁ hφL hsmall π ψL
      P z ψ e
    ε₁ hop v₁ v₂ hε₁ hhop0 hzu hhop hv₁ hV₂ hey hei hPs hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁ cL₀ cL₁ hcL₀
      hcL₁ hψL₀ hψL₁ R hπ CP γP
    M hγP hgap X y y'
  classical
  have hNK : Mc * ℓ₁ * (J * M') = ℓ₁ * (J * N) := by rw [← hNM]; ring
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < Mc * ℓ₁ := by omega
  have hX' : ∀ k : Fin 3 → ZMod (J * M'), #(cubeNeighbours k) ≤ 27 := fun k ↦
    (card_cubeNeighbours_le k).trans (by simp)
  have hd₀ : 0 ≤ Polymer.decay₀ := mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hr : 1 ≤ Real.exp (κw + κ₀) := Real.one_le_exp (by linarith)
  have hD : ∀ x x' : Fin 3 → ZMod (ℓ₁ * (J * N)), (ℓ₁ : ℝ) *
      torusDist (torusBlockIndex ℓ₁ (J * N) x) (torusBlockIndex ℓ₁ (J * N) x') ≤
        torusDist x x' + (2 + 1) * ((ℓ₁ : ℝ) - 1) := fun x x' ↦ by
    have := LatticeGauge.Abelian.mul_torusDist_torusBlockIndex_le (n := ℓ₁) (N := J * N) x x'
    simp only [Fintype.card_fin, Nat.cast_ofNat] at this
    linarith
  have hs := hspec (B₁ := Fin 3 → ZMod (J * N)) (ℓ₁ * (J * N)) p hp ℓ₁ β hβt
    (torusBlockIndex ℓ₁ (J * N)) (isTorusBlocks_torusBlockIndex ℓ₁ (J * N)) φ₁ hL₁ Γ
    hΓ hΓΓ a b' c' hb' hc' hdy hfy hcy hdi hfi hci m hm0 hm1 (Mc * ℓ₁) (J * M') hNK hdvd hodd hN3
      hsc
    (Fin 3 → ZMod (J * M')) cubeNeighbours 27 hX' (Real.exp (κw + κ₀)) hr u φ₁' φL g δ hδ hu hφ₁
    hφL hsmall π ψL z ψ e ε₁ hop v₁ v₂ hε₁ hhop0 hzu hhop hv₁ hV₂ hey hei
    (fun a x e' h ↦ (hPs a x e' h).trans (le_of_eq (by norm_num))) hvG hrq c₀ c₁ hc₀ hc₁ hψ₀ hψ₁
    torusDist _ hD torusDist_triangle cL₀ cL₁ hcL₀ hcL₁ hψL₀ hψL₁ R hπ
  dsimp only at hs
  obtain ⟨-, -, hMk, -⟩ := hs
  have hK₀ : 0 ≤ |a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (2 + 4) * Real.exp (κw + κ₀) ^ 26 * (C * ℓ₁))) *
      Real.exp (ϑ / ℓ₁ * ((2 + 1) * ((ℓ₁ : ℝ) - 1))) := by positivity
  refine norm_sum_univ_spinorProjection_le_top J N _ (fun Z d e hde ↦ ?_) hK₀ CP γP M
    (le_min hϑ.le (by linarith)) hgap hκw hκ₀ (fun Z hZ ↦ ?_)
    (fun b ↦ cubeIndex Mc (J * M') (OddCover.spinorLift J N b).1) (fun Z b t hbt ↦ ?_) X y y'
  · exact connected_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁
      (torusBlockIndex ℓ₁ (J * N)) (m + ρ / 2 * ∑ i, w i) (Mc * ℓ₁) Γ π ψL a b' z ψ hNK
      hsc0
      (fun d e h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ _ hp hLℓ hPs h)
      (by omega) hde
  · refine (IsPrimitiveKernel.of_blockMajorant_le hϑ.le
      (fun i k ↦ indexDist_spinor_le_torusDist i k) (hMk Z)).mono ?_ (by positivity) le_rfl
    have hr0 : 0 < Real.exp (κw + κ₀) := Real.exp_pos _
    have hw := Polymer.inv_pow_card_le_exp_neg_size hZ hr
    rw [Real.log_exp] at hw
    have e27 : Real.exp (κw + κ₀) ^ 27 = Real.exp (κw + κ₀) ^ 26 * Real.exp (κw + κ₀) := by ring
    set A := |a| * b' ^ 2 * (c₀ * c₁ * (2 ^ (2 + 4) * Real.exp (κw + κ₀) ^ 26 * (C * ℓ₁))) *
      Real.exp (ϑ / ℓ₁ * ((2 + 1) * ((ℓ₁ : ℝ) - 1))) with hA
    calc _ = A * Real.exp (κw + κ₀) * (Real.exp (κw + κ₀) ^ #Z)⁻¹ := by rw [hA, e27]; ring
      _ ≤ A * Real.exp (κw + κ₀) * ((Real.exp (κw + κ₀))⁻¹ *
          Real.exp (-(κw + κ₀) * Polymer.size (J * M') Z)) :=
          mul_le_mul_of_nonneg_left hw (by positivity)
      _ = A * Real.exp (-(κw + κ₀) * Polymer.size (J * M') Z) := by field_simp
  · exact (Polymer.cube_mem_of_weakenedDiracPrimitive_apply_ne_zero γ w ρ p L ℓ₁
      (torusBlockIndex ℓ₁ (J * N))
      (m + ρ / 2 * ∑ i, w i) (Mc * ℓ₁) Γ π ψL a b' z ψ hNK hsc0
      (cubeIndex Mc (J * M')) (fun x ↦ cubeIndex_torusBlockIndex x) hbt).1

end CoarsePolymer

end AbelianGauge
