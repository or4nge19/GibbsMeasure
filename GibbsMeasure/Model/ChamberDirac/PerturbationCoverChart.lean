/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroCoverDeterminant
public import GibbsMeasure.Model.ChamberDirac.PerturbationTranspose
public import GibbsMeasure.Model.ChamberDirac.PerturbationFarProducts
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge

/-!
# The left and symmetrized polymer propagators along two charts and along the cover

QED3.tex 31a47c5, prop:rgcov-supported-rows l.13121–13124 ("`M_k(X̃, ·)`, `k ≥ 1`, and
`S_{k,y}(X̃, ·)` agree for connected `X̃ ⊆ Ỹ` and connections agreeing on bonds meeting `X̃`"), at
the polymer propagators of a perturbation (`Model/ChamberDirac/BlockedPerturbation`, FBM1 §3.3 and
§4.3) and of FBM1's penalized operator at a complex connection (`penalizedOperatorC`) with ANY
penalty coefficients. The comparison is termwise on the walks
(`Matrix.submatrix_polymerKernel_eq_of_stepEquiv`): no statement here has a summability, a
smallness or a majorant hypothesis.

* `submatrix_perturbedPolymerKernelLeft_eq_of_chart`,
  `submatrix_perturbedPolymerKernelSym_eq_of_chart`: under the hypotheses of
  `submatrix_perturbedPolymerKernel_eq_of_chart`, the LEFT and the SYMMETRIZED polymer propagators
  of two tori have equal restrictions (the right statement at the transposed data,
  `transpose_perturbedPolymerKernelLeft`).
* `submatrix_perturbedPolymerKernel_coverSpinor_eq_of_cubeChart`: the three propagators of a
  covering subpolymer `Z ⊆ X` of a covering polymer `X` of spread at most `K_i - 2` restrict equally
  to the covering spinors of `X`, for perturbations of sup range `L ℓ₁` and auxiliary operators
  agreeing along the charts of the corners of `Z` (the cubes of `Z` whose neighbours lie in `Z`).
* `submatrix_perturbedPolymerKernel_blockedChamberDiracC_eq_of_cover`: the same for the blocked
  operator at complex link fields and fine means agreeing along those charts, at every penalty
  coefficient function (`submatrix_blockedPropagatorC_eq_of_cover` is the right propagator at
  FBM1's coefficients and `Z = X`).
* `submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover`: the same at
  `penalizedOperatorC` with its local operators `chartPenalizedOperatorC`, at aligned coarse
  blocks.
* `perturbedPolymerKernelSym_penalizedOperatorC_gauge_apply_eq_of_cover`,
  `perturbedPolymerKernel_penalizedOperatorC_gauge_apply_eq_of_cover`: the same up to gauges (the
  antiperiodic sign gauges among them): at the gauge transforms by `h₁`, `h₂` of data agreeing
  along the charts, the entries at the covering spinors agree up to the diagonal phases
  `h̄₂ h₁`.

Nothing here is a claim about a mass gap.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3, §4.3, Proposition 4.1.
* CV1: *Cover agreement and common tuning*, Proposition 5.2 (eq:rgcov-local-polymer-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker

namespace AffineSignedPerm

/-! ### The left and symmetrized propagators along two charts -/

section Chart

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]

/-- **The left polymer propagators do not depend on the volume** ([CV1,
eq:rgcov-local-polymer-kernel] for `S'_L(Z)`): under the hypotheses of
`submatrix_perturbedPolymerKernel_eq_of_chart` (corner bijection, one residue mod `L ℓ₁`, chart
compatibility of the two injections, cutoff support, equal auxiliary operators at matched corners,
perturbations of sup range `L ℓ₁` agreeing along the charts), the restrictions of the LEFT polymer
propagators along `f₁`, `f₂` agree: the left propagator is the transpose of the right one at the
transposed data (`transpose_perturbedPolymerKernelLeft`), which satisfy the same hypotheses. -/
theorem submatrix_perturbedPolymerKernelLeft_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁]
    [NeZero N₂] [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁) (hNK₂ : sc * K₂ = N₂) (hs : 0 < sc)
    (hE₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (hE₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF₁ : ∀ x e, F₁ x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hF₂ : ∀ x e, F₂ x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂] {X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁}
    {X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂} {Z₁ : Finset κ₁} {Z₂ : Finset κ₂}
    (Φ : {k // X₁ k ⊆ Z₁} ≃ {k // X₂ k ⊆ Z₂}) {ψ : κ₁ → κ₂} (hψ : Set.InjOn ψ Z₁)
    (hZ : Z₁.image ψ = Z₂) (hX : ∀ k, X₂ (Φ k) = (X₁ k).image ψ)
    (hk : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ ν,
      sc * (k.1 ν).val % (L * ℓ₁) = sc * ((Φ k).1 ν).val % (L * ℓ₁))
    {U : Type*} [Finite U]
    {f₁ : U → ((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s}
    {f₂ : U → ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s}
    (hf₁ : Injective f₁) (hf₂ : Injective f₂)
    (hf : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ t x, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x ↔
        f₂ t = chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x))
    (hcut : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₁)
    (hR : ∀ k : {k // X₁ k ⊆ Z₁}, R₁ k.1 = R₂ (Φ k).1)
    (hF : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) y)) :
    (perturbedPolymerKernelLeft L ℓ₁ J sc R₁ F₁ X₁ Z₁).submatrix f₁ f₁ =
      (perturbedPolymerKernelLeft L ℓ₁ J sc R₂ F₂ X₂ Z₂).submatrix f₂ f₂ := by
  have ht := submatrix_perturbedPolymerKernel_eq_of_chart (R₁ := fun k ↦ (R₁ k)ᵀ)
    (R₂ := fun k ↦ (R₂ k)ᵀ) (F₁ := F₁ᵀ) (F₂ := F₂ᵀ) hNK₁ hNK₂ hs hE₁ hE₂ hwin
    (fun x e h ↦ by rw [ZMod.torusSupDist_comm]; exact hF₁ e x h)
    (fun x e h ↦ by rw [ZMod.torusSupDist_comm]; exact hF₂ e x h)
    Φ hψ hZ hX hk hf₁ hf₂ hf hcut (fun k ↦ by simp only [hR k])
    (fun k x y hx hy ↦ by simp only [transpose_apply]; exact hF k y x hy hx)
  have e₁ := transpose_perturbedPolymerKernelLeft L ℓ₁ J sc R₁ F₁ X₁ Z₁
  have e₂ := transpose_perturbedPolymerKernelLeft L ℓ₁ J sc R₂ F₂ X₂ Z₂
  rw [← transpose_transpose (perturbedPolymerKernelLeft L ℓ₁ J sc R₁ F₁ X₁ Z₁),
    ← transpose_transpose (perturbedPolymerKernelLeft L ℓ₁ J sc R₂ F₂ X₂ Z₂), e₁, e₂,
    ← transpose_submatrix, ← transpose_submatrix]
  exact congrArg transpose ht

/-- **The symmetrized polymer propagators do not depend on the volume** ([CV1,
eq:rgcov-local-polymer-kernel] for `S'^{sy}(Z) = (S'(Z) + S'_L(Z)) / 2`): under the hypotheses of
`submatrix_perturbedPolymerKernel_eq_of_chart`, the restrictions of the SYMMETRIZED polymer
propagators along `f₁`, `f₂` agree (the right and the left statements). -/
theorem submatrix_perturbedPolymerKernelSym_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁]
    [NeZero N₂] [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁) (hNK₂ : sc * K₂ = N₂) (hs : 0 < sc)
    (hE₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (hE₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF₁ : ∀ x e, F₁ x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hF₂ : ∀ x e, F₂ x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    {κ₁ κ₂ : Type*} [DecidableEq κ₁] [DecidableEq κ₂] {X₁ : (Fin (n + 1) → ZMod K₁) → Finset κ₁}
    {X₂ : (Fin (n + 1) → ZMod K₂) → Finset κ₂} {Z₁ : Finset κ₁} {Z₂ : Finset κ₂}
    (Φ : {k // X₁ k ⊆ Z₁} ≃ {k // X₂ k ⊆ Z₂}) {ψ : κ₁ → κ₂} (hψ : Set.InjOn ψ Z₁)
    (hZ : Z₁.image ψ = Z₂) (hX : ∀ k, X₂ (Φ k) = (X₁ k).image ψ)
    (hk : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ ν,
      sc * (k.1 ν).val % (L * ℓ₁) = sc * ((Φ k).1 ν).val % (L * ℓ₁))
    {U : Type*} [Finite U]
    {f₁ : U → ((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s}
    {f₂ : U → ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s}
    (hf₁ : Injective f₁) (hf₂ : Injective f₂)
    (hf : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ t x, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x ↔
        f₂ t = chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x))
    (hcut : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 → z ∈ Set.range f₁)
    (hR : ∀ k : {k // X₁ k ⊆ Z₁}, R₁ k.1 = R₂ (Φ k).1)
    (hF : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) y)) :
    (perturbedPolymerKernelSym L ℓ₁ J sc R₁ F₁ X₁ Z₁).submatrix f₁ f₁ =
      (perturbedPolymerKernelSym L ℓ₁ J sc R₂ F₂ X₂ Z₂).submatrix f₂ f₂ := by
  have hr := submatrix_perturbedPolymerKernel_eq_of_chart hNK₁ hNK₂ hs hE₁ hE₂ hwin hF₁ hF₂ Φ hψ
    hZ hX hk hf₁ hf₂ hf hcut hR hF
  have hl := submatrix_perturbedPolymerKernelLeft_eq_of_chart hNK₁ hNK₂ hs hE₁ hE₂ hwin hF₁ hF₂ Φ
    hψ hZ hX hk hf₁ hf₂ hf hcut hR hF
  simp only [perturbedPolymerKernelSym, submatrix_smul, submatrix_add, Pi.smul_apply,
    Pi.add_apply, hr, hl]

end Chart

/-! ### The propagators of a covering subpolymer on the covering spinors -/

section Cover

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
  [NeZero sc]

/-- **The polymer propagators of a covering subpolymer restrict equally to the covering spinors**
(QED3.tex 31a47c5 prop:rgcov-supported-rows l.13121–13124, for the propagators of a
perturbation): let `X ⊆ ℤ^(n+1)` be a covering polymer of cubes of side `sc`, of spread at most
`K_i - 2` on two tori of sides `sc K_i`, and `Z ⊆ X`; let `L ℓ₁ ∣ sc` with odd quotient,
`4 L ℓ₁ < sc`, `3 sc + L ℓ₁ ≤ sc K_i` and FBM1's window `J = ⌊3 (sc / (L ℓ₁)) / 2⌋`. If the
perturbations `F'_i` have sup range `L ℓ₁` and, at every corner of `Z` (a cube `c ∈ Z` whose
neighbours reduce into `pr₁ Z`), the auxiliary operators are equal and the entries of `F'₁`, `F'₂`
along the two charts of `c` agree, then the right, the left and the symmetrized polymer
propagators of `pr₁ Z`, `pr₂ Z` (walk supports `cubeNeighbours`) restrict equally to the covering
spinors of `X`. The corner bijection is that of `Z` (`coverCornerEquiv`), the cutoffs of its
corners live over `X` (`mem_range_coverSpinor_of_cosCubePartition_ne_zero`), and the chart
compatibility is `coverSpinor_eq_chartIndex_iff_of_mem`. No summability hypothesis. -/
theorem submatrix_perturbedPolymerKernel_coverSpinor_eq_of_cubeChart {K₁ K₂ : ℕ} [NeZero K₁]
    [NeZero K₂] (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁)
    (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂) {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hF₁ : ∀ x e, F₁ x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hF₂ : ∀ x e, F₂ x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hR : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      R₁ (ZMod.torusCast K₁ c) = R₂ (ZMod.torusCast K₂ c))
    (hF : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y)) :
    (perturbedPolymerKernel L ℓ₁ J sc R₁ F₁ cubeNeighbours
          (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernel L ℓ₁ J sc R₂ F₂ cubeNeighbours
          (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelLeft L ℓ₁ J sc R₁ F₁ cubeNeighbours
          (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelLeft L ℓ₁ J sc R₂ F₂ cubeNeighbours
          (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelSym L ℓ₁ J sc R₁ F₁ cubeNeighbours
          (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelSym L ℓ₁ J sc R₂ F₂ cubeNeighbours
          (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  subst hJw
  have hs : 0 < sc := NeZero.pos sc
  have hJ := chartBounds_three_mul_div_two hdvd hodd
  have hE₁ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have hwin := window_of_four_mul_lt hdvd hodd hsc
  have hZ₁ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K₁ :=
    fun c hc c' hc' ν ↦ hX₁ c (hZX hc) c' (hZX hc') ν
  have hZ₂ : ∀ c ∈ Z, ∀ c' ∈ Z, ∀ ν, |c ν - c' ν| + 2 ≤ K₂ :=
    fun c hc c' hc' ν ↦ hX₂ c (hZX hc) c' (hZX hc') ν
  have hk : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ Z.image (ZMod.torusCast K₁)},
      ∀ ν, sc * (k.1 ν).val % (L * ℓ₁) =
        sc * ((coverCornerEquiv hZ₁ hZ₂ k).1 ν).val % (L * ℓ₁) := fun k ν ↦ by
    rw [Nat.mod_eq_zero_of_dvd (hdvd.mul_right _), Nat.mod_eq_zero_of_dvd (hdvd.mul_right _)]
  have hf : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆ Z.image (ZMod.torusCast K₁)},
      ∀ (t : CoverSpinor X sc s) x,
      x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) →
      (coverSpinor sc K₁ t = chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2) sc k.1) x ↔
        coverSpinor sc K₂ t = chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁)
          (3 * (sc / (L * ℓ₁)) / 2) sc (coverCornerEquiv hZ₁ hZ₂ k).1) x) := fun k t x hx ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := coverSpinor_eq_chartIndex_iff_of_mem hs hdvd hJ.1 hJ.2 hX₁ hX₂ (hZX hm) t x
      (fun ν ↦ ((Finset.mem_filter.1 hx).2 ν).1)
    rw [hkk] at h
    exact h
  have hcut : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆
      Z.image (ZMod.torusCast K₁)}, ∀ z, cosCubePartition sc k.1 z.1.1 ≠ 0 →
      z ∈ Set.range (coverSpinor (X := X) (s := s) sc K₁) := fun k z hz ↦
    mem_range_coverSpinor_of_cosCubePartition_ne_zero hs hX₁
      (k.2.trans (Finset.image_subset_image hZX)) hz
  have hR' : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆
      Z.image (ZMod.torusCast K₁)}, R₁ k.1 = R₂ (coverCornerEquiv hZ₁ hZ₂ k).1 := fun k ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := hR _ hm (by rw [hkk]; exact k.2)
    rw [hkk] at h
    exact h
  have hF' : ∀ k : {k : Fin (n + 1) → ZMod K₁ // cubeNeighbours k ⊆
      Z.image (ZMod.torusCast K₁)}, ∀ x y,
      x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2) →
      F₁ (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc k.1) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc (coverCornerEquiv hZ₁ hZ₂ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁)
            (3 * (sc / (L * ℓ₁)) / 2) sc (coverCornerEquiv hZ₁ hZ₂ k).1) y) :=
    fun k x y hx hy ↦ by
    obtain ⟨hm, hkk⟩ := polymerLift_mem_of_subset k.2
    have h := hF _ hm (by rw [hkk]; exact k.2) x y hx hy
    rw [hkk] at h
    exact h
  exact ⟨submatrix_perturbedPolymerKernel_eq_of_chart rfl rfl hs hE₁ hE₂ hwin hF₁ hF₂
      (coverCornerEquiv hZ₁ hZ₂) (injOn_coverCubeMap hZ₂) (image_coverCubeMap hZ₁)
      (cubeNeighbours_coverCornerEquiv hZ₁ hZ₂) hk (coverSpinor_injective hs hX₁)
      (coverSpinor_injective hs hX₂) hf hcut hR' hF',
    submatrix_perturbedPolymerKernelLeft_eq_of_chart rfl rfl hs hE₁ hE₂ hwin hF₁ hF₂
      (coverCornerEquiv hZ₁ hZ₂) (injOn_coverCubeMap hZ₂) (image_coverCubeMap hZ₁)
      (cubeNeighbours_coverCornerEquiv hZ₁ hZ₂) hk (coverSpinor_injective hs hX₁)
      (coverSpinor_injective hs hX₂) hf hcut hR' hF',
    submatrix_perturbedPolymerKernelSym_eq_of_chart rfl rfl hs hE₁ hE₂ hwin hF₁ hF₂
      (coverCornerEquiv hZ₁ hZ₂) (injOn_coverCubeMap hZ₂) (image_coverCubeMap hZ₁)
      (cubeNeighbours_coverCornerEquiv hZ₁ hZ₂) hk (coverSpinor_injective hs hX₁)
      (coverSpinor_injective hs hX₂) hf hcut hR' hF'⟩

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The polymer propagators of the blocked operator of a covering subpolymer restrict equally to
the covering spinors, at every penalty coefficient function** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13121–13124; `submatrix_blockedPropagatorC_eq_of_cover` is the right
propagator at FBM1's coefficients and `Z = X`): under the geometric hypotheses of
`submatrix_perturbedPolymerKernel_coverSpinor_eq_of_cubeChart`, if the penalty pieces of both tori
have sup range `L ℓ₁` and, along the two charts of every corner of `Z`, the complex link fields
agree on the links at the window and the fine means `P₁`, `P_L` agree between the spinors over
the window, then the right, left and symmetrized polymer propagators of the blocked operators
`D_z + M + ∑ c E P` with their local operators `F_y(z)` restrict equally to the covering spinors
of `X` (`chartBlockedChamberDiracC_eq_of_chart`,
`blockedChamberDiracC_apply_chartIndex_eq_of_chart`, stated for every coefficient function). -/
theorem submatrix_perturbedPolymerKernel_blockedChamberDiracC_eq_of_cover {K₁ K₂ : ℕ}
    [NeZero K₁] [NeZero K₂] (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁)
    (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂) {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂) (M : ℝ) (Γ : Matrix s s ℂ)
    (cf : Bool × Bool → ℂ)
    {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {P₁ PL₁ : Matrix (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₂ PL₂ : Matrix (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR₁ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) P₁ PL₁ e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hR₂ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) P₂ PL₂ e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hz : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ y ∈ chartWindow (sc * K₁) (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
          (ZMod.torusCast K₁ c) y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
          (ZMod.torusCast K₂ c) y, μ)))
    (hP : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      P₁ (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        P₂ (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y))
    (hPL : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      PL₁ (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        PL₂ (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y)) :
    (perturbedPolymerKernel L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z₁ Γ P₁ PL₁ cf)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K₁)) M z₁ (1 ⊗ₖ Γ) P₁ PL₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernel L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z₂ Γ P₂ PL₂ cf)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K₂)) M z₂ (1 ⊗ₖ Γ) P₂ PL₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelLeft L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z₁ Γ P₁ PL₁ cf)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K₁)) M z₁ (1 ⊗ₖ Γ) P₁ PL₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelLeft L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z₂ Γ P₂ PL₂ cf)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K₂)) M z₂ (1 ⊗ₖ Γ) P₂ PL₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelSym L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z₁ Γ P₁ PL₁ cf)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K₁)) M z₁ (1 ⊗ₖ Γ) P₁ PL₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelSym L ℓ₁ J sc
          (fun k ↦ chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k z₂ Γ P₂ PL₂ cf)
          (blockedChamberDiracC γ w ρ (ZMod.torusCast (sc * K₂)) M z₂ (1 ⊗ₖ Γ) P₂ PL₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hE₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ sc * K₁ := by
    subst hJw
    exact (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ sc * K₂ := by
    subst hJw
    exact (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hk0 : ∀ (c : Fin (n + 1) → ℤ) (ν : Fin (n + 1)),
      sc * (ZMod.torusCast K₁ c ν).val % (L * ℓ₁) =
        sc * (ZMod.torusCast K₂ c ν).val % (L * ℓ₁) := fun c ν ↦ by
    rw [Nat.mod_eq_zero_of_dvd (hdvd.mul_right _), Nat.mod_eq_zero_of_dvd (hdvd.mul_right _)]
  exact submatrix_perturbedPolymerKernel_coverSpinor_eq_of_cubeChart hJw hdvd hodd hsc hN3₁ hN3₂
    hZX hX₁ hX₂
    (fun x e h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M
      (ZMod.torusCast_single (sc * K₁)) hLℓ hR₁ h)
    (fun x e h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M
      (ZMod.torusCast_single (sc * K₂)) hLℓ hR₂ h)
    (fun c hc hcn ↦ chartBlockedChamberDiracC_eq_of_chart γ w ρ M hE₁ Γ cf (hz c hc hcn)
      (hP c hc hcn) (hPL c hc hcn))
    (fun c hc hcn x y hx hy ↦ blockedChamberDiracC_apply_chartIndex_eq_of_chart γ w ρ M Γ cf
      hE₁ hE₂ (hk0 c) (hz c hc hcn) (hP c hc hcn) (hPL c hc hcn) hx hy)

variable {K₁ K₂ : ℕ} [NeZero K₁] [NeZero K₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₁] [DecidableEq Bc₂]
  {β₁ : (Fin (n + 1) → ZMod (sc * K₁)) → B₁} {β₂ : (Fin (n + 1) → ZMod (sc * K₂)) → B₂}
  {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}

/-- **The polymer propagators of the penalized operator of a covering subpolymer restrict equally
to the covering spinors, at every penalty coefficient function** (QED3.tex 31a47c5
prop:rgcov-supported-rows l.13121–13124: "`S_{k,y}(X̃, ·)` agree for connected `X̃ ⊆ Ỹ` and
connections agreeing on bonds meeting `X̃`"; FBM1 eq:intro-penalized-operator): for a covering
polymer `X` of spread at most `K_i - 2`, a covering subpolymer `Z ⊆ X`, aligned coarse blocks
`π_i ∘ β_i` of side `L ℓ₁ ∣ sc` (odd quotient, `4 L ℓ₁ < sc`, `3 sc + L ℓ₁ ≤ sc K_i`), and data
`(z_i, ψ_i, ψ_{L,i})` whose link fields and fine means `Π₁ = 𝒬♯ 𝒬`, `Π_L = 𝒬♯ P_L 𝒬` agree along
the two charts of every corner of `Z`, the right, left and symmetrized polymer propagators of
`penalizedOperatorC` (local operators `chartPenalizedOperatorC`, any coefficients `cf`) at
`pr_i Z` restrict equally to the covering spinors of `X`. No summability, smallness or majorant
hypothesis (`submatrix_perturbedPolymerKernel_coverSpinor_eq_of_cubeChart`; the sup range is
`torusSupDist_le_of_penalizedOperatorC_ne_zero`). -/
theorem submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover
    (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁)
    (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂) {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (cf : Bool × Bool → ℂ) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ y ∈ chartWindow (sc * K₁) (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
          (ZMod.torusCast K₁ c) y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
          (ZMod.torusCast K₂ c) y, μ)))
    (hPi : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y))
    (hPiL : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ * blockMeanUnits (s := s) π₁ ψL₁ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ * blockMeanUnits (s := s) π₂ ψL₂ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y)) :
    (perturbedPolymerKernel L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernel L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M J sc Γ π₂ ψL₂ z₂ ψ₂ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelLeft L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelLeft L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M J sc Γ π₂ ψL₂ z₂ ψ₂ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) ∧
      (perturbedPolymerKernelSym L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π₁ ψL₁ z₁ ψ₁ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₁))).submatrix
          (coverSpinor (X := X) (s := s) sc K₁) (coverSpinor (X := X) (s := s) sc K₁) =
        (perturbedPolymerKernelSym L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M J sc Γ π₂ ψL₂ z₂ ψ₂ cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂))).submatrix
          (coverSpinor (X := X) (s := s) sc K₂) (coverSpinor (X := X) (s := s) sc K₂) := by
  have hE₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ sc * K₁ := by
    subst hJw
    exact (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ sc * K₂ := by
    subst hJw
    exact (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  have hk0 : ∀ (c : Fin (n + 1) → ℤ) (ν : Fin (n + 1)),
      sc * (ZMod.torusCast K₁ c ν).val % (L * ℓ₁) =
        sc * (ZMod.torusCast K₂ c ν).val % (L * ℓ₁) := fun c ν ↦ by
    rw [Nat.mod_eq_zero_of_dvd (hdvd.mul_right _), Nat.mod_eq_zero_of_dvd (hdvd.mul_right _)]
  exact submatrix_perturbedPolymerKernel_coverSpinor_eq_of_cubeChart
    (R₁ := chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π₁ ψL₁ z₁ ψ₁ cf)
    (R₂ := chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M J sc Γ π₂ ψL₂ z₂ ψ₂ cf)
    (F₁ := penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁ ψL₁ z₁ ψ₁ cf)
    (F₂ := penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂ ψL₂ z₂ ψ₂ cf)
    hJw hdvd hodd hsc hN3₁ hN3₂ hZX hX₁ hX₂
    (fun x e h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero (L := L) (ℓ₁ := ℓ₁) γ w ρ M Γ hπ₁
      ψL₁ z₁ ψ₁ cf h)
    (fun x e h ↦ torusSupDist_le_of_penalizedOperatorC_ne_zero (L := L) (ℓ₁ := ℓ₁) γ w ρ M Γ hπ₂
      ψL₂ z₂ ψ₂ cf h)
    (fun c hc hcn ↦ by
      unfold chartPenalizedOperatorC
      exact chartBlockedChamberDiracC_eq_of_chart γ w ρ M hE₁ Γ cf (hz c hc hcn) (hPi c hc hcn)
        (hPiL c hc hcn))
    (fun c hc hcn x y hx hy ↦ by
      unfold penalizedOperatorC
      exact blockedChamberDiracC_apply_chartIndex_eq_of_chart γ w ρ M Γ cf hE₁ hE₂ (hk0 c)
        (hz c hc hcn) (hPi c hc hcn) (hPiL c hc hcn) hx hy)

/-- **The polymer propagators of the penalized operator of a covering subpolymer agree on the
covering spinors up to gauges** (the sign gauges of antiperiodic boundary conditions among them;
the twin of `blockedPropagatorC_gauge_apply_eq_of_chart` at `penalizedOperatorC`, any
coefficients): if the data of the two tori are the gauge transforms by `h_i` (link fields
`z_i · dh_i`, fine phases `ψ_i h_i (κ_i ∘ β_i)⁻¹`, coarse phases `ψ_{L,i} κ_i (χ_i ∘ π_i)⁻¹`,
`penalizedOperatorC_gauge`) of data satisfying the hypotheses of
`submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover`, then the right and the
symmetrized polymer propagators at the covering spinors agree up to the diagonal phases
`e(t) = h̄₂ h₁`: `S(pr₂ Z)(t, t') = e(t) S(pr₁ Z)(t, t') ē(t')`
(`perturbedPolymerKernel_penalizedOperatorC_gauge`,
`perturbedPolymerKernelSym_penalizedOperatorC_gauge`). -/
theorem perturbedPolymerKernel_penalizedOperatorC_gauge_apply_eq_of_cover
    (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ sc * K₁)
    (hN3₂ : 3 * sc + L * ℓ₁ ≤ sc * K₂) {X Z : Finset (Fin (n + 1) → ℤ)} (hZX : Z ⊆ X)
    (hX₁ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₁)
    (hX₂ : ∀ c ∈ X, ∀ c' ∈ X, ∀ ν, |c ν - c' ν| + 2 ≤ K₂)
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (cf : Bool × Bool → ℂ) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod (sc * K₁)) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod (sc * K₂)) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod (sc * K₁)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod (sc * K₂)) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ y ∈ chartWindow (sc * K₁) (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
          (ZMod.torusCast K₁ c) y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
          (ZMod.torusCast K₂ c) y, μ)))
    (hPi : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y))
    (hPiL : ∀ c ∈ Z, cubeNeighbours (ZMod.torusCast K₁ c) ⊆ Z.image (ZMod.torusCast K₁) →
      ∀ x y, x.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      y.1.1 ∈ chartWindow (sc * K₁) (L * ℓ₁) J →
      (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁ * blockMeanUnits (s := s) π₁ ψL₁ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₁)) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ₁)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₁)) (L * ℓ₁) J sc
            (ZMod.torusCast K₁ c)) y) =
        (blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂ * blockMeanUnits (s := s) π₂ ψL₂ *
          blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod (sc * K₂)) ×
            SignedPerm (Fin (n + 1)) ↦ β₂ v.1) ψ₂)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) x)
          (chartIndex (chartSite (ZMod.torusCast (sc * K₂)) (L * ℓ₁) J sc
            (ZMod.torusCast K₂ c)) y))
    (h₁ : (Fin (n + 1) → ZMod (sc * K₁)) → Circle) (h₂ : (Fin (n + 1) → ZMod (sc * K₂)) → Circle)
    (κ₁ : B₁ → ℂˣ) (κ₂ : B₂ → ℂˣ) (χ₁ : Bc₁ → ℂˣ) (χ₂ : Bc₂ → ℂˣ) (t t' : CoverSpinor X sc s) :
    perturbedPolymerKernel L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M J sc Γ π₂
            (fun e ↦ ψL₂ e * κ₂ e * (χ₂ (π₂ e))⁻¹)
            (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) h₂ l : ℂ))
            (fun v ↦ ψ₂ v * Circle.toUnits (h₂ v.1) * (κ₂ (β₂ v.1))⁻¹) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂
            (fun e ↦ ψL₂ e * κ₂ e * (χ₂ (π₂ e))⁻¹)
            (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) h₂ l : ℂ))
            (fun v ↦ ψ₂ v * Circle.toUnits (h₂ v.1) * (κ₂ (β₂ v.1))⁻¹) cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂)) (coverSpinor sc K₂ t)
          (coverSpinor sc K₂ t') =
        (star (h₂ (coverSpinor sc K₂ t).1.1 : ℂ) * h₁ (coverSpinor sc K₁ t).1.1) *
          perturbedPolymerKernel L ℓ₁ J sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π₁
              (fun e ↦ ψL₁ e * κ₁ e * (χ₁ (π₁ e))⁻¹)
              (z₁ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₁)) h₁ l : ℂ))
              (fun v ↦ ψ₁ v * Circle.toUnits (h₁ v.1) * (κ₁ (β₁ v.1))⁻¹) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁
              (fun e ↦ ψL₁ e * κ₁ e * (χ₁ (π₁ e))⁻¹)
              (z₁ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₁)) h₁ l : ℂ))
              (fun v ↦ ψ₁ v * Circle.toUnits (h₁ v.1) * (κ₁ (β₁ v.1))⁻¹) cf)
            cubeNeighbours (Z.image (ZMod.torusCast K₁)) (coverSpinor sc K₁ t)
            (coverSpinor sc K₁ t') *
          (star (h₁ (coverSpinor sc K₁ t').1.1 : ℂ) * h₂ (coverSpinor sc K₂ t').1.1) ∧
      perturbedPolymerKernelSym L ℓ₁ J sc
          (chartPenalizedOperatorC γ w ρ L ℓ₁ β₂ M J sc Γ π₂
            (fun e ↦ ψL₂ e * κ₂ e * (χ₂ (π₂ e))⁻¹)
            (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) h₂ l : ℂ))
            (fun v ↦ ψ₂ v * Circle.toUnits (h₂ v.1) * (κ₂ (β₂ v.1))⁻¹) cf)
          (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₂)) β₂ M Γ π₂
            (fun e ↦ ψL₂ e * κ₂ e * (χ₂ (π₂ e))⁻¹)
            (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₂)) h₂ l : ℂ))
            (fun v ↦ ψ₂ v * Circle.toUnits (h₂ v.1) * (κ₂ (β₂ v.1))⁻¹) cf)
          cubeNeighbours (Z.image (ZMod.torusCast K₂)) (coverSpinor sc K₂ t)
          (coverSpinor sc K₂ t') =
        (star (h₂ (coverSpinor sc K₂ t).1.1 : ℂ) * h₁ (coverSpinor sc K₁ t).1.1) *
          perturbedPolymerKernelSym L ℓ₁ J sc
            (chartPenalizedOperatorC γ w ρ L ℓ₁ β₁ M J sc Γ π₁
              (fun e ↦ ψL₁ e * κ₁ e * (χ₁ (π₁ e))⁻¹)
              (z₁ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₁)) h₁ l : ℂ))
              (fun v ↦ ψ₁ v * Circle.toUnits (h₁ v.1) * (κ₁ (β₁ v.1))⁻¹) cf)
            (penalizedOperatorC γ w ρ (ZMod.torusCast (sc * K₁)) β₁ M Γ π₁
              (fun e ↦ ψL₁ e * κ₁ e * (χ₁ (π₁ e))⁻¹)
              (z₁ * fun l ↦ (gaugeLinkField (ZMod.torusCast (sc * K₁)) h₁ l : ℂ))
              (fun v ↦ ψ₁ v * Circle.toUnits (h₁ v.1) * (κ₁ (β₁ v.1))⁻¹) cf)
            cubeNeighbours (Z.image (ZMod.torusCast K₁)) (coverSpinor sc K₁ t)
            (coverSpinor sc K₁ t') *
          (star (h₁ (coverSpinor sc K₁ t').1.1 : ℂ) * h₂ (coverSpinor sc K₂ t').1.1) := by
  obtain ⟨hr, -, hsy⟩ := submatrix_perturbedPolymerKernel_penalizedOperatorC_eq_of_cover γ w ρ
    hJw hdvd hodd hsc hN3₁ hN3₂ hZX hX₁ hX₂ hπ₁ hπ₂ M Γ cf hz hPi hPiL
  have hR := congrFun (congrFun hr t) t'
  have hS := congrFun (congrFun hsy t) t'
  simp only [submatrix_apply] at hR hS
  have key : ∀ x y S c c' : ℂ, c * star c = 1 → c' * star c' = 1 →
      x * S * y = x * c * (star c * S * c') * (star c' * y) := fun x y S c c' hc hc' ↦ by
    linear_combination (-(x * S * y)) * hc + (-(x * S * y * (c * star c))) * hc'
  have hcirc : ∀ z : Circle, (z : ℂ) * star (z : ℂ) = 1 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  constructor
  · rw [perturbedPolymerKernel_penalizedOperatorC_gauge γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁ β₁
        M J sc Γ cubeNeighbours π₁ ψL₁ z₁ ψ₁ h₁ κ₁ χ₁ (ZMod.torusCast_single _) cf _,
      perturbedPolymerKernel_penalizedOperatorC_gauge γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁ β₂
        M J sc Γ cubeNeighbours π₂ ψL₂ z₂ ψ₂ h₂ κ₂ χ₂ (ZMod.torusCast_single _) cf _]
    simp only [mul_diagonal, diagonal_conjTranspose, diagonal_mul, Pi.star_apply, hR]
    exact key _ _ _ _ _ (hcirc _) (hcirc _)
  · rw [perturbedPolymerKernelSym_penalizedOperatorC_gauge γ w ρ (ZMod.torusCast (sc * K₁)) L ℓ₁
        β₁ M J sc Γ cubeNeighbours π₁ ψL₁ z₁ ψ₁ h₁ κ₁ χ₁ (ZMod.torusCast_single _) cf _,
      perturbedPolymerKernelSym_penalizedOperatorC_gauge γ w ρ (ZMod.torusCast (sc * K₂)) L ℓ₁
        β₂ M J sc Γ cubeNeighbours π₂ ψL₂ z₂ ψ₂ h₂ κ₂ χ₂ (ZMod.torusCast_single _) cf _]
    simp only [mul_diagonal, diagonal_conjTranspose, diagonal_mul, Pi.star_apply, hS]
    exact key _ _ _ _ _ (hcirc _) (hcirc _)

end Cover

end AffineSignedPerm
