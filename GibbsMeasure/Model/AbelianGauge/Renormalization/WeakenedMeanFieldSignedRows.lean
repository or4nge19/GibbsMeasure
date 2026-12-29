/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedMeanFieldSignedCover
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveContour
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantZeroFlat

/-!
# The weakened mean fields of a torus and of a cover of it at every row and column

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13266 ("The supported-row lemma
identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair endpoints ...
The component proof in prop:rgnl-finite-locality confines the surviving fermion columns to `U_i`
itself"): the signed row identities of `Renormalization/WeakenedMeanFieldSignedCover`
(`weakenedMeanField_apply_eq_signed_of_cover`, `barWeakenedMeanField_apply_eq_signed_of_cover`)
hold at the rows and the unit blocks over the covering polymer `X`. Here they are extended to
EVERY row and EVERY column of the top torus: off the sites and the unit blocks over `X` both
sides vanish, because the parameters vanish off the reductions of `X`
(`weakenedMeanField_apply_eq_zero`, `weakenedMeanField_apply_eq_zero_of_col`,
`Model/ChamberDirac/WeakenedLocality`). This is the form consumed by the columns of the shifts
by `J_k^#`, `J̄_k^#` under the signed generator map of the common lift.

* `exists_torusCast_eq_of_cubeIndex_mem`, `exists_torusCast_eq_of_apply_cubeIndex_ne_zero`: a
  site whose cube is the reduction of a cube of `X` (in particular one whose cube carries a
  nonzero parameter) is the reduction of a lattice site over `X`.
* `exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero`,
  `exists_torusCast_eq_of_barWeakenedMeanField_apply_ne_zero`: a nonzero entry of `H(t)`, `H̄(t)`
  at parameters vanishing off the reduction of `X` has its row at the reduction of a lattice site
  over `X` and its column at the unit block of one.
* **`weakenedMeanField_apply_eq_signs_mul_of_cover`**,
  **`barWeakenedMeanField_apply_eq_signs_mul_of_cover`**: `H₂(t₂)(r, e) = σ_s(r) σ_u(e)
  H₁(t₁)(pr r, p e)` at every row `r` and column `e`, for site signs `σ_s` and unit signs `σ_u`
  that are the sign of the cover over `X` and separate the copies.

No summability, smallness or majorant hypothesis. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

open AbelianGauge AbelianGauge.OddCover

section Support

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K N : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc] [NeZero K]
  [NeZero N] {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]

omit [NeZero K] in
/-- **A site whose cube is the reduction of a covering cube is the reduction of a site of it**:
on the torus of side `N = s_c K`, a site `d` whose cube lies in the reductions of the covering
cubes `Z` is the reduction of a lattice site whose cube lies in `Z`
(`exists_latticeCoarse_eq_of_cubeIndex`). -/
theorem exists_torusCast_eq_of_cubeIndex_mem (hN : sc * K = N) {Z : Finset (Fin (n + 1) → ℤ)}
    {d : Fin (n + 1) → ZMod N} (hmem : cubeIndex sc K d ∈ Z.image (ZMod.torusCast K)) :
    ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Z ∧ ZMod.torusCast N x = d := by
  obtain ⟨c, hc, hcd⟩ := Finset.mem_image.1 hmem
  have hcd' : cubeIndex sc K d = latticeProj K c := by
    rw [← hcd]
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  obtain ⟨z₀, hz₀, hz₀d⟩ := exists_latticeCoarse_eq_of_cubeIndex hN hcd'
  refine ⟨z₀, ?_, ?_⟩
  · have h : (fun ν ↦ z₀ ν / (sc : ℤ)) = latticeCoarse sc z₀ := rfl
    rw [h, hz₀]
    exact hc
  · rw [← hz₀d]
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]

omit [NeZero K] in
/-- **A site whose cube carries a nonzero parameter lies over the polymer**: if the parameters
`t` vanish off the reductions of the covering cubes `Z`, a site `d` with `t (cube d) ≠ 0` is the
reduction of a lattice site whose cube lies in `Z` (`exists_torusCast_eq_of_cubeIndex_mem`). -/
theorem exists_torusCast_eq_of_apply_cubeIndex_ne_zero (hN : sc * K = N)
    {Z : Finset (Fin (n + 1) → ℤ)} {t : (Fin (n + 1) → ZMod K) → ℂ}
    (ht : ∀ k, k ∉ Z.image (ZMod.torusCast K) → t k = 0) {d : Fin (n + 1) → ZMod N}
    (hd : t (cubeIndex sc K d) ≠ 0) :
    ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Z ∧ ZMod.torusCast N x = d :=
  exists_torusCast_eq_of_cubeIndex_mem hN (by
    by_contra hn
    exact hd (ht _ hn))

/-- HYPOTHESIS, said first: the parameters `t` vanish off the reductions of the covering cubes
`Z` (the hypothesis `ht_i` of `weakenedMeanField_apply_eq_signed_of_cover`).
**A nonzero entry of the weakened mean field lies over the polymer** (FBM1 Proposition 4.3 and
its column form; QED3.tex 31a47c5 l.13262–13265, "confines the surviving fermion columns to `U_i`
itself"): the row is the reduction of a lattice site whose cube lies in `Z`, and the column is
the unit block of the reduction of one (`weakenedMeanField_apply_eq_zero`,
`weakenedMeanField_apply_eq_zero_of_col`: the cube of a site under the cutoff of a corner is one
of the parameter cubes of the corner). No hypothesis on the spread of `Z`. -/
theorem exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero (hN : sc * K = N)
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (ψL : B₁ → ℂˣ)
    (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {Z : Finset (Fin (n + 1) → ℤ)} {t : (Fin (n + 1) → ZMod K) → ℂ}
    (ht : ∀ k, k ∉ Z.image (ZMod.torusCast K) → t k = 0)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s} {e : B₁ × s}
    (h : weakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
      t x e ≠ 0) :
    (∃ x₀ : Fin (n + 1) → ℤ, (fun ν ↦ x₀ ν / (sc : ℤ)) ∈ Z ∧ ZMod.torusCast N x₀ = x.1.1) ∧
      ∃ x' : Fin (n + 1) → ℤ, (fun ν ↦ x' ν / (sc : ℤ)) ∈ Z ∧
        β₁ (ZMod.torusCast N x') = e.1 := by
  have hs : 0 < sc := NeZero.pos sc
  refine ⟨?_, ?_⟩
  · by_contra hrow
    refine h (weakenedMeanField_apply_eq_zero γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ
      cubeNeighbours π ψL a b z ψ t x e fun k hk ↦ ⟨cubeIndex sc K x.1.1,
        cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hN hs hk, ?_⟩)
    by_contra ht0
    exact hrow (exists_torusCast_eq_of_apply_cubeIndex_ne_zero hN ht ht0)
  · by_contra hcol
    refine h (weakenedMeanField_apply_eq_zero_of_col γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ
      cubeNeighbours π ψL a b z ψ t x e fun d hd k hk ↦ ⟨cubeIndex sc K d,
        cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hN hs hk, ?_⟩)
    by_contra ht0
    obtain ⟨x', hx', hx'd⟩ := exists_torusCast_eq_of_apply_cubeIndex_ne_zero hN ht ht0
    exact hcol ⟨x', hx', by rw [hx'd, hd]⟩

/-- HYPOTHESIS, said first: as in `exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero`;
`V`, `V'` any spin matrices.
**A nonzero entry of the barred weakened mean field lies over the polymer**
(`H̄ = (1 ⊗ V') H(-B) (1 ⊗ V)`, and `1 ⊗ V'`, `1 ⊗ V` are diagonal in the sites and in the unit
blocks). -/
theorem exists_torusCast_eq_of_barWeakenedMeanField_apply_ne_zero (hN : sc * K = N)
    (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (Γ : Matrix s s ℂ) (π : B₁ → Bc) (ψL : B₁ → ℂˣ)
    (a b : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (V V' : Matrix s s ℂ)
    {Z : Finset (Fin (n + 1) → ℤ)} {t : (Fin (n + 1) → ZMod K) → ℂ}
    (ht : ∀ k, k ∉ Z.image (ZMod.torusCast K) → t k = 0)
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s} {e : B₁ × s}
    (h : barWeakenedMeanField γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z
      ψ V V' t x e ≠ 0) :
    (∃ x₀ : Fin (n + 1) → ℤ, (fun ν ↦ x₀ ν / (sc : ℤ)) ∈ Z ∧ ZMod.torusCast N x₀ = x.1.1) ∧
      ∃ x' : Fin (n + 1) → ℤ, (fun ν ↦ x' ν / (sc : ℤ)) ∈ Z ∧
        β₁ (ZMod.torusCast N x') = e.1 := by
  rw [barWeakenedMeanField, Matrix.mul_apply] at h
  obtain ⟨e', -, he'⟩ := exists_ne_zero_of_sum_ne_zero h
  have h1 := left_ne_zero_of_mul he'
  have h2 := right_ne_zero_of_mul he'
  rw [Matrix.mul_apply] at h1
  obtain ⟨x', -, hx'⟩ := exists_ne_zero_of_sum_ne_zero h1
  have h3 := left_ne_zero_of_mul hx'
  have h4 := right_ne_zero_of_mul hx'
  have hx1 : x.1 = x'.1 := by
    by_contra hne
    exact h3 (by rw [kroneckerMap_apply, Matrix.one_apply_ne hne, zero_mul])
  have he1 : e'.1 = e.1 := by
    by_contra hne
    exact h2 (by rw [kroneckerMap_apply, Matrix.one_apply_ne hne, zero_mul])
  obtain ⟨hr, hc⟩ := exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hN β₁ M Γ π
    ψL⁻¹ a b z⁻¹ ψ⁻¹ ht h4
  rw [← hx1] at hr
  rw [he1] at hc
  exact ⟨hr, hc⟩

end Support

section Signed

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ N₁ N₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
  [Finite Bc₂]

/-- HYPOTHESES, said first: those of `weakenedMeanField_apply_eq_signed_of_cover` (the sizes,
aligned unit blocks onto and coarse blocks, a covering polymer `X` of spread at most `K_i - 2`;
over `X` the link field of the top torus is that of the smaller torus times the gauge link of the
sign of the cover, the fine and coarse phases agree; the parameters vanish off the reductions of
`X` and agree along the lift), `N₁ ∣ N₂`, and: `hbp`, `p` is the reduction on the unit blocks;
`hσs`, `hσu`, the site signs `σ_s` and the unit signs `σ_u` are the sign of the cover at the
sites and at the unit blocks over `X`; `hoffs`, `hoffu`, a site (a unit block) with nonzero sign
whose reduction lies over `X` lies over `X` (the separation of the copies, QED3.tex 31a47c5
prop:rgcov-common-lifts l.13070–13093).
**The weakened mean field of the top torus is the signed pullback of that of the smaller torus,
at every row and column** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13265;
the characters l.12925–12930): `H₂(t₂)(r, e) = σ_s(r) σ_u(e) H₁(t₁)(pr r, p e)` for EVERY row
`r` (a chamber site, any spin) and EVERY column `e` (a unit block, any spin). Over `X` it is
`weakenedMeanField_apply_eq_signed_of_cover`; elsewhere both sides vanish
(`exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero`, `hoffs`, `hoffu`). NO summability,
smallness or majorant hypothesis. -/
theorem weakenedMeanField_apply_eq_signs_mul_of_cover (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hNT : N₁ ∣ N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast N₁ x, μ)) *
          (gaugeLinkField (ZMod.torusCast N₂)
            (fun y : Fin (n + 1) → ZMod N₂ ↦ Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ)))
            (linkEquiv (ZMod.torusCast N₂ x, μ)) : ℂ) =
        z₂ (linkEquiv (ZMod.torusCast N₂ x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast N₁ x, σ) = ψ₂ (ZMod.torusCast N₂ x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast N₁ x)) = ψL₂ (β₂ (ZMod.torusCast N₂ x)))
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ k, k ∉ X.image (ZMod.torusCast K₁) → t₁ k = 0)
    (ht₂ : ∀ k, k ∉ X.image (ZMod.torusCast K₂) → t₂ k = 0)
    (ht : ∀ k ∈ X, t₁ (ZMod.torusCast K₁ k) = t₂ (ZMod.torusCast K₂ k))
    {bp : B₂ → B₁} (hbp : ∀ y, β₁ (torusReduce (Fin (n + 1)) hNT y) = bp (β₂ y))
    {σs : (Fin (n + 1) → ZMod N₂) → ℂ} {σu : B₂ → ℂ}
    (hσs : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      σs (ZMod.torusCast N₂ x) = (-1 : ℂ) ^ ∑ μ, (ZMod.torusCast N₂ x μ).val / N₁)
    (hσu : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      σu (β₂ (ZMod.torusCast N₂ x)) = (-1 : ℂ) ^ ∑ μ, (ZMod.torusCast N₂ x μ).val / N₁)
    (hoffs : ∀ y, σs y ≠ 0 →
      (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
        ZMod.torusCast N₁ x = torusReduce (Fin (n + 1)) hNT y) →
        ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ ZMod.torusCast N₂ x = y)
    (hoffu : ∀ c, σu c ≠ 0 →
      (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₁ (ZMod.torusCast N₁ x) = bp c) →
        ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₂ (ZMod.torusCast N₂ x) = c)
    (r : ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) (e : B₂ × s) :
    weakenedMeanField γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b z₂ ψ₂
        t₂ r e =
      σs r.1.1 * σu e.1 *
        weakenedMeanField γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
          z₁ ψ₁ t₁ ((torusReduce (Fin (n + 1)) hNT r.1.1, r.1.2), r.2) (bp e.1, e.2) := by
  have hzero : ∀ {A C : ℂ}, (A ≠ 0 → False) → (C ≠ 0 → False) → A = C :=
    fun h1 h2 ↦ (not_not.1 h1).trans (not_not.1 h2).symm
  by_cases hP : (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
      ZMod.torusCast N₂ x = r.1.1) ∧
      ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₂ (ZMod.torusCast N₂ x) = e.1
  · obtain ⟨⟨x, hx, hxr⟩, ⟨x', hx', hxe⟩⟩ := hP
    obtain ⟨⟨r1, g⟩, α⟩ := r
    obtain ⟨e1, α'⟩ := e
    dsimp only at hxr hxe ⊢
    subst hxr hxe
    refine (weakenedMeanField_apply_eq_signed_of_cover γ w ρ hN₁ hN₂ hdvd hodd hsc hN3₁ hN3₂
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b hX₁ hX₂ hz hψ hψL ht₁ ht₂ ht hx hx' g α α').trans ?_
    rw [hσs x hx, hσu x' hx', ← hbp, torusReduce_torusCast, torusReduce_torusCast]
  · refine hzero (fun hne ↦ hP ?_) fun hne ↦ ?_
    · exact exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hN₂ β₂ M Γ π₂ ψL₂ a b
        z₂ ψ₂ ht₂ hne
    · have h1 := left_ne_zero_of_mul hne
      obtain ⟨hr, he⟩ := exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hN₁ β₁ M
        Γ π₁ ψL₁ a b z₁ ψ₁ ht₁ (right_ne_zero_of_mul hne)
      exact hP ⟨hoffs _ (left_ne_zero_of_mul h1) hr, hoffu _ (right_ne_zero_of_mul h1) he⟩

/-- HYPOTHESES, said first: those of `weakenedMeanField_apply_eq_signs_mul_of_cover`; `V`, `V'`
any spin matrices.
**The barred weakened mean field of the top torus is the signed pullback of that of the smaller
torus, at every row and column** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison
l.13259–13265; the characters l.12925–12930): `H̄₂(t₂)(r, e) = σ_s(r) σ_u(e) H̄₁(t₁)(pr r, p e)`
(`barWeakenedMeanField_apply_eq_signed_of_cover` over `X`,
`exists_torusCast_eq_of_barWeakenedMeanField_apply_ne_zero` elsewhere). NO summability, smallness
or majorant hypothesis. -/
theorem barWeakenedMeanField_apply_eq_signs_mul_of_cover (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hNT : N₁ ∣ N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
    (hX₁ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₁)
    (hX₂ : ∀ k ∈ X, ∀ k' ∈ X, ∀ ν, |k ν - k' ν| + 2 ≤ K₂) {ψL₁ : B₁ → ℂˣ} {ψL₂ : B₂ → ℂˣ}
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {ψ₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {ψ₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ μ,
      z₁ (linkEquiv (ZMod.torusCast N₁ x, μ)) *
          (gaugeLinkField (ZMod.torusCast N₂)
            (fun y : Fin (n + 1) → ZMod N₂ ↦ Circle.exp (Real.pi * (∑ μ, (y μ).val / N₁ : ℕ)))
            (linkEquiv (ZMod.torusCast N₂ x, μ)) : ℂ) =
        z₂ (linkEquiv (ZMod.torusCast N₂ x, μ)))
    (hψ : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X → ∀ σ,
      ψ₁ (ZMod.torusCast N₁ x, σ) = ψ₂ (ZMod.torusCast N₂ x, σ))
    (hψL : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      ψL₁ (β₁ (ZMod.torusCast N₁ x)) = ψL₂ (β₂ (ZMod.torusCast N₂ x)))
    (V V' : Matrix s s ℂ)
    {t₁ : (Fin (n + 1) → ZMod K₁) → ℂ} {t₂ : (Fin (n + 1) → ZMod K₂) → ℂ}
    (ht₁ : ∀ k, k ∉ X.image (ZMod.torusCast K₁) → t₁ k = 0)
    (ht₂ : ∀ k, k ∉ X.image (ZMod.torusCast K₂) → t₂ k = 0)
    (ht : ∀ k ∈ X, t₁ (ZMod.torusCast K₁ k) = t₂ (ZMod.torusCast K₂ k))
    {bp : B₂ → B₁} (hbp : ∀ y, β₁ (torusReduce (Fin (n + 1)) hNT y) = bp (β₂ y))
    {σs : (Fin (n + 1) → ZMod N₂) → ℂ} {σu : B₂ → ℂ}
    (hσs : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      σs (ZMod.torusCast N₂ x) = (-1 : ℂ) ^ ∑ μ, (ZMod.torusCast N₂ x μ).val / N₁)
    (hσu : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      σu (β₂ (ZMod.torusCast N₂ x)) = (-1 : ℂ) ^ ∑ μ, (ZMod.torusCast N₂ x μ).val / N₁)
    (hoffs : ∀ y, σs y ≠ 0 →
      (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
        ZMod.torusCast N₁ x = torusReduce (Fin (n + 1)) hNT y) →
        ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ ZMod.torusCast N₂ x = y)
    (hoffu : ∀ c, σu c ≠ 0 →
      (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₁ (ZMod.torusCast N₁ x) = bp c) →
        ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₂ (ZMod.torusCast N₂ x) = c)
    (r : ((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) (e : B₂ × s) :
    barWeakenedMeanField γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b z₂
        ψ₂ V V' t₂ r e =
      σs r.1.1 * σu e.1 *
        barWeakenedMeanField γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b
          z₁ ψ₁ V V' t₁ ((torusReduce (Fin (n + 1)) hNT r.1.1, r.1.2), r.2) (bp e.1, e.2) := by
  have hzero : ∀ {A C : ℂ}, (A ≠ 0 → False) → (C ≠ 0 → False) → A = C :=
    fun h1 h2 ↦ (not_not.1 h1).trans (not_not.1 h2).symm
  by_cases hP : (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧
      ZMod.torusCast N₂ x = r.1.1) ∧
      ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₂ (ZMod.torusCast N₂ x) = e.1
  · obtain ⟨⟨x, hx, hxr⟩, ⟨x', hx', hxe⟩⟩ := hP
    obtain ⟨⟨r1, g⟩, α⟩ := r
    obtain ⟨e1, α'⟩ := e
    dsimp only at hxr hxe ⊢
    subst hxr hxe
    refine (barWeakenedMeanField_apply_eq_signed_of_cover γ w ρ hN₁ hN₂ hdvd hodd hsc hN3₁
      hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b hX₁ hX₂ hz hψ hψL V V' ht₁ ht₂ ht hx hx' g α
      α').trans ?_
    rw [hσs x hx, hσu x' hx', ← hbp, torusReduce_torusCast, torusReduce_torusCast]
  · refine hzero (fun hne ↦ hP ?_) fun hne ↦ ?_
    · exact exists_torusCast_eq_of_barWeakenedMeanField_apply_ne_zero γ w ρ hN₂ β₂ M Γ π₂ ψL₂ a
        b z₂ ψ₂ V V' ht₂ hne
    · have h1 := left_ne_zero_of_mul hne
      obtain ⟨hr, he⟩ := exists_torusCast_eq_of_barWeakenedMeanField_apply_ne_zero γ w ρ hN₁ β₁
        M Γ π₁ ψL₁ a b z₁ ψ₁ V V' ht₁ (right_ne_zero_of_mul hne)
      exact hP ⟨hoffs _ (left_ne_zero_of_mul h1) hr, hoffu _ (right_ne_zero_of_mul h1) he⟩

end Signed

end AffineSignedPerm
