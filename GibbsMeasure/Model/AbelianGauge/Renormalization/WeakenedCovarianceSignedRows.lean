/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedMeanFieldSignedRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedCovarianceSignedCover
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain

/-!
# The rows of the weakened coarse covariance of a torus and of a cover of it over a polymer

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13266 and l.13270 ("The supported-row
lemma identifies `H_k, H̄_k, Γ_k` at all rows used ... The same rows at `B_i(0)` identify
`W_k^#`"): for the product `H_k Γ_k` of `W_k^# = H_k^# Γ_k` the signed identity of
`Renormalization/WeakenedCovarianceSignedCover` (rows and columns at the unit blocks over the
covering polymer `X`) is needed at the rows over `X` and EVERY column. Off the unit blocks over
`X` a row of `Γ_k(t)` over `X` vanishes: there `Γ_k(t)` is the coarse penalty inverse `𝓑`
(`weakenedCovariance_apply_eq_of_col`), which joins the unit blocks of one `L`-block
(`coarsePenaltyInverse_apply_eq_zero`), and an `L`-block lies in one cube
(`cubeIndex_eq_of_block_eq`).

* `cubeIndex_torusCast`: the cube of the reduction of a lattice site.
* `weakenedCovariance_apply_eq_zero_of_cubeIndex`: on one torus, the entry of `Γ_k(t)` at a row
  over the polymer and a column off it vanishes.
* **`weakenedCovariance_apply_eq_signs_mul_of_cover_of_row`**: `Γ₂(t₂)(e', e) = σ_u(e') σ_u(e)
  Γ₁(t₁)(p e', p e)` at every row `e'` over `X` and EVERY column `e`.
* `Matrix.mul_apply_eq_signs_mul_of_rows`: the product of two signed pullbacks along a sign that
  separates the copies is the signed pullback of the product (the sum over the unit blocks of the
  top torus is the sum over those of the smaller torus).

NOT HERE, said first: the instance at the seam connections of the chain, the entries of `W_k^#`
along the reduced covering legs and the premise `hW` of `map_chamberFiniteActivity_copyLift_seam`
(owed). No summability, smallness or majorant hypothesis. Nothing here is a claim about a mass
gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
open scoped Kronecker

namespace Matrix

/-- HYPOTHESES, said first: `hH`, the rows of `H₂` are the signed pullback of the rows of `H₁`
at every row and column; `hG`, at a column label `e''` of nonzero sign at which the row of `H₁` is
not zero, the row of `G₂` is the signed pullback of the row of `G₁`; `hσ`, the nonzero signs
square to one; `hinj`, the reduction `p` is injective on the labels of nonzero sign; `hsurj`,
every label at which a row of `H₁` is not zero is the reduction of a label of nonzero sign.
**The product of two signed pullbacks is the signed pullback of the product**:
`(H₂ G₂)(r, e) = σ_s(r) σ_u(e) (H₁ G₁)(pr r, p e)`. The sum over the labels of the top torus
reduces to the labels of nonzero sign, which `p` maps bijectively onto a set carrying the rows of
`H₁`. -/
theorem mul_apply_eq_signs_mul_of_rows {ρ₁ ρ₂ B₁ B₂ s : Type*} [Fintype B₁] [Fintype B₂]
    [Fintype s] {H₁ : Matrix ρ₁ (B₁ × s) ℂ}
    {G₁ : Matrix (B₁ × s) (B₁ × s) ℂ} {H₂ : Matrix ρ₂ (B₂ × s) ℂ}
    {G₂ : Matrix (B₂ × s) (B₂ × s) ℂ} {pr : ρ₂ → ρ₁} {bp : B₂ → B₁} {σs : ρ₂ → ℂ} {σu : B₂ → ℂ}
    (hH : ∀ r e, H₂ r e = σs r * σu e.1 * H₁ (pr r) (bp e.1, e.2))
    (hG : ∀ (r : ρ₂) (e'' e : B₂ × s), H₁ (pr r) (bp e''.1, e''.2) ≠ 0 → σu e''.1 ≠ 0 →
      G₂ e'' e = σu e''.1 * σu e.1 * G₁ (bp e''.1, e''.2) (bp e.1, e.2))
    (hσ : ∀ c, σu c ≠ 0 → σu c * σu c = 1)
    (hinj : ∀ c c', σu c ≠ 0 → σu c' ≠ 0 → bp c = bp c' → c = c')
    (hsurj : ∀ (r : ρ₂) (f : B₁ × s), H₁ (pr r) f ≠ 0 → ∃ c, σu c ≠ 0 ∧ bp c = f.1)
    (r : ρ₂) (e : B₂ × s) :
    (H₂ * G₂) r e = σs r * σu e.1 * (H₁ * G₁) (pr r) (bp e.1, e.2) := by
  classical
  have h1 : ∀ e'' : B₂ × s, H₂ r e'' * G₂ e'' e = σs r * σu e.1 *
      (if σu e''.1 ≠ 0 then
        H₁ (pr r) (bp e''.1, e''.2) * G₁ (bp e''.1, e''.2) (bp e.1, e.2) else 0) := fun e'' ↦ by
    rw [hH]
    split_ifs with h0
    · by_cases hz : H₁ (pr r) (bp e''.1, e''.2) = 0
      · rw [hz]
        ring
      · rw [hG r e'' e hz h0]
        linear_combination (σs r * σu e.1 * H₁ (pr r) (bp e''.1, e''.2) *
          G₁ (bp e''.1, e''.2) (bp e.1, e.2)) * hσ _ h0
    · rw [not_not.1 h0]
      ring
  have hφ : ∀ x ∈ univ.filter (fun e'' : B₂ × s ↦ σu e''.1 ≠ 0),
      ∀ y ∈ univ.filter (fun e'' : B₂ × s ↦ σu e''.1 ≠ 0),
      ((bp x.1, x.2) : B₁ × s) = (bp y.1, y.2) → x = y := fun x hx y hy hxy ↦
    Prod.ext (hinj _ _ (mem_filter.1 hx).2 (mem_filter.1 hy).2 (Prod.mk.inj hxy).1)
      (Prod.mk.inj hxy).2
  rw [Matrix.mul_apply, Matrix.mul_apply, Finset.sum_congr rfl fun e'' _ ↦ h1 e'',
    ← Finset.mul_sum, ← Finset.sum_filter]
  refine congrArg (σs r * σu e.1 * ·) ?_
  rw [← Finset.sum_image (f := fun f : B₁ × s ↦ H₁ (pr r) f * G₁ f (bp e.1, e.2)) hφ]
  refine Finset.sum_subset (subset_univ _) fun f _ hf ↦ ?_
  by_contra hne
  obtain ⟨c, hc, hcf⟩ := hsurj r f (left_ne_zero_of_mul hne)
  exact hf (mem_image.2 ⟨(c, f.2), mem_filter.2 ⟨mem_univ _, hc⟩, Prod.ext hcf rfl⟩)

end Matrix

namespace AffineSignedPerm

open AbelianGauge AbelianGauge.OddCover

section Cubes

variable {n sc K N : ℕ} [NeZero sc] [NeZero K]

/-- **The cube of the reduction of a lattice site** is the reduction of its covering cube
(`torusCoarse_latticeProj`). -/
theorem cubeIndex_torusCast (hN : sc * K = N) (x : Fin (n + 1) → ℤ) :
    cubeIndex sc K (ZMod.torusCast N x) = ZMod.torusCast K (fun ν ↦ x ν / (sc : ℤ)) := by
  subst hN
  have h : cubeIndex sc K (latticeProj (sc * K) x) = latticeProj K (latticeCoarse sc x) :=
    torusCoarse_latticeProj x
  have e1 : ZMod.torusCast (sc * K) x = latticeProj (sc * K) x := by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  have e2 : ZMod.torusCast K (fun ν ↦ x ν / (sc : ℤ)) = latticeProj K (latticeCoarse sc x) := by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj, latticeCoarse]
  rw [e1, e2, h]

end Cubes

section Support

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K N : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc] [NeZero K]
  [NeZero N] {B₁ Bc : Type*} [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]

/-- HYPOTHESES, said first: aligned coarse blocks `π ∘ β₁` of side `L ℓ₁ ∣ s_c`; the parameters
`t` vanish off the reductions of the covering cubes `Z`; the site `d` lies over `Z` and the site
`d'` does not.
**A row of the weakened coarse covariance over the polymer vanishes at the columns off it**
(FBM1 `prop:coarse-local-family-bounds`, l.1652–1656 and l.1704–1712; QED3.tex 31a47c5
l.13262–13265): `Γ(t)(β₁ d, β₁ d') = 0`. Off the active cubes the column of `Γ(t)` is that of the
coarse penalty inverse `𝓑` (`weakenedCovariance_apply_eq_of_col`), which vanishes between
different `L`-blocks (`coarsePenaltyInverse_apply_eq_zero`); the two unit blocks lie in different
`L`-blocks because an `L`-block lies in one cube (`cubeIndex_eq_of_block_eq`). -/
theorem weakenedCovariance_apply_eq_zero_of_cubeIndex (hN : sc * K = N) (hdvd : L * ℓ₁ ∣ sc)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} {π : B₁ → Bc} (hπ : IsTorusBlocks (L * ℓ₁) (π ∘ β₁))
    (M : ℝ) (Γ : Matrix s s ℂ) (ψL : B₁ → ℂˣ) (a b c : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    {Z : Finset (Fin (n + 1) → ℤ)} {t : (Fin (n + 1) → ZMod K) → ℂ}
    (ht : ∀ k, k ∉ Z.image (ZMod.torusCast K) → t k = 0) {d d' : Fin (n + 1) → ZMod N}
    (hd : cubeIndex sc K d ∈ Z.image (ZMod.torusCast K))
    (hd' : cubeIndex sc K d' ∉ Z.image (ZMod.torusCast K)) (α α' : s) :
    weakenedCovariance γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t
      (β₁ d, α) (β₁ d', α') = 0 := by
  have hs : 0 < sc := NeZero.pos sc
  rw [weakenedCovariance_apply_eq_of_col γ w ρ (ZMod.torusCast N) L ℓ₁ β₁ M sc Γ cubeNeighbours π
    ψL a b c z ψ t (β₁ d, α) (β₁ d', α') fun d₀ hd₀ k hk ↦ ⟨cubeIndex sc K d₀,
      cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hN hs hk, ht _ (by
        rw [cubeIndex_eq_of_block_eq hdvd hπ hd₀]
        exact hd')⟩]
  exact coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 fun h ↦ hd' (by
    rw [← cubeIndex_eq_of_block_eq hdvd hπ h]
    exact hd)

end Support

section Signed

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ sc K₁ K₂ N₁ N₂ : ℕ} [NeZero L] [NeZero ℓ₁] [NeZero sc]
  [NeZero K₁] [NeZero K₂] [NeZero N₁] [NeZero N₂] {B₁ B₂ Bc₁ Bc₂ : Type*} [DecidableEq B₁]
  [Fintype B₁] [DecidableEq B₂] [Fintype B₂] [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂]
  [Finite Bc₂]

/-- HYPOTHESES, said first: those of `weakenedCovariance_apply_eq_signed_of_cover` (the sizes,
aligned unit blocks onto and coarse blocks, a covering polymer `X` of spread at most `K_i - 2`;
over `X` the link field of the top torus is that of the smaller torus times the gauge link of the
sign of the cover, the fine and coarse phases agree; the parameters vanish off the reductions of
`X` and agree along the lift), `N₁ ∣ N₂`, and: `hbp`, `p` is the reduction on the unit blocks;
`hσu`, the unit signs `σ_u` are the sign of the cover at the unit blocks over `X`; `hoffu`, a
unit block with nonzero sign whose reduction lies over `X` lies over `X`.
**The rows over the polymer of the weakened coarse covariance of the top torus are the signed
pullbacks of those of the smaller torus, at every column** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13259–13265; the characters l.12925–12930): at the row of the unit
block of the reduction of a lattice site `x` over `X` and EVERY column `e`,
`Γ₂(t₂)(β₂ x, e) = σ_u(β₂ x) σ_u(e) Γ₁(t₁)(β₁ x, p e)`. At a column over `X` it is
`weakenedCovariance_apply_eq_signed_of_cover`; at a column off `X` both sides vanish
(`weakenedCovariance_apply_eq_zero_of_cubeIndex` on each torus, `hoffu`). NO summability,
smallness or majorant hypothesis. -/
theorem weakenedCovariance_apply_eq_signs_mul_of_cover_of_row (hN₁ : sc * K₁ = N₁)
    (hN₂ : sc * K₂ = N₂) (hNT : N₁ ∣ N₂) (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁)))
    (hsc : 4 * (L * ℓ₁) < sc) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) (hβ₂ : IsTorusBlocks ℓ₁ β₂) (hs₁ : Surjective β₁)
    (hs₂ : Surjective β₂) {π₁ : B₁ → Bc₁} {π₂ : B₂ → Bc₂}
    (hπ₁ : IsTorusBlocks (L * ℓ₁) (π₁ ∘ β₁)) (hπ₂ : IsTorusBlocks (L * ℓ₁) (π₂ ∘ β₂)) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b c : ℝ) {X : Finset (Fin (n + 1) → ℤ)}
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
    {bp : B₂ → B₁} (hbp : ∀ y, β₁ (torusReduce (Fin (n + 1)) hNT y) = bp (β₂ y)) {σu : B₂ → ℂ}
    (hσu : ∀ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X →
      σu (β₂ (ZMod.torusCast N₂ x)) = (-1 : ℂ) ^ ∑ μ, (ZMod.torusCast N₂ x μ).val / N₁)
    (hoffu : ∀ c, σu c ≠ 0 →
      (∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₁ (ZMod.torusCast N₁ x) = bp c) →
        ∃ x : Fin (n + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ X ∧ β₂ (ZMod.torusCast N₂ x) = c)
    {x : Fin (n + 1) → ℤ} (hx : (fun ν ↦ x ν / (sc : ℤ)) ∈ X) (α : s) (e : B₂ × s) :
    weakenedCovariance γ w ρ (ZMod.torusCast N₂) L ℓ₁ β₂ M sc Γ cubeNeighbours π₂ ψL₂ a b c z₂
        ψ₂ t₂ (β₂ (ZMod.torusCast N₂ x), α) e =
      σu (β₂ (ZMod.torusCast N₂ x)) * σu e.1 *
        weakenedCovariance γ w ρ (ZMod.torusCast N₁) L ℓ₁ β₁ M sc Γ cubeNeighbours π₁ ψL₁ a b c
          z₁ ψ₁ t₁ (β₁ (ZMod.torusCast N₁ x), α) (bp e.1, e.2) := by
  obtain ⟨e1, α'⟩ := e
  dsimp only
  by_cases he : ∃ x' : Fin (n + 1) → ℤ, (fun ν ↦ x' ν / (sc : ℤ)) ∈ X ∧
      β₂ (ZMod.torusCast N₂ x') = e1
  · obtain ⟨x', hx', rfl⟩ := he
    refine (weakenedCovariance_apply_eq_signed_of_cover γ w ρ hN₁ hN₂ hdvd hodd hsc hN3₁ hN3₂
      hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b c hX₁ hX₂ hz hψ hψL ht₁ ht₂ ht hx hx' α α').trans ?_
    rw [hσu x hx, hσu x' hx', ← hbp, torusReduce_torusCast]
  · obtain ⟨d', rfl⟩ := hs₂ e1
    have hx₂ : cubeIndex sc K₂ (ZMod.torusCast N₂ x) ∈ X.image (ZMod.torusCast K₂) := by
      rw [cubeIndex_torusCast hN₂]
      exact mem_image_of_mem _ hx
    have hx₁ : cubeIndex sc K₁ (ZMod.torusCast N₁ x) ∈ X.image (ZMod.torusCast K₁) := by
      rw [cubeIndex_torusCast hN₁]
      exact mem_image_of_mem _ hx
    have hd₂ : cubeIndex sc K₂ d' ∉ X.image (ZMod.torusCast K₂) := fun hm ↦ by
      obtain ⟨x', hx', hx'd⟩ := exists_torusCast_eq_of_cubeIndex_mem hN₂ hm
      exact he ⟨x', hx', by rw [hx'd]⟩
    rw [weakenedCovariance_apply_eq_zero_of_cubeIndex γ w ρ hN₂ hdvd hπ₂ M Γ ψL₂ a b c z₂ ψ₂ ht₂
      hx₂ hd₂ α α']
    by_cases hσ : σu (β₂ d') = 0
    · rw [hσ, mul_zero, zero_mul]
    · have hd₁ : cubeIndex sc K₁ (torusReduce (Fin (n + 1)) hNT d') ∉
          X.image (ZMod.torusCast K₁) := fun hm ↦ by
        obtain ⟨x₁, hx₁', hx₁d⟩ := exists_torusCast_eq_of_cubeIndex_mem hN₁ hm
        exact he (hoffu (β₂ d') hσ ⟨x₁, hx₁', by rw [hx₁d, hbp]⟩)
      rw [← hbp, weakenedCovariance_apply_eq_zero_of_cubeIndex γ w ρ hN₁ hdvd hπ₁ M Γ ψL₁ a b c
        z₁ ψ₁ ht₁ hx₁ hd₁ α α', mul_zero]

end Signed

end AffineSignedPerm
