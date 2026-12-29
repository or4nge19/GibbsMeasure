/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbation
public import GibbsMeasure.Model.ChamberDirac.DeterminantGauge
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Restrict

/-!
# The polymer propagators of a perturbation do not depend on the volume

CV1 Proposition 5.2 (eq:rgcov-local-polymer-kernel) for the polymer propagators `S'(Z)` of
`Model/ChamberDirac/BlockedPerturbation`, with the local inverses of FBM1 §3.3 on the auxiliary
torus of a corner: on two tori with a common finite index set `U` (injections `f₁`, `f₂`), a
bijection `Φ` of the corners `k` with `X'_k ⊆ Z₁` and `X'_k ⊆ Z₂`, and data agreeing along the
charts of matched corners, the restrictions of `S'(Z₁)` and `S'(Z₂)` along `f₁` and `f₂` agree.

## Main results

* `cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero`,
  `cosCubePartition_ne_zero_of_perturbedParametrixDefect_apply_ne_zero`: the pieces `h_k S_k h_k`
  live under the cutoff; the columns of the defects `⁅h_k, F'⁆ S_k h_k` lie under it.
* `exists_chartIndex_eq_of_perturbedParametrixDefect_apply_ne_zero`: for `F'` of sup range `L ℓ₁`
  and the window condition `3 s + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J`, the rows of the defects lie over the
  window.
* `submatrix_perturbedPolymerKernel_eq_of_chart` (**[CV1, eq:rgcov-local-polymer-kernel] for
  `S'(Z)` along two charts**): the restrictions of the polymer propagators agree, from the
  volume independence of the pieces and the defects (`perturbedParametrixPiece_apply_eq_of_chart`,
  `perturbedParametrixDefect_apply_eq_of_chart`) and the walk bijection
  (`Matrix.submatrix_polymerKernel_eq_of_stepEquiv`).
* `chamberNeighbor_chartSite_iff`, `chamberDiracC_apply_chartIndex_eq_of_chart`,
  `blockedChamberDiracC_apply_chartIndex_eq_of_chart`: for `2 s ≤ N₁, N₂` the bonds between
  window sites, hence the entries of the complex blocked operator `F(z)` between spinors over the
  window, agree along two charts when the complex link fields and the fine means do;
  `chartBlockedChamberDiracC_eq_of_chart`: so do the local operators `F_y(z)` of the two corners.
* `submatrix_blockedPropagatorC_eq_of_chart` (**[CV1, eq:rgcov-local-polymer-kernel] for FBM1's
  `S_y(Z, A)`** at a complex connection): the restrictions of `blockedPropagatorC` along `f₁`,
  `f₂` agree, with `F'_i = F_y(z_i)` of sup range `L ℓ₁`
  (`torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero`).
* `blockedPropagatorC_congr` (FBM1 Proposition 4.1, locality at complex data): on one torus,
  `S_y(Z, A)` reads the link field and the fine means only on the enlarged cubes `W_k` of the
  corners with `X'_k ⊆ Z` (`f₁ = f₂ = id`).
* `blockedPropagatorC_gauge_apply_eq_of_chart`: the same up to gauges. If the data of the two
  tori are gauge transforms by `h₁`, `h₂` (the antiperiodic sign gauges among them) of data that
  agree along the charts, then `S_y(Z₂)(f₂ t, f₂ t') = e(t) S_y(Z₁)(f₁ t, f₁ t') ē(t')`,
  `e(t) = h̄₂(f₂ t) h₁(f₁ t)`, from the gauge covariance `blockedPropagatorC_gauge`
  (`Model/ChamberDirac/DeterminantGauge`, `S ↦ D_hᴴ S D_h`, `D_h = diag(h)`).

## References

* CV1: *Cover agreement and common tuning*, Proposition 5.2 (eq:rgcov-local-polymer-kernel).
* FBM1: *Chamber fermion locality and local integration*, §3.3 and Proposition 4.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Supports of the pieces and of the defects -/

section Support

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ}
  [NeZero L] [NeZero ℓ₁]
  {R : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
  {F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ} {k : Fin (n + 1) → ZMod K}
  {a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}

/-- **The local pieces live under the cutoff**: a nonzero entry of `h_k S_k h_k` has `h_k ≠ 0`
at its row and at its column. -/
theorem cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero
    (h : perturbedParametrixPiece L ℓ₁ J sc R F' k a b ≠ 0) :
    cosCubePartition sc k a.1.1 ≠ 0 ∧ cosCubePartition sc k b.1.1 ≠ 0 := by
  simp only [perturbedParametrixPiece, cutoffMatrix, diagonal_mul, mul_diagonal] at h
  exact ⟨fun h0 ↦ h (by simp [h0]), fun h0 ↦ h (by simp [h0])⟩

/-- **The columns of the defects lie under the cutoff.** -/
theorem cosCubePartition_ne_zero_of_perturbedParametrixDefect_apply_ne_zero
    (h : perturbedParametrixDefect L ℓ₁ J sc R F' k a b ≠ 0) :
    cosCubePartition sc k b.1.1 ≠ 0 := by
  rw [perturbedParametrixDefect, cutoffMatrix, mul_diagonal] at h
  exact fun h0 ↦ h (by simp [h0])

/-- **The rows of the defects lie over the window**: if `F'` has sup range `L ℓ₁`, a nonzero row
of `⁅h_k, F'⁆ S_k h_k` is within `3 s / 4 + L ℓ₁` of the centre of the cube, hence, under the
window condition `3 s + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J` (FBM1's `M > 4 L`, `window_of_four_mul_lt`), the
image along the chart of a spinor over the window (`exists_chartSite_eq_of_le`). -/
theorem exists_chartIndex_eq_of_perturbedParametrixDefect_apply_ne_zero
    (hs : 0 < sc) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    (hF : ∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (h : perturbedParametrixDefect L ℓ₁ J sc R F' k a b ≠ 0) :
    ∃ x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s,
      x.1.1 ∈ chartWindow N (L * ℓ₁) J ∧
        chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x = a := by
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  suffices hd : ∀ ν,
      4 * (circleDist (a.1.1 ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) : ℝ) <
        3 * sc + 4 * ((L * ℓ₁ : ℕ) : ℝ) by
    obtain ⟨y, hy, hya, -⟩ := exists_chartSite_eq_of_le (a := L * ℓ₁) (J := J) (s := sc) (k := k)
      (ZMod.torusCast_single N) hN a.1.1 fun ν ↦ by
        have h1 : 4 * circleDist (a.1.1 ν - (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))) <
            3 * sc + 4 * (L * ℓ₁) := by exact_mod_cast hd ν
        omega
    exact ⟨((y, a.1.2), a.2), hy, by simp [chartIndex, hya]⟩
  rw [perturbedParametrixDefect, Matrix.mul_assoc, Matrix.mul_apply] at h
  obtain ⟨e, -, he⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have he' := left_ne_zero_of_mul he
  rw [cutoffMatrix, lie_diagonal_apply] at he'
  intro ν
  set z := (cubeCorner sc N (k ν) + ((sc / 2 : ℕ) : ZMod N))
  have hR0 : (0 : ℝ) ≤ ((L * ℓ₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  by_cases ha : cosCubePartition sc k a.1.1 = 0
  · have hFe : F' a e ≠ 0 := fun h0 ↦ he' (by simp [ha, h0])
    have hce : cosCubePartition sc k e.1.1 ≠ 0 := fun h0 ↦ he' (by simp [ha, h0])
    have h1 := lt_of_cosCubePartition_ne_zero sc hs k hce ν
    have h3 : (circleDist (a.1.1 ν - e.1.1 ν) : ℝ) ≤ ((L * ℓ₁ : ℕ) : ℝ) := by
      exact_mod_cast ZMod.torusSupDist_le_iff.1 (hF a e hFe) ν
    have h4 : (circleDist (a.1.1 ν - z) : ℝ) ≤
        circleDist (a.1.1 ν - e.1.1 ν) + circleDist (e.1.1 ν - z) := by
      exact_mod_cast circleDist_sub_le (a.1.1 ν) (e.1.1 ν) z
    linarith
  · have h1 := lt_of_cosCubePartition_ne_zero sc hs k ha ν
    linarith

end Support

/-! ### The polymer propagators along two charts -/

section Volume

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The polymer propagators do not depend on the volume** ([CV1, eq:rgcov-local-polymer-kernel]
for `S'(Z)`, `S'(Z) = ∑_{supp ω = Z} (h S h)_{ω₀} (⁅h, F'⁆ S h)_{ω₁} ⋯`): let `f₁`, `f₂` be
injections of a common finite index set `U` into the chamber spinors of two tori of sides
`s K₁`, `s K₂`, and `Φ` a bijection of the corners `k` with `X₁ k ⊆ Z₁` and those with
`X₂ k ⊆ Z₂`, with `X₂ (Φ k) = ψ(X₁ k)` for a map `ψ` injective on `Z₁` and `ψ(Z₁) = Z₂`. Suppose
that matched corners have one residue mod `L ℓ₁`, that along their charts a spinor over the
window lies in `f₁(t)` iff it lies in `f₂(t)`, that the cutoffs of the corners in `Z₁` live in
`f₁(U)`, that matched corners have the same auxiliary operator (`R₁ k = R₂ (Φ k)`), and that
`F'₁`, `F'₂` agree along the charts on the window. If `F'₁`, `F'₂` have sup range `L ℓ₁` and the
window `J` satisfies `L ℓ₁ (J + 1) ≤ s` and `3 s + 4 L ℓ₁ + 3 ≤ 4 L ℓ₁ J`, then `S'(Z₁)`
restricted along `f₁` is `S'(Z₂)` restricted along `f₂`. -/
theorem submatrix_perturbedPolymerKernel_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero K₁] [NeZero K₂] (hNK₁ : sc * K₁ = N₁) (hNK₂ : sc * K₂ = N₂) (hs : 0 < sc)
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
    (perturbedPolymerKernel L ℓ₁ J sc R₁ F₁ X₁ Z₁).submatrix f₁ f₁ =
      (perturbedPolymerKernel L ℓ₁ J sc R₂ F₂ X₂ Z₂).submatrix f₂ f₂ := by
  have hW : ∀ _k : {k // X₁ k ⊆ Z₁}, ∀ z : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J),
      z ∈ chartWindow N₁ (L * ℓ₁) J ↔ z ∈ chartWindow N₂ (L * ℓ₁) J := fun _ z ↦
    mem_chartWindow_iff_of_le (by omega) (by omega) z
  have hcos : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ z ∈ chartWindow (n := n) N₁ (L * ℓ₁) J,
      cosCubePartition sc k.1 (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1 z) =
        cosCubePartition sc (Φ k).1 (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1 z) :=
    fun k z hz ↦ by
      rw [cosCubePartition_chartSite (by omega) hz,
        cosCubePartition_chartSite (by omega) ((hW k z).1 hz),
        chartOffset_eq_of_mod_eq (hk k)]
  -- a spinor under the cutoff of `Φ k` is the image of a chart point whose first image is lifted
  have hlift₂ : ∀ (k : {k // X₁ k ⊆ Z₁}) (z : ((Fin (n + 1) → ZMod N₂) ×
      SignedPerm (Fin (n + 1))) × s), cosCubePartition sc (Φ k).1 z.1.1 ≠ 0 →
      ∃ x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s,
        x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J ∧
          z = chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x ∧
          ∃ t, f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x := by
    intro k z hz
    obtain ⟨y, hy, hya, -⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero
      (a := L * ℓ₁) hNK₂ hE₂ (R := 0)
        (by omega : 3 * sc + 4 * 0 + 3 ≤ 4 * (L * ℓ₁ * J)) hz
    have hy₁ := (hW k y).2 hy
    refine ⟨((y, z.1.2), z.2), hy₁, by simp [chartIndex, hya], ?_⟩
    refine hcut k _ ?_
    simp only [chartIndex]
    rwa [hcos k y hy₁, hya]
  have hpt : ∀ (k : {k // X₁ k ⊆ Z₁}) (t : U), (cosCubePartition sc k.1 (f₁ t).1.1 ≠ 0 ∨
      cosCubePartition sc (Φ k).1 (f₂ t).1.1 ≠ 0) →
      ∃ x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s,
        x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J ∧
          f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x ∧
          f₂ t = chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x := by
    rintro k t (h | h)
    · obtain ⟨y, hy, hya, -⟩ := exists_chartSite_eq_of_cosCubePartition_ne_zero
        (a := L * ℓ₁) hNK₁ hE₁ (R := 0)
        (by omega : 3 * sc + 4 * 0 + 3 ≤ 4 * (L * ℓ₁ * J)) h
      have hx : f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1)
          ((y, (f₁ t).1.2), (f₁ t).2) := by simp [chartIndex, hya]
      exact ⟨_, hy, hx, (hf k t _ hy).1 hx⟩
    · obtain ⟨x, hx, hxz, t', ht'⟩ := hlift₂ k _ h
      have htt : t' = t := hf₂ (((hf k t' x hx).1 ht').trans hxz.symm)
      exact ⟨x, hx, htt ▸ ht', hxz⟩
  have hcut₂ : ∀ k₂ : {k // X₂ k ⊆ Z₂}, ∀ z, cosCubePartition sc k₂.1 z.1.1 ≠ 0 →
      z ∈ Set.range f₂ := fun k₂ z hz ↦ by
    obtain ⟨k, rfl⟩ := Φ.surjective k₂
    obtain ⟨x, hx, hxz, t, ht⟩ := hlift₂ k z hz
    exact ⟨t, ((hf k t x hx).1 ht).trans hxz.symm⟩
  have hzero : ∀ {x y : ℂ}, (x ≠ 0 → False) → (y ≠ 0 → False) → x = y :=
    fun h1 h2 ↦ (not_not.1 h1).trans (not_not.1 h2).symm
  have hPP : ∀ k : {k // X₁ k ⊆ Z₁},
      (perturbedParametrixPiece L ℓ₁ J sc R₁ F₁ k).submatrix f₁ f₁ =
        (perturbedParametrixPiece L ℓ₁ J sc R₂ F₂ (Φ k)).submatrix f₂ f₂ :=
    fun k ↦ by
    ext t t'
    simp only [submatrix_apply]
    by_cases ht : cosCubePartition sc k.1 (f₁ t).1.1 ≠ 0 ∨
      cosCubePartition sc (Φ k).1 (f₂ t).1.1 ≠ 0
    swap
    · push Not at ht
      exact hzero (fun h ↦
        (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).1 ht.1) fun h ↦
          (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).1 ht.2
    by_cases ht' : cosCubePartition sc k.1 (f₁ t').1.1 ≠ 0 ∨
      cosCubePartition sc (Φ k).1 (f₂ t').1.1 ≠ 0
    swap
    · push Not at ht'
      exact hzero (fun h ↦
        (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).2 ht'.1) fun h ↦
          (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).2 ht'.2
    obtain ⟨x, hx, hx₁, hx₂⟩ := hpt k t ht
    obtain ⟨y, hy, hy₁, hy₂⟩ := hpt k t' ht'
    rw [hx₁, hx₂, hy₁, hy₂]
    exact perturbedParametrixPiece_apply_eq_of_chart hE₁ hE₂ (hk k) (hR k)
      (fun x hx y hy ↦ hF k x y (mem_chartRows.1 hx).1 hy) hx hy
  have hTT : ∀ k : {k // X₁ k ⊆ Z₁},
      (perturbedParametrixDefect L ℓ₁ J sc R₁ F₁ k).submatrix f₁ f₁ =
        (perturbedParametrixDefect L ℓ₁ J sc R₂ F₂ (Φ k)).submatrix f₂ f₂ :=
    fun k ↦ by
    ext t t'
    simp only [submatrix_apply]
    by_cases ht' : cosCubePartition sc k.1 (f₁ t').1.1 ≠ 0 ∨
      cosCubePartition sc (Φ k).1 (f₂ t').1.1 ≠ 0
    swap
    · push Not at ht'
      exact hzero (fun h ↦
        (cosCubePartition_ne_zero_of_perturbedParametrixDefect_apply_ne_zero h) ht'.1)
          fun h ↦
            (cosCubePartition_ne_zero_of_perturbedParametrixDefect_apply_ne_zero h) ht'.2
    obtain ⟨y, hy, hy₁, hy₂⟩ := hpt k t' ht'
    by_cases ht : ∃ x : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
        SignedPerm (Fin (n + 1))) × s, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J ∧
          f₁ t = chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x
    · obtain ⟨x, hx, hx₁⟩ := ht
      rw [hx₁, (hf k t x hx).1 hx₁, hy₁, hy₂]
      exact perturbedParametrixDefect_apply_eq_of_chart hE₁ hE₂ (hk k) (hR k) (hF k) hx hy
    · refine hzero (fun h ↦ ht ?_) fun h ↦ ht ?_
      · obtain ⟨x, hx, hxa⟩ := exists_chartIndex_eq_of_perturbedParametrixDefect_apply_ne_zero
          hs hE₁ hwin hF₁ h
        exact ⟨x, hx, hxa.symm⟩
      · obtain ⟨x, hx, hxa⟩ := exists_chartIndex_eq_of_perturbedParametrixDefect_apply_ne_zero
          hs hE₂ hwin hF₂ h
        have hx₁ := (hW k _).2 hx
        exact ⟨x, hx₁, (hf k t x hx₁).2 hxa.symm⟩
  unfold perturbedPolymerKernel
  exact submatrix_polymerKernel_eq_of_stepEquiv Φ hψ hZ hX hf₁ hf₂
    (fun k a b h ↦ ⟨hcut k a
      (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).1, hcut k b
      (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).2⟩)
    (fun k a b h ↦ hcut k b
      (cosCubePartition_ne_zero_of_perturbedParametrixDefect_apply_ne_zero h))
    (fun k a b h ↦ ⟨hcut₂ k a
      (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).1, hcut₂ k b
      (cosCubePartition_ne_zero_of_perturbedParametrixPiece_apply_ne_zero h).2⟩)
    (fun k a b h ↦ hcut₂ k b
      (cosCubePartition_ne_zero_of_perturbedParametrixDefect_apply_ne_zero h)) hPP hTT

end Volume

/-! ### The complex blocked operator along two charts -/

section Complex

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {a J sc : ℕ} [NeZero a]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {k₁ : Fin (n + 1) → ZMod K₁}
  {k₂ : Fin (n + 1) → ZMod K₂}

omit [NeZero N₁] [NeZero N₂] in
/-- **The bonds between window sites do not depend on the volume**: for `2 s ≤ N₁, N₂` and
corners of one residue mod `a`, two chamber sites over the window are joined by a bond of type `t`
on the first torus iff they are on the second. -/
theorem chamberNeighbor_chartSite_iff (h₁ : 2 * (a * (J + 1)) ≤ N₁) (h₂ : 2 * (a * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % a = sc * (k₂ ν).val % a)
    {x y : (Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))}
    (hx : x.1 ∈ chartWindow N₁ a J) (hy : y.1 ∈ chartWindow N₁ a J) (t : Fin (n + 2)) :
    chamberNeighbor (ZMod.torusCast N₁) (chartSite (ZMod.torusCast N₁) a J sc k₁ x.1, x.2) t =
        (chartSite (ZMod.torusCast N₁) a J sc k₁ y.1, y.2) ↔
      chamberNeighbor (ZMod.torusCast N₂) (chartSite (ZMod.torusCast N₂) a J sc k₂ x.1, x.2) t =
        (chartSite (ZMod.torusCast N₂) a J sc k₂ y.1, y.2) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ z : Fin (n + 1) → ZMod (chartSide a J),
      z ∈ chartWindow N₁ a J → z ∈ chartWindow N₂ a J :=
    fun z hz ↦ (mem_chartWindow_iff_of_le (by omega) (by omega) z).1 hz
  have hN₁ : chartWidth a J < N₁ := by
    have := chartWidth_add_eq a J; have := NeZero.pos a; omega
  have hN₂ : chartWidth a J < N₂ := by
    have := chartWidth_add_eq a J; have := NeZero.pos a; omega
  rw [Prod.ext_iff, Prod.ext_iff, chamberNeighbor_snd, chamberNeighbor_snd]
  refine and_congr_left fun _ ↦ ?_
  by_cases ht : t = Fin.last (n + 1)
  · subst ht
    have hv : ∀ ν, |((x.2.left (x.2.right 0) : ℤ) •
        (Pi.single (x.2.right 0) 1 : Fin (n + 1) → ℤ)) ν| ≤ 1 := fun ν ↦ by
      rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> rw [h] <;>
        by_cases hν : ν = x.2.right 0 <;> simp [hν]
    rw [chamberNeighbor_last_fst, chamberNeighbor_last_fst, ← map_zsmul, ← map_zsmul]
    dsimp only
    rw [eq_comm, chartSite_eq_add_iff (ZMod.torusCast_single N₁) hN₁ hx hy hv, hoff,
      ← chartSite_eq_add_iff (ZMod.torusCast_single N₂) hN₂ (hW _ hx) (hW _ hy) hv]
    exact eq_comm
  · rw [chamberNeighbor_fst_of_ne _ _ ht, chamberNeighbor_fst_of_ne _ _ ht]
    dsimp only
    constructor
    · intro h
      rw [injOn_chartSite (ZMod.torusCast_single N₁) hx hy h]
    · intro h
      rw [injOn_chartSite (ZMod.torusCast_single N₂) (hW _ hx) (hW _ hy) h]

omit [Fintype s] in
/-- **The complex chamber Dirac matrix along two charts**: for `2 s ≤ N₁, N₂` and corners of one
residue mod `a`, its entries between chamber spinors over the window agree when the complex link
fields agree on the links at the window. -/
theorem chamberDiracC_apply_chartIndex_eq_of_chart (h₁ : 2 * (a * (J + 1)) ≤ N₁)
    (h₂ : 2 * (a * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % a = sc * (k₂ ν).val % a)
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ y ∈ chartWindow N₁ a J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast N₁) a J sc k₁ y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast N₂) a J sc k₂ y, μ)))
    {x y : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ a J) (hy : y.1.1 ∈ chartWindow N₁ a J) :
    chamberDiracC (ZMod.torusCast N₁) γ w ρ M z₁
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
      chamberDiracC (ZMod.torusCast N₂) γ w ρ M z₂
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ z : Fin (n + 1) → ZMod (chartSide a J),
      z ∈ chartWindow N₁ a J → z ∈ chartWindow N₂ a J :=
    fun z hz ↦ (mem_chartWindow_iff_of_le (by omega) (by omega) z).1 hz
  have hdiag : ∀ {N K : ℕ} [NeZero N] {k : Fin (n + 1) → ZMod K},
      x.1.1 ∈ chartWindow (n := n) N a J → y.1.1 ∈ chartWindow (n := n) N a J →
      (chartIndex (chartSite (ZMod.torusCast N) a J sc k) x =
        chartIndex (chartSite (ZMod.torusCast N) a J sc k) y ↔ x = y) := fun hx hy ↦
    ⟨fun h ↦ by
      simp only [chartIndex, Prod.mk.injEq] at h
      exact Prod.ext (Prod.ext (injOn_chartSite (ZMod.torusCast_single _) hx hy h.1.1) h.1.2) h.2,
      fun h ↦ h ▸ rfl⟩
  rw [chamberDiracC_apply, chamberDiracC_apply]
  congr 1
  · exact if_congr ((hdiag hx hy).trans (hdiag (hW _ hx) (hW _ hy)).symm) rfl rfl
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have hnb := chamberNeighbor_chartSite_iff (x := x.1) (y := y.1) h₁ h₂ hk hx hy t
  simp only [chartIndex]
  refine ite_congr (propext hnb) (fun hc₂ ↦ ?_) fun _ ↦ rfl
  have hc := hnb.2 hc₂
  congr 1
  by_cases ht : t = Fin.last (n + 1)
  swap
  · simp [bondPhaseC, ht]
  subst ht
  have hc₁ := congrArg Prod.fst hc
  have hc₂ := congrArg Prod.fst hc₂
  rw [chamberNeighbor_last_fst] at hc₁ hc₂
  dsimp only at hc₁ hc₂
  rw [bondPhaseC, bondPhaseC, ite_eq_left rfl, ite_eq_left rfl]
  dsimp only
  split_ifs with hsg
  · rw [hz _ hx]
  · have hneg : ((x.1.2.left (x.1.2.right 0) : ℤˣ) : ℤ) = -1 := by
      rcases Int.units_eq_one_or (x.1.2.left (x.1.2.right 0)) with h | h
      · exact absurd h hsg
      · rw [h]; rfl
    rw [hneg, neg_smul, one_smul, ← sub_eq_add_neg] at hc₁ hc₂
    rw [hc₁, hc₂, hz _ hy]

/-- **The complex blocked operator along two charts**: for `2 s ≤ N₁, N₂` and corners of one
residue mod `a`, its entries between chamber spinors over the window agree when the complex link
fields agree on the links at the window and the fine means `P₁`, `P_L` agree between the spinors
over the window. -/
theorem blockedChamberDiracC_apply_chartIndex_eq_of_chart (Γ : Matrix s s ℂ)
    (c : Bool × Bool → ℂ) (h₁ : 2 * (a * (J + 1)) ≤ N₁) (h₂ : 2 * (a * (J + 1)) ≤ N₂)
    (hk : ∀ ν, sc * (k₁ ν).val % a = sc * (k₂ ν).val % a)
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ y ∈ chartWindow N₁ a J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast N₁) a J sc k₁ y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast N₂) a J sc k₂ y, μ)))
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ x y, x.1.1 ∈ chartWindow N₁ a J → y.1.1 ∈ chartWindow N₁ a J →
      P₁ (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
        P₁' (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y))
    (hPL : ∀ x y, x.1.1 ∈ chartWindow N₁ a J → y.1.1 ∈ chartWindow N₁ a J →
      P_L (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
        P_L' (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y))
    {x y : ((Fin (n + 1) → ZMod (chartSide a J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ a J) (hy : y.1.1 ∈ chartWindow N₁ a J) :
    blockedChamberDiracC γ w ρ (ZMod.torusCast N₁) M z₁ (1 ⊗ₖ Γ) P₁ P_L c
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
      blockedChamberDiracC γ w ρ (ZMod.torusCast N₂) M z₂ (1 ⊗ₖ Γ) P₁' P_L' c
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y) := by
  rw [blockedChamberDiracC, blockedChamberDiracC, Matrix.add_apply, Matrix.add_apply,
    chamberDiracC_apply_chartIndex_eq_of_chart γ w ρ M h₁ h₂ hk hz hx hy, Matrix.sum_apply,
    Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.smul_apply, Matrix.smul_apply, penaltyPiece, penaltyPiece,
    smul_one_add_smul_kronecker_mul_apply,
    smul_one_add_smul_kronecker_mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  have hQ : (if b.2 then P_L else P₁ - P_L)
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) (x.1, α))
        (chartIndex (chartSite (ZMod.torusCast N₁) a J sc k₁) y) =
      (if b.2 then P_L' else P₁' - P_L')
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) (x.1, α))
        (chartIndex (chartSite (ZMod.torusCast N₂) a J sc k₂) y) := by
    split_ifs
    · exact hPL (x.1, α) y hx hy
    · rw [Matrix.sub_apply, Matrix.sub_apply, hP₁ (x.1, α) y hx hy, hPL (x.1, α) y hx hy]
  exact congrArg _ hQ

omit [NeZero N₁] [NeZero N₂] in
/-- **The complex local operator of a corner depends only on the data along its chart**
(FBM1 §3.3, "`S_□` reads `A` only in `W_□`"): two tori of sides `N₁ ≥ 2 s` whose complex link
fields agree on the links based on the chamber of the two charts, and whose fine means agree
between the spinors over the chamber, have the same operator `F_y` on the auxiliary torus. -/
theorem chartBlockedChamberDiracC_eq_of_chart {L ℓ₁ : ℕ} [NeZero L] [NeZero ℓ₁]
    (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁) (Γ : Matrix s s ℂ) (c : Bool × Bool → ℂ)
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ y, μ)))
    {P₁ P_L : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP₁ : ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      P₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        P₁' (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y))
    (hPL : ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      P_L (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        P_L' (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y)) :
    chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k₁ z₁ Γ P₁ P_L c =
      chartBlockedChamberDiracC γ w ρ L ℓ₁ M J sc k₂ z₂ Γ P₁' P_L' c := by
  have hN : chartWidth (L * ℓ₁) J ≤ N₁ := by
    have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hF : ∀ y, chartFold (L * ℓ₁) J y ∈ chartWindow (n := n) N₁ (L * ℓ₁) J :=
    fun y ↦ chartFold_mem_chartWindow hN y
  rw [chartBlockedChamberDiracC, chartBlockedChamberDiracC,
    chartFoldLinkField_congr fun y μ ↦ hz _ (hF y) μ]
  congr 1 <;> ext i j <;> simp only [blockPullback_apply] <;> split_ifs
  · exact hP₁ ((chartFold (L * ℓ₁) J i.1.1, i.1.2), i.2)
      ((chartFold (L * ℓ₁) J j.1.1, j.1.2), j.2) (hF _) (hF _)
  · rfl
  · exact hPL ((chartFold (L * ℓ₁) J i.1.1, i.1.2), i.2)
      ((chartFold (L * ℓ₁) J j.1.1, j.1.2), j.2) (hF _) (hF _)
  · rfl

end Complex

/-! ### The polymer propagators of the complex blocked operator along two charts -/

section PropagatorVolume

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **[CV1, eq:rgcov-local-polymer-kernel] for FBM1's `S_y(Z, A)`** (`blockedPropagatorC`, the
polymer propagators of the blocked operator at a complex connection `z` with block maps `𝒬`,
`𝒬♯`): under the geometric hypotheses of `submatrix_perturbedPolymerKernel_eq_of_chart`, if
along the charts (FBM1's window `J = ⌊3 (s / (L ℓ₁)) / 2⌋` of `blockedPropagatorC`) of matched
  corners the
complex link fields agree on the links at the window and the fine means `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` agree
between the spinors over the window, and the penalty pieces
of both tori have sup range `L ℓ₁`, then for every `y` the restrictions of `S_y(Z₁)` along `f₁`
and of `S_y(Z₂)` along `f₂` agree. The local operators `F_y(z)` of matched corners are then equal
(`chartBlockedChamberDiracC_eq_of_chart`): `S_y(Z)` reads the connection alone. -/
theorem submatrix_blockedPropagatorC_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero K₁] [NeZero K₂] (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hNK₁ : sc * K₁ = N₁)
    (hNK₂ : sc * K₂ = N₂) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    (hs : 0 < sc) (hsc : 4 * (L * ℓ₁) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b bL : ℝ) {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {Q₁ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₁' : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ}
    {P₁ : Matrix (B₁ × s) (B₁ × s) ℂ}
    {Q₂ : Matrix (B₂ × s) (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₂' : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) (B₂ × s) ℂ}
    {P₂ : Matrix (B₂ × s) (B₂ × s) ℂ}
    (hR₁ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₁' * Q₁) (Q₁' * P₁ * Q₁) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hR₂ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₂' * Q₂) (Q₂' * P₂ * Q₂) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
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
    (hz : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1 y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1 y, μ)))
    (hQ : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (Q₁' * Q₁) (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) y) =
        (Q₂' * Q₂) (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) y))
    (hQP : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (Q₁' * P₁ * Q₁) (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) y) =
        (Q₂' * P₂ * Q₂) (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) y))
    (y : ℝ) :
    (blockedPropagatorC γ w ρ (ZMod.torusCast N₁) L ℓ₁ M sc Γ a b bL z₁ Q₁ Q₁' P₁
        X₁ Z₁ y).submatrix f₁ f₁ =
      (blockedPropagatorC γ w ρ (ZMod.torusCast N₂) L ℓ₁ M sc Γ a b bL z₂ Q₂ Q₂'
        P₂ X₂ Z₂ y).submatrix f₂ f₂ := by
  subst hJw
  have hR : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  unfold blockedPropagatorC
  have hE₁ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₁
  have hE₂ := (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3₂
  exact submatrix_perturbedPolymerKernel_eq_of_chart hNK₁ hNK₂ hs hE₁ hE₂
    (window_of_four_mul_lt hdvd hodd hsc)
    (fun x e h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M
      (ZMod.torusCast_single N₁) hR hR₁ h)
    (fun x e h ↦ torusSupDist_le_of_blockedChamberDiracC_apply_ne_zero γ w ρ M
      (ZMod.torusCast_single N₂) hR hR₂ h)
    Φ hψ hZ hX hk hf₁ hf₂ hf hcut
    (fun k ↦ chartBlockedChamberDiracC_eq_of_chart γ w ρ M hE₁ Γ _
      (hz k) (hQ k) (hQP k))
    fun k x y hx hy ↦ blockedChamberDiracC_apply_chartIndex_eq_of_chart γ w ρ M Γ _
      hE₁ hE₂ (hk k) (hz k) (hQ k) (hQP k) hx hy

/-- **[CV1, eq:rgcov-local-polymer-kernel] for FBM1's `S_y(Z, A)` up to gauges** (the sign gauges
of antiperiodic boundary conditions among them): if the data of the two tori are the gauge
transforms by `h₁`, `h₂` (`blockedPropagatorC_gauge`) of data satisfying the hypotheses of
`submatrix_blockedPropagatorC_eq_of_chart`, the restrictions of `S_y(Z₁)` along `f₁` and of
`S_y(Z₂)` along `f₂` agree up to the diagonal phases `e(t) = h̄₂(f₂ t) h₁(f₁ t)`:
`S_y(Z₂)(f₂ t, f₂ t') = e(t) S_y(Z₁)(f₁ t, f₁ t') ē(t')`. -/
theorem blockedPropagatorC_gauge_apply_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    [NeZero K₁] [NeZero K₂] (hJw : J = 3 * (sc / (L * ℓ₁)) / 2) (hNK₁ : sc * K₁ = N₁)
        (hNK₂ : sc * K₂ = N₂) (hdvd : L * ℓ₁ ∣ sc)
    (hodd : Odd (sc / (L * ℓ₁))) (hN3₁ : 3 * sc + L * ℓ₁ ≤ N₁) (hN3₂ : 3 * sc + L * ℓ₁ ≤ N₂)
    (hs : 0 < sc) (hsc : 4 * (L * ℓ₁) < sc) (M : ℝ)
    (Γ : Matrix s s ℂ) (a b bL : ℝ) {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {z₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {z₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {Q₁ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₁' : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ}
    {P₁ : Matrix (B₁ × s) (B₁ × s) ℂ}
    {Q₂ : Matrix (B₂ × s) (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₂' : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) (B₂ × s) ℂ}
    {P₂ : Matrix (B₂ × s) (B₂ × s) ℂ}
    (hR₁ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₁' * Q₁) (Q₁' * P₁ * Q₁) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hR₂ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₂' * Q₂) (Q₂' * P₂ * Q₂) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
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
    (hz : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ y ∈ chartWindow N₁ (L * ℓ₁) J, ∀ μ,
      z₁ (linkEquiv (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1 y, μ)) =
        z₂ (linkEquiv (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1 y, μ)))
    (hQ : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (Q₁' * Q₁) (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) y) =
        (Q₂' * Q₂) (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) y))
    (hQP : ∀ k : {k // X₁ k ⊆ Z₁}, ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      (Q₁' * P₁ * Q₁) (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k.1) y) =
        (Q₂' * P₂ * Q₂) (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc (Φ k).1) y))
    (h₁ : (Fin (n + 1) → ZMod N₁) → Circle) (h₂ : (Fin (n + 1) → ZMod N₂) → Circle) (y : ℝ)
    (t t' : U) :
    blockedPropagatorC γ w ρ (ZMod.torusCast N₂) L ℓ₁ M sc Γ a b bL
        (z₂ * fun l ↦ (gaugeLinkField (ZMod.torusCast N₂) h₂ l : ℂ))
        (Q₂ * gaugeDiag (n := n) (s := s) h₂) ((gaugeDiag (n := n) (s := s) h₂)ᴴ * Q₂') P₂ X₂ Z₂ y
        (f₂ t) (f₂ t') =
      (star (h₂ (f₂ t).1.1 : ℂ) * h₁ (f₁ t).1.1) *
        blockedPropagatorC γ w ρ (ZMod.torusCast N₁) L ℓ₁ M sc Γ a b bL
          (z₁ * fun l ↦ (gaugeLinkField (ZMod.torusCast N₁) h₁ l : ℂ))
          (Q₁ * gaugeDiag (n := n) (s := s) h₁) ((gaugeDiag (n := n) (s := s) h₁)ᴴ * Q₁') P₁ X₁
          Z₁ y (f₁ t) (f₁ t') *
        (star (h₁ (f₁ t').1.1 : ℂ) * h₂ (f₂ t').1.1) := by
  have hS := congrFun (congrFun (submatrix_blockedPropagatorC_eq_of_chart γ w ρ hJw hNK₁ hNK₂ hdvd
    hodd hN3₁ hN3₂ hs hsc M Γ a b bL hR₁ hR₂ Φ hψ hZ hX hk hf₁ hf₂ hf hcut hz hQ hQP y) t) t'
  simp only [submatrix_apply] at hS
  rw [blockedPropagatorC_gauge γ w ρ (ZMod.torusCast N₁) L ℓ₁ M sc Γ h₁ a b bL z₁ Q₁
      Q₁' P₁ X₁ Z₁ (ZMod.torusCast_single N₁) y,
    blockedPropagatorC_gauge γ w ρ (ZMod.torusCast N₂) L ℓ₁ M sc Γ h₂ a b bL z₂ Q₂
      Q₂' P₂ X₂ Z₂ (ZMod.torusCast_single N₂) y]
  simp only [mul_diagonal, diagonal_conjTranspose, diagonal_mul, Pi.star_apply, hS]
  have key : ∀ x y S c c' : ℂ, c * star c = 1 → c' * star c' = 1 →
      x * S * y = x * c * (star c * S * c') * (star c' * y) := fun x y S c c' hc hc' ↦ by
    linear_combination (-(x * S * y)) * hc + (-(x * S * y * (c * star c))) * hc'
  have hcirc : ∀ z : Circle, (z : ℂ) * star (z : ℂ) = 1 := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]
  exact key _ _ _ _ _ (hcirc _) (hcirc _)

/-- **FBM1 Proposition 4.1, locality of `S_y(Z, A)` at complex data** (one torus, the case
`f₁ = f₂ = id` of `submatrix_blockedPropagatorC_eq_of_chart`): the polymer propagator of `Z`
reads the complex link field and the fine means `𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` only on the enlarged cubes
`W_k = cubeSites s K □_k^{~1}` of the cubes `k` with `X'_k ⊆ Z`. -/
theorem blockedPropagatorC_congr {N K : ℕ} [NeZero N] [NeZero K] (hNK : sc * K = N)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) (hN3 : 3 * sc + L * ℓ₁ ≤ N)
    (hsc : 4 * (L * ℓ₁) < sc) (M : ℝ) (Γ : Matrix s s ℂ) (a b bL : ℝ)
    {B₁ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    {z₁ z₂ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {Q₁ : Matrix (B₁ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₁' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₁ × s) ℂ}
    {P₁ : Matrix (B₁ × s) (B₁ × s) ℂ}
    {Q₂ : Matrix (B₂ × s) (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {Q₂' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) (B₂ × s) ℂ}
    {P₂ : Matrix (B₂ × s) (B₂ × s) ℂ}
    (hR₁ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₁' * Q₁) (Q₁' * P₁ * Q₁) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    (hR₂ : ∀ e x x', penaltyPiece (1 ⊗ₖ Γ) (Q₂' * Q₂) (Q₂' * P₂ * Q₂) e x x' ≠ 0 →
      ZMod.torusSupDist x.1.1 x'.1.1 ≤ L * ℓ₁)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (hagree : ∀ k, X' k ⊆ Z →
      (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → z₁ (linkEquiv (x, μ)) = z₂
          (linkEquiv (x, μ))) ∧
      ∀ i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s, i.1.1 ∈ cubeSites sc K
          (cubeNeighbours k) →
        j.1.1 ∈ cubeSites sc K (cubeNeighbours k) → (Q₁' * Q₁) i j = (Q₂' * Q₂) i j ∧
          (Q₁' * P₁ * Q₁) i j = (Q₂' * P₂ * Q₂) i j)
    (y : ℝ) :
    blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL z₁ Q₁ Q₁' P₁ X' Z y =
      blockedPropagatorC γ w ρ (ZMod.torusCast N) L ℓ₁ M sc Γ a b bL z₂ Q₂ Q₂' P₂ X' Z y := by
  have hs : 0 < sc := by omega
  obtain ⟨hJ₁, hJ₂⟩ := chartBounds_three_mul_div_two hdvd hodd
  have h := submatrix_blockedPropagatorC_eq_of_chart γ w ρ rfl hNK hNK hdvd hodd hN3 hN3 hs hsc M Γ
    a b bL hR₁
    hR₂
    (Φ := Equiv.refl {k // X' k ⊆ Z}) (ψ := id) (Set.injOn_id _) Finset.image_id
    (fun _ ↦ Finset.image_id.symm) (fun _ _ ↦ rfl) (f₁ := id) (f₂ := id) injective_id
    injective_id (fun _ _ _ _ ↦ Iff.rfl) (fun _ z _ ↦ ⟨z, rfl⟩)
    (fun k _ hy μ ↦ (hagree k.1 k.2).1 _ μ (chartSite_mem_cubeSites hNK hdvd hJ₁ hJ₂ hy))
    (fun k _ _ hx hy ↦
      ((hagree k.1 k.2).2 _ _ (chartSite_mem_cubeSites hNK hdvd hJ₁ hJ₂ hx)
          (chartSite_mem_cubeSites hNK hdvd hJ₁ hJ₂ hy)).1)
    (fun k _ _ hx hy ↦
      ((hagree k.1 k.2).2 _ _ (chartSite_mem_cubeSites hNK hdvd hJ₁ hJ₂ hx)
          (chartSite_mem_cubeSites hNK hdvd hJ₁ hJ₂ hy)).2) y
  simpa only [Matrix.submatrix_id_id] using h

end PropagatorVolume

end AffineSignedPerm
