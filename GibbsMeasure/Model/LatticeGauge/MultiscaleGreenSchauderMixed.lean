/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianLocalMixed
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGlobal
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDivergenceHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupFormValue
public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerGradient

/-!
# The Schauder step with a Hölder source

If `D* D v = t`, every covariant difference `∇_ν v` solves `D* D (∇_ν v) = ∇_ν t + [Δ_c, ∇_ν] v`
(`euclideanField_covariantLaplacian_covariantStep_mulVec_eq`). Read at each site `x` of a
multiscale geometry with the local Schauder bound at the scale of `x`, this bounds the second
covariant differences of a Green function on a source that is only Hölder.

* `exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift`: the local
  Schauder bound with a Hölder site source on every torus;
* `exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder`: its reading in the weighted
  spaces, `D w ∈ X_p` for `w ∈ X_{p+1}`, a Hölder `t ∈ Y_p`, `f ∈ Y_{p-1}` and
  `D* D w = (D t)(·, ν) + f`;
* `exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder`: the Schauder step
  for a Hölder source, `∇_μ ∇_ν G′ t ∈ X_p`, from the cell bounds of `G′` and `D G′`.

## References

* T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {n : ℕ}
  [NeZero n]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The covariant equation of a covariant difference**: if `D* D v = t`, then at every site
`(D* D)(∇_ν v) = (D t)(·, ν) + [Δ_c, ∇_ν] v`, `Δ_c = ∑_μ ∇_μᴴ ∇_μ`. -/
theorem euclideanField_covariantLaplacian_covariantStep_mulVec_eq
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ν : ι)
    (v t : (ι → ZMod n) × κ → ℂ)
    (hv : ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
      covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v = t) (y : ι → ZMod n) :
    euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
          (covariantStep (Pi.single · 1) U ν *ᵥ v)) y =
      euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
        euclideanField (((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
              covariantStep (Pi.single · 1) U μ) * covariantStep (Pi.single · 1) U ν -
            covariantStep (Pi.single · 1) U ν * ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
              covariantStep (Pi.single · 1) U μ) *ᵥ v) y := by
  rw [conjTranspose_covariantDiffMatrix_mul_self] at hv ⊢
  have key : ∀ (Δ S : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
      (u : (ι → ZMod n) × κ → ℂ), Δ *ᵥ (S *ᵥ u) = S *ᵥ (Δ *ᵥ u) + (Δ * S - S * Δ) *ᵥ u := by
    intro Δ S u
    rw [sub_mulVec, mulVec_mulVec, mulVec_mulVec]
    abel
  have h1 : euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) =
      euclideanField (covariantStep (Pi.single · 1) U ν *ᵥ t) y := by
    rw [covariantStep_mulVec_eq_torusDiffMatrix_mulVec]
    rfl
  have hadd := congrFun (map_add (euclideanFieldLinearMap (ι → ZMod n) κ)
    (covariantStep (Pi.single · 1) U ν *ᵥ t)
    (((∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ * covariantStep (Pi.single · 1) U μ) *
        covariantStep (Pi.single · 1) U ν -
      covariantStep (Pi.single · 1) U ν * ∑ μ, (covariantStep (Pi.single · 1) U μ)ᴴ *
        covariantStep (Pi.single · 1) U μ) *ᵥ v)) y
  rw [key _ (covariantStep (Pi.single · 1) U ν) v, hv, h1]
  exact hadd

/-- For `y` within `R ℓ(x)` of `x` (`ϱ ≥ 2 R L`),
`ℓ(y)^q e^{-λ D(y, c₀)} ≤ L^{|q|} e^{λ R L} ℓ(x)^q e^{-λ D(x, c₀)}`. -/
theorem layerScale_zpow_mul_exp_le_of_torusDist_le {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {ϱ R : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam)
    (c₀ x y : ι → ZMod n) (ht : torusDist x y ≤ R * layerScale L k Ω x) :
    layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) ≤
      (L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) *
        (layerScale L k Ω x ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) := by
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hxq := (zpow_pos (layerScale_pos (k := k) (Ω := Ω) hL1 x) q).le
  obtain ⟨h₁, h₂, hd⟩ := local_layers_radius hL1 hgeom.nested hsep hR hϱ ht
  have hs := layerScale_zpow_le_of_layer_le_add_one hL1 (by omega) h₂ q
  have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x y c₀
  have he2 : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) ≤
      Real.exp (lam * (R * L)) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith [mul_le_mul_of_nonneg_left hd hlam, mul_le_mul_of_nonneg_left htri hlam]
  calc _ ≤ ((L : ℝ) ^ q.natAbs * layerScale L k Ω x ^ q) *
        (Real.exp (lam * (R * L)) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))) :=
        mul_le_mul hs he2 (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

/-- A weighted bound read on a ball: if `‖u(y)‖ ≤ A ℓ(y)^q e^{-λ D(y, c₀)}` at every site, then
`‖u(y)‖ ≤ A L^{|q|} e^{λ R L} ℓ(x)^q e^{-λ D(x, c₀)}` within `R ℓ(x)` of `x` (`ϱ ≥ 2 R L`). -/
theorem norm_le_mul_zpow_mul_exp_of_torusDist_le {E : Type*} [SeminormedAddCommGroup E]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ : ι → ZMod n)
    {u : (ι → ZMod n) → E} {A : ℝ} (hA : 0 ≤ A)
    (hu : ∀ y, ‖u y‖ ≤
      A * layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    {x y : ι → ZMod n} (ht : torusDist x y ≤ R * layerScale L k Ω x) :
    ‖u y‖ ≤ A * ((L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) *
      (layerScale L k Ω x ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))) :=
  (hu y).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left
    (layerScale_zpow_mul_exp_le_of_torusDist_le hgeom hsep hR hϱ q hlam c₀ x y ht) hA))

/-- **A Hölder weight read on a ball**: within `R ℓ(x)` of `x` (`ϱ ≥ 2 R L`) and for
`0 < m ≤ ℓ(y)`, `A ℓ(y)^q (r / ℓ(y))^β e^{-λ D(y, c₀)}` is at most
`A L^{|q|} e^{λ R L} ℓ(x)^q e^{-λ D(x, c₀)} (r / m)^β`. -/
theorem mul_layerScale_zpow_mul_div_rpow_mul_exp_le_of_torusDist_le {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (q : ℤ) {lam : ℝ} (hlam : 0 ≤ lam) (c₀ x y : ι → ZMod n)
    (ht : torusDist x y ≤ R * layerScale L k Ω x) {A r β m : ℝ} (hA : 0 ≤ A) (hr : 0 ≤ r)
    (hβ : 0 ≤ β) (hm : 0 < m) (hmy : m ≤ layerScale L k Ω y) :
    A * layerScale L k Ω y ^ q * (r / layerScale L k Ω y) ^ β *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) ≤
      A * ((L : ℝ) ^ q.natAbs * Real.exp (lam * (R * L)) *
        (layerScale L k Ω x ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))) *
          (r / m) ^ β := by
  have hy0 := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le y
  have hb := layerScale_zpow_mul_exp_le_of_torusDist_le hgeom hsep hR hϱ q hlam c₀ x y ht
  have h0 : 0 ≤ layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) :=
    mul_nonneg (zpow_pos hy0 q).le (Real.exp_pos _).le
  have hdiv : (r / layerScale L k Ω y) ^ β ≤ (r / m) ^ β :=
    Real.rpow_le_rpow (div_nonneg hr hy0.le) (div_le_div_of_nonneg_left hr hm hmy) hβ
  calc A * layerScale L k Ω y ^ q * (r / layerScale L k Ω y) ^ β *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)) =
      A * (layerScale L k Ω y ^ q * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀))) *
        (r / layerScale L k Ω y) ^ β := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hb hA) hdiv
        (Real.rpow_nonneg (div_nonneg hr hy0.le) β) (mul_nonneg hA (h0.trans hb))

/-- **The covariant difference at a site of layer at most `1`**: if
`‖w(y)‖ ≤ A ℓ(y)^{p+1} e^{-λ D(y, c₀)}` at every site, `R ≥ 1` and `ϱ ≥ 2 R L`, then at a site of
layer at most `1`, `‖(D w)(x, μ)‖ ≤ 2 L^{|p|+2} e^{λ R L} A ℓ(x)^p e^{-λ D(x, c₀)}`. -/
theorem norm_covariantDiff_le_zpow_of_layer_le_one {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {ϱ R : ℝ} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hR : 1 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (w : (ι → ZMod n) × κ → ℂ) (p : ℤ) {lam A : ℝ} (hlam : 0 ≤ lam) (hA : 0 ≤ A)
    (c₀ : ι → ZMod n)
    (hw : ∀ y, ‖euclideanField w y‖ ≤
      A * layerScale L k Ω y ^ (p + 1) * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    {x : ι → ZMod n} (hx : layer k Ω x ≤ 1) (μ : ι) :
    ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w) (x, μ)‖ ≤
      2 * ((L : ℝ) ^ (p.natAbs + 2) * Real.exp (lam * (R * L)) * A *
        (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)))) := by
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓ0 := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  have hℓL : layerScale L k Ω x ≤ L := by
    unfold layerScale
    exact (pow_le_pow_right₀ hL1' hx).trans_eq (pow_one _)
  have h1 := norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep (by linarith) hϱ (p + 1) hlam
    c₀ hA hw ((torusDist_add_single_le x μ).trans
      (one_le_mul_of_one_le_of_one_le hR (one_le_layerScale hgeom.one_le x)))
  have hD : ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
      (x, μ)‖ ≤ ‖euclideanField w (x + Pi.single μ 1)‖ + ‖euclideanField w x‖ :=
    (congrArg norm (euclideanField_torusDiffMatrix_mulVec U w x μ)).trans_le
      ((norm_sub_le _ _).trans (add_le_add (Unitary.norm_map _ _).le le_rfl))
  have hΛ1 : (L : ℝ) ^ (p + 1).natAbs * L ≤ (L : ℝ) ^ (p.natAbs + 2) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL1' (by have := Int.natAbs_add_le p 1; omega)
  have hΛ2 : (L : ℝ) ≤ (L : ℝ) ^ (p.natAbs + 2) :=
    (pow_one (L : ℝ)).symm.trans_le (pow_le_pow_right₀ hL1' (by omega))
  have hE1 : 1 ≤ Real.exp (lam * (R * L)) :=
    Real.one_le_exp (mul_nonneg hlam (mul_nonneg (by linarith) (Nat.cast_nonneg L)))
  have he := (Real.exp_pos (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀))).le
  have h0 := hw x
  rw [zpow_add_one₀ hℓ0.ne'] at h0 h1
  have hAPe : 0 ≤ A * layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
    mul_nonneg (mul_nonneg hA (zpow_pos hℓ0 p).le) he
  refine hD.trans ?_
  generalize Real.exp (lam * (R * L)) = E at hE1 h1 ⊢
  generalize Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω x c₀)) = e at he hAPe h0 h1 ⊢
  have hE0 : 0 ≤ E := by linarith
  have k1 : A * ((L : ℝ) ^ (p + 1).natAbs * E *
      (layerScale L k Ω x ^ p * layerScale L k Ω x * e)) ≤
      A * layerScale L k Ω x ^ p * e * ((L : ℝ) ^ (p.natAbs + 2) * E) := by
    calc _ = A * layerScale L k Ω x ^ p * e * E *
          ((L : ℝ) ^ (p + 1).natAbs * layerScale L k Ω x) := by ring
      _ ≤ A * layerScale L k Ω x ^ p * e * E * ((L : ℝ) ^ (p + 1).natAbs * L) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hℓL
            (pow_nonneg (Nat.cast_nonneg L) _)) (mul_nonneg hAPe hE0)
      _ ≤ A * layerScale L k Ω x ^ p * e * E * (L : ℝ) ^ (p.natAbs + 2) :=
          mul_le_mul_of_nonneg_left hΛ1 (mul_nonneg hAPe hE0)
      _ = _ := by ring
  have k0 : A * (layerScale L k Ω x ^ p * layerScale L k Ω x) * e ≤
      A * layerScale L k Ω x ^ p * e * ((L : ℝ) ^ (p.natAbs + 2) * E) := by
    calc _ = A * layerScale L k Ω x ^ p * e * layerScale L k Ω x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hℓL.trans (hΛ2.trans
          (le_mul_of_one_le_right (pow_nonneg (Nat.cast_nonneg L) _) hE1))) hAPe
  calc _ ≤ _ := add_le_add h1 h0
    _ ≤ _ := add_le_add k1 k0
    _ = _ := by ring

/-- The weighted reading of the local Schauder bound, as real algebra: for `ℓ = m L`, `L ≥ 1`,
`C (W / m + T + T_H + m F)` with `W = A_w L^{|p+1|} E ℓ^{p+1} e`, `T = A L^{|p|} E ℓ^p e`,
`T_H = A₁ L^{|p|} E ℓ^p e` and `F = A_f L^{|p-1|} E ℓ^{p-1} e` is at most
`C L^{|p|+2} E (A_w + A + A₁ + A_f) ℓ^p e`. -/
theorem localMixedBound_zpow_le {C m L ℓ E e Aw A A₁ Af : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hL : 1 ≤ L) (hmL : m * L = ℓ) (hE : 0 ≤ E) (he : 0 ≤ e) (hAw : 0 ≤ Aw) (hA : 0 ≤ A)
    (hA₁ : 0 ≤ A₁) (hAf : 0 ≤ Af) (p : ℤ) :
    C * (Aw * (L ^ (p + 1).natAbs * E * (ℓ ^ (p + 1) * e)) / m +
        A * (L ^ p.natAbs * E * (ℓ ^ p * e)) + A₁ * (L ^ p.natAbs * E * (ℓ ^ p * e)) +
        m * (Af * (L ^ (p - 1).natAbs * E * (ℓ ^ (p - 1) * e)))) ≤
      C * (L ^ (p.natAbs + 2) * E * (Aw + A + A₁ + Af) * (ℓ ^ p * e)) := by
  have hL0 : 0 < L := by linarith
  have hℓ : 0 < ℓ := by
    rw [← hmL]
    exact mul_pos hm hL0
  have hX : 0 ≤ E * (ℓ ^ p * e) := mul_nonneg hE (mul_nonneg (zpow_pos hℓ p).le he)
  have h1 : L ^ (p + 1).natAbs * L ≤ L ^ (p.natAbs + 2) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ hL (by have := Int.natAbs_add_le p 1; omega)
  have h2 : L ^ p.natAbs ≤ L ^ (p.natAbs + 2) := pow_le_pow_right₀ hL (by omega)
  have h3 : L ^ (p - 1).natAbs ≤ L ^ (p.natAbs + 2) :=
    pow_le_pow_right₀ hL (by have := Int.natAbs_sub_le p 1; omega)
  have eW : Aw * (L ^ (p + 1).natAbs * E * (ℓ ^ (p + 1) * e)) / m =
      Aw * (L ^ (p + 1).natAbs * L) * (E * (ℓ ^ p * e)) := by
    rw [zpow_add_one₀ hℓ.ne', div_eq_iff hm.ne', ← hmL]
    ring
  have eF : m * (Af * (L ^ (p - 1).natAbs * E * (ℓ ^ (p - 1) * e))) =
      Af * L ^ (p - 1).natAbs * (E * (ℓ ^ p * e)) * (m / ℓ) := by
    rw [zpow_sub_one₀ hℓ.ne']
    ring
  have hmℓ : m / ℓ ≤ 1 := (div_le_one hℓ).2 (by
    rw [← hmL]
    exact le_mul_of_one_le_right hm.le hL)
  have k1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hAw) hX
  have k2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA) hX
  have k3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hA₁) hX
  have k4 : Af * L ^ (p - 1).natAbs * (E * (ℓ ^ p * e)) * (m / ℓ) ≤
      Af * L ^ (p.natAbs + 2) * (E * (ℓ ^ p * e)) :=
    (mul_le_of_le_one_right (mul_nonneg (mul_nonneg hAf (pow_nonneg hL0.le _)) hX) hmℓ).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 hAf) hX)
  rw [eW, eF]
  refine mul_le_mul_of_nonneg_left ?_ hC
  linarith [k1, k2, k3, k4]

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

section Holder

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

open Abelian in
/-- **The local Schauder bound with a Hölder site source, on every torus**: the bound of
`exists_norm_covariantDiff_le_of_covariantLaplacian_eq_covariantDiff_holder` without its lower bound
on the side `n` of the torus, with the same constants and premises. Proof: the periodic cover
`(ℤ/N)^ι → (ℤ/n)^ι` of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette_lift`; the
bound is read at a lift of `x₀`, and every premise pulls back at the same radius. -/
theorem exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν -
            (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (W T TH F : ℝ), 0 ≤ TH →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
        euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1 →
        ‖euclideanField w y‖ ≤ W) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 →
        ‖euclideanField t y‖ ≤ T) →
      (∀ y, torusDist x₀ y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m →
        ‖f y‖ ≤ F) →
      (∀ y (q : List (ι × Bool)), torusDist x₀ y ≤ 4 * Fintype.card ι * m + 1 →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q) ≤
          4 * Fintype.card ι * m + 1 → (q.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤ TH * ((q.length : ℝ) / m) ^ β) →
      ∀ μ, ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w)
        (x₀, μ)‖ ≤ C * (W / m + T + TH + m * F) := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_covariantDiff_le_of_covariantLaplacian_eq_covariantDiff_holder (κ := κ) (ι := ι)
  refine ⟨ε₀, hε₀, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H₀ β hβ0 hβ1
  refine ⟨C, hC, fun n _ m hm x₀ U ε hε0 hε hU w t f ν W T TH F hTH heq hw ht hf hHt μ ↦ ?_⟩
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  obtain ⟨N, hnN, hKN, hdvd⟩ : ∃ N : ℕ, n < N ∧
      2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 4 ≤ N ∧ n ∣ N := by
    generalize 2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 4 = K
    exact ⟨n * (K + 2), by nlinarith, by nlinarith, dvd_mul_right n _⟩
  have : NeZero N := ⟨by omega⟩
  obtain ⟨x₀', hx₀'⟩ := exists_torusReduce_eq hdvd x₀
  subst hx₀'
  have hd : ∀ y : ι → ZMod N,
      torusDist (torusReduce ι hdvd x₀') (torusReduce ι hdvd y) ≤ torusDist x₀' y :=
    fun y ↦ torusDist_torusReduce_le hdvd x₀' y
  rw [← euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
    (fun μ ↦ torusReduce_single hdvd μ) U w x₀' μ]
  refine H N m hm hKN x₀' (fun l ↦ U ⟨torusReduce ι hdvd l.site, l.dir⟩) ε hε0 hε ?_
    (fun s ↦ w (torusReduce ι hdvd s.1, s.2)) (fun s ↦ t (torusReduce ι hdvd s.1, s.2))
    (fun y ↦ f (torusReduce ι hdvd y)) ν W T TH F hTH ?_ ?_ ?_ ?_ ?_ μ
  · intro p hp
    rw [plaquetteHolonomy_comp_map (torusReduce ι hdvd) (fun μ ↦ torusReduce_single hdvd μ) U p]
    refine hU _ ?_
    have hc := inCornerBox_torusReduce hdvd hp
    have e : torusReduce ι hdvd
        (fun ν ↦ x₀' ν - (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) :
          ZMod N)) =
        fun ν ↦ torusReduce ι hdvd x₀' ν -
          (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n) := by
      funext ν
      rw [torusReduce_apply, map_sub, map_natCast, ← torusReduce_apply]
    rwa [e] at hc
  · intro y hy
    rw [covariantLaplacian_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U w, euclideanField_comp (torusReduce ι hdvd) _ y,
      euclideanField_covariantDiffMatrix_comp_map_mulVec (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U t y ν]
    exact heq _ ((hd y).trans hy)
  · intro y hy
    change ‖euclideanField w (torusReduce ι hdvd y)‖ ≤ W
    exact hw _ ((hd y).trans hy)
  · intro y hy
    change ‖euclideanField t (torusReduce ι hdvd y)‖ ≤ T
    exact ht _ ((hd y).trans hy)
  · exact fun y hy ↦ hf _ ((hd y).trans hy)
  · intro y q hy hq hql
    have h1 : torusReduce ι hdvd (pathEnd (Pi.single · 1 : ι → ι → ZMod N) y q) =
        pathEnd (Pi.single · 1 : ι → ι → ZMod n) (torusReduce ι hdvd y) q := by
      rw [map_pathEnd, show (⇑(torusReduce ι hdvd) ∘ (Pi.single · 1 : ι → ι → ZMod N)) =
        (Pi.single · 1 : ι → ι → ZMod n) from funext fun μ ↦ torusReduce_single hdvd μ]
    have hq' : torusDist (torusReduce ι hdvd x₀')
        (pathEnd (Pi.single · 1 : ι → ι → ZMod n) (torusReduce ι hdvd y) q) ≤
          4 * Fintype.card ι * m + 1 := by
      rw [← h1]
      exact (hd _).trans hq
    exact (congrArg norm (pathHolonomy_comp_map_apply_sub (e := (Pi.single · 1 : ι → ι → ZMod n))
      (e' := (Pi.single · 1 : ι → ι → ZMod N)) (torusReduce ι hdvd)
      (fun μ ↦ torusReduce_single hdvd μ) U (euclideanField t) y q)).trans_le
      (hHt _ q ((hd y).trans hy) hq' hql)

/-- **The local Schauder bound in the weighted spaces, at layer at least `2`**: there are `ε₀ > 0`
and, for every `0 < β < 1`, a constant `C` (from `d`, `κ`, `β`) such that on a multiscale geometry
separated at `ϱ ≥ 2 r₀ L`, `r₀ = d (3 (d (4 d + 3) + 6) + 2)`, with the plaquettes based in `Ω 1`
within `α ℓ(p)⁻²` of `1` (`α ≤ ε₀`), if `D* D w = (D t)(·, ν) + f` with `w ∈ X_{p+1}`, `t ∈ Y_p`,
`f ∈ Y_{p-1}` (norms `A_w`, `A`, `A_f`) and the transported differences of `t` along words of
length at most `ℓ(y)` from `y` are at most `A₁ ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D(y, c₀)}`, then
`‖(D w)(x, μ)‖ ≤ C L^{|p|+2} e^{λ r₀ L} (A_w + A + A₁ + A_f) ℓ(x)^p e^{-λ D(x, c₀)}` at every site
of layer at least `2`. Proof: the local bound on every torus at the scale `ℓ(x) / L`. -/
theorem exists_norm_covariantDiff_le_zpow_of_holder_of_two_le_layer
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (L k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ), IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α : ℝ), 0 ≤ α → α ≤ ε₀ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι, pl.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale L k Ω pl.site ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (p : ℤ) (lam : ℝ)
        (c₀ : ι → ZMod n) (Aw A A₁ Af : ℝ), 0 ≤ lam → 0 ≤ Aw → 0 ≤ A → 0 ≤ A₁ → 0 ≤ Af →
      (∀ y, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, ‖euclideanField w y‖ ≤ Aw * layerScale L k Ω y ^ (p + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖f y‖ ≤ Af * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod n) (μ : ι), 2 ≤ layer k Ω x →
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w) (x, μ)‖ ≤
        C * ((L : ℝ) ^ (p.natAbs + 2) * Real.exp (lam *
            ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
              L)) * (Aw + A + A₁ + Af) *
          (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)))) := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift
      (κ := κ) (ι := ι)
  refine ⟨ε₀, hε₀, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H₀ β hβ0 hβ1
  refine ⟨C, hC, fun n _ L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU w t f ν p lam c₀ Aw A A₁ Af hlam
    hAw hA hA₁ hAf heq hw ht hf hH x μ hx ↦ ?_⟩
  have hL1 : 1 ≤ L := hgeom.one_le
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hr₀ : (0 : ℝ) ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) := by positivity
  obtain ⟨m, hm_def⟩ : ∃ m : ℕ, m = L ^ (layer k Ω x - 1) := ⟨_, rfl⟩
  have hm : 1 ≤ m := by
    rw [hm_def]
    exact Nat.one_le_pow _ _ hL1
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hmL : (m : ℝ) * L = layerScale L k Ω x := by
    rw [hm_def, layerScale, Nat.cast_pow, ← pow_succ,
      Nat.sub_add_cancel (by omega : 1 ≤ layer k Ω x)]
  have hℓ0 : 0 < layerScale L k Ω x := layerScale_pos hL1 x
  have hℓ1 : 1 ≤ layerScale L k Ω x := one_le_layerScale hL1 x
  have hmℓ : (m : ℝ) ≤ layerScale L k Ω x := by
    rw [← hmL]
    exact le_mul_of_one_le_right hm0.le hL1'
  have hball : ∀ y, torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 →
      torusDist x y ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
          layerScale L k Ω x := by
    intro y hy
    have hd2 : (1 : ℝ) ≤ Fintype.card ι * Fintype.card ι := one_le_mul_of_one_le_of_one_le hd1 hd1
    have hd3 : (1 : ℝ) ≤ Fintype.card ι * (Fintype.card ι * Fintype.card ι) :=
      one_le_mul_of_one_le_of_one_le hd1 hd2
    have h1 := mul_le_mul_of_nonneg_left hmℓ
      (by positivity : (0 : ℝ) ≤ Fintype.card ι * (4 * Fintype.card ι + 3) + 1)
    have h2 : (Fintype.card ι : ℝ) * (4 * Fintype.card ι + 3) + 3 ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) := by
      linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hℓ0.le
    linarith
  have hK : (Fintype.card ι : ℝ) *
      (3 * (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ℝ) + 2) ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
        layerScale L k Ω x := by
    push_cast
    have h1 := mul_le_mul_of_nonneg_left hmℓ (by positivity :
      (0 : ℝ) ≤ 3 * Fintype.card ι * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6))
    have h2 := mul_le_mul_of_nonneg_left hℓ1 (by positivity : (0 : ℝ) ≤ 2 * Fintype.card ι)
    linarith
  have hplaq : ∀ pl : LatticePlaquette (ι → ZMod n) ι,
      pl.InCornerBox (fun ν' ↦ x ν' -
          (((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m : ℕ) : ZMod n))
        (2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * m) + 2) →
      ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        α / m ^ 2 := by
    intro pl hpl
    refine (norm_plaquetteHolonomy_sub_one_le_of_inCornerBox_of_two_le_layer hL1 hgeom.nested
      hsep hr₀ hϱ hx hK hα0 hU hpl).trans_eq ?_
    rw [div_eq_div_iff (pow_pos hℓ0 2).ne' (pow_pos hm0 2).ne', ← hmL]
    ring
  have h4m : 4 * (Fintype.card ι : ℝ) * m + 1 ≤
      (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2 := by
    have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)
      (by linarith : (0 : ℝ) ≤ 4 * Fintype.card ι - 1)) hm0.le
    linarith
  have hmy : ∀ y, torusDist x y ≤
      Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
        layerScale L k Ω x → (m : ℝ) ≤ layerScale L k Ω y := by
    intro y hy
    have h := (local_layers_radius hL1 hgeom.nested hsep hr₀ hϱ hy).1
    have h2 : layerScale L k Ω x ≤ L * layerScale L k Ω y :=
      layerScale_le_mul (x := y) (y := x) hL1 (by omega)
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < L)
    rw [hmL, mul_comm (layerScale L k Ω y)]
    exact h2
  have hwb := fun y
      (hy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 1) ↦
    norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ (p + 1) hlam c₀ hAw hw
      (hball y (by linarith))
  have htb := fun y
      (hy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m + 2) ↦
    norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ p hlam c₀ hA ht (hball y hy)
  have hfb := fun y
      (hy : torusDist x y ≤ (Fintype.card ι * (4 * Fintype.card ι + 3) + 1) * m) ↦
    norm_le_mul_zpow_mul_exp_of_torusDist_le hgeom hsep hr₀ hϱ (p - 1) hlam c₀ hAf hf
      (hball y (by linarith))
  have hHb := fun y (q : List (ι × Bool)) (hy : torusDist x y ≤ 4 * Fintype.card ι * m + 1)
      (_ : torusDist x (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q) ≤
        4 * Fintype.card ι * m + 1) (hq : (q.length : ℝ) ≤ m) ↦
    (hH y q (hq.trans (hmy y (hball y (hy.trans h4m))))).trans
      (mul_layerScale_zpow_mul_div_rpow_mul_exp_le_of_torusDist_le hgeom hsep hr₀ hϱ p hlam c₀
        x y (hball y (hy.trans h4m)) hA₁ (Nat.cast_nonneg _) hβ0.le hm0
        (hmy y (hball y (hy.trans h4m))))
  refine (H n m hm x U α hα0 hα hplaq w t f ν _ _ _ _ ?_ (fun y _ ↦ heq y) hwb htb hfb hHb
    μ).trans ?_
  · have := zpow_pos hℓ0 p
    positivity
  · exact localMixedBound_zpow_le hC hm0 hL1' hmL (Real.exp_pos _).le (Real.exp_pos _).le hAw hA
      hA₁ hAf p

/-- **The local Schauder bound in the weighted spaces**: the bound of
`exists_norm_covariantDiff_le_zpow_of_holder_of_two_le_layer` at every site,
with the constant `C + 2` (`norm_covariantDiff_le_zpow_of_layer_le_one` at the sites of layer at
most `1`). -/
theorem exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder [Nonempty ι] :
    ∃ ε₀ > 0, ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (L k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ), IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α : ℝ), 0 ≤ α → α ≤ ε₀ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι, pl.site ∈ Ω 1 →
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale L k Ω pl.site ^ 2) →
      ∀ (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (ν : ι) (p : ℤ) (lam : ℝ)
        (c₀ : ι → ZMod n) (Aw A A₁ Af : ℝ), 0 ≤ lam → 0 ≤ Aw → 0 ≤ A → 0 ≤ A₁ → 0 ≤ Af →
      (∀ y, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) →
      (∀ y, ‖euclideanField w y‖ ≤ Aw * layerScale L k Ω y ^ (p + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y, ‖f y‖ ≤ Af * layerScale L k Ω y ^ (p - 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ∀ (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ w) (x, μ)‖ ≤
        C * ((L : ℝ) ^ (p.natAbs + 2) * Real.exp (lam *
            ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
              L)) * (Aw + A + A₁ + Af) *
          (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)))) := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_covariantDiff_le_zpow_of_holder_of_two_le_layer
      (κ := κ) (ι := ι)
  refine ⟨ε₀, hε₀, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H₀ β hβ0 hβ1
  refine ⟨C + 2, by positivity, fun n _ L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU w t f ν p lam c₀ Aw
    A A₁ Af hlam hAw hA hA₁ hAf heq hw ht hf hH x μ ↦ ?_⟩
  have hℓ0 := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le x
  rcases le_or_gt 2 (layer k Ω x) with hx | hx
  · exact (H n L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU w t f ν p lam c₀ Aw A A₁ Af hlam hAw hA hA₁
      hAf heq hw ht hf hH x μ hx).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
    have h0 : (0 : ℝ) ≤ Fintype.card ι * (4 * Fintype.card ι + 3) := by positivity
    have hr1 : (1 : ℝ) ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) :=
      one_le_mul_of_one_le_of_one_le hd1 (by linarith)
    have key : ∀ X Y : ℝ, 0 ≤ X → 0 ≤ Y →
        2 * (X * Aw * Y) ≤ (C + 2) * (X * (Aw + A + A₁ + Af) * Y) := fun X Y hX hY ↦
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by linarith) hX) hY) zero_le_two).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (norm_covariantDiff_le_zpow_of_layer_le_one hgeom hsep hr1 hϱ U w p hlam hAw c₀ hw
      (by omega) μ).trans (key _ _ (by positivity) (by positivity))

/-- **The Schauder step for a Hölder source**: there are `ε₀ > 0` and, for every `0 < β < 1`, a
constant `C` such that on a multiscale geometry separated at `ϱ ≥ 2 r₀ L`,
`r₀ = d (3 (d (4 d + 3) + 6) + 2)`, at a field with `‖U(∂p) - 1‖ ≤ α ℓ(p)⁻²`,
`‖(D⋆ ∂U)(l)‖ ≤ α ℓ(l)⁻³` (`α ≤ ε₀`), for every matrix `G′` with the cell bounds of CMP 99 (3.42)
for `G′` and `D G′` and every source `t ∈ Y_p` (norm `A`) with `D* D G′ t = t` whose transported
differences along words of length at most `ℓ(y)` are at most `A₁ ℓ(y)^p (|q| / ℓ(y))^β e^{-λ D}`,
`‖(∇_μ ∇_ν G′ t)(x)‖ ≤ C L^{|p|+2} e^{λ r₀ L} (C_w + A + A₁ + C_f) ℓ(x)^p e^{-λ D(x, c₀)}`, with
`C_w` the `X_{p+1}` norm of `∇ G′ t` from the cell bounds and `C_f` the `Y_{p-1}` norm of the
commutator `[Δ_c, ∇_ν] G′ t`. No norm of `∇ t` is read. Proof:
`euclideanField_covariantLaplacian_covariantStep_mulVec_eq` and
`exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder`. -/
theorem exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder
    [Nonempty ι] :
    ∃ ε₀ > 0, ∀ β : ℝ, 0 < β → β < 1 → ∃ C ≥ 0, ∀ (n : ℕ) [NeZero n] (L k : ℕ)
      (Ω : ℕ → Finset (ι → ZMod n)) (ϱ : ℝ), IsMultiscaleGeometry L k Ω →
      2 * ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2)) *
        L ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (α : ℝ), 0 ≤ α → α ≤ ε₀ →
      (∀ pl : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U pl : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          α / layerScale L k Ω pl.site ^ 2) →
      (∀ l : LatticeLink (ι → ZMod n) ι,
        ‖plaquetteDivergence (Pi.single · 1) 1 U l‖ ≤ α / layerScale L k Ω l.site ^ 3) →
      ∀ (G' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (B₁ δ' : ℝ), 0 ≤ B₁ →
      (∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
        (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
        (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ x : ι → ZMod n,
        ‖euclideanField (G' *ᵥ g) x‖ ≤ B₁ * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀) →
      (∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
        (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
        (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ (x : ι → ZMod n) (μ : ι),
        ‖euclideanField (torusDiffMatrix U *ᵥ (G' *ᵥ g)) (x, μ)‖ ≤ B₁ * layerScale L k Ω x *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x)) *
            m₀) →
      ∀ (p : ℤ) (lam b : ℝ), 0 ≤ lam → 0 < b →
      (p.natAbs : ℝ) * Real.log L ≤ (δ' - lam - b) * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ b / 2 * (ϱ - 1) →
      ∀ (c₀ : ι → ZMod n) (t : (ι → ZMod n) × κ → ℂ) (A A₁ : ℝ), 0 ≤ A → 0 ≤ A₁ →
      (∀ y, ‖euclideanField t y‖ ≤ A * layerScale L k Ω y ^ p *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ layerScale L k Ω y →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤
        A₁ * layerScale L k Ω y ^ p * ((q.length : ℝ) / layerScale L k Ω y) ^ β *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀))) →
      ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ (G' *ᵥ t) = t →
      ∀ (ν : ι) (x : ι → ZMod n) (μ : ι),
      ‖euclideanField (torusDiffMatrix U *ᵥ (covariantStep (Pi.single · 1) U ν *ᵥ (G' *ᵥ t)))
          (x, μ)‖ ≤
        C * ((L : ℝ) ^ (p.natAbs + 2) * Real.exp (lam *
            ((Fintype.card ι : ℝ) * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) *
              L)) *
          (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
              layerSumConst (Fintype.card ι) L b * A + A + A₁ +
            ((α + 2 * Fintype.card ι * α ^ 2 * (L : ℝ) ^ 4) *
                ((L : ℝ) ^ (p + 2).natAbs *
                  Real.exp ((p + 2).natAbs * (Real.log L / (ϱ - 1)) + lam)) *
                (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
                  layerSumConst (Fintype.card ι) L b * A) +
              Fintype.card ι * α * (L : ℝ) ^ 2 *
                ((L : ℝ) ^ (p + 1).natAbs *
                    Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam) +
                  ((L : ℝ) ^ (p + 1).natAbs *
                    Real.exp ((p + 1).natAbs * (Real.log L / (ϱ - 1)) + lam)) ^ 2) *
                (B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
                  layerSumConst (Fintype.card ι) L b * A))) *
          (layerScale L k Ω x ^ p * Real.exp (-(lam * layerDist (SimpleGraph.addCayley
            (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x c₀)))) := by
  obtain ⟨ε₀, hε₀, H₀⟩ :=
    exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder (κ := κ) (ι := ι)
  refine ⟨ε₀, hε₀, fun β hβ0 hβ1 ↦ ?_⟩
  obtain ⟨C, hC, H⟩ := H₀ β hβ0 hβ1
  refine ⟨C, hC, fun n _ L k Ω ϱ hgeom hϱ hsep U α hα0 hα hU hdiv G' B₁ δ' hB₁ hG hD p lam b
    hlam hb hrate hsum c₀ t A A₁ hA hA₁ ht hH hΔ ν x μ ↦ ?_⟩
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hL1' : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hϱ1 : 1 < ϱ := by
    have h0 : (0 : ℝ) ≤ Fintype.card ι * (4 * Fintype.card ι + 3) := by positivity
    have h1 : (1 : ℝ) ≤
        Fintype.card ι * (3 * (Fintype.card ι * (4 * Fintype.card ι + 3) + 6) + 2) :=
      one_le_mul_of_one_le_of_one_le hd1 (by linarith)
    have h2 := mul_le_mul h1 hL1' zero_le_one (by linarith)
    linarith
  have hS := layerSumConst_nonneg (Fintype.card ι) L b
  have hbr : ∀ (v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) (μ' : ι),
      euclideanField (torusDiffMatrix U *ᵥ v) (y, μ') =
        euclideanField (covariantStep (Pi.single · 1) U μ' *ᵥ v) y := fun v y μ' ↦
    (euclideanField_torusDiffMatrix_mulVec U v y μ').trans
      (euclideanField_covariantStep_mulVec (Pi.single · 1) U μ' v y).symm
  have hTv : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ z : ι → ZMod n,
        ‖(euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) g z‖ ≤
          B₁ * layerScale L k Ω z ^ (2 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀ := fun c hc g m₀ hgc hgm z ↦ by
    have h := hG c hc g m₀ hgc hgm z
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, zpow_ofNat] using h
  have hTd : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ l : (ι → ZMod n) × ι,
        ‖(euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
          G'.mulVecLin) g l‖ ≤
          B₁ * layerScale L k Ω l.1 ^ (1 : ℤ) *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
              l.1)) * m₀ := fun c hc g m₀ hgc hgm l ↦ by
    have h := hD c hc g m₀ hgc hgm l.1 l.2
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply, _root_.zpow_one, Prod.mk.eta] using h
  have hCA : 0 ≤ B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L b * A := by positivity
  have hv : ∀ y, ‖euclideanField (G' *ᵥ t) y‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ (p + 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)) := fun y ↦ by
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
      (euclideanFieldLinearMap (ι → ZMod n) κ ∘ₗ G'.mulVecLin) (fun z ↦ z) hB₁ hTv p hlam hb
      hrate hsum c₀ t hA ht y
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hdv : ∀ y μ', ‖euclideanField (covariantStep (Pi.single · 1) U μ' *ᵥ (G' *ᵥ t)) y‖ ≤
      B₁ * (L : ℝ) ^ p.natAbs * Real.exp ((2 * lam + b) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L b * A * layerScale L k Ω y ^ (p + 1) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω y c₀)) := fun y μ' ↦ by
    have h := norm_apply_le_of_forall_cell_zpow hgeom hsep hϱ1
      (euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ (torusDiffMatrix U).mulVecLin ∘ₗ
        G'.mulVecLin) Prod.fst hB₁ hTd p hlam hb hrate hsum c₀ t hA ht (y, μ')
    rw [← hbr]
    simpa only [LinearMap.coe_comp, Function.comp_apply, euclideanFieldLinearMap_apply,
      Matrix.mulVecLin_apply] using h
  have hcomm := fun y ↦ norm_euclideanField_covariantLaplacian_comm_le_zpow_of_plaquette hgeom
    hϱ1 hsep hα0 hU hdiv p hlam c₀ _ hCA hCA hv hdv ν y
  refine H n L k Ω ϱ hgeom hϱ hsep U α hα0 hα (fun pl _ ↦ hU pl) _ t _ ν p lam c₀ _ A A₁ _ hlam
    hCA hA hA₁ ?_ (fun y ↦ euclideanField_covariantLaplacian_covariantStep_mulVec_eq U ν
      (G' *ᵥ t) t hΔ y) (fun y ↦ hdv y ν) ht hcomm hH x μ
  positivity

/-- **The premises of the local Schauder bound with a Hölder site source hold together at a curved
field** (those of `exists_norm_covariantDiff_le_of_covariantLaplacian_eq_covariantDiff_holder` and
`exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift` at `m = 1`, at every site): for
`ε₀ > 0`, `β ≥ 0` and directions `μ₀ < ν₀` there are a torus above the size bound, the constant
curvature field `U` of one flux quantum in the plane `(μ₀, ν₀)`, with every plaquette within
`ε ≤ ε₀` of `1` and its plaquette at the origin not `1`, the unit vector `w = t` at the origin,
`f = D* D w - (D t)(·, ν)` and constants `W`, `T`, `T_H`, `F`. Exercises: (i) premise
satisfiability; (iii) non-degeneracy (the curvature and `w ≠ 0` are conjuncts). -/
theorem exists_covariantLaplacian_eq_covariantDiff_holder_premises [Nonempty κ] {μ₀ ν₀ : ι}
    (hμν : μ₀ < ν₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) {β : ℝ} (hβ : 0 ≤ β) (ν : ι) :
    ∃ (n : ℕ) (_ : NeZero n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ)
      (w t : (ι → ZMod n) × κ → ℂ) (f : (ι → ZMod n) → 𝔼) (W T TH F : ℝ),
      2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * 1) + 4 ≤ n ∧
      0 ≤ ε ∧ ε ≤ ε₀ ∧
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / ((1 : ℕ) : ℝ) ^ 2) ∧ 0 ≤ TH ∧
      (∀ y, euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ w) y =
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ t) (y, ν) +
          f y) ∧
      (∀ y, ‖euclideanField w y‖ ≤ W) ∧ (∀ y, ‖euclideanField t y‖ ≤ T) ∧ (∀ y, ‖f y‖ ≤ F) ∧
      (∀ y (q : List (ι × Bool)), (q.length : ℝ) ≤ ((1 : ℕ) : ℝ) →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField t (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)) -
          euclideanField t y‖ ≤ TH * ((q.length : ℝ) / ((1 : ℕ) : ℝ)) ^ β) ∧
      plaquetteHolonomy (Pi.single · 1) U ⟨0, μ₀, ν₀, hμν⟩ ≠ 1 ∧ w ≠ 0 := by
  classical
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ,
      2 * ((Fintype.card ι * (4 * Fintype.card ι + 1 + 2) + 4 + 2) * 1) + 4 ≤ n ∧
        4 * Real.pi / ε₀ ≤ n :=
    ⟨_, Nat.le_add_left _ ⌈4 * Real.pi / ε₀⌉₊,
      (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_add_right _ _))⟩
  have hn3 : 3 ≤ n := (by norm_num : 3 ≤ 4).trans ((Nat.le_add_left 4 _).trans hn1)
  have : NeZero n := ⟨by omega⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  obtain ⟨U, hU, hU1⟩ := exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one
    (κ := κ) hn3 hμν (L := 1) (k := 0) le_rfl (fun _ ↦ (∅ : Finset (ι → ZMod n)))
    (κ₀ := 4 * Real.pi / (n : ℝ) ^ 2)
    (by rw [div_mul_cancel₀ _ (pow_pos hn0 2).ne']; simp)
  have hε : 4 * Real.pi / (n : ℝ) ^ 2 ≤ ε₀ := by
    have h1 : 4 * Real.pi / (n : ℝ) ^ 2 ≤ 4 * Real.pi / n :=
      div_le_div_of_nonneg_left (by positivity) hn0 (by nlinarith)
    have h2 : 4 * Real.pi / n ≤ ε₀ := by
      rw [div_le_iff₀ hn0]
      have := (div_le_iff₀ hε₀).1 hn2
      linarith
    linarith
  obtain ⟨i₀⟩ := (inferInstance : Nonempty κ)
  obtain ⟨v₀, hv₀⟩ : ∃ v : (ι → ZMod n) × κ → ℂ, v = Pi.single ((0 : ι → ZMod n), i₀) 1 :=
    ⟨_, rfl⟩
  have hTH : 0 ≤ 2 * ∑ z, ‖euclideanField v₀ z‖ := by positivity
  have hle : ∀ y, ‖euclideanField v₀ y‖ ≤ ∑ z, ‖euclideanField v₀ z‖ := fun y ↦
    Finset.single_le_sum (f := fun z ↦ ‖euclideanField v₀ z‖) (fun z _ ↦ norm_nonneg _)
      (Finset.mem_univ y)
  refine ⟨n, inferInstance, U, 4 * Real.pi / (n : ℝ) ^ 2, v₀, v₀,
    fun y ↦ euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
      covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v₀) y -
      euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v₀) (y, ν),
    ∑ z, ‖euclideanField v₀ z‖, ∑ z, ‖euclideanField v₀ z‖, 2 * ∑ z, ‖euclideanField v₀ z‖,
    ∑ z, ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
      covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v₀) z -
      euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v₀) (z, ν)‖,
    hn1, by positivity, hε, fun p ↦ (hU p).trans_eq (by simp [layerScale]), hTH,
    fun y ↦ (add_sub_cancel _ _).symm, hle, hle, fun y ↦ ?_, fun y q hq ↦ ?_, hU1, ?_⟩
  · exact Finset.single_le_sum (f := fun z ↦ ‖euclideanField (((covariantDiffMatrix
      (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix (Pi.single · 1)
        (fun _ _ ↦ True) U) *ᵥ v₀) z - euclideanField (covariantDiffMatrix (Pi.single · 1)
          (fun _ _ ↦ True) U *ᵥ v₀) (z, ν)‖) (fun z _ ↦ norm_nonneg _) (Finset.mem_univ y)
  · by_cases hq0 : q = []
    · subst hq0
      have e : ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y [] :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField v₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y [])) =
          euclideanField v₀ y := rfl
      rw [e, sub_self, norm_zero]
      exact mul_nonneg hTH (Real.rpow_nonneg (by positivity) β)
    · have h1 : (1 : ℝ) ≤ (q.length : ℝ) / ((1 : ℕ) : ℝ) := by
        rw [Nat.cast_one, div_one]
        exact_mod_cast List.length_pos_iff.2 hq0
      calc _ ≤ ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y q :
              unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
                (euclideanField v₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q))‖ +
            ‖euclideanField v₀ y‖ := norm_sub_le _ _
        _ = ‖euclideanField v₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) y q)‖ +
            ‖euclideanField v₀ y‖ := by rw [Unitary.norm_map]
        _ ≤ (∑ z, ‖euclideanField v₀ z‖) + ∑ z, ‖euclideanField v₀ z‖ :=
            add_le_add (hle _) (hle _)
        _ = (2 * ∑ z, ‖euclideanField v₀ z‖) * 1 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 hβ) hTH
  · intro h
    have h0 := congrFun h ((0 : ι → ZMod n), i₀)
    rw [hv₀, Pi.single_eq_same] at h0
    exact one_ne_zero h0

end Holder

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_covariantStep_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.euclideanField_covariantLaplacian_covariantStep_mulVec_eq

/-- info: 'LatticeGauge.Multiscale.layerScale_zpow_mul_exp_le_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_zpow_mul_exp_le_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.norm_le_mul_zpow_mul_exp_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_le_mul_zpow_mul_exp_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.mul_layerScale_zpow_mul_div_rpow_mul_exp_le_of_torusDist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_layerScale_zpow_mul_div_rpow_mul_exp_le_of_torusDist_le

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_le_zpow_of_layer_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_le_zpow_of_layer_le_one

/-- info:
'LatticeGauge.Multiscale.localMixedBound_zpow_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.localMixedBound_zpow_le

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantDiff_le_of_covariantLaplacian_eq_holder_lift

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantDiff_le_zpow_of_holder_of_two_le_layer'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantDiff_le_zpow_of_holder_of_two_le_layer

/-- info:
'LatticeGauge.Multiscale.exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_covariantDiff_le_zpow_of_covariantLaplacian_eq_holder

/-- info:
'LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_norm_torusDiffMatrix_covariantStep_mulVec_le_of_holder

/-- info:
'LatticeGauge.Multiscale.exists_covariantLaplacian_eq_covariantDiff_holder_premises'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_covariantLaplacian_eq_covariantDiff_holder_premises
