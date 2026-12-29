/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainGreenLaplacian

/-!
# The Green function of the `1`-forms of a domain with a derivative source

T. Bałaban, CMP 99 (1985), 389, (3.42), entry 3 (p. 397),
`|(G ∇*_U λ)(x)| ≤ B₀ L^j η e^{-δ₀ d} |λ|`, for the inverse `G` of a `1`-form operator
`T = Δ₁(U) + M + E` read on the bonds of a domain, at one geometry: the weight-one counterpart of
the Dirichlet bootstrap of `MultiscaleDomainGreenPointwise`, on the model of the torus value
endpoint `norm_euclideanField_inv_oneFormLaplacian_add_conjTranspose_le_local`.

* `norm_euclideanField_le_of_eq_add_componentwise_sub_on`: the bootstrap at weight one with
  Dirichlet conditions outside `S'`;
* `layerScale_mul_norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le`,
  `mul_norm_euclideanField_curvature_mulVec_le_of_decay_one_local`: the exterior part and the
  curvature at weight one;
* `conjTranspose_componentwise_torusDiffMatrix_mulVec_apply`: a component of `Xᴴ J`;
* `norm_euclideanField_le_of_mulVec_add_eq_conjTranspose_on`: the bootstrap for
  `(Δ₁(U) + M + E) u = Xᴴ J` at the bonds based in `S'`;
* `norm_star_dotProduct_extend_bondOn_le`: weighted pairings of a field of a domain, extended;
* `norm_euclideanField_extend_inv_conjTranspose_le_of_dirichlet`: the reduction of the third
  entry of (3.42) at one geometry.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

section Generic

variable {n : ℕ} [NeZero n] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The bootstrap at weight one with Dirichlet conditions outside `S'`**: the bound of
`norm_euclideanField_le_of_eq_add_componentwise_sub` for `u` and `R` vanishing on the bonds based
outside `S'`, when `G_s` inverts `Dᴴ D + M_s` on the fields supported in `S'` and the components
solve `(Dᴴ D + M_s) u_ν = (Dᴴ D + M_s) R_ν + (F - K u)_ν` at the sites of `S'`, with `F` and `K u`
bounded there only. -/
theorem norm_euclideanField_le_of_eq_add_componentwise_sub_on (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {Gs Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {S' : Finset (ι → ZMod n)}
    (hGs : ∀ v g : (ι → ZMod n) × κ → ℂ, (∀ p, p.1 ∉ S' → v p = 0) →
      (∀ p, p.1 ∈ S' → (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ v) p = g p) →
      v = Gs *ᵥ g)
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r + Real.log L / (ϱ - 1) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1)) {c : ι → ZMod n}
    {K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {c_K : ℝ} (hcK : 0 ≤ c_K)
    {u R : ((ι → ZMod n) × ι) × κ → ℂ} (hu0 : ∀ b, b.1.1 ∉ S' → u b = 0)
    (hR0 : ∀ b, b.1.1 ∉ S' → R b = 0)
    (hK : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν, layerScale L k Ω z * ‖euclideanField (K *ᵥ u) (z, ν)‖ ≤
        c_K * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * L * layerSumConst (Fintype.card ι) L r * c_K ≤ 1 / 2) {B : ℝ}
    (hR : ∀ z ν, ‖euclideanField R (z, ν)‖ ≤ B * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    {F : ((ι → ZMod n) × ι) × κ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hF : ∀ z ∈ S', ∀ ν, layerScale L k Ω z * ‖euclideanField F (z, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (heq : ∀ ν, ∀ p : (ι → ZMod n) × κ, p.1 ∈ S' →
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ u ((s.1, ν), s.2)) p =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ R ((s.1, ν), s.2)) p +
          (F - K *ᵥ u) ((p.1, ν), p.2))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤ 2 * (B + c_p * L * layerSumConst (Fintype.card ι) L r * A) *
      layerScale L k Ω x * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hgeom.one_le
  set K' : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ :=
    of fun b b' ↦ if b.1.1 ∈ S' then K b b' else 0 with hK'
  set F' : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ if b.1.1 ∈ S' then F b else 0 with hF'
  have hK'u : ∀ b, (K' *ᵥ u) b = if b.1.1 ∈ S' then (K *ᵥ u) b else 0 := fun b ↦ by
    by_cases hb : b.1.1 ∈ S'
    · simp [hK', mulVec, dotProduct, hb]
    · simp [hK', mulVec, dotProduct, hb]
  have hKb : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ν, layerScale L k Ω z * ‖euclideanField (K' *ᵥ u) (z, ν)‖ ≤
        c_K * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro N hN hle z ν
    by_cases hz : z ∈ S'
    · have e : euclideanField (K' *ᵥ u) (z, ν) = euclideanField (K *ᵥ u) (z, ν) := by
        ext i
        simp [euclideanField, hK'u, hz]
      rw [e]
      exact hK N hN hle z hz ν
    · have e : euclideanField (K' *ᵥ u) (z, ν) = 0 := by
        ext i
        simp [euclideanField, hK'u, hz]
      rw [e, norm_zero, mul_zero]
      positivity
  have hFb : ∀ z ν, layerScale L k Ω z * ‖euclideanField F' (z, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z ν
    by_cases hz : z ∈ S'
    · have e : euclideanField F' (z, ν) = euclideanField F (z, ν) := by
        ext i
        simp [euclideanField, hF', hz]
      rw [e]
      exact hF z hz ν
    · have e : euclideanField F' (z, ν) = 0 := by
        ext i
        simp [euclideanField, hF', hz]
      rw [e, norm_zero, mul_zero]
      positivity
  have hres : ∀ ν', (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2)) =
      (fun s ↦ R ((s.1, ν'), s.2)) + Gs *ᵥ fun s ↦ (F' - K' *ᵥ u) ((s.1, ν'), s.2) := by
    intro ν'
    have h := hGs (fun s ↦ u ((s.1, ν'), s.2) - R ((s.1, ν'), s.2))
      (fun s ↦ (F' - K' *ᵥ u) ((s.1, ν'), s.2))
      (fun p hp ↦ by rw [hu0 ((p.1, ν'), p.2) hp, hR0 ((p.1, ν'), p.2) hp, sub_zero])
      (fun p hp ↦ by
        have e : (fun s : (ι → ZMod n) × κ ↦ u ((s.1, ν'), s.2) - R ((s.1, ν'), s.2)) =
            (fun s ↦ u ((s.1, ν'), s.2)) - fun s ↦ R ((s.1, ν'), s.2) := rfl
        rw [e, mulVec_sub, Pi.sub_apply, heq ν' p hp, add_sub_cancel_left]
        simp only [Pi.sub_apply, hF', hK'u, hp, ↓reduceIte])
    rw [← h]
    funext s
    simp only [Pi.add_apply]
    ring
  exact norm_euclideanField_le_of_eq_add_componentwise_sub hgeom hϱ hsep hcp hG hr hrδ hcond hcK
    hKb hsmall hR hFb hres x ν

/-- **The covariant Laplacian of a component living where the layer is `0`, at weight one**: if
`w_ν` vanishes on `S'`, every site outside `S'` has layer `0`, `2 L ≤ ϱ` and
`‖w(y, ν)‖ ≤ A e^{-r D(r(y), c)}` (`r ≥ 0`), then
`ℓ(z) ‖(Dᴴ D w_ν)(z)‖ ≤ L · 4 d e^{r (2 d + 1)} A e^{-r D(r(z), c)}`: a nonzero value next to `z`
sits at layer `0`, so `ℓ(z) ≤ L` (`layerScale_le_mul_layerScale_of_torusDist_le`). -/
theorem layerScale_mul_norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    (hϱ : 2 * (L : ℝ) ≤ ϱ) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {S' : Finset (ι → ZMod n)}
    (hZ : ∀ y ∉ S', layer k Ω y = 0) {w : ((ι → ZMod n) × ι) × κ → ℂ} {ν : ι}
    (hw0 : ∀ y ∈ S', euclideanField w (y, ν) = 0) {A : ℝ}
    (hg : ∀ y, ‖euclideanField w (y, ν)‖ ≤
      A * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (z : ι → ZMod n) :
    layerScale L k Ω z * ‖euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
        fun s ↦ w ((s.1, ν), s.2)) z‖ ≤
      L * (Fintype.card ι * (2 * (2 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))))) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓz : 0 < layerScale L k Ω z := layerScale_pos hgeom.one_le z
  have hA : 0 ≤ A := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hg z)) (Real.exp_pos _)
  obtain ⟨E₀, hE₀⟩ : ∃ E₀ : ℝ, E₀ = Real.exp (r * (2 * Fintype.card ι + 1)) * A *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := ⟨_, rfl⟩
  have hE₀0 : 0 ≤ E₀ := by rw [hE₀]; positivity
  have hnb : ∀ y, torusDist z y ≤ 1 → layerDist 𝕋 (L : ℝ) k Ω z y ≤ 1 →
      ‖euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) y‖ ≤
        L * E₀ / layerScale L k Ω z := by
    intro y hzy hDy
    rw [show euclideanField (fun s : (ι → ZMod n) × κ ↦ w ((s.1, ν), s.2)) y =
      euclideanField w (y, ν) from rfl]
    by_cases hy : y ∈ S'
    · rw [hw0 y hy, norm_zero]
      positivity
    · have hℓy : layerScale L k Ω y = 1 := by simp [layerScale, hZ y hy]
      have hzL : layerScale L k Ω z ≤ L := by
        have h := layerScale_le_mul_layerScale_of_torusDist_le hgeom hsep zero_le_one
          (by linarith only [hϱ]) (hzy.trans (by
            rw [one_mul]
            exact one_le_layerScale hgeom.one_le z))
        rwa [hℓy, mul_one] at h
      have h1 : ‖euclideanField w (y, ν)‖ ≤ E₀ := (hg y).trans ((mul_le_mul_of_nonneg_left
          (exp_neg_mul_layerDist_layerCorner_le_of_layerDist_le_one hgeom hr c hDy) hA).trans_eq
            (by rw [hE₀]; ring))
      rw [le_div_iff₀ hℓz]
      calc ‖euclideanField w (y, ν)‖ * layerScale L k Ω z ≤ E₀ * L :=
            mul_le_mul h1 hzL hℓz.le hE₀0
        _ = L * E₀ := mul_comm _ _
  have hz0 := hnb z (by rw [torusDist_self]; exact zero_le_one)
    (by rw [layerDist_self hL0']; exact zero_le_one)
  have hin : ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2))
      (z - Pi.single μ 1, μ)‖ ≤ 2 * (L * E₀ / layerScale L k Ω z) := by
    intro μ
    rw [euclideanField_covariantDiffMatrix_mulVec, sub_add_cancel]
    have h2 := (layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le (z - Pi.single μ 1) μ).1
    rw [sub_add_cancel] at h2
    have h3 := hnb _ ((torusDist_comm _ _).trans_le (torusDist_sub_single_le z μ))
      ((layerDist_comm hL0' _ _).trans_le
        (h2.trans (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le _))))
    refine (norm_sub_le _ _).trans ?_
    rw [Unitary.norm_map]
    exact (add_le_add hz0 h3).trans_eq (two_mul _).symm
  have hout : ∀ μ, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2))
      (z, μ)‖ ≤ 2 * (L * E₀ / layerScale L k Ω z) := by
    intro μ
    rw [euclideanField_covariantDiffMatrix_mulVec]
    have h3 := hnb _ (torusDist_add_single_le z μ)
      ((layerDist_add_single_le (k := k) (Ω := Ω) hgeom.one_le z μ).1.trans
        (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le z)))
    refine (norm_sub_le _ _).trans ?_
    rw [Unitary.norm_map]
    exact (add_le_add h3 hz0).trans_eq (two_mul _).symm
  rw [← mulVec_mulVec]
  have key := norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le (Pi.single · 1) U
    (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2)) z hin hout
  calc layerScale L k Ω z * ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ
        (torusDiffMatrix U *ᵥ fun s ↦ w ((s.1, ν), s.2))) z‖
      ≤ layerScale L k Ω z * (Fintype.card ι * (2 * (2 * (L * E₀ / layerScale L k Ω z)))) :=
        mul_le_mul_of_nonneg_left key hℓz.le
    _ = L * (Fintype.card ι * (2 * (2 * E₀))) := by
        have hℓne : layerScale L k Ω z ≠ 0 := hℓz.ne'
        field_simp
    _ = _ := by rw [hE₀]

/-- **The curvature term of a field decaying at weight one, from the plaquettes at the bond**: the
bound of `mul_norm_euclideanField_curvature_mulVec_le_of_decay_one` at `(x, ν)` when only the
plaquettes based at the sites `x - e_μ` are within `κ₀ ℓ(p)⁻²` of `1`
(`norm_euclideanField_curvature_mulVec_le_local`). -/
theorem mul_norm_euclideanField_curvature_mulVec_le_of_decay_one_local
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (x : ι → ZMod n) (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      (∃ μ, p.site = x - Pi.single μ 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {u : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ}
    (hN : 0 ≤ N)
    (hu : ∀ z μ, ‖euclideanField u (z, μ)‖ ≤ N * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (ν : ι) :
    layerScale L k Ω x * ‖euclideanField ((((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ -
          of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (x, ν)‖ ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set D := layerDist 𝕋 (L : ℝ) k Ω with hDdef
  have hDt : ∀ p q r, D p r ≤ D p q + D q r := fun p q r ↦
    layerDist_triangle torus_connected hL0' p q r
  have hDc : ∀ p q, D p q = D q p := fun p q ↦ layerDist_comm hL0' p q
  have hscale (z : ι → ZMod n) (μ : ι) :
      layerScale L k Ω (z + Pi.single μ 1) ≤ L * layerScale L k Ω z := by
    rw [layerScale, layerScale, ← pow_succ']
    exact pow_le_pow_right₀ hL1 (hadj z μ)
  have hstep (z : ι → ZMod n) (μ : ι) : D z (z + Pi.single μ 1) ≤ 1 :=
    (layerDist_add_single_le hgeom.one_le z μ).1.trans
      (inv_le_one_of_one_le₀ (one_le_layerScale hgeom.one_le z))
  have hcorner (z : ι → ZMod n) : D (layerCorner L k Ω z) z ≤ Fintype.card ι :=
    layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have hterm (μ : ι) : layerScale L k Ω x * (κ₀ / layerScale L k Ω (x - Pi.single μ 1) ^ 2 *
      ‖euclideanField u (x + Pi.single ν 1 - Pi.single μ 1, μ)‖) ≤
      (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
        Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
    set y := x - Pi.single μ 1 with hy
    set z := x + Pi.single ν 1 - Pi.single μ 1 with hz
    have hyx : y + Pi.single μ 1 = x := sub_add_cancel x _
    have hyz : y + Pi.single ν 1 = z := by rw [hy, hz]; abel
    have hℓy := layerScale_pos (n := n) (k := k) (Ω := Ω) hL0 y
    have hℓz : layerScale L k Ω z ≤ L * layerScale L k Ω y := by
      rw [← hyz]
      exact hscale y ν
    have hℓx : layerScale L k Ω x ≤ L * layerScale L k Ω y := by
      rw [← hyx]
      exact hscale y μ
    have hxy : D x y ≤ 1 := by
      rw [hDc, ← hyx]
      exact hstep y μ
    have hyz' : D y z ≤ 1 := by
      rw [← hyz]
      exact hstep y ν
    have hzc : D z (layerCorner L k Ω z) ≤ Fintype.card ι := by
      rw [hDc]
      exact hcorner z
    have hD : D (layerCorner L k Ω x) (layerCorner L k Ω z) ≤ 2 * Fintype.card ι + 2 := by
      have h1 := hDt (layerCorner L k Ω x) x (layerCorner L k Ω z)
      have h2 := hDt x y (layerCorner L k Ω z)
      have h3 := hDt y z (layerCorner L k Ω z)
      have hxc := hcorner x
      linarith
    have hexp : Real.exp (-(r * D (layerCorner L k Ω z) c)) ≤
        Real.exp (r * (2 * Fintype.card ι + 2)) *
          Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (hDt (layerCorner L k Ω x) (layerCorner L k Ω z) c) hr
      have h2 := mul_le_mul_of_nonneg_left hD hr
      rw [mul_add] at h1
      linarith
    calc layerScale L k Ω x * (κ₀ / layerScale L k Ω y ^ 2 * ‖euclideanField u (z, μ)‖)
        ≤ (L * layerScale L k Ω y) * (κ₀ / layerScale L k Ω y ^ 2 * (N * layerScale L k Ω z *
            Real.exp (-(r * D (layerCorner L k Ω z) c)))) :=
          mul_le_mul hℓx (mul_le_mul_of_nonneg_left (hu z μ) (by positivity)) (by positivity)
            (by positivity)
      _ ≤ (L * layerScale L k Ω y) * (κ₀ / layerScale L k Ω y ^ 2 *
            (N * (L * layerScale L k Ω y) * (Real.exp (r * (2 * Fintype.card ι + 2)) *
              Real.exp (-(r * D (layerCorner L k Ω x) c))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul
            (mul_le_mul_of_nonneg_left hℓz hN) hexp (Real.exp_pos _).le (by positivity))
            (by positivity)) (by positivity)
      _ = (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
            Real.exp (-(r * D (layerCorner L k Ω x) c)) := by
          field_simp
  refine (mul_le_mul_of_nonneg_left (norm_euclideanField_curvature_mulVec_le_local hκ₀ x hU u ν)
    (layerScale_pos hL0 x).le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun μ _ ↦ hterm μ).trans (le_of_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The componentwise adjoint covariant difference at a bond**: for a two-index source `J`, the
component `ν` of `Xᴴ J` at `(z, i)` is `(Dᴴ J_ν)(z, i)`, `J_ν = J(ν, ·)`, `X` the componentwise
covariant difference on all bonds. -/
theorem conjTranspose_componentwise_torusDiffMatrix_mulVec_apply
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (J : ι × (((ι → ZMod n) × ι) × κ) → ℂ) (z : ι → ZMod n) (ν : ι) (i : κ) :
    ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J)
        ((z, ν), i) =
      ((torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (ν, r)) (z, i) := by
  change (∑ r : ι × (((ι → ZMod n) × ι) × κ), star (((of fun (r : ι × (((ι → ZMod n) × ι) × κ))
      (b : ((ι → ZMod n) × ι) × κ) ↦ if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2)
        else 0 : Matrix _ _ ℂ)) r ((z, ν), i)) * J r) = _
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single ν]
  · simp only [of_apply, ite_true]
    rfl
  · intro η hη
    simp only [of_apply, ite_eq_right hη, star_zero, zero_mul, sum_const_zero]

/-- **The Dirichlet bootstrap at weight one for a derivative source, with a local part of the
mass**: for `(Δ₁(U) + M + E) u = Xᴴ J` at the bonds based in `S'` (`X` the componentwise covariant
difference, `J` a two-index source), every site outside `S'` of layer `0` with
`‖u(y, ν)‖ ≤ A₁ e^{-r D(r(y), c)}` there, `ℓ(z) ‖((M - M_s ⊗ 1) u)(z, ν)‖ ≤ A₀ e^{-r D(r(z), c)}`
on `S'`, `E` and the curvature small at weight one on `S'`, and `R` vanishing outside `S'` with
`(Dᴴ D + M_s) R_ν = Dᴴ J_ν` on `S'` and `‖R(z, ν)‖ ≤ B ℓ(z) e^{-r D(r(z), c)}`:
`‖u(x, ν)‖ ≤ (2 (B + c_p L κ_r A) + A₁) ℓ(x) e^{-r D(r(x), c)}`,
`A = A₀ + (c_E + d L² κ₀ e^{r (2 d + 2)} + 4 d L e^{r (2 d + 1)}) A₁`
(`norm_euclideanField_le_of_eq_add_componentwise_sub_on` on the part of `u` in `S'`). -/
theorem norm_euclideanField_le_of_mulVec_add_eq_conjTranspose_on
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hϱL : 2 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {S' : Finset (ι → ZMod n)} (hZ : ∀ y ∉ S', layer k Ω y = 0)
    (hU : ∀ x ∈ S', ∀ p : LatticePlaquette (ι → ZMod n) ι, (∃ μ, p.site = x - Pi.single μ 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {M E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {Gs Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hGs : ∀ v g : (ι → ZMod n) × κ → ℂ, (∀ p, p.1 ∉ S' → v p = 0) →
      (∀ p, p.1 ∈ S' → (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ v) p = g p) →
      v = Gs *ᵥ g)
    (hMs : ∀ p q : (ι → ZMod n) × κ, p.1 ∈ S' → q.1 ∉ S' → Ms p q = 0)
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r + Real.log L / (ϱ - 1) ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1)) {c : ι → ZMod n} {c_E : ℝ}
    (hcE : 0 ≤ c_E)
    (hE : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ,
      ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν, layerScale L k Ω z * ‖euclideanField (E *ᵥ g) (z, ν)‖ ≤
        c_E * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * L * layerSumConst (Fintype.card ι) L r *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) ≤
        1 / 2)
    {u : ((ι → ZMod n) × ι) × κ → ℂ} {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    (hTu : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ S' →
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          (M + E)) *ᵥ u) b =
        ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J) b)
    {R : ((ι → ZMod n) × ι) × κ → ℂ} (hR0 : ∀ b, b.1.1 ∉ S' → R b = 0)
    (hReq : ∀ ν, ∀ p : (ι → ZMod n) × κ, p.1 ∈ S' →
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ R ((s.1, ν), s.2)) p =
        ((torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (ν, r)) p)
    {B : ℝ} (hRb : ∀ z ν, ‖euclideanField R (z, ν)‖ ≤ B * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hf : ∀ z ∈ S', ∀ ν, layerScale L k Ω z * ‖euclideanField ((M - of fun b b' :
        ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
        u) (z, ν)‖ ≤ A₀ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hw : ∀ y ∉ S', ∀ ν, ‖euclideanField u (y, ν)‖ ≤
      A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤
      (2 * (B + c_p * L * layerSumConst (Fintype.card ι) L r * (A₀ + (c_E +
          Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) +
          L * (Fintype.card ι * (2 * (2 * Real.exp (r * (2 * Fintype.card ι + 1)))))) * A₁)) +
        A₁) * layerScale L k Ω x *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  have hℓ : ∀ p, 0 < layerScale L k Ω p := layerScale_pos hgeom.one_le
  obtain ⟨Mc, hMc⟩ : ∃ Mc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Mc = of fun b b' ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Δc, hΔc⟩ : ∃ Δc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Δc = of fun b b' ↦ if b.1.2 = b'.1.2 then
        ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (b.1.1, b.2) (b'.1.1, b'.2) else 0 :=
    ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ Kc : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Kc = ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ - Δc :=
    ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ((ι → ZMod n) × ι) × κ → ℂ,
      v = fun b ↦ if b.1.1 ∈ S' then u b else 0 := ⟨_, rfl⟩
  obtain ⟨w, hw'⟩ : ∃ w : ((ι → ZMod n) × ι) × κ → ℂ,
      w = fun b ↦ if b.1.1 ∈ S' then 0 else u b := ⟨_, rfl⟩
  rw [← hMc] at hf
  have huvw : u = v + w := by
    funext b
    by_cases hb : b.1.1 ∈ S' <;> simp [hv, hw', hb]
  have hwS : ∀ y ν', y ∈ S' → euclideanField w (y, ν') = 0 := fun y ν' hy ↦ by
    ext i
    simp [euclideanField, hw', hy]
  have hwb : ∀ y ν', ‖euclideanField w (y, ν')‖ ≤
      A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro y ν'
    by_cases hy : y ∈ S'
    · rw [hwS y ν' hy, norm_zero]
      positivity
    · have e : euclideanField w (y, ν') = euclideanField u (y, ν') := by
        ext i
        simp [euclideanField, hw', hy]
      rw [e]
      exact hw y hy ν'
  have hwb1 : ∀ z μ, ‖euclideanField w (z, μ)‖ ≤ A₁ * layerScale L k Ω z *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := fun z μ ↦
    (hwb z μ).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hA₁
      (one_le_layerScale hgeom.one_le z)) (Real.exp_pos _).le)
  -- the exterior part at the sites of `S'`, at weight one
  have hKw : ∀ z ∈ S', ∀ ν', layerScale L k Ω z * ‖euclideanField (Kc *ᵥ w) (z, ν')‖ ≤
      Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁ *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z hz ν'
    have h := mul_norm_euclideanField_curvature_mulVec_le_of_decay_one_local hgeom hadj hκ₀ z
      (hU z hz) hr.le hA₁ hwb1 ν'
    rw [← hΔc, ← hKc] at h
    exact h
  have hΔw : ∀ z ∈ S', ∀ ν', layerScale L k Ω z * ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν')‖ ≤
      L * (Fintype.card ι * (2 * (2 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A₁ *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))))) := by
    intro z hz ν'
    have e : euclideanField ((Δc + Mc) *ᵥ w) (z, ν') =
        euclideanField (((torusDiffMatrix U)ᴴ * torusDiffMatrix U) *ᵥ
          fun s ↦ w ((s.1, ν'), s.2)) z := by
      ext i
      have h1 : ((Δc + Mc) *ᵥ w) ((z, ν'), i) =
          (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ
            fun s ↦ w ((s.1, ν'), s.2)) (z, i) := by
        rw [add_mulVec, Pi.add_apply, hΔc, hMc, of_ite_component_mulVec_apply,
          of_ite_component_mulVec_apply, add_mulVec, Pi.add_apply]
      have h2 : (Ms *ᵥ fun s ↦ w ((s.1, ν'), s.2)) (z, i) = 0 := by
        simp only [mulVec, dotProduct]
        refine sum_eq_zero fun q _ ↦ ?_
        by_cases hq : q.1 ∈ S'
        · rw [show w ((q.1, ν'), q.2) = 0 by simp [hw', hq], mul_zero]
        · rw [hMs (z, i) q hz hq, zero_mul]
      simp only [euclideanField, PiLp.toLp_apply]
      rw [h1, add_mulVec, Pi.add_apply, h2, add_zero]
    rw [e]
    exact layerScale_mul_norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le hgeom
      hsep hϱL U hr.le hZ (fun y hy ↦ hwS y ν' hy) (fun y ↦ hwb y ν') z
  -- the forcing of the part in `S'`
  obtain ⟨F, hFdef⟩ : ∃ F : ((ι → ZMod n) × ι) × κ → ℂ,
      F = (Mc - M) *ᵥ u - E *ᵥ w - Kc *ᵥ w - (Δc + Mc) *ᵥ w := ⟨_, rfl⟩
  have hF : ∀ z ∈ S', ∀ ν', layerScale L k Ω z * ‖euclideanField F (z, ν')‖ ≤
      (A₀ + (c_E + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) +
        L * (Fintype.card ι * (2 * (2 * Real.exp (r * (2 * Fintype.card ι + 1)))))) * A₁) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z hz ν'
    have h1 := hf z hz ν'
    have h2 := hE w A₁ hA₁ hwb1 z hz ν'
    have h3 := hKw z hz ν'
    have h4 := hΔw z hz ν'
    have hneg : euclideanField ((Mc - M) *ᵥ u) (z, ν') =
        -euclideanField ((M - Mc) *ᵥ u) (z, ν') := by
      rw [← neg_sub, neg_mulVec]
      ext i
      rfl
    have htri : ‖euclideanField F (z, ν')‖ ≤ ‖euclideanField ((M - Mc) *ᵥ u) (z, ν')‖ +
        ‖euclideanField (E *ᵥ w) (z, ν')‖ + ‖euclideanField (Kc *ᵥ w) (z, ν')‖ +
        ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν')‖ := by
      rw [hFdef, euclideanField_sub, euclideanField_sub, euclideanField_sub, hneg]
      refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (norm_neg _).le le_rfl)) le_rfl)) le_rfl)
    have hℓz := (hℓ z).le
    calc layerScale L k Ω z * ‖euclideanField F (z, ν')‖
        ≤ layerScale L k Ω z * (‖euclideanField ((M - Mc) *ᵥ u) (z, ν')‖ +
          ‖euclideanField (E *ᵥ w) (z, ν')‖ + ‖euclideanField (Kc *ᵥ w) (z, ν')‖ +
          ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν')‖) := mul_le_mul_of_nonneg_left htri hℓz
      _ = layerScale L k Ω z * ‖euclideanField ((M - Mc) *ᵥ u) (z, ν')‖ +
          layerScale L k Ω z * ‖euclideanField (E *ᵥ w) (z, ν')‖ +
          layerScale L k Ω z * ‖euclideanField (Kc *ᵥ w) (z, ν')‖ +
          layerScale L k Ω z * ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν')‖ := by ring
      _ ≤ _ := add_le_add (add_le_add (add_le_add h1 h2) h3) h4
      _ = _ := by ring
  -- the small part acting on the part in `S'`
  have hKv : ∀ N : ℝ, 0 ≤ N → (∀ z μ, ‖euclideanField v (z, μ)‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν', layerScale L k Ω z * ‖euclideanField ((Kc + E) *ᵥ v) (z, ν')‖ ≤
        (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) *
          N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro N hN hle z hz ν'
    have h1 := mul_norm_euclideanField_curvature_mulVec_le_of_decay_one_local hgeom hadj hκ₀ z
      (hU z hz) hr.le hN hle ν'
    rw [← hΔc, ← hKc] at h1
    have h2 := hE v N hN hle z hz ν'
    rw [add_mulVec, euclideanField_add]
    calc layerScale L k Ω z * ‖euclideanField (Kc *ᵥ v) (z, ν') + euclideanField (E *ᵥ v) (z, ν')‖
        ≤ layerScale L k Ω z * ‖euclideanField (Kc *ᵥ v) (z, ν')‖ +
          layerScale L k Ω z * ‖euclideanField (E *ᵥ v) (z, ν')‖ :=
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) (hℓ z).le).trans_eq (mul_add _ _ _)
      _ ≤ _ := add_le_add h1 h2
      _ = _ := by ring
  -- the equation of the part in `S'`
  have heqv : ∀ ν', ∀ p : (ι → ZMod n) × κ, p.1 ∈ S' →
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ v ((s.1, ν'), s.2)) p =
        (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ R ((s.1, ν'), s.2)) p +
          (F - (Kc + E) *ᵥ v) ((p.1, ν'), p.2) := by
    rintro ν' ⟨z, i⟩ hp
    have hvec : ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J) -
          (M + E - Mc) *ᵥ u - Kc *ᵥ w - (Δc + Mc) *ᵥ w - Kc *ᵥ v =
        ((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ)ᴴ *ᵥ J) +
          (F - (Kc + E) *ᵥ v) := by
      rw [hFdef, huvw]
      simp only [add_mulVec, sub_mulVec, mulVec_add]
      abel
    rw [mulVec_component_eq_of_mulVec_eq_on hMc hΔc hKc huvw hTu ν' (z, i) hp, hvec,
      Pi.add_apply, conjTranspose_componentwise_torusDiffMatrix_mulVec_apply, ← hReq ν' (z, i) hp]
  have hv0 : ∀ b, b.1.1 ∉ S' → v b = 0 := fun b hb ↦ by simp [hv, hb]
  have hcK : 0 ≤ Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) +
      c_E := by positivity
  have hA : 0 ≤ A₀ + (c_E + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
      Real.exp (r * (2 * Fintype.card ι + 2)) +
      L * (Fintype.card ι * (2 * (2 * Real.exp (r * (2 * Fintype.card ι + 1)))))) * A₁ := by
    positivity
  have hcore := norm_euclideanField_le_of_eq_add_componentwise_sub_on hgeom hϱ hsep hGs hcp hG hr
    hrδ hcond hcK hv0 hR0 hKv hsmall hRb hA hF heqv x ν
  have hux : euclideanField u (x, ν) = euclideanField v (x, ν) + euclideanField w (x, ν) := by
    rw [huvw, euclideanField_add]
  have hwx : ‖euclideanField w (x, ν)‖ ≤ A₁ * layerScale L k Ω x *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := hwb1 x ν
  rw [hux]
  refine (norm_add_le _ _).trans ((add_le_add hcore hwx).trans_eq ?_)
  ring

omit [DecidableEq κ] in
/-- **The weighted pairings of a field of a domain, extended by zero to the torus**: if `w` on the
bonds of `S` has `|⟨g, w⟩| ≤ C e^{-D₀} ‖S g‖ Φ` for every `g` with `t · dist(·, F) ≥ D₀` on its
support, its extension by zero, read on the bonds of the torus, has the same bound. -/
theorem norm_star_dotProduct_extend_bondOn_le {S F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    {w : BondOn S κ → ℂ} {t C Φ : ℝ}
    (hw : ∀ (D₀ : ℝ) (g : BondOn S κ → ℂ),
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ w‖ ≤ C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * Φ))
    (hC : 0 ≤ C) (hΦ : 0 ≤ Φ) (D₀ : ℝ) (g : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
    (hg : ∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) :
    ‖star g ⬝ᵥ fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0 i.1‖ ≤
      C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) * Φ) := by
  classical
  obtain ⟨e, hedef⟩ : ∃ e : BondOn S κ → BondOn (univ : Finset (ι → ZMod n)) κ,
      e = fun a ↦ ⟨a.1, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hev : ∀ a, (e a).1 = a.1 := fun a ↦ by subst hedef; rfl
  have he : Function.Injective e := fun a a' h ↦
    Subtype.ext ((hev a).symm.trans ((congrArg Subtype.val h).trans (hev a')))
  have hx : (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0 i.1) =
      Function.extend e w 0 := funext fun i ↦ (extend_bondOn_univ_apply hev w i.1).symm
  have hpair : star g ⬝ᵥ Function.extend e w 0 = star (g ∘ e) ⬝ᵥ w := by
    simp only [dotProduct, Pi.star_apply, Function.comp_apply]
    exact Matrix.sum_extend_zero he w (fun x y ↦ star (g x) * y) fun x ↦ mul_zero _
  have hsum : ∀ h : BondOn (univ : Finset (ι → ZMod n)) κ → ℝ, (∀ j, 0 ≤ h j) →
      ∑ a, h (e a) ≤ ∑ j, h j := fun h h0 ↦
    (le_of_eq (sum_map univ ⟨e, he⟩ h).symm).trans
      (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ h0 j)
  have hws : ∑ a, layerScale L k Ω a.1.1.1 ^ 2 * ‖(g ∘ e) a‖ ^ 2 ≤
      ∑ j, layerScale L k Ω j.1.1.1 ^ 2 * ‖g j‖ ^ 2 :=
    (le_of_eq (sum_congr rfl fun a _ ↦ by rw [Function.comp_apply, ← hev a])).trans
      (hsum (fun j ↦ layerScale L k Ω j.1.1.1 ^ 2 * ‖g j‖ ^ 2) fun j ↦ by positivity)
  rw [hx, hpair]
  refine (hw D₀ (g ∘ e) fun i hi ↦ by rw [← hev i]; exact hg _ hi).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hws) hΦ)
    (mul_nonneg hC (Real.exp_pos _).le)

/-- **Reduction of the third inequality of CMP 99 (3.42) for the inverse of a `1`-form operator of
a domain to the Dirichlet bootstrap at weight one** (one geometry; premises named: the weighted
pairing bound of `T⁻¹ Xᴴ J` at rate `t` with constant `C`, the row-to-cell bound (27.5) of
`S (M - M_s ⊗ 1) S`, the curvature and `E` small at weight one on `S'`, and a field `R` vanishing
outside `S'` with `(Dᴴ D + M_s) R_ν = Dᴴ J_ν` there and `‖R(z, ν)‖ ≤ B ℓ(z) e^{-(μ/4) D(r(z), c)}`):
for `T = Δ₁(U) + M + E` read on the bonds of `S`, invertible, `S' ⊆ S` outside which every site
has layer `0`, and a two-index source `J` on the bonds based in the cell of a corner `c` with colour
vectors of norm at most `H`, `u = T⁻¹ Xᴴ J` extended by `0` has
`‖u(x, ν)‖ ≤ (2 (B + c_p L κ_{μ/4} (A₀ + c' A₁)) + A₁) ℓ(x) e^{-(μ/4) D(r(x), c)}`,
`A₀ = C e^{2 d t} v κ_{μ/2} √(L^d) d H`, `A₁` the same with `v = 1`
(`mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le` at `M - M_s ⊗ 1` and at `1_{S'ᶜ}`). -/
theorem norm_euclideanField_extend_inv_conjTranspose_le_of_dirichlet [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hϱL : 2 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {S S' : Finset (ι → ZMod n)} (hS' : S' ⊆ S) (hZ : ∀ x ∉ S', layer k Ω x = 0)
    (hT : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)).det)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {J : ι × (((ι → ZMod n) × ι) × κ) → ℂ}
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (D₀ : ℝ) (g : BondOn S κ → ℂ),
      (∀ i, g i ≠ 0 →
        D₀ ≤ t * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J))‖ ≤
        C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ r, ‖J r‖ ^ 2)))
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ x ∈ S', ∀ p : LatticePlaquette (ι → ZMod n) ι, (∃ μ, p.site = x - Pi.single μ 1) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {Gs Ms : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hGs : ∀ v g : (ι → ZMod n) × κ → ℂ, (∀ p, p.1 ∉ S' → v p = 0) →
      (∀ p, p.1 ∈ S' → (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ v) p = g p) →
      v = Gs *ᵥ g)
    (hMs : ∀ p q : (ι → ZMod n) × κ, p.1 ∈ S' → q.1 ∉ S' → Ms p q = 0)
    {c_p δ : ℝ} (hcp : 0 ≤ c_p)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ (g : (ι → ZMod n) × κ → ℂ) (M : ℝ),
      (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c') → (∀ z, ‖euclideanField g z‖ ≤ M) → ∀ x,
      ‖euclideanField (Gs *ᵥ g) x‖ ≤ c_p * layerScale L k Ω x ^ 2 *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {v μ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι),
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (M - of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : (Fintype.card ι : ℝ) / 2 * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1))
    (hδ : 2 * (μ / 4) + Real.log L / (ϱ - 1) ≤ δ) {c_E : ℝ} (hcE : 0 ≤ c_E)
    (hE : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ',
      ‖euclideanField g (z, μ')‖ ≤ N * layerScale L k Ω z *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν, layerScale L k Ω z * ‖euclideanField (E *ᵥ g) (z, ν)‖ ≤
        c_E * N * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + c_E) ≤
        1 / 2)
    (hJ : ∀ r, J r ≠ 0 → layerCorner L k Ω r.2.1.1 = c) {H : ℝ}
    (hJH : ∀ ν p, ‖euclideanField (fun s ↦ J (ν, s)) p‖ ≤ H)
    {R : ((ι → ZMod n) × ι) × κ → ℂ} (hR0 : ∀ b, b.1.1 ∉ S' → R b = 0)
    (hReq : ∀ ν, ∀ p : (ι → ZMod n) × κ, p.1 ∈ S' →
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ R ((s.1, ν), s.2)) p =
        ((torusDiffMatrix U)ᴴ *ᵥ fun r ↦ J (ν, r)) p)
    {B : ℝ} (hRb : ∀ z ν, ‖euclideanField R (z, ν)‖ ≤ B * layerScale L k Ω z *
      Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ
        (((of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
          if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 : Matrix _ _ ℂ).submatrix
          id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J)) 0) (x, ν)‖ ≤
      (2 * (B + c_p * L * layerSumConst (Fintype.card ι) L (μ / 4) *
          (C * Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
              √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H) +
            (c_E + Fintype.card ι * (L : ℝ) ^ 2 * κ₀ *
                Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) +
              L * (Fintype.card ι * (2 * (2 * Real.exp (μ / 4 * (2 * Fintype.card ι + 1)))))) *
            (C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (μ / 2) *
              √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H)))) +
        C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (μ / 2) *
          √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H)) * layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Tf = ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          (M + E) := ⟨_, rfl⟩
  rw [← hTf] at hT hL2 ⊢
  obtain ⟨X, hX⟩ : ∃ X : Matrix (ι × (((ι → ZMod n) × ι) × κ)) (((ι → ZMod n) × ι) × κ) ℂ,
      X = of fun (r : ι × (((ι → ZMod n) × ι) × κ)) (b : ((ι → ZMod n) × ι) × κ) ↦
        if r.1 = b.1.2 then torusDiffMatrix U r.2 (b.1.1, b.2) else 0 := ⟨_, rfl⟩
  rw [← hX] at hL2 ⊢
  obtain ⟨f, hfdef⟩ : ∃ f : BondOn S κ → ℂ,
      f = (X.submatrix id (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))ᴴ *ᵥ J :=
    ⟨_, rfl⟩
  rw [← hfdef] at hL2 ⊢
  obtain ⟨w, hwdef⟩ : ∃ w : BondOn S κ → ℂ,
      w = (Tf.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) Subtype.val)⁻¹ *ᵥ
        f := ⟨_, rfl⟩
  rw [← hwdef] at hL2 ⊢
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hH0 : 0 ≤ H :=
    (norm_nonneg _).trans (hJH (Classical.arbitrary ι) (0, Classical.arbitrary ι))
  have hΦ : 0 ≤ √(∑ r, ‖J r‖ ^ 2) := Real.sqrt_nonneg _
  have hΦ₀ := sqrt_sum_norm_sq_two_index_le_of_cell hgeom hc hJ hJH
  have hΦ₀' : √(∑ r, ‖J r‖ ^ 2) ≤ (Fintype.card ι * H) *
      √(layerScale L k Ω c ^ Fintype.card ι) := hΦ₀.trans_eq (by ring)
  have hpair := norm_star_dotProduct_extend_bondOn_le (cellSites_nonempty hc) hL2 hC hΦ
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  -- the averaged forcing on `S'` and the values outside `S'`
  have hf : ∀ z ∈ S', ∀ ν', layerScale L k Ω z * ‖euclideanField ((M - of fun b b' :
      ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) (z, ν')‖ ≤
      C * Real.exp (2 * Fintype.card ι * t) * v * layerSumConst (Fintype.card ι) L (μ / 2) *
        √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z _ ν'
    have h := mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le hgeom hϱ hsep hC hΦ hc
      hpair hΦ₀' hv hμ hμt hV hθ hcond' z ν'
    exact h.trans_eq (by ring)
  have hw : ∀ y ∉ S', ∀ ν', ‖euclideanField
      (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) (y, ν')‖ ≤
      C * Real.exp (2 * Fintype.card ι * t) * layerSumConst (Fintype.card ι) L (μ / 2) *
        √((L : ℝ) ^ Fintype.card ι) * (Fintype.card ι * H) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro y hy ν'
    have h := mul_norm_euclideanField_mulVec_le_of_star_dotProduct_le hgeom hϱ hsep hC hΦ hc
      hpair hΦ₀' zero_le_one hμ hμt
      (V := diagonal fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (0 : ℂ) else 1)
      (fun w' x' ν'' ↦ norm_euclideanField_scale_diagonal_scale_mulVec_le_of_layer_eq_zero hZ μ
        w' x' ν'') hθ hcond' y ν'
    have e : euclideanField ((diagonal fun b : ((ι → ZMod n) × ι) × κ ↦
        if b.1.1 ∈ S' then (0 : ℂ) else 1) *ᵥ fun b ↦
          Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0 b) (y, ν') =
        euclideanField
          (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) (y, ν') := by
      ext i
      simp [euclideanField, mulVec_diagonal, hy]
    have h1 := one_le_layerScale (k := k) (Ω := Ω) hgeom.one_le y
    calc _ ≤ layerScale L k Ω y * ‖euclideanField
          (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) (y, ν')‖ :=
          le_mul_of_one_le_left (norm_nonneg _) h1
      _ = layerScale L k Ω y * ‖euclideanField ((diagonal fun b : ((ι → ZMod n) × ι) × κ ↦
          if b.1.1 ∈ S' then (0 : ℂ) else 1) *ᵥ fun b ↦
            Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0 b)
              (y, ν')‖ := by rw [e]
      _ ≤ _ := h.trans_eq (by ring)
  -- the equation at the bonds based in `S'`
  have hTu : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ S' →
      (Tf *ᵥ Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) w 0) b =
        (Xᴴ *ᵥ J) b := by
    intro b hb
    have hb' : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S := Or.inl (hS' hb)
    have hTw : Tf.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) Subtype.val *ᵥ
        w = f := by
      rw [hwdef, mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec]
    have h1 := congrFun (submatrix_mulVec_eq_mulVec_extend
      (e := (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) Subtype.val_injective
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) Tf w) ⟨b, hb'⟩
    rw [hTw] at h1
    refine h1.symm.trans ?_
    rw [hfdef, conjTranspose_submatrix]
    rfl
  have hA₀ : 0 ≤ C * Real.exp (2 * Fintype.card ι * t) * v *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ Fintype.card ι) *
      (Fintype.card ι * H) := by
    have := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    positivity
  have hA₁ : 0 ≤ C * Real.exp (2 * Fintype.card ι * t) *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ Fintype.card ι) *
      (Fintype.card ι * H) := by
    have := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
    positivity
  have key := norm_euclideanField_le_of_mulVec_add_eq_conjTranspose_on hgeom hadj hϱ hϱL hsep
    hκ₀ hZ hU hGs hMs hcp hG (by positivity : 0 < μ / 4) hδ hcond hcE hE hsmall
    (J := J) (fun b hb ↦ by rw [← hTf, ← hX]; exact hTu b hb) hR0 hReq hRb hA₀ hA₁ hf hw x ν
  exact key.trans_eq (by ring)

end Generic


/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms norm_euclideanField_le_of_eq_add_componentwise_sub_on

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms layerScale_mul_norm_euclideanField_conjTranspose_mul_torusDiffMatrix_mulVec_le

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms mul_norm_euclideanField_curvature_mulVec_le_of_decay_one_local

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms conjTranspose_componentwise_torusDiffMatrix_mulVec_apply

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms norm_euclideanField_le_of_mulVec_add_eq_conjTranspose_on

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms norm_star_dotProduct_extend_bondOn_le

/-- depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax, substring := true) in
#print axioms norm_euclideanField_extend_inv_conjTranspose_le_of_dirichlet

end LatticeGauge.Multiscale
