/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletBootstrap

/-!
# Pointwise bounds of the `1`-form Green operator of a domain

T. Bałaban, CMP 99 (1985), 389, (3.42), entries 1 and 2 (p. 397), for the inverse of a `1`-form
operator `T = Δ₁(U) + M + E` read on the bonds of a domain `S`, at one geometry. The weighted decay
of `T⁻¹` bounds the solution at the sites outside a set `S'` (where the layer is `0`) and the
averaged part of the forcing; on `S'` the Dirichlet bootstrap of
`MultiscaleOneFormDirichletBootstrap` closes, the local part `E` absorbed with the curvature.

* `norm_euclideanField_le_of_mulVec_add_eq_on`: the Dirichlet bootstrap with a local part;
* `norm_euclideanField_mulVec_inv_cell_le_of_layer_eq_zero`: the solution at the sites of
  layer `0`;
* `norm_euclideanField_sub_mulVec_inv_cell_le_of_mem`: the forcing at the sites of `S'`;
* `norm_euclideanField_extend_inv_le_of_dirichlet`: the value and covariant gradient bounds of
  `T⁻¹ J` for `J` on one cell.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The Dirichlet bootstrap with a local part of the mass**: the bounds of
`norm_euclideanField_le_of_mulVec_eq_on` for `(Δ₁(U) + M + E) u = f` at the bonds based in `S'`,
with the forcing bound asked of `f - (M - M_s ⊗ 1) u` only, when `E` maps a field with
`‖g(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` to one with `‖(E g)(z, ν)‖ ≤ c_E N e^{-r D(r(z), c)}` at
the sites `z` of `S'`: `C_u = 2 c_p κ_r (A₀ + ((d L² κ₀ + 4 d) E_r + c_E) A₁) + 2 E_r A₁`,
`E_r = e^{r (2 d + 2)}`. -/
theorem norm_euclideanField_le_of_mulVec_add_eq_on (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    {S' : Finset (ι → ZMod n)}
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
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {r : ℝ} (hr : 0 < r) (hrδ : 2 * r ≤ δ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ r / 2 * (ϱ - 1)) {c : ι → ZMod n} {c_E : ℝ}
    (hcE : 0 ≤ c_E)
    (hE : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ,
      ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν, ‖euclideanField (E *ᵥ g) (z, ν)‖ ≤
        c_E * N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L r *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) ≤
        1 / 2)
    {u f : ((ι → ZMod n) × ι) × κ → ℂ}
    (hTu : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ S' →
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          (M + E)) *ᵥ u) b = f b)
    {A₀ A₁ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁)
    (hf : ∀ z ∈ S', ∀ ν, ‖euclideanField (f - (M - of fun b b' : ((ι → ZMod n) × ι) × κ ↦
        if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ u) (z, ν)‖ ≤
      A₀ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hw : ∀ y ∉ S', ∀ ν, ‖euclideanField u (y, ν)‖ ≤
      A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)))
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField u (x, ν)‖ ≤
        (2 * c_p * layerSumConst (Fintype.card ι) L r * (A₀ + ((Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
          4 * Fintype.card ι) * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) * A₁) +
          2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) * layerScale L k Ω x ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ u ((s.1, ν), s.2)) (x, μ)‖ ≤
      (2 * c_p * layerSumConst (Fintype.card ι) L r * (A₀ + ((Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
          4 * Fintype.card ι) * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) * A₁) +
          2 * Real.exp (r * (2 * Fintype.card ι + 2)) * A₁) * layerScale L k Ω x *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  classical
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
  have hw0 : ∀ b, b.1.1 ∈ S' → w b = 0 := fun b hb ↦ by simp [hw', hb]
  have hwb : ∀ y ν', ‖euclideanField w (y, ν')‖ ≤
      A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro y ν'
    by_cases hy : y ∈ S'
    · have e : euclideanField w (y, ν') = 0 := by
        ext i
        simp [euclideanField, hw', hy]
      rw [e, norm_zero]
      positivity
    · have e : euclideanField w (y, ν') = euclideanField u (y, ν') := by
        ext i
        simp [euclideanField, hw', hy]
      rw [e]
      exact hw y hy ν'
  have hwb2 : ∀ z μ, ‖euclideanField w (z, μ)‖ ≤ A₁ * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := fun z μ ↦ by
    have h1 : 1 ≤ layerScale L k Ω z ^ 2 := one_le_pow₀ (one_le_layerScale hgeom.one_le z)
    calc ‖euclideanField w (z, μ)‖ ≤
          A₁ * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := hwb z μ
      _ = A₁ * 1 * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
        rw [mul_one]
      _ ≤ A₁ * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by gcongr
  have hKv : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ,
      ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν', ‖euclideanField (Kc *ᵥ g) (z, ν')‖ ≤
        Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) * N *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro g N hN hle z hz ν'
    have h := norm_euclideanField_curvature_mulVec_le_of_decay_local hgeom hadj hκ₀ z (hU z hz)
      hr.le hN hle ν'
    rw [← hΔc, ← hKc] at h
    exact h
  have hKE : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ,
      ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν', ‖euclideanField ((Kc + E) *ᵥ g) (z, ν')‖ ≤
        (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) *
          N * Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro g N hN hle z hz ν'
    rw [add_mulVec, euclideanField_add]
    exact (norm_add_le _ _).trans ((add_le_add (hKv g N hN hle z hz ν')
      (hE g N hN hle z hz ν')).trans_eq (by ring))
  have hFb : ∀ z ∈ S', ∀ ν', ‖euclideanField (f - (M - Mc) *ᵥ u - E *ᵥ w - Kc *ᵥ w -
      (Δc + Mc) *ᵥ w) (z, ν')‖ ≤ (A₀ + ((Fintype.card ι * (L : ℝ) ^ 2 * κ₀ +
        4 * Fintype.card ι) * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E) * A₁) *
        Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z hz ν'
    have hexp : Real.exp (r * (2 * Fintype.card ι + 1)) ≤
        Real.exp (r * (2 * Fintype.card ι + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith only) hr.le)
    have h3 : ‖euclideanField ((Δc + Mc) *ᵥ w) (z, ν')‖ ≤
        Fintype.card ι * (4 * (Real.exp (r * (2 * Fintype.card ι + 2)) * A₁)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
      refine (norm_euclideanField_componentwise_mulVec_le_of_decay hgeom U hMs hMc hΔc hr.le hw0
        hwb hz ν').trans ?_
      calc Fintype.card ι * (2 * (2 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A₁ *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))))) =
          Fintype.card ι * (4 * (Real.exp (r * (2 * Fintype.card ι + 1)) * A₁)) *
            Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by ring
        _ ≤ _ := by gcongr
    rw [euclideanField_sub, euclideanField_sub, euclideanField_sub]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_sub_le _ _) le_rfl)) le_rfl).trans ((add_le_add (add_le_add
        (add_le_add (hf z hz ν') (hE w A₁ hA₁ hwb2 z hz ν')) (hKv w A₁ hA₁ hwb2 z hz ν'))
          h3).trans_eq ?_))
    ring
  have heqv : ∀ ν' (p : (ι → ZMod n) × κ), p.1 ∈ S' →
      (((torusDiffMatrix U)ᴴ * torusDiffMatrix U + Ms) *ᵥ fun s ↦ v ((s.1, ν'), s.2)) p =
        ((f - (M - Mc) *ᵥ u - E *ᵥ w - Kc *ᵥ w - (Δc + Mc) *ᵥ w) - (Kc + E) *ᵥ v)
          ((p.1, ν'), p.2) := by
    intro ν' p hp
    have hvec : f - (M + E - Mc) *ᵥ u - Kc *ᵥ w - (Δc + Mc) *ᵥ w - Kc *ᵥ v =
        (f - (M - Mc) *ᵥ u - E *ᵥ w - Kc *ᵥ w - (Δc + Mc) *ᵥ w) - (Kc + E) *ᵥ v := by
      rw [huvw]
      simp only [add_mulVec, sub_mulVec, mulVec_add]
      abel
    rw [mulVec_component_eq_of_mulVec_eq_on hMc hΔc hKc huvw hTu ν' p hp, hvec]
  have hcore := norm_euclideanField_le_of_eq_componentwise_sub_on hgeom hϱ hsep hGs hcp hG hr
    hrδ hcond (K := Kc + E)
    (c_K := Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (r * (2 * Fintype.card ι + 2)) + c_E)
    (by positivity) (u := v) (fun b hb ↦ by simp [hv, hb]) (hKE v) hsmall
    (F := f - (M - Mc) *ᵥ u - E *ᵥ w - Kc *ᵥ w - (Δc + Mc) *ᵥ w) (by positivity) hFb heqv x ν
  exact norm_euclideanField_le_of_eq_add hgeom hr.le huvw hA₁ x ν (fun y ↦ hwb y ν) hcore

omit [Fintype κ] [DecidableEq κ] in
/-- The extension by zero along a map of the bonds of `S` into those of the torus that keeps the
bond, read at a bond, is the extension by zero along `Subtype.val`. -/
theorem extend_bondOn_univ_apply {S : Finset (ι → ZMod n)}
    {e : BondOn S κ → BondOn (univ : Finset (ι → ZMod n)) κ} (hev : ∀ a, (e a).1 = a.1)
    (g : BondOn S κ → ℂ) (b : ((ι → ZMod n) × ι) × κ) :
    Function.extend e g 0 ⟨b, Or.inl (mem_univ _)⟩ =
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) g 0 b := by
  have he : Function.Injective e := fun a a' h ↦
    Subtype.ext ((hev a).symm.trans ((congrArg Subtype.val h).trans (hev a')))
  by_cases hb : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S
  · have h1 : e ⟨b, hb⟩ = ⟨b, Or.inl (mem_univ _)⟩ := Subtype.ext (hev _)
    rw [← h1, he.extend_apply]
    exact (Subtype.val_injective.extend_apply g 0 ⟨b, hb⟩).symm
  · have h1 : ¬∃ a, e a = ⟨b, Or.inl (mem_univ _)⟩ := fun ⟨a, ha⟩ ↦ hb (by
      rw [← (show a.1 = b from (hev a).symm.trans (congrArg Subtype.val ha))]
      exact a.2)
    have h2 : ¬∃ a : BondOn S κ, a.1 = b := fun ⟨a, ha⟩ ↦ hb (ha ▸ a.2)
    rw [Function.extend_apply' _ _ _ h1, Function.extend_apply' _ _ _ h2]
    rfl

omit [DecidableEq κ] in
/-- The colour vector of a `1`-form at a bond based at a corner `x` is at most the `ℓ²` norm of
the form on the bonds based in the cell of `x`. -/
theorem norm_euclideanField_le_sqrt_sum_filter_layerCorner (w : ((ι → ZMod n) × ι) × κ → ℂ)
    {x : ι → ZMod n} (hx : layerCorner L k Ω x = x) (ν : ι) :
    ‖euclideanField w (x, ν)‖ ≤
      √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = x),
        ‖w b‖ ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  have hsub : univ.map ⟨fun i : κ ↦ ((x, ν), i), fun i j h ↦ (Prod.ext_iff.1 h).2⟩ ⊆
      univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = x) := by
    intro b hb
    obtain ⟨i, -, rfl⟩ := mem_map.1 hb
    exact mem_filter.2 ⟨mem_univ _, hx⟩
  calc ∑ i, ‖(euclideanField w (x, ν)) i‖ ^ 2 =
        ∑ b ∈ univ.map ⟨fun i : κ ↦ ((x, ν), i), fun i j h ↦ (Prod.ext_iff.1 h).2⟩,
          ‖w b‖ ^ 2 := by
        rw [sum_map]
        rfl
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity

/-- **The row-to-cell bound of the restriction to the sites of layer `0`**: if every site outside
`S'` has layer `0`, `S 1_{S'ᶜ} S` obeys (27.5) with constant `1` at every rate `μ`. -/
theorem norm_euclideanField_scale_diagonal_scale_mulVec_le_of_layer_eq_zero
    {S' : Finset (ι → ZMod n)} (hZ : ∀ x ∉ S', layer k Ω x = 0) (μ : ℝ)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (0 : ℂ) else 1) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
        (x, ν)‖ ≤
      1 * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  by_cases hx : x ∈ S'
  · have e : euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ)) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (0 : ℂ) else 1) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
        (x, ν) = 0 := by
      ext i
      simp [euclideanField, diagonal_mul_diagonal, mulVec_diagonal, hx]
    rw [e, norm_zero]
    positivity
  · have hl := hZ x hx
    have hℓ : layerScale L k Ω x = 1 := by rw [layerScale, hl, pow_zero]
    have hcx : layerCorner L k Ω x = x := by
      ext μ'
      simp [layerCorner, hl, blockCorner]
    have e : euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ)) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (0 : ℂ) else 1) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
        (x, ν) = euclideanField w (x, ν) := by
      ext i
      simp [euclideanField, diagonal_mul_diagonal, mulVec_diagonal, hx, hℓ]
    rw [e, hℓ, hcx, one_pow, Real.sqrt_one, inv_one, one_mul, one_mul]
    refine (norm_euclideanField_le_sqrt_sum_filter_layerCorner w hcx ν).trans ?_
    calc √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = x),
          ‖w b‖ ^ 2) =
        Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω x x)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = x),
            ‖w b‖ ^ 2) := by
            rw [layerDist_self (Nat.cast_nonneg L), mul_zero, neg_zero, Real.exp_zero, one_mul]
      _ ≤ _ := single_le_sum (f := fun z ↦ Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω x z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2)) (fun z _ ↦ by positivity) (mem_univ x)

/-- **The row-to-cell bound of a restriction to the rows of `S'`**: if `S V S` obeys (27.5) at
the rows of `S'`, then `S (1_{S'} V) S` obeys it at every row. -/
theorem norm_euclideanField_scale_diagonal_mul_scale_mulVec_le {S' : Finset (ι → ZMod n)}
    {V : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {v μ : ℝ} (hv : 0 ≤ v)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ), ∀ x ∈ S', ∀ ν : ι,
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          V * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (1 : ℂ) else 0) * V) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
        (x, ν)‖ ≤
      v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hcomm : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (1 : ℂ) else 0) * V) *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) =
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (1 : ℂ) else 0) *
        (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * V *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) := by
    ext i j
    simp only [diagonal_mul, mul_diagonal]
    ring
  rw [hcomm, ← mulVec_mulVec]
  by_cases hx : x ∈ S'
  · have e : euclideanField (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          if b.1.1 ∈ S' then (1 : ℂ) else 0) *ᵥ
        ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * V *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w))
        (x, ν) = euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k Ω b.1.1 : ℂ)) * V *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
        (x, ν) := by
      ext i
      simp [euclideanField, mulVec_diagonal, hx]
    rw [e]
    exact hV w x hx ν
  · have e : euclideanField (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          if b.1.1 ∈ S' then (1 : ℂ) else 0) *ᵥ
        ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) * V *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w))
        (x, ν) = 0 := by
      ext i
      simp [euclideanField, mulVec_diagonal, hx]
    rw [e, norm_zero]
    positivity

omit [DecidableEq κ] in
/-- **The solution at the sites of layer `0`** ((27.7) at `V = 1_{S'ᶜ}`): if `G` obeys the first
estimate of (25.17) at rate `t` with constant `C` and every site outside `S'` has layer `0`, then
for `f` on the cell of a corner `c` with colour vectors of norm at most `M₀`, at `y ∉ S'`
`‖(G f)(y, ν)‖ ≤ √d C e^{2 d t} κ_{μ/2} L^{(d+2)/2} M₀ e^{-(μ/4) D(r(y), c)}`. -/
theorem norm_euclideanField_mulVec_inv_cell_le_of_layer_eq_zero [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ} {t C : ℝ}
    (hC : 0 ≤ C)
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {S' : Finset (ι → ZMod n)} (hZ : ∀ x ∉ S', layer k Ω x = 0) {μ : ℝ} (hμ : 0 < μ)
    (hμt : μ ≤ t) (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (y : ι → ZMod n) (hy : y ∉ S') (ν : ι) :
    ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (y, ν)‖ ≤
      √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
  classical
  have h := norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hG
    (V := diagonal fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (0 : ℂ) else 1)
    zero_le_one hμ hμt
    (fun w x ν' ↦ norm_euclideanField_scale_diagonal_scale_mulVec_le_of_layer_eq_zero hZ μ w x ν')
    hθ hcond hc hf hM y ν
  have e : euclideanField ((diagonal fun b : ((ι → ZMod n) × ι) × κ ↦
      if b.1.1 ∈ S' then (0 : ℂ) else 1) *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (y, ν) =
      euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (y, ν) := by
    ext i
    simp [euclideanField, mulVec_diagonal, hy]
  rw [e] at h
  exact h.trans_eq (by ring)

/-- **The forcing at the sites of `S'`** ((27.7) at `V` restricted to the rows of `S'`, plus the
source): under the hypotheses of `norm_euclideanField_mulVec_inv_cell_le` with the row-to-cell
bound of `S V S` asked at the rows of `S'` only, at `z ∈ S'`
`‖(f - V (G f))(z, ν)‖ ≤ (1 + √d C e^{2 d t} v κ_{μ/2} L^{(d+2)/2}) M₀ e^{-(μ/4) D(r(z), c)}`. -/
theorem norm_euclideanField_sub_mulVec_inv_cell_le_of_mem [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ} {t C : ℝ}
    (hC : 0 ≤ C)
    (hG : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn univ κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ (G *ᵥ f)‖ ≤ C * Real.exp (-D₀) *
        (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
    {S' : Finset (ι → ZMod n)}
    {V : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ} {v μ : ℝ} (hv : 0 ≤ v)
    (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ), ∀ x ∈ S', ∀ ν : ι,
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          V * diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1))
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {f : BondOn univ κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M₀)
    (z : ι → ZMod n) (hz : z ∈ S') (ν : ι) :
    ‖euclideanField ((fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) -
        V *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (z, ν)‖ ≤
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
  have hW : ∀ z' ν', ‖euclideanField (-((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
      if b.1.1 ∈ S' then (1 : ℂ) else 0) * V) *ᵥ
        fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)) (z', ν')‖ ≤
      √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z') c)) * M₀ := by
    intro z' ν'
    have h := norm_euclideanField_mulVec_inv_cell_le hgeom hϱ hsep hC hG hv hμ hμt
      (norm_euclideanField_scale_diagonal_mul_scale_mulVec_le hv hV) hθ hcond hc hf hM z' ν'
    have hneg : euclideanField (-((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
        if b.1.1 ∈ S' then (1 : ℂ) else 0) * V) *ᵥ
          fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)) (z', ν') =
        -euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          if b.1.1 ∈ S' then (1 : ℂ) else 0) * V) *ᵥ
            fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (z', ν') := rfl
    rw [hneg, norm_neg]
    exact h
  have hsum := norm_euclideanField_add_le_of_cell (fun b hb ↦ hf _ hb) hM hW z ν
  have e : euclideanField ((fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) -
      V *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (z, ν) =
      euclideanField ((fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) + -((diagonal
        (fun b : ((ι → ZMod n) × ι) × κ ↦ if b.1.1 ∈ S' then (1 : ℂ) else 0) * V) *ᵥ
          fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)) (z, ν) := by
    ext i
    simp only [euclideanField, PiLp.toLp_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      ← mulVec_mulVec, mulVec_diagonal, hz, ↓reduceIte, one_mul]
    ring
  rw [e]
  exact hsum.trans_eq (by ring)

/-- **Reduction of the first two inequalities of CMP 99 (3.42) for the inverse of a `1`-form
operator of a domain to the Dirichlet bootstrap** (one geometry; the premises named, their
instances at the print's operator owed in the row D0-(i)): for `T = Δ₁(U) + M + E`
read on the bonds of `S`, invertible, with `T⁻¹` obeying the first estimate of (25.17) at rate `t`
with constant `C` (`hL2`), a set `S' ⊆ S` outside which every site has layer `0`, the plaquettes at
the bonds based in `S'` within `κ₀ ℓ(p)⁻²` of `1`, a left inverse `G_s` of `Dᴴ D + M_s` with
Dirichlet conditions outside `S'` and the bounds (27.1), `M_s` not coupling `S'` to its complement,
the row-to-cell bound (27.5) of `S (M - M_s ⊗ 1) S` at the rows of `S'`, and `E` mapping a field
decaying like `N ℓ² e^{-(μ/4) D}` to one bounded by `c_E N e^{-(μ/4) D}` at the sites of `S'`:
for `J` on the bonds of `S` based in the cell of a corner `c`, with colour vectors of norm at most
`M₀`, `u = T⁻¹ J` extended by `0` has `‖u(x, ν)‖ ≤ C_u ℓ(x)² e^{-(μ/4) D(r(x), c)}` and
`‖(∇_U u_ν)(x, μ')‖ ≤ C_u ℓ(x) e^{-(μ/4) D(r(x), c)}` at every site, `C_u` explicit and linear in
`M₀`. -/
theorem norm_euclideanField_extend_inv_le_of_dirichlet [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hadj : ∀ x μ, layer k Ω (x + Pi.single μ 1) ≤ layer k Ω x + 1) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j < (𝕋).dist x y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {M E : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ}
    {S S' : Finset (ι → ZMod n)} (hS' : S' ⊆ S) (hZ : ∀ x ∉ S', layer k Ω x = 0)
    (hT : IsUnit (Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)).det)
    {t C : ℝ} (hC : 0 ≤ C)
    (hL2 : ∀ (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (D₀ : ℝ) (f g : BondOn S κ → ℂ),
      (∀ i, f i ≠ 0 → i.1.1.1 ∈ F) →
      (∀ i, g i ≠ 0 → D₀ ≤ t * infLayerDist L k Ω F hF i.1.1.1) →
      ‖star g ⬝ᵥ ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ f)‖ ≤
        C * Real.exp (-D₀) * (√(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖g i‖ ^ 2) *
          √(∑ i, layerScale L k Ω i.1.1.1 ^ 2 * ‖f i‖ ^ 2)))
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
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
      ∀ μ : ι, ‖euclideanField (torusDiffMatrix U *ᵥ (Gs *ᵥ g)) (x, μ)‖ ≤
        c_p * layerScale L k Ω x *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    {v μ : ℝ} (hv : 0 ≤ v) (hμ : 0 < μ) (hμt : μ ≤ t)
    (hV : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ), ∀ x ∈ S', ∀ ν : ι,
      ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
          (M - of fun b b' : ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then
            Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *
          diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
        v * (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
          ∑ z, Real.exp (-(μ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
            √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
              ‖w b‖ ^ 2))
    (hθ : ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ μ / 4 / 2 * (ϱ - 1)) (hδ : μ / 2 ≤ δ)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {c_E : ℝ} (hcE : 0 ≤ c_E)
    (hE : ∀ (g : ((ι → ZMod n) × ι) × κ → ℂ) (N : ℝ), 0 ≤ N → (∀ z μ',
      ‖euclideanField g (z, μ')‖ ≤ N * layerScale L k Ω z ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c))) →
      ∀ z ∈ S', ∀ ν, ‖euclideanField (E *ᵥ g) (z, ν)‖ ≤
        c_E * N * Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (hsmall : c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
      (Fintype.card ι * (L : ℝ) ^ 2 * κ₀ * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + c_E) ≤
        1 / 2)
    {J : BondOn S κ → ℂ} (hJ : ∀ i, J i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) {M₀ : ℝ}
    (hM : ∀ p, ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0) p‖ ≤ M₀)
    (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ J) 0) (x, ν)‖ ≤
      (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
          ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
              layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
                M₀ +
            ((Fintype.card ι * (L : ℝ) ^ 2 * κ₀ + 4 * Fintype.card ι) *
                Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + c_E) *
              (√(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
                layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
                  M₀)) +
        2 * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) *
          (√(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) * M₀)) *
        layerScale L k Ω x ^ 2 *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) ∧
    ∀ μ' : ι, ‖euclideanField (torusDiffMatrix U *ᵥ fun s ↦ Function.extend
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((Matrix.submatrix (((1 / 2 : ℝ) : ℂ) •
          ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U) +
          torusDiffMatrix U * (torusDiffMatrix U)ᴴ + (M + E))
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ))⁻¹ *ᵥ J) 0 ((s.1, ν), s.2))
        (x, μ')‖ ≤
      (2 * c_p * layerSumConst (Fintype.card ι) L (μ / 4) *
          ((1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
              layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
                M₀ +
            ((Fintype.card ι * (L : ℝ) ^ 2 * κ₀ + 4 * Fintype.card ι) *
                Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) + c_E) *
              (√(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
                layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) *
                  M₀)) +
        2 * Real.exp (μ / 4 * (2 * Fintype.card ι + 2)) *
          (√(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
            layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) * M₀)) *
        layerScale L k Ω x *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  obtain ⟨Tf, hTf⟩ : ∃ Tf : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      Tf = ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U) + torusDiffMatrix U * (torusDiffMatrix U)ᴴ +
          (M + E) := ⟨_, rfl⟩
  rw [← hTf] at hT hL2 ⊢
  obtain ⟨Ts, hTs⟩ : ∃ Ts : Matrix (BondOn S κ) (BondOn S κ) ℂ,
      Ts = Tf.submatrix (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) Subtype.val :=
    ⟨_, rfl⟩
  rw [← hTs] at hT hL2 ⊢
  obtain ⟨e, hedef⟩ : ∃ e : BondOn S κ → BondOn (univ : Finset (ι → ZMod n)) κ,
      e = fun i ↦ ⟨i.1, Or.inl (mem_univ _)⟩ := ⟨_, rfl⟩
  have hev : ∀ a, (e a).1 = a.1 := fun a ↦ by subst hedef; rfl
  have he : Function.Injective e := fun a a' h ↦
    Subtype.ext ((hev a).symm.trans ((congrArg Subtype.val h).trans (hev a')))
  have hM0 : 0 ≤ M₀ := (norm_nonneg _).trans (hM (0, Classical.arbitrary ι))
  have hκ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hcond' : 2 * Fintype.card ι * Real.log L ≤ μ / 4 * (ϱ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  -- the source on the torus and its support
  have hext : (fun b ↦ Function.extend e J 0 ⟨b, Or.inl (mem_univ _)⟩) =
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 :=
    funext (extend_bondOn_univ_apply hev J)
  have hJv : ∀ b : ((ι → ZMod n) × ι) × κ,
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 b ≠ 0 →
        layerCorner L k Ω b.1.1 = c := by
    intro b hb
    by_cases h : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S
    · have h1 : Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 b =
          J ⟨b, h⟩ := Subtype.val_injective.extend_apply J 0 ⟨b, h⟩
      exact hJ ⟨b, h⟩ (h1 ▸ hb)
    · have h1 : Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 b = 0 :=
        Function.extend_apply' _ _ _ fun ⟨a, ha⟩ ↦ h (ha ▸ a.2)
      exact absurd h1 hb
  have hfJ : ∀ i : BondOn (univ : Finset (ι → ZMod n)) κ, Function.extend e J 0 i ≠ 0 →
      layerCorner L k Ω i.1.1.1 = c := fun i hi ↦
    hJv i.1 fun h0 ↦ hi ((extend_bondOn_univ_apply hev J i.1).trans h0)
  have hM' : ∀ p, ‖euclideanField (fun b ↦ Function.extend e J 0 ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤
      M₀ := fun p ↦ by rw [hext]; exact hM p
  -- the solution on the torus
  have hu : (fun b ↦ ((Matrix.of fun i j ↦ Function.extend e
      (fun a ↦ Function.extend e (Ts⁻¹ a) 0 j) 0 i) *ᵥ Function.extend e J 0)
        ⟨b, Or.inl (mem_univ _)⟩) =
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (Ts⁻¹ *ᵥ J) 0 := by
    funext b
    have hcomp : Function.extend e J 0 ∘ e = J := funext fun a ↦ he.extend_apply J 0 a
    rw [Matrix.of_extend_mulVec_eq he, hcomp]
    exact extend_bondOn_univ_apply hev (Ts⁻¹ *ᵥ J) b
  -- `T u = J` at the bonds based in `S'`
  have hTu : ∀ b : ((ι → ZMod n) × ι) × κ, b.1.1 ∈ S' →
      (Tf *ᵥ Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        (Ts⁻¹ *ᵥ J) 0) b =
        Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 b := by
    intro b hb
    have hb' : b.1.1 ∈ S ∨ b.1.1 + Pi.single b.1.2 1 ∈ S := Or.inl (hS' hb)
    have h1 := congrFun (submatrix_mulVec_eq_mulVec_extend
      (e := (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)) Subtype.val_injective
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) Tf (Ts⁻¹ *ᵥ J)) ⟨b, hb'⟩
    rw [← hTs, mulVec_mulVec, mul_nonsing_inv _ hT, one_mulVec] at h1
    have h2 : Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 b =
        J ⟨b, hb'⟩ := Subtype.val_injective.extend_apply J 0 ⟨b, hb'⟩
    exact h1.symm.trans h2.symm
  -- the solution outside `S'` and the averaged forcing on `S'`
  have hw : ∀ y ∉ S', ∀ ν', ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (Ts⁻¹ *ᵥ J) 0) (y, ν')‖ ≤
      √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω y) c)) := by
    intro y hy ν'
    have h := norm_euclideanField_mulVec_inv_cell_le_of_layer_eq_zero hgeom hϱ hsep hC
      (norm_star_dotProduct_of_extend_mulVec_le hL2 hC he hev) hZ hμ hμt hθ hcond' hc hfJ hM'
      y hy ν'
    rw [hu] at h
    exact h
  have hf : ∀ z ∈ S', ∀ ν', ‖euclideanField (Function.extend
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) J 0 - (M - of fun b b' :
        ((ι → ZMod n) × ι) × κ ↦ if b.1.2 = b'.1.2 then Ms (b.1.1, b.2) (b'.1.1, b'.2) else 0) *ᵥ
      Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) (Ts⁻¹ *ᵥ J) 0)
        (z, ν')‖ ≤
      (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
        layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀ *
        Real.exp (-(μ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := by
    intro z hz ν'
    have h := norm_euclideanField_sub_mulVec_inv_cell_le_of_mem hgeom hϱ hsep hC
      (norm_star_dotProduct_of_extend_mulVec_le hL2 hC he hev) hv hμ hμt hV hθ hcond' hc hfJ hM'
      z hz ν'
    rw [hext, hu] at h
    exact h
  have hA₀ : 0 ≤ (1 + √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) * v *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) * M₀ := by
    positivity
  have hA₁ : 0 ≤ √(Fintype.card ι) * (C * Real.exp (2 * Fintype.card ι * t)) *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) * M₀ := by
    positivity
  exact norm_euclideanField_le_of_mulVec_add_eq_on hgeom hadj hϱ hsep hκ₀ hU hGs hMs hcp hG
    (by positivity : 0 < μ / 4) (by linarith) hcond hcE hE hsmall
    (fun b hb ↦ by rw [← hTf]; exact hTu b hb) hA₀ hA₁ hf hw x ν

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_of_mulVec_add_eq_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_of_mulVec_add_eq_on

/-- info:
'LatticeGauge.Multiscale.extend_bondOn_univ_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_bondOn_univ_apply

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_le_sqrt_sum_filter_layerCorner'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_le_sqrt_sum_filter_layerCorner

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_diagonal_scale_mulVec_le_of_layer_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_diagonal_scale_mulVec_le_of_layer_eq_zero

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_diagonal_mul_scale_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_diagonal_mul_scale_mulVec_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_mulVec_inv_cell_le_of_layer_eq_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_mulVec_inv_cell_le_of_layer_eq_zero

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_sub_mulVec_inv_cell_le_of_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_sub_mulVec_inv_cell_le_of_mem

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_extend_inv_le_of_dirichlet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_extend_inv_le_of_dirichlet
