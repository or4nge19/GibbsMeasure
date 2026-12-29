/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauBound

/-!
# The projected rough divergence `P D*`, `P = 1 - R(U)`

T. Bałaban, CMP 99 (1985), 389: `R(U)` is the Landau projection (3.25) and `P = I - R(U)`
(p. 399). With Dirichlet conditions outside a set `S`, the multiscale Green function
`G′ = (multiscaleOperatorOn S …)⁻¹`, an averaging `Q′` whose rows read one cell with entries of
norm at most `1`, and `K = Q′ G′² Q′*` (`cornerGreenSq`), the definition gives
`P = G′ Q′* K⁻¹ Q′ G′`, so `P D* = (G′ Q′* K⁻¹ Q′) (G′ D*)`: the rough divergence `G′ D*` (the third
entry of (3.42)) followed by the tail of the composite of `norm_landauComposite_mulVec_le`. The
weight of `P D*` is not obtained by transposing a weighted sup bound of `D P`, which would only
give a summability bound of the kernel in its first variable.

* `norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell`: REDUCTION of the third
  entry of (3.49), `|(P D*)_ν(x, x')|` (p. 399), summed over the sites `x'` of one input cell, to
  the first and third entries of (3.42) for `G′` (p. 397) and to (3.48) (p. 398): a bond field `J`
  with `‖(G′ D* J)(z)‖ ≤ B₂ ℓ(z) e^{-δ₂ ρ_c(z)} H` has
  `‖(P D* J)(y)‖ ≤ C H ℓ(c)^{-1} e^{-(δ₄/4) d(y, c)}`.
* `norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow`: the weighted form,
  `P D* : X_{m+1} → Y_m` at the rate `λ` of the source (`m = 0, 1` are `X₁ → Y₀`, `X₂ → Y₁`):
  `‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ d(x, c₀)}` gives `‖(P D* J)(y)‖ ≤ C′ A ℓ(y)^m e^{-λ d(y, c₀)}`,
  from the cell form on every cell and the cell sum of CMP 96 (1984), Lemma 2.1.
* `norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_cell`: the projected field
  `G′ R D* = G′ D* - G′ (P D*)` of a bond field on one cell obeys the rough-divergence cell bound
  again, `‖(G′ R D* J)(z)‖ ≤ (B₂ + C₃) ℓ(z) e^{-(δ₄/8 - b) ρ_c(z)} H`: the third entry of (3.42) for
  `G′` composed with the projection `R`, from the same premises.
* `norm_apply_le_of_forall_cell_bond_pow`: cell bounds `‖(T J)(z)‖ ≤ B ℓ(z)^s e^{-r ρ_c(z)} H` of a
  linear map of bond fields give `‖(T J)(z)‖ ≤ C A ℓ(z)^{s+m} e^{-λ d(z, c₀)}` for
  `‖J(x, μ)‖ ≤ A ℓ(x)^m e^{-λ d(x, c₀)}` (CMP 96 (1984), Lemma 2.1, at growing weights).
* `norm_apply_le_of_forall_cell_bond_pow_inv`: the same cell bounds give
  `‖(T J)(z)‖ ≤ C A ℓ(z)^{s-q} e^{-λ d(z, c₀)}` for `‖J(x, μ)‖ ≤ A ℓ(x)^{-q} e^{-λ d(x, c₀)}`,
  `q ≤ s`: a decaying source gives a growing output (`X₋₁ → X₁` at `q = 1`, `s = 2`).
* `norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow`: the weighted form of the
  corollary, `G′ R D* : X_{m+1} → Y_{m+2}` (`m = 0` is `X₁ → Y₂`), from its cell form and the
  cell sum above.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The projected rough divergence `P D*` on the bond fields of one cell** (REDUCTION of the
third entry of T. Bałaban, CMP 99 (1985), 389, (3.49), p. 399, summed over the input cell, to the
first and third entries of (3.42) for `G′`, p. 397, and to (3.48), p. 398). Inputs, all pointwise:
the cell bound `‖(G′ f)(x)‖ ≤ B₁ ℓ(x)² e^{-δ' ρ_c(x)} m₀` of the Dirichlet solution (`hG`, as in
`norm_landauComposite_mulVec_le`), the entry decay of `K⁻¹` (`hK`, as there), and the bound
`‖(G′ D* J)(z)‖ ≤ B₂ ℓ(z) e^{-δ₂ ρ_{c₀}(z)} H` of the given bond field `J` (`hu`; `D*` read on `S`,
`ρ_{c₀}` the layer distance to the cell of the corner `c₀`). Then, at every colour component on `S`,
`‖(P D* J)(y)‖ ≤ C H ℓ(c₀)^{-1} e^{-(δ₄/4) d(y, c₀)}` with `C` displayed, for
`0 < δ₄ ≤ min (δ₃ - d log L / (ϱ - 1)) (δ₂ - b)`, `0 ≤ b`, `log L ≤ b (ϱ - 1)`,
`2 log L ≤ (δ' - δ₄/2)(ϱ - 1)` and `2 d log L ≤ (δ₄/8)(ϱ - 1)`. AGAINST THE PRINT: the factor of
(3.49) is `(L^j η)^{-1}` at the output site `x ∈ Δ(y)`; here it is `ℓ(c₀)^{-1}` at the input cell,
which differs by at most `L e^{b ρ}` (crossing layers costs the decay, `pow_mul_natDist_le_exp`).
The proof: `P D* = G′ Q′* K⁻¹ Q′ (G′ D*)`, and `ℓ(z) ≤ L e^{b ρ} ℓ(z)² / ℓ(c₀)` turns `hu` into the
input of the tail of `norm_landauComposite_mulVec_le`, which is followed step by step. -/
theorem norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ B₂ δ₂ b H : ℝ} (hB₁ : 0 ≤ B₁) (hB₃ : 0 ≤ B₃)
    (hB₂ : 0 ≤ B₂) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄c : δ₄ ≤ δ₂ - b) (hbL : Real.log L ≤ b * (ϱ - 1))
    (hq : 2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ - 1))
    {c₀ : ι → ZMod n} (hc₀ : layerCorner L k Ω c₀ = c₀) (J : ((ι → ZMod n) × ι) × κ → ℂ)
    (hu : ∀ z, ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) z‖ ≤
      B₂ * layerScale L k Ω z *
        Real.exp (-(δ₂ * infLayerDist L k Ω (cellSites L k Ω c₀) (cellSites_nonempty hc₀) z)) * H)
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ‖((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) y‖ ≤
      B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))) * H / layerScale L k Ω c₀ *
        Real.exp (-(δ₄ / 2 / 2 * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hδ₅ : 0 < δ₂ - b := lt_of_lt_of_le hδ₄ hδ₄c
  have hℓc : 0 < layerScale L k Ω c₀ := layerScale_pos hL0 c₀
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  rw [multiscaleLandauProjection, sub_sub_cancel]
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set P := averageOn S L k Ω Q
  set K := cornerGreenSq S L k Ω U Q a
  -- the rough divergence of the source
  set u : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ :=
    G *ᵥ (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)
  set A₁ := B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι) * H / layerScale L k Ω c₀
  have hA₁ : 0 ≤ A₁ := by positivity
  have hu' : ∀ p : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ‖u p‖ ≤ A₁ * layerScale L k Ω p.1.1 ^ 2 *
      Real.exp (-((δ₂ - b) * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀)) := fun p ↦ by
    have h1 := norm_le_norm_euclideanField (Function.extend Subtype.val u 0) p.1.1 p.1.2
    have e : Function.extend Subtype.val u 0 (p.1.1, p.1.2) = u p :=
      Subtype.val_injective.extend_apply u 0 p
    rw [e] at h1
    have h2 := hu p.1.1
    have h3 := layerDist_le_infLayerDist_add hgeom hc₀ p.1.1
    have h4 := pow_mul_natDist_le_exp hgeom hsep hϱ1 hb 1 (by simpa using hbL) hc₀ p.1.1
    rw [pow_one] at h4
    have hpow : (L : ℝ) ^ layer k Ω c₀ ≤ (L : ℝ) ^ layer k Ω p.1.1 *
        (L : ℝ) ^ (1 * Nat.dist (layer k Ω c₀) (layer k Ω p.1.1)) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ hL1 (by unfold Nat.dist; omega)
    have hℓp : 0 < layerScale L k Ω p.1.1 := layerScale_pos hL0 _
    have hsc : layerScale L k Ω c₀ ≤ layerScale L k Ω p.1.1 * ((L : ℝ) *
        Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c₀) (cellSites_nonempty hc₀) p.1.1)) := by
      simp only [layerScale]
      exact hpow.trans (mul_le_mul_of_nonneg_left h4 (by positivity))
    have h12 : ‖u p‖ ≤ B₂ * layerScale L k Ω p.1.1 * Real.exp (-(δ₂ *
        infLayerDist L k Ω (cellSites L k Ω c₀) (cellSites_nonempty hc₀) p.1.1)) * H :=
      h1.trans h2
    generalize infLayerDist L k Ω (cellSites L k Ω c₀) (cellSites_nonempty hc₀) p.1.1 = ρ
      at h3 hsc h12
    generalize layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀ = D at h3 ⊢
    generalize layerScale L k Ω p.1.1 = ℓp at hℓp hsc h12 ⊢
    have e1 : Real.exp (-(δ₂ * ρ)) * Real.exp (b * ρ) ≤
        Real.exp ((δ₂ - b) * Fintype.card ι) * Real.exp (-((δ₂ - b) * D)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left h3 hδ₅.le])
    have hkey : B₂ * ℓp * Real.exp (-(δ₂ * ρ)) * H * layerScale L k Ω c₀ ≤
        B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι) * H * ℓp ^ 2 *
          Real.exp (-((δ₂ - b) * D)) :=
      calc B₂ * ℓp * Real.exp (-(δ₂ * ρ)) * H * layerScale L k Ω c₀
          ≤ B₂ * ℓp * Real.exp (-(δ₂ * ρ)) * H * (ℓp * ((L : ℝ) * Real.exp (b * ρ))) :=
            mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = B₂ * L * H * ℓp ^ 2 * (Real.exp (-(δ₂ * ρ)) * Real.exp (b * ρ)) := by ring
        _ ≤ B₂ * L * H * ℓp ^ 2 *
              (Real.exp ((δ₂ - b) * Fintype.card ι) * Real.exp (-((δ₂ - b) * D))) :=
            mul_le_mul_of_nonneg_left e1 (by positivity)
        _ = _ := by ring
    calc ‖u p‖ ≤ B₂ * ℓp * Real.exp (-(δ₂ * ρ)) * H := h12
      _ ≤ B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι) * H * ℓp ^ 2 *
            Real.exp (-((δ₂ - b) * D)) / layerScale L k Ω c₀ := (le_div_iff₀ hℓc).2 hkey
      _ = _ := by simp only [A₁]; ring
  -- the average
  have hv := norm_averageOn_mulVec_le hgeom hsupp hent S hA₁ hδ₅.le 2 c₀ u hu'
  -- the coarse inverse
  set A₂ := Fintype.card κ * A₁ * Real.exp ((δ₂ - b) * Fintype.card ι)
  have hA₂ : 0 ≤ A₂ := by positivity
  have hw := norm_mulVec_le_of_cornerGreenSq_decay hgeom hϱ1 hsep S hB₃ hA₂ hδ₅ hK hδ₄ hδ₄a hδ₄c
    (by nlinarith) c₀ (P *ᵥ u) hv
  -- the adjoint average
  set A₃ := B₃ * A₂ * (L : ℝ) ^ Fintype.card ι *
    (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))
  have hA₃ : 0 ≤ A₃ := by positivity
  have hg := norm_averageOn_conjTranspose_mulVec_le hgeom hsupp hent S hA₃
    (by positivity : 0 ≤ δ₄ / 2) 2 c₀ (K⁻¹ *ᵥ (P *ᵥ u)) hw
  set g := Pᴴ *ᵥ (K⁻¹ *ᵥ (P *ᵥ u))
  -- the coarse field as a source on the torus
  set F : (ι → ZMod n) × κ → ℂ := Function.extend Subtype.val g 0
  have hFS : (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ F q.1) = g :=
    funext fun q ↦ Subtype.val_injective.extend_apply _ _ _
  set A₄ := Fintype.card κ * (Fintype.card κ * A₃ * Real.exp (δ₄ / 2 * Fintype.card ι))
  have hA₄ : 0 ≤ A₄ := by positivity
  have hF : ∀ x, layerScale L k Ω x ^ 2 * ‖euclideanField F x‖ ≤
      A₄ * Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun x ↦ by
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
    by_cases hx : x ∈ S
    · have hcomp : ∀ i, ‖F (x, i)‖ ≤ Fintype.card κ * A₃ * Real.exp (δ₄ / 2 * Fintype.card ι) /
          layerScale L k Ω x ^ 2 * Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
        fun i ↦ by
          have e : F (x, i) = g ⟨(x, i), hx⟩ :=
            Subtype.val_injective.extend_apply g 0 ⟨(x, i), hx⟩
          rw [e]
          exact hg ⟨(x, i), hx⟩
      calc layerScale L k Ω x ^ 2 * ‖euclideanField F x‖
          ≤ layerScale L k Ω x ^ 2 * ∑ i, ‖F (x, i)‖ :=
            mul_le_mul_of_nonneg_left (norm_euclideanField_le_sum F x) (by positivity)
        _ ≤ layerScale L k Ω x ^ 2 * ∑ _i : κ, Fintype.card κ * A₃ *
              Real.exp (δ₄ / 2 * Fintype.card ι) / layerScale L k Ω x ^ 2 *
                Real.exp (-(δ₄ / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
            mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ hcomp i) (by positivity)
        _ = _ := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            simp only [A₄]
            field_simp
    · have hF0 : euclideanField F x = 0 := by
        ext i
        have e : F (x, i) = 0 := by
          simp only [F]
          rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hx (by
            have := q.2
            rw [hq] at this
            exact this)]
          rfl
        simp [euclideanField, e]
      rw [hF0, norm_zero, mul_zero]
      positivity
  -- the Dirichlet solution of the coarse field
  set Tsol : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      G.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val
  have hTsol : ∀ f, Tsol f = dirichletSolution S L k Ω U Q a f := fun f ↦ rfl
  have hD := norm_apply_le_of_forall_cell_of_decay hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ Tsol) id hB₁ (p := 2)
    (fun c hc f m₀ hfc hm z ↦ hG c hc f m₀ hfc hm z) 2 (half_pos hδ₄) le_rfl
    (by exact_mod_cast hq) hsum c₀ F hA₄ hF y.1.1
  -- assembling
  have hcomp : (G * Pᴴ * K⁻¹ * (P * G)) *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J) = G *ᵥ fun q ↦ F q.1 := by
    rw [hFS]
    simp only [g, u, ← mulVec_mulVec]
  rw [hcomp, inv_multiscaleOperatorOn_mulVec_apply S U Q a F y]
  have h1 := norm_le_norm_euclideanField (dirichletSolution S L k Ω U Q a F) y.1.1 y.1.2
  have hℓy := layerScale_pos (k := k) (Ω := Ω) hL0 y.1.1
  change layerScale L k Ω y.1.1 ^ 2 * ‖euclideanField (dirichletSolution S L k Ω U Q a F)
    y.1.1‖ ≤ _ at hD
  refine h1.trans ?_
  rw [← mul_le_mul_iff_of_pos_left (pow_pos hℓy 2)]
  refine hD.trans (le_of_eq ?_)
  simp only [id_eq, A₄, A₃, A₂, A₁]
  ring

/-- **The projected rough divergence `P D*` in weighted sup norms, `X_{m+1} → Y_m`** (REDUCTION of
the third entry of T. Bałaban, CMP 99 (1985), 389, (3.49), p. 399, in the weighted norms, to the
premises of `norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell` on every cell:
the first entry of (3.42) for `G′` (`hG`), (3.48) (`hK`) and the third entry of (3.42), the
rough-divergence bound of every bond field read on one cell (`hD`)). For a bond field with
`‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ d(x, c₀)}` (colour-vector norms),
`‖(P D* J)(y)‖ ≤ C L^m e^{λ d} e^{a d} S(d, L, a) A ℓ(y)^m e^{-λ d(y, c₀)}` at every colour
component on `S`, `C` the constant of the cell form, `a = δ₄/4 - b - λ > 0`, under
`m log L ≤ b (ϱ - 1)` and `2 d log L ≤ (a/2)(ϱ - 1)`; the rate `λ ≥ 0` of the source is kept.
`m = 0, 1` are the maps `X₁ → Y₀` and `X₂ → Y₁`. The proof: `J` is the sum of its parts on the
cells; the part on the cell of `c` is bounded by `A ℓ(c)^{m+1} e^{λ d} e^{-λ d(c, c₀)}`, the cell
form applies to it, `ℓ(c)^m ≤ ℓ(y)^m L^m e^{b ρ_c(y)}` (`pow_mul_natDist_le_exp`),
`ρ_c(y) ≤ d(y, c)`, and the sum over the cells is CMP 96 (1984), Lemma 2.1
(`sum_exp_neg_infLayerDist_le`). -/
theorem norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ B₂ δ₂ b : ℝ} (hB₁ : 0 ≤ B₁) (hB₃ : 0 ≤ B₃)
    (hB₂ : 0 ≤ B₂) (hb : 0 ≤ b)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (J : ((ι → ZMod n) × ι) × κ → ℂ)
      (H : ℝ), 0 ≤ H → (∀ e, J e ≠ 0 → layerCorner L k Ω e.1.1 = c) →
      (∀ w, ‖euclideanField J w‖ ≤ H) → ∀ z,
      ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) z‖ ≤
        B₂ * layerScale L k Ω z *
          Real.exp (-(δ₂ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) * H)
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄c : δ₄ ≤ δ₂ - b) (hbL : Real.log L ≤ b * (ϱ - 1))
    (hq : 2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ - 1))
    (m : ℕ) (hm : m * Real.log L ≤ b * (ϱ - 1)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrate : 0 < δ₄ / 2 / 2 - b - lam)
    (hcorner : 2 * Fintype.card ι * Real.log L ≤ (δ₄ / 2 / 2 - b - lam) / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ w, ‖euclideanField J w‖ ≤ A * layerScale L k Ω w.1 ^ (m + 1) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)))
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ‖((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) y‖ ≤
      B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))) * Real.exp (lam * Fintype.card ι) * (L : ℝ) ^ m *
        (Real.exp ((δ₄ / 2 / 2 - b - lam) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 - b - lam)) * A *
        layerScale L k Ω y.1.1 ^ m * Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hS₁ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) := layerSumConst_nonneg _ _ _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hℓy : 0 < layerScale L k Ω y.1.1 := layerScale_pos hL0 _
  have hr0 : 0 ≤ δ₄ / 2 / 2 - lam := by linarith
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA =
      B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))) := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  rw [← hCA]
  -- the parts of the source on the cells
  have hdec : J = ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) := by
    funext e
    rw [Finset.sum_apply]
    have hc0 : layerCorner L k Ω (layerCorner L k Ω e.1.1) = layerCorner L k Ω e.1.1 :=
      layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block e.1.1
    rw [Finset.sum_eq_single (⟨layerCorner L k Ω e.1.1, hc0⟩ :
        {c : ι → ZMod n // layerCorner L k Ω c = c})
      (fun c _ hc ↦ by
        rw [ite_eq_right_iff.2 fun h ↦ absurd (Subtype.ext h.symm) hc]) (by simp)]
    simp
  have hsplit : ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) y =
      ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
        ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
            fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0)) y := by
    conv_lhs => rw [hdec]
    rw [mulVec_sum, mulVec_sum, Finset.sum_apply]
  -- one cell
  have hpiece : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      ‖((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
            fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0)) y‖ ≤
        CA * Real.exp (lam * Fintype.card ι) * A *
          ((L : ℝ) ^ m * layerScale L k Ω y.1.1 ^ m) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c₀)) *
          Real.exp (-((δ₄ / 2 / 2 - b - lam) *
            infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) y.1.1)) := by
    intro c
    have hℓc : 0 < layerScale L k Ω c.1 := layerScale_pos hL0 _
    set Hc := A * layerScale L k Ω c.1 ^ (m + 1) * (Real.exp (lam * Fintype.card ι) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀))) with hHcdef
    have hHc : 0 ≤ Hc := by rw [hHcdef]; positivity
    have hsuppc : ∀ e : ((ι → ZMod n) × ι) × κ,
        (if layerCorner L k Ω e.1.1 = c.1 then J e else 0) ≠ 0 →
          layerCorner L k Ω e.1.1 = c.1 := fun e he ↦ by
      by_contra h
      exact he (by simp [h])
    have hbdc : ∀ w : (ι → ZMod n) × ι, ‖euclideanField
        (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w‖ ≤ Hc := fun w ↦ by
      by_cases hw : layerCorner L k Ω w.1 = c.1
      · have hfe : euclideanField (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w =
            euclideanField J w := by
          ext i
          simp [euclideanField, hw]
        obtain ⟨hℓ, hDc⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hw
        have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' c.1 w.1 c₀
        have hexp : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)) ≤
            Real.exp (lam * Fintype.card ι) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left hDc hlam, mul_le_mul_of_nonneg_left htri hlam]
        rw [hfe]
        refine (hJ w).trans ?_
        rw [hℓ]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      · have hfe : euclideanField (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w =
            0 := by
          ext i
          simp [euclideanField, hw]
        rw [hfe, norm_zero]
        exact hHc
    have hA1 := norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell hgeom hsep
      hϱ1 hsupp hent S hB₁ hB₃ hB₂ hb hHc hG hK hδ₄ hδ₄a hδ₄c hbL hq hsum c.2
      (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0)
      (hD c.1 c.2 (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) Hc hHc hsuppc
        hbdc) y
    rw [← hCA] at hA1
    -- the scales and the decay
    have h4 := pow_mul_natDist_le_exp hgeom hsep hϱ1 hb m hm c.2 y.1.1
    have hnat : layer k Ω c.1 * m ≤
        layer k Ω y.1.1 * m + m * Nat.dist (layer k Ω c.1) (layer k Ω y.1.1) := by
      have h1 : layer k Ω c.1 ≤ layer k Ω y.1.1 + Nat.dist (layer k Ω c.1) (layer k Ω y.1.1) := by
        unfold Nat.dist
        omega
      calc layer k Ω c.1 * m
          ≤ (layer k Ω y.1.1 + Nat.dist (layer k Ω c.1) (layer k Ω y.1.1)) * m :=
            Nat.mul_le_mul_right m h1
        _ = _ := by ring
    have hsc : layerScale L k Ω c.1 ^ m ≤ layerScale L k Ω y.1.1 ^ m * ((L : ℝ) ^ m *
        Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2)
          y.1.1)) := by
      simp only [layerScale, ← pow_mul]
      calc (L : ℝ) ^ (layer k Ω c.1 * m)
          ≤ (L : ℝ) ^ (layer k Ω y.1.1 * m + m * Nat.dist (layer k Ω c.1) (layer k Ω y.1.1)) :=
            pow_le_pow_right₀ hL1 hnat
        _ = (L : ℝ) ^ (layer k Ω y.1.1 * m) *
              (L : ℝ) ^ (m * Nat.dist (layer k Ω c.1) (layer k Ω y.1.1)) := pow_add _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hρD := infLayerDist_cellSites_le c.2 y.1.1
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' y.1.1 c.1 c₀
    have e2 : Hc / layerScale L k Ω c.1 = A * layerScale L k Ω c.1 ^ m *
        (Real.exp (lam * Fintype.card ι) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀))) := by
      rw [div_eq_iff hℓc.ne', hHcdef]
      ring
    generalize infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) y.1.1 = ρ
      at hsc hρD ⊢
    generalize layerDist 𝕋 (L : ℝ) k Ω y.1.1 c.1 = Dyc at hρD htri hA1
    generalize layerDist 𝕋 (L : ℝ) k Ω c.1 c₀ = Dc at htri e2
    generalize layerDist 𝕋 (L : ℝ) k Ω y.1.1 c₀ = Dy at htri ⊢
    have hexp : Real.exp (-(lam * Dc)) * Real.exp (b * ρ) * Real.exp (-(δ₄ / 2 / 2 * Dyc)) ≤
        Real.exp (-(lam * Dy)) * Real.exp (-((δ₄ / 2 / 2 - b - lam) * ρ)) := by
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left htri hlam, mul_le_mul_of_nonneg_left hρD hr0]
    calc _ ≤ CA * Hc / layerScale L k Ω c.1 * Real.exp (-(δ₄ / 2 / 2 * Dyc)) := hA1
      _ = CA * (A * layerScale L k Ω c.1 ^ m * (Real.exp (lam * Fintype.card ι) *
            Real.exp (-(lam * Dc)))) * Real.exp (-(δ₄ / 2 / 2 * Dyc)) := by
          rw [mul_div_assoc, e2]
      _ ≤ CA * (A * (layerScale L k Ω y.1.1 ^ m * ((L : ℝ) ^ m * Real.exp (b * ρ))) *
            (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) *
              Real.exp (-(δ₄ / 2 / 2 * Dyc)) := by
          gcongr
      _ = CA * Real.exp (lam * Fintype.card ι) * A *
            ((L : ℝ) ^ m * layerScale L k Ω y.1.1 ^ m) *
            (Real.exp (-(lam * Dc)) * Real.exp (b * ρ) * Real.exp (-(δ₄ / 2 / 2 * Dyc))) := by
          ring
      _ ≤ CA * Real.exp (lam * Fintype.card ι) * A *
            ((L : ℝ) ^ m * layerScale L k Ω y.1.1 ^ m) *
            (Real.exp (-(lam * Dy)) * Real.exp (-((δ₄ / 2 / 2 - b - lam) * ρ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by ring
  -- the sum over the cells
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hpiece c).trans ?_)
  rw [← Finset.mul_sum]
  have hS := sum_exp_neg_infLayerDist_le hgeom hϱ1 hsep hrate hcorner y.1.1
  refine (mul_le_mul_of_nonneg_left hS (by positivity)).trans (le_of_eq ?_)
  ring


/-- `G (R v) = G v - G ((1 - R) v)`, read through the extension by zero along an injection. -/
theorem extend_mulVec_mulVec_eq_sub {s t : Type*} [Fintype s] [DecidableEq s] {f : s → t}
    (hf : Function.Injective f) (G R : Matrix s s ℂ) (v : s → ℂ) :
    Function.extend f (G *ᵥ (R *ᵥ v)) 0 =
      Function.extend f (G *ᵥ v) 0 - Function.extend f (G *ᵥ ((1 - R) *ᵥ v)) 0 := by
  have e1 : G *ᵥ (R *ᵥ v) = G *ᵥ v - G *ᵥ ((1 - R) *ᵥ v) := by
    rw [← mulVec_sub, sub_mulVec, one_mulVec, sub_sub_cancel]
  rw [e1]
  funext x
  rw [Pi.sub_apply]
  by_cases hx : ∃ a, f a = x
  · obtain ⟨a, rfl⟩ := hx
    rw [hf.extend_apply, hf.extend_apply, hf.extend_apply, Pi.sub_apply]
  · rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx,
      Function.extend_apply' _ _ _ hx, Pi.zero_apply, sub_zero]

/-- **The difference of a rough-divergence term and a projected term** (real arithmetic of the
corollary of the cell form): from `‖W₁‖ ≤ B₂ ℓ e^{-δ₂ ρ} H`,
`‖W₂‖ ≤ K (M H / ℓ_c) ℓ² e^{-s D}`, `ℓ ≤ ℓ_c L′ e^{b ρ}`, `0 ≤ ρ ≤ D` and `s - b ≤ δ₂`,
`‖W₁ - W₂‖ ≤ (B₂ + K M L′) ℓ e^{-(s - b) ρ} H`. -/
theorem norm_sub_le_add_mul_of_le_of_le_div {E : Type*} [SeminormedAddCommGroup E] {W₁ W₂ : E}
    {B₂ K M H ℓz ℓc L' b s δ₂ ρ D : ℝ} (hB₂ : 0 ≤ B₂) (hK : 0 ≤ K) (hM : 0 ≤ M) (hH : 0 ≤ H)
    (hℓz : 0 < ℓz) (hℓc : 0 < ℓc) (hL' : 0 ≤ L') (hs : 0 ≤ s) (hρ0 : 0 ≤ ρ) (hρD : ρ ≤ D)
    (hδ : s - b ≤ δ₂) (h₁ : ‖W₁‖ ≤ B₂ * ℓz * Real.exp (-(δ₂ * ρ)) * H)
    (h₂ : ‖W₂‖ ≤ K * (M * H / ℓc) * ℓz ^ 2 * Real.exp (-(s * D)))
    (hsc : ℓz ≤ ℓc * (L' * Real.exp (b * ρ))) :
    ‖W₁ - W₂‖ ≤ (B₂ + K * M * L') * ℓz * Real.exp (-((s - b) * ρ)) * H := by
  have hq1 : ℓz / ℓc ≤ L' * Real.exp (b * ρ) := by
    rw [div_le_iff₀ hℓc]
    linarith
  have h₁' : ‖W₁‖ ≤ B₂ * ℓz * Real.exp (-((s - b) * ρ)) * H := by
    refine h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 ?_) (by positivity)) hH)
    nlinarith [mul_le_mul_of_nonneg_right hδ hρ0]
  have hex : Real.exp (b * ρ) * Real.exp (-(s * D)) ≤ Real.exp (-((s - b) * ρ)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_left hρD hs])
  have h₂' : ‖W₂‖ ≤ K * M * L' * ℓz * Real.exp (-((s - b) * ρ)) * H :=
    calc ‖W₂‖ ≤ K * (M * H / ℓc) * ℓz ^ 2 * Real.exp (-(s * D)) := h₂
      _ = K * M * H * ℓz * (ℓz / ℓc) * Real.exp (-(s * D)) := by ring
      _ ≤ K * M * H * ℓz * (L' * Real.exp (b * ρ)) * Real.exp (-(s * D)) := by gcongr
      _ = K * M * L' * ℓz * H * (Real.exp (b * ρ) * Real.exp (-(s * D))) := by ring
      _ ≤ K * M * L' * ℓz * H * Real.exp (-((s - b) * ρ)) :=
          mul_le_mul_of_nonneg_left hex (by positivity)
      _ = _ := by ring
  calc ‖W₁ - W₂‖ ≤ ‖W₁‖ + ‖W₂‖ := norm_sub_le _ _
    _ ≤ B₂ * ℓz * Real.exp (-((s - b) * ρ)) * H +
          K * M * L' * ℓz * Real.exp (-((s - b) * ρ)) * H := add_le_add h₁' h₂'
    _ = _ := by ring
/-- **The projected rough divergence `G′ R D*` on the bond fields of one cell** (T. Bałaban,
CMP 99 (1985), 389, with `R = R(U)` the Landau projection (3.25); a REDUCTION to the premises
of
`norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell`: the first and third
entries of (3.42) for `G′`, p. 397, and (3.48), p. 398). Since `R = 1 - P`,
`G′ R D* J = G′ D* J - G′ (P D* J)`: the first term is the rough-divergence bound `hu`, and the
second is `G′` applied to the field `P D* J`, which decays from the cell of `c₀` with the factor
`ℓ(c₀)^{-1}` (`norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell`), through the
cell bound `hG` and the cell sum (`norm_apply_le_of_forall_cell_of_decay`), with
`ℓ(z)² / ℓ(c₀) ≤ ℓ(z) L e^{b ρ}` (`layerScale_pow_le_mul_exp`) and `ρ_{c₀}(z) ≤ d(z, c₀)`. So
`‖(G′ R D* J)(z)‖ ≤ (B₂ + C₃) ℓ(z) e^{-(δ₄/8 - b) ρ_{c₀}(z)} H`, `C₃` displayed: the projected
field obeys the rough-divergence cell bound again, at a smaller rate, under
`2 d log L ≤ (δ₄/16)(ϱ - 1)` in the place of the condition `(δ₄/8)` of the cell form. -/
theorem norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_cell
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ B₂ δ₂ b H : ℝ} (hB₁ : 0 ≤ B₁) (hB₃ : 0 ≤ B₃)
    (hB₂ : 0 ≤ B₂) (hb : 0 ≤ b) (hH : 0 ≤ H)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄c : δ₄ ≤ δ₂ - b) (hbL : Real.log L ≤ b * (ϱ - 1))
    (hq : 2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ - 1))
    (hsum' : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 / 2 * (ϱ - 1))
    {c₀ : ι → ZMod n} (hc₀ : layerCorner L k Ω c₀ = c₀) (J : ((ι → ZMod n) × ι) × κ → ℂ)
    (hu : ∀ z, ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) z‖ ≤
      B₂ * layerScale L k Ω z *
        Real.exp (-(δ₂ * infLayerDist L k Ω (cellSites L k Ω c₀) (cellSites_nonempty hc₀) z)) * H)
    (z : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J))) 0) z‖ ≤
      (B₂ + B₁ * Real.exp ((δ₄ / 2 / 2 + δ₄ / 2 / 2) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) *
          (Fintype.card κ * (B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))))) * L) * layerScale L k Ω z *
        Real.exp (-((δ₄ / 2 / 2 / 2 - b) *
          infLayerDist L k Ω (cellSites L k Ω c₀) (cellSites_nonempty hc₀) z)) * H := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
  have hS₁ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) := layerSumConst_nonneg _ _ _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₃ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) :=
    layerSumConst_nonneg _ _ _
  have hℓc : 0 < layerScale L k Ω c₀ := layerScale_pos hL0 c₀
  have hℓz : 0 < layerScale L k Ω z := layerScale_pos hL0 z
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ - 1) := by
    have h1 : 0 ≤ δ₄ / 2 / 2 / 2 / 2 * (ϱ - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hδ'4 : δ₄ / 2 / 2 ≤ δ' := by
    have h1 : 0 ≤ (δ' - δ₄ / 2) * (ϱ - 1) := le_trans (by linarith) hq
    have h2 : 0 ≤ δ' - δ₄ / 2 := by nlinarith
    linarith
  obtain ⟨CA, hCA⟩ : ∃ CA : ℝ, CA =
      B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))) := ⟨_, rfl⟩
  have hCA0 : 0 ≤ CA := by rw [hCA]; positivity
  rw [← hCA]
  -- the cell form of `P D*`
  have hA := norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell hgeom hsep hϱ1
    hsupp hent S hB₁ hB₃ hB₂ hb hH hG hK hδ₄ hδ₄a hδ₄c hbL hq hsum hc₀ J hu
  rw [← hCA] at hA
  -- `G′ R v = G′ v - G′ (P v)`
  rw [extend_mulVec_mulVec_eq_sub Subtype.val_injective]
  set F : (ι → ZMod n) × κ → ℂ := Function.extend Subtype.val
    ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
      (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0
  have hFS : (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ F q.1) =
      (1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J) :=
    funext fun q ↦ Subtype.val_injective.extend_apply _ _ _
  have hdir : dirichletSolution S L k Ω U Q a F = Function.extend Subtype.val
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J))) 0 := by
    rw [dirichletSolution, hFS]
  rw [← hdir]
  -- the field `P D* J` as a decaying source
  have hF : ∀ x, layerScale L k Ω x ^ 0 * ‖euclideanField F x‖ ≤
      Fintype.card κ * CA * H / layerScale L k Ω c₀ *
        Real.exp (-(δ₄ / 2 / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun x ↦ by
    rw [pow_zero, one_mul]
    by_cases hx : x ∈ S
    · have hcomp : ∀ i, ‖F (x, i)‖ ≤ CA * H / layerScale L k Ω c₀ *
          Real.exp (-(δ₄ / 2 / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) := fun i ↦ by
        have e : F (x, i) = ((1 - multiscaleLandauProjection S L k Ω U Q a) *ᵥ
            (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) ⟨(x, i), hx⟩ :=
          Subtype.val_injective.extend_apply _ _ ⟨(x, i), hx⟩
        rw [e]
        exact hA ⟨(x, i), hx⟩
      calc ‖euclideanField F x‖ ≤ ∑ i, ‖F (x, i)‖ := norm_euclideanField_le_sum F x
        _ ≤ ∑ _i : κ, CA * H / layerScale L k Ω c₀ *
              Real.exp (-(δ₄ / 2 / 2 * layerDist 𝕋 (L : ℝ) k Ω x c₀)) :=
            sum_le_sum fun i _ ↦ hcomp i
        _ = _ := by
            rw [sum_const, card_univ, nsmul_eq_mul]
            ring
    · have hF0 : euclideanField F x = 0 := by
        ext i
        have e : F (x, i) = 0 := by
          simp only [F]
          rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hx (by
            have := q.2
            rw [hq] at this
            exact this)]
          rfl
        simp [euclideanField, e]
      rw [hF0, norm_zero]
      positivity
  -- `G′` on the decaying source
  set Tsol : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ((ι → ZMod n) × κ → ℂ) :=
    Function.ExtendByZero.linearMap ℂ ℂ
        (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      (multiscaleOperatorOn S L k Ω U Q a)⁻¹.mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val
  have hD := norm_apply_le_of_forall_cell_of_decay hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ Tsol) id hB₁ (p := 2)
    (fun c hc f m₀ hfc hm z ↦ hG c hc f m₀ hfc hm z) 0 (by positivity : 0 < δ₄ / 2 / 2) le_rfl
    (by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith) (by linarith))
    hsum' c₀ F (by positivity) hF z
  change layerScale L k Ω z ^ 0 * ‖euclideanField (dirichletSolution S L k Ω U Q a F) z‖ ≤
    B₁ * (L : ℝ) ^ 0 * Real.exp ((δ₄ / 2 / 2 + δ₄ / 2 / 2) * Fintype.card ι) *
      layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) *
        (Fintype.card κ * CA * H / layerScale L k Ω c₀) * layerScale L k Ω z ^ 2 *
          Real.exp (-(δ₄ / 2 / 2 / 2 * layerDist 𝕋 (L : ℝ) k Ω z c₀)) at hD
  simp only [pow_zero, one_mul, mul_one] at hD
  have hE : euclideanField (Function.extend Subtype.val
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0 -
      dirichletSolution S L k Ω U Q a F) z =
      euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) z -
      euclideanField (dirichletSolution S L k Ω U Q a F) z := by
    ext i
    simp [euclideanField]
  rw [hE]
  have hsc1 := layerScale_pow_le_mul_exp hgeom hsep hϱ1 hb 1 (by simpa using hbL) hc₀ z
  rw [pow_one, pow_one, pow_one] at hsc1
  exact norm_sub_le_add_mul_of_le_of_le_div hB₂ (by positivity) (by positivity) hH hℓz hℓc
    hL0' (by positivity) (infLayerDist_nonneg (L := L) (k := k) (Ω := Ω) _ z)
    (infLayerDist_cellSites_le hc₀ z) (by linarith) (hu z) hD hsc1

omit [DecidableEq κ] in
/-- **Cell bounds of a linear map of bond fields give its weighted bounds at growing weights**
(T. Bałaban, CMP 96 (1984), Lemma 2.1, for bond fields and the weights `ℓ^m`, `m ≥ 0`, with an
exponential weight kept at the rate of the source): if `T` sends every bond field read on the
bonds based in the cell of a corner `c`, with colour vectors of norm at most `H`, to
`‖(T J)(z)‖ ≤ B ℓ(z)^s e^{-r ρ_c(z)} H` (`ℓ(z)`, `ρ_c(z)` at the site `posZ z`), then a bond field
with `‖J(x, μ)‖ ≤ A ℓ(x)^m e^{-λ d(x, c₀)}` is sent to
`‖(T J)(z)‖ ≤ B L^m e^{2 λ d} e^{a d} S(d, L, a) A ℓ(z)^{s+m} e^{-λ d(z, c₀)}`, `a = r - b - λ`, for
`0 ≤ b`, `m log L ≤ b (ϱ - 1)`, `0 ≤ λ`, `a > 0` and `2 d log L ≤ (a/2)(ϱ - 1)`. The proof: the
parts of `J` on the cells, each bounded by `A ℓ(c)^m e^{λ d} e^{-λ d(c, c₀)}`;
`ℓ(c)^m ≤ ℓ(z)^m L^m e^{b ρ_c(z)}` (`pow_mul_natDist_le_exp`), `d(z, c) ≤ ρ_c(z) + d`, and the sum
over the cells (`sum_exp_neg_infLayerDist_le`). The negative-weight form on `BondOn` is
`norm_apply_le_of_forall_cell_bondOn`. -/
theorem norm_apply_le_of_forall_cell_bond_pow {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : (((ι → ZMod n) × ι) × κ → ℂ) →ₗ[ℂ] (Z → E))
    (posZ : Z → ι → ZMod n) {s : ℕ} {B r b : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (J : ((ι → ZMod n) × ι) × κ → ℂ)
      (H : ℝ), 0 ≤ H → (∀ e, J e ≠ 0 → layerCorner L k Ω e.1.1 = c) →
      (∀ w, ‖euclideanField J w‖ ≤ H) → ∀ z,
        ‖T J z‖ ≤ B * layerScale L k Ω (posZ z) ^ s *
          Real.exp (-(r * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * H)
    (m : ℕ) (hm : m * Real.log L ≤ b * (ϱ - 1)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrate : 0 < r - b - lam)
    (hcorner : 2 * Fintype.card ι * Real.log L ≤ (r - b - lam) / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ w, ‖euclideanField J w‖ ≤ A * layerScale L k Ω w.1 ^ m *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)))
    (z : Z) :
    ‖T J z‖ ≤ B * (L : ℝ) ^ m * Real.exp (2 * lam * Fintype.card ι) *
      (Real.exp ((r - b - lam) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (r - b - lam)) * A *
      layerScale L k Ω (posZ z) ^ (s + m) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hℓz : 0 < layerScale L k Ω (posZ z) := layerScale_pos hL0 _
  -- the parts of the source on the cells
  have hdec : J = ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) := by
    funext e
    rw [Finset.sum_apply]
    have hc0 : layerCorner L k Ω (layerCorner L k Ω e.1.1) = layerCorner L k Ω e.1.1 :=
      layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block e.1.1
    rw [Finset.sum_eq_single (⟨layerCorner L k Ω e.1.1, hc0⟩ :
        {c : ι → ZMod n // layerCorner L k Ω c = c})
      (fun c _ hc ↦ by
        rw [ite_eq_right_iff.2 fun h ↦ absurd (Subtype.ext h.symm) hc]) (by simp)]
    simp
  have hsplit : T J z = ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      T (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) z := by
    conv_lhs => rw [hdec]
    rw [map_sum, Finset.sum_apply]
  -- one cell
  have hpiece : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      ‖T (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) z‖ ≤
        B * (L : ℝ) ^ m * Real.exp (2 * lam * Fintype.card ι) * A *
          layerScale L k Ω (posZ z) ^ (s + m) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) *
          Real.exp (-((r - b - lam) *
            infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) (posZ z))) := by
    intro c
    have hℓc : 0 < layerScale L k Ω c.1 := layerScale_pos hL0 _
    set Hc := A * layerScale L k Ω c.1 ^ m * (Real.exp (lam * Fintype.card ι) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀))) with hHcdef
    have hHc : 0 ≤ Hc := by rw [hHcdef]; positivity
    have hsuppc : ∀ e : ((ι → ZMod n) × ι) × κ,
        (if layerCorner L k Ω e.1.1 = c.1 then J e else 0) ≠ 0 →
          layerCorner L k Ω e.1.1 = c.1 := fun e he ↦ by
      by_contra h
      exact he (by simp [h])
    have hbdc : ∀ w : (ι → ZMod n) × ι, ‖euclideanField
        (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w‖ ≤ Hc := fun w ↦ by
      by_cases hw : layerCorner L k Ω w.1 = c.1
      · have hfe : euclideanField (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w =
            euclideanField J w := by
          ext i
          simp [euclideanField, hw]
        obtain ⟨hℓ, hDc⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hw
        have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' c.1 w.1 c₀
        have hexp : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)) ≤
            Real.exp (lam * Fintype.card ι) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left hDc hlam, mul_le_mul_of_nonneg_left htri hlam]
        rw [hfe]
        refine (hJ w).trans ?_
        rw [hℓ, hHcdef]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      · have hfe : euclideanField (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w =
            0 := by
          ext i
          simp [euclideanField, hw]
        rw [hfe, norm_zero]
        exact hHc
    have h1 := hT c.1 c.2 (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) Hc hHc
      hsuppc hbdc z
    -- the scales and the decay
    have h4 := pow_mul_natDist_le_exp hgeom hsep hϱ1 hb m hm c.2 (posZ z)
    have hnat : layer k Ω c.1 * m ≤
        layer k Ω (posZ z) * m + m * Nat.dist (layer k Ω c.1) (layer k Ω (posZ z)) := by
      have h1 : layer k Ω c.1 ≤
          layer k Ω (posZ z) + Nat.dist (layer k Ω c.1) (layer k Ω (posZ z)) := by
        unfold Nat.dist
        omega
      calc layer k Ω c.1 * m
          ≤ (layer k Ω (posZ z) + Nat.dist (layer k Ω c.1) (layer k Ω (posZ z))) * m :=
            Nat.mul_le_mul_right m h1
        _ = _ := by ring
    have hsc : layerScale L k Ω c.1 ^ m ≤ layerScale L k Ω (posZ z) ^ m * ((L : ℝ) ^ m *
        Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2)
          (posZ z))) := by
      simp only [layerScale, ← pow_mul]
      calc (L : ℝ) ^ (layer k Ω c.1 * m)
          ≤ (L : ℝ) ^ (layer k Ω (posZ z) * m +
              m * Nat.dist (layer k Ω c.1) (layer k Ω (posZ z))) :=
            pow_le_pow_right₀ hL1 hnat
        _ = (L : ℝ) ^ (layer k Ω (posZ z) * m) *
              (L : ℝ) ^ (m * Nat.dist (layer k Ω c.1) (layer k Ω (posZ z))) := pow_add _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left h4 (by positivity)
    have hDz := layerDist_le_infLayerDist_add hgeom c.2 (posZ z)
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' (posZ z) c.1 c₀
    generalize infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) (posZ z) = ρ
      at h1 hsc hDz ⊢
    generalize layerDist 𝕋 (L : ℝ) k Ω (posZ z) c.1 = Dzc at hDz htri
    generalize layerDist 𝕋 (L : ℝ) k Ω c.1 c₀ = Dc at htri hHcdef
    generalize layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀ = Dz at htri ⊢
    have hexp : Real.exp (-(r * ρ)) * Real.exp (b * ρ) *
        (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc))) ≤
        Real.exp (2 * lam * Fintype.card ι) * Real.exp (-(lam * Dz)) *
          Real.exp (-((r - b - lam) * ρ)) := by
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left htri hlam, mul_le_mul_of_nonneg_left hDz hlam]
    calc _ ≤ B * layerScale L k Ω (posZ z) ^ s * Real.exp (-(r * ρ)) * Hc := h1
      _ = B * layerScale L k Ω (posZ z) ^ s * A * layerScale L k Ω c.1 ^ m *
            (Real.exp (-(r * ρ)) * (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) := by
          rw [hHcdef]
          ring
      _ ≤ B * layerScale L k Ω (posZ z) ^ s * A *
            (layerScale L k Ω (posZ z) ^ m * ((L : ℝ) ^ m * Real.exp (b * ρ))) *
            (Real.exp (-(r * ρ)) * (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) := by
          gcongr
      _ = B * (L : ℝ) ^ m * A *
            (layerScale L k Ω (posZ z) ^ s * layerScale L k Ω (posZ z) ^ m) *
            (Real.exp (-(r * ρ)) * Real.exp (b * ρ) *
              (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) := by ring
      _ ≤ B * (L : ℝ) ^ m * A *
            (layerScale L k Ω (posZ z) ^ s * layerScale L k Ω (posZ z) ^ m) *
            (Real.exp (2 * lam * Fintype.card ι) * Real.exp (-(lam * Dz)) *
              Real.exp (-((r - b - lam) * ρ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by
          rw [pow_add]
          ring
  -- the sum over the cells
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hpiece c).trans ?_)
  rw [← Finset.mul_sum]
  have hSum := sum_exp_neg_infLayerDist_le hgeom hϱ1 hsep hrate hcorner (posZ z)
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans (le_of_eq ?_)
  ring

omit [DecidableEq κ] in
/-- **Cell bounds of a linear map of bond fields give its weighted bounds from decaying sources to
growing outputs** (T. Bałaban, CMP 96 (1984), Lemma 2.1, for bond fields and the weights `ℓ^{-q}` of
the source, `q ≤ s`, with an exponential weight kept at the rate of the source): if `T` sends every
bond field read on the bonds based in the cell of a corner `c`, with colour vectors of norm at most
`H`, to `‖(T J)(z)‖ ≤ B ℓ(z)^s e^{-r ρ_c(z)} H` (`ℓ(z)`, `ρ_c(z)` at the site `posZ z`), then a
bond field with `‖J(x, μ)‖ ≤ A ℓ(x)^{-q} e^{-λ d(x, c₀)}` is sent to
`‖(T J)(z)‖ ≤ B L^q e^{2 λ d} e^{a d} S(d, L, a) A ℓ(z)^{s-q} e^{-λ d(z, c₀)}`, `a = r - b - λ`, for
`0 ≤ b`, `q log L ≤ b (ϱ - 1)`, `0 ≤ λ`, `a > 0` and `2 d log L ≤ (a/2)(ϱ - 1)`. At `q = 1`,
`s = 2` (the scale `ℓ²` of the cell bound of a Green function, the first entry of T. Bałaban,
CMP 99 (1985), 389, (3.42)) a source in `X₋₁` gives an output in `X₁`. The proof is that of
`norm_apply_le_of_forall_cell_bond_pow` with the scales compared the other way,
`ℓ(z)^q ≤ ℓ(c)^q L^q e^{b ρ_c(z)}` (`layerScale_pow_le_mul_exp`). -/
theorem norm_apply_le_of_forall_cell_bond_pow_inv {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : (((ι → ZMod n) × ι) × κ → ℂ) →ₗ[ℂ] (Z → E))
    (posZ : Z → ι → ZMod n) {s : ℕ} {B r b : ℝ} (hB : 0 ≤ B) (hb : 0 ≤ b)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (J : ((ι → ZMod n) × ι) × κ → ℂ)
      (H : ℝ), 0 ≤ H → (∀ e, J e ≠ 0 → layerCorner L k Ω e.1.1 = c) →
      (∀ w, ‖euclideanField J w‖ ≤ H) → ∀ z,
        ‖T J z‖ ≤ B * layerScale L k Ω (posZ z) ^ s *
          Real.exp (-(r * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * H)
    (q : ℕ) (hqs : q ≤ s) (hq : q * Real.log L ≤ b * (ϱ - 1)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrate : 0 < r - b - lam)
    (hcorner : 2 * Fintype.card ι * Real.log L ≤ (r - b - lam) / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ w, ‖euclideanField J w‖ ≤ A * (layerScale L k Ω w.1 ^ q)⁻¹ *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)))
    (z : Z) :
    ‖T J z‖ ≤ B * (L : ℝ) ^ q * Real.exp (2 * lam * Fintype.card ι) *
      (Real.exp ((r - b - lam) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (r - b - lam)) * A *
      layerScale L k Ω (posZ z) ^ (s - q) *
        Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hℓz : 0 < layerScale L k Ω (posZ z) := layerScale_pos hL0 _
  -- the parts of the source on the cells
  have hdec : J = ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) := by
    funext e
    rw [Finset.sum_apply]
    have hc0 : layerCorner L k Ω (layerCorner L k Ω e.1.1) = layerCorner L k Ω e.1.1 :=
      layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block e.1.1
    rw [Finset.sum_eq_single (⟨layerCorner L k Ω e.1.1, hc0⟩ :
        {c : ι → ZMod n // layerCorner L k Ω c = c})
      (fun c _ hc ↦ by
        rw [ite_eq_right_iff.2 fun h ↦ absurd (Subtype.ext h.symm) hc]) (by simp)]
    simp
  have hsplit : T J z = ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      T (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) z := by
    conv_lhs => rw [hdec]
    rw [map_sum, Finset.sum_apply]
  -- one cell
  have hpiece : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      ‖T (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) z‖ ≤
        B * (L : ℝ) ^ q * Real.exp (2 * lam * Fintype.card ι) * A *
          layerScale L k Ω (posZ z) ^ (s - q) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) *
          Real.exp (-((r - b - lam) *
            infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) (posZ z))) := by
    intro c
    have hℓc : 0 < layerScale L k Ω c.1 := layerScale_pos hL0 _
    set Hc := A * (layerScale L k Ω c.1 ^ q)⁻¹ * (Real.exp (lam * Fintype.card ι) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀))) with hHcdef
    have hHc : 0 ≤ Hc := by rw [hHcdef]; positivity
    have hsuppc : ∀ e : ((ι → ZMod n) × ι) × κ,
        (if layerCorner L k Ω e.1.1 = c.1 then J e else 0) ≠ 0 →
          layerCorner L k Ω e.1.1 = c.1 := fun e he ↦ by
      by_contra h
      exact he (by simp [h])
    have hbdc : ∀ w : (ι → ZMod n) × ι, ‖euclideanField
        (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w‖ ≤ Hc := fun w ↦ by
      by_cases hw : layerCorner L k Ω w.1 = c.1
      · have hfe : euclideanField (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w =
            euclideanField J w := by
          ext i
          simp [euclideanField, hw]
        obtain ⟨hℓ, hDc⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hw
        have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' c.1 w.1 c₀
        have hexp : Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)) ≤
            Real.exp (lam * Fintype.card ι) *
              Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω c.1 c₀)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left hDc hlam, mul_le_mul_of_nonneg_left htri hlam]
        rw [hfe]
        refine (hJ w).trans ?_
        rw [hℓ, hHcdef]
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
      · have hfe : euclideanField (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) w =
            0 := by
          ext i
          simp [euclideanField, hw]
        rw [hfe, norm_zero]
        exact hHc
    have h1 := hT c.1 c.2 (fun e ↦ if layerCorner L k Ω e.1.1 = c.1 then J e else 0) Hc hHc
      hsuppc hbdc z
    -- the scales and the decay
    have hℓz' := pow_pos hℓz q
    have hℓc' := pow_pos hℓc q
    have hsc : (layerScale L k Ω c.1 ^ q)⁻¹ ≤ (layerScale L k Ω (posZ z) ^ q)⁻¹ * ((L : ℝ) ^ q *
        Real.exp (b * infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2)
          (posZ z))) := by
      rw [← div_eq_inv_mul, le_div_iff₀ hℓz', inv_mul_le_iff₀ hℓc']
      exact layerScale_pow_le_mul_exp hgeom hsep hϱ1 hb q hq c.2 (posZ z)
    have hDz := layerDist_le_infLayerDist_add hgeom c.2 (posZ z)
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' (posZ z) c.1 c₀
    generalize infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) (posZ z) = ρ
      at h1 hsc hDz ⊢
    generalize layerDist 𝕋 (L : ℝ) k Ω (posZ z) c.1 = Dzc at hDz htri
    generalize layerDist 𝕋 (L : ℝ) k Ω c.1 c₀ = Dc at htri hHcdef
    generalize layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀ = Dz at htri ⊢
    have hexp : Real.exp (-(r * ρ)) * Real.exp (b * ρ) *
        (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc))) ≤
        Real.exp (2 * lam * Fintype.card ι) * Real.exp (-(lam * Dz)) *
          Real.exp (-((r - b - lam) * ρ)) := by
      simp only [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left htri hlam, mul_le_mul_of_nonneg_left hDz hlam]
    calc _ ≤ B * layerScale L k Ω (posZ z) ^ s * Real.exp (-(r * ρ)) * Hc := h1
      _ = B * layerScale L k Ω (posZ z) ^ s * A * (layerScale L k Ω c.1 ^ q)⁻¹ *
            (Real.exp (-(r * ρ)) * (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) := by
          rw [hHcdef]
          ring
      _ ≤ B * layerScale L k Ω (posZ z) ^ s * A *
            ((layerScale L k Ω (posZ z) ^ q)⁻¹ * ((L : ℝ) ^ q * Real.exp (b * ρ))) *
            (Real.exp (-(r * ρ)) * (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) := by
          gcongr
      _ = B * (L : ℝ) ^ q * A *
            (layerScale L k Ω (posZ z) ^ s * (layerScale L k Ω (posZ z) ^ q)⁻¹) *
            (Real.exp (-(r * ρ)) * Real.exp (b * ρ) *
              (Real.exp (lam * Fintype.card ι) * Real.exp (-(lam * Dc)))) := by ring
      _ ≤ B * (L : ℝ) ^ q * A *
            (layerScale L k Ω (posZ z) ^ s * (layerScale L k Ω (posZ z) ^ q)⁻¹) *
            (Real.exp (2 * lam * Fintype.card ι) * Real.exp (-(lam * Dz)) *
              Real.exp (-((r - b - lam) * ρ))) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = _ := by
          rw [pow_sub₀ _ hℓz.ne' hqs]
          ring
  -- the sum over the cells
  rw [hsplit]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun c _ ↦ hpiece c).trans ?_)
  rw [← Finset.mul_sum]
  have hSum := sum_exp_neg_infLayerDist_le hgeom hϱ1 hsep hrate hcorner (posZ z)
  refine (mul_le_mul_of_nonneg_left hSum (by positivity)).trans (le_of_eq ?_)
  ring

/-- **The projected rough divergence `G′ R D*` in weighted sup norms, `X_{m+1} → Y_{m+2}`**
(REDUCTION, to the premises of
`norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow`: the first and third entries
of T. Bałaban, CMP 99 (1985), 389, (3.42), p. 397, for `G′`, on every cell, and (3.48), p. 398;
`R` the Landau projection (3.25)). For a bond field with
`‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ d(x, c₀)}`,
`‖(G′ R D* J)(z)‖ ≤ C L^{m+1} e^{2 λ d} e^{a d} S(d, L, a) A ℓ(z)^{m+2} e^{-λ d(z, c₀)}` (written
`ℓ(z)^{1 + (m+1)}`), `C` the constant of the cell form
`norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_cell`,
`a = δ₄/8 - 2 b - λ > 0`, under `(m + 1) log L ≤ b (ϱ - 1)` and `2 d log L ≤ (a/2)(ϱ - 1)`; the
rate `λ ≥ 0` of the source is kept. `m = 0` is the map `X₁ → Y₂`. The proof: the cell form,
`G′ R D* = G′ D* - G′ (P D*)` on each cell, and `norm_apply_le_of_forall_cell_bond_pow` with
`s = 1`. -/
theorem norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ B₂ δ₂ b : ℝ} (hB₁ : 0 ≤ B₁) (hB₃ : 0 ≤ B₃)
    (hB₂ : 0 ≤ B₂) (hb : 0 ≤ b)
    (hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀)
    (hK : ∀ i j : CornerIndex L k Ω S κ, ‖(cornerGreenSq S L k Ω U Q a)⁻¹ i j‖ *
      (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
        Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(δ₃ * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)))
    (hD : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (J : ((ι → ZMod n) × ι) × κ → ℂ)
      (H : ℝ), 0 ≤ H → (∀ e, J e ≠ 0 → layerCorner L k Ω e.1.1 = c) →
      (∀ w, ‖euclideanField J w‖ ≤ H) → ∀ z,
      ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) z‖ ≤
        B₂ * layerScale L k Ω z *
          Real.exp (-(δ₂ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) * H)
    (hδ₄ : 0 < δ₄) (hδ₄a : δ₄ ≤ δ₃ - Fintype.card ι * (Real.log L / (ϱ - 1)))
    (hδ₄c : δ₄ ≤ δ₂ - b) (hbL : Real.log L ≤ b * (ϱ - 1))
    (hq : 2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ - 1))
    (hsum' : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 / 2 * (ϱ - 1))
    (m : ℕ) (hm : ((m + 1 : ℕ) : ℝ) * Real.log L ≤ b * (ϱ - 1)) {lam : ℝ} (hlam : 0 ≤ lam)
    (hrate : 0 < δ₄ / 2 / 2 / 2 - b - b - lam)
    (hcorner : 2 * Fintype.card ι * Real.log L ≤ (δ₄ / 2 / 2 / 2 - b - b - lam) / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (J : ((ι → ZMod n) × ι) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hJ : ∀ w, ‖euclideanField J w‖ ≤ A * layerScale L k Ω w.1 ^ (m + 1) *
      Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω w.1 c₀)))
    (z : ι → ZMod n) :
    ‖euclideanField (Function.extend Subtype.val
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ (multiscaleLandauProjection S L k Ω U Q a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ J))) 0) z‖ ≤
      (B₂ + B₁ * Real.exp ((δ₄ / 2 / 2 + δ₄ / 2 / 2) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) *
          (Fintype.card κ * (B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))))) * L) *
        (L : ℝ) ^ (m + 1) * Real.exp (2 * lam * Fintype.card ι) *
        (Real.exp ((δ₄ / 2 / 2 / 2 - b - b - lam) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2 - b - b - lam)) * A *
        layerScale L k Ω z ^ (1 + (m + 1)) *
          Real.exp (-(lam * layerDist 𝕋 (L : ℝ) k Ω z c₀)) := by
  have hS₁ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) := layerSumConst_nonneg _ _ _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₃ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) :=
    layerSumConst_nonneg _ _ _
  exact norm_apply_le_of_forall_cell_bond_pow hgeom hsep hϱ1
    (euclideanFieldLinearMap _ κ ∘ₗ Function.ExtendByZero.linearMap ℂ ℂ
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) ∘ₗ
      ((multiscaleOperatorOn S L k Ω U Q a)⁻¹.mulVecLin ∘ₗ
        (multiscaleLandauProjection S L k Ω U Q a).mulVecLin ∘ₗ
          ((torusDiffMatrix U).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ))ᴴ.mulVecLin))
    (fun x ↦ x) (s := 1)
    (B := (B₂ + B₁ * Real.exp ((δ₄ / 2 / 2 + δ₄ / 2 / 2) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) *
          (Fintype.card κ * (B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - b) * Fintype.card ι)) *
            Real.exp ((δ₂ - b) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))))) * L))
    (r := δ₄ / 2 / 2 / 2 - b) (by positivity) hb
    (fun c hc J' H hH hsuppJ hbdJ z' ↦
      (norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_cell hgeom hsep hϱ1 hsupp
        hent S hB₁ hB₃ hB₂ hb hH hG hK hδ₄ hδ₄a hδ₄c hbL hq hsum' hc J'
        (hD c hc J' H hH hsuppJ hbdJ) z').trans_eq (by rw [pow_one]))
    (m + 1) hm hlam hrate hcorner c₀ J hA hJ z

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_cell

/-- info:
'LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow

/-- info:
'LatticeGauge.Multiscale.extend_mulVec_mulVec_eq_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_mulVec_mulVec_eq_sub

/-- info:
'LatticeGauge.Multiscale.norm_sub_le_add_mul_of_le_of_le_div'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_sub_le_add_mul_of_le_of_le_div

/-- info:
'LatticeGauge.Multiscale.norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_cell

/-- info:
'LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_bond_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_bond_pow

/-- info:
'LatticeGauge.Multiscale.norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow

/-- info:
'LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_bond_pow_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_apply_le_of_forall_cell_bond_pow_inv
