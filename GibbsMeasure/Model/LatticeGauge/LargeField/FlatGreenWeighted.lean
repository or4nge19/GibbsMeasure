/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatFibreCriticality

/-!
# The weighted bounds of `G = 𝒯⁻¹` and of `G̃ = (1 - H 𝒬) G` at `U = 1`

T. Bałaban, CMP 99 (1985) 389 (CMP 99b; local `reference_docs/balaban1985-2`), (3.41)–(3.47) and
Theorems 3.3, 3.13, and CMP 102 (1985) 277 (CMP 102b; `balaban1985-3`), (158), (165)–(167). The
weighted norms are those of (3.41), `|A|_(α) = sup_j sup_{b ∈ Ω_j ∖ Ω_{j+1}} (L^j η)^{-α} |A(b)|`:
at `η = 1` (the carrier's lattice units; every operator below is homogeneous, so the units drop
out) `|f|_(-3) ≤ F` is `|f(x, ν)| ≤ F ℓ(x)^{-3}`, `ℓ(x) = L^{j(x)}` (`layerScale`), and the
first-order entries `|A|_(-1)`, `|∇A|_(-2)` read `ℓ(x)^{-1}`, `ℓ(x)^{-2}`.

* `norm_apply_le_of_forall_cell_bondOn`: **local to global for `1`-forms** (CMP 99b: "the global
  inequalities (3.47) are consequences of the local ones (3.42) and Lemma 2.1"): a linear map of
  `1`-forms with the cell-source bound of (3.42), decay measured from the corner of the observation
  point, maps `|·|_(-(m+p))` to `|·|_(-m)`. It is `norm_apply_le_of_forall_cell` read on the site
  fields with colours `ι × κ` (a `1`-form at `x` is the colour vector `(f(x, ν, i))_{ν, i}`).
* `exists_norm_inv_multiscaleOneFormOperator_weighted_le`: **CMP 99b (3.47) for `G = 𝒯⁻¹` at
  `U = 1`, `γ = -3`** (Theorem 3.3, the first, second and fourth inequalities):
  `|G f|_(-1)`, `|∇ G f|_(-2)`, `|Δ G f|_(-3) ≤ C |f|_(-3)`, uniformly in the volume, the depth,
  the domains, the axial order and the colour type; `C`, `ϱ₀` depend on `d` and `L` only. From the
  cell-source endpoint `exists_norm_euclideanField_inv_multiscaleOneFormOperator_le` (rs17 (27.9),
  (27.10)) at fixed rates.
* `isMultiscaleGeometry_const_univ_and_exists_ne_zero_forall_norm_le`: witness of its hypotheses
  on the one-cell torus with a nonzero source.
* `norm_dotProduct_le_of_kernel`: a row with the decay (161) of `H` against level data of size
  `m_c^d c₀` is at most `c₀ ℓ(x)^{-1}` times the count (162).
* `exists_norm_constrainedGreen_mulVec_weighted_le`: **the first-order bounds of
  `G̃ = (1 - H 𝒬) 𝒯⁻¹`** (one colour): `|G̃ f|_(-1)`, `|∇ G̃ f|_(-2) ≤ B₀ |f|_(-3)`, uniformly in
  the volume, the depth, the domains and the axial order — the bounds that CMP 102b (165) uses
  (F.md:145) and that R5 assumed.
* `exists_norm_le_max_of_eq_neg_constrainedGreen_of_source`,
  `exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source`: **the corrected CMP 102b
  (165)–(167), `A₁` term, at `U = 1` with no analytic hypothesis left**: R5
  (`exists_norm_le_max_of_eq_neg_constrainedGreen`) and its r18 form
  (`exists_norm_le_max_of_forall_star_dotProduct_eq_zero`) with the first-order hypotheses
  discharged (the originals are unchanged). Nonzero witness on the one-cell torus:
  `exists_ne_zero_eq_neg_constrainedGreen_mulVec` (by `one_sub_mul_mul_inv_mulVec_mulVec_eq_self`).

Not here: the nonlinear step of CMP 102b (123)–(127) (criticality on the `Q`-fibre, a hypothesis of
the second theorem exactly as in the r18 form; Divergences CMP102b-P4-C4); `κ` colours for `G̃`
(the variational `H` is one colour in the carrier); Dirichlet domains `Ω₀ ⊊ T`.
-/

@[expose] public section

open Finset Matrix Filter
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

universe u

/-! ### Colour vectors of `1`-forms and of site fields -/

section Colour

variable {X ι' κ : Type*} [Fintype ι'] [Fintype κ]

/-- The colour vector of one bond of a site field with colours `ι' × κ` is a sub-vector of the
colour vector at its site. -/
theorem norm_euclideanField_bond_le (g : X × (ι' × κ) → ℂ) (x : X) (ν : ι') :
    ‖euclideanField (fun b : (X × ι') × κ ↦ g (b.1.1, (b.1.2, b.2))) (x, ν)‖ ≤
      ‖euclideanField g x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  simp only [euclideanField, PiLp.toLp_apply, Fintype.sum_prod_type]
  exact single_le_sum (f := fun ν' ↦ ∑ j, ‖g (x, (ν', j))‖ ^ 2)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ ν)

/-- A site field whose colour vectors on the bonds at `x` have norm at most `c` has colour vector
of norm at most `#ι' c` at `x`. -/
theorem norm_euclideanField_site_le (v : (X × ι') × κ → ℂ) (x : X) {c : ℝ} (hc : 0 ≤ c)
    (hv : ∀ ν, ‖euclideanField v (x, ν)‖ ≤ c) :
    ‖euclideanField (fun q : X × (ι' × κ) ↦ v ((q.1, q.2.1), q.2.2)) x‖ ≤
      Fintype.card ι' * c := by
  have hsq : ‖euclideanField (fun q : X × (ι' × κ) ↦ v ((q.1, q.2.1), q.2.2)) x‖ ^ 2 =
      ∑ ν, ‖euclideanField v (x, ν)‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, euclideanField, Fintype.sum_prod_type]
  have hcard : (Fintype.card ι' : ℝ) ≤ (Fintype.card ι' : ℝ) ^ 2 := by
    exact_mod_cast Nat.le_self_pow two_ne_zero _
  have hle : ∑ ν, ‖euclideanField v (x, ν)‖ ^ 2 ≤ (Fintype.card ι' * c) ^ 2 :=
    calc ∑ ν, ‖euclideanField v (x, ν)‖ ^ 2 ≤ ∑ _ν : ι', c ^ 2 :=
          sum_le_sum fun ν _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hv ν) 2
      _ = Fintype.card ι' * c ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      _ ≤ (Fintype.card ι' : ℝ) ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg c)
      _ = (Fintype.card ι' * c) ^ 2 := (mul_pow _ _ _).symm
  rw [← hsq] at hle
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hle

end Colour

/-! ### Local to global for `1`-forms -/

section Global

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- `ρ_c(x) ≤ D(y, c) + d`: the layer distance from the cell of a corner `c` to `x` is at most the
layer distance from the corner `y` of `x` to `c` plus `d` (`d(x, y) ≤ d`). -/
theorem infLayerDist_cellSites_le_layerDist_layerCorner_add (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (x : ι → ZMod n) :
    infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x ≤
      layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c + Fintype.card ι := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 := infLayerDist_cellSites_le hc x
  have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x (layerCorner L k Ω x) c
  have h3 := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
  rw [layerDist_comm hL0] at h3
  linarith

/-- **Local bounds on cells give the global weighted bounds, for `1`-forms** (CMP 99b (3.42) ⇒
(3.47), by CMP 96 Lemma 2.1): if a linear map `T` of `1`-forms satisfies, for every source
supported on the bonds based in the cell of a corner `c` with colour vectors of norm at most `M`,
`‖(T f)(z)‖ ≤ B ℓ(z)^p e^{-δ D(y, c)} M` (`y` the corner of the site of `z`), then
`‖(T f)(z)‖ ≤ B W F ℓ(z)^{-m}` whenever `‖f(x, ν)‖ ≤ F ℓ(x)^{-(m+p)}`, with
`W = e^{δ d} L^{m+p} e^{δ d / 2} S(d, L, δ / 2) d`, under `(m + p) log L ≤ (δ / 2)(ϱ - 1)` and
`2 d log L ≤ (δ / 4)(ϱ - 1)`. -/
theorem norm_apply_le_of_forall_cell_bondOn {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ] (Z → E))
    (posZ : Z → ι → ZMod n) {p : ℕ} {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ)
    (hT : ∀ c : ι → ZMod n, layerCorner L k Ω c = c →
      ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c) → ∀ M : ℝ,
      (∀ q, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) q‖ ≤ M) → ∀ z,
        ‖T f z‖ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) * M)
    (m : ℕ) (hq : ((m + p : ℕ) : ℝ) * Real.log L ≤ δ / 2 * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ / 2 / 2 * (ϱ - 1))
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) {F : ℝ} (hF : 0 ≤ F)
    (hf : ∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      F * (layerScale L k Ω x ^ (m + p))⁻¹) (z : Z) :
    ‖T f z‖ ≤ B * (Real.exp (δ * Fintype.card ι) * (L : ℝ) ^ (m + p) *
        (Real.exp (δ / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ / 2)) *
        Fintype.card ι) * F * (layerScale L k Ω (posZ z) ^ m)⁻¹ := by
  have hL0 : 0 < L := hgeom.one_le
  set R : ((ι → ZMod n) × (ι × κ) → ℂ) →ₗ[ℂ] (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
      (i.1.1.1, (i.1.1.2, i.1.2)) with hR
  have hT' : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c)
      (h : (ι → ZMod n) × (ι × κ) → ℂ) (m₀ : ℝ),
      (∀ y, h y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField h y‖ ≤ m₀) → ∀ z,
        ‖(T ∘ₗ R) h z‖ ≤ B * Real.exp (δ * Fintype.card ι) * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * m₀ := by
    intro c hc h m₀ hh hm z
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm 0)
    have h1 := hT c hc (R h) (fun i hi ↦ hh _ hi) m₀
      (fun q ↦ (norm_euclideanField_bond_le h q.1 q.2).trans (hm q.1)) z
    have hρ := infLayerDist_cellSites_le_layerDist_layerCorner_add hgeom hc (posZ z)
    have he : Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) ≤
        Real.exp (δ * Fintype.card ι) * Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c)
          (cellSites_nonempty hc) (posZ z))) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hℓ : 0 ≤ layerScale L k Ω (posZ z) ^ p := (pow_pos (layerScale_pos hL0 _) p).le
    calc ‖(T ∘ₗ R) h z‖ = ‖T (R h) z‖ := rfl
      _ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω (posZ z)) c)) * m₀ := h1
      _ ≤ B * layerScale L k Ω (posZ z) ^ p * (Real.exp (δ * Fintype.card ι) *
          Real.exp (-(δ * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z)))) * m₀ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (mul_nonneg hB hℓ)) hm0
      _ = _ := by ring
  set g : (ι → ZMod n) × (ι × κ) → ℂ :=
    fun q ↦ f ⟨((q.1, q.2.1), q.2.2), Or.inl (mem_univ _)⟩ with hgdef
  have hRg : R g = f := funext fun _ ↦ rfl
  have hg : ∀ y, layerScale L k Ω y ^ (m + p) * ‖euclideanField g y‖ ≤ Fintype.card ι * F := by
    intro y
    have hℓ := pow_pos (layerScale_pos (k := k) (Ω := Ω) hL0 y) (m + p)
    have h := norm_euclideanField_site_le (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) y
      (mul_nonneg hF (inv_nonneg.2 hℓ.le)) (hf y)
    calc layerScale L k Ω y ^ (m + p) * ‖euclideanField g y‖
        ≤ layerScale L k Ω y ^ (m + p) *
            (Fintype.card ι * (F * (layerScale L k Ω y ^ (m + p))⁻¹)) :=
          mul_le_mul_of_nonneg_left h hℓ.le
      _ = Fintype.card ι * F := by field_simp
  have key := norm_apply_le_of_forall_cell hgeom hsep hϱ1 (T ∘ₗ R) posZ
    (mul_nonneg hB (Real.exp_pos _).le) hδ hT' m hq hsum g hg z
  rw [LinearMap.comp_apply, hRg] at key
  have hℓm := pow_pos (layerScale_pos (k := k) (Ω := Ω) hL0 (posZ z)) m
  rw [le_mul_inv_iff₀ hℓm]
  calc ‖T f z‖ * layerScale L k Ω (posZ z) ^ m = layerScale L k Ω (posZ z) ^ m * ‖T f z‖ :=
        mul_comm _ _
    _ ≤ _ := key
    _ = _ := by ring

end Global

/-! ### CMP 99b (3.47) for `G = 𝒯⁻¹` at `U = 1` -/

section Uniform

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

variable (ι) in
/-- **CMP 99b (3.47) for the `1`-form propagator `G = 𝒯⁻¹` at `U = 1`, `γ = -3`** (Theorem 3.3
with (3.42), first, second and fourth inequalities, summed by Lemma 2.1 of CMP 96; local
`reference_docs/balaban1985-2`, A.md:335–443): for `L ≥ 2` there are `C ≥ 0` and `ϱ₀`, depending on
`d = #ι` and `L` only, such that for every torus side `n`, depth `k`, multiscale geometry separated
by `ϱ ≥ ϱ₀`, axial order `o`, colour type `κ` and `1`-form `f` with `|f|_(-3) ≤ F`
(`‖f(x, ν)‖ ≤ F ℓ(x)^{-3}`, colour-vector norms),

  `‖(G f)(x, ν)‖ ≤ C F ℓ(x)^{-1}`, `‖(G f)(x + e_μ, ν) - (G f)(x, ν)‖ ≤ C F ℓ(x)^{-2}`,
  `‖(Δ G f)(x, ν)‖ ≤ C F ℓ(x)^{-3}`,

`G = 𝒯⁻¹`, `𝒯 = multiscaleOneFormOperator` at the axial cell sums and `a = 1`, `Δ = ½ C* C + D D*`
the componentwise Laplacian: `|G f|_(-1)`, `|∇ G f|_(-2)`, `|Δ G f|_(-3) ≤ C |f|_(-3)`. Proof: the
cell-source bounds `exists_norm_euclideanField_inv_multiscaleOneFormOperator_le` (rs17 (27.9),
(27.10)) at the rates `ν = min λ λ_K / 4`, `μ = t` the smallest admissible, summed over the cells by
`norm_apply_le_of_forall_cell_bondOn` with `δ = t / 8`. The witness of the hypotheses is
`isMultiscaleGeometry_const_univ_and_exists_ne_zero_forall_norm_le`. -/
theorem exists_norm_inv_multiscaleOneFormOperator_weighted_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ C ϱ₀ : ℝ, 0 ≤ C ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ)
      (F : ℝ),
      (∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        F * (layerScale L k Ω x ^ 3)⁻¹) →
    ∀ (x : ι → ZMod n) (ν : ι),
      ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹ *ᵥ f)
            ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ C * F * (layerScale L k Ω x)⁻¹ ∧
      (∀ μ : ι, ‖euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹ *ᵥ f)
            ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ 1, ν) -
          euclideanField (fun b ↦ ((multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹ *ᵥ f)
            ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ C * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ ((multiscaleOneFormOperator univ L k Ω
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
          (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹ *ᵥ f)
            ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤ C * F * (layerScale L k Ω x ^ 3)⁻¹ := by
  obtain ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₁, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₁, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_le ι hL one_pos
  have hd : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hl := layerSumConst_nonneg (Fintype.card ι) L
  set ν : ℝ := min lam lamK / 4 with hν
  have hν0 : 0 < ν := div_pos (lt_min hlam hlamK) four_pos
  have hν1 : 4 * ν ≤ lam := by rw [hν]; linarith only [min_le_left lam lamK]
  have hν2 : 4 * ν ≤ lamK := by rw [hν]; linarith only [min_le_right lam lamK]
  set T₃ : ℝ := γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
    (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
      (c_K * layerSumConst (Fintype.card ι) L ν) +
      1 * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2)))
  have hT₃ : 0 < T₃ := div_pos hγ (mul_pos (mul_pos (by norm_num) (mul_pos (Real.exp_pos _)
    (add_pos (mul_pos two_pos hd) (div_pos two_pos hν0)))) (add_pos_of_pos_of_nonneg one_pos
      (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg hcK (hl ν))) (by positivity))))
  set T₄ : ℝ := √(γ / (8 * (2 * Fintype.card ι * Real.exp 1)))
  have hT₄ : 0 < T₄ := Real.sqrt_pos.2 (div_pos hγ (mul_pos (by norm_num)
    (mul_pos (mul_pos two_pos hd) (Real.exp_pos 1))))
  set t : ℝ := min (min (ν / 4) (δ_p / 8)) (min (min 1 (ν / 2)) (min T₃ T₄))
  have ht0 : 0 < t := lt_min (lt_min (div_pos hν0 four_pos) (div_pos hδp (by norm_num)))
    (lt_min (lt_min one_pos (half_pos hν0)) (lt_min hT₃ hT₄))
  have ht1 : t ≤ ν / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have ht2 : t ≤ δ_p / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have ht3 : t ≤ 1 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht4 : t ≤ ν / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht5 : t ≤ T₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht6 : t ≤ T₄ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ht8 : 0 < t / 8 := div_pos ht0 (by norm_num)
  have hev : ∀ᶠ ϱ in atTop, ϱ₁ ≤ ϱ ∧ Real.log L / (ϱ - 1) ≤ ν ∧
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 ∧
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ t / 4 ∧
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) ∧
      2 * Fintype.card ι * Real.log L ≤ t / 8 / 2 * (ϱ - 1) ∧ 4 * Fintype.card ι * L ≤ ϱ ∧
      3 * Real.log L ≤ t / 8 / 2 * (ϱ - 1) ∧
      2 * Fintype.card ι * Real.log L ≤ t / 8 / 2 / 2 * (ϱ - 1) :=
    (eventually_ge_atTop ϱ₁).and
      (((eventually_mul_div_sub_one_le 1 (Real.log L) hν0).mono fun _ h ↦ by
        rwa [one_mul] at h).and
      ((eventually_mul_div_sub_one_le _ _ (half_pos hδp)).and
      ((eventually_mul_div_sub_one_le _ _ (div_pos ht0 four_pos)).and
      ((eventually_le_mul_sub_one _ (half_pos hν0)).and
      ((eventually_le_mul_sub_one _ (half_pos ht8)).and
      ((eventually_ge_atTop _).and
      ((eventually_le_mul_sub_one _ (half_pos ht8)).and
      (eventually_le_mul_sub_one _ (half_pos (half_pos ht8))))))))))
  obtain ⟨ϱ₂, hϱ₂⟩ := eventually_atTop.1 hev
  set K₀ : ℝ := 1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
        layerSumConst (Fintype.card ι) L t ^ 2 +
        8 * Fintype.card ι * 1 * Real.exp (2 * t * (4 * Fintype.card ι * L + 4)) + 1) *
      layerSumConst (Fintype.card ι) L (t / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)) with hK₀def
  have hK₀ : 0 ≤ K₀ := by
    refine add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
      (Real.sqrt_nonneg _) (mul_nonneg (div_pos two_pos hγ).le (Real.exp_pos _).le))
      (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
        (by linarith) (Real.sqrt_nonneg _)) hcK) (mul_nonneg hcg (Nat.cast_nonneg _)))
        (sq_nonneg _)) (by positivity)) zero_le_one)) (hl _)) (Real.sqrt_nonneg _))
  set K : ℝ := c_p * K₀ * layerSumConst (Fintype.card ι) L (t / 8) with hKdef
  have hK : 0 ≤ K := mul_nonneg (mul_nonneg (by linarith) hK₀) (hl _)
  set W : ℝ := Real.exp (t / 8 * Fintype.card ι) * (L : ℝ) ^ 3 *
      (Real.exp (t / 8 / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (t / 8 / 2)) *
      Fintype.card ι with hWdef
  have hW : 0 ≤ W := mul_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
    (mul_nonneg (Real.exp_pos _).le (hl _))) (Nat.cast_nonneg _)
  have hKW : K * W ≤ max 0 (max K K₀ * W) :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) hW).trans (le_max_right _ _)
  have hK₀W : K₀ * W ≤ max 0 (max K K₀ * W) :=
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hW).trans (le_max_right _ _)
  refine ⟨max 0 (max K K₀ * W), ϱ₂, le_max_left _ _,
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep κ _ _ f F hf x ν' ↦ ?_⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hϱ₂ ϱ hϱ
  have hϱ1 : 1 < ϱ := lt_of_lt_of_le hϱ₁ e1
  have hL0 : 0 < L := by omega
  have hF : 0 ≤ F := by
    have h := (norm_nonneg _).trans (hf 0 (Classical.arbitrary ι))
    exact le_of_mul_le_mul_right (by rwa [zero_mul])
      (inv_pos.2 (pow_pos (layerScale_pos hL0 _) 3))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hγ₀ := cellBound_one_pos (ι := ι) (one_pos : (0 : ℝ) < 1)
  have hQ₀ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
      (layerCellSumMatrix o L k Ω 1) 1 (cellBound (Fintype.card ι) (1 / 2) 1 0) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' le_rfl
      (fun c _ p _ ↦ by rw [zero_div]; simp [plaquetteHolonomy, squareHolonomy])
      (by norm_num) (by norm_num) zero_le_one
  have hKQ₀ := isUnit_cornerGreenSq_layerCellSumMatrix univ
    (isUnit_multiscaleOperatorOn hgeom zero_le_one hγ₀ hQ₀ univ)
  have hG := H ν t ϱ t hν0 hν1 hν2 ht0 (by linarith only [ht1]) (by linarith only [ht2]) le_rfl
    e1 e2 e3 e4 e5 e6 e7 ht3 ht4 ht5 ht6 n k Ω o hgeom ho ho' hsep κ
    (layerCellSumMatrix o L k Ω 1) _ hγ₀ hQ₀ hKQ₀ (fun _ ↦ Iff.rfl)
  set Tinv := (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹ with hTinv
  set ev : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ] (((ι → ZMod n) × ι) × κ → ℂ) :=
    LinearMap.funLeft ℂ ℂ fun b ↦
      (⟨b, Or.inl (mem_univ _)⟩ : BondOn (univ : Finset (ι → ZMod n)) κ) with hev'
  set T₁ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod n) × ι → EuclideanSpace ℂ κ) :=
    euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ ev ∘ₗ Tinv.mulVecLin with hT₁
  set T₂ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ]
      (((ι → ZMod n) × ι) × ι → EuclideanSpace ℂ κ) :=
    LinearMap.funLeft ℂ (EuclideanSpace ℂ κ)
        (fun z : ((ι → ZMod n) × ι) × ι ↦ (z.1.1 + Pi.single z.2 1, z.1.2)) ∘ₗ T₁ -
      LinearMap.funLeft ℂ (EuclideanSpace ℂ κ) (fun z : ((ι → ZMod n) × ι) × ι ↦ z.1) ∘ₗ T₁
    with hT₂
  set T₃' : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) →ₗ[ℂ]
      ((ι → ZMod n) × ι → EuclideanSpace ℂ κ) :=
    euclideanFieldLinearMap ((ι → ZMod n) × ι) κ ∘ₗ
      (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ).mulVecLin ∘ₗ
      ev ∘ₗ Tinv.mulVecLin with hT₃'
  have h1 := norm_apply_le_of_forall_cell_bondOn hgeom hsep hϱ1 T₁ Prod.fst (p := 2) hK ht8
    (fun c hc f' hf' M hM z ↦ (hG c hc f' hf' M hM z.1 z.2).1) 1
    (by push_cast; linarith only [e8]) e9 f hF hf (x, ν')
  have h2 := fun μ ↦ norm_apply_le_of_forall_cell_bondOn hgeom hsep hϱ1 T₂
    (fun z ↦ z.1.1) (p := 1) hK ht8
    (fun c hc f' hf' M hM z ↦ by
      rw [pow_one]
      exact (hG c hc f' hf' M hM z.1.1 z.1.2).2.1 z.2) 2
    (by push_cast; linarith only [e8]) e9 f hF hf ((x, ν'), μ)
  have h3 := norm_apply_le_of_forall_cell_bondOn hgeom hsep hϱ1 T₃' Prod.fst (p := 0) hK₀ ht8
    (fun c hc f' hf' M hM z ↦ by
      rw [pow_zero, mul_one]
      exact (hG c hc f' hf' M hM z.1 z.2).2.2) 3
    (by push_cast; linarith only [e8]) e9 f hF hf (x, ν')
  refine ⟨?_, fun μ ↦ ?_, ?_⟩
  · refine (h1.trans_eq (by rw [pow_one])).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKW hF) (inv_nonneg.2 hℓ.le)
  · exact (h2 μ).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKW hF)
      (inv_nonneg.2 (pow_pos hℓ 2).le))
  · exact h3.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK₀W hF)
      (inv_nonneg.2 (pow_pos hℓ 3).le))

end Uniform

/-! ### Witness of the hypotheses -/

section Witness

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **Every `1`-form has a finite weighted norm** `|f|_(-q)`: `‖f(x, ν)‖ ≤ F ℓ(x)^{-q}` with
`F = ∑_{x, ν} ℓ(x)^q ‖f(x, ν)‖`. -/
theorem exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow {n : ℕ} [NeZero n]
    {κ : Type*} [Fintype κ] {L k : ℕ} (hL : 0 < L) (Ω : ℕ → Finset (ι → ZMod n)) (q : ℕ)
    (f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) :
    ∃ F : ℝ, ∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      F * (layerScale L k Ω x ^ q)⁻¹ := by
  refine ⟨∑ p : (ι → ZMod n) × ι, layerScale L k Ω p.1 ^ q *
    ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖, fun x ν ↦ ?_⟩
  have hℓ := pow_pos (layerScale_pos (k := k) (Ω := Ω) hL x) q
  rw [le_mul_inv_iff₀ hℓ, mul_comm]
  exact single_le_sum (f := fun p : (ι → ZMod n) × ι ↦ layerScale L k Ω p.1 ^ q *
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖)
    (fun p _ ↦ mul_nonneg (pow_pos (layerScale_pos hL _) q).le (norm_nonneg _))
    (mem_univ (x, ν))

/-- **Witness of the hypotheses of `exists_norm_inv_multiscaleOneFormOperator_weighted_le`** on a
concrete geometry: the one-cell torus `n = L^k` (`Ω_j = (ℤ/n)^ι` for every `j`) is a multiscale
geometry separated at every `ϱ` (no site lies outside `Ω_j`), and the unit source at a bond is a
nonzero `1`-form with `|f|_(-3) ≤ F` for some `F`. -/
theorem isMultiscaleGeometry_const_univ_and_exists_ne_zero_forall_norm_le [Nonempty ι] {L : ℕ}
    (hL : 1 ≤ L) (k : ℕ) [NeZero (L ^ k)] (κ : Type*) [Fintype κ] [Nonempty κ] :
    IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) ∧
    (∀ ϱ : ℝ, ∀ j, 1 ≤ j → j < k → ∀ x ∉ (univ : Finset (ι → ZMod (L ^ k))),
      ∀ y ∈ (univ : Finset (ι → ZMod (L ^ k))),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (L ^ k)))).dist x y : ℝ)) ∧
    ∃ f : BondOn (univ : Finset (ι → ZMod (L ^ k))) κ → ℂ, f ≠ 0 ∧ ∃ F : ℝ, ∀ x ν,
      ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
        F * (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) x ^ 3)⁻¹ := by
  classical
  refine ⟨isMultiscaleGeometry_const_univ hL dvd_rfl,
    fun _ _ _ _ x hx ↦ absurd (mem_univ x) hx, ?_⟩
  set b₀ : BondOn (univ : Finset (ι → ZMod (L ^ k))) κ :=
    ⟨((0, Classical.arbitrary ι), Classical.arbitrary κ), Or.inl (mem_univ _)⟩
  refine ⟨Pi.single b₀ 1, fun h ↦ by simpa using congrFun h b₀, ?_⟩
  exact exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow (by omega) _ 3 _

end Witness

/-! ### The `H 𝒬 G` term: rows with the decay of `H` -/

section Kernel

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- The difference of two rows of `M *ᵥ v` is the difference of the rows of `M` against `v`. -/
theorem mulVec_apply_sub_mulVec_apply {m p : Type*} [Fintype p] (M : Matrix m p ℂ) (v : p → ℂ)
    (i j : m) : (M *ᵥ v) i - (M *ᵥ v) j = (fun c ↦ M i c - M j c) ⬝ᵥ v :=
  (sub_dotProduct _ _ _).symm

/-- **A row with the decay (161) of `H` against level data of size `m_c^d c₀`** (CMP 102b
(161)–(162), F.md:123–129): if `‖h(c)‖ ≤ W m_c^{-d} e^{-a D(y, c₋)} m_c^{-1}` (`y` the corner of
`x`, `c₋` the anchor of the bond `c` of the levels) and `m_c^{-d} ‖v(c)‖ ≤ c₀`, then
`‖h ⬝ᵥ v‖ ≤ W c₀ ℓ(x)^{-1} 2 d L (1 + 2 / a) S(d, L, a / 4)` under the counting condition — the
count (162) with the gain `ℓ(x)^{-1}` (`sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale`). -/
theorem norm_dotProduct_le_of_kernel [Nonempty ι] (hgeom : IsMultiscaleGeometry L k Ω)
    (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {a : ℝ} (ha : 0 < a) (hcond : 2 * Fintype.card ι * Real.log L ≤ a / 4 / 2 * (ϱ - 1))
    (x : ι → ZMod n) (h v : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit → ℂ)
    {W c₀ : ℝ} (hW : 0 ≤ W) (hc₀ : 0 ≤ c₀)
    (hh : ∀ c, ‖h (c, ())‖ ≤ W * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (-(a * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
        (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
      ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹)
    (hv : ∀ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * ‖v (c, ())‖ ≤ c₀) :
    ‖h ⬝ᵥ v‖ ≤ W * c₀ * ((layerScale L k Ω x)⁻¹ *
      (2 * Fintype.card ι * (L * (1 + 2 / a) * layerSumConst (Fintype.card ι) L (a / 4)))) := by
  have hsum := sum_inv_mul_exp_neg_layerDist_anchor_le_layerScale hgeom hϱ hsep ha hcond x
  have hdot : h ⬝ᵥ v =
      ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, h (c, ()) * v (c, ()) := by
    rw [dotProduct, Fintype.sum_prod_type]
    exact sum_congr rfl fun c _ ↦ Fintype.sum_unique _
  rw [hdot]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun c _ ↦ ?_).trans
    ((mul_sum _ _ _).symm.trans_le (mul_le_mul_of_nonneg_left hsum (mul_nonneg hW hc₀))))
  set D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
      (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
  set E := Real.exp (-(a * D))
  set m := (L : ℝ) ^ (c.1.1.1 : ℕ)
  have hD : 0 ≤ D := layerDist_nonneg (Nat.cast_nonneg L) _ _
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hm : 0 ≤ m⁻¹ := inv_nonneg.2 (pow_nonneg (Nat.cast_nonneg L) _)
  have hWEm : 0 ≤ W * E * m⁻¹ := mul_nonneg (mul_nonneg hW hE) hm
  calc ‖h (c, ()) * v (c, ())‖ = ‖h (c, ())‖ * ‖v (c, ())‖ := norm_mul _ _
    _ ≤ W * (m ^ Fintype.card ι)⁻¹ * E * m⁻¹ * ‖v (c, ())‖ :=
        mul_le_mul_of_nonneg_right (hh c) (norm_nonneg _)
    _ = W * E * m⁻¹ * ((m ^ Fintype.card ι)⁻¹ * ‖v (c, ())‖) := by ring
    _ ≤ W * E * m⁻¹ * c₀ := mul_le_mul_of_nonneg_left (hv c) hWEm
    _ = W * E * m⁻¹ * c₀ * 1 := (mul_one _).symm
    _ ≤ W * E * m⁻¹ * c₀ * (D + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hWEm hc₀)
    _ = W * c₀ * (m⁻¹ * ((D + 1) * E)) := by ring

end Kernel

/-! ### The first-order bounds of `G̃` and the corrected CMP 102b (165)–(167) -/

section Constrained

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

attribute [local instance] instDecidableEqLevelBondRows

variable (ι) in
/-- **The first-order bounds of the constrained Green operator `G̃ = (1 - H 𝒬) 𝒯⁻¹` at `U = 1`**
(the bounds of `G̃ = G P₀*` (CMP 102b E.md:223) that (165) uses, F.md:145, in the global form
(3.47) of CMP 99b at `γ = -3`; CMP 99b states them for `G` (Theorem 3.3) and `𝔊` (Theorem 3.13) but
not for `G̃`, which appears at (3.143) without bounds; YM3 I-44-50): there are `B₀ ≥ 0` and
`ϱ₀`, depending on `d` and `L` only, such that for every torus side, depth, multiscale geometry
separated by `ϱ ≥ ϱ₀`, axial order and `1`-form `f` (one colour) with `|f(x, ν)| ≤ F ℓ(x)^{-3}`:

  `|(G̃ f)(x, ν)| ≤ B₀ F ℓ(x)^{-1}`, `|(G̃ f)(x + e_μ, ν) - (G̃ f)(x, ν)| ≤ B₀ F ℓ(x)^{-2}`,

i.e. `|G̃ f|_(-1)`, `|∇ G̃ f|_(-2) ≤ B₀ |f|_(-3)`. With `g = 𝒯⁻¹ f`: `G̃ f = g - H (𝒬 g)`; `g` by
(3.47) for `G` (`exists_norm_inv_multiscaleOneFormOperator_weighted_le`, constant `C`), the data
`m_c^{-d} |𝒬 g(c)| ≤ L C F` (`inv_mul_norm_levelLineSumMatrix_one_mulVec_le`, the line sums of a
`(-1)` field) and the rows of `H` by (161) (`exists_norm_flatVariationalH_le`, constants `B_H`,
`δ_H`) with the count (162) (`norm_dotProduct_le_of_kernel`):
`B₀ = C + B_H L C · 2 d L (1 + 2 / δ_H) S(d, L, δ_H / 4)`. -/
theorem exists_norm_constrainedGreen_mulVec_weighted_le [Nonempty ι] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ ϱ₀ : ℝ, 0 ≤ B₀ ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) (F : ℝ),
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        ∀ x ν, ‖(((1 - flatVariationalH Unit o L k Ω *
            (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ B₀ * F * (layerScale L k Ω x)⁻¹ ∧
          ∀ μ, ‖(((1 - flatVariationalH Unit o L k Ω *
            (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f)
            ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
            (((1 - flatVariationalH Unit o L k Ω *
            (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ B₀ * F * (layerScale L k Ω x ^ 2)⁻¹ := by
  obtain ⟨C, ϱ₁, hC, H1⟩ := exists_norm_inv_multiscaleOneFormOperator_weighted_le ι hL
  obtain ⟨BH, δH, ϱH, hBH, hδH, HH⟩ := exists_norm_flatVariationalH_le ι hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  set S : ℝ := 2 * Fintype.card ι * (L * (1 + 2 / δH) *
    layerSumConst (Fintype.card ι) L (δH / 4)) with hSdef
  have hS : 0 ≤ S := mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity)
    (by positivity)) (layerSumConst_nonneg _ _ _))
  have hX : 0 ≤ 16 * Fintype.card ι * Real.log L / δH :=
    div_nonneg (mul_nonneg (by positivity) hlog) hδH.le
  refine ⟨C + BH * (L * C) * S, max (max ϱ₁ ϱH) (max (4 * Fintype.card ι * L)
    (2 + 16 * Fintype.card ι * Real.log L / δH)),
    add_nonneg hC (mul_nonneg (mul_nonneg hBH (by positivity)) hS),
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f F hf x ν ↦ ?_⟩
  have hϱ₁ : ϱ₁ ≤ ϱ := (le_max_left _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱH : ϱH ≤ ϱ := (le_max_right _ _).trans ((le_max_left _ _).trans hϱ)
  have hϱQ : 4 * Fintype.card ι * L ≤ ϱ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱc : 2 + 16 * Fintype.card ι * Real.log L / δH ≤ ϱ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hϱ)
  have hϱ1 : 1 < ϱ := by linarith
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δH / 4 / 2 * (ϱ - 1) := by
    have h : 16 * Fintype.card ι * Real.log L / δH ≤ ϱ - 1 := by linarith
    rw [div_le_iff₀ hδH] at h
    linarith
  have hL0 : 0 < L := by omega
  have hF : 0 ≤ F := by
    have h := (norm_nonneg _).trans (hf 0 (Classical.arbitrary ι))
    exact le_of_mul_le_mul_right (by rwa [zero_mul])
      (inv_pos.2 (pow_pos (layerScale_pos hL0 _) 3))
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
  have hfe : ∀ x ν, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν)‖ ≤
      F * (layerScale L k Ω x ^ 3)⁻¹ := fun x ν ↦ by
    rw [norm_euclideanField_unit]
    exact hf x ν
  have hG := H1 ϱ hϱ₁ n k Ω o hgeom ho ho' hsep Unit f F hfe
  obtain ⟨-, -, hker⟩ := HH ϱ hϱH n k Ω o hgeom ho ho' hsep
  set Tinv := (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
    (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹ with hTinv
  set Qm := (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) with hQm
  set Hm := flatVariationalH Unit o L k Ω with hHm
  clear_value Hm Qm Tinv
  have hsplit : ((1 - Hm * Qm) * Tinv) *ᵥ f = Tinv *ᵥ f - Hm *ᵥ (Qm *ᵥ (Tinv *ᵥ f)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  have hdata : ∀ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      ‖(Qm *ᵥ (Tinv *ᵥ f)) (c, ())‖ ≤ L * (C * F) := fun c ↦ by
    have h := inv_mul_norm_levelLineSumMatrix_one_mulVec_le hgeom hϱQ hsep o
      (fun b ↦ (Tinv *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (fun x ν ↦ (hG x ν).1) c
    rw [Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)] at h
    rw [hQm, submatrix_id_val_mulVec (fun _ ↦ Or.inl (mem_univ _))]
    exact h
  have hCF : 0 ≤ L * (C * F) := mul_nonneg (by positivity) (mul_nonneg hC hF)
  have hval : ‖(Tinv *ᵥ f) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
      C * F * (layerScale L k Ω x)⁻¹ := by
    rw [← norm_euclideanField_unit (fun b ↦ (Tinv *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν)]
    exact (hG x ν).1
  have hrow := norm_dotProduct_le_of_kernel hgeom hϱ1 hsep hδH hcond x
    (fun c ↦ Hm ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ c) (Qm *ᵥ (Tinv *ᵥ f)) hBH hCF
    (fun c ↦ (hker x ν c).1) hdata
  refine ⟨?_, fun μ ↦ ?_⟩
  · rw [hsplit, Pi.sub_apply]
    refine (norm_sub_le _ _).trans ((add_le_add hval hrow).trans_eq ?_)
    rw [hSdef]
    ring
  · have hgrad : ‖(Tinv *ᵥ f) ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
        (Tinv *ᵥ f) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          C * F * (layerScale L k Ω x ^ 2)⁻¹ := by
      rw [← norm_euclideanField_sub_unit (fun b ↦ (Tinv *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
        (x + Pi.single μ 1, ν) (x, ν)]
      exact (hG x ν).2.1 μ
    have hdiff := norm_dotProduct_le_of_kernel hgeom hϱ1 hsep hδH hcond x
      (fun c ↦ Hm ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ c -
        Hm ⟨((x, ν), ()), Or.inl (mem_univ _)⟩ c) (Qm *ᵥ (Tinv *ᵥ f))
      (mul_nonneg hBH (inv_nonneg.2 hℓ.le)) hCF (fun c ↦ (hker x ν c).2 μ) hdata
    rw [hsplit, Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm,
      mulVec_apply_sub_mulVec_apply Hm]
    refine (norm_sub_le _ _).trans ((add_le_add hgrad hdiff).trans_eq ?_)
    rw [hSdef]
    ring

variable [Nonempty ι]

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, corrected, with no analytic hypothesis left**
(F.md:145–161, at `U = 1`, one colour): there are `B₀ ≥ 0` (the first-order bounds of `G̃`,
`exists_norm_constrainedGreen_mulVec_weighted_le`), `B♯ ≥ 0` ((N1)), `B_P ≥ 0` ((N2), CMP 99b
(3.49)) and `ϱ₀`, depending on `d` and `L` only, such that for separated domains (`ϱ ≥ ϱ₀`), every
axial order and every `1`-form `A₁ = -G̃ f` ((158), `f = (δV/δA′)(A₁ + HB)`) with the Landau rows
`ℛ 𝒟ᴴ A₁ = 0` ((153), (157)) and `|f|_(-3) ≤ F` ((98): `F = C₄ (36 d L² B₁ M ε₀)²`), all four
entries of (165) hold with `B₀′ = max {B₀, 1 + B♯ + B_P B₀}`:
`|A₁|_(-1)`, `|∇ A₁|_(-2)`, `|∂*∂ A₁|_(-3)`, `|Δ A₁|_(-3) ≤ B₀′ F`. This is R5
(`exists_norm_le_max_of_eq_neg_constrainedGreen`) with its first-order hypotheses discharged.
Witnesses: `exists_ne_zero_eq_neg_constrainedGreen_mulVec` (nonzero `f`, `A₁` on the one-cell
torus) and `zero_eq_neg_mulVec_zero_and_mulVec_zero`. -/
theorem exists_norm_le_max_of_eq_neg_constrainedGreen_of_source {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ B Bp ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f A₁ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ) (F : ℝ),
        A₁ = -(((1 - flatVariationalH Unit o L k Ω *
            (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)) *
          (multiscaleOneFormOperator univ L k Ω (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k Ω 1) (levelLineSumMatrix univ o L k Ω 1) 1)⁻¹) *ᵥ f) →
        flatLandauCodiff Unit o L k Ω *ᵥ A₁ = 0 →
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val *ᵥ A₁)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀, ϱa, hB₀, HA⟩ := exists_norm_constrainedGreen_mulVec_weighted_le ι hL
  obtain ⟨B, Bp, ϱ₅, hB, hBp, H5⟩ := exists_norm_le_max_of_eq_neg_constrainedGreen ι hL
  refine ⟨B₀, B, Bp, max ϱa ϱ₅, hB₀, hB, hBp,
    fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f A₁ F hA hR hf ↦ ?_⟩
  have hA' := HA ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep f F hf
  refine H5 ϱ ((le_max_right _ _).trans hϱ) n k Ω o hgeom ho ho' hsep f A₁ F B₀ hB₀ hA hR hf
    (fun x ν ↦ ?_) (fun x ν μ ↦ ?_)
  · rw [hA, Pi.neg_apply, norm_neg]
    exact (hA' x ν).1
  · rw [hA, Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact (hA' x ν).2 μ

variable (ι) in
/-- **CMP 102b (165)–(167), the `A₁` term, at the critical configuration, with no analytic
hypothesis left** (F.md:93–161, at `U = 1`, one colour): the r18 form
(`exists_norm_le_max_of_forall_star_dotProduct_eq_zero`) with the first-order entries of `A₁`
derived (`exists_norm_constrainedGreen_mulVec_weighted_le`): for separated domains, every axial
order and every `1`-form `A` on the Landau slice (`𝒬 A = B`, `ℛ 𝒟ᴴ A = 0`) with
`Δ₁ A + f ⊥ ker 𝒬` (criticality on the fibre), the fixed point `A₁ = A - H B` satisfies all four
entries of (165) with `B₀′ = max {B₀, 1 + B♯ + B_P B₀}` given only `|f|_(-3) ≤ F`. Criticality on
the fibre is the OPEN nonlinear step of (123)–(127) (Divergences CMP102b-P4-C4); it is a hypothesis
here exactly as in the r18 form. -/
theorem exists_norm_le_max_of_forall_star_dotProduct_eq_zero_of_source {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) :
    ∃ B₀ B Bp ϱ₀ : ℝ, 0 ≤ B₀ ∧ 0 ≤ B ∧ 0 ≤ Bp ∧ ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
      ∀ (f A A₁ : BondOn (univ : Finset (ι → ZMod n)) Unit → ℂ)
        (Bd : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × Unit → ℂ) (F : ℝ),
        (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A = Bd →
        flatLandauCodiff Unit o L k Ω *ᵥ A = 0 →
        (∀ δ, (levelLineSumMatrix univ o L k Ω (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ δ = 0 →
          star δ ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) *ᵥ A + f) = 0) →
        A₁ = A - flatVariationalH Unit o L k Ω *ᵥ Bd →
        (∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤ F * (layerScale L k Ω x ^ 3)⁻¹) →
        (∀ x ν, ‖A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x)⁻¹) ∧
        (∀ x ν μ, ‖A₁ ⟨((x + Pi.single μ 1, ν), ()), Or.inl (mem_univ _)⟩ -
          A₁ ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
            max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 2)⁻¹) ∧
        (∀ x ν, ‖(((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val *ᵥ A₁)
            ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) ∧
        (∀ x ν, ‖((((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _) Subtype.val +
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _) *
            ((torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) Unit → _)
              (Subtype.val : {x : (ι → ZMod n) × Unit // x.1 ∈ (univ : Finset (ι → ZMod n))} →
                _))ᴴ) *ᵥ A₁) ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
          max B₀ (1 + B + Bp * B₀) * F * (layerScale L k Ω x ^ 3)⁻¹) := by
  obtain ⟨B₀, B, Bp, ϱ₅, hB₀, hB, hBp, H5⟩ :=
    exists_norm_le_max_of_eq_neg_constrainedGreen_of_source ι hL
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  refine ⟨B₀, B, Bp, max ϱ₅ ϱP, hB₀, hB, hBp, fun ϱ hϱ n _ k Ω o hgeom ho ho' hsep f A A₁ Bv F
    hQA hRA hcrit hA₁ hf ↦ ?_⟩
  have hT := HP ϱ ((le_max_right _ _).trans hϱ) n k Ω o hgeom ho ho' hsep Unit
  have hfix := sub_flatVariationalH_eq_neg_constrainedGreen_of_forall (κ := Unit) hgeom ho ho' hT
    hQA hRA hcrit
  rw [← hA₁] at hfix
  exact H5 ϱ ((le_max_left _ _).trans hϱ) n k Ω o hgeom ho ho' hsep f A₁ F hfix.1 hfix.2.2 hf

/-- **`G̃ 𝒯` is the identity on `ker 𝒬`**: for invertible `𝒯`, `((1 - H 𝒬) 𝒯⁻¹)(𝒯 A₀) = A₀`
whenever `𝒬 A₀ = 0`. -/
theorem one_sub_mul_mul_inv_mulVec_mulVec_eq_self {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] {T : Matrix m m ℂ} (hT : IsUnit T.det) (H : Matrix m p ℂ) (Q : Matrix p m ℂ)
    {A₀ : m → ℂ} (hQ : Q *ᵥ A₀ = 0) : ((1 - H * Q) * T⁻¹) *ᵥ (T *ᵥ A₀) = A₀ := by
  rw [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul T hT, Matrix.mul_one, sub_mulVec,
    one_mulVec, ← mulVec_mulVec, hQ, mulVec_zero, sub_zero]

omit [Nonempty ι] in
/-- **Nonzero witness of the hypotheses of
`exists_norm_le_max_of_eq_neg_constrainedGreen_of_source`** on a concrete geometry: on the
one-cell torus `n = L^k` (`8^7 ≤ L^k`, two directions; separated at every `ϱ`) there are a nonzero
source `f` and a nonzero `A₁ = -G̃ f` with the Landau rows `ℛ 𝒟ᴴ A₁ = 0` and `|f|_(-3) ≤ F` for
some `F`: `A₁ = -A₀`, `f = 𝒯 A₀`, with `A₀ ≠ 0` the slice component of the GAP-165 `1`-form
(`exists_levelLineSum_eq_zero_and_landau_sub_ne_zero_and_ne_zero`), `𝒬 A₀ = 0`, `ℛ 𝒟ᴴ A₀ = 0`, so
that `G̃ 𝒯 A₀ = A₀`. -/
theorem exists_ne_zero_eq_neg_constrainedGreen_mulVec {L : ℕ} (hL : 2 ≤ L) {μ₁ μ₂ : ι}
    (hμ : μ₁ ≠ μ₂) (k : ℕ) (hk : 8 ^ 7 ≤ L ^ k) [NeZero (L ^ k)] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ f A₁ : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → ℂ, f ≠ 0 ∧ A₁ ≠ 0 ∧
      A₁ = -(((1 - flatVariationalH Unit o L k (fun _ ↦ univ) *
            (levelLineSumMatrix univ o L k (fun _ ↦ univ) (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)) *
          (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
            (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
              unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
            (layerCellSumMatrix o L k (fun _ ↦ univ) 1)
            (levelLineSumMatrix univ o L k (fun _ ↦ univ) 1) 1)⁻¹) *ᵥ f) ∧
      flatLandauCodiff Unit o L k (fun _ ↦ univ) *ᵥ A₁ = 0 ∧
      ∃ F : ℝ, ∀ x ν, ‖f ⟨((x, ν), ()), Or.inl (mem_univ _)⟩‖ ≤
        F * (layerScale L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) x ^ 3)⁻¹ := by
  have : Nonempty ι := ⟨μ₁⟩
  have hgeom : IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) :=
    isMultiscaleGeometry_const_univ (by omega) dvd_rfl
  obtain ⟨ϱP, HP⟩ := exists_posDef_multiscaleOneFormOperator_one ι (by omega : 1 ≤ L) one_pos
  have hT := HP ϱP le_rfl (L ^ k) k (fun _ ↦ univ) o hgeom ho ho'
    (fun _ _ _ x hx ↦ absurd (mem_univ x) hx) Unit
  have hdet := (isUnit_iff_isUnit_det _).1 hT.isUnit
  obtain ⟨δ, hQδ, ⟨l, hl, hR⟩, hne⟩ :=
    exists_levelLineSum_eq_zero_and_landau_sub_ne_zero_and_ne_zero hL hμ k hk ho ho'
  set A₀ := δ - ((torusDiffMatrix (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
    unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _)
      (Subtype.val : {x : (ι → ZMod (L ^ k)) × Unit //
        x.1 ∈ (univ : Finset (ι → ZMod (L ^ k)))} → _)) *ᵥ l with hA₀
  have hA₀ne : A₀ ≠ 0 := (hne l hR).1
  have hQA₀ : (levelLineSumMatrix univ o L k (fun _ ↦ univ)
      (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
        unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod (L ^ k))) Unit → _) *ᵥ A₀ = 0 := by
    rw [hA₀, mulVec_sub, hQδ, levelLineSum_mulVec_torusDiff_mulVec_eq_zero (o := o) hgeom hl,
      sub_zero]
  have hRA₀ : flatLandauCodiff Unit o L k (fun _ ↦ univ) *ᵥ A₀ = 0 := by
    rw [flatLandauCodiff, ← mulVec_mulVec]
    exact hR
  set 𝒯 := multiscaleOneFormOperator univ L k (fun _ ↦ univ)
    (1 : LatticeLink (ι → ZMod (L ^ k)) ι →
      unitary (EuclideanSpace ℂ Unit →L[ℂ] EuclideanSpace ℂ Unit))
    (layerCellSumMatrix o L k (fun _ ↦ univ) 1)
    (levelLineSumMatrix univ o L k (fun _ ↦ univ) 1) 1 with h𝒯
  have hf0 : 𝒯 *ᵥ A₀ ≠ 0 := fun h ↦ hA₀ne (by
    have h' := congrArg (𝒯⁻¹ *ᵥ ·) h
    simpa only [mulVec_mulVec, nonsing_inv_mul 𝒯 hdet, one_mulVec, mulVec_zero] using h')
  obtain ⟨F, hF⟩ := exists_forall_norm_euclideanField_le_mul_inv_layerScale_pow (k := k)
    (by omega : 0 < L) (fun _ ↦ (univ : Finset (ι → ZMod (L ^ k)))) 3 (𝒯 *ᵥ A₀)
  refine ⟨𝒯 *ᵥ A₀, -A₀, hf0, neg_ne_zero.2 hA₀ne, ?_, ?_, F, fun x ν ↦ ?_⟩
  · rw [one_sub_mul_mul_inv_mulVec_mulVec_eq_self hdet _ _ hQA₀]
  · rw [mulVec_neg, hRA₀, neg_zero]
  · have h := hF x ν
    rw [norm_euclideanField_unit] at h
    exact h

end Constrained

end LatticeGauge.Multiscale
