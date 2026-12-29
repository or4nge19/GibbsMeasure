/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleProjection
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocality

/-!
# The bounds of `R(U)` and `H′(U)` on nested domains

T. Bałaban, CMP 99 (1985), 389, Theorems 3.1–3.2 composed, on the torus `(ℤ/n)^ι` with nested
domains of blocks, Dirichlet conditions outside a union of cells `S`, the multiscale Green
function `G′` (`dirichletSolution`), the covariant axial cell sum `Q′` (`layerCellSumMatrix`) and
`K = Q′ G′² Q′*` (`cornerGreenSq`). The constants depend only on `d`, the number of colours, `L`,
`a`, `ε₀` and, for `R(U)`, the weight `m` of the norm.

* `norm_apply_le_of_forall_cell_of_decay`: an operator with the cell-local bounds of (3.42) maps a
  source `ℓ^{-q} A e^{-δ d(·, c₀)}` to `ℓ^{p-q} C A e^{-(δ₆/2) d(·, c₀)}` (CMP 96 (1984),
  Lemma 2.1, keeping the decay).
* `norm_landauComposite_mulVec_le`: `G′ Q′* K⁻¹ Q′ G′` maps a source on one cell to a field
  decaying from the cell with no scale factor: (3.42), the averages
  (`norm_averageOn_mulVec_le`, `norm_averageOn_conjTranspose_mulVec_le`), (3.48)
  (`norm_mulVec_le_of_cornerGreenSq_decay`) and (3.42) again on the decaying source.
* `exists_norm_multiscaleLandauProjection_mulVec_le`: **`R(U)` is bounded in every weighted sup
  norm**, `ℓ^m ‖R f‖ ≤ B N` whenever `ℓ^m ‖f‖ ≤ N` (`m = 0`, `m = 2`: `|R f| ≤ B |f|` and
  `|R f|_{(-2)} ≤ B |f|_{(-2)}`), from the composite on cells and the local-to-global
  `norm_apply_le_of_forall_cell`.
* `multiscaleLandauMinimizer`: `H′(U) = G′² Q′* K⁻¹`, a right inverse of `Q′`
  (`averageOn_mul_multiscaleLandauMinimizer`).
* `exists_norm_multiscaleLandauMinimizer_mulVec_le`: **`H′(U)` and its covariant differences at
  the block scale are bounded**, `‖H′ X‖ ≤ B N` and `ℓ ‖D_U H′ X‖ ≤ B N` for `‖X(j)‖ ≤ N ℓ_j^d`,
  from `ℓ_i^4 ‖(K⁻¹ X)(i)‖ ≤ C N` (`norm_mulVec_le_of_cornerGreenSq_decay_of_sum`) and the
  weighted global bounds of `G′` (`exists_norm_dirichletSolution_cellKernel_weighted_le`, which
  with `m = 0` is the bound of `G′` itself: `‖G′ f‖ ≤ B N`, `ℓ ‖D_U G′ f‖ ≤ B N` for
  `ℓ² ‖f‖ ≤ N`).

The gauge field enters through two regularity conditions, both hypotheses on the background and
both **only on `S`**, as in CMP 99 (3.35) ("these regularity conditions do not impose any
constraints on `U` outside the domain `Ω₀`"): plaquettes on the cell of each corner `c` of `S`
within `ε₀ ℓ(c)^{-2}` of `1` (for (3.48) and the lower bound of the cell averages), and, near each
site of `Ω₁` in some gauge, links within `α ℓ⁻¹` of `1` and divergence within `α ℓ⁻²` of `0` (for
(3.42)); the neighbourhoods read there lie in `S` (`mem_of_torusDist_le_of_mem_one`). The
operators read the field only on the links touching `S`
(`GibbsMeasure.Model.LatticeGauge.MultiscaleLocality`), so the bounds are those of the field
`touchLinks S U`, which satisfies both conditions everywhere; the `…_of_global` versions are the
bounds under the conditions on the whole torus.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

open Abelian

/-! ### Colour vectors and their entries -/

section Colour

theorem norm_euclideanField_le_sum {X κ : Type*} [Fintype κ] (v : X × κ → ℂ) (x : X) :
    ‖euclideanField v x‖ ≤ ∑ i, ‖v (x, i)‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_iff.2 ⟨sum_nonneg fun i _ ↦ norm_nonneg _, ?_⟩
  exact sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _

theorem norm_le_norm_euclideanField {X κ : Type*} [Fintype κ] (v : X × κ → ℂ) (x : X)
    (i : κ) : ‖v (x, i)‖ ≤ ‖euclideanField v x‖ :=
  PiLp.norm_apply_le (euclideanField v x) i

end Colour

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {ϱ : ℝ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### Cell-local operators on decaying sources -/

section Decay

/-- **A cell-local operator on a decaying source** (CMP 96 (1984), Lemma 2.1, keeping the decay):
if `T` maps a source on the cell of a corner `c` with `‖f‖ ≤ m₀` to
`‖T f (z)‖ ≤ B ℓ(z)^p e^{-δ' ρ_c(z)} m₀`, then a source with
`ℓ(y)^q ‖f(y)‖ ≤ A e^{-δ d(y, c₀)}` is mapped to
`ℓ(z)^q ‖T f (z)‖ ≤ B L^q e^{(δ + δ₆) d} S(δ₆/2) A ℓ(z)^p e^{-(δ₆/2) d(z, c₀)}`, for
`0 < δ₆ ≤ δ`, `q log L ≤ (δ' - δ₆)(ϱ - 1)` and `2 d log L ≤ (δ₆/4)(ϱ - 1)`. -/
theorem norm_apply_le_of_forall_cell_of_decay {E Z : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ) (T : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] (Z → E)) (posZ : Z → ι → ZMod n)
    {p : ℕ} {B δ' : ℝ} (hB : 0 ≤ B)
    (hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖T f z‖ ≤ B * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc)
            (posZ z))) * m₀)
    (q : ℕ) {δ δ₆ : ℝ} (hδ₆ : 0 < δ₆) (hδ₆δ : δ₆ ≤ δ)
    (hq : q * Real.log L ≤ (δ' - δ₆) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ₆ / 2 / 2 * (ϱ - 1))
    (c₀ : ι → ZMod n) (f : (ι → ZMod n) × κ → ℂ) {A : ℝ} (hA : 0 ≤ A)
    (hf : ∀ y, layerScale L k Ω y ^ q * ‖euclideanField f y‖ ≤
      A * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y c₀)))
    (z : Z) :
    layerScale L k Ω (posZ z) ^ q * ‖T f z‖ ≤
      B * (L : ℝ) ^ q * Real.exp ((δ + δ₆) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₆ / 2) * A * layerScale L k Ω (posZ z) ^ p *
          Real.exp (-(δ₆ / 2 * layerDist 𝕋 (L : ℝ) k Ω (posZ z) c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  set d : ℝ := (Fintype.card ι : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  set x := posZ z
  set D := fun u v : ι → ZMod n ↦ layerDist 𝕋 (L : ℝ) k Ω u v
  have hD0 : ∀ u v, 0 ≤ D u v := fun u v ↦ layerDist_nonneg hL0' u v
  have hδ : 0 ≤ δ := hδ₆.le.trans hδ₆δ
  have hb : 0 ≤ δ' - δ₆ := by
    have h1 : 0 ≤ (q : ℝ) * Real.log L := mul_nonneg (Nat.cast_nonneg q) (Real.log_nonneg hL1)
    exact le_of_mul_le_mul_right (by rw [zero_mul]; exact h1.trans hq) (by linarith)
  set ℓx := layerScale L k Ω x
  have hℓx : 0 < ℓx := layerScale_pos hL0 x
  set fc : {c : ι → ZMod n // layerCorner L k Ω c = c} → (ι → ZMod n) × κ → ℂ :=
    fun c y ↦ if layerCorner L k Ω y.1 = c.1 then f y else 0
  -- one cell
  have hpiece : ∀ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
      ℓx ^ q * ‖T (fc c) z‖ ≤ B * (L : ℝ) ^ q * Real.exp (δ * d) * A * ℓx ^ p *
        (Real.exp (δ₆ / 2 * d) * Real.exp (-(δ₆ / 2 * D x c₀))) *
          Real.exp (-(δ₆ / 2 * infLayerDist L k Ω (cellSites L k Ω c.1)
            (cellSites_nonempty c.2) x)) := fun c ↦ by
    set ρ := infLayerDist L k Ω (cellSites L k Ω c.1) (cellSites_nonempty c.2) x
    set ℓc := layerScale L k Ω c.1
    have hℓc : 0 < ℓc := layerScale_pos hL0 _
    set mc := A * Real.exp (δ * d) * Real.exp (-(δ * D c.1 c₀)) / ℓc ^ q
    have hfc : ∀ y, fc c y ≠ 0 → layerCorner L k Ω y.1 = c.1 := fun y hy ↦ by
      by_contra h
      exact hy (by simp [fc, h])
    have hmc : ∀ y, ‖euclideanField (fc c) y‖ ≤ mc := fun y ↦ by
      by_cases hy : layerCorner L k Ω y = c.1
      · have hfe : euclideanField (fc c) y = euclideanField f y := by
          ext i
          simp [euclideanField, fc, hy]
        obtain ⟨hℓ, hDc⟩ := layerScale_eq_and_layerDist_le_of_layerCorner_eq hgeom hy
        have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' c.1 y c₀
        have hexp : Real.exp (-(δ * D y c₀)) ≤ Real.exp (δ * d) * Real.exp (-(δ * D c.1 c₀)) := by
          rw [← Real.exp_add]
          refine Real.exp_le_exp.2 ?_
          nlinarith [mul_le_mul_of_nonneg_left hDc hδ, mul_le_mul_of_nonneg_left htri hδ]
        have hℓ' : layerScale L k Ω y = ℓc := hℓ
        rw [hfe, le_div_iff₀ (by positivity), mul_comm, ← hℓ']
        refine (hf y).trans ?_
        calc A * Real.exp (-(δ * D y c₀)) ≤ A * (Real.exp (δ * d) * Real.exp (-(δ * D c.1 c₀))) :=
              mul_le_mul_of_nonneg_left hexp hA
          _ = _ := by ring
      · have hfe : euclideanField (fc c) y = 0 := by
          ext i
          simp [euclideanField, fc, hy]
        rw [hfe, norm_zero]
        positivity
    have h1 := hT c.1 c.2 (fc c) mc hfc hmc z
    have hsc := layerScale_pow_le_mul_exp hgeom hsep hϱ1 hb q hq c.2 x
    have hρ0 : 0 ≤ ρ := infLayerDist_nonneg _ x
    have hxc := layerDist_le_infLayerDist_add hgeom c.2 x
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' x c.1 c₀
    have hDcc : 0 ≤ D c.1 c₀ := hD0 _ _
    -- the exponents
    have hexp : Real.exp ((δ' - δ₆) * ρ) * Real.exp (-(δ' * ρ)) * Real.exp (-(δ * D c.1 c₀)) ≤
        (Real.exp (δ₆ / 2 * d) * Real.exp (-(δ₆ / 2 * D x c₀))) * Real.exp (-(δ₆ / 2 * ρ)) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_right hδ₆δ hDcc, mul_le_mul_of_nonneg_left htri hδ₆.le,
        mul_le_mul_of_nonneg_left hxc hδ₆.le]
    calc ℓx ^ q * ‖T (fc c) z‖
        ≤ ℓx ^ q * (B * ℓx ^ p * Real.exp (-(δ' * ρ)) * mc) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ ℓc ^ q * ((L : ℝ) ^ q * Real.exp ((δ' - δ₆) * ρ)) *
            (B * ℓx ^ p * Real.exp (-(δ' * ρ)) * mc) :=
          mul_le_mul_of_nonneg_right hsc (by positivity)
      _ = B * (L : ℝ) ^ q * Real.exp (δ * d) * A * ℓx ^ p *
            (Real.exp ((δ' - δ₆) * ρ) * Real.exp (-(δ' * ρ)) * Real.exp (-(δ * D c.1 c₀))) := by
          simp only [mc]
          field_simp
      _ ≤ _ := by
          rw [mul_assoc (B * (L : ℝ) ^ q * Real.exp (δ * d) * A * ℓx ^ p)]
          exact mul_le_mul_of_nonneg_left hexp (by positivity)
  -- the sum over the cells
  have hTf : T f z = ∑ c, T (fc c) z := by
    have := congrArg T (sum_cellPart (κ := κ) hgeom f)
    rw [map_sum] at this
    rw [← this, Finset.sum_apply]
  have hcond : 2 * Fintype.card ι * Real.log L ≤ δ₆ / 2 / 2 * (ϱ - 1) := hsum
  have hS := sum_exp_neg_infLayerDist_le hgeom hϱ1 hsep (half_pos hδ₆) hcond x
  rw [hTf]
  calc ℓx ^ q * ‖∑ c, T (fc c) z‖ ≤ ℓx ^ q * ∑ c, ‖T (fc c) z‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ c, ℓx ^ q * ‖T (fc c) z‖ := mul_sum _ _ _
    _ ≤ ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
          B * (L : ℝ) ^ q * Real.exp (δ * d) * A * ℓx ^ p *
            (Real.exp (δ₆ / 2 * d) * Real.exp (-(δ₆ / 2 * D x c₀))) *
              Real.exp (-(δ₆ / 2 * infLayerDist L k Ω (cellSites L k Ω c.1)
                (cellSites_nonempty c.2) x)) := sum_le_sum fun c _ ↦ hpiece c
    _ = B * (L : ℝ) ^ q * Real.exp (δ * d) * A * ℓx ^ p *
          (Real.exp (δ₆ / 2 * d) * Real.exp (-(δ₆ / 2 * D x c₀))) *
            ∑ c : {c : ι → ZMod n // layerCorner L k Ω c = c},
              Real.exp (-(δ₆ / 2 * infLayerDist L k Ω (cellSites L k Ω c.1)
                (cellSites_nonempty c.2) x)) := (mul_sum _ _ _).symm
    _ ≤ B * (L : ℝ) ^ q * Real.exp (δ * d) * A * ℓx ^ p *
          (Real.exp (δ₆ / 2 * d) * Real.exp (-(δ₆ / 2 * D x c₀))) *
            (Real.exp (δ₆ / 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L (δ₆ / 2)) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = _ := by
        have e : Real.exp ((δ + δ₆) * d) =
            Real.exp (δ * d) * Real.exp (δ₆ / 2 * d) * Real.exp (δ₆ / 2 * d) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
        simp only [D, d] at e ⊢
        rw [e]
        ring

end Decay

/-! ### The composite `G′ Q′* K⁻¹ Q′ G′` on a cell -/

section Composite

variable [DecidableEq κ]

/-- The Dirichlet solution read on `S`: `(G′ f|_S)(p) = ũ(p)`. -/
theorem inv_multiscaleOperatorOn_mulVec_apply (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) (f : (ι → ZMod n) × κ → ℂ)
    (p : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ fun q ↦ f q.1) p =
      dirichletSolution S L k Ω U Q a f p.1 := by
  rw [dirichletSolution, Subtype.val_injective.extend_apply]

/-- **The composite `G′ Q′* K⁻¹ Q′ G′` maps a source on one cell to a field decaying from the
cell, with no scale factor** (T. Bałaban, CMP 99 (1985), 389, (3.42) and (3.48) composed): if the
Dirichlet solution has the cell-local bound `B₁ ℓ² e^{-δ' ρ_c}` of (3.42) and the coarse operator
`K = Q′ G′² Q′*` the decay `‖K⁻¹(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤ B₃ e^{-δ₃ d(i, j)}` of (3.48),
then for `f` on the cell of `c₀` with `‖f‖ ≤ m₀`,
`‖(G′ Q′* K⁻¹ Q′ G′ f)(y)‖ ≤ C m₀ e^{-(δ₄/4) d(y, c₀)}`, for
`0 < δ₄ ≤ min (δ₃ - d log L / (ϱ - 1)) δ'`, `2 log L ≤ (δ' - δ₄/2)(ϱ - 1)` and
`2 d log L ≤ (δ₄/8)(ϱ - 1)`. -/
theorem norm_landauComposite_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    (hϱ1 : 1 < ϱ)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    (S : Finset (ι → ZMod n)) {B₁ δ' B₃ δ₃ δ₄ : ℝ} (hB₁ : 0 ≤ B₁) (hδ' : 0 < δ') (hB₃ : 0 ≤ B₃)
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
    (hδ₄b : δ₄ ≤ δ') (hq : 2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ - 1))
    (hsum : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ - 1))
    {c₀ : ι → ZMod n} (hc₀ : layerCorner L k Ω c₀ = c₀) (f : (ι → ZMod n) × κ → ℂ) (m₀ : ℝ)
    (hfc : ∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c₀) (hm : ∀ y, ‖euclideanField f y‖ ≤ m₀)
    (y : {x : (ι → ZMod n) × κ // x.1 ∈ S}) :
    ‖(((multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (averageOn S L k Ω Q)ᴴ *
        (cornerGreenSq S L k Ω U Q a)⁻¹ *
          (averageOn S L k Ω Q * (multiscaleOperatorOn S L k Ω U Q a)⁻¹)) *ᵥ
            fun q ↦ f q.1) y‖ ≤
      B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₁ * Real.exp (δ' * Fintype.card ι)) *
            Real.exp (δ' * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))) * m₀ *
        Real.exp (-(δ₄ / 2 / 2 * layerDist 𝕋 (L : ℝ) k Ω y.1.1 c₀)) := by
  classical
  have hL0 : 0 < L := hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hgeom.one_le)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c₀)
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set P := averageOn S L k Ω Q
  set K := cornerGreenSq S L k Ω U Q a
  -- the Dirichlet solution of the source
  set u : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ := G *ᵥ fun q ↦ f q.1
  set A₁ := B₁ * Real.exp (δ' * Fintype.card ι) * m₀
  have hA₁ : 0 ≤ A₁ := by positivity
  have hu : ∀ p : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ‖u p‖ ≤ A₁ * layerScale L k Ω p.1.1 ^ 2 *
      Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀)) := fun p ↦ by
    have e : u p = dirichletSolution S L k Ω U Q a f p.1 :=
      inv_multiscaleOperatorOn_mulVec_apply S U Q a f p
    have h1 := norm_le_norm_euclideanField (dirichletSolution S L k Ω U Q a f) p.1.1 p.1.2
    have h2 := hG c₀ hc₀ f m₀ hfc hm p.1.1
    have h3 := layerDist_le_infLayerDist_add hgeom hc₀ p.1.1
    have hexp : Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c₀)
        (cellSites_nonempty hc₀) p.1.1)) ≤ Real.exp (δ' * Fintype.card ι) *
          Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith [mul_le_mul_of_nonneg_left h3 hδ'.le]
    rw [e]
    refine h1.trans (h2.trans ?_)
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 p.1.1
    calc B₁ * layerScale L k Ω p.1.1 ^ 2 * Real.exp (-(δ' * infLayerDist L k Ω
          (cellSites L k Ω c₀) (cellSites_nonempty hc₀) p.1.1)) * m₀
        ≤ B₁ * layerScale L k Ω p.1.1 ^ 2 * (Real.exp (δ' * Fintype.card ι) *
            Real.exp (-(δ' * layerDist 𝕋 (L : ℝ) k Ω p.1.1 c₀))) * m₀ := by gcongr
      _ = _ := by simp only [A₁]; ring
  -- the average
  have hv := norm_averageOn_mulVec_le hgeom hsupp hent S hA₁ hδ'.le 2 c₀ u hu
  -- the coarse inverse
  set A₂ := Fintype.card κ * A₁ * Real.exp (δ' * Fintype.card ι)
  have hA₂ : 0 ≤ A₂ := by positivity
  have hw := norm_mulVec_le_of_cornerGreenSq_decay hgeom hϱ1 hsep S hB₃ hA₂ hδ' hK hδ₄ hδ₄a hδ₄b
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
  have hcomp : (G * Pᴴ * K⁻¹ * (P * G)) *ᵥ (fun q ↦ f q.1) = G *ᵥ fun q ↦ F q.1 := by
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

end Composite

/-! ### The bounds of `R(U)` -/

section Projection

variable [DecidableEq κ]

/-- `ρ_c(x) ≤ d(x, c)`: the corner is in its cell. -/
theorem infLayerDist_cellSites_le {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (x : ι → ZMod n) :
    infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x ≤
      layerDist 𝕋 (L : ℝ) k Ω x c := by
  have hcF : c ∈ cellSites L k Ω c := mem_filter.2 ⟨mem_univ c, hc⟩
  have hle : infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) x ≤
      layerDist 𝕋 (L : ℝ) k Ω c x := inf'_le (fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x) hcF
  rwa [layerDist_comm (Nat.cast_nonneg L)] at hle

variable (ι κ) in
/-- **`R(U)` in the weighted sup norms, with the plaquettes small in every cell**: the bound of
`exists_norm_multiscaleLandauProjection_mulVec_le` when the plaquette condition holds on the cell
of every corner of the torus. -/
theorem exists_norm_multiscaleLandauProjection_mulVec_le_of_global [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a)
    (m : ℕ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (N : ℝ),
      (∀ y, layerScale L k Ω y.1.1 ^ m * ‖f y‖ ≤ N) → ∀ y,
      layerScale L k Ω y.1.1 ^ m *
        ‖(multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ f) y‖ ≤
          B * N := by
  classical
  set d := Fintype.card ι
  have hγ : 0 < cellBound d (1 / 2) a ε₀ := by
    simp only [cellBound]
    norm_num
    linarith
  obtain ⟨B₁, δ', ϱ₀, α₀, hB₁, hδ', hα₀, hDir⟩ :=
    exists_norm_dirichletSolution_cellKernel_le ι κ hL ha hγ
  obtain ⟨B₃, δ₃, ϱ₃, hB₃, hδ₃, h348⟩ :=
    exists_norm_inv_cornerGreenSq_apply_le_of_global ι κ (by omega : 1 ≤ L) ha hε₀ hsmall
  set δ₄ := min (δ₃ / 2) δ'
  have hδ₄ : 0 < δ₄ := lt_min (half_pos hδ₃) hδ'
  have hδ₄3 : δ₄ ≤ δ₃ / 2 := min_le_left _ _
  have hδ₄' : δ₄ ≤ δ' := min_le_right _ _
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set Cℓ := ((m : ℝ) + 3 * d + 2) * Real.log L
  have hCℓ : 0 ≤ Cℓ := by positivity
  set ϱ₁ := max (max ϱ₀ ϱ₃) (2 + 16 * Cℓ / δ₄)
  have hϱ₁ : 2 + 16 * Cℓ / δ₄ ≤ ϱ₁ := le_max_right _ _
  have hX : 0 ≤ 16 * Cℓ / δ₄ := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hkey : Cℓ ≤ δ₄ / 16 * (ϱ₁ - 1) := by
    have h1 : δ₄ / 16 * (16 * Cℓ / δ₄) = Cℓ := by field_simp
    have h2 : δ₄ / 16 * (16 * Cℓ / δ₄) ≤ δ₄ / 16 * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hml : (m : ℝ) * Real.log L ≤ Cℓ := by nlinarith
  have hdl : 3 * (d : ℝ) * Real.log L ≤ Cℓ := by nlinarith
  have h2l : 2 * Real.log L ≤ Cℓ := by nlinarith
  have hϱpos : 0 < ϱ₁ - 1 := by linarith
  -- the conditions on the rates
  have hδ₄a : δ₄ ≤ δ₃ - d * (Real.log L / (ϱ₁ - 1)) := by
    have : (d : ℝ) * (Real.log L / (ϱ₁ - 1)) ≤ δ₄ / 16 := by
      rw [← mul_div_assoc, div_le_iff₀ hϱpos]
      nlinarith
    linarith
  have hq : 2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ₁ - 1) := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ δ' - δ₄ / 2 - δ₄ / 16) hϱpos.le]
  have hsum : 2 * (d : ℝ) * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ₁ - 1) := by nlinarith
  have hq' : ((m + 0 : ℕ) : ℝ) * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ₁ - 1) := by
    push_cast
    nlinarith
  have hsum' : 2 * (d : ℝ) * Real.log L ≤ δ₄ / 2 / 2 / 2 / 2 * (ϱ₁ - 1) := by nlinarith
  set C_R := B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * d) *
    layerSumConst d L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
      (B₃ * (Fintype.card κ * (B₁ * Real.exp (δ' * d)) * Real.exp (δ' * d)) * (L : ℝ) ^ d *
        (Fintype.card κ * layerSumConst d L (δ₄ / 2))) * Real.exp (δ₄ / 2 * d)))
  have hS₁ := layerSumConst_nonneg d L (δ₄ / 2 / 2)
  have hS₂ := layerSumConst_nonneg d L (δ₄ / 2)
  have hS₃ := layerSumConst_nonneg d L (δ₄ / 2 / 2 / 2)
  have hC_R : 0 ≤ C_R := by positivity
  set B := 1 + C_R * (L : ℝ) ^ (m + 0) *
    (Real.exp (δ₄ / 2 / 2 / 2 * d) * layerSumConst d L (δ₄ / 2 / 2 / 2)) * Fintype.card κ
  refine ⟨B, ϱ₁, α₀, by positivity, hα₀,
    fun n _ k Ω hgeom hsep S hSc hS o ho ho' U hU α hα hαα hloc f N hf y ↦ ?_⟩
  have hL0 : 0 < L := hgeom.one_le
  have hN : 0 ≤ N := (mul_nonneg (by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 y.1.1; positivity) (norm_nonneg _)).trans (hf y)
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity)) (hsep j hj hjk x hx y hy)
  have hsep₃ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₃ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₀ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (hS x hx y hy)
  set Q := layerCellSumMatrix o L k Ω U
  have hQcell : IsCellAverage L k Ω U Q a (cellBound d (1 / 2) a ε₀) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU (by norm_num) (by norm_num) ha.le
  have hloc' := hDir n k Ω hgeom hsep₀ S hS₀ o ho ho' U
    (fun _ x ↦ ((layerTransport o L k Ω U x : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) 0 isAveragingKernel_layerTransport le_rfl
    hQcell α hα (by linarith) hloc
  -- the Dirichlet solution on a cell, for any source
  have hrestrict : ∀ f : (ι → ZMod n) × κ → ℂ, dirichletSolution S L k Ω U Q a f =
      dirichletSolution S L k Ω U Q a (fun y ↦ if y.1 ∈ S then f y else 0) := fun f ↦ by
    simp only [dirichletSolution]
    congr 2
    funext p
    simp [p.2]
  have hG : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution S L k Ω U Q a f) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀ := by
    intro c hc f m₀ hfc hm z
    set f' : (ι → ZMod n) × κ → ℂ := fun y ↦ if y.1 ∈ S then f y else 0
    have hfc' : ∀ y, f' y ≠ 0 → layerCorner L k Ω y.1 = c := fun y hy ↦ hfc y (by
      by_contra h0
      exact hy (by simp [f', h0]))
    have hfS' : ∀ y, f' y ≠ 0 → y.1 ∈ S := fun y hy ↦ by
      by_contra h0
      exact hy (by simp [f', h0])
    have hm' : ∀ y, ‖euclideanField f' y‖ ≤ m₀ := fun y ↦ by
      by_cases hy : y ∈ S
      · have : euclideanField f' y = euclideanField f y := by
          ext i
          simp [euclideanField, f', hy]
        rw [this]
        exact hm y
      · have : euclideanField f' y = 0 := by
          ext i
          simp [euclideanField, f', hy]
        rw [this, norm_zero]
        exact (norm_nonneg _).trans (hm y)
    rw [hrestrict f]
    exact (hloc' c hc f' m₀ hfc' hfS' hm' z).1
  have hK := h348 n k Ω U o hgeom ho ho' hU hsep₃ S hSc
  have hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1 :=
    fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h
  have hent : ∀ b y, ‖Q b y‖ ≤ 1 := fun b y ↦ norm_layerCellSumMatrix_apply_le b y
  -- the composite as a linear map, cell by cell
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set P := averageOn S L k Ω Q
  set K := cornerGreenSq S L k Ω U Q a
  set TR : ((ι → ZMod n) × κ → ℂ) →ₗ[ℂ] ({x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) :=
    (G * Pᴴ * K⁻¹ * (P * G)).mulVecLin ∘ₗ LinearMap.funLeft ℂ ℂ Subtype.val
  have hT : ∀ (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (f : (ι → ZMod n) × κ → ℂ)
      (m₀ : ℝ), (∀ y, f y ≠ 0 → layerCorner L k Ω y.1 = c) →
      (∀ y, ‖euclideanField f y‖ ≤ m₀) → ∀ z : {x : (ι → ZMod n) × κ // x.1 ∈ S},
        ‖TR f z‖ ≤ C_R * layerScale L k Ω z.1.1 ^ 0 *
          Real.exp (-(δ₄ / 2 / 2 * infLayerDist L k Ω (cellSites L k Ω c)
            (cellSites_nonempty hc) z.1.1)) * m₀ := by
    intro c hc f m₀ hfc hm z
    have hm0 : 0 ≤ m₀ := (norm_nonneg _).trans (hm c)
    have h := norm_landauComposite_mulVec_le hgeom hsep hϱ1 hsupp hent S hB₁ hδ' hB₃ hG hK hδ₄
      hδ₄a hδ₄' hq hsum hc f m₀ hfc hm z
    have hρ := infLayerDist_cellSites_le (k := k) (Ω := Ω) hc z.1.1
    refine h.trans ?_
    rw [pow_zero, mul_one, mul_assoc C_R, mul_assoc C_R, mul_comm m₀]
    gcongr
  -- the source on the torus
  set F : (ι → ZMod n) × κ → ℂ := Function.extend Subtype.val f 0
  have hFf : (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ F q.1) = f :=
    funext fun q ↦ Subtype.val_injective.extend_apply _ _ _
  have hF : ∀ x, layerScale L k Ω x ^ (m + 0) * ‖euclideanField F x‖ ≤ Fintype.card κ * N :=
    fun x ↦ by
      have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 x
      have hcomp : ∀ i, layerScale L k Ω x ^ m * ‖F (x, i)‖ ≤ N := fun i ↦ by
        by_cases hx : x ∈ S
        · have e : F (x, i) = f ⟨(x, i), hx⟩ :=
            Subtype.val_injective.extend_apply f 0 ⟨(x, i), hx⟩
          rw [e]
          exact hf ⟨(x, i), hx⟩
        · have e : F (x, i) = 0 := by
            simp only [F]
            rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hx (by
              have := q.2
              rw [hq] at this
              exact this)]
            rfl
          rw [e, norm_zero, mul_zero]
          exact hN
      calc layerScale L k Ω x ^ (m + 0) * ‖euclideanField F x‖
          ≤ layerScale L k Ω x ^ m * ∑ i, ‖F (x, i)‖ :=
            mul_le_mul_of_nonneg_left (norm_euclideanField_le_sum F x) (by positivity)
        _ = ∑ i, layerScale L k Ω x ^ m * ‖F (x, i)‖ := mul_sum _ _ _
        _ ≤ ∑ _i : κ, N := sum_le_sum fun i _ ↦ hcomp i
        _ = Fintype.card κ * N := by rw [sum_const, card_univ, nsmul_eq_mul]
  have hglob := norm_apply_le_of_forall_cell hgeom hsep hϱ1 TR (fun z ↦ z.1.1) hC_R
    (half_pos (half_pos hδ₄)) (p := 0) hT m hq' hsum' F hF y
  -- `R f = f - T f`
  have hR : (multiscaleLandauProjection S L k Ω U Q a *ᵥ f) y = f y - TR F y := by
    have e : TR F = (G * Pᴴ * K⁻¹ * (P * G)) *ᵥ f := by
      change (G * Pᴴ * K⁻¹ * (P * G)) *ᵥ (fun q ↦ F q.1) = _
      rw [hFf]
    rw [e, multiscaleLandauProjection, sub_mulVec, one_mulVec, Pi.sub_apply]
  rw [hR]
  calc layerScale L k Ω y.1.1 ^ m * ‖f y - TR F y‖
      ≤ layerScale L k Ω y.1.1 ^ m * ‖f y‖ + layerScale L k Ω y.1.1 ^ m * ‖TR F y‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by
          have := layerScale_pos (k := k) (Ω := Ω) hL0 y.1.1; positivity)
    _ ≤ N + C_R * (L : ℝ) ^ (m + 0) *
          (Real.exp (δ₄ / 2 / 2 / 2 * d) * layerSumConst d L (δ₄ / 2 / 2 / 2)) *
            (Fintype.card κ * N) := add_le_add (hf y) hglob
    _ = B * N := by simp only [B]; ring

omit [Fintype κ] [DecidableEq κ] in
/-- **`S` is a union of cells** when it contains the cells of its corners and `Ω₁` is separated
from its complement: the cells of the layers `≥ 1` lie in `Ω₁ ⊆ S`, those of layer `0` are single
sites. -/
theorem mem_iff_layerCorner_mem (hgeom : IsMultiscaleGeometry L k Ω) {ϱ₀ : ℝ} (hϱ₀ : 0 ≤ ϱ₀)
    {S : Finset (ι → ZMod n)} (hSc : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y)
    (x : ι → ZMod n) : x ∈ S ↔ layerCorner L k Ω x ∈ S := by
  have hL0 : 0 < L := hgeom.one_le
  refine ⟨fun hx ↦ ?_, hSc x⟩
  rcases Nat.eq_zero_or_pos (layer k Ω x) with h0 | h1
  · have e : layerCorner L k Ω x = x := by
      funext μ
      simp [layerCorner, blockCorner, h0]
    rwa [e]
  · have hc1 : layerCorner L k Ω x ∈ Ω 1 := by
      refine mem_of_le_layer hgeom.nested le_rfl ?_
      rw [layer_layerCorner hL0 hgeom.nested hgeom.block]
      exact h1
    by_contra hc
    have h := hS _ hc _ hc1
    rw [SimpleGraph.dist_self] at h
    push_cast at h
    linarith

variable (ι κ) in
/-- **The Landau projection `R(U)` is bounded in the weighted sup norms**, uniformly in the
volume, the depth, the domains and the field (T. Bałaban, CMP 99 (1985), 389, (3.25) with the
bounds of Theorems 3.1–3.2; nested domains, Dirichlet conditions outside a union of cells `S`,
the covariant axial cell sum). For every `L ≥ 2`, `a > 0`, `ε₀` with `2 d³ ε₀² < min (2/d) a` and
`m ∈ ℕ` there are `B`, a separation `ϱ₀` and `α₀ > 0` (depending on `d`, the colours, `L`, `a`,
`ε₀` and `m`) such that, on every torus and multiscale geometry separated by `ϱ₀`, for every `S`
containing the cells of its corners with `Ω₁` separated by `ϱ₀` from its complement, and every
gauge field with plaquettes on the cell of each corner `c` **of `S`** within `ε₀ ℓ(c)^{-2}` of `1`
and, near each site of `Ω₁`, links within `α ℓ⁻¹` of `1` and divergence within `α ℓ⁻²` of `0` in
some gauge (`α ≤ α₀`),

  `ℓ(y)^m ‖(R(U) f)(y)‖ ≤ B N` whenever `ℓ^m ‖f‖ ≤ N`.

`m = 0` and `m = 2` are `|R f| ≤ B |f|` and `|R f|_{(-2)} ≤ B |f|_{(-2)}`. The field is not
constrained outside `S` (CMP 99 after (3.36)): `R(U)` reads it only on the links touching `S`
(`multiscaleLandauProjection_congr`), the neighbourhoods of the sites of `Ω₁` lie in `S`
(`mem_of_torusDist_le_of_mem_one`), and `touchLinks S U` has small plaquettes in every cell. -/
theorem exists_norm_multiscaleLandauProjection_mulVec_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a)
    (m : ℕ) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ c, layerCorner L k Ω c = c → c ∈ S → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ) (N : ℝ),
      (∀ y, layerScale L k Ω y.1.1 ^ m * ‖f y‖ ≤ N) → ∀ y,
      layerScale L k Ω y.1.1 ^ m *
        ‖(multiscaleLandauProjection S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ f) y‖ ≤
          B * N := by
  obtain ⟨B, ϱ₁, α₀, hB, hα₀, h⟩ :=
    exists_norm_multiscaleLandauProjection_mulVec_le_of_global ι κ hL ha hε₀ hsmall m
  set R := comparisonRadius (Fintype.card ι) L
  have hR : 0 ≤ R := (comparisonRadius_pos _ L).le
  set ϱ₀ := max ϱ₁ (2 * (3 * R) * L + 1)
  have hϱ₀ : 2 * (3 * R) * L ≤ ϱ₀ := by
    have := le_max_right ϱ₁ (2 * (3 * R) * L + 1)
    linarith
  have hϱ₀0 : 0 ≤ ϱ₀ := by
    have : 0 ≤ 2 * (3 * R) * L := by positivity
    linarith
  refine ⟨B, ϱ₀, α₀, hB, hα₀,
    fun n _ k Ω hgeom hsep S hSc hS o ho ho' U hU α hα hαα hloc f N hf y ↦ ?_⟩
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₁ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₁ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hSiff := mem_iff_layerCorner_mem hgeom hϱ₀0 hSc hS
  have htouch : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = touchLinks S U l := fun l hl ↦ (touchLinks_of_mem hl).symm
  rw [multiscaleLandauProjection_congr htouch
    fun b y hy ↦ layerCellSumMatrix_apply_congr hgeom ho hSiff htouch b hy]
  exact h n k Ω hgeom hsep₁ S hSc hS₁ o ho ho' (touchLinks S U)
    (norm_plaquetteHolonomy_touchLinks_sub_one_le hgeom hSiff hε₀ hU) α hα hαα
    (fun x hx ↦ exists_gauge_touchLinks hgeom hR hϱ₀ hsep hS hx (hloc x hx)) f N hf y

end Projection

/-! ### The bounds of `H′(U)` -/

section Minimizer

variable [DecidableEq κ]

/-- **The minimiser `H′(U) = G′² Q′* (Q′ G′² Q′*)⁻¹`** (T. Bałaban, CMP 99 (1985), 389,
Section 3), from coarse fields to fields on `S`; `Q′ H′ = 1`
(`averageOn_mul_multiscaleLandauMinimizer`). -/
noncomputable def multiscaleLandauMinimizer (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} (CornerIndex L k Ω S κ) ℂ :=
  (multiscaleOperatorOn S L k Ω U Q a)⁻¹ * (multiscaleOperatorOn S L k Ω U Q a)⁻¹ *
    (averageOn S L k Ω Q)ᴴ * (cornerGreenSq S L k Ω U Q a)⁻¹

/-- **`H′` is a right inverse of the averaging**: `Q′ H′ = 1` when `Q′ G′² Q′*` is invertible. -/
theorem averageOn_mul_multiscaleLandauMinimizer (S : Finset (ι → ZMod n))
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hK : IsUnit (cornerGreenSq S L k Ω U Q a)) :
    averageOn S L k Ω Q * multiscaleLandauMinimizer S L k Ω U Q a = 1 := by
  rw [multiscaleLandauMinimizer, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  exact mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hK)


variable (ι κ) in
/-- **`H′(U)` bounded, with the plaquettes small in every cell**: the bound of
`exists_norm_multiscaleLandauMinimizer_mulVec_le` when the plaquette condition holds on the cell
of every corner of the torus. -/
theorem exists_norm_multiscaleLandauMinimizer_mulVec_le_of_global [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (X : CornerIndex L k Ω S κ → ℂ) (N : ℝ), 0 ≤ N →
      (∀ j, ‖X j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι) → ∀ x : ι → ZMod n,
      ‖euclideanField (Function.extend Subtype.val
          (multiscaleLandauMinimizer S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ X) 0) x‖ ≤
        B * N ∧
      ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ
          Function.extend Subtype.val
            (multiscaleLandauMinimizer S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ X) 0)
          (x, μ)‖ ≤ B * N := by
  classical
  set d := Fintype.card ι
  have hγ : 0 < cellBound d (1 / 2) a ε₀ := by
    simp only [cellBound]
    norm_num
    linarith
  obtain ⟨B₂, ϱ₂, α₂, hB₂, hα₂, hW₂⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_le ι κ hL ha hγ 2
  obtain ⟨B₀, ϱ₀, α₀, hB₀, hα₀, hW₀⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_le ι κ hL ha hγ 0
  obtain ⟨B₃, δ₃, ϱ₃, hB₃, hδ₃, h348⟩ :=
    exists_norm_inv_cornerGreenSq_apply_le_of_global ι κ (by omega : 1 ≤ L) ha hε₀ hsmall
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hlog : 0 ≤ Real.log L := Real.log_nonneg hL1
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  set Cℓ := (2 * (d : ℝ) + 4) * Real.log L
  have hCℓ : 0 ≤ Cℓ := by positivity
  set ϱ₁ := max (max (max ϱ₂ ϱ₀) ϱ₃) (2 + 4 * Cℓ / δ₃)
  have hϱ₁ : 2 + 4 * Cℓ / δ₃ ≤ ϱ₁ := le_max_right _ _
  have hX : 0 ≤ 4 * Cℓ / δ₃ := by positivity
  have hϱ1 : 1 < ϱ₁ := by linarith
  have hkey : Cℓ ≤ δ₃ / 4 * (ϱ₁ - 1) := by
    have h1 : δ₃ / 4 * (4 * Cℓ / δ₃) = Cℓ := by field_simp
    have h2 : δ₃ / 4 * (4 * Cℓ / δ₃) ≤ δ₃ / 4 * (ϱ₁ - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hrate : (2 * (d : ℝ) + 4) * Real.log L ≤ δ₃ / 2 * (ϱ₁ - 1) := by nlinarith
  have hcond : 2 * (d : ℝ) * Real.log L ≤ δ₃ / 2 / 2 * (ϱ₁ - 1) := by nlinarith
  set A := B₃ * (L : ℝ) ^ (d + 4) * (L : ℝ) ^ d * (Fintype.card κ * layerSumConst d L (δ₃ / 2))
  have hA : 0 ≤ A := by have := layerSumConst_nonneg d L (δ₃ / 2); positivity
  refine ⟨B₀ * (B₂ * (Fintype.card κ * (Fintype.card κ * A))), ϱ₁, min α₂ α₀, by positivity,
    lt_min hα₂ hα₀,
    fun n _ k Ω hgeom hsep S hSc hS o ho ho' U hU α hα hαα hloc X N hN hXN x ↦ ?_⟩
  have hL0 : 0 < L := hgeom.one_le
  have hsepr : ∀ r, r ≤ ϱ₁ → ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), r * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun r hr j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr (by positivity))
      (hsep j hj hjk x hx y hy)
  have hSr : ∀ r, r ≤ ϱ₁ → ∀ x ∉ S, ∀ y ∈ Ω 1, r <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun r hr x hx y hy ↦ lt_of_le_of_lt hr (hS x hx y hy)
  have h₂ : ϱ₂ ≤ ϱ₁ := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₀ : ϱ₀ ≤ ϱ₁ := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have h₃ : ϱ₃ ≤ ϱ₁ := (le_max_right _ _).trans (le_max_left _ _)
  set Q := layerCellSumMatrix o L k Ω U
  have hQcell : IsCellAverage L k Ω U Q a (cellBound d (1 / 2) a ε₀) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU (by norm_num) (by norm_num) ha.le
  set M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
    fun _ x ↦ ((layerTransport o L k Ω U x : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
  have hK := h348 n k Ω U o hgeom ho ho' hU (hsepr ϱ₃ h₃) S hSc
  set G := (multiscaleOperatorOn S L k Ω U Q a)⁻¹
  set P := averageOn S L k Ω Q
  set K := cornerGreenSq S L k Ω U Q a
  -- the coarse inverse
  have hKX := norm_mulVec_le_of_cornerGreenSq_decay_of_sum hgeom hϱ1 (hsepr ϱ₁ le_rfl) S hB₃ hδ₃
    hK hrate hcond X hXN
  -- the adjoint average
  have hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1 :=
    fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h
  have hent : ∀ b y, ‖Q b y‖ ≤ 1 := fun b y ↦ norm_layerCellSumMatrix_apply_le b y
  set w := K⁻¹ *ᵥ X
  set g := Pᴴ *ᵥ w
  have hg : ∀ y : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      layerScale L k Ω y.1.1 ^ 4 * ‖g y‖ ≤ Fintype.card κ * (A * N) := fun y ↦ by
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y.1.1
    have h := norm_averageOn_conjTranspose_mulVec_le hgeom hsupp hent S (A := A * N)
      (δ := 0) (by positivity) le_rfl 4 0 w (fun i ↦ by
        rw [zero_mul, neg_zero, Real.exp_zero, mul_one,
          le_div_iff₀ (pow_pos (layerScale_pos hL0 _) 4), mul_comm]
        exact hKX i) y
    simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at h
    rw [le_div_iff₀ (pow_pos hℓ 4)] at h
    linarith
  -- the coarse field as a source on the torus
  set F₁ : (ι → ZMod n) × κ → ℂ := Function.extend Subtype.val g 0
  have hF₁S : (fun q : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ F₁ q.1) = g :=
    funext fun q ↦ Subtype.val_injective.extend_apply _ _ _
  set N₁ := Fintype.card κ * (Fintype.card κ * (A * N))
  have hN₁ : 0 ≤ N₁ := by positivity
  have hF₁ : ∀ y, layerScale L k Ω y ^ (2 + 2) * ‖euclideanField F₁ y‖ ≤ N₁ := fun y ↦ by
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL0 y
    have hcomp : ∀ i, layerScale L k Ω y ^ 4 * ‖F₁ (y, i)‖ ≤ Fintype.card κ * (A * N) :=
      fun i ↦ by
        by_cases hy : y ∈ S
        · have e : F₁ (y, i) = g ⟨(y, i), hy⟩ :=
            Subtype.val_injective.extend_apply g 0 ⟨(y, i), hy⟩
          rw [e]
          exact hg ⟨(y, i), hy⟩
        · have e : F₁ (y, i) = 0 := by
            simp only [F₁]
            rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hy (by
              have := q.2
              rw [hq] at this
              exact this)]
            rfl
          rw [e, norm_zero, mul_zero]
          positivity
    calc layerScale L k Ω y ^ (2 + 2) * ‖euclideanField F₁ y‖
        ≤ layerScale L k Ω y ^ 4 * ∑ i, ‖F₁ (y, i)‖ :=
          mul_le_mul_of_nonneg_left (norm_euclideanField_le_sum F₁ y) (by positivity)
      _ = ∑ i, layerScale L k Ω y ^ 4 * ‖F₁ (y, i)‖ := mul_sum _ _ _
      _ ≤ ∑ _i : κ, Fintype.card κ * (A * N) := sum_le_sum fun i _ ↦ hcomp i
      _ = N₁ := by rw [sum_const, card_univ, nsmul_eq_mul]
  -- the two Dirichlet solutions
  have hW₂' := hW₂ n k Ω hgeom (hsepr ϱ₂ h₂) S (hSr ϱ₂ h₂) o ho ho' U M 0
    isAveragingKernel_layerTransport le_rfl hQcell α hα
    (by linarith [min_le_left α₂ α₀]) hloc F₁ N₁ hF₁
  set F₂ := dirichletSolution S L k Ω U Q a F₁
  have hF₂ : ∀ y, layerScale L k Ω y ^ (0 + 2) * ‖euclideanField F₂ y‖ ≤ B₂ * N₁ :=
    fun y ↦ (hW₂' y).1
  have hW₀' := hW₀ n k Ω hgeom (hsepr ϱ₀ h₀) S (hSr ϱ₀ h₀) o ho ho' U M 0
    isAveragingKernel_layerTransport le_rfl hQcell α hα
    (by linarith [min_le_right α₂ α₀]) hloc F₂ (B₂ * N₁) hF₂ x
  -- `H′ X` is the second solution
  have hext : Function.extend Subtype.val (multiscaleLandauMinimizer S L k Ω U Q a *ᵥ X) 0 =
      dirichletSolution S L k Ω U Q a F₂ := by
    have e1 : (fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ F₂ p.1) = G *ᵥ g := by
      funext p
      rw [← hF₁S]
      exact (inv_multiscaleOperatorOn_mulVec_apply S U Q a F₁ p).symm
    rw [dirichletSolution, e1, multiscaleLandauMinimizer]
    simp only [g, w, ← mulVec_mulVec]
    rfl
  rw [hext]
  have hB : B₀ * (B₂ * N₁) = B₀ * (B₂ * (Fintype.card κ * (Fintype.card κ * A))) * N := by
    simp only [N₁]
    ring
  refine ⟨?_, fun μ ↦ ?_⟩
  · have h := hW₀'.1
    rw [pow_zero, one_mul] at h
    exact h.trans (le_of_eq hB)
  · have h := hW₀'.2 μ
    rw [zero_add, pow_one] at h
    exact h.trans (le_of_eq hB)

/-- `H′` reads the field only on the links touching `S` and the averaging on the columns of
`S`. -/
theorem multiscaleLandauMinimizer_congr {S : Finset (ι → ZMod n)}
    {U U' : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {Q Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) :
    multiscaleLandauMinimizer S L k Ω U Q a = multiscaleLandauMinimizer S L k Ω U' Q' a := by
  rw [multiscaleLandauMinimizer, multiscaleLandauMinimizer, multiscaleOperatorOn_congr hU hQ,
    averageOn_congr hQ, cornerGreenSq_congr hU hQ]

variable (ι κ) in
/-- **The minimiser `H′(U)` is bounded, with its covariant differences at the block scale**,
uniformly in the volume, the depth, the domains and the field (T. Bałaban, CMP 99 (1985), 389,
Theorems 3.1–3.2 composed; nested domains, Dirichlet conditions outside a union of cells `S`, the
covariant axial cell sum `Q′`). Under the hypotheses of
`exists_norm_multiscaleLandauProjection_mulVec_le` (plaquettes small on the cells of `S`, local
gauges near the sites of `Ω₁`), for a coarse field `X` with `‖X(j)‖ ≤ N ℓ_j^d` (`ℓ^{-d} X` is the
field of block means, `Q′` being the cell sum), the field `H′ X` extended by `0` outside `S`
satisfies, at every site of the torus,

  `‖(H′ X)(x)‖ ≤ B N`,  `ℓ(x) ‖(D_U H′ X)(x, μ)‖ ≤ B N`. -/
theorem exists_norm_multiscaleLandauMinimizer_mulVec_le [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ c, layerCorner L k Ω c = c → c ∈ S → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ (X : CornerIndex L k Ω S κ → ℂ) (N : ℝ), 0 ≤ N →
      (∀ j, ‖X j‖ ≤ N * layerScale L k Ω j.1.1 ^ Fintype.card ι) → ∀ x : ι → ZMod n,
      ‖euclideanField (Function.extend Subtype.val
          (multiscaleLandauMinimizer S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ X) 0) x‖ ≤
        B * N ∧
      ∀ μ : ι, layerScale L k Ω x * ‖euclideanField (torusDiffMatrix U *ᵥ
          Function.extend Subtype.val
            (multiscaleLandauMinimizer S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ X) 0)
          (x, μ)‖ ≤ B * N := by
  obtain ⟨B, ϱ₁, α₀, hB, hα₀, h⟩ :=
    exists_norm_multiscaleLandauMinimizer_mulVec_le_of_global ι κ hL ha hε₀ hsmall
  set R := comparisonRadius (Fintype.card ι) L
  have hR : 0 ≤ R := (comparisonRadius_pos _ L).le
  set ϱ₀ := max ϱ₁ (2 * (3 * R) * L + 1)
  have hϱ₀ : 2 * (3 * R) * L ≤ ϱ₀ := by
    have := le_max_right ϱ₁ (2 * (3 * R) * L + 1)
    linarith
  have hϱ₀0 : 0 ≤ ϱ₀ := by
    have : 0 ≤ 2 * (3 * R) * L := by positivity
    linarith
  refine ⟨B, ϱ₀, α₀, hB, hα₀,
    fun n _ k Ω hgeom hsep S hSc hS o ho ho' U hU α hα hαα hloc X N hN hXN x ↦ ?_⟩
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₁ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₁ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hSiff := mem_iff_layerCorner_mem hgeom hϱ₀0 hSc hS
  have htouch : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = touchLinks S U l := fun l hl ↦ (touchLinks_of_mem hl).symm
  have hQ := fun (b : (ι → ZMod n) × κ) (y : (ι → ZMod n) × κ) (hy : y.1 ∈ S) ↦
    layerCellSumMatrix_apply_congr hgeom ho hSiff htouch b hy
  set v := multiscaleLandauMinimizer S L k Ω U (layerCellSumMatrix o L k Ω U) a *ᵥ X
  have hv : ∀ p : (ι → ZMod n) × κ, p.1 ∉ S →
      Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) v 0 p = 0 :=
    fun p hp ↦ by
      rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (by
        have := q.2
        rw [hq] at this
        exact this)]
      rfl
  rw [torusDiffMatrix_mulVec_congr htouch hv]
  simp only [v]
  rw [multiscaleLandauMinimizer_congr htouch hQ]
  exact h n k Ω hgeom hsep₁ S hSc hS₁ o ho ho' (touchLinks S U)
    (norm_plaquetteHolonomy_touchLinks_sub_one_le hgeom hSiff hε₀ hU) α hα hαα
    (fun x hx ↦ exists_gauge_touchLinks hgeom hR hϱ₀ hsep hS hx (hloc x hx)) X N hN hXN x


variable (ι κ) in
/-- **The Laplacian is inverted on `N(Q′)` uniformly** (the linear part of T. Bałaban, CMP 99
(1985) 75, Theorem 2, at a regular background; slice (a) of L2, Divergences E2-ROUTE): with the
plaquettes small in every cell and the regularity of `exists_norm_dirichletSolution_cellKernel_
weighted_le` near `Ω₁`, there are `B`, `ϱ₀`, `α₀`, uniform in the torus and the depth, such that
every gauge function `λ` on `S` with `Q′ λ = 0` (`Q′` the covariant axial cell sum) is `G′ Δ_U λ`
(`eq_inv_multiscaleOperatorOn_mulVec`), hence `‖λ‖ ≤ B N` and `ℓ ‖D_U λ‖ ≤ B N` whenever
`ℓ² ‖Δ_U λ‖ ≤ N`. By `multiscaleLandauProjection_mulVec_eq_self_iff` the map `λ ↦ Δ_U λ` on
`N(Q′)` is onto the range of `R(U)`: its inverse there is `G′`. -/
theorem exists_norm_le_of_averageOn_mulVec_eq_zero_of_global [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ v = 0 → ∀ N : ℝ,
      (∀ y, layerScale L k Ω y ^ 2 *
        ‖euclideanField (Function.extend Subtype.val (laplacianOn S U *ᵥ v) 0) y‖ ≤ N) →
      ∀ x : ι → ZMod n,
      ‖euclideanField (Function.extend Subtype.val v 0) x‖ ≤ B * N ∧
      ∀ μ : ι, layerScale L k Ω x *
        ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val v 0) (x, μ)‖ ≤
          B * N := by
  classical
  set d := Fintype.card ι
  have hγ : 0 < cellBound d (1 / 2) a ε₀ := by
    simp only [cellBound]
    norm_num
    linarith
  obtain ⟨B₀, ϱ₀, α₀, hB₀, hα₀, hW₀⟩ :=
    exists_norm_dirichletSolution_cellKernel_weighted_le ι κ hL ha hγ 0
  refine ⟨B₀, max ϱ₀ 0, α₀, hB₀, hα₀,
    fun n _ k Ω hgeom hsep S hSc hS o ho ho' U hU α hα hαα hloc v hv N hN x ↦ ?_⟩
  have hsep₀ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₀ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hSiff := mem_iff_layerCorner_mem hgeom (le_max_right ϱ₀ 0) hSc hS
  set Q := layerCellSumMatrix o L k Ω U
  have hQcell : IsCellAverage L k Ω U Q a (cellBound d (1 / 2) a ε₀) :=
    isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU (by norm_num) (by norm_num) ha.le
  set M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ :=
    fun _ x ↦ ((layerTransport o L k Ω U x : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
  have hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1 :=
    fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h
  have hB := isUnit_multiscaleOperatorOn hgeom ha.le hγ hQcell S
  set F := Function.extend Subtype.val (laplacianOn S U *ᵥ v) 0
  have hFS : (fun p : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ F p.1) = laplacianOn S U *ᵥ v :=
    funext fun p ↦ Subtype.val_injective.extend_apply _ _ p
  have hvG := eq_inv_multiscaleOperatorOn_mulVec (U := U) hgeom hsupp S
    (fun x hx ↦ (hSiff x).1 hx) hB hv (g := laplacianOn S U *ᵥ v)
    (by rw [laplacianOn_eq_conjTranspose_mul, mulVec_mulVec])
  have hext : Function.extend Subtype.val v 0 = dirichletSolution S L k Ω U Q a F := by
    rw [dirichletSolution, hFS, ← hvG]
  have hW₀' := hW₀ n k Ω hgeom hsep₀ S hS₀ o ho ho' U M 0
    isAveragingKernel_layerTransport le_rfl hQcell α hα (by linarith) hloc F N
    (fun y ↦ by rw [zero_add]; exact hN y) x
  rw [hext]
  refine ⟨?_, fun μ ↦ ?_⟩
  · have h := hW₀'.1
    rw [pow_zero, one_mul] at h
    exact h
  · have h := hW₀'.2 μ
    rw [zero_add, pow_one] at h
    exact h


variable (ι κ) in
/-- **The Laplacian is inverted on `N(Q′)` uniformly, with the regularity on `S` only** (L2 slice
(a) localized, Divergences E2-ROUTE; the linear part of T. Bałaban, CMP 99 (1985) 75, Theorem 2):
`exists_norm_le_of_averageOn_mulVec_eq_zero_of_global` with the plaquettes small only in the cells
of `S`. The Dirichlet data read `U` only on the links touching `S` (`laplacianOn_congr`,
`averageOn_congr`, `torusDiffMatrix_mulVec_congr`), and the field `touchLinks S U`, equal to `U`
there and `1` elsewhere, satisfies the global hypotheses (`norm_plaquetteHolonomy_touchLinks_sub_
one_le`, `exists_gauge_touchLinks`, at `ϱ₀ ≥ 2 (3R) L`). -/
theorem exists_norm_le_of_averageOn_mulVec_eq_zero [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a ε₀ : ℝ} (ha : 0 < a) (hε₀ : 0 ≤ ε₀)
    (hsmall : 2 * (Fintype.card ι : ℝ) ^ 3 * ε₀ ^ 2 < min (2 / (Fintype.card ι : ℝ)) a) :
    ∃ B ϱ₀ α₀ : ℝ, 0 ≤ B ∧ 0 < α₀ ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ c, layerCorner L k Ω c = c → c ∈ S → ∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox c (L ^ layer k Ω c) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2) →
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ →
      (∀ x ∈ Ω 1, ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
        (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤
          3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
            α / (L : ℝ) ^ layer k Ω x) ∧
        ∀ z, torusDist x z ≤ 3 * comparisonRadius (Fintype.card ι) L * (L : ℝ) ^ layer k Ω x →
          ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) →
      ∀ v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      averageOn S L k Ω (layerCellSumMatrix o L k Ω U) *ᵥ v = 0 → ∀ N : ℝ,
      (∀ y, layerScale L k Ω y ^ 2 *
        ‖euclideanField (Function.extend Subtype.val (laplacianOn S U *ᵥ v) 0) y‖ ≤ N) →
      ∀ x : ι → ZMod n,
      ‖euclideanField (Function.extend Subtype.val v 0) x‖ ≤ B * N ∧
      ∀ μ : ι, layerScale L k Ω x *
        ‖euclideanField (torusDiffMatrix U *ᵥ Function.extend Subtype.val v 0) (x, μ)‖ ≤
          B * N := by
  obtain ⟨B, ϱ₁, α₀, hB, hα₀, h⟩ :=
    exists_norm_le_of_averageOn_mulVec_eq_zero_of_global ι κ hL ha hε₀ hsmall
  set R := comparisonRadius (Fintype.card ι) L
  have hR : 0 ≤ R := (comparisonRadius_pos _ L).le
  set ϱ₀ := max ϱ₁ (2 * (3 * R) * L + 1)
  have hϱ₀ : 2 * (3 * R) * L ≤ ϱ₀ := by
    have := le_max_right ϱ₁ (2 * (3 * R) * L + 1)
    linarith
  have hϱ₀0 : 0 ≤ ϱ₀ := by
    have : 0 ≤ 2 * (3 * R) * L := by positivity
    linarith
  refine ⟨B, ϱ₀, α₀, hB, hα₀,
    fun n _ k Ω hgeom hsep S hSc hS o ho ho' U hU α hα hαα hloc v hv N hN x ↦ ?_⟩
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun j hj hjk x hx y hy ↦ lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by positivity)) (hsep j hj hjk x hx y hy)
  have hS₁ : ∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₁ <
      (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :=
    fun x hx y hy ↦ lt_of_le_of_lt (le_max_left _ _) (hS x hx y hy)
  have hSiff := mem_iff_layerCorner_mem hgeom hϱ₀0 hSc hS
  have htouch : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = touchLinks S U l := fun l hl ↦ (touchLinks_of_mem hl).symm
  have hQ := fun (b : (ι → ZMod n) × κ) (y : (ι → ZMod n) × κ) (hy : y.1 ∈ S) ↦
    layerCellSumMatrix_apply_congr hgeom ho hSiff htouch b hy
  have hv0 : ∀ p : (ι → ZMod n) × κ, p.1 ∉ S →
      Function.extend (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → _) v 0 p = 0 :=
    fun p hp ↦ by
      rw [Function.extend_apply' _ _ _ fun ⟨q, hq⟩ ↦ hp (by
        have := q.2
        rw [hq] at this
        exact this)]
      rfl
  rw [torusDiffMatrix_mulVec_congr htouch hv0]
  rw [averageOn_congr hQ] at hv
  rw [laplacianOn_congr htouch] at hN
  exact h n k Ω hgeom hsep₁ S hSc hS₁ o ho ho' (touchLinks S U)
    (norm_plaquetteHolonomy_touchLinks_sub_one_le hgeom hSiff hε₀ hU) α hα hαα
    (fun x hx ↦ exists_gauge_touchLinks hgeom hR hϱ₀ hsep hS hx (hloc x hx)) v hv N hN x


variable (ι κ) in
/-- **The Laplacian is inverted on `N(Q′)` uniformly at the flat background** (CMP 99 (1985) 75,
Theorem 2 at `U₀ = 1`, linear part; L2 slice (a) at `U = 1`): the hypotheses of
`exists_norm_le_of_averageOn_mulVec_eq_zero_of_global` hold at `U = 1` (`ε₀ = 0`, `α = 0`, the
gauge `g = 1`), so only the geometry is assumed. -/
theorem exists_norm_le_of_averageOn_mulVec_eq_zero_one [Nonempty ι] [Nonempty κ] {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧
      ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)), IsMultiscaleGeometry L k Ω →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₀ * (L : ℝ) ^ j <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ S : Finset (ι → ZMod n), (∀ x, layerCorner L k Ω x ∈ S → x ∈ S) →
      (∀ x ∉ S, ∀ y ∈ Ω 1, ϱ₀ <
        (addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ v : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ,
      averageOn S L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ v = 0 → ∀ N : ℝ,
      (∀ y, layerScale L k Ω y ^ 2 *
        ‖euclideanField (Function.extend Subtype.val (laplacianOn S 1 *ᵥ v) 0) y‖ ≤ N) →
      ∀ x : ι → ZMod n,
      ‖euclideanField (Function.extend Subtype.val v 0) x‖ ≤ B * N ∧
      ∀ μ : ι, layerScale L k Ω x *
        ‖euclideanField (torusDiffMatrix 1 *ᵥ Function.extend Subtype.val v 0) (x, μ)‖ ≤
          B * N := by
  have hd : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  obtain ⟨B, ϱ₀, α₀, hB, hα₀, h⟩ := exists_norm_le_of_averageOn_mulVec_eq_zero_of_global ι κ hL
    ha le_rfl (by rw [zero_pow two_ne_zero, mul_zero]; exact lt_min (by positivity) ha)
  refine ⟨B, ϱ₀, hB, fun n _ k Ω hgeom hsep S hSc hS o ho ho' v hv N hN x ↦
    h n k Ω hgeom hsep S hSc hS o ho ho' 1 (fun c _ p _ ↦ ?_) 0 le_rfl hα₀.le
      (fun x _ ↦ ⟨1, fun l _ ↦ ?_, fun z _ ↦ ?_⟩) v hv N hN x⟩
  · simp [plaquetteHolonomy, squareHolonomy]
  · simp
  · simp [linkDivergence_apply]

end Minimizer

end LatticeGauge.Multiscale
