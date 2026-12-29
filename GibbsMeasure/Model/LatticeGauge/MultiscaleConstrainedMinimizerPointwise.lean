/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwiseGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColourFree
public import GibbsMeasure.Model.LatticeGauge.MultiscaleConstrainedGreenDecay
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormHolder

/-!
# Pointwise density endpoints of `G Q*` and of `H` (rs17 §27.3)

At the trivial gauge field on the torus `(ℤ/n)^ι` with a multiscale geometry, `G = T⁻¹` is the
Green operator of the flat `1`-form operator `T` (`multiscaleOneFormOperator`) and `Q` the line
sums on the bonds of the levels (`levelLineSumMatrix`).

**Normalisation.** The carrier's `Q` is the line **sum**; rs17 §27.3 uses the coarse
**mean-volume** convention: Bałaban's line average `Q_mean = m^{-d-1} Q` (CMP 99 (3.15),
`m_c = L^{j(c)}`) and the adjoint `Q† = Q_meanᴴ m^d` in the coarse volume weights `m_c^d`. The
density kernel of `G Q†` with respect to those weights is the matrix `G Q_meanᴴ`, and rs17's
`Q† e_c` (magnitude at most one) is `m_c^d` times the column `c` of `Q_meanᴴ`. Both are stated
here at the carrier object `Q_mean = diag(m^{-d-1}) Q`, no second line-average object.

* `norm_euclideanField_conjTranspose_levelLineSumMatrix_mulVec_le`: a column of `Qᴴ` has colour
  vectors of norm at most `m_c` (each link is read at most `m_c` times by the lines of `c`), for
  every unitary field; `norm_euclideanField_conjTranspose_lineMean_mulVec_le` (the conversion,
  rs17: "`Q* e_c` has magnitude at most one"): a column of `Q_meanᴴ` has norm at most `m_c^{-d}`.
* `layerDist_anchor_layerCorner_le`: every cell read by `c` is within `2 d L ≤ R_Q` of its
  anchor `r(c)` (rs17 (25.8)).
* `norm_le_sum_of_cells`: an additive read-out of a field on the cells of `Z` is at most the sum
  of its bounds on the single cells.
* `norm_euclideanField_mul_lineMean_mulVec_le_of_cells` (reduction of rs17 (27.12) to (27.9)):
  per-cell value and first-difference endpoints of `G` give the density endpoints of `G Q_meanᴴ`
  with `A_p = 2 L^d e^{δ R_Q} C_p`, `R_Q = 4 d L + 4`;
  `norm_euclideanField_mulVec_mul_lineMean_mulVec_le_of_cells`: the same for a matrix read-out
  `K (G f)` without scale (for `K = Δ₁`: (27.10) transported to `G Q_meanᴴ`).
* `norm_euclideanField_mul_lineMean_mulVec_sub_sub_le_of_cells` (reduction of rs17 (27.12) at
  `p = 1 + α` to (27.9) and (27.10), `6 d L ≤ ϱ`): (27.11) on each cell
  (`norm_sub_sub_le_of_layerCorner_eq`) gives the Hölder density endpoint of `G Q_meanᴴ` with
  `A_{1+α} = 2 L^d e^{δ R_Q} C_α` and the weight `ℓ(x)^{1-α} |x - x'|^α`.
* `constrainedMinimizer_mul_diagonal_eq` (rs17 (7.12), the formula): the density kernel `H m` of
  the constrained minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹` is `(G Q_meanᴴ) m^d (m (Q G Qᴴ)⁻¹ m)`.
* `norm_le_of_density_mulVec_inv_lineCovariance` (reduction of rs17 (27.13) to (27.12) and
  (25.21), the convolution (7.12)): density endpoints `A` of `G Q_meanᴴ` at rate `δ` and ratio-form
  blocks `B` of `m Ĉ⁻¹ m` at rate `ρ` give `A B L² (2 d κ_{r/2})` at rate `r/4`, `r = min δ ρ`.
* `norm_le_of_constrainedMinimizer_mul_mulVec_of_bounds` (reduction of an additive read-out `Φ` of
  `H m` to that of `G Q_meanᴴ` and (25.21), weight `w`, point `y`): `A B L² (2 d κ_{r/2}) w ℓ(y)⁻²`.
* `norm_euclideanField_constrainedMinimizer_mul_mulVec_sub_sub_le_of_bounds` (reduction of rs17
  (27.13) at `p = 1 + α` to (27.12) at `p = 1 + α` and (25.21)): `A B L² (2 d κ_{r/2})
  ℓ(x)^{-(1+α)} |x - x'|^α`.
* `norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_bounds` (reduction of rs17 (27.13) to
  (27.12) and (25.21) at the carrier objects `Q`, `Q_mean`, any `G`): the density kernel `H m` has
  value `C_{H,0} m_c^{-d}` and first difference `C_{H,1} ℓ(x)⁻¹ m_c^{-d}` (times
  `e^{-(r/4) D(y, r(c))} ‖g‖`), `C_{H,p} = A_p B L² (2 d κ_{r/2})`;
  `norm_euclideanField_mulVec_constrainedMinimizer_mul_mulVec_le_of_bounds`: a matrix read-out
  `K (H m)` from `A` for `K (G Q_meanᴴ)`, with `ℓ(x)⁻²` (for `K = Δ₁`: the `ΔH` entry of CMP 102b
  (161) in density form).
* `exists_norm_euclideanField_constrainedMinimizer_mul_mulVec_le` (rs17 (27.13), `p = 0, 1, 1 + α`,
  every `L ≥ 2`, uniformly in the volume, the depth and the domains): the above at `G = T⁻¹`,
  `A_p` of (27.12), `B_C = 2 C_J L^{|1-d/2|}` and the rate `t_C/2` of (25.21),
  `δ_H = min(μ/8, t_C/2)/4`, one merged witness set; with it the Laplacian endpoint
  `‖Δ₁ H m g‖ ≤ C_{H,Δ} ℓ(x)⁻² m_c^{-d} …`
  (`C_{H,Δ} = A_Δ B_C L² (2 d κ)`, `A_Δ = 2 L^d e^{δ_G R_Q} F₀`, `F₀` of (27.10)) and the curl
  endpoint `‖½ C* C H m g‖ ≤ C_{H,∂} ℓ(x)⁻² m_c^{-d} …` (`C_{H,∂} = 2 L^d e^{δ_G R_Q} (B_C + a) L²
  (2 d κ)`); the constants do not depend on the colour type.
* `norm_le_sum_mul_of_rows_diagonal_mulVec`, `mulVec_eq_mul_diagonal_mulVec_diagonal`: density
  bounds on single coarse bonds sum to bounds on every coarse field; `A B = (A m)(m⁻¹ B)`.
* `half_curl_submatrix_mul_constrainedMinimizer_eq` (CMP 102b (87), (137) at `U = 1`, by
  `Matrix.mul_constrainedMinimizer_inv_eq_of_eq_add` with the matrix weight `W`):
  `½ C* C H = Q* (Ĉ⁻¹ - W)`, the Landau part vanishing on `H` by rs17 (7.7);
  `norm_euclideanField_lineMean_conjTranspose_mul_mulVec_le` (density read-out of
  `Q_mean* m^d C_d`) and
  `norm_euclideanField_half_curl_constrainedMinimizer_mul_mulVec_le_of_bounds` (reduction of the
  `∂*∂H` entry of (161) to (25.21); no bound of `d₀ R d₀*` on `G` is needed).
* `exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum` (CMP 102b (161), the `H`, `∇H`,
  `∂*∂H`, `ΔH` entries, uniform, the witnesses of (27.13)): `‖(𝒟 H B)(x, ν')‖ ≤
  ∑_c C m_c^{-d-1} e^{-δ_H D} ‖B(c)‖`, i.e. (161)'s `(L^{j(c)})^{-1} |B'(c)|` for Bałaban's phase
  `B' = m^{-d} B`.

## References

* rs17 `solution-r7.md`, §27.3, (27.12), (27.13); §25.3, (25.8); §7, (7.12); §25, §27 (constants
  independent of the number of colours).
* T. Bałaban, CMP 102 (1985) 277–309 ("CMP 102b"), (3), (10), (154)–(155), (161).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

attribute [local instance] instDecidableEqLevelBondRows

/-! ### The columns of the line sums -/

section Column

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- **Cauchy–Schwarz on one coarse bond**: if `g` lives on the rows of the coarse bond `c`, then
`‖⟨w, g⟩‖ ≤ (∑_i ‖w(c, i)‖²)^{1/2} ‖g‖`. -/
theorem norm_star_dotProduct_le_of_row {R : Type*} [Fintype R] (c : R) {g : R × κ → ℂ}
    (hg : ∀ r, g r ≠ 0 → r.1 = c) (w : R × κ → ℂ) :
    ‖star w ⬝ᵥ g‖ ≤ √(∑ i, ‖w (c, i)‖ ^ 2) * √(∑ r, ‖g r‖ ^ 2) := by
  classical
  set w' : R × κ → ℂ := fun r ↦ if r.1 = c then w r else 0 with hw'
  have he : star w ⬝ᵥ g = star w' ⬝ᵥ g := by
    refine sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r.1 = c
    · simp [hw', hr]
    · have : g r = 0 := by by_contra h; exact hr (hg r h)
      simp [this]
  have hw2 : ∑ r, ‖w' r‖ ^ 2 = ∑ i, ‖w (c, i)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_eq_single c fun b _ hb ↦ by simp [hw', hb]
      fun h ↦ absurd (mem_univ c) h]
    simp [hw']
  rw [he, ← hw2]
  calc ‖star w' ⬝ᵥ g‖ ≤ ∑ r, ‖w' r‖ * ‖g r‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun r _ ↦ ?_))
        rw [Pi.star_apply, norm_mul, norm_star]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- **A column of the line sums** (rs17 §27.3: a link is read at most `m_c` times by the lines of
the coarse bond `c`): if `g` lives on the rows of `c`, the colour vectors of `Qᴴ g` have norm at
most `m_c ‖g‖`, `m_c = L^{j(c)}`, for every unitary field. -/
theorem norm_euclideanField_conjTranspose_levelLineSumMatrix_mulVec_le (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (c : LevelBond S L k Ω)
    {g : LevelBond S L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) (p : (ι → ZMod n) × ι) :
    ‖euclideanField ((levelLineSumMatrix S o L k Ω U)ᴴ *ᵥ g) p‖ ≤
      (L : ℝ) ^ (c.1.1.1 : ℕ) * √(∑ r, ‖g r‖ ^ 2) := by
  set Q := levelLineSumMatrix S o L k Ω U
  set w := Qᴴ *ᵥ g with hw
  set v : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ if b.1 = p then w b else 0 with hv
  have hve : euclideanField v p = euclideanField w p := by
    ext i
    simp [hv, euclideanField]
  have hvs : ∀ b, v b ≠ 0 → b.1 = p := fun b hb ↦ by
    by_contra h
    simp [hv, h] at hb
  -- `‖w(p)‖² = ⟨v, Qᴴ g⟩ = ⟨Q v, g⟩`
  have hdot : star (Q *ᵥ v) ⬝ᵥ g = ((‖euclideanField w p‖ ^ 2 : ℝ) : ℂ) := by
    rw [star_mulVec, ← dotProduct_mulVec, EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
    simp only [dotProduct, hv, ← hw, Pi.star_apply, apply_ite star, star_zero, ite_mul,
      zero_mul]
    rw [Fintype.sum_prod_type, sum_eq_single p fun b _ hb ↦ by simp [hb]
      fun h ↦ absurd (mem_univ p) h]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [ite_true, euclideanField, PiLp.toLp_apply]
    rw [RCLike.star_def, RCLike.conj_mul]
    push_cast
    rfl
  have hQv : ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2 =
      ‖levelLineSum o L c.1.1.1 U v c.1.1.2 c.1.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Q, levelLineSumMatrix_mulVec]
  have hline := norm_levelLineSum_le_of_bond o L c.1.1.1 U hvs c.1.1.2 c.1.2
  rw [hve] at hline
  have hcs := norm_star_dotProduct_le_of_row c hg (Q *ᵥ v)
  rw [hdot, hQv, Real.sqrt_sq (norm_nonneg _), Complex.norm_real,
    Real.norm_of_nonneg (sq_nonneg _)] at hcs
  set E := ‖euclideanField w p‖
  set G := √(∑ r, ‖g r‖ ^ 2)
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hE0 : 0 ≤ E := norm_nonneg _
  have h2 : E ^ 2 ≤ E * ((L : ℝ) ^ (c.1.1.1 : ℕ) * G) := by
    nlinarith only [hcs, hline, hG0]
  rcases hE0.lt_or_eq with hE | hE
  · nlinarith only [h2, hE]
  · rw [← hE]
    positivity

/-- **The mean-volume line average** `Q_mean = diag(m^{-d-1}) Q` (rs17 §27.3, Bałaban's
`Q_j(U)` of CMP 99 (3.15)) has adjoint `Q_meanᴴ = Qᴴ diag(m^{-d-1})`. -/
theorem conjTranspose_lineMean_eq
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) :
    (diagonal (fun r : LevelBond S L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) * Q)ᴴ =
      Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) := by
  rw [conjTranspose_mul, diagonal_conjTranspose]
  congr 2
  funext r
  simp

/-- **The conversion of rs17 §27.3** ("`Q* e_c` has magnitude at most one" in the coarse
mean-volume convention): a column of `Q_meanᴴ`, `Q_mean = diag(m^{-d-1}) Q`, has colour vectors
of norm at most `m_c^{-d}` times the norm of the coarse colour vector, for every unitary field;
equivalently `Q† e_c = m_c^d Q_meanᴴ e_c` has magnitude at most one. -/
theorem norm_euclideanField_conjTranspose_lineMean_mulVec_le (hL : 0 < L)
    (o : List ι) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (c : LevelBond S L k Ω)
    {g : LevelBond S L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) (p : (ι → ZMod n) × ι) :
    ‖euclideanField ((diagonal (fun r : LevelBond S L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix S o L k Ω U)ᴴ *ᵥ g) p‖ ≤
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2) := by
  set m : ℝ := (L : ℝ) ^ (c.1.1.1 : ℕ)
  have hm : 0 < m := pow_pos (by exact_mod_cast hL) _
  have hdg : diagonal (fun r : LevelBond S L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *ᵥ g =
      (((m ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) • g := by
    funext r
    rw [mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hr : g r = 0
    · simp [hr]
    · rw [hg r hr]
  rw [conjTranspose_lineMean_eq, ← mulVec_mulVec, hdg, mulVec_smul]
  have hsm : euclideanField ((((m ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) •
      ((levelLineSumMatrix S o L k Ω U)ᴴ *ᵥ g)) p =
      (((m ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ) •
        euclideanField ((levelLineSumMatrix S o L k Ω U)ᴴ *ᵥ g) p := by
    ext i
    simp [euclideanField]
  rw [hsm, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left
    (norm_euclideanField_conjTranspose_levelLineSumMatrix_mulVec_le o U c hg p)
    (by positivity)).trans (le_of_eq ?_)
  field_simp
  ring

/-- **The cells read by a coarse bond are near its anchor** (rs17 (25.8)): under the separation
`4 d L ≤ ϱ`, the corner of every site of the two blocks of a bond `c` of the levels is within
layer distance `2 d L` of the anchor `r(c)` of `c` (its end block of the level of `c`). -/
theorem layerDist_anchor_layerCorner_le (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond S L k Ω) {w : ι → ZMod n}
    (hw : blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) :
    layerDist 𝕋 (L : ℝ) k Ω (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
      (layerCorner L k Ω w) ≤ 2 * Fintype.card ι * L := by
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.1.1.2
  have hlw := (layer_mem_of_isLevelBond hgeom hϱ hsep hjk c.2 hw).2
  have hz : blockCorner L c.1.1.1 (layerCorner L k Ω w) = c.1.1.2 ∨
      blockCorner L c.1.1.1 (layerCorner L k Ω w) =
        c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
    rwa [blockCorner_layerCorner_of_layer_le hgeom.one_le hlw]
  exact (sub_one_le_layer_and_layerDist_anchor_le hgeom hϱ hsep hjk c.2 hz).2

end Column

/-! ### Read-outs summed over the cells -/

section Cells

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

omit [DecidableEq κ] in
/-- **An additive read-out summed over the cells**: if `Φ` is additive and at most `B z` on the
fields living on the cell of the corner `z` with colour vectors of norm at most `M`, then on a
field living on the cells of `Z` with colour vectors of norm at most `M` it is at most
`∑_{z ∈ Z} B z`. -/
theorem norm_le_sum_of_cells {V : Type*} [SeminormedAddCommGroup V]
    (Φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) → V) (hΦ : ∀ f f', Φ (f + f') = Φ f + Φ f')
    (Z : Finset (ι → ZMod n)) {M : ℝ} (B : (ι → ZMod n) → ℝ)
    (hB : ∀ z ∈ Z, ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = z) →
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) → ‖Φ f‖ ≤ B z)
    {f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ}
    (hf : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 ∈ Z)
    (hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) :
    ‖Φ f‖ ≤ ∑ z ∈ Z, B z := by
  set F : (ι → ZMod n) → BondOn (univ : Finset (ι → ZMod n)) κ → ℂ :=
    fun z i ↦ if layerCorner L k Ω i.1.1.1 = z then f i else 0 with hF
  have hdec : f = ∑ z ∈ Z, F z := by
    funext i
    rw [Finset.sum_apply]
    simp only [hF]
    rw [sum_ite_eq]
    by_cases h : f i = 0
    · simp [h]
    · simp [hf i h]
  have hφ : ∀ g, AddMonoidHom.mk' Φ hΦ g = Φ g := fun _ ↦ rfl
  rw [hdec, ← hφ, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z hz ↦ ?_)
  rw [hφ]
  refine hB z hz (F z) (fun i hi ↦ ?_) fun p ↦ ?_
  · by_contra h
    simp [hF, h] at hi
  · by_cases h : layerCorner L k Ω p.1 = z
    · have he : euclideanField (fun b ↦ F z ⟨b, Or.inl (mem_univ _)⟩) p =
          euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p := by
        ext i
        simp [euclideanField, hF, h]
      rw [he]
      exact hM p
    · have he : euclideanField (fun b ↦ F z ⟨b, Or.inl (mem_univ _)⟩) p = 0 := by
        ext i
        simp [euclideanField, hF, h]
      rw [he, norm_zero]
      exact (norm_nonneg _).trans (hM p)

end Cells

/-! ### The density endpoints of `G Q*` at one geometry -/

section Geometry

variable {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **A read-out of a column of `Q_meanᴴ` summed over the cells read by the coarse bond**
(the counting of rs17 §27.3): under the separation `4 d L ≤ ϱ`, if the additive read-out `Φ` is at
most `C s e^{-δ D(y, z)} M` on every field living on the cell of a corner `z` with colour vectors
of norm at most `M = m_c^{-d} ‖g‖`, then on the column `Q_meanᴴ g` of a coarse colour vector `g`
at the coarse bond `c` it is at most `2 L^d e^{δ R_Q} C s m_c^{-d} e^{-δ D(y, r(c))} ‖g‖`,
`R_Q = 4 d L + 4`, `r(c)` the anchor of `c`. -/
theorem norm_le_of_conjTranspose_lineMean_mulVec (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {V : Type*} [SeminormedAddCommGroup V]
    (Φ : (BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) → V) (hΦ : ∀ f f', Φ (f + f') = Φ f + Φ f')
    {C δ s : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (y : ι → ZMod n)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (hB : ∀ z, layerCorner L k Ω z = z → ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = z) →
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) →
      ‖Φ f‖ ≤ C * s * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y z)) *
        ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2))) :
    ‖Φ (((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U).submatrix id Subtype.val)ᴴ *ᵥ g)‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * C * s *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hanc : ∀ w, (blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
      c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) →
      layerDist 𝕋 (L : ℝ) k Ω (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
        (layerCorner L k Ω w) ≤ 2 * Fintype.card ι * L :=
    fun w hw ↦ layerDist_anchor_layerCorner_le hgeom hϱL hsep c hw
  generalize (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) = anc at hanc ⊢
  set Qm := diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω U with hQm
  set f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ := (Qm.submatrix id Subtype.val)ᴴ *ᵥ g
    with hfdef
  set M := (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2) with hMdef
  have hM0 : 0 ≤ M := by positivity
  -- the colour vectors of the column
  have hM : ∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M := fun p ↦
    norm_euclideanField_conjTranspose_lineMean_mulVec_le hL o U c hg p
  -- the read cells
  set Z := (univ.filter fun w ↦ blockCorner L c.1.1.1 w = c.1.1.2 ∨ blockCorner L c.1.1.1 w =
    c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)).image (layerCorner L k Ω)
    with hZ
  have hfZ : ∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 ∈ Z := by
    intro i hi
    have hi' : ∑ r, star (Qm r i.1) * g r ≠ 0 := by
      simpa only [hfdef, mulVec, dotProduct, conjTranspose_apply, submatrix_apply, id] using hi
    obtain ⟨r, -, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi'
    have hgr : g r ≠ 0 := right_ne_zero_of_mul hr
    have hQr : levelLineSumMatrix univ o L k Ω U r i.1 ≠ 0 := by
      intro h0
      apply hr
      simp [hQm, h0]
    have hrc := hg r hgr
    by_contra hz
    refine hQr (levelLineSumMatrix_apply_eq_zero o hgeom U r i.1 fun h ↦ hz ?_)
    have hw := h.2
    rw [hrc] at hw
    exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hw⟩)
  have hcard : (Z.card : ℝ) ≤ 2 * (L : ℝ) ^ Fintype.card ι := by
    exact_mod_cast card_image_layerCorner_patch_le hgeom hϱL hsep (Nat.le_of_lt_succ c.1.1.1.2) c.2
  have hcorner : ∀ z ∈ Z, layerCorner L k Ω z = z ∧
      Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y z)) ≤
        Real.exp (δ * (4 * Fintype.card ι * L + 4)) *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y anc)) := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hz
    refine ⟨layerCorner_layerCorner hL hgeom.nested hgeom.block w, ?_⟩
    have h1 := hanc w (mem_filter.1 hw).2
    have h2 := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (layerCorner L k Ω w) anc
    have h3 := layerDist_comm (G := 𝕋) (k := k) (Ω := Ω) hL0 (layerCorner L k Ω w) anc
    have hd : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
    have h4 : δ * layerDist 𝕋 (L : ℝ) k Ω y anc ≤
        δ * layerDist 𝕋 (L : ℝ) k Ω y (layerCorner L k Ω w) +
          δ * (4 * Fintype.card ι * L + 4) := by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith only [h1, h2, h3, hd]) hδ
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith only [h4])
  refine (norm_le_sum_of_cells Φ hΦ Z _ (fun z hz f' hf' hM' ↦ hB z (hcorner z hz).1 f' hf' hM')
    hfZ hM).trans ?_
  have hE := Real.exp_pos (δ * (4 * Fintype.card ι * L + 4))
  have he := Real.exp_pos (-(δ * layerDist 𝕋 (L : ℝ) k Ω y anc))
  calc ∑ z ∈ Z, C * s * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y z)) * M
      ≤ ∑ _z ∈ Z, C * s * (Real.exp (δ * (4 * Fintype.card ι * L + 4)) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y anc))) * M :=
        sum_le_sum fun z hz ↦ mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcorner z hz).2 (mul_nonneg hC hs)) hM0
    _ = (Z.card : ℝ) * (C * s * (Real.exp (δ * (4 * Fintype.card ι * L + 4)) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y anc))) * M) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 * (L : ℝ) ^ Fintype.card ι * (C * s * (Real.exp (δ * (4 * Fintype.card ι * L + 4)) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y anc))) * M) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by rw [hMdef]; ring

/-- **Reduction of rs17 (27.12) to the value and first-difference endpoints (27.9) of `G`**, at one
geometry and every unitary field: under the separation `4 d L ≤ ϱ`, if `G` maps every field `f`
living on the cell of a corner `c'` with colour vectors of norm at most `M` to a field with
`‖(G f)(x, ν')‖ ≤ C ℓ(x)² e^{-δ D(y, c')} M` and first differences at most
`C ℓ(x) e^{-δ D(y, c')} M` (`y` the corner of `x`), then the density kernel `G Q_meanᴴ` of
`G Q†` (`Q_mean = diag(m^{-d-1}) Q`, rs17's coarse mean-volume convention) on a coarse colour
vector `g` at the coarse bond `c` obeys
`‖(G Q_meanᴴ g)(x, ν')‖ ≤ A₀ ℓ(x)² m_c^{-d} e^{-δ D(y, r(c))} ‖g‖` and the same with `ℓ(x)` for the
first differences, `A_p = 2 L^d e^{δ R_Q} C`, `R_Q = 4 d L + 4`, `r(c)` the anchor of `c`: the
column `Q_meanᴴ g` has colour vectors of norm at most `m_c^{-d} ‖g‖`
(`norm_euclideanField_conjTranspose_lineMean_mulVec_le`) and lives on the at most `2 L^d` cells
read by `c` (`card_image_layerCorner_patch_le`), all within `2 d L` of `r(c)`
(`layerDist_anchor_layerCorner_le`). -/
theorem norm_euclideanField_mul_lineMean_mulVec_le_of_cells (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    {C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν' : ι),
        ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
          C * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
        ∀ μ' : ι, ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
          C * layerScale L k Ω x *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * C *
        layerScale L k Ω x ^ 2 * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    ∀ μ' : ι, ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * C *
        layerScale L k Ω x * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hsplit : ∀ (u v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (p : (ι → ZMod n) × ι),
      euclideanField (fun b ↦ (u + v) ⟨b, Or.inl (mem_univ _)⟩) p =
        euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) p +
          euclideanField (fun b ↦ v ⟨b, Or.inl (mem_univ _)⟩) p := fun _ _ _ ↦ rfl
  simp only [← mulVec_mulVec]
  have h0 := norm_le_of_conjTranspose_lineMean_mulVec o hgeom hϱL hsep U
    (fun f ↦ euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
    (fun f₁ f₂ ↦ by simp only [mulVec_add, hsplit]) hC hδ (sq_nonneg (layerScale L k Ω x))
    (layerCorner L k Ω x) c hg fun z hz f hf hM ↦ (hG z hz f hf _ hM x ν').1
  refine ⟨h0, fun μ' ↦ ?_⟩
  have h1 := norm_le_of_conjTranspose_lineMean_mulVec o hgeom hϱL hsep U
    (fun f ↦ euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
    (fun f₁ f₂ ↦ by simp only [mulVec_add, hsplit]; exact add_sub_add_comm _ _ _ _) hC hδ
    (layerScale_pos hL x).le (layerCorner L k Ω x) c hg
    fun z hz f hf hM ↦ (hG z hz f hf _ hM x ν').2 μ'
  exact h1

/-- **Reduction of a matrix read-out of `G Q*` to its per-cell bound** (rs17 (27.10) transported
to the density kernel, one geometry): under the separation `4 d L ≤ ϱ`, if for a matrix `K` on the
bond fields (in rs17 the Laplacian `Δ₁ = ½ C* C + D D*`) the field `K (G f)` obeys
`‖(K G f)(x, ν')‖ ≤ C e^{-δ D(y, c')} M` for every `f` living on the cell of a corner `c'` with
colour vectors of norm at most `M` (`y` the corner of `x`), then on a coarse colour vector `g` at
the coarse bond `c`, `‖(K G Q_meanᴴ g)(x, ν')‖ ≤ 2 L^d e^{δ R_Q} C m_c^{-d} e^{-δ D(y, r(c))} ‖g‖`,
`R_Q = 4 d L + 4`, `r(c)` the anchor of `c` (`norm_le_of_conjTranspose_lineMean_mulVec`). -/
theorem norm_euclideanField_mulVec_mul_lineMean_mulVec_le_of_cells (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    (K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) {C δ : ℝ} (hC : 0 ≤ C)
    (hδ : 0 ≤ δ) (x : ι → ZMod n) (ν' : ι)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) →
        ‖euclideanField (K *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
          C * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖euclideanField (K *ᵥ fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * C *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hΦ : ∀ f₁ f₂ : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      euclideanField (K *ᵥ fun b ↦ (G *ᵥ (f₁ + f₂)) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') =
        euclideanField (K *ᵥ fun b ↦ (G *ᵥ f₁) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') +
          euclideanField (K *ᵥ fun b ↦ (G *ᵥ f₂) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') := by
    intro f₁ f₂
    have he : (fun b ↦ (G *ᵥ (f₁ + f₂)) ⟨b, Or.inl (mem_univ _)⟩) =
        (fun b ↦ (G *ᵥ f₁) ⟨b, Or.inl (mem_univ _)⟩) +
          fun b ↦ (G *ᵥ f₂) ⟨b, Or.inl (mem_univ _)⟩ := by
      funext b
      simp [mulVec_add]
    rw [he, mulVec_add]
    rfl
  rw [← mulVec_mulVec]
  refine (norm_le_of_conjTranspose_lineMean_mulVec o hgeom hϱL hsep U
    (fun f ↦ euclideanField (K *ᵥ fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')) hΦ hC hδ
    zero_le_one (layerCorner L k Ω x) c hg fun z hz f hf hM ↦
      (hG z hz f hf _ hM).trans_eq (by ring)).trans_eq (by ring)

/-- **Reduction of rs17 (27.12) at `p = 1 + α` to (27.9) and (27.10)** (one geometry, `U = 1`):
under the separation `6 d L ≤ ϱ`, if `G` maps every field `f` living on the cell of a corner `c'`
with colour vectors of norm at most `M` to a field with value, first-difference and Laplacian
endpoints `C ℓ(x)² e^{-δ D(y, c')} M`, `C ℓ(x) e^{-δ D(y, c')} M` and `F e^{-δ D(y, c')} M`
((27.9), (27.10); `y` the corner of `x`, `Δ₁ = ½ C* C + D D*`), then for `0 ≤ α < 1`, two sites
`x, x'` of one cell and a coarse colour vector `g` at the coarse bond `c`,
`‖∇_{μ'} (G Q_meanᴴ g)(x', ν') - ∇_{μ'} (G Q_meanᴴ g)(x, ν')‖ ≤ 2 L^d e^{δ R_Q} C_α ℓ(x)^{1-α}
|x - x'|^α m_c^{-d} e^{-δ D(y, r(c))} ‖g‖`, `C_α = 32 e^{δ (R_* + 2 d)} / (1 - α)
((1 + 6 d) C L² + 4 d C L + F)` the constant of (27.11): (27.11) on each cell
(`norm_sub_sub_le_of_layerCorner_eq`, `euclideanField_half_curl_add_diff_one_mulVec`) summed over
the cells read by `c` (`norm_le_of_conjTranspose_lineMean_mulVec`). -/
theorem norm_euclideanField_mul_lineMean_mulVec_sub_sub_le_of_cells [Nonempty ι] (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱL : 6 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ) ℂ)
    {C F δ α : ℝ} (hC : 0 ≤ C) (hF : 0 ≤ F) (hδ : 0 ≤ δ) (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hG : ∀ c', layerCorner L k Ω c' = c' → ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = c') → ∀ M : ℝ,
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤ M) →
      ∀ (x : ι → ZMod n) (ν' : ι),
        ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
          C * layerScale L k Ω x ^ 2 *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M ∧
        (∀ μ' : ι, ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩)
            (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
          C * layerScale L k Ω x *
            Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M) ∧
        ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
            (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
              unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
            covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
          torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) *
            (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ) *ᵥ
          fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
          F * Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c')) * M)
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    {x x' : ι → ZMod n} (hx : layerCorner L k Ω x' = layerCorner L k Ω x) (μ' ν' : ι) :
    ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x' + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x', ν') -
      (euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) *
        (32 * Real.exp (δ * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
          ((1 + 6 * Fintype.card ι) * C * L ^ 2 + 4 * Fintype.card ι * C * L + F)) *
        (layerScale L k Ω x ^ (1 - α) * ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hα : 0 < 1 - α := sub_pos.2 hα1
  have hL0 : (0 : ℝ) ≤ Fintype.card ι * L := by positivity
  have hℓ := layerScale_pos hgeom.one_le (k := k) (Ω := Ω) x
  have hsplit : ∀ (u v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ) (p : (ι → ZMod n) × ι),
      euclideanField (fun b ↦ (u + v) ⟨b, Or.inl (mem_univ _)⟩) p =
        euclideanField (fun b ↦ u ⟨b, Or.inl (mem_univ _)⟩) p +
          euclideanField (fun b ↦ v ⟨b, Or.inl (mem_univ _)⟩) p := fun _ _ _ ↦ rfl
  have hϱ4 : 4 * Fintype.card ι * L ≤ ϱ := le_trans (by gcongr; norm_num) hϱL
  have hCα : 0 ≤ 32 * Real.exp (δ * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
      ((1 + 6 * Fintype.card ι) * C * L ^ 2 + 4 * Fintype.card ι * C * L + F) := by positivity
  have hs : 0 ≤ layerScale L k Ω x ^ (1 - α) *
      ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α := by positivity
  have key : ∀ z, layerCorner L k Ω z = z → ∀ f : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (∀ i, f i ≠ 0 → layerCorner L k Ω i.1.1.1 = z) →
      (∀ p, ‖euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) p‖ ≤
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) →
      ‖euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x' + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x', ν') -
        (euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))‖ ≤
        32 * Real.exp (δ * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
          ((1 + 6 * Fintype.card ι) * C * L ^ 2 + 4 * Fintype.card ι * C * L + F) *
        (layerScale L k Ω x ^ (1 - α) * ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α) *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
        ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * √(∑ r, ‖g r‖ ^ 2)) := by
    intro z hz f hf hM
    have h := norm_sub_sub_le_of_layerCorner_eq hgeom hsep hϱL hδ hα0 hα1 z
      (fun w ↦ euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (w, ν'))
      (fun w ↦ (hG z hz f hf _ hM w ν').1) (fun w μ'' ↦ (hG z hz f hf _ hM w ν').2.1 μ'')
      (fun w ↦ by
        have h := (hG z hz f hf _ hM w ν').2.2
        rwa [euclideanField_half_curl_add_diff_one_mulVec] at h) hx μ'
    rw [mul_assoc _ (layerScale L k Ω x ^ (1 - α))] at h
    exact h
  have h := norm_le_of_conjTranspose_lineMean_mulVec o hgeom hϱ4 hsep 1
    (fun f ↦ euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x' + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x', ν') -
      (euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ (G *ᵥ f) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')))
    (fun f₁ f₂ ↦ by
      simp only [mulVec_add, hsplit]
      rw [add_sub_add_comm, add_sub_add_comm]
      exact add_sub_add_comm _ _ _ _) hCα hδ hs
    (layerCorner L k Ω x) c hg fun z hz f hf hM ↦ key z hz f hf hM
  simp only [← mulVec_mulVec]
  exact h

end Geometry

/-! ### From `G Q*` and `Ĉ⁻¹` to the constrained minimiser `H` (rs17 (7.12), (27.13)) -/

section Minimizer

/-- **A block row of `A g` for `g` on one block column**: if `g` lives on the block `c`, the
coordinates of `A g` in the block `u` have norm at most `|A|(u, c) ‖g‖` (the `ℓ²` block norm). -/
theorem sqrt_sum_norm_mulVec_row_sq_le {R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix (R × κ) (R × κ) ℂ) (u c : R) {g : R × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    √(∑ i, ‖(A *ᵥ g) (u, i)‖ ^ 2) ≤ blockNorm Prod.fst Prod.fst A u c * √(∑ r, ‖g r‖ ^ 2) := by
  set v : R × κ → ℂ := fun r ↦ if r.1 = u then (A *ᵥ g) r else 0 with hv
  have hvs : ∀ r, v r ≠ 0 → r.1 = u := fun r hr ↦ by
    by_contra h
    simp [hv, h] at hr
  have hv2 : ∑ r, ‖v r‖ ^ 2 = ∑ i, ‖(A *ᵥ g) (u, i)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_eq_single u fun b _ hb ↦ by simp [hv, hb]
      fun h ↦ absurd (mem_univ u) h]
    simp [hv]
  have hre : RCLike.re (star v ⬝ᵥ (A *ᵥ g)) = ∑ r, ‖v r‖ ^ 2 := by
    rw [← re_star_dotProduct_self v]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    by_cases h : r.1 = u
    · simp [hv, h]
    · simp [hv, h]
  have hbn := norm_star_dotProduct_mulVec_le_l2_blockNorm A hvs hg
  have hb0 : 0 ≤ blockNorm Prod.fst Prod.fst A u c := norm_nonneg _
  set V := √(∑ r, ‖v r‖ ^ 2)
  set F := √(∑ r, ‖g r‖ ^ 2)
  have hV0 : 0 ≤ V := Real.sqrt_nonneg _
  have hF0 : 0 ≤ F := Real.sqrt_nonneg _
  have hVsq : V ^ 2 = ∑ r, ‖v r‖ ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h1 : V ^ 2 ≤ blockNorm Prod.fst Prod.fst A u c * (V * F) := by
    rw [hVsq, ← hre]
    exact (RCLike.re_le_norm _).trans hbn
  rw [← hv2]
  change V ≤ _
  rcases hV0.lt_or_eq with hV | hV
  · nlinarith only [h1, hV]
  · rw [← hV]
    positivity

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **rs17 (7.12): `H(b, c) = ∑_u s_u^d (G Q*)(b, u) Ĉ⁻¹(u, c)`** with density kernels: for scales
`m > 0` of the coarse rows, the density kernel `H m` of the constrained minimiser
`H = G Qᴴ (Q G Qᴴ)⁻¹` of the sum-normalised `Q` is `(G Q_meanᴴ) m^d (m (Q G Qᴴ)⁻¹ m)`,
`Q_mean = m^{-d-1} Q`: the density kernel of `G Q†` times the coarse volume weights times the
density kernel of `Ĉ⁻¹` (`exists_blockNorm_scale_mul_inv_lineCovariance_mul_scale_le`). -/
theorem constrainedMinimizer_mul_diagonal_eq {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] (G : Matrix B B ℂ) (Q : Matrix R B ℂ) (m : R → ℝ) (hm : ∀ r, m r ≠ 0) (d : ℕ) :
    constrainedMinimizer G Q * diagonal (fun r ↦ (m r : ℂ)) =
      G * (diagonal (fun r ↦ (((m r ^ (d + 1))⁻¹ : ℝ) : ℂ)) * Q)ᴴ *
        diagonal (fun r ↦ ((m r ^ d : ℝ) : ℂ)) *
        (diagonal (fun r ↦ (m r : ℂ)) * (Q * G * Qᴴ)⁻¹ * diagonal (fun r ↦ (m r : ℂ))) := by
  have hD : (diagonal (fun r ↦ (((m r ^ (d + 1))⁻¹ : ℝ) : ℂ)))ᴴ *
      diagonal (fun r ↦ ((m r ^ d : ℝ) : ℂ)) * diagonal (fun r ↦ (m r : ℂ)) = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext r
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have := hm r
    field_simp
    ring
  rw [constrainedMinimizer, conjTranspose_mul]
  calc G * Qᴴ * (Q * G * Qᴴ)⁻¹ * diagonal (fun r ↦ (m r : ℂ))
      = G * Qᴴ * ((diagonal (fun r ↦ (((m r ^ (d + 1))⁻¹ : ℝ) : ℂ)))ᴴ *
        diagonal (fun r ↦ ((m r ^ d : ℝ) : ℂ)) * diagonal (fun r ↦ (m r : ℂ))) *
          (Q * G * Qᴴ)⁻¹ * diagonal (fun r ↦ (m r : ℂ)) := by rw [hD, Matrix.mul_one]
    _ = _ := by simp only [Matrix.mul_assoc]

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The rates of rs17 (7.12)**: for `D₃ ≤ D₁ + D₂`, `D₁, D₂ ≥ 0`, `r = min δ ρ > 0` and
`8 θ ≤ r`, `e^{2 θ D₁} e^{-δ D₁} e^{-ρ D₂} ≤ e^{-(r/4) D₃} e^{-(r/2) D₁}`. -/
theorem exp_mul_exp_mul_exp_neg_mul_exp_neg_le {θ δ ρ D₁ D₂ D₃ : ℝ} (hD₁ : 0 ≤ D₁)
    (hD₂ : 0 ≤ D₂) (htri : D₃ ≤ D₁ + D₂) (hr : 0 < min δ ρ) (hθ : 8 * θ ≤ min δ ρ) :
    Real.exp (θ * D₁) * Real.exp (θ * D₁) * Real.exp (-(δ * D₁)) * Real.exp (-(ρ * D₂)) ≤
      Real.exp (-(min δ ρ / 4 * D₃)) * Real.exp (-(min δ ρ / 2 * D₁)) := by
  simp only [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have a1 := mul_le_mul_of_nonneg_right (min_le_left δ ρ) hD₁
  have a2 := mul_le_mul_of_nonneg_right (min_le_right δ ρ) hD₂
  have a3 := mul_le_mul_of_nonneg_right hθ hD₁
  have a4 := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ min δ ρ / 4)
  have a5 := mul_nonneg hr.le hD₂
  nlinarith only [a1, a2, a3, a4, a5]

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The scale transfer of rs17 (7.12)**: if `0 < b ≤ L a E` with `a > 0`, then
`a⁻² ≤ L² E² b⁻²`. -/
theorem inv_sq_le_sq_mul_mul_inv_sq_of_le {a b L E : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : b ≤ L * a * E) : (a ^ 2)⁻¹ ≤ L ^ 2 * (E * E) * (b ^ 2)⁻¹ := by
  have hdiv : b ^ 2 / a ^ 2 ≤ L ^ 2 * (E * E) := by
    rw [div_le_iff₀ (by positivity)]
    calc b ^ 2 ≤ (L * a * E) ^ 2 := pow_le_pow_left₀ hb.le h 2
      _ = _ := by ring
  calc (a ^ 2)⁻¹ = b ^ 2 / a ^ 2 * (b ^ 2)⁻¹ := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hdiv (by positivity)

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **The bookkeeping of one term of rs17 (7.12)**: from
`N ≤ A w m⁻¹ e₁ (m H)`, `H ≤ b G`, `b ≤ B i_u i_c e₂`, `i_u ≤ Λ E i_ℓ` and `E e₁ e₂ ≤ e₃ e₄`
(all factors nonnegative, `m > 0`), `N ≤ A B Λ w i_ℓ i_c G (e₃ e₄)`. -/
theorem le_of_density_chain {N A w m e₁ H b G B iu ic e₂ Λ E il e₃ e₄ : ℝ} (hA : 0 ≤ A)
    (hw : 0 ≤ w) (hm : 0 < m) (he₁ : 0 ≤ e₁) (hG : 0 ≤ G) (hB : 0 ≤ B) (hic : 0 ≤ ic)
    (he₂ : 0 ≤ e₂) (hΛ : 0 ≤ Λ) (hil : 0 ≤ il) (h1 : N ≤ A * w * m⁻¹ * e₁ * (m * H))
    (h2 : H ≤ b * G) (h3 : b ≤ B * iu * ic * e₂) (h4 : iu ≤ Λ * E * il)
    (h5 : E * e₁ * e₂ ≤ e₃ * e₄) :
    N ≤ A * B * Λ * w * il * ic * G * (e₃ * e₄) := by
  have hAwe : 0 ≤ A * w * e₁ := by positivity
  calc N ≤ A * w * e₁ * H := h1.trans_eq (by field_simp)
    _ ≤ A * w * e₁ * (b * G) := mul_le_mul_of_nonneg_left h2 hAwe
    _ ≤ A * w * e₁ * (B * iu * ic * e₂ * G) := by gcongr
    _ ≤ A * w * e₁ * (B * (Λ * E * il) * ic * e₂ * G) := by gcongr
    _ = A * B * Λ * w * il * ic * G * (E * e₁ * e₂) := by ring
    _ ≤ A * B * Λ * w * il * ic * G * (e₃ * e₄) := by gcongr

/-- **The convolution of rs17 (7.12)** (the reduction of (27.13) to the density endpoints of
`G Q*` and of `Ĉ⁻¹`), at one geometry: under the separation `ϱ > 1`, `θ = log L / (ϱ - 1)`, for
labels `r` of the coarse bonds in the corners with scale `ℓ(r(u)) = m_u` and at most `2 d` bonds per
corner, if the additive read-out `Ψ` of coarse colour vectors (in rs17: `𝒟_p G Q*` read at a bond
over the corner `y`) is at most `A w m_u^{-d} e^{-δ D(y, r(u))} ‖g'‖` on every `g'` living on one
coarse bond `u`, and the colour blocks of the density kernel `Ĉ⁻¹` are at most
`B m_u⁻² m_c^{-d} e^{-ρ D(r(u), r(c))}` ((25.21) in the ratio form), then for `8 θ ≤ r = min δ ρ`
and the counting condition at `r/2`, on `m^d Ĉ⁻¹ g` (`g` on the coarse bond `c`)
`‖Ψ(m^d Ĉ⁻¹ g)‖ ≤ A B L² (2 d κ_{r/2}) w ℓ(y)⁻² m_c^{-d} e^{-(r/4) D(y, r(c))} ‖g‖`: the
squared ratio `(ℓ(y)/m_u)²` is transferred at cost `L² e^{2θ D(y, r(u))}`
(`layerScale_le_mul_exp_layerDist`) and the sum over `u` is `sum_exp_neg_layerDist_anchor_le`. -/
theorem norm_le_of_density_mulVec_inv_lineCovariance {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {V : Type*} [SeminormedAddCommGroup V]
    (Ψ : (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) → V)
    (hΨ : ∀ g₁ g₂, Ψ (g₁ + g₂) = Ψ g₁ + Ψ g₂)
    (r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (hrs : ∀ u, layerScale L k Ω (r u) = (L : ℝ) ^ (u.1.1.1 : ℕ))
    (hrc : ∀ u, layerCorner L k Ω (r u) = r u)
    (hfib : ∀ z, (univ.filter fun c ↦ r c = z).card ≤ 2 * Fintype.card ι)
    {A B δ ρ w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hw : 0 ≤ w) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1)) (y : ι → ZMod n)
    (hΨb : ∀ u (g' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r', g' r' ≠ 0 → r'.1 = u) →
      ‖Ψ g'‖ ≤ A * w * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y (r u))) * √(∑ r', ‖g' r'‖ ^ 2))
    (Cd : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hC : ∀ u c, blockNorm Prod.fst Prod.fst Cd u c ≤
      B * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω (r u) (r c))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r', g r' ≠ 0 → r'.1 = c) :
    ‖Ψ (diagonal (fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (u.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) *ᵥ (Cd *ᵥ g))‖ ≤
      A * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) * w *
        (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω y (r c))) * √(∑ r', ‖g r'‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := by linarith
  have hθ0 : 0 ≤ Real.log L / (ϱ - 1) := div_nonneg (Real.log_nonneg hL1) (by linarith)
  set rr := min δ ρ with hrr
  have hr0 : 0 < rr := lt_min hδ hρ
  set h' := diagonal (fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    ((((L : ℝ) ^ (u.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) *ᵥ (Cd *ᵥ g) with hh'
  set P : LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ :=
    fun u r' ↦ if r'.1 = u then h' r' else 0 with hP
  have hdec : h' = ∑ u, P u := by
    funext r'
    rw [Finset.sum_apply]
    simp only [hP]
    rw [sum_ite_eq]
    simp
  have hφ : ∀ g', AddMonoidHom.mk' Ψ hΨ g' = Ψ g' := fun _ ↦ rfl
  set G := √(∑ r', ‖g r'‖ ^ 2) with hG
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  set K := A * B * (L : ℝ) ^ 2 * w * (layerScale L k Ω y ^ 2)⁻¹ *
    (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ * G *
    Real.exp (-(rr / 4 * layerDist 𝕋 (L : ℝ) k Ω y (r c))) with hK
  have hK0 : 0 ≤ K := by
    have := layerScale_pos (k := k) (Ω := Ω) hL y
    positivity
  have hterm : ∀ u, ‖Ψ (P u)‖ ≤
      K * Real.exp (-(rr / 2 * layerDist 𝕋 (L : ℝ) k Ω y (r u))) := by
    intro u
    have hmu0 : 0 < (L : ℝ) ^ (u.1.1.1 : ℕ) := pow_pos (by linarith) _
    have hℓ := layerScale_pos (k := k) (Ω := Ω) hL y
    have hsupp : ∀ r', P u r' ≠ 0 → r'.1 = u := fun r' hr' ↦ by
      by_contra h
      simp [hP, h] at hr'
    have h1 := hΨb u (P u) hsupp
    have hPn : √(∑ r', ‖P u r'‖ ^ 2) =
        ((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι * √(∑ i, ‖(Cd *ᵥ g) (u, i)‖ ^ 2) := by
      rw [Fintype.sum_prod_type, sum_eq_single u (fun b _ hb ↦ by simp [hP, hb])
        fun h ↦ absurd (mem_univ u) h]
      have hi : ∀ i, ‖P u (u, i)‖ ^ 2 =
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι) ^ 2 * ‖(Cd *ᵥ g) (u, i)‖ ^ 2 := fun i ↦ by
        simp only [hP, ite_true, hh', mulVec_diagonal, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hmu0.le _)]
        ring
      rw [sum_congr rfl fun i _ ↦ hi i, ← mul_sum, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (pow_nonneg hmu0.le _)]
    have h2 := sqrt_sum_norm_mulVec_row_sq_le Cd u c hg
    have h3 := hC u c
    -- the scale transfer `(ℓ(y) / m_u)² ≤ L² e^{2 θ D(y, r(u))}`
    have hsc := layerScale_le_mul_exp_layerDist hgeom.one_le hϱ hgeom.nested hsep (r u) y
    rw [hrs u, layerDist_comm hL0 (r u) y] at hsc
    have hinv := inv_sq_le_sq_mul_mul_inv_sq_of_le hmu0 hℓ hsc
    -- the exponents
    have hD1 := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) hL0 y (r u)
    have hD2 := layerDist_nonneg (G := 𝕋) (k := k) (Ω := Ω) hL0 (r u) (r c)
    have htri := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 y (r u) (r c)
    have hexp := exp_mul_exp_mul_exp_neg_mul_exp_neg_le hD1 hD2 htri hr0 hθ
    rw [hPn] at h1
    refine (le_of_density_chain hA hw (pow_pos hmu0 _) (Real.exp_pos _).le hG0 hB
      (inv_nonneg.2 (pow_nonneg (pow_nonneg hL0 _) _)) (Real.exp_pos _).le (sq_nonneg _)
      (inv_nonneg.2 (sq_nonneg _)) h1 h2 h3 hinv hexp).trans_eq ?_
    rw [hK]
    ring
  rw [hdec, ← hφ, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun u _ ↦ hterm u).trans ?_)
  rw [← mul_sum]
  have hsum := sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep (half_pos hr0) hcond r hrc hfib y
  calc K * ∑ u, Real.exp (-(rr / 2 * layerDist 𝕋 (L : ℝ) k Ω y (r u)))
      ≤ K * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (rr / 2)) :=
        mul_le_mul_of_nonneg_left hsum hK0
    _ = _ := by rw [hK]; ring

/-- **Reduction of rs17 (27.13) to (27.12) and (25.21)** at the carrier objects, one geometry:
for any `G` on the bonds, `Q` the line sums, `Q_mean = m^{-d-1} Q` and `m_c = L^{j(c)}`, if the
density endpoints of `G Q_meanᴴ` hold with `A₀ ℓ(x)²` and `A₁ ℓ(x)` at rate `δ` ((27.12)) and the
colour blocks of `m (Q G Qᴴ)⁻¹ m` are at most `B m_c⁻² m_{c'}^{-d} e^{-ρ D(r(c), r(c'))}`
((25.21)), then under `8 θ ≤ r = min δ ρ` and the counting condition at `r/2` the density kernel
`H m` of `H = G Qᴴ (Q G Qᴴ)⁻¹` has the endpoints of (27.13) with `C_{H,p} = A_p B L² (2 d κ_{r/2})`
and `δ_H = r/4`: value `C_{H,0} m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖` and first difference
`C_{H,1} ℓ(x)⁻¹ m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖`, `y` the corner of `x`, `r(c)` the anchor. -/
theorem norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_bounds (o : List ι) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    {A₀ A₁ B δ ρ : ℝ} (hA₀ : 0 ≤ A₀) (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1))
    (hG : ∀ c (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = c) → ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        A₀ * layerScale L k Ω x ^ 2 * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2) ∧
      ∀ μ' : ι, ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        A₁ * layerScale L k Ω x * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      A₀ * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    ∀ μ' : ι, ‖euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      A₁ * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hℓ := layerScale_pos (k := k) (Ω := Ω) hL x
  have hcorner := layerScale_layerCorner hgeom x
  have hm : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) ≠ 0 := fun r ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  set M := G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ with hM
  have hsub : (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hv := constrainedMinimizer_mul_diagonal_eq G
    ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) _ hm (Fintype.card ι)
  rw [← hsub, ← hM] at hv
  rw [hv, ← mulVec_mulVec g (M * _), ← mulVec_mulVec _ M]
  have hadd : ∀ (z : ι → ZMod n) (g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      euclideanField (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') =
        euclideanField (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') +
          euclideanField (fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') :=
    fun z g₁ g₂ ↦ by rw [mulVec_add]; rfl
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  have hℓ2 : layerScale L k Ω x ^ 2 ≠ 0 := (pow_pos hℓ 2).ne'
  have hℓ1 : layerScale L k Ω x * (layerScale L k Ω x ^ 2)⁻¹ = (layerScale L k Ω x)⁻¹ := by
    have := hℓ.ne'
    field_simp
  refine ⟨(norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ euclideanField (fun b ↦ (M *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
    (hadd x) _ hrs hrc hfib hA₀ hB (sq_nonneg _) hδ hρ hθ hcond (layerCorner L k Ω x)
    (fun u g' hg' ↦ (hG u g' hg' x ν').1) _ hC c hg).trans_eq ?_, fun μ' ↦
    (norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ euclideanField (fun b ↦ (M *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ (M *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
    (fun g₁ g₂ ↦ by rw [hadd, hadd]; abel) _ hrs hrc hfib hA₁ hB hℓ.le hδ hρ hθ hcond
    (layerCorner L k Ω x) (fun u g' hg' ↦ (hG u g' hg' x ν').2 μ') _ hC c hg).trans_eq ?_⟩
  · rw [hcorner, mul_inv_cancel_right₀ hℓ2]
  · rw [hcorner, mul_assoc _ (layerScale L k Ω x), hℓ1]

/-- **Reduction of an additive read-out of `H` to that of `G Q*` and (25.21)** (rs17 (7.12), one
geometry): for any `G` on the bonds, `Q` the line sums, `Q_mean = m^{-d-1} Q`, `m_c = L^{j(c)}` and
an additive read-out `Φ` of the bond fields, if `‖Φ(G Q_meanᴴ g')‖ ≤ A w m_u^{-d} e^{-δ D(y, r(u))}
‖g'‖` for every `g'` living on one coarse bond `u` and the colour blocks of `m (Q G Qᴴ)⁻¹ m` are at
most `B m_c⁻² m_{c'}^{-d} e^{-ρ D(r(c), r(c'))}` ((25.21)), then under `8 θ ≤ r = min δ ρ` and the
counting condition at `r/2` the density kernel `H m` of `H = G Qᴴ (Q G Qᴴ)⁻¹` obeys
`‖Φ(H m g)‖ ≤ A B L² (2 d κ_{r/2}) w ℓ(y)⁻² m_c^{-d} e^{-(r/4) D(y, r(c))} ‖g‖`
(`constrainedMinimizer_mul_diagonal_eq` and `norm_le_of_density_mulVec_inv_lineCovariance`). -/
theorem norm_le_of_constrainedMinimizer_mul_mulVec_of_bounds (o : List ι) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ) {V : Type*}
    [SeminormedAddCommGroup V] (Φ : (((ι → ZMod n) × ι) × κ → ℂ) → V)
    (hΦ : ∀ v₁ v₂, Φ (v₁ + v₂) = Φ v₁ + Φ v₂) {A B δ ρ w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hw : 0 ≤ w) (hδ : 0 < δ) (hρ : 0 < ρ) (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1)) (y : ι → ZMod n)
    (hG : ∀ c (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = c) →
      ‖Φ (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩)‖ ≤
        A * w * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω y
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖Φ (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)‖ ≤
      A * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) * w *
        (layerScale L k Ω y ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω y
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hm : ∀ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      (L : ℝ) ^ (r.1.1.1.1 : ℕ) ≠ 0 := fun r ↦ (pow_pos (by exact_mod_cast hL) _).ne'
  set M := G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ with hM
  have hsub : (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hv := constrainedMinimizer_mul_diagonal_eq G
    ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) _ hm (Fintype.card ι)
  rw [← hsub, ← hM] at hv
  rw [hv, ← mulVec_mulVec g (M * _), ← mulVec_mulVec _ M]
  have hadd : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      Φ (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) =
        Φ (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) +
          Φ (fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) := by
    intro g₁ g₂
    have he : (fun b ↦ (M *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) =
        (fun b ↦ (M *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) +
          fun b ↦ (M *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩ := by
      funext b
      simp [mulVec_add]
    rw [he, hΦ]
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  exact norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ Φ (fun b ↦ (M *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩)) hadd _ hrs hrc hfib hA hB hw hδ hρ
    hθ hcond y hG _ hC c hg

/-- **Reduction of rs17 (27.13) at `p = 1 + α` to (27.12) at `p = 1 + α` and (25.21)** (rs17
(7.12), one geometry): if the Hölder read-out of `G Q_meanᴴ` between two sites `x, x'` (direction
`μ'`, component `ν'`) is at most `A ℓ(x)^{1-α} |x - x'|^α m_u^{-d} e^{-δ D(y, r(u))} ‖g'‖` on every
`g'` living on one coarse bond `u` (`y` the corner of `x`) and the colour blocks of `m (Q G Qᴴ)⁻¹ m`
obey (25.21), then under `8 θ ≤ r = min δ ρ` and the counting condition at `r/2` the density
kernel `H m` of `H = G Qᴴ (Q G Qᴴ)⁻¹` obeys
`‖∇_{μ'} (H m g)(x', ν') - ∇_{μ'} (H m g)(x, ν')‖ ≤
A B L² (2 d κ_{r/2}) ℓ(x)^{-(1+α)} |x - x'|^α m_c^{-d} e^{-(r/4) D(y, r(c))} ‖g‖`
(`norm_le_of_constrainedMinimizer_mul_mulVec_of_bounds` with the Hölder read-out). -/
theorem norm_euclideanField_constrainedMinimizer_mul_mulVec_sub_sub_le_of_bounds (o : List ι)
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    {A B δ ρ α : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1))
    {x x' : ι → ZMod n} (μ' ν' : ι)
    (hG : ∀ c (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = c) →
      ‖euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x' + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x', ν') -
        (euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
          euclideanField (fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))‖ ≤
        A * (layerScale L k Ω x ^ (1 - α) * ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α) *
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
        (x' + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x', ν') -
      (euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
        (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))‖ ≤
      A * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (layerScale L k Ω x ^ (-(1 + α)) * ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hℓ := layerScale_pos hgeom.one_le (k := k) (Ω := Ω) x
  have hrpow : layerScale L k Ω x ^ (-(1 + α)) =
      layerScale L k Ω x ^ (1 - α) * (layerScale L k Ω x ^ 2)⁻¹ := by
    rw [show -(1 + α) = 1 - α - 2 by ring, Real.rpow_sub hℓ, Real.rpow_two, div_eq_mul_inv]
  have hsp : ∀ (v₁ v₂ : ((ι → ZMod n) × ι) × κ → ℂ) (p : (ι → ZMod n) × ι),
      euclideanField (v₁ + v₂) p = euclideanField v₁ p + euclideanField v₂ p := fun _ _ _ ↦ rfl
  have hw : 0 ≤ layerScale L k Ω x ^ (1 - α) *
      ((𝕋 : SimpleGraph (ι → ZMod n)).dist x x' : ℝ) ^ α := by positivity
  have h := norm_le_of_constrainedMinimizer_mul_mulVec_of_bounds o hgeom hϱ hsep G
    (fun v ↦ euclideanField v (x' + Pi.single μ' 1, ν') - euclideanField v (x', ν') -
      (euclideanField v (x + Pi.single μ' 1, ν') - euclideanField v (x, ν')))
    (fun v₁ v₂ ↦ by
      simp only [hsp]
      rw [add_sub_add_comm, add_sub_add_comm]
      exact add_sub_add_comm _ _ _ _) hA hB hw hδ hρ hθ hcond (layerCorner L k Ω x)
    (fun c g hg ↦ by exact hG c g hg) hC c hg
  refine h.trans_eq ?_
  rw [layerScale_layerCorner hgeom x, hrpow]
  ring

/-- **Reduction of a matrix read-out of `H` to that of `G Q*` and (25.21)** (rs17 (7.12), one
geometry; for the Laplacian `K = Δ₁` the `ΔH` entry of CMP 102b (161) in density form): for any `G`
on the bonds, `Q` the line sums, `Q_mean = m^{-d-1} Q`, `m_c = L^{j(c)}` and a matrix `K` on the
bond fields, if `‖(K G Q_meanᴴ g')(x, ν')‖ ≤ A m_u^{-d} e^{-δ D(y, r(u))} ‖g'‖` for every `g'`
living on one coarse bond `u` (`y` the corner of `x`) and the colour blocks of `m (Q G Qᴴ)⁻¹ m`
are at most `B m_c⁻² m_{c'}^{-d} e^{-ρ D(r(c), r(c'))}` ((25.21)), then under `8 θ ≤ r = min δ ρ`
and the counting condition at `r/2` the density kernel `H m` of `H = G Qᴴ (Q G Qᴴ)⁻¹` obeys
`‖(K H m g)(x, ν')‖ ≤ A B L² (2 d κ_{r/2}) ℓ(x)⁻² m_c^{-d} e^{-(r/4) D(y, r(c))} ‖g‖`
(`norm_le_of_density_mulVec_inv_lineCovariance` at the weight `1`). -/
theorem norm_euclideanField_mulVec_constrainedMinimizer_mul_mulVec_le_of_bounds (o : List ι)
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 1 < ϱ) (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (G : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn univ κ) ℂ)
    (K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {A B δ ρ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1)) (x : ι → ZMod n)
    (ν' : ι)
    (hG : ∀ c (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = c) →
      ‖euclideanField (K *ᵥ fun b ↦ ((G * ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
          ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        A * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
          √(∑ r, ‖g r‖ ^ 2))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val * G *
            ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c) :
    ‖euclideanField (K *ᵥ fun b ↦ ((constrainedMinimizer G
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      A * B * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  refine (norm_le_of_constrainedMinimizer_mul_mulVec_of_bounds o hgeom hϱ hsep G
    (fun v ↦ euclideanField (K *ᵥ v) (x, ν')) (fun v₁ v₂ ↦ by rw [mulVec_add]; rfl) hA hB
    zero_le_one hδ hρ hθ hcond (layerCorner L k Ω x) (fun u g' hg' ↦ (hG u g' hg').trans_eq
      (by ring)) hC c hg).trans_eq ?_
  rw [layerScale_layerCorner hgeom x]
  ring

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **An additive read-out of a rescaled coarse field summed over the coarse bonds**: if `Ψ` is
additive and at most `K c ‖g‖` on the vectors `g` living on the coarse bond `c`, then for scales
`s ≥ 0`, `‖Ψ(s B)‖ ≤ ∑_c K c s_c ‖B(c)‖`, `‖B(c)‖` the norm of the colour vector of `B` at `c`. -/
theorem norm_le_sum_mul_of_rows_diagonal_mulVec {R V : Type*} [Fintype R] [DecidableEq R]
    [SeminormedAddCommGroup V] (Ψ : (R × κ → ℂ) → V) (hΨ : ∀ g₁ g₂, Ψ (g₁ + g₂) = Ψ g₁ + Ψ g₂)
    (K : R → ℝ) (hK : ∀ c (g : R × κ → ℂ), (∀ r, g r ≠ 0 → r.1 = c) →
      ‖Ψ g‖ ≤ K c * √(∑ r, ‖g r‖ ^ 2)) (s : R → ℝ) (hs : ∀ c, 0 ≤ s c) (B : R × κ → ℂ) :
    ‖Ψ (diagonal (fun r : R × κ ↦ (s r.1 : ℂ)) *ᵥ B)‖ ≤
      ∑ c, K c * s c * √(∑ i, ‖B (c, i)‖ ^ 2) := by
  classical
  set B' := diagonal (fun r : R × κ ↦ (s r.1 : ℂ)) *ᵥ B with hB'
  set F : R → R × κ → ℂ := fun c r ↦ if r.1 = c then B' r else 0 with hF
  have hdec : B' = ∑ c, F c := by
    funext r
    simp [hF, Finset.sum_apply]
  have hφ : ∀ g, AddMonoidHom.mk' Ψ hΨ g = Ψ g := fun _ ↦ rfl
  rw [hdec, ← hφ, map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  rw [hφ]
  have hsupp : ∀ r, F c r ≠ 0 → r.1 = c := fun r hr ↦ by
    by_contra h
    simp [hF, h] at hr
  refine (hK c (F c) hsupp).trans_eq ?_
  have h2 : ∑ r, ‖F c r‖ ^ 2 = s c ^ 2 * ∑ i, ‖B (c, i)‖ ^ 2 := by
    rw [Fintype.sum_prod_type, sum_eq_single c fun b _ hb ↦ by simp [hF, hb]
      fun h ↦ absurd (mem_univ c) h, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    simp [hF, hB', mulVec_diagonal, mul_pow, sq_abs]
  rw [h2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (hs c)]
  ring

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **Rescaling the coarse rows**: `A B = (A m) (m⁻¹ B)` for nonzero real scales `m`. -/
theorem mulVec_eq_mul_diagonal_mulVec_diagonal {X R : Type*} [Fintype R] [DecidableEq R]
    (A : Matrix X (R × κ) ℂ) {m : R → ℝ} (hm : ∀ r, m r ≠ 0)
    (B : R × κ → ℂ) :
    A *ᵥ B = (A * diagonal (fun r : R × κ ↦ (m r.1 : ℂ))) *ᵥ
      (diagonal (fun r : R × κ ↦ (((m r.1)⁻¹ : ℝ) : ℂ)) *ᵥ B) := by
  rw [← mulVec_mulVec, mulVec_mulVec B, diagonal_mul_diagonal]
  have h1 : (fun r : R × κ ↦ (m r.1 : ℂ) * (((m r.1)⁻¹ : ℝ) : ℂ)) = fun _ ↦ 1 :=
    funext fun r ↦ by rw [Complex.ofReal_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 (hm r.1))]
  rw [h1, diagonal_one, one_mulVec]

end Minimizer

/-! ### The curl part of the form on `H`: the `∂*∂H` entry of CMP 102b (161) -/

section Curl

/-- **`½ C* C H = Q* (Ĉ⁻¹ - W)`** at the flat operator of the `1`-forms of the torus
(T. Bałaban, CMP 102 (1985), 277, (87), (137); rs17 §7.3): for
`T = multiscaleOneFormOperator univ L k Ω 1 Q' 𝒬 a` and `Ĉ = 𝒬 T⁻¹ 𝒬*` invertible, `𝒬` the line
sums read on the `1`-forms of the torus, the curl part `½ C* C` of `T` on `H = T⁻¹ 𝒬* Ĉ⁻¹` is the
coarse kernel `Ĉ⁻¹ - W` read back by `𝒬*`, `W` the weights of the bonds of the levels:
`T = ½ C* C + d₀ R d₀* + 𝒬* W 𝒬` (`multiscaleOneFormOperator_one_eq_submatrix`) and the Landau
part vanishes on `H`, `R d₀* T⁻¹ 𝒬* = 0` (rs17 (7.7),
`landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose`). No estimate of
`d₀ R d₀*` on `T⁻¹` enters. -/
theorem half_curl_submatrix_mul_constrainedMinimizer_eq [Nonempty ι] {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    (hT : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1)
      a).det)
    (hS : IsUnit ((levelLineSumMatrix univ o L k Ω 1).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
      (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
      ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ).det) :
    ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n))
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) Subtype.val) *
      constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) =
    ((levelLineSumMatrix univ o L k Ω 1).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *
      (((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ)⁻¹ -
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))) := by
  have h77 := landau_mul_torusDiff_conjTranspose_mul_inv_mul_levelLineSum_conjTranspose hgeom ho
    ho' ha hγ hQ hKQ hker ((isUnit_iff_isUnit_det _).2 hT)
  set D := (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix
    (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
    (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → _) with hD
  set R := multiscaleLandauProjection univ L k Ω
    (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (layerCellSumMatrix o L k Ω 1) 1
    with hR
  refine mul_constrainedMinimizer_inv_eq_of_eq_add hT hS (Kg := D * R * Dᴴ) ?_ ?_
  · rw [multiscaleOneFormOperator_one_eq_submatrix hgeom ho ho' ha hγ hQ hKQ hker]
    rfl
  · rw [constrainedMinimizer]
    simp only [Matrix.mul_assoc] at h77 ⊢
    rw [← Matrix.mul_assoc _ (levelLineSumMatrix univ o L k Ω 1 |>.submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ, ← Matrix.mul_assoc Dᴴ,
      ← Matrix.mul_assoc R, h77, Matrix.zero_mul, Matrix.mul_zero]


/-- **Reduction of a density read-out `Q_mean* m^d C_d` to the column bound of `Q_mean*`** (rs17
(7.12) with the left factor `Q_mean*` in place of `G Q_mean*`, one geometry): under the separation
`4 d L ≤ ϱ`, for a coarse kernel `C_d` with colour blocks at most
`B m_u⁻² m_c^{-d} e^{-ρ D(r(u), r(c))}`, `8 θ ≤ r = min δ ρ` and the counting condition at `r/2`,
on `g` living on the coarse bond `c`, `‖(Q_mean* m^d C_d g)(x, ν')‖ ≤
2 L^d e^{δ R_Q} B L² (2 d κ_{r/2}) ℓ(x)⁻² m_c^{-d} e^{-(r/4) D(y, r(c))} ‖g‖`, `y` the corner of
`x`: the point read-out of a column of `Q_mean*` (`norm_le_of_conjTranspose_lineMean_mulVec` at
`C = s = 1`) and `norm_le_of_density_mulVec_inv_lineCovariance` at the weight `1`. -/
theorem norm_euclideanField_lineMean_conjTranspose_mul_mulVec_le (o : List ι) {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {B δ ρ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1))
    (Cd : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hC : ∀ u c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, blockNorm Prod.fst Prod.fst Cd u c ≤
      B * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
          (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
            else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField (fun b ↦ ((((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω
            (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *
        diagonal (fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((((L : ℝ) ^ (u.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) * Cd) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * B *
        (L : ℝ) ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hcorner := layerScale_layerCorner hgeom x
  have hrs : ∀ u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      layerScale L k Ω (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
        else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)) =
        (L : ℝ) ^ (u.1.1.1 : ℕ) := fun u ↦ by
    rw [layerScale, (layer_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2).1]
  have hrc := fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 u.1.1.1.2) u.2
  have hfib := card_filter_anchor_eq_le (S := (univ : Finset (ι → ZMod n))) hgeom
  set P := ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
    (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
      levelLineSumMatrix univ o L k Ω
        (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ with hP
  have hadd : ∀ g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      euclideanField (fun b ↦ (P *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') =
        euclideanField (fun b ↦ (P *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') +
          euclideanField (fun b ↦ (P *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') := fun g₁ g₂ ↦ by
    rw [mulVec_add]
    rfl
  have hΦ : ∀ f f' : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      euclideanField (fun b ↦ (f + f') ⟨b, Or.inl (mem_univ _)⟩) (x, ν') =
        euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν') +
          euclideanField (fun b ↦ f' ⟨b, Or.inl (mem_univ _)⟩) (x, ν') := fun _ _ ↦ rfl
  have hΨb : ∀ u (g' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      (∀ r', g' r' ≠ 0 → r'.1 = u) →
      ‖euclideanField (fun b ↦ (P *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
        2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * 1 *
          (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n)))) *
          √(∑ r', ‖g' r'‖ ^ 2) := fun u g' hg' ↦ by
    refine (norm_le_of_conjTranspose_lineMean_mulVec o hgeom hϱL hsep 1
      (fun f ↦ euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν')) hΦ zero_le_one hδ.le
      zero_le_one (layerCorner L k Ω x) u hg' fun z _ f hf hM ↦ ?_).trans_eq (by ring)
    by_cases hz : layerCorner L k Ω x = z
    · rw [← hz, layerDist_self hL0, mul_zero, neg_zero, Real.exp_zero, one_mul, one_mul, one_mul]
      exact hM (x, ν')
    · have h0 : euclideanField (fun b ↦ f ⟨b, Or.inl (mem_univ _)⟩) (x, ν') = 0 := by
        ext i
        have : f ⟨((x, ν'), i), Or.inl (mem_univ _)⟩ = 0 := by
          by_contra h
          exact hz (hf _ h)
        simp [euclideanField, this]
      rw [h0, norm_zero]
      positivity
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine (norm_le_of_density_mulVec_inv_lineCovariance hgeom hϱ hsep
    (fun g' ↦ euclideanField (fun b ↦ (P *ᵥ g') ⟨b, Or.inl (mem_univ _)⟩) (x, ν')) hadd _ hrs hrc
    hfib (by positivity) hB zero_le_one hδ hρ hθ hcond (layerCorner L k Ω x) hΨb Cd hC c
    hg).trans_eq ?_
  rw [hcorner]
  ring


/-- **Reduction of the `∂*∂H` entry of CMP 102b (161) to (25.21)** (density form, one
geometry): with `T`, `H = T⁻¹ 𝒬* (𝒬 T⁻¹ 𝒬*)⁻¹` and `m_c = L^{j(c)}` as in
`exists_norm_euclideanField_constrainedMinimizer_mul_mulVec_le`, if the colour blocks of
`m (𝒬 T⁻¹ 𝒬*)⁻¹ m` are at most `B m_c⁻² m_{c'}^{-d} e^{-ρ D(r(c), r(c'))}` ((25.21), ratio
form), then under `8 θ ≤ r = min δ ρ` and the counting condition at `r/2`, on `g` living on the
coarse bond `c`, `‖(½ C* C H m g)(x, ν')‖ ≤
2 L^d e^{δ R_Q} (B + a) L² (2 d κ_{r/2}) ℓ(x)⁻² m_c^{-d} e^{-(r/4) D(y, r(c))} ‖g‖`, `y` the
corner of `x`, any `δ > 0`. Proof: `½ C* C H m = Q_mean* m^d (m (Ĉ⁻¹ - W) m)`
(`half_curl_submatrix_mul_constrainedMinimizer_eq`; `m W m = diag(a m^{-d-2})` adds `a` to `B`
on the diagonal blocks) and `norm_euclideanField_lineMean_conjTranspose_mul_mulVec_le`; if `T` or
`𝒬 T⁻¹ 𝒬*` is singular then `H = 0`. -/
theorem norm_euclideanField_half_curl_constrainedMinimizer_mul_mulVec_le_of_bounds [Nonempty ι]
    {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {a : ℝ} (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    {Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    (hQ : IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q' a γ)
    (hKQ : IsUnit (cornerGreenSq univ L k Ω 1 Q' a))
    (hker : ∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
      averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0)
    {ϱ : ℝ} (hϱ : 1 < ϱ) (hϱL : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {B δ ρ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hρ : 0 < ρ)
    (hθ : 8 * (Real.log L / (ϱ - 1)) ≤ min δ ρ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ min δ ρ / 2 / 2 * (ϱ - 1))
    (hC : ∀ c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val *
            (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
            ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ)⁻¹ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) c c' ≤
        B * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ * (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
              else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hg : ∀ r, g r ≠ 0 → r.1 = c)
    (x : ι → ZMod n) (ν' : ι) :
    ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
        (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)))ᴴ *
        covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
      fun b ↦ ((constrainedMinimizer
        (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
        ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) * (B + a) *
        (L : ℝ) ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hR0 : 0 ≤ 2 * (L : ℝ) ^ Fintype.card ι * Real.exp (δ * (4 * Fintype.card ι * L + 4)) *
      (B + a) * (L : ℝ) ^ 2 *
      (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L (min δ ρ / 2)) *
      (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
      Real.exp (-(min δ ρ / 4 * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x)
        (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
      √(∑ r, ‖g r‖ ^ 2) := by
    have := layerSumConst_nonneg (Fintype.card ι) L (min δ ρ / 2)
    positivity
  -- the read-out through the bonds of the torus
  have hext : ∀ (K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (v : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ),
      (K *ᵥ fun b ↦ v ⟨b, Or.inl (mem_univ _)⟩) =
        fun b ↦ (K.submatrix (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)
          Subtype.val *ᵥ v) ⟨b, Or.inl (mem_univ _)⟩ :=
    fun K v ↦ funext fun b ↦ by
      simp only [mulVec, dotProduct, submatrix_apply]
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun b : ((ι → ZMod n) × ι) × κ ↦
        (Or.inl (mem_univ _) : b.1.1 ∈ (univ : Finset (ι → ZMod n)) ∨
          b.1.1 + Pi.single b.1.2 1 ∈ (univ : Finset (ι → ZMod n)))).symm _ _ fun _ ↦ rfl
  rw [hext, mulVec_mulVec, ← Matrix.mul_assoc]
  by_cases hT : IsUnit (multiscaleOneFormOperator univ L k Ω 1 Q'
    (levelLineSumMatrix univ o L k Ω 1) a).det
  swap
  · rw [constrainedMinimizer, nonsing_inv_apply_not_isUnit _ hT]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mulVec, Pi.zero_apply, euclideanField]
    exact (norm_eq_zero.2 rfl).trans_le hR0
  by_cases hS : IsUnit ((levelLineSumMatrix univ o L k Ω 1).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
      (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
      ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ).det
  swap
  · rw [constrainedMinimizer, nonsing_inv_apply_not_isUnit _ hS]
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_mulVec, Pi.zero_apply, euclideanField]
    exact (norm_eq_zero.2 rfl).trans_le hR0
  rw [half_curl_submatrix_mul_constrainedMinimizer_eq hgeom ho ho' ha hγ hQ hKQ hker hT hS]
  generalize ((levelLineSumMatrix univ o L k Ω 1).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
      (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
      ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ)⁻¹ = Ci at hC ⊢
  -- `Q* (Ĉ⁻¹ - W) m = Q_mean* m^d (m (Ĉ⁻¹ - W) m)`
  have hsub : (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        (levelLineSumMatrix univ o L k Ω 1).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul _ _ _ _ _ Function.bijective_id, submatrix_id_id]
  have hD : (diagonal (fun r : LevelBond univ L k Ω × κ ↦
      (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)))ᴴ *
      diagonal (fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((((L : ℝ) ^ (u.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext r
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_one]
    congr 1
    have := pow_pos (by exact_mod_cast hL : (0 : ℝ) < L) (r.1.1.1.1 : ℕ)
    field_simp
    ring
  have hdens : ((levelLineSumMatrix univ o L k Ω 1).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *
      (Ci - diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))) *
      diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) =
      ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
        (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
        levelLineSumMatrix univ o L k Ω
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ *
        diagonal (fun u : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((((L : ℝ) ^ (u.1.1.1.1 : ℕ)) ^ Fintype.card ι : ℝ) : ℂ)) *
        (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) *
          (Ci - diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))) *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) := by
    rw [hsub, conjTranspose_mul]
    conv_lhs => rw [← Matrix.mul_one ((levelLineSumMatrix univ o L k Ω 1).submatrix
      id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _))ᴴ, ← hD]
    simp only [Matrix.mul_assoc]
  have hdg : ∀ u c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      blockNorm Prod.fst Prod.fst (diagonal (fun i : LevelBond univ L k Ω × κ ↦
        (((L : ℝ) ^ (i.1.1.1.1 : ℕ) : ℝ) : ℂ) *
          ((levelBondWeight (Fintype.card ι) L i.1.1.1.1 a : ℝ) : ℂ) *
          (((L : ℝ) ^ (i.1.1.1.1 : ℕ) : ℝ) : ℂ))) u c' ≤
        a * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ 2)⁻¹ *
          (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(ρ * layerDist 𝕋 (L : ℝ) k Ω
            (if layer k Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) • (Pi.single u.1.2 1 : ι → ZMod n))
            (if layer k Ω c'.1.1.2 = c'.1.1.1 then c'.1.1.2
              else c'.1.1.2 + (L ^ (c'.1.1.1 : ℕ)) • (Pi.single c'.1.2 1 : ι → ZMod n)))) := by
    intro u c'
    have hm0 := pow_pos (by exact_mod_cast hL : (0 : ℝ) < L) (u.1.1.1 : ℕ)
    by_cases huc : u = c'
    · subst huc
      rw [layerDist_self hL0, mul_zero, neg_zero, Real.exp_zero, mul_one,
        ← Matrix.mul_one (diagonal _)]
      refine (l2_blockNorm_diagonal_mul_le 1 (by positivity) fun r hr ↦ ?_).trans
        ((mul_le_mul_of_nonneg_left ((l2_blockNorm_le_l2_opNorm _ _ _ _ _).trans
          l2_opNorm_one_le) (by positivity)).trans_eq (mul_one _))
      rw [hr, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
        Real.norm_of_nonneg (by unfold levelBondWeight; positivity)]
      unfold levelBondWeight
      refine le_of_eq ?_
      field_simp
      ring
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun i j hi hj ↦ diagonal_apply_ne _
        fun hij ↦ huc (hi.symm.trans ((congrArg Prod.fst hij).trans hj))]
      positivity
  rw [hdens]
  refine norm_euclideanField_lineMean_conjTranspose_mul_mulVec_le o hgeom hϱ hϱL hsep
    (add_nonneg hB ha) hδ hρ hθ hcond _ (fun u c' ↦ ?_) c hg x ν'
  rw [Matrix.mul_sub, Matrix.sub_mul, diagonal_mul_diagonal, diagonal_mul_diagonal,
    sub_eq_add_neg]
  refine (l2_blockNorm_add_le _ _ _ _ _ _).trans ?_
  rw [blockNorm_neg norm_neg]
  exact (add_le_add (hC u c') (hdg u c')).trans_eq (by ring)

end Curl

/-! ### The uniform density endpoints of `G Q*` (rs17 (27.12)) -/

section Uniform

universe u

variable (ι) in
/-- **rs17 (27.12)**, `p = 0, 1`: the density endpoints of `G Q*`,
uniformly in the volume, the depth and the domains. Under the hypotheses of
`exists_norm_euclideanField_inv_multiscaleOneFormOperator_le` (rs17 (27.9), at the same witnesses
`γ, c_p, δ_p, c_g, c_K, λ, λ_K, ϱ₀`), the density kernel `G Q_meanᴴ` of `G Q†` in rs17's coarse
mean-volume convention (`Q_mean = diag(m^{-d-1}) Q`, `Q` the line sums `levelLineSumMatrix` at
`U = 1`, `m_c = L^{j(c)}`; the conversion is `norm_euclideanField_conjTranspose_lineMean_mulVec_le`)
applied to a coarse colour vector `g` at the coarse bond `c` obeys, at the bond `(x, ν')` (`y` the
corner of `x`) and in the direction `μ'`,

  `‖(G Q_meanᴴ g)(x, ν')‖ ≤ A₀ ℓ(x)² m_c^{-d} e^{-δ_G D(y, r(c))} ‖g‖`,
  `‖(G Q_meanᴴ g)(x + e_{μ'}, ν') - (G Q_meanᴴ g)(x, ν')‖ ≤
    A₁ ℓ(x) m_c^{-d} e^{-δ_G D(y, r(c))} ‖g‖`,

`A₀ = A₁ = 2 L^d e^{δ_G R_Q} C_G`, `R_Q = 4 d L + 4`, `δ_G = μ/8`, `C_G = c_p F₀ κ_{μ/8}` the
constant of (27.9), `r(c)` the anchor of `c` (its end block of the level of `c`); and, beyond the
printed (27.12), the Laplacian `Δ₁ = ½ C* C + D D*` of (27.10) transported:

  `‖(Δ₁ G Q_meanᴴ g)(x, ν')‖ ≤ A_Δ m_c^{-d} e^{-δ_G D(y, r(c))} ‖g‖`, `A_Δ = 2 L^d e^{δ_G R_Q} F₀`;

and the endpoint `p = 1 + α` of (27.12): if `6 d L ≤ ϱ`, for `0 ≤ α < 1`, `x'` in the cell of `x`,

  `‖∇_{μ'} (G Q_meanᴴ g)(x', ν') - ∇_{μ'} (G Q_meanᴴ g)(x, ν')‖ ≤
    A_{1+α} ℓ(x)^{1-α} |x - x'|^α m_c^{-d} e^{-δ_G D(y, r(c))} ‖g‖`,

`A_{1+α} = 2 L^d e^{δ_G R_Q} C_{G,α}`, `C_{G,α}` of (27.11), `|x - x'|` the graph distance.
Proof: `norm_euclideanField_mul_lineMean_mulVec_le_of_cells` (the column `Q_meanᴴ g` has colour
vectors of norm at most `m_c^{-d} ‖g‖` on at most `2 L^d` cells within `2 d L ≤ R_Q` of `r(c)`) and
(27.9) on each cell; the Laplacian by `norm_euclideanField_mulVec_mul_lineMean_mulVec_le_of_cells`
and the third estimate (27.10) of (27.9) on each cell; `p = 1 + α` by
`norm_le_of_conjTranspose_lineMean_mulVec` and (27.11) on each cell
(`norm_sub_sub_le_of_layerCorner_eq`).
**Constants are colour-free** (rs17): those of (27.9), for every colour type `κ`. -/
theorem exists_norm_euclideanField_inv_mul_lineMean_mulVec_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_p δ_p c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 1 ≤ c_p ∧ 0 < δ_p ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν μ ϱ t : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 0 < μ → 4 * μ ≤ ν → 8 * μ ≤ δ_p →
      μ ≤ t → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
    ∀ g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ, (∀ r, g r ≠ 0 → r.1 = c) →
    ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) *
        layerScale L k Ω x ^ 2 * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    (∀ μ' : ι, ‖euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) *
        layerScale L k Ω x * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2)) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    (6 * Fintype.card ι * L ≤ ϱ → ∀ α : ℝ, 0 ≤ α → α < 1 →
      ∀ x' : ι → ZMod n, layerCorner L k Ω x' = layerCorner L k Ω x → ∀ μ' : ι,
      ‖euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x' + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x', ν') -
        (euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ (((multiscaleOneFormOperator univ L k Ω 1 Q'
          (levelLineSumMatrix univ o L k Ω 1) a)⁻¹ *
        ((diagonal (fun r : LevelBond univ L k Ω × κ ↦
          (((((L : ℝ) ^ (r.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ : ℝ) : ℂ)) *
            levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val)ᴴ) *ᵥ g)
        ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (32 * Real.exp (μ / 8 * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
          ((1 + 6 * Fintype.card ι) * (c_p *
          (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) * L ^ 2 +
          4 * Fintype.card ι * (c_p *
          (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) * L +
          (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))))) *
        (layerScale L k Ω x ^ (1 - α) * ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x x' : ℝ) ^ α) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-(μ / 8 * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2)) := by
  obtain ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₀, H⟩ :=
    exists_norm_euclideanField_inv_multiscaleOneFormOperator_le ι hL ha
  refine ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₀,
    fun ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ hcountν hcountμ hϱL ht1 htν ht2 ht3
      n _ k Ω o hgeom ho ho' h3 hsep κ _ _ Q' γ' hγ' hQ hKQ hker c g hg x ν' ↦ ?_⟩
  have HG := H ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ hcountν hcountμ hϱL ht1 htν ht2
    ht3 n k Ω o hgeom ho ho' hsep κ Q' γ' hγ' hQ hKQ hker
  have hκ1 := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hcp0 : 0 ≤ c_p := zero_le_one.trans hcp
  have hC : 0 ≤ (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) := by positivity
  have hF : 0 ≤ (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
      (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
        layerSumConst (Fintype.card ι) L μ ^ 2 +
        8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
      layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) := by positivity
  have h01 := norm_euclideanField_mul_lineMean_mulVec_le_of_cells o hgeom hϱL hsep 1 _ hC
    (by positivity) (fun c' hc' f hf M hM x ν' ↦ ⟨(HG c' hc' f hf M hM x ν').1,
      (HG c' hc' f hf M hM x ν').2.1⟩) c hg x ν'
  refine ⟨h01.1, h01.2, norm_euclideanField_mulVec_mul_lineMean_mulVec_le_of_cells o hgeom hϱL
    hsep 1 _ _ hF (by positivity) x ν' (fun c' hc' f hf M hM ↦ (HG c' hc' f hf M hM x ν').2.2)
    c hg, fun h6 α hα0 hα1 x' hx' μ' ↦ norm_euclideanField_mul_lineMean_mulVec_sub_sub_le_of_cells
      o hgeom h6 hsep _ hC hF (by positivity) hα0 hα1 HG c hg hx' μ' ν'⟩

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Merging witnesses in the time-step condition** of rs17 (25.19): the bound
`t ≤ γ / (X (1 + (c_g L κ)² (c_K κ) + Y))` passes to a larger `γ` and smaller `c_g, c_K ≥ 0`. -/
theorem le_div_mul_one_add_of_le {t γ γ₁ X cg cg₁ cK cK₁ L κ Y : ℝ} (hX : 0 < X)
    (hγ : γ ≤ γ₁) (hγ₁ : 0 ≤ γ₁) (hcg₁ : 0 ≤ cg₁) (hcg : cg₁ ≤ cg) (hcK₁ : 0 ≤ cK₁)
    (hcK : cK₁ ≤ cK) (hL : 0 ≤ L) (hκ : 0 ≤ κ) (hY : 0 ≤ Y)
    (ht : t ≤ γ / (X * (1 + ((cg * L * κ) ^ 2 * (cK * κ) + Y)))) :
    t ≤ γ₁ / (X * (1 + ((cg₁ * L * κ) ^ 2 * (cK₁ * κ) + Y))) :=
  ht.trans (by gcongr)

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Merging witnesses in the rate of rs17 (25.21)**: `min A (s / (X (1 + Y (2/γ) E K))) / 2` is
monotone in `γ > 0`. -/
theorem min_div_mul_one_add_div_le {A s X Y E K γ γ₂ : ℝ} (hs : 0 ≤ s) (hX : 0 < X)
    (hY : 0 ≤ Y) (hE : 0 ≤ E) (hK : 0 ≤ K) (hγ : 0 < γ) (hγ₂ : 0 < γ₂) (hγγ : γ ≤ γ₂) :
    min A (s / (X * (1 + Y * (2 / γ * E * K)))) / 2 ≤
      min A (s / (X * (1 + Y * (2 / γ₂ * E * K)))) / 2 :=
  div_le_div_of_nonneg_right (min_le_min le_rfl (by gcongr)) zero_le_two

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Merging witnesses in the constant of rs17 (27.12)**: `A_p` is antitone in `γ > 0` and
monotone in `c_g, c_K ≥ 0`. -/
theorem mul_mul_one_add_mul_le {P cp s γ γ₁ e r4 cK cK₁ cg cg₁ L κ₁ W κ₂ r2 κ₃ : ℝ}
    (hP : 0 ≤ P) (hcp : 0 ≤ cp) (hs : 0 ≤ s) (he : 0 ≤ e) (hr4 : 0 ≤ r4) (hcK₁ : 0 ≤ cK₁)
    (hcg₁ : 0 ≤ cg₁) (hL : 0 ≤ L) (hW : 0 ≤ W) (hκ₂ : 0 ≤ κ₂) (hr2 : 0 ≤ r2) (hκ₃ : 0 ≤ κ₃)
    (hγ : 0 < γ) (hγγ : γ ≤ γ₁) (hcK : cK₁ ≤ cK) (hcg : cg₁ ≤ cg) :
    P * (cp * (1 + s * (2 / γ₁ * e) * (cp * r4 * cK₁ * (cg₁ * L) * κ₁ ^ 2 + W + 1) * κ₂ * r2) *
      κ₃) ≤
    P * (cp * (1 + s * (2 / γ * e) * (cp * r4 * cK * (cg * L) * κ₁ ^ 2 + W + 1) * κ₂ * r2) *
      κ₃) := by
  have := hcK₁.trans hcK
  have := hcg₁.trans hcg
  gcongr

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Merging witnesses in the constant of rs17 (27.10)**: `F₀` is antitone in `γ > 0` and monotone
in `c_g, c_K ≥ 0`. -/
theorem mul_one_add_mul_le {P cp s γ γ₁ e r4 cK cK₁ cg cg₁ L κ₁ W κ₂ r2 : ℝ}
    (hP : 0 ≤ P) (hcp : 0 ≤ cp) (hs : 0 ≤ s) (he : 0 ≤ e) (hr4 : 0 ≤ r4) (hcK₁ : 0 ≤ cK₁)
    (hcg₁ : 0 ≤ cg₁) (hL : 0 ≤ L) (hW : 0 ≤ W) (hκ₂ : 0 ≤ κ₂) (hr2 : 0 ≤ r2)
    (hγ : 0 < γ) (hγγ : γ ≤ γ₁) (hcK : cK₁ ≤ cK) (hcg : cg₁ ≤ cg) :
    P * (1 + s * (2 / γ₁ * e) * (cp * r4 * cK₁ * (cg₁ * L) * κ₁ ^ 2 + W + 1) * κ₂ * r2) ≤
    P * (1 + s * (2 / γ * e) * (cp * r4 * cK * (cg * L) * κ₁ ^ 2 + W + 1) * κ₂ * r2) := by
  have := hcK₁.trans hcK
  have := hcg₁.trans hcg
  gcongr

omit [Fintype ι] [LinearOrder ι] [NeZero n] [Fintype κ] [DecidableEq κ] in
/-- **Merging witnesses in the constant of rs17 (27.11)**: `K ((1 + 6 d) C_G L² + 4 d C_G L + F₀)`
is monotone in `C_G` and `F₀` (after the common factor `P`). -/
theorem mul_holderConst_le {P K a b u v X X₁ Y Y₁ : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hX : P * X₁ ≤ P * X) (hY : P * Y₁ ≤ P * Y) :
    P * (K * (a * X₁ * u + b * X₁ * v + Y₁)) ≤ P * (K * (a * X * u + b * X * v + Y)) := by
  have e (X Y : ℝ) : P * (K * (a * X * u + b * X * v + Y)) =
      K * (a * u * (P * X) + b * v * (P * X) + P * Y) := by ring
  rw [e, e]
  have hau : 0 ≤ a * u := mul_nonneg ha hu
  have hbv : 0 ≤ b * v := mul_nonneg hb hv
  gcongr

variable (ι) in
/-- **rs17 (27.13)** (`p = 0, 1, 1 + α`), uniformly in the volume, the depth and the domains, for
every `L ≥ 2`: the density kernel `H m` of the constrained minimiser `H = G Qᴴ (Q G Qᴴ)⁻¹`
(`G = T⁻¹` the flat `1`-form Green operator, `Q` the line sums, `m_c = L^{j(c)}`) has, on `g`
living on the coarse bond `c`,
  `‖(H m g)(x, ν')‖ ≤ C_{H,0} m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖`,
  `‖(H m g)(x + e_{μ'}, ν') - (H m g)(x, ν')‖ ≤ C_{H,1} ℓ(x)⁻¹ m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖`,
  `‖(½ C* C H m g)(x, ν')‖ ≤ C_{H,∂} ℓ(x)⁻² m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖`,
  `‖(Δ₁ H m g)(x, ν')‖ ≤ C_{H,Δ} ℓ(x)⁻² m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖`,
`y` the corner of `x`, `Δ₁ = ½ C* C + D D*`, `C_{H,Δ} = A_Δ B_C L² (2 d κ_{r_H/2})`,
`C_{H,∂} = 2 L^d e^{δ_G R_Q} (B_C + a) L² (2 d κ_{r_H/2})`,
`C_{H,p} = A_p B_C L² (2 d κ_{r_H/2})`, `δ_H = r_H/4`,
`r_H = min(δ_G, t_C/2)`, `δ_G = μ/8`, `A_p` the constants of (27.12), `B_C = 2 C_J L^{|1-d/2|}` and
`t_C/2` the rate of (25.21). Under the hypotheses of (27.12) and (25.21) (one witness set: `γ`
min-merged, `c_g`, `c_K`, `ϱ₀` max-merged, `λ`, `λ_K` min-merged) and rs17's "enlarge separation so
`θ ≤ r_H/8`, count row labels at rate `r_H/2`". Proof:
`norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_bounds`; the Laplacian (the `ΔH` entry of
CMP 102b (161) in density form, `A_Δ` of (27.12)) by
`norm_euclideanField_mulVec_constrainedMinimizer_mul_mulVec_le_of_bounds`; the curl (the `∂*∂H`
entry of (161), not `ΔH`: `D* H ≠ 0` in general) by
`norm_euclideanField_half_curl_constrainedMinimizer_mul_mulVec_le_of_bounds`. The summed form of
(161) is `exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum`; the endpoint
`p = 1 + α` (fifth conjunct): if `6 d L ≤ ϱ`, for `0 ≤ α < 1` and `x'` in the cell of `x`,
`‖∇_{μ'} (H m g)(x', ν') - ∇_{μ'} (H m g)(x, ν')‖ ≤
C_{H,1+α} ℓ(x)^{-(1+α)} |x - x'|^α m_c^{-d} e^{-δ_H D(y, r(c))} ‖g‖`, `C_{H,1+α} = A_{1+α} B_C L²
(2 d κ_{r_H/2})`, `A_{1+α}` of (27.12) at `p = 1 + α` (the fourth conjunct of
`exists_norm_euclideanField_inv_mul_lineMean_mulVec_le`), by
`norm_euclideanField_constrainedMinimizer_mul_mulVec_sub_sub_le_of_bounds`; `|x - x'|` is the graph
distance. **Constants are colour-free** (rs17):
those of (27.12) and (25.21), for every nonempty colour type `κ`. -/
theorem exists_norm_euclideanField_constrainedMinimizer_mul_mulVec_le [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_p δ_p c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 1 ≤ c_p ∧ 0 < δ_p ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν μ ϱ t : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 0 < μ → 4 * μ ≤ ν → 8 * μ ≤ δ_p →
      μ ≤ t → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2) →
      2 * Fintype.card ι * Real.log L ≤ (min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2 / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
    ∀ g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ, (∀ r, g r ≠ 0 → r.1 = c) →
    ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    (∀ μ' : ι, ‖euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2)) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| + a) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2) ∧
    (6 * Fintype.card ι * L ≤ ϱ → ∀ α : ℝ, 0 ≤ α → α < 1 →
      ∀ x' : ι → ZMod n, layerCorner L k Ω x' = layerCorner L k Ω x → ∀ μ' : ι,
      ‖euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x' + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x', ν') -
        (euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ ((constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν'))‖ ≤
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (32 * Real.exp (μ / 8 * (20 * Fintype.card ι * L + 2 * Fintype.card ι)) / (1 - α) *
          ((1 + 6 * Fintype.card ι) * (c_p *
          (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) * L ^ 2 +
          4 * Fintype.card ι * (c_p *
          (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8)) * L +
          (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x ^ (-(1 + α)) * ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x x' : ℝ) ^ α) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        √(∑ r, ‖g r‖ ^ 2)) := by
  obtain ⟨γ₁, c_p, δ_p, c_g₁, c_K₁, lam₁, lamK₁, ϱ₁, hγ₁, hcp, hδp, hcg₁, hcK₁, hlam₁, hlamK₁,
    hϱ₁, H1⟩ := exists_norm_euclideanField_inv_mul_lineMean_mulVec_le ι hL ha
  obtain ⟨γ₂, c_g₂, c_K₂, lam₂, lamK₂, ϱ₂, hγ₂, hcg₂, hcK₂, hlam₂, hlamK₂, H2⟩ :=
    exists_blockNorm_scale_mul_inv_lineCovariance_mul_scale_le ι hL ha
  refine ⟨min γ₁ γ₂, c_p, δ_p, max c_g₁ c_g₂, max c_K₁ c_K₂, min lam₁ lam₂, min lamK₁ lamK₂,
    max ϱ₁ ϱ₂, lt_min hγ₁ hγ₂, hcp, hδp, le_max_of_le_left hcg₁, le_max_of_le_left hcK₁,
    lt_min hlam₁ hlam₂, lt_min hlamK₁ hlamK₂, lt_max_of_lt_left hϱ₁,
    fun ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ hcountν hcountμ hϱL ht1 htν ht2 ht3
      hcountt hτ hθH hcH n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ hker c g hg x
      ν' ↦ ?_⟩
  have ht : 0 < t := hμ.trans_le hμt
  have hγ : 0 < min γ₁ γ₂ := lt_min hγ₁ hγ₂
  have hcp0 : 0 ≤ c_p := zero_le_one.trans hcp
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hκν := layerSumConst_nonneg (Fintype.card ι) L ν
  have hκμ := layerSumConst_nonneg (Fintype.card ι) L μ
  have hκ2 := layerSumConst_nonneg (Fintype.card ι) L (μ / 2)
  have hκ8 := layerSumConst_nonneg (Fintype.card ι) L (μ / 8)
  have hκt := layerSumConst_nonneg (Fintype.card ι) L (t / 2)
  have hJ := oneFormLiftConst_nonneg (Fintype.card ι)
  have hϱ1 : 1 < ϱ := hϱ₁.trans_le ((le_max_left _ _).trans hϱ)
  have HG := H1 ν μ ϱ t hν (hνl.trans (min_le_left _ _)) (hνK.trans (min_le_left _ _)) hμ hμν
    hμδ hμt ((le_max_left _ _).trans hϱ) hθν hθδ hθμ hcountν hcountμ hϱL ht1 htν
    (le_div_mul_one_add_of_le (by positivity) (min_le_left _ _) hγ₁.le hcg₁ (le_max_left _ _)
      hcK₁ (le_max_left _ _) hL0 hκν (by positivity) ht2)
    (ht3.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (min_le_left _ _)
      (by positivity)))) n k Ω o hgeom ho ho' h3 hsep κ Q' γ' hγ' hQ hKQ hker
  have hRC := min_div_mul_one_add_div_le (A := t / 2 / 2) (s := t / 2)
    (X := 8 * (4 * oneFormLiftConst (Fintype.card ι) + a))
    (Y := (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
      Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2) (by positivity) (by positivity)
    (sq_nonneg _) (Real.exp_pos (2 * Fintype.card ι * t)).le hκt hγ hγ₂ (min_le_right _ _)
  have HC := H2 ν ϱ hν (hνl.trans (min_le_right _ _)) (hνK.trans (min_le_right _ _))
    ((le_max_right _ _).trans hϱ) hθν hcountν hϱL n k Ω o hgeom ho ho' h3 hsep κ Q' γ' hγ' hQ hKQ
    hker t ht ht1 htν
    (le_div_mul_one_add_of_le (by positivity) (min_le_right _ _) hγ₂.le hcg₂ (le_max_right _ _)
      hcK₂ (le_max_right _ _) hL0 hκν (by positivity) ht2)
    (ht3.trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (min_le_right _ _)
      (by positivity)))) hcountt (hτ.trans hRC)
  have hA := mul_mul_one_add_mul_le (P := 2 * (L : ℝ) ^ Fintype.card ι *
      Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4))) (s := √(Fintype.card ι))
    (r4 := √((L : ℝ) ^ (Fintype.card ι + 4))) (κ₁ := layerSumConst (Fintype.card ι) L μ)
    (W := 8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)))
    (r2 := √((L : ℝ) ^ (Fintype.card ι + 2))) (by positivity) hcp0 (by positivity)
    (Real.exp_pos (2 * Fintype.card ι * t)).le (by positivity) hcK₁ hcg₁ hL0 (by positivity) hκ2
    (by positivity) hκ8 hγ (min_le_left _ _) (le_max_left c_K₁ c_K₂) (le_max_left c_g₁ c_g₂)
  have hAΔ := mul_one_add_mul_le (P := 2 * (L : ℝ) ^ Fintype.card ι *
      Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4))) (s := √(Fintype.card ι))
    (r4 := √((L : ℝ) ^ (Fintype.card ι + 4))) (κ₁ := layerSumConst (Fintype.card ι) L μ)
    (W := 8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)))
    (r2 := √((L : ℝ) ^ (Fintype.card ι + 2))) (by positivity) hcp0 (by positivity)
    (Real.exp_pos (2 * Fintype.card ι * t)).le (by positivity) hcK₁ hcg₁ hL0 (by positivity) hκ2
    (by positivity) hγ (min_le_left _ _) (le_max_left c_K₁ c_K₂) (le_max_left c_g₁ c_g₂)
  refine and_assoc.mp ⟨norm_euclideanField_constrainedMinimizer_mul_mulVec_le_of_bounds o hgeom
    hϱ1 hsep _
    (hA.trans' (by positivity)) (hA.trans' (by positivity)) (by positivity) (by positivity)
    (by positivity) hθH hcH
    (fun c g hg x ν' ↦ ⟨(HG c g hg x ν').1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
        (sq_nonneg _)) (by positivity)) (Real.exp_pos _).le) (Real.sqrt_nonneg _)),
      fun μ' ↦ ((HG c g hg x ν').2.1 μ').trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA
        (layerScale_pos hgeom.one_le x).le) (by positivity)) (Real.exp_pos _).le)
        (Real.sqrt_nonneg _))⟩)
    (fun c c' ↦ (HC c c').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hRC (layerDist_nonneg hL0 _ _)))) (by positivity))) c hg x ν',
    ?_, ?_, ?_⟩
  · exact norm_euclideanField_half_curl_constrainedMinimizer_mul_mulVec_le_of_bounds hgeom ho ho'
      ha.le hγ' hQ hKQ hker hϱ1 hϱL hsep (by positivity) (by positivity) (by positivity) hθH hcH
      (fun c c' ↦ (HC c c').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hRC (layerDist_nonneg hL0 _ _)))) (by positivity))) c hg x ν'
  · exact norm_euclideanField_mulVec_constrainedMinimizer_mul_mulVec_le_of_bounds o hgeom hϱ1 hsep
      _ _ (hAΔ.trans' (by positivity)) (by positivity) (by positivity) (by positivity) hθH hcH x ν'
      (fun c g hg ↦ (HG c g hg x ν').2.2.1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAΔ (by positivity))
          (Real.exp_pos _).le) (Real.sqrt_nonneg _)))
      (fun c c' ↦ (HC c c').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
        (mul_le_mul_of_nonneg_right hRC (layerDist_nonneg hL0 _ _)))) (by positivity))) c hg
  -- the Hölder endpoint `p = 1 + α`: (27.12) at `p = 1 + α` in the convolution (7.12)
  intro h6 α hα0 hα1 x' hx' μ'
  have hα : 0 < 1 - α := sub_pos.2 hα1
  have hℓ := layerScale_pos hgeom.one_le (k := k) (Ω := Ω) x
  have hAα := mul_holderConst_le (K := 32 * Real.exp (μ / 8 * (20 * Fintype.card ι * L +
    2 * Fintype.card ι)) / (1 - α)) (a := 1 + 6 * Fintype.card ι) (b := 4 * Fintype.card ι)
    (u := (L : ℝ) ^ 2) (v := (L : ℝ)) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hA hAΔ
  exact norm_euclideanField_constrainedMinimizer_mul_mulVec_sub_sub_le_of_bounds o hgeom hϱ1 hsep
    _ (hAα.trans' (by positivity)) (by positivity) (by positivity) (by positivity) hθH hcH μ' ν'
    (fun c g hg ↦ ((HG c g hg x ν').2.2.2 h6 α hα0 hα1 x' hx' μ').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAα (by positivity)) (by positivity)) (Real.exp_pos _).le)
        (Real.sqrt_nonneg _)))
    (fun c c' ↦ (HC c c').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg
      (mul_le_mul_of_nonneg_right hRC (layerDist_nonneg hL0 _ _)))) (by positivity))) c hg

variable (ι) in
/-- **CMP 102b (161), the `H`, `∇H`, `∂*∂H` and `ΔH` entries**, uniformly in the volume, the
depth and the domains, for every `L ≥ 2`, for the flat multiscale `H = G Qᴴ (Q G Qᴴ)⁻¹` (`G = T⁻¹`,
`U = 1`): at the witnesses and under the hypotheses of
`exists_norm_euclideanField_constrainedMinimizer_mul_mulVec_le` (rs17 (27.13) with its Laplacian
and curl endpoints; the same constants), for every coarse field `B`,
  `‖(H B)(x, ν')‖ ≤ ∑_c C_{H,0} m_c^{-d} e^{-δ_H D(y, r(c))} m_c^{-1} ‖B(c)‖`,
  `‖(H B)(x + e_{μ'}, ν') - (H B)(x, ν')‖ ≤ ∑_c C_{H,1} ℓ(x)⁻¹ m_c^{-d} e^{-δ_H D} m_c^{-1} ‖B(c)‖`,
  `‖(½ C* C H B)(x, ν')‖ ≤ ∑_c C_{H,∂} ℓ(x)⁻² m_c^{-d} e^{-δ_H D} m_c^{-1} ‖B(c)‖`,
  `‖(Δ₁ H B)(x, ν')‖ ≤ ∑_c C_{H,Δ} ℓ(x)⁻² m_c^{-d} e^{-δ_H D} m_c^{-1} ‖B(c)‖`,
`‖B(c)‖` the norm of the colour vector of `B` at the coarse bond `c`, `y` the corner of `x`.
Normalisation: the carrier's `Q` is the line sum; Bałaban's average (CMP 102b (3), linearised) is
the block mean of the line sums, `m^{-d} Q`, with the phase `B' = m^{-d} B` ((154)–(155)), so
`m_c^{-d} ‖B(c)‖ = ‖B'(c)‖` and, as `ℓ(x) ≥ 1`, the right sides are (161)'s
`B₀ ∑_c e^{-δ₀ d(y₁, c)} (L^{j(c)} η)^{-1} |B'(c)|` at `η = 1` (`∂*∂ = ½ C* C` at `U = 1`; it
is not `ΔH`, `D* H ≠ 0` in general). Proof: `H B = (H m)(m⁻¹ B)`
(`mulVec_eq_mul_diagonal_mulVec_diagonal`) and `norm_le_sum_mul_of_rows_diagonal_mulVec` on the
four endpoints of (27.13). -/
theorem exists_norm_euclideanField_constrainedMinimizer_mulVec_le_sum [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ γ c_p δ_p c_g c_K lam lamK ϱ₀ : ℝ, 0 < γ ∧ 1 ≤ c_p ∧ 0 < δ_p ∧ 0 ≤ c_g ∧ 0 ≤ c_K ∧
      0 < lam ∧ 0 < lamK ∧ 1 < ϱ₀ ∧
    ∀ ν μ ϱ t : ℝ, 0 < ν → 4 * ν ≤ lam → 4 * ν ≤ lamK → 0 < μ → 4 * μ ≤ ν → 8 * μ ≤ δ_p →
      μ ≤ t → ϱ₀ ≤ ϱ → Real.log L / (ϱ - 1) ≤ ν →
      ((Fintype.card ι : ℝ) / 2 + 2) * (Real.log L / (ϱ - 1)) ≤ δ_p / 2 →
      ((Fintype.card ι : ℝ) / 2 + 1) * (Real.log L / (ϱ - 1)) ≤ μ / 4 →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      2 * Fintype.card ι * Real.log L ≤ μ / 8 / 2 * (ϱ - 1) → 4 * Fintype.card ι * L ≤ ϱ →
      t ≤ 1 → t ≤ ν / 2 →
      t ≤ γ / (8 * (Real.exp (2 * Fintype.card ι * ν) * (2 * Fintype.card ι + 2 / ν)) *
        (1 + ((c_g * L * layerSumConst (Fintype.card ι) L ν) ^ 2 *
          (c_K * layerSumConst (Fintype.card ι) L ν) +
          a * (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2))) →
      t ≤ √(γ / (8 * (2 * Fintype.card ι * Real.exp 1))) →
      2 * Fintype.card ι * Real.log L ≤ t / 2 / 2 * (ϱ - 1) →
      |1 - (Fintype.card ι : ℝ) / 2| * (Real.log L / (ϱ - 1)) ≤
        min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2 →
      8 * (Real.log L / (ϱ - 1)) ≤ min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2) →
      2 * Fintype.card ι * Real.log L ≤ (min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2 / 2 * (ϱ - 1) →
    ∀ (n : ℕ) [NeZero n] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (o : List ι),
      IsMultiscaleGeometry L k Ω → o.Nodup → (∀ μ, μ ∈ o) → 3 * L ^ k < n →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
        ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) →
    ∀ (κ : Type u) [Fintype κ] [DecidableEq κ] [Nonempty κ],
    ∀ (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (γ' : ℝ), 0 < γ' →
      IsCellAverage L k Ω (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) Q' a γ' →
      IsUnit (cornerGreenSq univ L k Ω 1 Q' a) →
      (∀ l, averageOn univ L k Ω Q' *ᵥ l = 0 ↔
        averageOn univ L k Ω (layerCellSumMatrix o L k Ω 1) *ᵥ l = 0) →
    ∀ B : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
    ∀ (x : ι → ZMod n) (ν' : ι),
      ‖euclideanField (fun b ↦ (constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *ᵥ B)
          ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2)) ∧
    (∀ μ' : ι, ‖euclideanField (fun b ↦ (constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *ᵥ B)
          ⟨b, Or.inl (mem_univ _)⟩)
          (x + Pi.single μ' 1, ν') -
        euclideanField (fun b ↦ (constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *ᵥ B)
          ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (c_p * (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2))) *
          layerSumConst (Fintype.card ι) L (μ / 8))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2))) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1)) *ᵥ
        fun b ↦ (constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *ᵥ B)
          ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2| + a) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2)) ∧
      ‖euclideanField ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (fun μ ↦
          (Pi.single μ 1 : ι → ZMod n)) (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ *
          covariantCurlMatrix (fun μ ↦ (Pi.single μ 1 : ι → ZMod n)) 1) +
        torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *
          (torusDiffMatrix (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))ᴴ) *ᵥ
        fun b ↦ (constrainedMinimizer
          (multiscaleOneFormOperator univ L k Ω 1 Q' (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
          ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *ᵥ B)
          ⟨b, Or.inl (mem_univ _)⟩)
          (x, ν')‖ ≤
      (∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (2 * (L : ℝ) ^ Fintype.card ι * Real.exp (μ / 8 * (4 * Fintype.card ι * L + 4)) *
        (1 + √(Fintype.card ι) * (2 / γ * Real.exp (2 * Fintype.card ι * t)) *
          (c_p * √((L : ℝ) ^ (Fintype.card ι + 4)) * c_K * (c_g * L) *
            layerSumConst (Fintype.card ι) L μ ^ 2 +
            8 * Fintype.card ι * a * Real.exp (2 * μ * (4 * Fintype.card ι * L + 4)) + 1) *
          layerSumConst (Fintype.card ι) L (μ / 2) * √((L : ℝ) ^ (Fintype.card ι + 2)))) *
        (2 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (L : ℝ) ^ |1 - (Fintype.card ι : ℝ) / 2|) * (L : ℝ) ^ 2 *
        (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L
          ((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 2)) *
        (layerScale L k Ω x ^ 2)⁻¹ * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
        Real.exp (-((min (μ / 8)
        (min (t / 2 / 2)
          (t / 2 / (8 * (4 * oneFormLiftConst (Fintype.card ι) + a) *
          (1 + (2 * ((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
            Real.exp (ν * (4 * Fintype.card ι * L + 4))) ^ 2 *
            (2 / γ * Real.exp (2 * Fintype.card ι * t) *
              layerSumConst (Fintype.card ι) L (t / 2))))) / 2)) / 4 *
          layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x)
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * √(∑ i, ‖B (c, i)‖ ^ 2))  := by
  obtain ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₀, H⟩ :=
    exists_norm_euclideanField_constrainedMinimizer_mul_mulVec_le ι hL ha
  refine ⟨γ, c_p, δ_p, c_g, c_K, lam, lamK, ϱ₀, hγ, hcp, hδp, hcg, hcK, hlam, hlamK, hϱ₀,
    fun ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ hcountν hcountμ hϱL ht1 htν ht2 ht3
      hcountt hτ hθH hcH n _ k Ω o hgeom ho ho' h3 hsep κ _ _ _ Q' γ' hγ' hQ hKQ hker B x
      ν' ↦ ?_⟩
  have HH := fun c g hg ↦ H ν μ ϱ t hν hνl hνK hμ hμν hμδ hμt hϱ hθν hθδ hθμ hcountν hcountμ hϱL
    ht1 htν ht2 ht3 hcountt hτ hθH hcH n k Ω o hgeom ho ho' h3 hsep κ Q' γ' hγ' hQ hKQ hker c g hg
    x ν'
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hm : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 :=
    fun c ↦ (pow_pos hL0 _).ne'
  have hs : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ := fun c ↦ by positivity
  rw [mulVec_eq_mul_diagonal_mulVec_diagonal _ hm B]
  generalize constrainedMinimizer (multiscaleOneFormOperator univ L k Ω 1 Q'
    (levelLineSumMatrix univ o L k Ω 1) a)⁻¹
      ((levelLineSumMatrix univ o L k Ω 1).submatrix id Subtype.val) *
    diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ)) = Hm at HH ⊢
  have hadd : ∀ (z : ι → ZMod n) (g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      euclideanField (fun b ↦ (Hm *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') =
        euclideanField (fun b ↦ (Hm *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') +
          euclideanField (fun b ↦ (Hm *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) (z, ν') :=
    fun z g₁ g₂ ↦ by rw [mulVec_add]; rfl
  have haddK : ∀ (K : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
      (g₁ g₂ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      euclideanField (K *ᵥ fun b ↦ (Hm *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') =
        euclideanField (K *ᵥ fun b ↦ (Hm *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') +
          euclideanField (K *ᵥ fun b ↦ (Hm *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩) (x, ν') :=
    fun K g₁ g₂ ↦ by
      have he : (fun b ↦ (Hm *ᵥ (g₁ + g₂)) ⟨b, Or.inl (mem_univ _)⟩) =
          (fun b ↦ (Hm *ᵥ g₁) ⟨b, Or.inl (mem_univ _)⟩) +
            fun b ↦ (Hm *ᵥ g₂) ⟨b, Or.inl (mem_univ _)⟩ := by
        funext b
        simp [mulVec_add]
      rw [he, mulVec_add]
      rfl
  refine ⟨norm_le_sum_mul_of_rows_diagonal_mulVec
    (fun g ↦ euclideanField (fun b ↦ (Hm *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν')) (hadd x) _
    (fun c g hg ↦ (HH c g hg).1) _ hs B, fun μ' ↦ norm_le_sum_mul_of_rows_diagonal_mulVec
    (fun g ↦ euclideanField (fun b ↦ (Hm *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩)
        (x + Pi.single μ' 1, ν') -
      euclideanField (fun b ↦ (Hm *ᵥ g) ⟨b, Or.inl (mem_univ _)⟩) (x, ν'))
    (fun g₁ g₂ ↦ by rw [hadd, hadd]; abel) _ (fun c g hg ↦ (HH c g hg).2.1 μ') _ hs B,
    norm_le_sum_mul_of_rows_diagonal_mulVec _ (haddK _) _ (fun c g hg ↦ (HH c g hg).2.2.1) _ hs B,
    norm_le_sum_mul_of_rows_diagonal_mulVec _ (haddK _) _ (fun c g hg ↦ (HH c g hg).2.2.2.1) _
    hs B⟩

end Uniform

end LatticeGauge.Multiscale
