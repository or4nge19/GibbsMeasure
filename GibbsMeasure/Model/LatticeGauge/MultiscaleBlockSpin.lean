/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleWindow
public import GibbsMeasure.Mathlib.Analysis.Matrix.PenaltySchurWeighted
public import GibbsMeasure.Mathlib.Analysis.Matrix.Order

/-!
# The Gaussian block-spin step at a background field: `1 - T Q' G' Q'* T`, `T² = W`

On the torus with nested domains of blocks, `G' = (Ω₀ (Δ_U + Q'* W Q') Ω₀)⁻¹` is the multiscale
Green function with Dirichlet conditions outside `S = Ω₀` (`multiscaleOperatorOn`), `Q'` an
averaging of the cells read on `S` (`averageOn`), `W = cornerWeight` the weights `a ℓ(c)^{-2-d}`
of the cells, and `cornerGreen = Q' G' Q'*` the coarse operator of T. Bałaban, CMP 99 (1985), 389,
(3.25), with (3.24) at the constant coupling `a_j = a`; at the print's couplings `a_{j+1} = a a_j /
(a L^{-2} + a_j)` (the weights `balabanCellWeight`) the coarse operator is `Q' G' Q'*` with `G'` the
inverse of `Ω₀ (Δ_U + Q'* W Q') Ω₀` at those weights, and the bridge holds there too
(`penaltySchur_laplacianOn_sqrt_balabanCellWeight_mul_averageOn`). The Gaussian block-spin step
`Matrix.penaltySchur` is related to it by an exact identity; the FOUR differences of the two
settings, said first: (1) the penalty of the carrier is the cell-dependent weight `W`, not a scalar,
so the exact relation is at the rescaled average `T Q'`, `T = CFC.sqrt W = diag √W`, and the penalty
`1`; (2) the compression `Ω₀ (Δ_U + Q'* W Q') Ω₀ = Δ_U + Q'* W Q'` needs `S` to contain the corners
of its sites (`multiscaleOperatorOn_eq_add`); (3) the averaging is the cell sum (the block mean of
(3.19) times `ℓ^d`), absorbed in `W`; (4) the coupling `a` on every layer, not the print's `a_j`, in
the statements at `cornerGreen`; the bridge at every weight and at the `a_j` is the last section.
With `⟨u, w⟩ = star u ⬝ᵥ w`:

* `penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn`: **the bridge** —
  `penaltySchur (laplacianOn S U) (T Q') 1 = 1 - T (Q' G' Q'*) T` on a multiscale geometry,
  for every averaging that reads each cell only on its sites, every `S` containing the corners of
  its sites, `a ≥ 0` and every field;
  `sqrt_cornerWeight_mul_penaltySchur_laplacianOn_mul_sqrt_cornerWeight`: in the units of the
  coarse fields, `T D T = W - W (Q' G' Q'*) W`;
* `penaltySchur_laplacianOn_averageOn_of_cellWeight_eq`: under the hypotheses of the bridge
  and for a weight `w` constant on the corners of `S`,
  `penaltySchur (laplacianOn S U) Q' w = w - w² Q' G' Q'*`; its instances
  `penaltySchur_laplacianOn_averageOn_zero` (no blocking, `w = a`) and
  `penaltySchur_laplacianOn_averageOn_const_univ` (one layer of blocks of side `L^k`,
  `w = a L^{-k(2+d)}`), with the witness
  `penaltySchur_laplacianOn_layerCellSumMatrix_fin_one` at every field;
* **from the carrier's bounds to the block-spin step**:
  `norm_penaltySchur_laplacianOn_sub_one_apply_le`, the entries of `D - 1` decay,
  `‖(D - 1)_{ij}‖ ≤ a C e^{-ε d(i, j)}` with the constant of `norm_cornerGreen_apply_le` (the
  constant-coupling instance of `norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le`);
  and
  `re_star_dotProduct_penaltySchur_laplacianOn_le_of_isAveragingKernel`,
  `Re ⟨v, D v⟩ ≤ (1 - (1 - 4 δ - δ²) a c₀) ‖v‖²`, `c₀ = (36^d (4 d (6 + d² ε₀²) + a))⁻¹`, from
  the lower bound of `Q' G' Q'*` for every averaging kernel
  (`sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel`; Bałaban's `Q'_j(U)` is one
  within `δ = 2 d (d + 4 π (d + 1)²) ε₀` on the tori of side `L^K N`, under the plaquette
  hypothesis of `exists_norm_gaugeAverageKernel_sub_le` (`isAveragingKernel_gaugeAverageKernel`));
* **at every cell weight and at Bałaban's running couplings**:
  `penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn` (every weight `W ≥ 0`, with
  `G'_W = (Ω₀ (Δ_U + Q'* W Q') Ω₀)⁻¹`) and its instance
  `penaltySchur_laplacianOn_sqrt_balabanCellWeight_mul_averageOn` at the print's couplings `a_j`
  of (3.24); `re_star_dotProduct_averageOn_inv_multiscaleOperatorW_mulVec_le`,
  `re_star_dotProduct_averageOn_inv_balabanCellWeight_mulVec_le`:
  `Re ⟨f, Q' G' Q'* f⟩ ≤ ∑ ℓ_i^{2+d} a_{j(i)}⁻¹ ‖f i‖²`; the witness
  `balabanCellWeight_two_and_penaltySchur_laplacianOn_fin_one` at a cell of coupling `4 a / 5`;
* **the entries at every cell weight and at the running couplings**:
  `norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le` (the entries of
  `Q' G'_W Q'*` for `a₀ ℓ^{-2-d} ≤ W ≤ a₁ ℓ^{-2-d}`, in `MultiscaleCoarse`, of which
  `norm_cornerGreen_apply_le` is the instance `W = cellWeight a`),
  `norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le` and its instance
  `norm_penaltySchur_laplacianOn_sqrt_balabanCellWeight_sub_one_apply_le` at the couplings
  `a_j`: `‖(D - 1)_{ij}‖ ≤ a C e^{-ε d(i, j)}`; the hypotheses hold at the flat field
  (`exists_isCellAverage_layerCellSumMatrix_one_and_multiscaleError_lt_one`);
* **from the block-spin step to the carrier**: `re_star_dotProduct_cornerGreen_mulVec_le`,
  `Re ⟨f, Q' G' Q'* f⟩ ≤ ∑ ℓ_i^{2+d} a⁻¹ ‖f i‖²` for `a > 0`, every field and every averaging
  reading the cells on their sites, and every `S` containing the corners of its sites, from
  `D ≥ 0`
  (`Matrix.PosSemidef.penaltySchur`).

No new definition: `T` is Mathlib's `CFC.sqrt` of the cell weights (`sqrt_cornerWeight`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder MatrixOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The square root of the cell weights** on the coarse indices: Mathlib's `CFC.sqrt` of
`W = cornerWeight` is the diagonal `T = diag √(a ℓ(c)^{-2-d})` for `a ≥ 0`
(`Matrix.sqrt_diagonal`). -/
theorem sqrt_cornerWeight (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    {a : ℝ} (ha : 0 ≤ a) :
    CFC.sqrt (cornerWeight (κ := κ) S L k Ω a) =
      diagonal fun i ↦ ((Real.sqrt (cellWeight L k Ω a i.1.1) : ℝ) : ℂ) :=
  Matrix.sqrt_diagonal (d := fun i : CornerIndex L k Ω S κ ↦ cellWeight L k Ω a i.1.1)
    fun _ ↦ cellWeight_nonneg ha _

/-- `T = CFC.sqrt W` is self-adjoint at every `a`: `Tᴴ = T`. -/
theorem conjTranspose_sqrt_cornerWeight (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) :
    (CFC.sqrt (cornerWeight (κ := κ) S L k Ω a))ᴴ = CFC.sqrt (cornerWeight S L k Ω a) := by
  rw [← star_eq_conjTranspose]
  exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq

/-- `T T = W` for `a ≥ 0`. -/
theorem sqrt_cornerWeight_mul_self (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) {a : ℝ} (ha : 0 ≤ a) :
    CFC.sqrt (cornerWeight (κ := κ) S L k Ω a) * CFC.sqrt (cornerWeight S L k Ω a) =
      cornerWeight S L k Ω a := by
  refine CFC.sqrt_mul_sqrt_self _ ?_
  rw [nonneg_iff_posSemidef, cornerWeight, posSemidef_diagonal_iff]
  exact fun i ↦ Complex.zero_le_real.2 (cellWeight_nonneg ha _)

/-- The entries of `T v`: `(T v) i = √(a ℓ_i^{-2-d}) v i` for `a ≥ 0`. -/
theorem sqrt_cornerWeight_mulVec_apply (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) {a : ℝ} (ha : 0 ≤ a) (v : CornerIndex L k Ω S κ → ℂ)
    (i : CornerIndex L k Ω S κ) :
    (CFC.sqrt (cornerWeight S L k Ω a) *ᵥ v) i =
      ((Real.sqrt (cellWeight L k Ω a i.1.1) : ℝ) : ℂ) * v i := by
  rw [sqrt_cornerWeight S L k Ω ha, mulVec_diagonal]

/-- The Dirichlet Laplacian is positive semidefinite: it is `Xᴴ X`
(`laplacianOn_eq_conjTranspose_mul`, Mathlib's `posSemidef_conjTranspose_mul_self`). -/
theorem posSemidef_laplacianOn (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    (laplacianOn S U).PosSemidef := by
  rw [laplacianOn_eq_conjTranspose_mul]
  exact posSemidef_conjTranspose_mul_self _

variable {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **The Gaussian block-spin step at a background field is the coarse operator of T. Bałaban's
multiscale Green function** (CMP 99 (1985), 389, (3.25), with (3.24) at the constant coupling
`a_j = a`): for an averaging `Q'` that reads
each cell only on its sites, Dirichlet conditions outside a set `S` containing the corners of its
sites, `a ≥ 0` and every field `U`, with `T = diag √(a ℓ^{-2-d})` on the coarse indices,
`penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1 = 1 - T (Q' G' Q'*) T`, `G' = (Ω₀ (Δ_U + Q'* W Q') Ω₀)⁻¹`. -/
theorem penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (ha : 0 ≤ a) :
    penaltySchur (laplacianOn S U) (CFC.sqrt (cornerWeight S L k Ω a) * averageOn S L k Ω Q) 1 =
      1 - CFC.sqrt (cornerWeight S L k Ω a) * cornerGreen S L k Ω U Q a *
        CFC.sqrt (cornerWeight S L k Ω a) := by
  have hT : (CFC.sqrt (cornerWeight S L k Ω a))ᴴ * CFC.sqrt (cornerWeight S L k Ω a) =
      cornerWeight (κ := κ) S L k Ω a := by
    rw [conjTranspose_sqrt_cornerWeight, sqrt_cornerWeight_mul_self S L k Ω ha]
  rw [Matrix.penaltySchur_mul_one _ hT,
    ← multiscaleOperatorOn_eq_add (U := U) (a := a) hgeom hsupp S hS,
    conjTranspose_sqrt_cornerWeight]
  rfl

/-- **The bridge in the units of the coarse fields**: `T D T = W - W (Q' G' Q'*) W`,
`D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1`, `W = T T = cornerWeight`. -/
theorem sqrt_cornerWeight_mul_penaltySchur_laplacianOn_mul_sqrt_cornerWeight
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (ha : 0 ≤ a) :
    CFC.sqrt (cornerWeight S L k Ω a) * penaltySchur (laplacianOn S U)
        (CFC.sqrt (cornerWeight S L k Ω a) * averageOn S L k Ω Q) 1 *
          CFC.sqrt (cornerWeight S L k Ω a) =
      cornerWeight S L k Ω a -
        cornerWeight S L k Ω a * cornerGreen S L k Ω U Q a * cornerWeight S L k Ω a := by
  rw [penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn hgeom hsupp S hS ha]
  have hTT := sqrt_cornerWeight_mul_self (κ := κ) S L k Ω ha
  generalize CFC.sqrt (cornerWeight (κ := κ) S L k Ω a) = T at hTT ⊢
  rw [← hTT]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]

/-- **The bridge at a constant weight**: under the hypotheses of the bridge, if the cell weight is
`w` on every corner of `S`, then
`penaltySchur (Ω₀ Δ_U Ω₀) Q' w = w - w² Q' G' Q'*`. -/
theorem penaltySchur_laplacianOn_averageOn_of_cellWeight_eq
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {w : ℝ}
    (hw : ∀ i : CornerIndex L k Ω S κ, cellWeight L k Ω a i.1.1 = w) :
    penaltySchur (laplacianOn S U) (averageOn S L k Ω Q) w =
      (w : ℂ) • 1 - (w : ℂ) ^ 2 • cornerGreen S L k Ω U Q a := by
  have hW : cornerWeight (κ := κ) S L k Ω a = (w : ℂ) • 1 := by
    ext i j
    rw [cornerWeight, diagonal_apply, Matrix.smul_apply, Matrix.one_apply, hw]
    split_ifs <;> simp
  have hF : laplacianOn S U + ((w : ℝ) : ℂ) • ((averageOn S L k Ω Q)ᴴ * averageOn S L k Ω Q) =
      multiscaleOperatorOn S L k Ω U Q a := by
    rw [multiscaleOperatorOn_eq_add hgeom hsupp S hS, hW, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul]
  rw [Matrix.penaltySchur_eq_of_add_eq hF]
  rfl

/-- **No blocking**: at depth `k = 0` every cell is a site, the weight is `a`, and for an averaging
that reads each site only at itself and `L ≥ 1`,
`penaltySchur (Ω₀ Δ_U Ω₀) Q' a = a - a² Q' G' Q'*`. -/
theorem penaltySchur_laplacianOn_averageOn_zero (hL : 1 ≤ L)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L 0 Ω y.1 = b.1) (S : Finset (ι → ZMod n)) :
    penaltySchur (laplacianOn S U) (averageOn S L 0 Ω Q) a =
      (a : ℂ) • 1 - (a : ℂ) ^ 2 • cornerGreen S L 0 Ω U Q a := by
  have hl : ∀ x, layer 0 Ω x = 0 := fun x ↦ Nat.eq_zero_of_le_zero (layer_le 0 Ω x)
  have hc : ∀ x, layerCorner L 0 Ω x = x := fun x ↦ by
    ext μ
    simp [layerCorner, hl x, blockCorner]
  refine penaltySchur_laplacianOn_averageOn_of_cellWeight_eq
    ⟨hL, by simp, fun j h1 h2 ↦ absurd h2 (by omega), fun j h1 h2 ↦ absurd h2 (by omega)⟩
    hsupp S (fun x hx ↦ (hc x).symm ▸ hx) fun i ↦ ?_
  rw [cellWeight, layerScale, hl, pow_zero, one_pow, div_one]

/-- **One layer of blocks of side `L^k`** (`Ω j = univ`): the weight is `w = a L^{-k(2+d)}` on
every cell, and under the hypotheses of the bridge
`penaltySchur (Ω₀ Δ_U Ω₀) Q' w = w - w² Q' G' Q'*` (the algebraic shape of J. Dimock's
`Δ_k = a_k - a_k² Q_k G_k Q_kᵀ`, Rev. Math. Phys. 25 (2013), 1330010, §2.2 after (54); there
`a_k` is the running coupling (32), `Q_k` the block mean (29) and the lattice scaled; the map
between the normalisations is not proved here). -/
theorem penaltySchur_laplacianOn_averageOn_const_univ
    (hgeom : IsMultiscaleGeometry L k (fun _ ↦ (univ : Finset (ι → ZMod n))))
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k (fun _ ↦ univ) y.1 = b.1)
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, layerCorner L k (fun _ ↦ univ) x ∈ S) :
    penaltySchur (laplacianOn S U) (averageOn S L k (fun _ ↦ univ) Q)
        (a / ((L : ℝ) ^ k) ^ (2 + Fintype.card ι)) =
      ((a / ((L : ℝ) ^ k) ^ (2 + Fintype.card ι) : ℝ) : ℂ) • 1 -
        ((a / ((L : ℝ) ^ k) ^ (2 + Fintype.card ι) : ℝ) : ℂ) ^ 2 •
          cornerGreen S L k (fun _ ↦ univ) U Q a := by
  have hl : ∀ x, layer k (fun _ ↦ (univ : Finset (ι → ZMod n))) x = k := fun x ↦
    Nat.findGreatest_eq (mem_univ x)
  refine penaltySchur_laplacianOn_averageOn_of_cellWeight_eq hgeom hsupp S hS fun i ↦ ?_
  rw [cellWeight, layerScale, hl]

/-- **Witness of the bridge at every field**: on `(ℤ/2)¹` with blocks of side `2`, one colour and
the axial cell sum `layerCellSumMatrix [0] 2 1 univ U` of an arbitrary field `U`,
`penaltySchur (Δ_U) Q' (a/8) = a/8 - (a/8)² Q' G' Q'*`. -/
theorem penaltySchur_laplacianOn_layerCellSumMatrix_fin_one (a : ℝ)
    (U : LatticeLink (Fin 1 → ZMod 2) (Fin 1) →
      unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) :
    penaltySchur (laplacianOn univ U)
        (averageOn univ 2 1 (fun _ ↦ univ) (layerCellSumMatrix [0] 2 1 (fun _ ↦ univ) U))
        (a / 8) =
      ((a / 8 : ℝ) : ℂ) • 1 - ((a / 8 : ℝ) : ℂ) ^ 2 •
        cornerGreen univ 2 1 (fun _ ↦ univ) U (layerCellSumMatrix [0] 2 1 (fun _ ↦ univ) U) a := by
  have h := penaltySchur_laplacianOn_averageOn_const_univ (a := a) (U := U)
    (Q := layerCellSumMatrix [0] 2 1 (fun _ ↦ univ) U)
    ⟨by norm_num, by norm_num, fun _ _ _ ↦ Finset.Subset.refl _, fun _ _ _ _ _ _ _ ↦ mem_univ _⟩
    (fun _ _ hb ↦ layerCellSumMatrix_apply_ne_zero hb) univ (fun _ _ ↦ mem_univ _)
  have e : a / (((2 : ℕ) : ℝ) ^ 1) ^ (2 + Fintype.card (Fin 1)) = a / 8 := by norm_num
  rw [e] at h
  exact h

/-! ### The carrier's bounds and the block-spin step -/

/-- **The block-spin step at a background field is below its penalty** (from the lower bound of
`Q' G' Q'*` for every averaging kernel within `δ` of the axial transports,
`sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel`): under the hypotheses of
that lower bound and with `S` a union of cells,
`Re ⟨v, D v⟩ ≤ (1 - (1 - 4 δ - δ²) a / (36^d (4 d (6 + d² ε₀²) + a))) ‖v‖²` for
`D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1`, `Q' = cellKernelMatrix M`. -/
theorem re_star_dotProduct_penaltySchur_laplacianOn_le_of_isAveragingKernel
    [LinearOrder ι] [Nonempty ι] {o : List ι} (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {M : (ι → ZMod n) → (ι → ZMod n) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ} {δ : ℝ}
    (hM : IsAveragingKernel o L k Ω U M δ) (hδ : 0 ≤ δ) (hδ1 : 4 * δ + δ ^ 2 ≤ 1)
    (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U (cellKernelMatrix L k Ω M) a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x, layerCorner L k Ω x ∈ S → x ∈ S)
    (hS' : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (v : CornerIndex L k Ω S κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (penaltySchur (laplacianOn S U)
        (CFC.sqrt (cornerWeight S L k Ω a) * averageOn S L k Ω (cellKernelMatrix L k Ω M)) 1 *ᵥ
          v)) ≤
      (1 - (1 - 4 * δ - δ ^ 2) * a / (36 ^ Fintype.card ι *
        (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a))) *
        RCLike.re (star v ⬝ᵥ v) := by
  set C₀ := 36 ^ Fintype.card ι * (4 * Fintype.card ι * (6 + Fintype.card ι ^ 2 * ε₀ ^ 2) + a)
    with hC₀
  have hlow := sum_div_mul_norm_sq_le_re_cornerGreen_of_isAveragingKernel hgeom ho ho' hε₀ hU hM
    hδ hδ1 ha hγ hQ S hS (CFC.sqrt (cornerWeight S L k Ω a) *ᵥ v)
  have hTv : ∀ i : CornerIndex L k Ω S κ, (1 - 4 * δ - δ ^ 2) *
      (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2) / C₀) *
        ‖(CFC.sqrt (cornerWeight S L k Ω a) *ᵥ v) i‖ ^ 2 =
      (1 - 4 * δ - δ ^ 2) * a / C₀ * ‖v i‖ ^ 2 := fun i ↦ by
    have hℓ : layerScale L k Ω i.1.1 ^ (2 + Fintype.card ι) ≠ 0 :=
      pow_ne_zero _ (layerScale_pos hgeom.one_le _).ne'
    rw [sqrt_cornerWeight_mulVec_apply S L k Ω ha.le, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (cellWeight_nonneg ha.le _),
      cellWeight, add_comm (Fintype.card ι) 2]
    field_simp
  rw [Finset.sum_congr rfl fun i _ ↦ hTv i, ← Finset.mul_sum] at hlow
  rw [penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn hgeom hQ.supp S hS' ha.le,
    Matrix.re_star_dotProduct_one_sub_mul_mul_mulVec (conjTranspose_sqrt_cornerWeight S L k Ω a),
    re_star_dotProduct_self]
  have e : (1 - (1 - 4 * δ - δ ^ 2) * a / C₀) * ∑ i, ‖v i‖ ^ 2 =
      ∑ i, ‖v i‖ ^ 2 - (1 - 4 * δ - δ ^ 2) * a / C₀ * ∑ i, ‖v i‖ ^ 2 := by ring
  rw [e]
  linarith

/-- **The upper bound of `Q' G' Q'*` from the block-spin step**: the coarse operator of the
nonnegative Hermitian `Ω₀ Δ_U Ω₀` is nonnegative
(`Matrix.PosSemidef.penaltySchur`), so for `a > 0`, every averaging that reads
each cell only on its sites, `S` containing the corners of its sites and every field,
`Re ⟨f, Q' G' Q'* f⟩ ≤ ∑ ℓ_i^{2+d} a⁻¹ ‖f i‖²` (with the carrier's lower bound, `Q' G' Q'*` is
comparable to `ℓ^{d+2}`). -/
theorem re_star_dotProduct_cornerGreen_mulVec_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (ha : 0 < a) (f : CornerIndex L k Ω S κ → ℂ) :
    RCLike.re (star f ⬝ᵥ (cornerGreen S L k Ω U Q a *ᵥ f)) ≤
      ∑ i, layerScale L k Ω i.1.1 ^ (2 + Fintype.card ι) / a * ‖f i‖ ^ 2 := by
  have hw : ∀ i : CornerIndex L k Ω S κ, 0 < cellWeight L k Ω a i.1.1 := fun i ↦
    div_pos ha (pow_pos (layerScale_pos hgeom.one_le _) _)
  have hTv : CFC.sqrt (cornerWeight S L k Ω a) *ᵥ
      (fun i ↦ (((Real.sqrt (cellWeight L k Ω a i.1.1))⁻¹ : ℝ) : ℂ) * f i) = f := by
    funext i
    rw [sqrt_cornerWeight_mulVec_apply S L k Ω ha.le, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (hw i)).ne', Complex.ofReal_one, one_mul]
  have hv : ∀ i, ‖(((Real.sqrt (cellWeight L k Ω a i.1.1))⁻¹ : ℝ) : ℂ) * f i‖ ^ 2 =
      layerScale L k Ω i.1.1 ^ (2 + Fintype.card ι) / a * ‖f i‖ ^ 2 := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (hw i).le, cellWeight, inv_div]
  have hD := ((posSemidef_laplacianOn S U).penaltySchur
    (CFC.sqrt (cornerWeight S L k Ω a) * averageOn S L k Ω Q) zero_le_one).re_dotProduct_nonneg
    (fun i ↦ (((Real.sqrt (cellWeight L k Ω a i.1.1))⁻¹ : ℝ) : ℂ) * f i)
  rw [penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn hgeom hsupp S hS ha.le,
    Matrix.re_star_dotProduct_one_sub_mul_mul_mulVec (conjTranspose_sqrt_cornerWeight S L k Ω a),
    hTv, re_star_dotProduct_self, Finset.sum_congr rfl fun i _ ↦ hv i] at hD
  linarith

/-! ### The bridge at every cell weight and at Bałaban's running couplings -/

/-- **The bridge at every cell weight**: for a weight `W ≥ 0` on the corners of `S` (any function
of the cell), under the hypotheses of the bridge and with `T = CFC.sqrt (diag W)` on the coarse
indices, `penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1 = 1 - T (Q' G'_W Q'*) T`,
`G'_W = (Ω₀ (Δ_U + Q'* W Q') Ω₀)⁻¹`. The constant coupling (`cellWeight`) and Bałaban's running
couplings (`balabanCellWeight`) are its instances. -/
theorem penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {W : (ι → ZMod n) → ℝ}
    (hW : ∀ i : CornerIndex L k Ω S κ, 0 ≤ W i.1.1) :
    penaltySchur (laplacianOn S U) (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
        (W i.1.1 : ℂ)) * averageOn S L k Ω Q) 1 =
      1 - CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) *
        (averageOn S L k Ω Q * ((multiscaleOperatorW U Q W).submatrix Subtype.val
          Subtype.val)⁻¹ * (averageOn S L k Ω Q)ᴴ) *
        CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) := by
  have h0 : 0 ≤ (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) := by
    rw [nonneg_iff_posSemidef, posSemidef_diagonal_iff]
    exact fun i ↦ Complex.zero_le_real.2 (hW i)
  rw [Matrix.penaltySchur_sqrt_mul_one _ h0,
    ← submatrix_multiscaleOperatorW_eq_add (U := U) W hgeom hsupp S hS]

/-- **The bridge at Bałaban's running couplings** (T. Bałaban, CMP 99 (1985), 389, (3.24)-(3.25)
at the print's couplings `a_0 = a_1 = a`, `a_{j+1} = a a_j / (a L^{-2} + a_j)`,
`balabanCoupling`, and the weights `a_j ℓ(c)^{-2-d}` of the cells of layer `j`,
`balabanCellWeight`; the differences (1)-(3) of the module header stand): for `a > 0`, under the
hypotheses of the bridge, with `T = CFC.sqrt (diag (a_j ℓ^{-2-d}))` and
`G' = (Ω₀ Δ'_a Ω₀)⁻¹` at the couplings `a_j`,
`penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1 = 1 - T (Q' G' Q'*) T`. -/
theorem penaltySchur_laplacianOn_sqrt_balabanCellWeight_mul_averageOn
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (ha : 0 < a) :
    penaltySchur (laplacianOn S U) (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
        (balabanCellWeight L k Ω a i.1.1 : ℂ)) * averageOn S L k Ω Q) 1 =
      1 - CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
          (balabanCellWeight L k Ω a i.1.1 : ℂ)) *
        (averageOn S L k Ω Q * ((multiscaleOperatorW U Q (balabanCellWeight L k Ω a)).submatrix
          Subtype.val Subtype.val)⁻¹ * (averageOn S L k Ω Q)ᴴ) *
        CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
          (balabanCellWeight L k Ω a i.1.1 : ℂ)) :=
  penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn hgeom hsupp S hS fun _ ↦
    cellWeight_nonneg (balabanCoupling_pos ha _).le _

/-- **The upper bound of `Q' G'_W Q'*` at every positive cell weight**, from `D ≥ 0`
(`Matrix.PosSemidef.penaltySchur`): under the hypotheses of the bridge and for `W > 0` on the
corners of `S`, `Re ⟨f, Q' G'_W Q'* f⟩ ≤ ∑ W_i⁻¹ ‖f i‖²`, at every field. -/
theorem re_star_dotProduct_averageOn_inv_multiscaleOperatorW_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {W : (ι → ZMod n) → ℝ}
    (hW : ∀ i : CornerIndex L k Ω S κ, 0 < W i.1.1) (f : CornerIndex L k Ω S κ → ℂ) :
    RCLike.re (star f ⬝ᵥ ((averageOn S L k Ω Q * ((multiscaleOperatorW U Q W).submatrix
        Subtype.val Subtype.val)⁻¹ * (averageOn S L k Ω Q)ᴴ) *ᵥ f)) ≤
      ∑ i, (W i.1.1)⁻¹ * ‖f i‖ ^ 2 := by
  have hT : CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) =
      diagonal fun i ↦ ((Real.sqrt (W i.1.1) : ℝ) : ℂ) :=
    Matrix.sqrt_diagonal (d := fun i : CornerIndex L k Ω S κ ↦ W i.1.1) fun i ↦ (hW i).le
  have hsa : (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)))ᴴ =
      CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) := by
    rw [← star_eq_conjTranspose]
    exact (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq
  have hTv : CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) *ᵥ
      (fun i ↦ (((Real.sqrt (W i.1.1))⁻¹ : ℝ) : ℂ) * f i) = f := by
    funext i
    rw [hT, mulVec_diagonal, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (Real.sqrt_pos.2 (hW i)).ne', Complex.ofReal_one, one_mul]
  have hv : ∀ i, ‖(((Real.sqrt (W i.1.1))⁻¹ : ℝ) : ℂ) * f i‖ ^ 2 =
      (W i.1.1)⁻¹ * ‖f i‖ ^ 2 := fun i ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt (hW i).le]
  have hD := ((posSemidef_laplacianOn S U).penaltySchur
    (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) * averageOn S L k Ω Q)
    zero_le_one).re_dotProduct_nonneg (fun i ↦ (((Real.sqrt (W i.1.1))⁻¹ : ℝ) : ℂ) * f i)
  rw [penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn hgeom hsupp S hS fun i ↦ (hW i).le,
    Matrix.re_star_dotProduct_one_sub_mul_mul_mulVec hsa, hTv,
    re_star_dotProduct_self, Finset.sum_congr rfl fun i _ ↦ hv i] at hD
  linarith

/-- **The upper bound of `Q' G' Q'*` at Bałaban's running couplings**: for `a > 0`, under the
hypotheses of the bridge, `Re ⟨f, Q' G' Q'* f⟩ ≤ ∑ ℓ_i^{2+d} a_{j(i)}⁻¹ ‖f i‖²` with `G'` of (3.24)
at the couplings `a_j`, `j(i)` the layer of the cell of `i`, at every field. -/
theorem re_star_dotProduct_averageOn_inv_balabanCellWeight_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (S : Finset (ι → ZMod n))
    (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) (ha : 0 < a) (f : CornerIndex L k Ω S κ → ℂ) :
    RCLike.re (star f ⬝ᵥ ((averageOn S L k Ω Q *
        ((multiscaleOperatorW U Q (balabanCellWeight L k Ω a)).submatrix Subtype.val
          Subtype.val)⁻¹ * (averageOn S L k Ω Q)ᴴ) *ᵥ f)) ≤
      ∑ i, layerScale L k Ω i.1.1 ^ (2 + Fintype.card ι) /
        balabanCoupling a L (layer k Ω i.1.1) * ‖f i‖ ^ 2 := by
  have h := re_star_dotProduct_averageOn_inv_multiscaleOperatorW_mulVec_le (U := U) hgeom hsupp S
    hS (W := balabanCellWeight L k Ω a)
    (fun i ↦ div_pos (balabanCoupling_pos ha _) (pow_pos (layerScale_pos hgeom.one_le _) _)) f
  refine h.trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [balabanCellWeight, cellWeight, inv_div]

/-- **Witness of the bridge at a running coupling**: on `(ℤ/4)¹` with two layers of blocks of
side `2` (`Ω j = univ`, depth `2`), one colour and the axial cell sum, every cell has Bałaban's
coupling `a_2 = 4 a / 5` (not `a`) and the bridge at the running couplings holds at every field
`U` and every `a > 0`. -/
theorem balabanCellWeight_two_and_penaltySchur_laplacianOn_fin_one {a : ℝ} (ha : 0 < a)
    (U : LatticeLink (Fin 1 → ZMod 4) (Fin 1) →
      unitary (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin 1))) :
    (∀ x, balabanCellWeight 2 2 (fun _ ↦ (univ : Finset (Fin 1 → ZMod 4))) a x =
      4 * a / 5 / 64) ∧
    penaltySchur (laplacianOn univ U) (CFC.sqrt (diagonal fun i :
        CornerIndex 2 2 (fun _ ↦ univ) (univ : Finset (Fin 1 → ZMod 4)) (Fin 1) ↦
          (balabanCellWeight 2 2 (fun _ ↦ univ) a i.1.1 : ℂ)) *
        averageOn univ 2 2 (fun _ ↦ univ) (layerCellSumMatrix [0] 2 2 (fun _ ↦ univ) U)) 1 =
      1 - CFC.sqrt (diagonal fun i :
          CornerIndex 2 2 (fun _ ↦ univ) (univ : Finset (Fin 1 → ZMod 4)) (Fin 1) ↦
            (balabanCellWeight 2 2 (fun _ ↦ univ) a i.1.1 : ℂ)) *
        (averageOn univ 2 2 (fun _ ↦ univ) (layerCellSumMatrix [0] 2 2 (fun _ ↦ univ) U) *
          ((multiscaleOperatorW U (layerCellSumMatrix [0] 2 2 (fun _ ↦ univ) U)
            (balabanCellWeight 2 2 (fun _ ↦ univ) a)).submatrix Subtype.val Subtype.val)⁻¹ *
          (averageOn univ 2 2 (fun _ ↦ univ) (layerCellSumMatrix [0] 2 2 (fun _ ↦ univ) U))ᴴ) *
        CFC.sqrt (diagonal fun i :
          CornerIndex 2 2 (fun _ ↦ univ) (univ : Finset (Fin 1 → ZMod 4)) (Fin 1) ↦
            (balabanCellWeight 2 2 (fun _ ↦ univ) a i.1.1 : ℂ)) := by
  refine ⟨fun x ↦ ?_, penaltySchur_laplacianOn_sqrt_balabanCellWeight_mul_averageOn
    ⟨by norm_num, by norm_num, fun _ _ _ ↦ Finset.Subset.refl _, fun _ _ _ _ _ _ _ ↦ mem_univ _⟩
    (fun _ _ hb ↦ layerCellSumMatrix_apply_ne_zero hb) univ (fun _ _ ↦ mem_univ _) ha⟩
  have hl : layer 2 (fun _ ↦ (univ : Finset (Fin 1 → ZMod 4))) x = 2 :=
    Nat.findGreatest_eq (mem_univ x)
  rw [balabanCellWeight, cellWeight, layerScale, hl, balabanCoupling_add_two]
  have h1 : balabanCoupling a 2 1 = a := rfl
  rw [h1]
  have ha' : a ≠ 0 := ha.ne'
  field_simp
  norm_num

/-! ### The entries at every cell weight and at Bałaban's running couplings -/

/-- **The entries of the block-spin step decay at every cell weight between two couplings**: for
`a₀ ℓ^{-2-d} ≤ W ≤ a₁ ℓ^{-2-d}`, under the hypotheses of
`norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le` and with `S` containing
the corners of its sites, `‖(D - 1)_{ij}‖ ≤ a₁ (1 - s)⁻¹ e^{4 d ε} (#κ / γ) e^{-ε d(i, j)}` for
`D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1`, `T = CFC.sqrt (diag W)`, uniformly in `n`, `k`, the
domains, `S`, `W` and `U`. -/
theorem norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(penaltySchur (laplacianOn S U) (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
        (W i.1.1 : ℂ)) * averageOn S L k Ω Q) 1 - 1) i j‖ ≤
      a₁ * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
  have hL0 : 0 < L := hgeom.one_le
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ :=
    ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have h := norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le hgeom ha₀ hγ hQ
    hW₀ hW₁ S hε hs i j
  have key : ∀ c : CornerIndex L k Ω S κ, Real.sqrt (W c.1.1) *
      Real.sqrt (layerScale L k Ω c.1.1 ^ (Fintype.card ι + 2)) ≤ Real.sqrt a₁ := fun c ↦ by
    rw [← Real.sqrt_mul (hW0 _)]
    refine Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (hW₁ c.1.1)
      (pow_nonneg (layerScale_pos hL0 _).le _)).trans (le_of_eq ?_))
    rw [cellWeight, add_comm (Fintype.card ι) 2,
      div_mul_cancel₀ _ (pow_ne_zero _ (layerScale_pos hL0 _).ne')]
  have hs1 : 0 ≤ (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ :=
    inv_nonneg.2 (by linarith)
  have hsqrt : CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦ (W i.1.1 : ℂ)) =
      diagonal fun i ↦ ((Real.sqrt (W i.1.1) : ℝ) : ℂ) :=
    Matrix.sqrt_diagonal (d := fun i : CornerIndex L k Ω S κ ↦ W i.1.1) fun i ↦ hW0 i.1.1
  rw [penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn hgeom hQ.supp S hS (W := W)
      (fun i ↦ hW0 i.1.1),
    sub_sub_cancel_left, Matrix.neg_apply, norm_neg, hsqrt, mul_diagonal, diagonal_mul,
    norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  set C := (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ *
    Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)
  set E := Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1))
  have hCE : 0 ≤ C * E := mul_nonneg (mul_nonneg (mul_nonneg hs1 (Real.exp_pos _).le)
    (div_nonneg (Nat.cast_nonneg _) hγ.le)) (Real.exp_pos _).le
  calc Real.sqrt (W i.1.1) * ‖(averageOn S L k Ω Q *
          ((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val)⁻¹ *
          (averageOn S L k Ω Q)ᴴ :
            Matrix (CornerIndex L k Ω S κ) (CornerIndex L k Ω S κ) ℂ) i j‖ *
        Real.sqrt (W j.1.1)
      ≤ Real.sqrt (W i.1.1) *
          (C * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2)) * E) *
          Real.sqrt (W j.1.1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
          (Real.sqrt_nonneg _)
    _ = (Real.sqrt (W i.1.1) * Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 2))) *
        (Real.sqrt (W j.1.1) * Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 2))) *
          (C * E) := by ring
    _ ≤ Real.sqrt a₁ * Real.sqrt a₁ * (C * E) :=
        mul_le_mul_of_nonneg_right (mul_le_mul (key i) (key j)
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)) hCE
    _ = a₁ * C * E := by
        rw [Real.mul_self_sqrt ha₁]
        ring

/-- **The entries of the block-spin step at a background field decay** (the constant coupling
`W = cellWeight a` of `norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le`, `T` the
square root of `cornerWeight`): for an averaging of the cells with lower bound `γ > 0`,
`a ≥ 0`, `S` containing the corners of its sites, `ε ≥ 0` and `s = multiscaleError < 1`,
`‖(D - 1)_{ij}‖ ≤ a (1 - s)⁻¹ e^{4 d ε} (#κ / γ) e^{-ε d(i, j)}` for
`D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1`, uniformly in `n`, `k`, the domains, `S` and `U`. -/
theorem norm_penaltySchur_laplacianOn_sub_one_apply_le (hgeom : IsMultiscaleGeometry L k Ω)
    (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ) (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(penaltySchur (laplacianOn S U) (CFC.sqrt (cornerWeight S L k Ω a) * averageOn S L k Ω Q) 1 -
        1) i j‖ ≤
      a * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) :=
  norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le hgeom ha hγ hQ
    (W := cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S hS hε hs i j

/-- **The entries of the block-spin step decay at Bałaban's running couplings** (the coarse
operator of T. Bałaban, CMP 99 (1985), 389, (3.24)-(3.25) at the print's couplings `a_j`,
`balabanCellWeight`; the differences (1)-(3) of the module header stand; NO PRINTED COUNTERPART
for the block-spin step): for `a > 0`, an averaging of the cells with lower bound `γ > 0` at the
coupling `a (1 - L⁻²)`, `S` containing the corners of its sites, `ε ≥ 0` and
`s = multiscaleError < 1` at `a`, `‖(D - 1)_{ij}‖ ≤ a (1 - s)⁻¹ e^{4 d ε} (#κ / γ) e^{-ε d(i, j)}`
for `D = penaltySchur (Ω₀ Δ_U Ω₀) (T Q') 1`, `T = CFC.sqrt (diag (a_j ℓ^{-2-d}))`. -/
theorem norm_penaltySchur_laplacianOn_sqrt_balabanCellWeight_sub_one_apply_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q (a * (1 - 1 / (L : ℝ) ^ 2)) γ)
    (S : Finset (ι → ZMod n)) (hS : ∀ x ∈ S, layerCorner L k Ω x ∈ S) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    (i j : CornerIndex L k Ω S κ) :
    ‖(penaltySchur (laplacianOn S U) (CFC.sqrt (diagonal fun i : CornerIndex L k Ω S κ ↦
        (balabanCellWeight L k Ω a i.1.1 : ℂ)) * averageOn S L k Ω Q) 1 - 1) i j‖ ≤
      a * ((1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ *
        Real.exp (4 * Fintype.card ι * ε) * (Fintype.card κ / γ)) *
        Real.exp (-(ε * layerDist 𝕋 (L : ℝ) k Ω i.1.1 j.1.1)) := by
  have hL := hgeom.one_le
  have hq : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast hL)
  exact norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le hgeom
    (mul_nonneg ha.le (by linarith)) hγ hQ (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).1)
    (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).2) S hS hε hs i j

/-- **Witness of the hypotheses of the decay at the running couplings**: at the flat field, for
the axial cell sum, one colour, every multiscale geometry with `L ≥ 2` and every `a > 0`, there
are `γ > 0` and `ε > 0` with the cell average bound at the coupling `a (1 - L⁻²)` and
`multiscaleError < 1` at `a`. -/
theorem exists_isCellAverage_layerCellSumMatrix_one_and_multiscaleError_lt_one
    {ι' : Type*} [Fintype ι'] [LinearOrder ι'] [Nonempty ι'] {n' : ℕ} [NeZero n'] {L k : ℕ}
    {Ω : ℕ → Finset (ι' → ZMod n')} (hgeom : IsMultiscaleGeometry L k Ω) (hL : 2 ≤ L) {a : ℝ}
    (ha : 0 < a) :
    ∃ γ > 0, ∃ ε > 0, IsCellAverage L k Ω 1
        (layerCellSumMatrix (κ := Unit) (univ : Finset ι').toList L k Ω 1)
        (a * (1 - 1 / (L : ℝ) ^ 2)) γ ∧
      multiscaleError (Fintype.card ι') (Fintype.card Unit) a γ ε < 1 := by
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hq : 1 / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ hL1 two_ne_zero
  have ha' : 0 < a * (1 - 1 / (L : ℝ) ^ 2) := mul_pos ha (by linarith)
  obtain ⟨ε, hε, -, hs⟩ := exists_multiscaleError_lt_one (Fintype.card ι') (Fintype.card Unit) a
    (cellBound (Fintype.card ι') (1 / 2) (a * (1 - 1 / (L : ℝ) ^ 2)) 0)
  exact ⟨_, cellBound_one_pos (ι := ι') ha', ε, hε,
    isCellAverage_layerCellSumMatrix_one hgeom ha'.le, hs⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.sqrt_cornerWeight' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sqrt_cornerWeight

/-- info:
'LatticeGauge.Multiscale.conjTranspose_sqrt_cornerWeight' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.conjTranspose_sqrt_cornerWeight

/-- info:
'LatticeGauge.Multiscale.sqrt_cornerWeight_mul_self' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sqrt_cornerWeight_mul_self

/-- info:
'LatticeGauge.Multiscale.sqrt_cornerWeight_mulVec_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sqrt_cornerWeight_mulVec_apply

/-- info:
'LatticeGauge.Multiscale.posSemidef_laplacianOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.posSemidef_laplacianOn

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_sqrt_cornerWeight_mul_averageOn

/-- info:
'LatticeGauge.Multiscale.sqrt_cornerWeight_mul_penaltySchur_laplacianOn_mul_sqrt_cornerWeight'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sqrt_cornerWeight_mul_penaltySchur_laplacianOn_mul_sqrt_cornerWeight

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_averageOn_of_cellWeight_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_averageOn_of_cellWeight_eq

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_averageOn_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_averageOn_zero

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_averageOn_const_univ' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_averageOn_const_univ

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_layerCellSumMatrix_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_layerCellSumMatrix_fin_one

/-- info:
'LatticeGauge.Multiscale.norm_penaltySchur_laplacianOn_sub_one_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_penaltySchur_laplacianOn_sub_one_apply_le

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_penaltySchur_laplacianOn_le_of_isAveragingKernel'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_penaltySchur_laplacianOn_le_of_isAveragingKernel

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_cornerGreen_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_star_dotProduct_cornerGreen_mulVec_le

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_sqrt_diagonal_mul_averageOn

/-- info:
'LatticeGauge.Multiscale.penaltySchur_laplacianOn_sqrt_balabanCellWeight_mul_averageOn' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.penaltySchur_laplacianOn_sqrt_balabanCellWeight_mul_averageOn

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_averageOn_inv_multiscaleOperatorW_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_star_dotProduct_averageOn_inv_multiscaleOperatorW_mulVec_le

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_averageOn_inv_balabanCellWeight_mulVec_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.re_star_dotProduct_averageOn_inv_balabanCellWeight_mulVec_le

/-- info:
'LatticeGauge.Multiscale.balabanCellWeight_two_and_penaltySchur_laplacianOn_fin_one' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.balabanCellWeight_two_and_penaltySchur_laplacianOn_fin_one

/-- info:
'LatticeGauge.Multiscale.norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_averageOn_mul_inv_multiscaleOperatorW_mul_conjTranspose_apply_le

/-- info:
'LatticeGauge.Multiscale.norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_penaltySchur_laplacianOn_sqrt_diagonal_sub_one_apply_le

/-- info:
'LatticeGauge.Multiscale.norm_penaltySchur_laplacianOn_sqrt_balabanCellWeight_sub_one_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_penaltySchur_laplacianOn_sqrt_balabanCellWeight_sub_one_apply_le

/-- info:
'LatticeGauge.Multiscale.exists_isCellAverage_layerCellSumMatrix_one_and_multiscaleError_lt_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_isCellAverage_layerCellSumMatrix_one_and_multiscaleError_lt_one
