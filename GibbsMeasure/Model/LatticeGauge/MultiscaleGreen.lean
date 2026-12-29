/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Multiscale
public import GibbsMeasure.Model.LatticeGauge.LocalGreen
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted

/-!
# Multiscale covariant Green functions in `L²`

On the fine torus `(ℤ/n)^ι` with nested domains `Ω 1 ⊇ ⋯ ⊇ Ω k`, each a union of blocks of
side `L ^ j` (`LatticeGauge.Multiscale`, bundled in `IsMultiscaleGeometry`), a site `x` lies in
the cell of side `ℓ(x) = L ^ j(x)` of its layer `j(x)` (`layerScale`), with corner
`layerCorner L k Ω x`; the cells of layer `0` are single sites. Fields take values in `ℂ^κ` and
are transported by a unitary gauge field `U` (for `κ = 𝔤 ⊗ ℂ` and the adjoint action this is
`R(U)`). The **multiscale covariant operator** is `B = Dᴴ D + Qᴴ W Q` (`multiscaleOperator`): `D`
the covariant difference along all bonds and `Q` an averaging of the cells, with rows indexed by
the cell corners, weighted on the cell of corner `c` by `W c = a ℓ(c)^{-2-d}` (`cellWeight`).
Restricted to the fields supported on a set `S` of sites it is the operator with Dirichlet
conditions outside `S` (`multiscaleOperatorOn`). This is `Ω₀ (Δ_U + Q'* a Q') Ω₀` of T. Bałaban,
CMP 99 (1985) (3.24), in units of the fine spacing, whose inverse is `G'(U)`. With cell weights `W`
it is `multiscaleOperatorW` (`multiscaleOperator` is its case `W = cellWeight a`, definitionally);
Bałaban's couplings `a_0 = a_1 = a`, `a_{j+1} = a a_j / (a L^{-2} + a_j)` (`balabanCoupling`, in
`[a (1 - L^{-2}), a]`) give the weights `a_j ℓ^{-2-d}` of (3.24) (`balabanCellWeight`).

**The averaging.** The estimates use three properties of `Q`, bundled in `IsCellAverage`: it
reads a cell only on its sites, its entries are at most `1`, and with the covariant energy of the
cell it bounds the field on the cell,
`γ ℓ(c)^{-2} ∑_{cell} ‖v‖² ≤ cellEnergy c v + W c ∑ ‖(Q v)(c, ·)‖²`. The covariant axial cell
sum `layerCellSumMatrix` (transport along the axial contour to the corner) has these properties
with `γ = cellBound d θ a ε₀` when the plaquettes of every cell are within `ε₀ ℓ(c)^{-2}` of `1`
(`isCellAverage_layerCellSumMatrix`, from the Poincaré inequality of one box,
`mul_sum_norm_sq_le_covariantCornerBoxEnergy`). The averagings of this file and of
`GibbsMeasure.Model.LatticeGauge.CellPathAverage` are transported sums over the whole cell,
`ℓ^d` times the transported block mean `Q'` of CMP 99 (3.19), the average of the gauge
transformations in Bałaban's Landau gauge (CMP 99 (1985), 75, (1.27), (1.29)); the restriction to
the block centres (`Abelian.landauProjection`) belongs to the hard constraint (1.14) instead.

**Results.**
* `sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec`: the lower bound
  `∑ γ ℓ(x)^{-2} ‖v x‖² ≤ Re ⟨v, B v⟩`, from the cells.
* `re_dotProduct_multiscaleOperator_exp_conj`: conjugating `B` by `exp (ε ρ)`, `ρ` the layer
  distance to a set (`infLayerDist`, `1`-Lipschitz, moving by at most `ℓ⁻¹` along a bond and
  `2 d` inside a cell), costs at most `multiscaleError · ∑ γ ℓ⁻² ‖v‖²`, of order `ε²`.
* `norm_star_dotProduct_inv_multiscaleOperator_mulVec_le` and
  `norm_star_dotProduct_torusDiff_inv_multiscaleOperator_mulVec_le`: weighted `L²` decay of
  `B⁻¹` and `D B⁻¹` (CMP 99 (3.46), first two bounds, in `L²` between weighted norms
  `∑ ℓ² ‖·‖² / γ`); `...On...` are the same with Dirichlet conditions, with the same constants.
* `norm_star_dotProduct_inv_multiscaleOperatorOn_layerCellSum_mulVec_le`: the decay of `G'(U)`
  for the axial cell sum, uniform in `n`, `k`, the domains, `S` and the field.
* The same, stated once for cell weights `cellWeight a₀ ≤ W ≤ cellWeight a₁` (lower bound at
  `a₀`, conjugation cost at `a₁`): `..._multiscaleOperatorW_...` and, with Dirichlet conditions,
  `..._submatrix_multiscaleOperatorW_...`; the constant-coupling results are their instances
  `a₀ = a₁ = a`, and Bałaban's couplings the instance `a₀ = a (1 - L^{-2})`, `a₁ = a`
  (`balabanCellWeight_mem_Icc`,
  `norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_balabanCellWeight_mulVec_le`).

The proofs are by the weighted Combes–Thomas estimate
(`GibbsMeasure.Mathlib.Analysis.Matrix.CombesThomasWeighted`), not by Fourier analysis, and use
of the averaging only the properties above. Theorem 3.2 is in
`GibbsMeasure.Model.LatticeGauge.MultiscaleCoarse`. Not yet here: the pointwise and Hölder bounds
(3.42)–(3.45), `G' Dᴴ` and `D G' Dᴴ` for the axial instance, and Theorems 3.3–3.4.
-/

@[expose] public section

open Finset Matrix SimpleGraph
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The layer distance on the torus -/

section Distance

variable {L : ℕ}

omit [Fintype ι] [NeZero n] in
theorem torus_connected [Finite ι] : (𝕋 : SimpleGraph (ι → ZMod n)).Connected :=
  addCayley_connected (CubicalCochain.closure_range_single_zmod fun _ : ι ↦ n)

omit [DecidableEq ι] [NeZero n] in
theorem layerCost_nonneg' (x y : ι → ZMod n) : 0 ≤ layerCost (L : ℝ) k Ω x y :=
  layerCost_nonneg (Nat.cast_nonneg L) x y

/-- The **scale of the cell of `x`**: `ℓ(x) = L ^ j(x)`. -/
noncomputable def layerScale (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (x : ι → ZMod n) : ℝ :=
  (L : ℝ) ^ layer k Ω x

omit [DecidableEq ι] [NeZero n] in
theorem layerScale_pos (hL : 0 < L) (x : ι → ZMod n) : 0 < layerScale L k Ω x :=
  pow_pos (Nat.cast_pos.2 hL) _

omit [DecidableEq ι] [NeZero n] in
theorem one_le_layerScale (hL : 1 ≤ L) (x : ι → ZMod n) : 1 ≤ layerScale L k Ω x :=
  one_le_pow₀ (by exact_mod_cast hL)

omit [NeZero n] in
/-- **A bond costs at most the inverse scale of either end.** -/
theorem layerDist_add_single_le (hL : 1 ≤ L) (x : ι → ZMod n) (μ : ι) :
    layerDist 𝕋 (L : ℝ) k Ω x (x + Pi.single μ 1) ≤ (layerScale L k Ω x)⁻¹ ∧
      layerDist 𝕋 (L : ℝ) k Ω x (x + Pi.single μ 1) ≤
        (layerScale L k Ω (x + Pi.single μ 1))⁻¹ := by
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hc : ∀ u v, 0 ≤ layerCost (L : ℝ) k Ω u v := fun u v ↦ layerCost_nonneg' u v
  by_cases hx : x = x + Pi.single μ 1
  · rw [← hx, layerDist, weightedDist_self hc]
    exact ⟨inv_nonneg.2 (layerScale_pos hL x).le,
      inv_nonneg.2 (layerScale_pos hL _).le⟩
  · have hadj : (𝕋 : SimpleGraph (ι → ZMod n)).Adj x (x + Pi.single μ 1) :=
      (addCayley_adj_iff_neg_add_mem _).2 ⟨Ne.symm hx, Or.inl ⟨μ, by simp⟩⟩
    have h := weightedDist_le_of_adj hc hadj
    have hcost : layerCost (L : ℝ) k Ω x (x + Pi.single μ 1) =
        (L : ℝ)⁻¹ ^ max (layer k Ω x) (layer k Ω (x + Pi.single μ 1)) := rfl
    have hinv : ∀ j, j ≤ max (layer k Ω x) (layer k Ω (x + Pi.single μ 1)) →
        (L : ℝ)⁻¹ ^ max (layer k Ω x) (layer k Ω (x + Pi.single μ 1)) ≤ ((L : ℝ) ^ j)⁻¹ :=
      fun j hj ↦ by
        rw [← inv_pow]
        exact pow_le_pow_of_le_one (inv_nonneg.2 (by linarith)) (inv_le_one_of_one_le₀ hL') hj
    refine ⟨h.trans ?_, h.trans ?_⟩
    · rw [hcost]; exact hinv _ (le_max_left _ _)
    · rw [hcost]; exact hinv _ (le_max_right _ _)

/-- The layer distance from the nearest point of a nonempty set `F`. -/
noncomputable def infLayerDist (L : ℕ) (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (F : Finset (ι → ZMod n)) (hF : F.Nonempty) (x : ι → ZMod n) : ℝ :=
  F.inf' hF fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z x

omit [NeZero n] in
theorem infLayerDist_eq_zero {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {x : ι → ZMod n}
    (hx : x ∈ F) : infLayerDist L k Ω F hF x = 0 := by
  have hc : ∀ u v, 0 ≤ layerCost (L : ℝ) k Ω u v := fun u v ↦ layerCost_nonneg' u v
  refine le_antisymm ?_ (le_inf' hF _ fun z _ ↦ layerDist_nonneg (Nat.cast_nonneg L) z x)
  exact (inf'_le _ hx).trans_eq (by rw [layerDist, weightedDist_self hc])

omit [NeZero n] in
theorem infLayerDist_nonneg {F : Finset (ι → ZMod n)} (hF : F.Nonempty) (x : ι → ZMod n) :
    0 ≤ infLayerDist L k Ω F hF x :=
  le_inf' hF _ fun z _ ↦ layerDist_nonneg (Nat.cast_nonneg L) z x

omit [NeZero n] in
/-- **The distance to a set is `1`-Lipschitz** in the layer distance. -/
theorem abs_infLayerDist_sub_infLayerDist_le {F : Finset (ι → ZMod n)} (hF : F.Nonempty)
    (x y : ι → ZMod n) :
    |infLayerDist L k Ω F hF x - infLayerDist L k Ω F hF y| ≤ layerDist 𝕋 (L : ℝ) k Ω x y := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have key : ∀ x y, infLayerDist L k Ω F hF x ≤
      infLayerDist L k Ω F hF y + layerDist 𝕋 (L : ℝ) k Ω y x := fun x y ↦ by
    obtain ⟨z, hz, hzy⟩ := exists_mem_eq_inf' hF fun z ↦ layerDist 𝕋 (L : ℝ) k Ω z y
    calc infLayerDist L k Ω F hF x ≤ layerDist 𝕋 (L : ℝ) k Ω z x := inf'_le _ hz
      _ ≤ layerDist 𝕋 (L : ℝ) k Ω z y + layerDist 𝕋 (L : ℝ) k Ω y x :=
          layerDist_triangle torus_connected hL0 z y x
      _ = infLayerDist L k Ω F hF y + layerDist 𝕋 (L : ℝ) k Ω y x := by
          rw [infLayerDist, hzy]
  rw [abs_le]
  have h1 := key x y
  have h2 := key y x
  rw [layerDist_comm hL0 y x] at h1
  constructor <;> linarith

end Distance

/-! ### The multiscale operator -/

section Operator

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The covariant difference along all bonds of the torus. -/
noncomputable abbrev torusDiffMatrix
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ :=
  covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U

/-- The weight `a ℓ(c)^{-2-d}` of the averaging term on the cell of corner `c`. -/
noncomputable def cellWeight (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ) (c : ι → ZMod n) :
    ℝ :=
  a / layerScale L k Ω c ^ (2 + Fintype.card ι)

/-- **The multiscale covariant operator with cell weights** `B_W = Dᴴ D + Qᴴ W Q` for an averaging
matrix `Q` whose rows are indexed by the cell corners (and colours), with the weight `W c` on the
rows of the cell of corner `c`. With `W c = a_j ℓ(c)^{-2-d}` on the cells of layer `j`, `a_j` the
couplings of T. Bałaban, CMP 99 (1985), 389, (3.24) (`balabanCoupling`), it is `Δ'_a` of (3.24)
for the sum-normalised averaging. -/
noncomputable def multiscaleOperatorW
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (W : (ι → ZMod n) → ℝ) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  (torusDiffMatrix U)ᴴ * torusDiffMatrix U + Qᴴ * diagonal (fun b ↦ ((W b.1 : ℝ) : ℂ)) * Q

/-- **The multiscale covariant operator** `B = Dᴴ D + Qᴴ W Q` for an averaging matrix `Q` whose
rows are indexed by the cell corners (and colours), with the weights `W = cellWeight`: the
constant-coupling case of `multiscaleOperatorW`. -/
noncomputable def multiscaleOperator (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  multiscaleOperatorW U Q (cellWeight L k Ω a)

variable {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ} {W : (ι → ZMod n) → ℝ}

omit [DecidableEq ι] [NeZero n] in
/-- The cell weight is monotone in the coupling. -/
theorem cellWeight_le_cellWeight {a₀ a₁ : ℝ} (h : a₀ ≤ a₁) (c : ι → ZMod n) :
    cellWeight L k Ω a₀ c ≤ cellWeight L k Ω a₁ c :=
  div_le_div_of_nonneg_right h (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)

omit [DecidableEq ι] [NeZero n] in
theorem cellWeight_nonneg (ha : 0 ≤ a) (c : ι → ZMod n) : 0 ≤ cellWeight L k Ω a c :=
  div_nonneg ha (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)

omit [DecidableEq ι] [NeZero n] in
theorem cellWeight_le_cellWeight_iff (hL : 0 < L) {a₀ a₁ : ℝ} (c : ι → ZMod n) :
    cellWeight L k Ω a₀ c ≤ cellWeight L k Ω a₁ c ↔ a₀ ≤ a₁ :=
  div_le_div_iff_of_pos_right (pow_pos (layerScale_pos hL c) _)

/-- **Bałaban's couplings of the averaging terms** (T. Bałaban, CMP 99 (1985), 389, (3.24)):
`a_0 = a_1 = a` and `a_{j+1} = a a_j / (a L^{-2} + a_j)`, the coupling of the cells of layer `j`
in `Δ'_a`. -/
noncomputable def balabanCoupling (a : ℝ) (L : ℕ) : ℕ → ℝ
  | 0 => a
  | 1 => a
  | j + 2 => a * balabanCoupling a L (j + 1) / (a / (L : ℝ) ^ 2 + balabanCoupling a L (j + 1))

theorem balabanCoupling_add_two (a : ℝ) (L j : ℕ) :
    balabanCoupling a L (j + 2) =
      a * balabanCoupling a L (j + 1) / (a / (L : ℝ) ^ 2 + balabanCoupling a L (j + 1)) :=
  rfl

/-- **Bałaban's couplings lie in `[a (1 - L⁻²), a]`**, the fixed point `a (1 - L^{-2})` of the
recursion and its starting value. -/
theorem balabanCoupling_mem_Icc {a : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (j : ℕ) :
    balabanCoupling a L j ∈ Set.Icc (a * (1 - 1 / (L : ℝ) ^ 2)) a := by
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  have hq : 0 < 1 / (L : ℝ) ^ 2 := by positivity
  have hq1 : 1 / (L : ℝ) ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact hL2
  have hbase : a ∈ Set.Icc (a * (1 - 1 / (L : ℝ) ^ 2)) a := ⟨by nlinarith, le_rfl⟩
  have key : ∀ j, balabanCoupling a L (j + 1) ∈ Set.Icc (a * (1 - 1 / (L : ℝ) ^ 2)) a := by
    intro j
    induction j with
    | zero => exact hbase
    | succ j ih =>
      obtain ⟨h0, h1⟩ := ih
      have ht : 0 ≤ balabanCoupling a L (j + 1) :=
        le_trans (mul_nonneg ha.le (by linarith)) h0
      have hden : 0 < a / (L : ℝ) ^ 2 + balabanCoupling a L (j + 1) := by
        have : 0 < a / (L : ℝ) ^ 2 := by positivity
        linarith
      rw [show j + 1 + 1 = j + 2 from rfl, balabanCoupling_add_two, Set.mem_Icc,
        le_div_iff₀ hden, div_le_iff₀ hden]
      have e : a / (L : ℝ) ^ 2 = a * (1 / (L : ℝ) ^ 2) := by ring
      rw [e]
      constructor
      · nlinarith [mul_le_mul_of_nonneg_left h0 (mul_nonneg ha.le hq.le)]
      · nlinarith [mul_pos ha (mul_pos ha hq)]
  cases j with
  | zero => exact hbase
  | succ j => exact key j

theorem balabanCoupling_pos {a : ℝ} (ha : 0 < a) (j : ℕ) : 0 < balabanCoupling a L j := by
  have key : ∀ j, 0 < balabanCoupling a L (j + 1) := by
    intro j
    induction j with
    | zero => exact ha
    | succ j ih =>
      rw [show j + 1 + 1 = j + 2 from rfl, balabanCoupling_add_two]
      positivity
  cases j with
  | zero => exact ha
  | succ j => exact key j

/-- **Bałaban's cell weights** `a_j ℓ(c)^{-2-d}` on the cell of corner `c` of layer `j`
(CMP 99 (1985), 389, (3.24), sum-normalised: `a_j ℓ^{d-2} |mean|² = a_j ℓ^{-2-d} |sum|²`). -/
noncomputable def balabanCellWeight (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (a : ℝ)
    (c : ι → ZMod n) : ℝ :=
  cellWeight L k Ω (balabanCoupling a L (layer k Ω c)) c

omit [DecidableEq ι] [NeZero n] in
/-- **Bałaban's cell weights are those of the couplings `a (1 - L⁻²)` and `a`, up to order**. -/
theorem balabanCellWeight_mem_Icc {a : ℝ} (ha : 0 < a) (hL : 1 ≤ L) (c : ι → ZMod n) :
    balabanCellWeight L k Ω a c ∈
      Set.Icc (cellWeight L k Ω (a * (1 - 1 / (L : ℝ) ^ 2)) c) (cellWeight L k Ω a c) :=
  ⟨cellWeight_le_cellWeight (balabanCoupling_mem_Icc ha hL _).1 c,
    cellWeight_le_cellWeight (balabanCoupling_mem_Icc ha hL _).2 c⟩

theorem isHermitian_multiscaleOperatorW : (multiscaleOperatorW U Q W).IsHermitian := by
  refine (isHermitian_conjTranspose_mul_self _).add (isHermitian_conjTranspose_mul_mul Q ?_)
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext b
  simp

theorem isHermitian_multiscaleOperator :
    (multiscaleOperator L k Ω U Q a).IsHermitian :=
  isHermitian_multiscaleOperatorW

/-- **The quadratic form of the weighted multiscale operator**: the covariant energy plus the
weighted squared averages. -/
theorem re_star_dotProduct_multiscaleOperatorW_mulVec (v : (ι → ZMod n) × κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOperatorW U Q W *ᵥ v)) =
      covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U (euclideanField v) +
        ∑ b, W b.1 * ‖(Q *ᵥ v) b‖ ^ 2 := by
  rw [multiscaleOperatorW, add_mulVec, dotProduct_add, map_add, ← mulVec_mulVec,
    star_dotProduct_conjTranspose_mulVec, re_star_dotProduct_covariantDiffMatrix_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec]
  congr 1
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, map_sum]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mul_left_comm, RCLike.star_def, RCLike.conj_mul, RCLike.re_to_complex,
    Complex.re_ofReal_mul, ← RCLike.ofReal_pow, ← RCLike.re_to_complex, RCLike.ofReal_re]

/-- **The quadratic form of the multiscale operator**: the covariant energy plus the weighted
squared averages. -/
theorem re_star_dotProduct_multiscaleOperator_mulVec (v : (ι → ZMod n) × κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) =
      covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U (euclideanField v) +
        ∑ b, cellWeight L k Ω a b.1 * ‖(Q *ᵥ v) b‖ ^ 2 :=
  re_star_dotProduct_multiscaleOperatorW_mulVec v

/-- The covariant difference is controlled by the weighted multiscale operator for `W ≥ 0`. -/
theorem sum_norm_torusDiffMatrix_mulVec_sq_le_re_multiscaleOperatorW (hW : ∀ c, 0 ≤ W c)
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖(torusDiffMatrix U *ᵥ v) b‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOperatorW U Q W *ᵥ v)) := by
  rw [re_star_dotProduct_multiscaleOperatorW_mulVec, ← re_star_dotProduct_self,
    re_star_dotProduct_covariantDiffMatrix_mulVec]
  have : 0 ≤ ∑ b, W b.1 * ‖(Q *ᵥ v) b‖ ^ 2 :=
    sum_nonneg fun b _ ↦ mul_nonneg (hW b.1) (by positivity)
  linarith

/-- The covariant difference is controlled by the multiscale operator for `a ≥ 0`. -/
theorem sum_norm_torusDiffMatrix_mulVec_sq_le (ha : 0 ≤ a) (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖(torusDiffMatrix U *ᵥ v) b‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) :=
  sum_norm_torusDiffMatrix_mulVec_sq_le_re_multiscaleOperatorW (cellWeight_nonneg ha) v

end Operator

/-! ### The lower bound from the cells -/

section LowerBound

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **The covariant energy of the cell of corner `c`**: the bonds with both ends in the cell. -/
noncomputable def cellEnergy (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (c : ι → ZMod n) (φ : (ι → ZMod n) → H) : ℝ :=
  ∑ x, ∑ μ, if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then
    ‖(U ⟨x, μ⟩ : H →L[ℂ] H) (φ (x + Pi.single μ 1)) - φ x‖ ^ 2 else 0

theorem cellEnergy_nonneg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (c : ι → ZMod n) (φ : (ι → ZMod n) → H) : 0 ≤ cellEnergy L k Ω U c φ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by split_ifs <;> positivity

/-- **The cells share no bond**: their energies add up to at most the covariant energy. -/
theorem sum_cellEnergy_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : LatticeLink (ι → ZMod n) ι → unitary (H →L[ℂ] H))
    (φ : (ι → ZMod n) → H) :
    ∑ c, cellEnergy L k Ω U c φ ≤ covariantEnergy (Pi.single · 1) (fun _ _ ↦ True) U φ := by
  rw [covariantEnergy]
  simp only [cellEnergy, ite_true]
  rw [sum_comm]
  refine sum_le_sum fun x _ ↦ ?_
  rw [sum_comm]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [Fintype.sum_eq_single (layerCorner L k Ω x) fun c hc ↦
    ite_eq_right_iff.2 fun h ↦ absurd h.1.symm hc]
  split_ifs
  · exact le_rfl
  · positivity

/-- **The lower bound from the cells**, for cell weights `W ≥ 0`. Let `Ω j` be nested unions of
blocks of side `L ^ j`. If on every cell of corner `c`,
`γ ℓ(c)^{-2} ∑_{x ∈ cell} ‖v x‖² ≤ cellEnergy c v + W c ∑_i ‖(Q v) (c, i)‖²`, then
`∑_x γ ℓ(x)^{-2} ‖v x‖² ≤ Re ⟨v, B_W v⟩`. -/
theorem sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec (hL : 0 < L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {W : (ι → ZMod n) → ℝ} (hW : ∀ c, 0 ≤ W c) {γ : ℝ}
    (hcell : ∀ v : (ι → ZMod n) × κ → ℂ, ∀ c, layerCorner L k Ω c = c →
      γ / layerScale L k Ω c ^ 2 *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2 ≤
        cellEnergy L k Ω U c (euclideanField v) + W c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2)
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, γ / layerScale L k Ω b.1 ^ 2 * ‖v b‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOperatorW U Q W *ᵥ v)) := by
  set φ := euclideanField v
  have hφ : ∀ x, ‖φ x‖ ^ 2 = ∑ i, ‖v (x, i)‖ ^ 2 := fun x ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    rfl
  have hscale : ∀ x, layerScale L k Ω (layerCorner L k Ω x) = layerScale L k Ω x := fun x ↦ by
    rw [layerScale, layerScale, layer_layerCorner hL hΩ hblock]
  -- regroup by cells
  have h1 : ∑ b, γ / layerScale L k Ω b.1 ^ 2 * ‖v b‖ ^ 2 =
      ∑ c, γ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ← hφ]
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := layerCorner L k Ω)
      (fun _ _ ↦ mem_univ _)]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun x hx ↦ ?_
    rw [mem_filter] at hx
    rw [← hscale x, hx.2]
  have h2 : ∀ c, γ / layerScale L k Ω c ^ 2 *
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2 ≤
        cellEnergy L k Ω U c φ + W c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2 := fun c ↦ by
    by_cases hc : layerCorner L k Ω c = c
    · exact hcell v c hc
    · have hempty : univ.filter (fun x ↦ layerCorner L k Ω x = c) = ∅ := by
        rw [filter_eq_empty_iff]
        intro x _ hx
        apply hc
        rw [← hx, layerCorner_layerCorner hL hΩ hblock]
      rw [hempty, sum_empty, mul_zero]
      exact add_nonneg (cellEnergy_nonneg U c φ)
        (mul_nonneg (hW c) (sum_nonneg fun _ _ ↦ by positivity))
  rw [h1, re_star_dotProduct_multiscaleOperatorW_mulVec]
  calc ∑ c, γ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2
      ≤ ∑ c, (cellEnergy L k Ω U c φ + W c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) :=
        sum_le_sum fun c _ ↦ h2 c
    _ = ∑ c, cellEnergy L k Ω U c φ + ∑ b, W b.1 * ‖(Q *ᵥ v) b‖ ^ 2 := by
        rw [sum_add_distrib, Fintype.sum_prod_type]
        simp only [mul_sum]
    _ ≤ _ := by
        gcongr
        exact sum_cellEnergy_le U φ

/-- **The lower bound from the cells.** Let `Ω j` be nested unions of blocks of side `L ^ j`.
If on every cell of corner `c`,
`γ ℓ(c)^{-2} ∑_{x ∈ cell} ‖v x‖² ≤ cellEnergy c v + W c ∑_i ‖(Q v) (c, i)‖²`, then
`∑_x γ ℓ(x)^{-2} ‖v x‖² ≤ Re ⟨v, B v⟩`. -/
theorem sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperator_mulVec (hL : 0 < L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (ha : 0 ≤ a) {γ : ℝ}
    (hcell : ∀ v : (ι → ZMod n) × κ → ℂ, ∀ c, layerCorner L k Ω c = c →
      γ / layerScale L k Ω c ^ 2 *
          ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2 ≤
        cellEnergy L k Ω U c (euclideanField v) +
          cellWeight L k Ω a c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2)
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, γ / layerScale L k Ω b.1 ^ 2 * ‖v b‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) :=
  sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL hΩ hblock
    (cellWeight_nonneg ha) hcell v

end LowerBound

/-! ### The cells and their sizes -/

section Cells

variable {L : ℕ}

/-- **A cell has `ℓ(c)^d` sites**, `ℓ(c) = L ^ j(c)`, when `L ^ k` divides the side. -/
theorem card_filter_layerCorner_eq (hL : 0 < L) (hLn : L ^ k ∣ n)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    ((univ.filter fun x ↦ layerCorner L k Ω x = c).card : ℝ) =
      layerScale L k Ω c ^ Fintype.card ι := by
  have hfilter : (univ.filter fun x ↦ layerCorner L k Ω x = c) =
      univ.filter fun x ↦ blockCorner L (layer k Ω c) x = blockCorner L (layer k Ω c) c := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact layerCorner_eq_iff hL hΩ hblock hc
  have hdvd : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hLn
  rw [hfilter, card_filter_blockCorner_eq hL hdvd c, layerScale]
  push_cast
  ring

/-- Sites of the same cell are within layer distance `2 d`. -/
theorem layerDist_le_of_layerCorner_eq (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {x y : ι → ZMod n} (h : layerCorner L k Ω x = layerCorner L k Ω y) :
    layerDist 𝕋 (L : ℝ) k Ω x y ≤ 2 * Fintype.card ι := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have h1 := layerDist_layerCorner_le hL hΩ hblock x
  have h2 := layerDist_layerCorner_le hL hΩ hblock y
  rw [h, layerDist_comm hL0] at h1
  have := layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0 x (layerCorner L k Ω y) y
  linarith

end Cells

/-! ### The conjugation cost of the multiscale operator -/

section Cost

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

omit [NeZero n] in
/-- The entries of a Gram matrix: `‖(Dᴴ D) x y‖ ≤ ∑_b ‖D b x‖ ‖D b y‖`. -/
theorem norm_conjTranspose_mul_apply_le {α β : Type*} [Fintype β]
    (D : Matrix β α ℂ) (x y : α) : ‖(Dᴴ * D) x y‖ ≤ ∑ b, ‖D b x‖ * ‖D b y‖ := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun b _ ↦ ?_))
  rw [conjTranspose_apply, norm_mul, norm_star]

/-- **The cost of the covariant Laplacian.** If the weight moves by at most `ε / ℓ` across every
bond, `ℓ` the scale of either end, then
`∑_y (cosh (a x - a y) - 1) ‖(Dᴴ D) x y‖ ≤ d (m + 1)² (ε² / 2) e^{ε² / 2} ℓ(x)^{-2}`. -/
theorem sum_cosh_sub_one_mul_norm_torusDiff_apply_le (hL : 1 ≤ L) {w : (ι → ZMod n) → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε)
    (hbond : ∀ z μ, |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω z ∧
      |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω (z + Pi.single μ 1))
    (x : (ι → ZMod n) × κ) :
    ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ‖((torusDiffMatrix U)ᴴ * torusDiffMatrix U) x y‖ ≤
      Fintype.card ι * (Fintype.card κ + 1) ^ 2 * (ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2)) /
        layerScale L k Ω x.1 ^ 2 := by
  set D := torusDiffMatrix U
  set ℓ := layerScale L k Ω x.1
  have hℓ : 1 ≤ ℓ := one_le_layerScale hL x.1
  have hc0 : 0 ≤ Real.cosh (ε / ℓ) - 1 := by linarith [Real.one_le_cosh (ε / ℓ)]
  -- along a bond the weight moves by at most `ε / ℓ(x)`
  have hpair : ∀ b y, D b x ≠ 0 → D b y ≠ 0 →
      Real.cosh (w x.1 - w y.1) - 1 ≤ Real.cosh (ε / ℓ) - 1 := fun b y hbx hby ↦ by
    have hx := covariantDiffMatrix_apply_ne_zero hbx
    have hy := covariantDiffMatrix_apply_ne_zero hby
    have hb := hbond b.1.1 b.1.2
    have key : |w x.1 - w y.1| ≤ ε / ℓ := by
      rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
      · simp only [sub_self, abs_zero]; exact div_nonneg hε (by linarith)
      · rw [abs_sub_comm]
        have := hb.2
        rwa [show layerScale L k Ω (b.1.1 + Pi.single b.1.2 1) = ℓ by
          simp only [ℓ]; rw [← hx]] at this
      · have := hb.1
        rwa [show layerScale L k Ω b.1.1 = ℓ by simp only [ℓ]; rw [← hx]] at this
      · simp only [sub_self, abs_zero]; exact div_nonneg hε (by linarith)
    have : Real.cosh (w x.1 - w y.1) ≤ Real.cosh (ε / ℓ) :=
      Real.cosh_le_cosh.2 (key.trans (le_abs_self _))
    linarith
  have hw : ∀ y : (ι → ZMod n) × κ, 0 ≤ Real.cosh (w x.1 - w y.1) - 1 := fun y ↦ by
    linarith [Real.one_le_cosh (w x.1 - w y.1)]
  calc ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ‖(Dᴴ * D) x y‖
      ≤ ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ∑ b, ‖D b x‖ * ‖D b y‖ :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (norm_conjTranspose_mul_apply_le D x y)
          (hw y)
    _ = ∑ b, ‖D b x‖ * ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ‖D b y‖ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ ↦ sum_congr rfl fun y _ ↦ by ring
    _ ≤ ∑ b, ‖D b x‖ * ((Real.cosh (ε / ℓ) - 1) * (Fintype.card κ + 1)) := by
        refine sum_le_sum fun b _ ↦ ?_
        by_cases hbx : D b x = 0
        · simp [hbx]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        calc ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ‖D b y‖
            ≤ ∑ y, (Real.cosh (ε / ℓ) - 1) * ‖D b y‖ := sum_le_sum fun y _ ↦ by
              by_cases hby : D b y = 0
              · simp [hby]
              · exact mul_le_mul_of_nonneg_right (hpair b y hbx hby) (norm_nonneg _)
          _ = (Real.cosh (ε / ℓ) - 1) * ∑ y, ‖D b y‖ := (mul_sum _ _ _).symm
          _ ≤ (Real.cosh (ε / ℓ) - 1) * (Fintype.card κ + 1) :=
              mul_le_mul_of_nonneg_left (sum_norm_covariantDiffMatrix_apply_le _ _ U b) hc0
    _ = (Real.cosh (ε / ℓ) - 1) * (Fintype.card κ + 1) * ∑ b, ‖D b x‖ := by
        rw [← sum_mul, mul_comm]
    _ ≤ (Real.cosh (ε / ℓ) - 1) * (Fintype.card κ + 1) *
          (Fintype.card ι * (Fintype.card κ + 1)) :=
        mul_le_mul_of_nonneg_left (sum_norm_covariantDiffMatrix_apply_le' _ _ U x)
          (by positivity)
    _ ≤ _ := by
        have h := sq_mul_cosh_div_sub_one_le (ε := ε) hℓ
        have hℓ2 : 0 < ℓ ^ 2 := by positivity
        rw [le_div_iff₀ hℓ2]
        have e : (Real.cosh (ε / ℓ) - 1) * (Fintype.card κ + 1) *
            (Fintype.card ι * (Fintype.card κ + 1)) * ℓ ^ 2 =
            Fintype.card ι * (Fintype.card κ + 1) ^ 2 * (ℓ ^ 2 * (Real.cosh (ε / ℓ) - 1)) := by
          ring
        rw [e]
        gcongr

/-- **The cost of the averaging term, for cell weights** `0 ≤ W ≤ cellWeight a`. If `Q` reads each
cell only on its own sites (`Q b y ≠ 0 → layerCorner y.1 = b.1`) with entries at most `1`, the
cells have at most `ℓ(c)^d` sites, and the weight moves by at most `R` inside a cell, then
`∑_y (cosh (a x - a y) - 1) ‖(Qᴴ W Q) x y‖ ≤ (cosh R - 1) a m² ℓ(x)^{-2}`. -/
theorem sum_cosh_sub_one_mul_norm_cellAverage_apply_le_of_le (hL : 0 < L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (ha : 0 ≤ a)
    (hQsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hQent : ∀ b y, ‖Q b y‖ ≤ 1)
    (hcard : ∀ c, layerCorner L k Ω c = c →
      ((univ.filter fun x ↦ layerCorner L k Ω x = c).card : ℝ) ≤
        layerScale L k Ω c ^ Fintype.card ι)
    {W : (ι → ZMod n) → ℝ} (hW0 : ∀ c, 0 ≤ W c) (hWa : ∀ c, W c ≤ cellWeight L k Ω a c)
    {w : (ι → ZMod n) → ℝ} {R : ℝ}
    (hcellw : ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → |w x - w y| ≤ R)
    (x : (ι → ZMod n) × κ) :
    ∑ y : (ι → ZMod n) × κ, (Real.cosh (w x.1 - w y.1) - 1) *
        ‖(Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((W b.1 : ℝ) : ℂ)) * Q) x y‖ ≤
      (Real.cosh R - 1) * a * Fintype.card κ ^ 2 / layerScale L k Ω x.1 ^ 2 := by
  set c := layerCorner L k Ω x.1
  set ℓ := layerScale L k Ω x.1
  have hℓ : 0 < ℓ := layerScale_pos hL x.1
  have hcℓ : layerScale L k Ω c = ℓ := by
    simp only [c, ℓ, layerScale]; rw [layer_layerCorner hL hΩ hblock]
  have hcc : layerCorner L k Ω c = c := layerCorner_layerCorner hL hΩ hblock x.1
  have hW : ∀ b, 0 ≤ cellWeight L k Ω a b := fun b ↦
    div_nonneg ha (pow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)
  have hR0 : 0 ≤ Real.cosh R - 1 := by linarith [Real.one_le_cosh R]
  have hentry : ∀ y : (ι → ZMod n) × κ,
      ‖(Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((W b.1 : ℝ) : ℂ)) * Q) x y‖ ≤
        ∑ b : (ι → ZMod n) × κ, ‖Q b x‖ * cellWeight L k Ω a b.1 * ‖Q b y‖ := fun y ↦ by
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    refine (norm_sum_le _ _).trans (sum_le_sum fun b _ ↦ ?_)
    rw [diagonal_mul, conjTranspose_apply, norm_mul, norm_mul, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (hW0 _), mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hWa _) (norm_nonneg _))
      (norm_nonneg _)
  calc ∑ y : (ι → ZMod n) × κ, (Real.cosh (w x.1 - w y.1) - 1) *
        ‖(Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((W b.1 : ℝ) : ℂ)) * Q) x y‖
      ≤ ∑ y : (ι → ZMod n) × κ, (Real.cosh (w x.1 - w y.1) - 1) *
          ∑ b : (ι → ZMod n) × κ, ‖Q b x‖ * cellWeight L k Ω a b.1 * ‖Q b y‖ :=
        sum_le_sum fun y _ ↦ mul_le_mul_of_nonneg_left (hentry y)
          (by linarith [Real.one_le_cosh (w x.1 - w y.1)])
    _ = ∑ b : (ι → ZMod n) × κ, ‖Q b x‖ * cellWeight L k Ω a b.1 *
          ∑ y : (ι → ZMod n) × κ, (Real.cosh (w x.1 - w y.1) - 1) * ‖Q b y‖ := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun b _ ↦ sum_congr rfl fun y _ ↦ by ring
    _ ≤ ∑ b : (ι → ZMod n) × κ, (if b.1 = c then cellWeight L k Ω a c else 0) *
          ((Real.cosh R - 1) * (Fintype.card κ * ℓ ^ Fintype.card ι)) := by
        refine sum_le_sum fun b _ ↦ ?_
        by_cases hbx : Q b x = 0
        · rw [hbx, norm_zero, zero_mul, zero_mul]
          split_ifs
          · exact mul_nonneg (hW _) (by positivity)
          · simp
        have hb1 : b.1 = c := (hQsupp b x hbx).symm
        rw [ite_eq_left_iff.2 (fun h ↦ absurd hb1 h), hb1]
        refine mul_le_mul (mul_le_of_le_one_left (hW _) (hQent b x)) ?_ (sum_nonneg fun y _ ↦
          mul_nonneg (by linarith [Real.one_le_cosh (w x.1 - w y.1)]) (norm_nonneg _)) (hW _)
        calc ∑ y, (Real.cosh (w x.1 - w y.1) - 1) * ‖Q b y‖
            ≤ ∑ y : (ι → ZMod n) × κ, (if layerCorner L k Ω y.1 = c then
                Real.cosh R - 1 else 0) := sum_le_sum fun y _ ↦ by
              by_cases hby : Q b y = 0
              · rw [hby, norm_zero, mul_zero]; split_ifs <;> linarith
              have hy1 : layerCorner L k Ω y.1 = c := (hQsupp b y hby).trans hb1
              rw [ite_eq_left_iff.2 (fun h ↦ absurd hy1 h)]
              have hwxy := hcellw x.1 y.1 hy1.symm
              have : Real.cosh (w x.1 - w y.1) ≤ Real.cosh R :=
                Real.cosh_le_cosh.2 (hwxy.trans (le_abs_self _))
              calc (Real.cosh (w x.1 - w y.1) - 1) * ‖Q b y‖ ≤
                    (Real.cosh R - 1) * 1 :=
                  mul_le_mul (by linarith) (hQent b y) (norm_nonneg _) hR0
                _ = Real.cosh R - 1 := mul_one _
          _ = (Real.cosh R - 1) *
                (Fintype.card κ * (univ.filter fun z ↦ layerCorner L k Ω z = c).card) := by
              rw [Fintype.sum_prod_type]
              calc ∑ z : ι → ZMod n, ∑ _j : κ,
                    (if layerCorner L k Ω z = c then Real.cosh R - 1 else 0)
                  = ∑ z : ι → ZMod n, (if layerCorner L k Ω z = c then
                      Fintype.card κ * (Real.cosh R - 1) else 0) :=
                    sum_congr rfl fun z _ ↦ by
                      split_ifs <;> simp [sum_const, card_univ, nsmul_eq_mul, mul_sub]
                _ = ∑ z ∈ univ.filter fun z ↦ layerCorner L k Ω z = c,
                      Fintype.card κ * (Real.cosh R - 1) := (sum_filter _ _).symm
                _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ (Real.cosh R - 1) * (Fintype.card κ * ℓ ^ Fintype.card ι) := by
              gcongr
              rw [← hcℓ]
              exact hcard c hcc
    _ = Fintype.card κ * cellWeight L k Ω a c *
          ((Real.cosh R - 1) * (Fintype.card κ * ℓ ^ Fintype.card ι)) := by
        rw [Fintype.sum_prod_type]
        simp only [ite_mul, zero_mul]
        rw [Fintype.sum_eq_single c fun z hz ↦ by simp [hz]]
        simp only [ite_true, sum_const, card_univ, nsmul_eq_mul]
        ring
    _ = (Real.cosh R - 1) * a * Fintype.card κ ^ 2 / ℓ ^ 2 := by
        rw [cellWeight, hcℓ]
        field_simp
        ring

/-- **The cost of the averaging term.** If `Q` reads each cell only on its own sites
(`Q b y ≠ 0 → layerCorner y.1 = b.1`) with entries at most `1`, the cells have at most
`ℓ(c)^d` sites, and the weight moves by at most `R` inside a cell, then
`∑_y (cosh (a x - a y) - 1) ‖(Qᴴ W Q) x y‖ ≤ (cosh R - 1) a m² ℓ(x)^{-2}`. -/
theorem sum_cosh_sub_one_mul_norm_cellAverage_apply_le (hL : 0 < L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (ha : 0 ≤ a)
    (hQsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hQent : ∀ b y, ‖Q b y‖ ≤ 1)
    (hcard : ∀ c, layerCorner L k Ω c = c →
      ((univ.filter fun x ↦ layerCorner L k Ω x = c).card : ℝ) ≤
        layerScale L k Ω c ^ Fintype.card ι)
    {w : (ι → ZMod n) → ℝ} {R : ℝ}
    (hcellw : ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y → |w x - w y| ≤ R)
    (x : (ι → ZMod n) × κ) :
    ∑ y : (ι → ZMod n) × κ, (Real.cosh (w x.1 - w y.1) - 1) *
        ‖(Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((cellWeight L k Ω a b.1 : ℝ) : ℂ)) * Q)
          x y‖ ≤
      (Real.cosh R - 1) * a * Fintype.card κ ^ 2 / layerScale L k Ω x.1 ^ 2 :=
  sum_cosh_sub_one_mul_norm_cellAverage_apply_le_of_le hL hΩ hblock ha hQsupp hQent hcard
    (cellWeight_nonneg ha) (fun _ ↦ le_rfl) hcellw x

/-- **The commutator of the covariant difference with the weights.** If the weight moves by at
most `ε / ℓ ≤ 1` across every bond, `ℓ` the scale of either end, the commutator
`exp w · D · exp (-w) - D` (the weight of a bond is that of its initial site) satisfies
`∑_b ‖(C v) b‖² ≤ 16 d m² ε² ∑_x ‖v x‖² / ℓ(x)²`. -/
theorem sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le (hL : 1 ≤ L) {w : (ι → ZMod n) → ℝ}
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hbond : ∀ z μ, |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω z ∧
      |w z - w (z + Pi.single μ 1)| ≤ ε / layerScale L k Ω (z + Pi.single μ 1))
    (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) *
        torusDiffMatrix U * diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) -
          torusDiffMatrix U) *ᵥ v) b‖ ^ 2 ≤
      16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 *
        ∑ x : (ι → ZMod n) × κ, ‖v x‖ ^ 2 / layerScale L k Ω x.1 ^ 2 := by
  set D := torusDiffMatrix U
  set M := diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (Real.exp (w b.1.1) : ℂ)) * D *
    diagonal (fun x : (ι → ZMod n) × κ ↦ (Real.exp (-w x.1) : ℂ)) - D with hM
  have hℓ : ∀ x, 1 ≤ layerScale L k Ω x := fun x ↦ one_le_layerScale hL x
  have hq : ∀ x, 0 ≤ 4 * ε / layerScale L k Ω x := fun x ↦
    div_nonneg (by linarith) (by linarith [hℓ x])
  -- the entries of the commutator
  have hentry : ∀ b y, ‖M b y‖ ≤ if y.1 = b.1.1 + Pi.single b.1.2 1 then
      4 * ε / layerScale L k Ω (b.1.1 + Pi.single b.1.2 1) else 0 := fun b y ↦ by
    rw [hM, Matrix.sub_apply, mul_diagonal, diagonal_mul]
    have e : (Real.exp (w b.1.1) : ℂ) * D b y * (Real.exp (-w y.1) : ℂ) - D b y =
        ((Real.exp (w b.1.1 - w y.1) - 1 : ℝ) : ℂ) * D b y := by
      rw [Real.exp_sub, Real.exp_neg]
      push_cast
      field_simp
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    by_cases hD : D b y = 0
    · rw [hD, norm_zero, mul_zero]
      split_ifs
      · exact hq _
      · exact le_rfl
    rcases covariantDiffMatrix_apply_ne_zero hD with hy | hy
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hy h), hy]
      have hb := (hbond b.1.1 b.1.2).2
      have hℓb := hℓ (b.1.1 + Pi.single b.1.2 1)
      have h1 : |w b.1.1 - w (b.1.1 + Pi.single b.1.2 1)| ≤ 1 :=
        hb.trans ((div_le_one (by linarith)).2 (hε1.trans hℓb))
      have h2 := Real.abs_exp_sub_one_le h1
      have h3 := norm_covariantDiffMatrix_apply_le (Pi.single · 1) (fun _ _ ↦ True) U b y
      have h4 : ‖D b y‖ ≤ 2 := h3.trans (by split_ifs <;> norm_num)
      have h5 : 0 ≤ ε / layerScale L k Ω (b.1.1 + Pi.single b.1.2 1) :=
        div_nonneg hε (by linarith)
      calc |Real.exp (w b.1.1 - w (b.1.1 + Pi.single b.1.2 1)) - 1| * ‖D b y‖
          ≤ (2 * (ε / layerScale L k Ω (b.1.1 + Pi.single b.1.2 1))) * 2 :=
            mul_le_mul (h2.trans (by linarith)) h4 (norm_nonneg _) (by positivity)
        _ = 4 * ε / layerScale L k Ω (b.1.1 + Pi.single b.1.2 1) := by ring
    · rw [hy, sub_self, Real.exp_zero, sub_self, abs_zero, zero_mul]
      split_ifs
      · exact hq _
      · exact le_rfl
  -- the rows of the commutator
  have hrow : ∀ b : ((ι → ZMod n) × ι) × κ, ‖(M *ᵥ v) b‖ ^ 2 ≤
      16 * ε ^ 2 * Fintype.card κ / layerScale L k Ω (b.1.1 + Pi.single b.1.2 1) ^ 2 *
        ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖ ^ 2 := fun b ↦ by
    set ℓ := layerScale L k Ω (b.1.1 + Pi.single b.1.2 1)
    have hℓ0 : 0 < ℓ := lt_of_lt_of_le one_pos (hℓ _)
    have h1 : ‖(M *ᵥ v) b‖ ≤ 4 * ε / ℓ * ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖ := by
      rw [mulVec, dotProduct]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ y, ‖M b y * v y‖
          ≤ ∑ y : (ι → ZMod n) × κ, (if y.1 = b.1.1 + Pi.single b.1.2 1 then
              4 * ε / ℓ else 0) * ‖v y‖ := sum_le_sum fun y _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right (hentry b y) (norm_nonneg _)
        _ = 4 * ε / ℓ * ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖ := by
            rw [Fintype.sum_prod_type, Fintype.sum_eq_single (b.1.1 + Pi.single b.1.2 1)
              fun z hz ↦ by simp [hz]]
            simp only [ite_true, mul_sum]
    have h2 : (∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖) ^ 2 ≤
        Fintype.card κ * ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖ ^ 2 := by
      set g : κ → ℝ := fun j ↦ ‖v (b.1.1 + Pi.single b.1.2 1, j)‖
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := g)
      simpa [card_univ] using this
    calc ‖(M *ᵥ v) b‖ ^ 2 ≤ (4 * ε / ℓ * ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (4 * ε / ℓ) ^ 2 * (∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖) ^ 2 := mul_pow _ _ _
      _ ≤ (4 * ε / ℓ) ^ 2 * (Fintype.card κ * ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by field_simp; ring
  -- summing over the bonds
  calc ∑ b, ‖(M *ᵥ v) b‖ ^ 2 ≤ ∑ b : ((ι → ZMod n) × ι) × κ, 16 * ε ^ 2 * Fintype.card κ /
        layerScale L k Ω (b.1.1 + Pi.single b.1.2 1) ^ 2 *
          ∑ j, ‖v (b.1.1 + Pi.single b.1.2 1, j)‖ ^ 2 := sum_le_sum fun b _ ↦ hrow b
    _ = ∑ μ : ι, ∑ z : ι → ZMod n, Fintype.card κ * (16 * ε ^ 2 * Fintype.card κ /
          layerScale L k Ω (z + Pi.single μ 1) ^ 2 *
            ∑ j, ‖v (z + Pi.single μ 1, j)‖ ^ 2) := by
        rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun μ _ ↦ sum_congr rfl fun z _ ↦ ?_
        dsimp only
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ = ∑ _μ : ι, ∑ z : ι → ZMod n, Fintype.card κ * (16 * ε ^ 2 * Fintype.card κ /
          layerScale L k Ω z ^ 2 * ∑ j, ‖v (z, j)‖ ^ 2) := by
        refine sum_congr rfl fun μ _ ↦ ?_
        exact Fintype.sum_equiv (Equiv.addRight (Pi.single μ 1)) _ _ fun z ↦ rfl
    _ = 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 *
          ∑ x : (ι → ZMod n) × κ, ‖v x‖ ^ 2 / layerScale L k Ω x.1 ^ 2 := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.sum_prod_type]
        simp only [mul_sum]
        refine sum_congr rfl fun z _ ↦ sum_congr rfl fun j _ ↦ ?_
        ring

end Cost

/-! ### Weighted `L²` decay of the multiscale Green function -/

section Decay

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- The second-order error of the multiscale Combes–Thomas estimate at rate `ε`, relative to the
lower bound `γ`. -/
noncomputable def multiscaleError (d m : ℕ) (a γ ε : ℝ) : ℝ :=
  (d * (m + 1) ^ 2 * (ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2)) +
    (Real.cosh (2 * d * ε) - 1) * a * m ^ 2) / γ

theorem multiscaleError_nonneg {d m : ℕ} {a γ ε : ℝ} (ha : 0 ≤ a) (hγ : 0 < γ) :
    0 ≤ multiscaleError d m a γ ε := by
  rw [multiscaleError]
  have : 0 ≤ Real.cosh (2 * d * ε) - 1 := by linarith [Real.one_le_cosh (2 * d * ε)]
  positivity

/-- The distance weight `ε ρ` moves by at most `ε / ℓ` across a bond (`ℓ` the scale of either
end) and by at most `2 d ε` inside a cell. -/
theorem weight_bounds (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) :
    (∀ z μ, |ε * infLayerDist L k Ω F hF z - ε * infLayerDist L k Ω F hF (z + Pi.single μ 1)| ≤
        ε / layerScale L k Ω z ∧
      |ε * infLayerDist L k Ω F hF z - ε * infLayerDist L k Ω F hF (z + Pi.single μ 1)| ≤
        ε / layerScale L k Ω (z + Pi.single μ 1)) ∧
    ∀ x y, layerCorner L k Ω x = layerCorner L k Ω y →
      |ε * infLayerDist L k Ω F hF x - ε * infLayerDist L k Ω F hF y| ≤
        2 * Fintype.card ι * ε := by
  have hlip : ∀ x y, |ε * infLayerDist L k Ω F hF x - ε * infLayerDist L k Ω F hF y| ≤
      ε * layerDist 𝕋 (L : ℝ) k Ω x y := fun x y ↦ by
    rw [← mul_sub, abs_mul, abs_of_nonneg hε]
    exact mul_le_mul_of_nonneg_left (abs_infLayerDist_sub_infLayerDist_le hF x y) hε
  refine ⟨fun z μ ↦ ?_, fun x y hxy ↦ ?_⟩
  · have hb := layerDist_add_single_le (k := k) (Ω := Ω) hL z μ
    constructor
    · refine (hlip _ _).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hb.1 hε
    · refine (hlip _ _).trans ?_
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hb.2 hε
  · refine (hlip x y).trans ?_
    rw [mul_comm (2 * (Fintype.card ι : ℝ))]
    exact mul_le_mul_of_nonneg_left (layerDist_le_of_layerCorner_eq hL hΩ hblock hxy) hε

/-- The conjugation cost of the weighted multiscale operator by `exp (ε ρ)`, for cell weights
`0 ≤ W ≤ cellWeight a`, is at most `multiscaleError` (at `a`) times the weighted norm
`∑ γ ℓ⁻² ‖v‖²`. -/
theorem re_dotProduct_multiscaleOperatorW_exp_conj (hL : 1 ≤ L) (hLn : L ^ k ∣ n)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (ha : 0 ≤ a) {W : (ι → ZMod n) → ℝ} (hW0 : ∀ c, 0 ≤ W c)
    (hWa : ∀ c, W c ≤ cellWeight L k Ω a c)
    (hQsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hQent : ∀ b y, ‖Q b y‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (v : (ι → ZMod n) × κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOperatorW U Q W *ᵥ v)) -
        multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε *
          ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ ((diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (ε * infLayerDist L k Ω F hF x.1) : ℂ)) * multiscaleOperatorW U Q W *
        diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (-(ε * infLayerDist L k Ω F hF x.1)) : ℂ))) *ᵥ v)) := by
  have hL0 : 0 < L := hL
  obtain ⟨hbond, hcellw⟩ := weight_bounds hL hΩ hblock hF hε
  refine Matrix.re_dotProduct_mulVec_sub_le_re_dotProduct_exp_conj_mulVec_of_isHermitian_weighted
    isHermitian_multiscaleOperatorW (fun x ↦ ?_) v
  have hD := sum_cosh_sub_one_mul_norm_torusDiff_apply_le (U := U) hL hε hbond x
  have hQ := sum_cosh_sub_one_mul_norm_cellAverage_apply_le_of_le (Q := Q) hL0 hΩ hblock ha hQsupp
    hQent (fun c hc ↦ le_of_eq (card_filter_layerCorner_eq hL0 hLn hΩ hblock hc)) hW0 hWa hcellw
    x
  have hℓ : 0 < layerScale L k Ω x.1 ^ 2 := by have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1
                                               positivity
  calc ∑ y, (Real.cosh (ε * infLayerDist L k Ω F hF x.1 - ε * infLayerDist L k Ω F hF y.1) - 1) *
        ‖multiscaleOperatorW U Q W x y‖
      ≤ ∑ y, ((Real.cosh (ε * infLayerDist L k Ω F hF x.1 -
            ε * infLayerDist L k Ω F hF y.1) - 1) *
          ‖((torusDiffMatrix U)ᴴ * torusDiffMatrix U) x y‖ +
          (Real.cosh (ε * infLayerDist L k Ω F hF x.1 - ε * infLayerDist L k Ω F hF y.1) - 1) *
          ‖(Qᴴ * diagonal (fun b : (ι → ZMod n) × κ ↦ ((W b.1 : ℝ) : ℂ)) * Q)
            x y‖) := sum_le_sum fun y _ ↦ by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (by
          linarith [Real.one_le_cosh (ε * infLayerDist L k Ω F hF x.1 -
            ε * infLayerDist L k Ω F hF y.1)])
        rw [multiscaleOperatorW, Matrix.add_apply]
        exact norm_add_le _ _
    _ ≤ Fintype.card ι * (Fintype.card κ + 1) ^ 2 * (ε ^ 2 / 2 * Real.exp (ε ^ 2 / 2)) /
          layerScale L k Ω x.1 ^ 2 +
        (Real.cosh (2 * Fintype.card ι * ε) - 1) * a * Fintype.card κ ^ 2 /
          layerScale L k Ω x.1 ^ 2 := by
        rw [sum_add_distrib]
        exact add_le_add hD hQ
    _ = multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε *
          (γ / layerScale L k Ω x.1 ^ 2) := by
        rw [multiscaleError]
        field_simp

/-- The conjugation cost of the multiscale operator by `exp (ε ρ)` is at most
`multiscaleError` times the weighted norm `∑ γ ℓ⁻² ‖v‖²`. -/
theorem re_dotProduct_multiscaleOperator_exp_conj (hL : 1 ≤ L) (hLn : L ^ k ∣ n)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) (ha : 0 ≤ a)
    (hQsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hQent : ∀ b y, ‖Q b y‖ ≤ 1)
    {γ : ℝ} (hγ : 0 < γ) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (v : (ι → ZMod n) × κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOperator L k Ω U Q a *ᵥ v)) -
        multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε *
          ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 ≤
      RCLike.re (star v ⬝ᵥ ((diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (ε * infLayerDist L k Ω F hF x.1) : ℂ)) * multiscaleOperator L k Ω U Q a *
        diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (-(ε * infLayerDist L k Ω F hF x.1)) : ℂ))) *ᵥ v)) :=
  re_dotProduct_multiscaleOperatorW_exp_conj hL hLn hΩ hblock ha (cellWeight_nonneg ha)
    (fun _ ↦ le_rfl) hQsupp hQent hγ hF hε v

/-- **An averaging of the cells with lower bound `γ`**, the properties of the averaging used by
the decay estimates: `Q` reads the cell of corner `c` only on its sites (`supp`), its entries are
at most `1` (`norm_apply_le`), and with the covariant energy of the cell it controls the field on
the cell (`cell`):
`γ ℓ(c)^{-2} ∑_{x ∈ cell} ‖v x‖² ≤ cellEnergy c v + W c ∑_i ‖(Q v) (c, i)‖²`.
The covariant axial cell sum is one (`isCellAverage_layerCellSumMatrix`). -/
structure IsCellAverage (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a γ : ℝ) : Prop where
  supp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1
  norm_apply_le : ∀ b y, ‖Q b y‖ ≤ 1
  cell : ∀ v : (ι → ZMod n) × κ → ℂ, ∀ c, layerCorner L k Ω c = c →
    γ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2 ≤
      cellEnergy L k Ω U c (euclideanField v) +
        cellWeight L k Ω a c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2

omit [DecidableEq κ] in
/-- **An averaging of the cells at the coupling `a₀` controls the cells for every larger cell
weight** `W ≥ cellWeight a₀`. -/
theorem IsCellAverage.cell_le {a₀ γ : ℝ} (hQ : IsCellAverage L k Ω U Q a₀ γ)
    {W : (ι → ZMod n) → ℝ} (hW : ∀ c, cellWeight L k Ω a₀ c ≤ W c)
    (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) :
    γ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2 ≤
      cellEnergy L k Ω U c (euclideanField v) + W c * ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2 :=
  (hQ.cell v c hc).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hW c)
    (sum_nonneg fun _ _ ↦ by positivity)))

/-- The hypotheses on the multiscale geometry: `L ≥ 1`, `L ^ k ∣ n`, the domains are nested and
each `Ω j` is a union of blocks of side `L ^ j`. -/
structure IsMultiscaleGeometry (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) : Prop where
  one_le : 1 ≤ L
  pow_dvd : L ^ k ∣ n
  nested : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j
  block : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j → y ∈ Ω j

omit [DecidableEq κ] in
/-- **Perturbing an averaging of the cells.** If `Q₀` is an averaging of the cells with lower
bound `γ₀`, and `Q` reads each cell only on its sites, has entries at most `1` and on every cell
`‖(Q₀ v)(c, ·)‖ ≤ ‖(Q v)(c, ·)‖ + δ ∑_{x ∈ cell} ‖v x‖`, then `Q` is an averaging of the cells
with lower bound `γ₀ / 2 - a δ²`. -/
theorem IsCellAverage.of_norm_le_add {Q₀ : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ}
    {γ₀ : ℝ} (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a)
    (hQ₀ : IsCellAverage L k Ω U Q₀ a γ₀)
    (hsupp : ∀ b y, Q b y ≠ 0 → layerCorner L k Ω y.1 = b.1) (hent : ∀ b y, ‖Q b y‖ ≤ 1)
    {δ : ℝ} (hδ : ∀ v : (ι → ZMod n) × κ → ℂ, ∀ c, layerCorner L k Ω c = c →
      Real.sqrt (∑ i, ‖(Q₀ *ᵥ v) (c, i)‖ ^ 2) ≤ Real.sqrt (∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) +
        δ * ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖) :
    IsCellAverage L k Ω U Q a (γ₀ / 2 - a * δ ^ 2) := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  refine ⟨hsupp, hent, fun v c hc ↦ ?_⟩
  set s := univ.filter (fun x ↦ layerCorner L k Ω x = c)
  set A := ∑ i, ‖(Q₀ *ᵥ v) (c, i)‖ ^ 2
  set B := ∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2
  set S1 := ∑ x ∈ s, ‖euclideanField v x‖
  set S2 := ∑ x ∈ s, ‖euclideanField v x‖ ^ 2
  set ℓ := layerScale L k Ω c
  have hℓ : 0 < ℓ := layerScale_pos hL0 c
  have hA0 : 0 ≤ A := sum_nonneg fun _ _ ↦ by positivity
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ ↦ by positivity
  have hS2 : 0 ≤ S2 := sum_nonneg fun _ _ ↦ by positivity
  have hE : 0 ≤ cellEnergy L k Ω U c (euclideanField v) := cellEnergy_nonneg _ _ _
  have hcard : (#s : ℝ) = ℓ ^ Fintype.card ι := card_filter_layerCorner_eq hL0 hLn hΩ hblock hc
  have hCS : S1 ^ 2 ≤ ℓ ^ Fintype.card ι * S2 := by
    rw [← hcard]
    exact sq_sum_le_card_mul_sum_sq
  -- `A ≤ 2 B + 2 δ² ℓ^d S2`
  have hAB : A ≤ 2 * B + 2 * δ ^ 2 * (ℓ ^ Fintype.card ι * S2) := by
    have h1 := hδ v c hc
    have h2 : 0 ≤ Real.sqrt B + δ * S1 := (Real.sqrt_nonneg A).trans h1
    have h3 : A ≤ (Real.sqrt B + δ * S1) ^ 2 := by
      rw [← Real.sq_sqrt hA0]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg A) h1 2
    have h4 : (Real.sqrt B + δ * S1) ^ 2 ≤ 2 * B + 2 * δ ^ 2 * S1 ^ 2 := by
      have := Real.sq_sqrt hB0
      nlinarith [sq_nonneg (Real.sqrt B - δ * S1)]
    nlinarith [mul_le_mul_of_nonneg_left hCS (by positivity : (0 : ℝ) ≤ 2 * δ ^ 2)]
  have h0 := hQ₀.cell v c hc
  have hW : cellWeight L k Ω a c * (2 * δ ^ 2 * (ℓ ^ Fintype.card ι * S2)) =
      2 * (a * δ ^ 2) / ℓ ^ 2 * S2 := by
    rw [cellWeight, pow_add, show layerScale L k Ω c = ℓ from rfl]
    field_simp
  have hW0 : 0 ≤ cellWeight L k Ω a c := by rw [cellWeight]; positivity
  have h5 : γ₀ / ℓ ^ 2 * S2 ≤ cellEnergy L k Ω U c (euclideanField v) +
      2 * (cellWeight L k Ω a c * B) + 2 * (a * δ ^ 2) / ℓ ^ 2 * S2 := by
    have := mul_le_mul_of_nonneg_left hAB hW0
    rw [mul_add, hW] at this
    linarith
  have e : (γ₀ / 2 - a * δ ^ 2) / ℓ ^ 2 * S2 =
      (γ₀ / ℓ ^ 2 * S2 - 2 * (a * δ ^ 2) / ℓ ^ 2 * S2) / 2 := by
    field_simp
  rw [e]
  linarith

/-- **Weighted `L²` decay of the multiscale covariant Green function with cell weights**
(T. Bałaban, CMP 99 (1985) (3.46), first bound, for the operator `Δ'_a` of (3.24) with couplings
`a_j ∈ [a₀, a₁]`): for an averaging of the cells with lower bound `γ` at the coupling `a₀` and
cell weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`, if `multiscaleError` (at `a₁`) is `< 1`, `f` is
supported on `F` and `ε ρ_F ≥ D₀` on the support of `g`, then
`‖⟨g, B_W⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} (∑ ℓ² ‖f‖² / γ)^{1/2}`. -/
theorem norm_star_dotProduct_inv_multiscaleOperatorW_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {f g : (ι → ZMod n) × κ → ℂ} (hf : ∀ x, f x ≠ 0 → x.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1) :
    ‖star g ⬝ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ f)‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1 ^ 2))) := by
  have hcell := hQ.cell_le hW₀
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, -⟩ := hQ
  have hL0 : 0 < L := hL
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ := ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have hΓ : ∀ x : (ι → ZMod n) × κ, 0 < γ / layerScale L k Ω x.1 ^ 2 := fun x ↦ by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1
    positivity
  refine Matrix.norm_star_dotProduct_inv_mulVec_le_of_weighted hΓ
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hΩ hblock hW0 hcell) hs
    (a := fun x ↦ ε * infLayerDist L k Ω F hF x.1)
    (re_dotProduct_multiscaleOperatorW_exp_conj hL hLn hΩ hblock ha₁ hW0 hW₁ hQsupp hQent hγ hF
      hε)
    (fun z hz ↦ ?_) hg
  simp only [infLayerDist_eq_zero hF (hf z hz), mul_zero]

/-- **Weighted `L²` decay of the multiscale covariant Green function** (T. Bałaban, CMP 99 (1985)
(3.46), first bound, in `L²` and in units of the fine spacing). Let the averaging `Q` read each
cell only on its sites, with entries at most `1`, and let the cells satisfy the lower bound
`γ ℓ(c)^{-2} ∑_{cell} ‖v‖² ≤ cellEnergy + W ∑ ‖Q v‖²`. If `multiscaleError < 1`, `f` is
supported on `F` and `ε ρ_F ≥ D₀` on the support of `g` (`ρ_F` the layer distance to `F`), then
`‖⟨g, B⁻¹ f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} (∑ ℓ² ‖f‖² / γ)^{1/2}`. -/
theorem norm_star_dotProduct_inv_multiscaleOperator_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {f g : (ι → ZMod n) × κ → ℂ} (hf : ∀ x, f x ≠ 0 → x.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1) :
    ‖star g ⬝ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f)‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1 ^ 2))) :=
  norm_star_dotProduct_inv_multiscaleOperatorW_mulVec_le hgeom ha hγ hQ (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) hF hε hs hf hg

/-- **The commutator of `D` with the distance weights**, in the weighted norm of the lower bound:
`‖(e^{ερ} D e^{-ερ} - D) v‖² ≤ η² ∑ γ ℓ⁻² ‖v‖²`, `η² = 16 d m² ε² / γ`, for `0 ≤ ε ≤ 1`. -/
theorem sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {γ : ℝ} (hγ : 0 < γ) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (v : (ι → ZMod n) × κ → ℂ) :
    ∑ b, ‖((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Real.exp (ε * infLayerDist L k Ω F hF b.1.1) : ℂ)) * torusDiffMatrix U *
        diagonal (fun x : (ι → ZMod n) × κ ↦
          (Real.exp (-(ε * infLayerDist L k Ω F hF x.1)) : ℂ)) - torusDiffMatrix U) *ᵥ v) b‖ ^ 2 ≤
      Real.sqrt (16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ) ^ 2 *
        ∑ x, γ / layerScale L k Ω x.1 ^ 2 * ‖v x‖ ^ 2 := by
  obtain ⟨hbond, -⟩ := weight_bounds hL hΩ hblock hF hε
  rw [Real.sq_sqrt (by positivity)]
  refine (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le (U := U) hL hε hε1 hbond v).trans
    (le_of_eq ?_)
  simp only [mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  field_simp

/-- **Weighted `L²` decay of the covariant derivative of the multiscale Green function with cell
weights** `cellWeight a₀ ≤ W ≤ cellWeight a₁` (CMP 99 (3.46), second bound, in `L²`), under the
hypotheses of `norm_star_dotProduct_inv_multiscaleOperatorW_mulVec_le` and `ε ≤ 1`. -/
theorem norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {f : (ι → ZMod n) × κ → ℂ} {g : ((ι → ZMod n) × ι) × κ → ℂ}
    (hf : ∀ x, f x ≠ 0 → x.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ (torusDiffMatrix U *ᵥ ((multiscaleOperatorW U Q W)⁻¹ *ᵥ f))‖ ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖g b‖ ^ 2) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1 ^ 2))) := by
  have hcell := hQ.cell_le hW₀
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, -⟩ := hQ
  have hL0 : 0 < L := hL
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ := ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have hΓ : ∀ x : (ι → ZMod n) × κ, 0 < γ / layerScale L k Ω x.1 ^ 2 := fun x ↦ by
    have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1
    positivity
  have h := Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted hΓ
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hΩ hblock hW0 hcell)
    (fun v ↦ sum_norm_torusDiffMatrix_mulVec_sq_le_re_multiscaleOperatorW hW0 v)
    (multiscaleError_nonneg ha₁ hγ) hs
    (a := fun x ↦ ε * infLayerDist L k Ω F hF x.1)
    (re_dotProduct_multiscaleOperatorW_exp_conj hL hLn hΩ hblock ha₁ hW0 hW₁ hQsupp hQent hγ hF
      hε)
    (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt hL hΩ hblock hγ hF hε hε1) (f := f)
    (fun z hz ↦ by simp only [infLayerDist_eq_zero hF (hf z hz), mul_zero]) hg
  rwa [Real.sq_sqrt (by positivity)] at h

/-- **Weighted `L²` decay of the covariant derivative of the multiscale Green function**
(CMP 99 (3.46), second bound, in `L²`): for `g` on the bonds with `ε ρ_F ≥ D₀` at their initial
sites, `‖⟨g, D B⁻¹ f⟩‖ ≤ √(2 (1 + η²)) (1 - s)⁻¹ e^{-D₀} ‖g‖ (∑ ℓ² ‖f‖² / γ)^{1/2}`,
`η² = 16 d m² ε² / γ`, for `ε ≤ 1`. -/
theorem norm_star_dotProduct_torusDiff_inv_multiscaleOperator_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ)
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {f : (ι → ZMod n) × κ → ℂ} {g : ((ι → ZMod n) × ι) × κ → ℂ}
    (hf : ∀ x, f x ≠ 0 → x.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ (torusDiffMatrix U *ᵥ ((multiscaleOperator L k Ω U Q a)⁻¹ *ᵥ f))‖ ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖g b‖ ^ 2) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1 ^ 2))) :=
  norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_mulVec_le hgeom ha hγ hQ (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) hF hε hε1 hs hf hg

end Decay

/-! ### Dirichlet conditions -/

section Dirichlet

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

/-- **The multiscale operator with Dirichlet conditions outside `S`**: its restriction to the
fields supported on the sites of `S` (T. Bałaban, CMP 99 (1985), `Ω₀ Δ'_a Ω₀` before (3.25), with
`S = Ω₀`; its inverse is `G'(U)`). It depends only on the links with both ends in `S` and on the
rows of `Q` of the cells meeting `S`. -/
noncomputable def multiscaleOperatorOn (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) :
    Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ :=
  (multiscaleOperator L k Ω U Q a).submatrix Subtype.val Subtype.val

/-- **Weighted `L²` decay of the multiscale Green function with cell weights and Dirichlet
conditions**: the bound of `norm_star_dotProduct_inv_multiscaleOperatorW_mulVec_le` for
`G' = (Ω₀ B_W Ω₀)⁻¹`, with the same constants, for every `S`. -/
theorem norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {f g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1) :
    ‖star g ⬝ᵥ (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val)⁻¹ *ᵥ f)‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))) := by
  have hcell := hQ.cell_le hW₀
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, -⟩ := hQ
  have hL0 : 0 < L := hL
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ := ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  refine Matrix.norm_star_dotProduct_inv_mulVec_le_of_weighted
    (Γ := fun x : {x : (ι → ZMod n) × κ // x.1 ∈ S} ↦ γ / layerScale L k Ω x.1.1 ^ 2)
    (fun x ↦ ?_) (Matrix.sum_mul_norm_sq_le_re_submatrix he
      (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hΩ hblock hW0 hcell)) hs
    (a := fun x ↦ ε * infLayerDist L k Ω F hF x.1.1)
    (Matrix.re_submatrix_exp_conj he
      (re_dotProduct_multiscaleOperatorW_exp_conj hL hLn hΩ hblock ha₁ hW0 hW₁ hQsupp hQent hγ hF
        hε))
    (fun z hz ↦ ?_) hg
  · have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
    positivity
  · simp only [infLayerDist_eq_zero hF (hf z hz), mul_zero]

/-- **Weighted `L²` decay of the covariant derivative of the Green function with cell weights and
Dirichlet conditions**: the bound of
`norm_star_dotProduct_torusDiff_inv_multiscaleOperatorW_mulVec_le` for `D G'`, `D` the covariant
difference on all bonds of the torus of the field extended by `0`. -/
theorem norm_star_dotProduct_torusDiff_inv_submatrix_multiscaleOperatorW_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a₀ a₁ : ℝ} (ha₀ : 0 ≤ a₀) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a₀ γ) {W : (ι → ZMod n) → ℝ}
    (hW₀ : ∀ c, cellWeight L k Ω a₀ c ≤ W c) (hW₁ : ∀ c, W c ≤ cellWeight L k Ω a₁ c)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε < 1)
    {f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} {g : ((ι → ZMod n) × ι) × κ → ℂ}
    (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        (((multiscaleOperatorW U Q W).submatrix Subtype.val Subtype.val :
          Matrix {x : (ι → ZMod n) × κ // x.1 ∈ S} {x : (ι → ZMod n) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
          f))‖ ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a₁ γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖g b‖ ^ 2) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))) := by
  have hcell := hQ.cell_le hW₀
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  obtain ⟨hQsupp, hQent, -⟩ := hQ
  have hL0 : 0 < L := hL
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ (cellWeight_nonneg ha₀ c).trans (hW₀ c)
  have ha₁ : 0 ≤ a₁ := ha₀.trans ((cellWeight_le_cellWeight_iff hL0 0).1 ((hW₀ 0).trans (hW₁ 0)))
  have he : Function.Injective
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) :=
    Subtype.val_injective
  have hΓ : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, 0 < γ / layerScale L k Ω x.1.1 ^ 2 :=
    fun x ↦ by
      have := layerScale_pos (k := k) (Ω := Ω) hL0 x.1.1
      positivity
  have hA := Matrix.sum_mul_norm_sq_le_re_submatrix he
    (sum_div_mul_norm_sq_le_re_dotProduct_multiscaleOperatorW_mulVec hL0 hΩ hblock hW0 hcell)
  have hDm := Matrix.sum_norm_submatrix_mulVec_sq_le he
    (A := multiscaleOperatorW U Q W) fun v ↦
      sum_norm_torusDiffMatrix_mulVec_sq_le_re_multiscaleOperatorW hW0 v
  have hconj := Matrix.re_submatrix_exp_conj he
    (re_dotProduct_multiscaleOperatorW_exp_conj (U := U) hL hLn hΩ hblock ha₁ hW0 hW₁ hQsupp hQent
      hγ hF hε)
  have hcomm := Matrix.sum_norm_submatrix_exp_conj_sub_mulVec_sq_le he
    (sum_norm_torusDiff_exp_conj_sub_mulVec_sq_le_sqrt (U := U) hL hΩ hblock hγ hF hε hε1)
  have h := Matrix.norm_star_dotProduct_mulVec_inv_mulVec_le_of_weighted hΓ hA hDm
    (multiscaleError_nonneg ha₁ hγ) hs hconj hcomm (f := f)
    (fun z hz ↦ by simp only [infLayerDist_eq_zero hF (hf z hz), mul_zero]) hg
  rwa [Real.sq_sqrt (by positivity)] at h

/-- **Weighted `L²` decay of the multiscale Green function with Dirichlet conditions**: the bound
of `norm_star_dotProduct_inv_multiscaleOperator_mulVec_le` for `G' = (Ω₀ B Ω₀)⁻¹`, with the same
constants, for every `S`. -/
theorem norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {f g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1) :
    ‖star g ⬝ᵥ ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f)‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))) :=
  norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_mulVec_le hgeom ha hγ hQ (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) S hF hε hs hf hg

/-- **Weighted `L²` decay of the covariant derivative of the Green function with Dirichlet
conditions**: the bound of `norm_star_dotProduct_torusDiff_inv_multiscaleOperator_mulVec_le` for
`D G'`, `D` the covariant difference on all bonds of the torus of the field extended by `0`. -/
theorem norm_star_dotProduct_torusDiff_inv_multiscaleOperatorOn_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ha : 0 ≤ a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q a γ)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {f : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} {g : ((ι → ZMod n) × ι) × κ → ℂ}
    (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ b, g b ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF b.1.1) :
    ‖star g ⬝ᵥ ((torusDiffMatrix U).submatrix id Subtype.val *ᵥ
        ((multiscaleOperatorOn S L k Ω U Q a)⁻¹ *ᵥ f))‖ ≤
      Real.sqrt (2 * (1 + 16 * Fintype.card ι * Fintype.card κ ^ 2 * ε ^ 2 / γ)) *
        (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ b, ‖g b‖ ^ 2) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))) :=
  norm_star_dotProduct_torusDiff_inv_submatrix_multiscaleOperatorW_mulVec_le hgeom ha hγ hQ
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) S hF hε hε1 hs hf hg

/-- **The decay of Bałaban's `G'(U)` with the couplings `a_j`** (T. Bałaban, CMP 99 (1985), 389,
Theorem 3.1, the `L²` bound (3.46), for `G' = (Ω₀ Δ'_a Ω₀)⁻¹` of (3.24) with the weights
`a_j ℓ^{-2-d}`, `balabanCellWeight`): for an averaging of the cells with lower bound `γ` at the
coupling `a (1 - L⁻²)` and `multiscaleError` at `a` below `1`, the bound of
`norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_mulVec_le`. -/
theorem norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_balabanCellWeight_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) {a : ℝ} (ha : 0 < a) {γ : ℝ} (hγ : 0 < γ)
    (hQ : IsCellAverage L k Ω U Q (a * (1 - 1 / (L : ℝ) ^ 2)) γ)
    (S : Finset (ι → ZMod n)) {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ}
    (hε : 0 ≤ ε) (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε < 1)
    {f g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1) :
    ‖star g ⬝ᵥ (((multiscaleOperatorW U Q (balabanCellWeight L k Ω a)).submatrix Subtype.val
        Subtype.val)⁻¹ *ᵥ f)‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a γ ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 / (γ / layerScale L k Ω x.1.1 ^ 2))) := by
  have hL := hgeom.one_le
  have hq : 1 / (L : ℝ) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by exact_mod_cast hL)
  exact norm_star_dotProduct_inv_submatrix_multiscaleOperatorW_mulVec_le hgeom
    (mul_nonneg ha.le (by linarith)) hγ hQ (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).1)
    (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).2) S hF hε hs hf hg

end Dirichlet

/-! ### The cells as boxes -/

section CellBox

variable {L : ℕ}

omit [DecidableEq ι] in
/-- The coordinates of a corner of a block of side `L ^ j` are multiples of `L ^ j`. -/
theorem val_layerCorner_eq {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (μ : ι) :
    (c μ).val = (c μ).val / L ^ layer k Ω c * L ^ layer k Ω c := by
  have h := congrArg (fun x : ι → ZMod n ↦ (x μ).val) hc
  simp only [layerCorner] at h
  rw [val_blockCorner] at h
  exact h.symm

omit [DecidableEq ι] in
/-- The sites of the box of side `L ^ j(c)` at a corner `c` do not wrap around. -/
theorem val_cornerBoxSite_layer (hL : 0 < L) (hLn : L ^ k ∣ n) {c : ι → ZMod n}
    (hc : layerCorner L k Ω c = c)
    (i : ι → Fin (L ^ layer k Ω c)) (μ : ι) :
    (cornerBoxSite c i μ).val = (c μ).val + i μ ∧ (c μ).val + i μ < n := by
  have hb : 0 < L ^ layer k Ω c := pow_pos hL _
  have hdvd : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hLn
  have hcv := val_layerCorner_eq hc μ
  have hle : (c μ).val + L ^ layer k Ω c ≤ n := by
    obtain ⟨r, hr⟩ := hdvd
    have h1 : (c μ).val < n := ZMod.val_lt _
    have h2 : (c μ).val / L ^ layer k Ω c < r := by
      rw [Nat.div_lt_iff_lt_mul hb]
      calc (c μ).val < n := h1
        _ = r * L ^ layer k Ω c := by rw [mul_comm]; exact hr
    calc (c μ).val + L ^ layer k Ω c
        = ((c μ).val / L ^ layer k Ω c + 1) * L ^ layer k Ω c := by
          conv_lhs => rw [hcv]
          ring
      _ ≤ r * L ^ layer k Ω c := Nat.mul_le_mul_right _ h2
      _ = n := by rw [mul_comm]; exact hr.symm
  have hlt : (c μ).val + i μ < n := by
    have := (i μ).2
    omega
  have hin : (i μ : ℕ) < n := by
    have := (i μ).2
    have := Nat.le_of_dvd (NeZero.pos n) hdvd
    omega
  refine ⟨?_, hlt⟩
  simp only [cornerBoxSite]
  rw [ZMod.val_add_of_lt (by rw [ZMod.val_natCast_of_lt hin]; exact hlt),
    ZMod.val_natCast_of_lt hin]

omit [DecidableEq ι] in
/-- **The box of a corner is its cell**: `c + i` has corner `c`. -/
theorem layerCorner_cornerBoxSite (hL : 0 < L) (hLn : L ^ k ∣ n)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (i : ι → Fin (L ^ layer k Ω c)) : layerCorner L k Ω (cornerBoxSite c i) = c := by
  rw [layerCorner_eq_iff hL hΩ hblock hc, blockCorner_eq_iff hL]
  intro μ
  rw [(val_cornerBoxSite_layer hL hLn hc i μ).1, val_layerCorner_eq hc μ]
  have hb : 0 < L ^ layer k Ω c := pow_pos hL _
  rw [Nat.mul_div_cancel _ hb, Nat.add_comm, Nat.add_mul_div_right _ _ hb,
    Nat.div_eq_of_lt (i μ).2, zero_add]

/-- The offset of a site of the cell of `c` from the corner. -/
def cellOffset {L : ℕ} (hL : 0 < L) (k : ℕ) (Ω : ℕ → Finset (ι → ZMod n)) (c x : ι → ZMod n) :
    ι → Fin (L ^ layer k Ω c) :=
  fun μ ↦ ⟨(x μ - c μ).val % L ^ layer k Ω c, Nat.mod_lt _ (pow_pos hL _)⟩

omit [DecidableEq ι] in
/-- The box sites and the offsets are inverse on the cell. -/
theorem cornerBoxSite_cellOffset (hL : 0 < L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {c x : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (hx : layerCorner L k Ω x = c) : cornerBoxSite c (cellOffset hL k Ω c x) = x := by
  have hb : 0 < L ^ layer k Ω c := pow_pos hL _
  have hbl := (layerCorner_eq_iff hL hΩ hblock hc).1 hx
  rw [blockCorner_eq_iff hL] at hbl
  funext μ
  have hcv := val_layerCorner_eq hc μ
  have hq := hbl μ
  have hle : (c μ).val ≤ (x μ).val := by
    rw [hcv, ← hq]
    exact Nat.div_mul_le_self _ _
  have hsub : (x μ - c μ).val = (x μ).val - (c μ).val := ZMod.val_sub hle
  have hlt : (x μ).val - (c μ).val < L ^ layer k Ω c := by
    have h1 := Nat.lt_div_mul_add (a := (x μ).val) hb
    rw [hq] at h1
    have : (c μ).val = (c μ).val / L ^ layer k Ω c * L ^ layer k Ω c := hcv
    omega
  simp only [cornerBoxSite, cellOffset]
  rw [hsub, Nat.mod_eq_of_lt hlt, ← hsub, ZMod.natCast_zmod_val, add_sub_cancel]

omit [DecidableEq ι] in
theorem cellOffset_cornerBoxSite (hL : 0 < L) (hLn : L ^ k ∣ n) {c : ι → ZMod n}
    (i : ι → Fin (L ^ layer k Ω c)) : cellOffset hL k Ω c (cornerBoxSite c i) = i := by
  funext μ
  have hdvd : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hLn
  have hin : (i μ : ℕ) < n := (i μ).2.trans_le (Nat.le_of_dvd (NeZero.pos n) hdvd)
  ext
  simp only [cellOffset, cornerBoxSite, add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt hin, Nat.mod_eq_of_lt (i μ).2]

/-- **Sums over a cell are sums over its box.** -/
theorem sum_filter_layerCorner_eq {M : Type*} [AddCommMonoid M] (hL : 0 < L) (hLn : L ^ k ∣ n)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) (g : (ι → ZMod n) → M) :
    ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), g x =
      ∑ i : ι → Fin (L ^ layer k Ω c), g (cornerBoxSite c i) := by
  refine sum_nbij' (cellOffset hL k Ω c) (cornerBoxSite c) (fun _ _ ↦ mem_univ _)
    (fun i _ ↦ ?_) (fun x hx ↦ ?_) (fun i _ ↦ cellOffset_cornerBoxSite hL hLn i)
    (fun x hx ↦ ?_)
  · rw [mem_filter]
    exact ⟨mem_univ _, layerCorner_cornerBoxSite hL hLn hΩ hblock hc i⟩
  · rw [mem_filter] at hx
    exact cornerBoxSite_cellOffset hL hΩ hblock hc hx.2
  · rw [mem_filter] at hx
    rw [cornerBoxSite_cellOffset hL hΩ hblock hc hx.2]

end CellBox

/-! ### The covariant axial average of the cells -/

section Axial

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}

/-- **The axial transport of a cell**: along the axial contour (order `o`) from the corner of the
cell of `x` to `x`. -/
def layerTransport {G : Type*} [Group G] (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → G) (x : ι → ZMod n) : G :=
  pathHolonomy (Pi.single · 1) U (layerCorner L k Ω x)
    (axialWord o fun μ ↦ (((x μ - layerCorner L k Ω x μ).val : ℕ) : ℤ))

/-- **The covariant cell sum** `(Q v) (c, i) = (∑_{x ∈ cell c} T(x) v x)_i`, `T` the axial
transport to the corner; the rows of the non-corners vanish. -/
noncomputable def layerCellSumMatrix (o : List ι) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ :=
  of fun b y ↦ if layerCorner L k Ω y.1 = b.1 then
    ((layerTransport o L k Ω U y.1 : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single y.2 1) b.2 else 0

variable {o : List ι}
  {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}

omit [NeZero n] in
theorem layerCellSumMatrix_apply_ne_zero {b y : (ι → ZMod n) × κ}
    (h : layerCellSumMatrix o L k Ω U b y ≠ 0) : layerCorner L k Ω y.1 = b.1 := by
  by_contra hne
  exact h (by simp [layerCellSumMatrix, hne])

omit [NeZero n] in
theorem norm_layerCellSumMatrix_apply_le (b y : (ι → ZMod n) × κ) :
    ‖layerCellSumMatrix o L k Ω U b y‖ ≤ 1 := by
  simp only [layerCellSumMatrix, of_apply]
  split_ifs
  · exact norm_apply_single_le_one _ _ _
  · simp

theorem layerCellSumMatrix_mulVec (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) (i : κ) :
    (layerCellSumMatrix o L k Ω U *ᵥ v) (c, i) =
      (∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (euclideanField v x)) i := by
  simp only [mulVec, dotProduct, layerCellSumMatrix, of_apply, ite_mul, zero_mul]
  rw [Fintype.sum_prod_type]
  dsimp only
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  calc ∑ x, ∑ j, (if layerCorner L k Ω x = c then
        (((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i * v (x, j)
          else 0)
      = ∑ x, (if layerCorner L k Ω x = c then ∑ j,
          (((layerTransport o L k Ω U x : unitary _) :
            EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (EuclideanSpace.single j 1)) i * v (x, j)
          else 0) := sum_congr rfl fun x _ ↦ by split_ifs <;> simp
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun x _ ↦ ?_
        split_ifs
        · rw [apply_eq_sum_apply_single]
          rfl
        · rfl

/-- The squared norm of the cell sum is the squared norm of the transported sum. -/
theorem sum_norm_layerCellSumMatrix_mulVec_sq (v : (ι → ZMod n) × κ → ℂ) (c : ι → ZMod n) :
    ∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2 =
      ‖∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (euclideanField v x)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  exact sum_congr rfl fun i _ ↦ by rw [layerCellSumMatrix_mulVec]

/-- On the box of a corner the cell transport is the corner transport. -/
theorem layerTransport_cornerBoxSite {G : Type*} [Group G] (U : LatticeLink (ι → ZMod n) ι → G)
    (hL : 0 < L) (hLn : L ^ k ∣ n) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (i : ι → Fin (L ^ layer k Ω c)) :
    layerTransport o L k Ω U (cornerBoxSite c i) = cornerBoxTransport o U c i := by
  have hdvd : L ^ layer k Ω c ∣ n := (pow_dvd_pow L (layer_le k Ω c)).trans hLn
  rw [layerTransport, layerCorner_cornerBoxSite hL hLn hΩ hblock hc i, cornerBoxTransport]
  congr 2
  funext μ
  have hin : (i μ : ℕ) < n := (i μ).2.trans_le (Nat.le_of_dvd (NeZero.pos n) hdvd)
  simp only [cornerBoxSite, add_sub_cancel_left]
  rw [ZMod.val_natCast_of_lt hin]

omit [DecidableEq κ] in
/-- The energy of the bonds of the box is at most the energy of the cell. -/
theorem covariantCornerBoxEnergy_le_cellEnergy (hL : 0 < L) (hLn : L ^ k ∣ n)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hblock : ∀ j, 1 ≤ j → j ≤ k → ∀ x y, blockCorner L j x = blockCorner L j y → x ∈ Ω j →
      y ∈ Ω j) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    (φ : (ι → ZMod n) → EuclideanSpace ℂ κ) :
    covariantCornerBoxEnergy U c (L ^ layer k Ω c) φ ≤ cellEnergy L k Ω U c φ := by
  set term : (ι → ZMod n) → ι → ℝ := fun x μ ↦
    ‖(U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (φ (x + Pi.single μ 1)) - φ x‖ ^ 2
  have hcell : cellEnergy L k Ω U c φ = ∑ x, ∑ μ,
      if layerCorner L k Ω x = c ∧ layerCorner L k Ω (x + Pi.single μ 1) = c then term x μ
        else 0 := rfl
  have h1 : ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ∑ μ,
      (if layerCorner L k Ω (x + Pi.single μ 1) = c then term x μ else 0) ≤
        cellEnergy L k Ω U c φ := by
    rw [hcell, sum_filter]
    refine sum_le_sum fun x _ ↦ ?_
    split_ifs with hx
    · refine sum_le_sum fun μ _ ↦ ?_
      split_ifs with h1 h2 <;> simp_all
    · exact sum_nonneg fun μ _ ↦ by split_ifs <;> positivity
  refine le_trans ?_ h1
  rw [sum_filter_layerCorner_eq hL hLn hΩ hblock hc, covariantCornerBoxEnergy]
  refine sum_le_sum fun i _ ↦ sum_le_sum fun μ _ ↦ ?_
  split_ifs with h hcor
  · rw [cornerBoxSite_update c i h]
  · exfalso
    apply hcor
    rw [← cornerBoxSite_update c i h]
    exact layerCorner_cornerBoxSite hL hLn hΩ hblock hc _
  · positivity
  · exact le_rfl

variable [LinearOrder ι]

/-- The lower bound constant of the cells: `(1 - θ) min (2 / d, a) - (θ⁻¹ - 1) d³ ε₀²`. -/
noncomputable def cellBound (d : ℕ) (θ a ε₀ : ℝ) : ℝ :=
  (1 - θ) * min (2 / (d : ℝ)) a - (θ⁻¹ - 1) * (d : ℝ) ^ 3 * ε₀ ^ 2

/-- **The cell bound for the axial average** (T. Bałaban, CMP 89 (1983) (1.8); CMP 99 (1985)
(3.35)–(3.42) in the form used for the lower bound). If on the cell of every corner `c` the
plaquettes are within `ε₀ ℓ(c)^{-2}` of `1`, then for `0 < θ ≤ 1` and `a ≥ 0`,
`cellBound ℓ(c)^{-2} ∑_{cell} ‖v‖² ≤ cellEnergy + W ∑ ‖Q v‖²` with the axial cell sum `Q`. -/
theorem cellBound_div_mul_le (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) (v : (ι → ZMod n) × κ → ℂ)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) :
    cellBound (Fintype.card ι) θ a ε₀ / layerScale L k Ω c ^ 2 *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖euclideanField v x‖ ^ 2 ≤
      cellEnergy L k Ω U c (euclideanField v) +
        cellWeight L k Ω a c * ∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2 := by
  obtain ⟨hL, hLn, hΩ, hblock⟩ := hgeom
  have hL0 : 0 < L := hL
  set φ := euclideanField v
  set ℓ := L ^ layer k Ω c
  have hℓ0 : 0 < ℓ := pow_pos hL0 _
  have : NeZero ℓ := ⟨hℓ0.ne'⟩
  have hℓn : ℓ ≤ n :=
    Nat.le_of_dvd (NeZero.pos n) ((pow_dvd_pow L (layer_le k Ω c)).trans hLn)
  have hscale : layerScale L k Ω c = (ℓ : ℝ) := by simp [layerScale, ℓ]
  have hℓR : (0 : ℝ) < ℓ := by exact_mod_cast hℓ0
  have hδ : 0 ≤ ε₀ / layerScale L k Ω c ^ 2 := by rw [hscale]; positivity
  have hbox := mul_sum_norm_sq_le_covariantCornerBoxEnergy ho ho' hℓn c (hU c hc) hδ hθ hθ1 ha φ
  have hK : (1 - θ) * min (2 / (Fintype.card ι : ℝ)) a -
      (θ⁻¹ - 1) * (Fintype.card ι : ℝ) ^ 3 * ((ℓ : ℝ) ^ 2 * (ε₀ / layerScale L k Ω c ^ 2)) ^ 2 =
      cellBound (Fintype.card ι) θ a ε₀ := by
    rw [cellBound, hscale]
    field_simp
  rw [hK] at hbox
  -- back to the cell
  have hS : ∑ i : ι → Fin ℓ, ‖φ (cornerBoxSite c i)‖ ^ 2 =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2 :=
    (sum_filter_layerCorner_eq hL0 hLn hΩ hblock hc (fun x ↦ ‖φ x‖ ^ 2)).symm
  have hT : ∑ i : ι → Fin ℓ, ((cornerBoxTransport o U c i : unitary _) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (φ (cornerBoxSite c i)) =
      ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c),
        ((layerTransport o L k Ω U x : unitary _) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (φ x) := by
    rw [sum_filter_layerCorner_eq hL0 hLn hΩ hblock hc]
    exact sum_congr rfl fun i _ ↦ by rw [layerTransport_cornerBoxSite U hL0 hLn hΩ hblock hc i]
  rw [hS, hT, ← sum_norm_layerCellSumMatrix_mulVec_sq] at hbox
  have hE := covariantCornerBoxEnergy_le_cellEnergy (U := U) hL0 hLn hΩ hblock hc φ
  have hQ0 : 0 ≤ ∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ by positivity
  rw [cellWeight, hscale, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc cellBound (Fintype.card ι) θ a ε₀ *
        ∑ x ∈ univ.filter (fun x ↦ layerCorner L k Ω x = c), ‖φ x‖ ^ 2
      ≤ (ℓ : ℝ) ^ 2 * covariantCornerBoxEnergy U c ℓ φ +
          a * ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2 := hbox
    _ ≤ (ℓ : ℝ) ^ 2 * cellEnergy L k Ω U c φ +
          a * ((ℓ : ℝ) ^ Fintype.card ι)⁻¹ *
            ∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2 := by gcongr
    _ = (cellEnergy L k Ω U c φ + a / (ℓ : ℝ) ^ (2 + Fintype.card ι) *
          ∑ i, ‖(layerCellSumMatrix o L k Ω U *ᵥ v) (c, i)‖ ^ 2) * (ℓ : ℝ) ^ 2 := by
        field_simp
        ring

/-- **The covariant axial cell sum is an averaging of the cells** with lower bound
`cellBound d θ a ε₀`, if on the cell of every corner `c` the plaquettes are within `ε₀ ℓ(c)^{-2}`
of `1` (the multiscale regularity of T. Bałaban, CMP 99 (1985) (3.35), in the form used). -/
theorem isCellAverage_layerCellSumMatrix (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a) :
    IsCellAverage L k Ω U (layerCellSumMatrix o L k Ω U) a (cellBound (Fintype.card ι) θ a ε₀) :=
  ⟨fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h, fun _ _ ↦ norm_layerCellSumMatrix_apply_le _ _,
    fun v _ hc ↦ cellBound_div_mul_le hgeom ho ho' hε₀ hU hθ hθ1 ha v hc⟩

/-- **The multiscale covariant Green function with Dirichlet conditions decays in `L²`,
uniformly** (T. Bałaban, CMP 99 (1985), Theorem 3.1, the `L²` bound (3.46) for `G'(U)`, in units
of the fine spacing and with the factor `ℓ_j ℓ_{j'}` in place of `ℓ_j²`). On the torus with nested
domains of blocks, for a gauge field whose plaquettes on every cell of corner `c` are within
`ε₀ ℓ(c)^{-2}` of `1`, the operator `Ω₀ (Δ_U + Q'* a Q') Ω₀` with the covariant axial cell sum
satisfies, for `f` supported on `F` and `ε ρ_F ≥ D₀` on the support of `g`,
`‖⟨g, G' f⟩‖ ≤ (1 - s)⁻¹ e^{-D₀} (∑ ℓ² ‖g‖² / γ)^{1/2} (∑ ℓ² ‖f‖² / γ)^{1/2}`,
`γ = cellBound > 0`, `s = multiscaleError < 1`; the constants depend only on `d`, the number of
colours, `θ`, `a`, `ε₀` and `ε`, not on `n`, `k`, the domains, `Ω₀` or the field. -/
theorem norm_star_dotProduct_inv_multiscaleOperatorOn_layerCellSum_mulVec_le
    (hgeom : IsMultiscaleGeometry L k Ω) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ε₀ : ℝ}
    (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ ε₀ / layerScale L k Ω c ^ 2)
    {θ a : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ha : 0 ≤ a)
    (hγ : 0 < cellBound (Fintype.card ι) θ a ε₀) (S : Finset (ι → ZMod n))
    {F : Finset (ι → ZMod n)} (hF : F.Nonempty) {ε : ℝ} (hε : 0 ≤ ε)
    (hs : multiscaleError (Fintype.card ι) (Fintype.card κ) a
      (cellBound (Fintype.card ι) θ a ε₀) ε < 1)
    {f g : {x : (ι → ZMod n) × κ // x.1 ∈ S} → ℂ} (hf : ∀ x, f x ≠ 0 → x.1.1 ∈ F) {D₀ : ℝ}
    (hg : ∀ x, g x ≠ 0 → D₀ ≤ ε * infLayerDist L k Ω F hF x.1.1) :
    ‖star g ⬝ᵥ ((multiscaleOperatorOn S L k Ω U (layerCellSumMatrix o L k Ω U) a)⁻¹ *ᵥ f)‖ ≤
      (1 - multiscaleError (Fintype.card ι) (Fintype.card κ) a
        (cellBound (Fintype.card ι) θ a ε₀) ε)⁻¹ * Real.exp (-D₀) *
        (Real.sqrt (∑ x, ‖g x‖ ^ 2 /
            (cellBound (Fintype.card ι) θ a ε₀ / layerScale L k Ω x.1.1 ^ 2)) *
          Real.sqrt (∑ x, ‖f x‖ ^ 2 /
            (cellBound (Fintype.card ι) θ a ε₀ / layerScale L k Ω x.1.1 ^ 2))) :=
  norm_star_dotProduct_inv_multiscaleOperatorOn_mulVec_le hgeom ha hγ
    (isCellAverage_layerCellSumMatrix hgeom ho ho' hε₀ hU hθ hθ1 ha) S hF hε hs hf hg

end Axial

end LatticeGauge.Multiscale
