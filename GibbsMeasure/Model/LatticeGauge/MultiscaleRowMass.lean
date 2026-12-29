/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineMass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLift

/-!
# The mass term of every matrix of averages of the `1`-forms

On the torus `(ℤ/n)^ι` with the bonds of the levels, for a matrix `Q` of averages of the
`1`-forms indexed by the bonds of the levels, the mass term `S Qᴴ W Q S` (`W` the weights
`a (L^j)^{-d-4}`, `levelBondWeight`; `S` the scale of the base site) is controlled by the block
Schur norm of its normalised form `Y = W^{1/2} Q S`:

* `blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq`: `𝒩_ν(S Qᴴ W Q S) ≤ y²` whenever
  `𝒩_ν(Y) ≤ y` (rows of `Y` labelled by their bond with the pseudometric of the anchors, columns
  by the corners of the cells), for every `Q`; at the covariant line sums this is the step of
  `blockSchurNorm_scale_lineMass_scale_le` after `blockSchurNorm_lineMass_le`.

**A class of rows.** Let every row `c` (corner `y_c`, `m_c = L^{lev c}`) read only the bonds within
graph distance `R m_c` of `y_c` and satisfy
`‖(Q v)_c - W_c (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²` for a unitary `W_c`
(`Q(U)` the covariant line sums of a unitary field `U`), on a geometry with `2 (R + 1) L ≤ ϱ`.

* `layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`: on the ball of a row,
  `ℓ ≤ m_c L` and the corners are within `R_D = (R + 1) L + d` of the anchor of the row.
* `levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row`, `blockNorm_scale_mulVec_le_of_row`: every
  block of a row of `Y` is at most `√(2 a (1 + q² L²))` (the model row by Jensen, the defect on
  the ball); `blockNorm_scale_mulVec_le_exp_of_row`: it decays as `e^{r R_D} e^{-r D(a_c, z)}`.
* `blockSchurNorm_scale_mul_scale_le_of_rows`:
  `𝒩_ν(Y) ≤ √(2 a (1 + q² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ` for a rate `σ > 0` with the counting
  condition (`sum_exp_neg_layerDist_corner_add_anchor_le`), and
  `blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows` the mass term `≤ y²`.
* `levelLineSumMatrix_block_eq_zero_of_lt_dist`,
  `blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows_lineSum`,
  `blockSchurNorm_scale_mul_scale_le_sq_of_rows_lineSum_const_univ`: the covariant line sums of
  every unitary field satisfy the hypotheses (`R = d + 1`, `W_c = 1`, `q = 0`), jointly with the
  geometry at the constant domains.
* With colour blocks of `Q` at most `K m_c`: `blockNorm_scale_mulVec_bond_le_of_row` (the bond
  blocks of `Y` are at most `√a K √(L^{d+2}) ℓ(x)^{-d/2}`) and
  `norm_euclideanField_scale_mass_scale_mulVec_le_of_rows`: the row of `S Qᴴ W Q S` at a bond
  `(x, ν)` is at most `v_Q ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖` (`y` the corner of `x`),
  `v_Q = √a K √(L^{d+2}) √(2 a (1 + q² L²)) e^{2 μ R_D} 2 d κ_σ e^{σ R_D}`; at the covariant line
  sums `K = 1` (`norm_levelLineSumMatrix_block_le`,
  `norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum`).
-/

@[expose] public section

open Finset Matrix
open scoped NNReal Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

/-- **The mass term of a matrix of averages from its normalised form**: for every matrix `Q` of
averages of the `1`-forms indexed by the bonds of the levels, every coupling `a ≥ 0` and `ν ≥ 0`,
if the block Schur norm at rate `ν` of `Y = W^{1/2} Q S` (rows labelled by their bond, columns
by the corners of their cells, the pseudometric `D(π ·, π ·)` with `π` the anchor of a bond and
the identity on the corners) is at most `y`, then the block Schur norm at rate `ν` of
`S Qᴴ W Q S` (blocks the cells of the base sites, the layer distance of their corners) is at most
`y²`, `W` the weights `a (L^j)^{-d-4}` (`levelBondWeight`) and `S` the scale `ℓ` of the base site:
`S Qᴴ W Q S = Yᴴ 1 Yᴴᴴ`, the block Schur norm of such a product through the labels of the bonds
(`l2_blockSchurNorm_mul_mul_conjTranspose_le`) and of `1` (`l2_blockSchurNorm_one_le`). -/
theorem blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a)
    {ν : ℝ} (hν : 0 ≤ ν) {y : ℝ}
    (hY : (blockSchurNorm (expWeight ν fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond S L k Ω ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) : ℝ) ≤
      y) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      y ^ 2 := by
  set anc : LevelBond S L k Ω → ι → ZMod n := fun c ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hanc
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond S L k Ω ↦
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (Sum.elim id anc u) (Sum.elim id anc v) with hD
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hstar (x : ℝ) : star (x : ℂ) = x := Complex.conj_ofReal x
  have hYY : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      (Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) =
      Yᴴ * (1 : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ) * Yᴴᴴ := by
    have hW : diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) =
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold levelBondWeight; positivity)]
    rw [conjTranspose_conjTranspose, Matrix.mul_one, hYdef, conjTranspose_mul, conjTranspose_mul,
      diagonal_conjTranspose, diagonal_conjTranspose, hW]
    simp only [Pi.star_def, hstar, Matrix.mul_assoc]
  have hw : ∀ i j k, expWeight ν D i k ≤ expWeight ν D i j * expWeight ν D j k :=
    expWeight_le_mul hν fun x y z ↦
      layerDist_triangle torus_connected (Nat.cast_nonneg L) _ _ _
  have hsymm : ∀ y y', expWeight ν D y y' = expWeight ν D y' y := fun y y' ↦
    NNReal.coe_inj.1 (by
      rw [coe_expWeight, coe_expWeight, hD]
      simp only
      rw [layerDist_comm (Nat.cast_nonneg L)])
  have hdiag : ∀ y, expWeight ν D y y ≤ 1 := fun y ↦ le_of_eq (NNReal.coe_inj.1 (by
    rw [coe_expWeight, hD]
    simp only
    rw [layerDist_self (Nat.cast_nonneg L), mul_zero, Real.exp_zero, NNReal.coe_one]))
  set pc := fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1
  set pr := fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  have h1 := Matrix.l2_blockSchurNorm_le_of_injective (𝕜 := ℂ) Sum.inl_injective
    (expWeight ν D) pc pc
    (Yᴴ * (1 : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ) * Yᴴᴴ)
  have h2 := l2_blockSchurNorm_mul_mul_conjTranspose_le hw hsymm (Sum.inl ∘ pc) pr Yᴴ
    (1 : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ)
  have hT := l2_blockSchurNorm_conjTranspose (w := expWeight ν D) pr (Sum.inl ∘ pc) Y
  rw [show (fun y y' ↦ expWeight ν D y' y) = expWeight ν D from
    funext fun y ↦ funext fun y' ↦ (hsymm y y').symm] at hT
  rw [hT] at h2
  have h4 := l2_blockSchurNorm_one_le (𝕜 := ℂ) hdiag pr
  rw [hYY]
  refine h1.trans ?_
  refine (NNReal.coe_le_coe.2 h2).trans ?_
  rw [NNReal.coe_mul, NNReal.coe_pow]
  have hN0 : (0 : ℝ) ≤ blockSchurNorm (expWeight ν D) pr (Sum.inl ∘ pc) Y := NNReal.coe_nonneg _
  calc (blockSchurNorm (expWeight ν D) pr (Sum.inl ∘ pc) Y : ℝ) ^ 2 *
        (blockSchurNorm (expWeight ν D) pr pr 1 : ℝ)
      ≤ y ^ 2 * 1 :=
        mul_le_mul (pow_le_pow_left₀ hN0 hY 2) h4 (NNReal.coe_nonneg _) (sq_nonneg _)
    _ = y ^ 2 := mul_one _

/-- **Witness of the hypothesis of `blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq`**: at
the covariant line sums of the bonds of the levels, for every unitary field `U` (curved fields
included), on every multiscale geometry separated by `4 d L ≤ ϱ`, the bound of the normalised form
holds with `y = √a max(2 L^d, 4 d) e^{ν (4 d L + 4)}` (`blockSchurNorm_lineMass_le`), so the mass
term is at most `y²`.
Exercises: (i) premise satisfiability, at every field; the conclusion is the model bound
`blockSchurNorm_scale_lineMass_scale_le` up to the constant (`y²` in place of
`a (2 M e^{ν R_Q})²`). -/
theorem blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_lineSum (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {ν : ℝ} (hν : 0 ≤ ν) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((levelLineSumMatrix S o L k Ω U)ᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix S o L k Ω U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      (√a * (((max (2 * L ^ Fintype.card ι) (4 * Fintype.card ι) : ℕ) : ℝ) *
        Real.exp (ν * (4 * Fintype.card ι * L + 4)))) ^ 2 :=
  blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq _ ha hν
    (blockSchurNorm_lineMass_le o hgeom hϱ hsep U ha hν)

/-- **The ball of a row of the levels**: on a multiscale geometry separated at `ϱ` with
`2 (R + 1) L ≤ ϱ`, a site `x` within graph distance `R m_c` of the corner `y_c` of a bond `c` of
the levels, `m_c = L^{lev c}`, has `ℓ(x) ≤ m_c L`, and its corner is within layer distance
`(R + 1) L + d` of the anchor of `c` (its end block of layer `lev c`): the anchor is within
`ℓ¹` distance `(R + 1) m_c` of `x` (`local_layers_radius` at the anchor, `r₀ = R + 1`) and a site
is within layer distance `d` of its corner (`layerDist_layerCorner_le`). -/
theorem layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) (c : LevelBond S L k Ω) {x : ι → ZMod n}
    (hx : ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x c.1.1.2 : ℝ) ≤
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)) :
    layerScale L k Ω x ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) * L ∧
      layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
        (L : ℝ) k Ω (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
        (layerCorner L k Ω x) ≤ ((R : ℝ) + 1) * L + Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  obtain ⟨r, hr⟩ : ∃ r : ι → ZMod n, r = if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
      else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := ⟨_, rfl⟩
  rw [← hr]
  have hlay : layer k Ω r = c.1.1.1 := by
    rw [hr]
    exact (layer_anchor_of_isLevelBond hgeom hjk c.2).1
  have hry : torusDist r c.1.1.2 ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    rw [hr]
    split_ifs
    · rw [torusDist_self]
      positivity
    · have h := Abelian.torusDist_add_intCast_le c.1.1.2
        (((L ^ (c.1.1.1 : ℕ) : ℕ) : ℤ) • (Pi.single c.1.2 1 : ι → ℤ))
      have e : (fun μ ↦ (((((L ^ (c.1.1.1 : ℕ) : ℕ) : ℤ) • (Pi.single c.1.2 1 : ι → ℤ)) μ :
          ℤ) : ZMod n)) = (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) := by
        ext μ
        by_cases hμ : μ = c.1.2
        · subst hμ
          simp
        · simp [Pi.single_eq_of_ne hμ]
      rw [e] at h
      refine h.trans (le_of_eq ?_)
      rw [Fintype.sum_eq_single c.1.2 fun μ hμ ↦ by simp [Pi.single_eq_of_ne hμ]]
      simp
  have hyx : torusDist c.1.1.2 x ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    rw [torusDist_eq_dist, SimpleGraph.dist_comm]
    exact hx
  have hrx : torusDist r x ≤ ((R : ℝ) + 1) * (L : ℝ) ^ layer k Ω r := by
    rw [hlay]
    linarith [torusDist_triangle r c.1.1.2 x]
  obtain ⟨-, hlx, hD⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep
    (by positivity) hR hrx
  refine ⟨?_, ?_⟩
  · rw [layerScale, ← pow_succ]
    exact pow_le_pow_right₀ hL1 (by omega)
  · have hc := layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block x
    rw [layerDist_comm hL0.le] at hc
    linarith [layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0.le r x
      (layerCorner L k Ω x)]

/-- **The scaled row of a matrix of averages close to a unitary image of the covariant line sums**:
on a multiscale geometry separated at `ϱ` with `2 (R + 1) L ≤ ϱ`, if the row `c` of `Q` satisfies
`‖(Q v)_c - W (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²` for every `1`-form `v`
(`W` unitary, `Q(U)` the covariant line sums of a unitary field `U`, `(·)_c` the colour vector of
the row `c`, `m_c = L^{lev c}`), then `W_c ‖(Q S f)_c‖² ≤ 2 a (1 + q² L²) ∑ ‖f‖²` for every `f`,
`W_c = a m_c^{-(d+4)}` (`levelBondWeight`) and `S` the scale `ℓ` of the base site: the model row by
Jensen (`levelBondWeight_mul_norm_levelLineSum_scale_sq_le`), the defect by `ℓ ≤ m_c L` on the
ball (`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`). -/
theorem levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ}
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (c : LevelBond S L k Ω)
    (W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (hc : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
        q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    (f : ((ι → ZMod n) × ι) × κ → ℂ) :
    levelBondWeight (Fintype.card ι) L c.1.1.1 a *
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) (c, i) :
          EuclideanSpace ℂ κ)‖ ^ 2 ≤
      2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2) * ∑ b, ‖f b‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  set v : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b with hv
  obtain ⟨x, hx⟩ : ∃ x : EuclideanSpace ℂ κ, x = WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) :=
    ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y : EuclideanSpace ℂ κ,
      y = WithLp.toLp 2 fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i) := ⟨_, rfl⟩
  rw [← hx]
  have hdef := hc v
  rw [← hx, ← hy] at hdef
  -- the model row (Jensen)
  have hy' : y = levelLineSum o L c.1.1.1 U v c.1.1.2 c.1.2 := by
    rw [hy]
    ext i
    rw [PiLp.toLp_apply, levelLineSumMatrix_mulVec]
  have h1 : levelBondWeight (Fintype.card ι) L c.1.1.1 a * ‖y‖ ^ 2 ≤ a * ∑ b, ‖f b‖ ^ 2 := by
    rw [hy']
    exact levelBondWeight_mul_norm_levelLineSum_scale_sq_le o hgeom
      (Nat.le_of_lt_succ c.1.1.1.2) c.2 U ha f
  -- the unitary image and the triangle inequality
  have h2 : ‖x‖ ≤ ‖y‖ + ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ := by
    calc ‖x‖ = ‖(W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y +
          (x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y)‖ := by
          rw [add_sub_cancel]
      _ ≤ ‖(W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ +
          ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ := norm_add_le _ _
      _ = ‖y‖ + ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ := by
          rw [Unitary.norm_map]
  have h3 : ‖x‖ ^ 2 ≤
      2 * ‖y‖ ^ 2 + 2 * ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ ^ 2 := by
    have h4 := pow_le_pow_left₀ (norm_nonneg x) h2 2
    nlinarith [sq_nonneg (‖y‖ - ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖)]
  -- the defect on the ball
  have hball : ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
        (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2 ≤
      ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ∑ b, ‖f b‖ ^ 2 := by
    have hterm : ∀ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
          (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
        ‖euclideanField v b‖ ^ 2 ≤
          ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ‖euclideanField f b‖ ^ 2 := by
      intro b hb
      have hℓ := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR c
        (mem_filter.1 hb).2).1
      have hℓ0 : 0 ≤ layerScale L k Ω b.1 := (layerScale_pos hL _).le
      have he : euclideanField v b = (layerScale L k Ω b.1 : ℂ) • euclideanField f b := by
        ext i
        simp [hv, euclideanField]
      rw [he, norm_smul, Complex.norm_real, Real.norm_of_nonneg hℓ0, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hℓ0 hℓ 2) (sq_nonneg _)
    calc _ ≤ ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
            (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
          ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ‖euclideanField f b‖ ^ 2 := sum_le_sum hterm
      _ ≤ ∑ b, ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ‖euclideanField f b‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
      _ = ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ∑ b, ‖f b‖ ^ 2 := by
          rw [sum_norm_sq_eq_sum_norm_euclideanField_sq f, mul_sum]
  have hw0 : 0 ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a := by
    unfold levelBondWeight
    positivity
  have hq0 : 0 ≤ q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) := by positivity
  have h5 : levelBondWeight (Fintype.card ι) L c.1.1.1 a *
      ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ ^ 2 ≤
      levelBondWeight (Fintype.card ι) L c.1.1.1 a *
        (q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          (((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ∑ b, ‖f b‖ ^ 2)) :=
    mul_le_mul_of_nonneg_left (hdef.trans (mul_le_mul_of_nonneg_left hball hq0)) hw0
  have h6 : levelBondWeight (Fintype.card ι) L c.1.1.1 a *
      (q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ 2 * ∑ b, ‖f b‖ ^ 2)) =
      a * (q ^ 2 * (L : ℝ) ^ 2) * ∑ b, ‖f b‖ ^ 2 := by
    unfold levelBondWeight
    field_simp
    ring
  calc levelBondWeight (Fintype.card ι) L c.1.1.1 a * ‖x‖ ^ 2
      ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a * (2 * ‖y‖ ^ 2 +
          2 * ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 hw0
    _ = 2 * (levelBondWeight (Fintype.card ι) L c.1.1.1 a * ‖y‖ ^ 2) +
        2 * (levelBondWeight (Fintype.card ι) L c.1.1.1 a *
          ‖x - (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) y‖ ^ 2) := by ring
    _ ≤ 2 * (a * ∑ b, ‖f b‖ ^ 2) + 2 * (a * (q ^ 2 * (L : ℝ) ^ 2) * ∑ b, ‖f b‖ ^ 2) := by
        rw [← h6]
        linarith
    _ = 2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2) * ∑ b, ‖f b‖ ^ 2 := by ring

/-- **The square sum of a row of the normalised form `Y = W^{1/2} Q S`**: for every matrix `Q` of
averages of the `1`-forms indexed by the bonds of the levels, every row `c` and every `f`,
`∑_i ‖(Y f)(c, i)‖² = W_c ‖(Q S f)_c‖²`, `W_c = a m_c^{-(d+4)}` (`levelBondWeight`), `S` the
scale `ℓ` of the base site, `(·)_c` the colour vector of the row `c`. -/
theorem sum_norm_sq_mulVec_scale_apply_eq {a : ℝ} (ha : 0 ≤ a)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (c : LevelBond S L k Ω)
    (f : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ i, ‖((diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) *ᵥ f)
          (c, i)‖ ^ 2 =
      levelBondWeight (Fintype.card ι) L c.1.1.1 a *
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) (c, i) :
          EuclideanSpace ℂ κ)‖ ^ 2 := by
  have hS : (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) *ᵥ
      f) = fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b :=
    funext fun b ↦ mulVec_diagonal _ _ _
  have hY : ∀ i, ((diagonal (fun r : LevelBond S L k Ω × κ ↦
        ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) *ᵥ f)
        (c, i) =
      ((√(levelBondWeight (Fintype.card ι) L c.1.1.1 a) : ℝ) : ℂ) *
        (Q *ᵥ fun b ↦ (layerScale L k Ω b.1.1 : ℂ) * f b) (c, i) :=
    fun i ↦ by
      rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal, hS]
  simp only [hY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, ← mul_sum]
  rw [Real.sq_sqrt (by unfold levelBondWeight; positivity)]
  simp only [EuclideanSpace.norm_sq_eq]

/-- **The blocks of a row of the normalised form `Y = W^{1/2} Q S`** of a matrix of averages close
to a unitary image of the covariant line sums: under the hypotheses of
`levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row` at the row `c`, every block of the block row
of `c` (rows labelled by their bond, columns by the corners of their cells) has norm at most
`√(2 a (1 + q² L²))`, for every unitary field. -/
theorem blockNorm_scale_mulVec_le_of_row (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ}
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (c : LevelBond S L k Ω)
    (W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (hc : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
        q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    (v : (ι → ZMod n) ⊕ LevelBond S L k Ω) :
    blockNorm (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))
      (Sum.inr c) v ≤
      √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) := by
  set p := fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  set qc := fun b : ((ι → ZMod n) × ι) × κ ↦
    (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω)
  have hC : 0 ≤ 2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2) := by positivity
  rw [blockNorm]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (Real.sqrt_nonneg _) fun f ↦ ?_
  rw [Real.sq_sqrt hC, blockIndicator_mulVec_eq]
  set f' : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ if qc b = v then f b else 0 with hf'def
  have hf' : ∑ b, ‖f' b‖ ^ 2 ≤ ∑ b, ‖f b‖ ^ 2 := sum_le_sum fun b _ ↦ by
    simp only [hf'def]
    split_ifs
    · exact le_refl _
    · rw [norm_zero, zero_pow two_ne_zero]
      positivity
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hX : ∀ r, (blockIndicator p qc Y (Sum.inr c) v *ᵥ f') r =
      if p r = Sum.inr c then (Y *ᵥ f') r else 0 := by
    intro r
    simp only [mulVec, dotProduct, blockIndicator_apply]
    split_ifs with hr
    · refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb : qc b = v
      · simp [hr, hb]
      · simp [hf'def, hb]
    · simp [hr]
  simp only [hX]
  rw [Fintype.sum_prod_type, sum_eq_single c (fun c' _ hc' ↦ by
    simp [p, hc']) (by simp)]
  simp only [p, ite_true]
  rw [sum_norm_sq_mulVec_scale_apply_eq ha Q c f']
  exact (levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row o hgeom hsep hR U ha Q c W hc
    f').trans (mul_le_mul_of_nonneg_left hf' hC)

/-- **The counting over the corners and the anchors together**: on a multiscale geometry separated
at `ϱ > 1`, for a rate `σ > 0` with the counting condition `2 d log L ≤ (σ / 2)(ϱ - 1)`, the sum
over the corners `z` of `e^{-σ D(x, z)}` plus the sum over the bonds `c` of the levels of
`e^{-σ D(x, a_c)}` (`a_c` the anchor of `c`) is at most `(1 + 2 d) κ_σ`
(`sum_exp_neg_layerDist_corner_le`, `sum_exp_neg_layerDist_anchor_le`). -/
theorem sum_exp_neg_layerDist_corner_add_anchor_le (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {σ : ℝ} (hσ : 0 < σ) (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (x : ι → ZMod n) :
    ∑ z ∈ univ.filter (fun y : ι → ZMod n ↦ layerCorner L k Ω y = y),
        Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x z)) +
      ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) ≤
      (1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ := by
  have h1 := sum_exp_neg_layerDist_corner_le hgeom hϱ hsep hσ le_rfl hcond x
  have h2 : ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      Real.exp (-(σ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω x
        (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)))) ≤
      2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ :=
    sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep hσ hcond
      (fun c ↦ if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n))
      (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
      (fun z ↦ card_filter_anchor_eq_le hgeom z) x
  linarith

/-- **The cell blocks of a row reading a ball decay from its anchor**: on a multiscale geometry
separated at `ϱ` with `2 (R + 1) L ≤ ϱ`, if the row `c` of `Q` reads only the bonds within graph
distance `R m_c` of its corner and satisfies the comparison of
`levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row` with a unitary `W`, then for every rate
`r ≥ 0` and every corner `z` the block of `Y = W^{1/2} Q S` at the row `c` and the cell of `z` is
at most `√(2 a (1 + q² L²)) e^{r R_D} e^{-r D(a_c, z)}`, `R_D = (R + 1) L + d`, `a_c` the anchor of
`c`: the block vanishes unless the cell meets the ball, and then `D(a_c, z) ≤ R_D`
(`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`,
`blockNorm_scale_mulVec_le_of_row`). -/
theorem blockNorm_scale_mulVec_le_exp_of_row (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ}
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (c : LevelBond S L k Ω)
    (hfar : ∀ b : (ι → ZMod n) × ι, (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (hc : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
          (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
        q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
            ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
              (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    {r : ℝ} (hr : 0 ≤ r) (z : ι → ZMod n) :
    blockNorm (fun r : LevelBond S L k Ω × κ ↦ (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) : (ι → ZMod n) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))
      (Sum.inr c) (Sum.inl z) ≤
      √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) z)) := by
  have hyb0 : 0 ≤ √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) := Real.sqrt_nonneg _
  have hpos : 0 ≤ √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
      Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
      Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
        (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
          else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) z)) :=
    mul_nonneg (mul_nonneg hyb0 (Real.exp_pos _).le) (Real.exp_pos _).le
  by_cases h : ∃ b : (ι → ZMod n) × ι, layerCorner L k Ω b.1 = z ∧
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
        b.1 c.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)
  · obtain ⟨b, hbz, hbd⟩ := h
    have hDz := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR c
      hbd).2
    rw [hbz] at hDz
    have h1 : 1 ≤ Real.exp (r * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        Real.exp (-(r * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) z)) := by
      rw [← Real.exp_add]
      have h3 := mul_le_mul_of_nonneg_left hDz hr
      exact Real.one_le_exp (by linarith)
    calc _ ≤ √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) :=
          blockNorm_scale_mulVec_le_of_row o hgeom hsep hR U ha Q c W hc (Sum.inl z)
      _ ≤ _ := (le_mul_of_one_le_right hyb0 h1).trans_eq (mul_assoc _ _ _).symm
  · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ ?_]
    · exact hpos
    obtain ⟨c'', i⟩ := r
    obtain ⟨b', i'⟩ := b
    have hrc : c'' = c := Sum.inr_injective hr
    have hbz : layerCorner L k Ω b'.1 = z := Sum.inl_injective hb
    have hfar' : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod n))).dist b'.1 c.1.1.2 : ℝ) :=
      lt_of_not_ge fun hle ↦ h ⟨b', hbz, hle⟩
    have hQ0 : Q (c'', i) (b', i') = 0 := by
      rw [hrc]
      have h0 := congrFun (congrFun (hfar b' hfar') i) i'
      simpa using h0
    rw [mul_diagonal, diagonal_mul, hQ0, mul_zero, zero_mul]

/-- **The normalised form of a class of rows is uniformly local**: on a multiscale geometry
separated at `ϱ > 1` with `2 (R + 1) L ≤ ϱ`, for a rate `σ > 0` with the counting condition
`2 d log L ≤ (σ / 2)(ϱ - 1)` and `ν ≥ 0`, for every matrix `Q` of averages of the `1`-forms whose
rows `c` read only the bonds within graph distance `R m_c` of their corner `y_c`
(`m_c = L^{lev c}`) and satisfy
`‖(Q v)_c - W_c (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²` for unitaries `W_c`
(`Q(U)` the covariant line sums of a unitary field `U`), the block Schur norm at rate `ν` of
`Y = W^{1/2} Q S` (rows labelled by their bond with the pseudometric of the anchors, columns by the
corners of their cells) is at most `√(2 a (1 + q² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ`,
`R_D = (R + 1) L + d`: every block is at most `√(2 a (1 + q² L²))`
(`blockNorm_scale_mulVec_le_of_row`), a block `(c, z)` vanishes unless the cell `z` meets the ball
of `c`, and then `D(a_c, z) ≤ R_D`
(`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`); the corners and the anchors are
counted by `sum_exp_neg_layerDist_corner_add_anchor_le`
(`Matrix.l2_blockSchurNorm_expWeight_le_of_le` at the rates `ν + σ`, `ν`). -/
theorem blockSchurNorm_scale_mul_scale_le_of_rows (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {ν : ℝ} (hν : 0 ≤ ν)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ}
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2a : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
            (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) :
    (blockSchurNorm (expWeight ν fun u v :
        (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
        layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
          (L : ℝ) k Ω
          (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
            if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) u)
          (Sum.elim id (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
            if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) v))
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) :
          (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
      (diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ))) : ℝ) ≤
      √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ) := by
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set anc : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n := fun c ↦
    if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hanc
  set D := fun u v : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n)))
      (L : ℝ) k Ω (Sum.elim id anc u) (Sum.elim id anc v) with hD
  set p := fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
    (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω) with hp
  set qc := fun b : ((ι → ZMod n) × ι) × κ ↦
    (Sum.inl (layerCorner L k Ω b.1.1) :
      (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω) with hqc
  set Y := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  set yb := √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) with hyb
  set RD := ((R : ℝ) + 1) * L + Fintype.card ι with hRD
  set T : Finset ((ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :=
    (univ.filter fun y : ι → ZMod n ↦ layerCorner L k Ω y = y).disjSum univ with hT
  have hκ := layerSumConst_nonneg (Fintype.card ι) L σ
  have hyb0 : 0 ≤ yb := Real.sqrt_nonneg _
  have hνσ : 0 ≤ ν + σ := by linarith
  -- the blocks
  have hA : ∀ y ∈ T, ∀ y' ∈ T, blockNorm p qc Y y y' ≤
      yb * Real.exp ((ν + σ) * RD) * Real.exp (-((ν + σ) * D y y')) := by
    intro y _ y' _
    have hpos : 0 ≤ yb * Real.exp ((ν + σ) * RD) * Real.exp (-((ν + σ) * D y y')) :=
      mul_nonneg (mul_nonneg hyb0 (Real.exp_pos _).le) (Real.exp_pos _).le
    rcases y with z₀ | c
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr _ ↦ absurd hr (by simp [p])]
      exact hpos
    rcases y' with z | c'
    swap
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b _ hb ↦ absurd hb (by simp [qc])]
      exact hpos
    obtain ⟨W, hW⟩ := hB2a c
    exact blockNorm_scale_mulVec_le_exp_of_row o hgeom hsep hR U ha Q c (hB1 c) W hW hνσ z
  -- the counting
  have hsum := sum_exp_neg_layerDist_corner_add_anchor_le hgeom hϱ hsep hσ hcond
  have hrow : ∀ y ∈ T, ∑ y' ∈ T, Real.exp (-((ν + σ - ν) * D y y')) ≤
      (1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ := by
    intro y _
    rw [show ν + σ - ν = σ by ring, hT, sum_disjSum]
    exact hsum (Sum.elim id anc y)
  have hcol : ∀ y' ∈ T, ∑ y ∈ T, Real.exp (-((ν + σ - ν) * D y y')) ≤
      (1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ := by
    intro y' hy'
    have hc : ∀ y, D y y' = D y' y := fun y ↦ by
      rw [hD]
      exact layerDist_comm hL0 _ _
    calc ∑ y ∈ T, Real.exp (-((ν + σ - ν) * D y y'))
        = ∑ y ∈ T, Real.exp (-((ν + σ - ν) * D y' y)) :=
          sum_congr rfl fun y _ ↦ by rw [hc y]
      _ ≤ _ := hrow y' hy'
  exact l2_blockSchurNorm_expWeight_le_of_le (a := ν + σ) (b := ν)
    (mul_nonneg hyb0 (Real.exp_pos _).le) (mul_nonneg (by positivity) hκ)
    (fun r ↦ inr_mem_disjSum.2 (mem_univ _))
    (fun b ↦ inl_mem_disjSum.2 (mem_filter.2 ⟨mem_univ _,
      layerCorner_layerCorner hgeom.one_le hgeom.nested hgeom.block _⟩)) hA hrow hcol

/-- **(4.3) for a class of rows: the mass term `S Qᴴ W Q S` is uniformly local**: under the
hypotheses of `blockSchurNorm_scale_mul_scale_le_of_rows` (rows reading the ball of radius `R m_c`
of their corner, close to unitary images of the covariant line sums at `q`), the block Schur norm
at rate `ν` of `S Qᴴ W Q S` (blocks the cells of the base sites, the layer distance of their
corners) is at most `y²`, `y = √(2 a (1 + q² L²)) e^{(ν + σ) R_D} (1 + 2 d) κ_σ`,
`R_D = (R + 1) L + d` (`blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq`). -/
theorem blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {ν : ℝ} (hν : 0 ≤ ν)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q : ℝ}
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2a : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
            (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      (√(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + σ) * (((R : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 :=
  blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq Q ha hν
    (blockSchurNorm_scale_mul_scale_le_of_rows o hgeom hϱ hsep hR hσ hcond hν U ha Q hB1 hB2a)

/-- **The bond blocks of the normalised form of a row reading a ball**: on a multiscale geometry
separated at `ϱ` with `2 (R + 1) L ≤ ϱ`, if the colour block of `Q` at the row `c` and the bond
`(x, ν)` vanishes when `dist(x, y_c) > R m_c` and has norm at most `K m_c` (`m_c = L^{lev c}`),
then the block of `Y = W^{1/2} Q S` at the row `c` and the bond `(x, ν)` has norm at most
`√a K √(L^{d+2}) ℓ(x)^{-d/2}`:
`W_c ℓ(x)² (K m_c)² = a K² ℓ(x)² m_c^{-(d+2)} ≤ a K² L^{d+2} ℓ(x)^{-d}` on the ball, where
`ℓ(x) ≤ m_c L`
(`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`). -/
theorem blockNorm_scale_mulVec_bond_le_of_row (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {a : ℝ} (ha : 0 ≤ a) {K : ℝ} (hK : 0 ≤ K)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (c : LevelBond S L k Ω)
    (x : ι → ZMod n) (ν : ι)
    (hfar : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x c.1.1.2 : ℝ) →
      (Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i')) = 0)
    (hKc : ‖(Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i'))‖ ≤ K * (L : ℝ) ^ (c.1.1.1 : ℕ)) :
    blockNorm (fun r : LevelBond S L k Ω × κ ↦
        (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond S L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond S L k Ω))
      (diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)))
      (Sum.inr c) (Sum.inl (x, ν)) ≤
      √a * K * √((L : ℝ) ^ (Fintype.card ι + 2)) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ := by
  have hL : 0 < L := hgeom.one_le
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
  have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := pow_pos hL0 _
  have hℓ := layerScale_pos (n := n) (k := k) (Ω := Ω) hL x
  set C := √a * K * √((L : ℝ) ^ (Fintype.card ι + 2)) *
    (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ with hCdef
  have hC0 : 0 ≤ C := by positivity
  set p := fun r : LevelBond S L k Ω × κ ↦
    (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond S L k Ω)
  set qb := fun b : ((ι → ZMod n) × ι) × κ ↦
    (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond S L k Ω)
  set Y := diagonal (fun r : LevelBond S L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  by_cases hd : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley
      (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x c.1.1.2 : ℝ)
  · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ ?_]
    · exact hC0
    obtain ⟨c'', i⟩ := r
    obtain ⟨b', i'⟩ := b
    have hrc : c'' = c := Sum.inr_injective hr
    have hbx : b' = (x, ν) := Sum.inl_injective hb
    have hQ0 : Q (c'', i) (b', i') = 0 := by
      rw [hrc, hbx]
      have h0 := congrFun (congrFun (hfar hd) i) i'
      simpa using h0
    rw [hYdef, mul_diagonal, diagonal_mul, hQ0, mul_zero, zero_mul]
  have hball := (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR c
    (le_of_not_gt hd)).1
  rw [blockNorm]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le hC0 fun f ↦ ?_
  rw [blockIndicator_mulVec_eq]
  set f' : ((ι → ZMod n) × ι) × κ → ℂ := fun b ↦ if qb b = Sum.inl (x, ν) then f b else 0
    with hf'def
  have hX : ∀ r, (blockIndicator p qb Y (Sum.inr c) (Sum.inl (x, ν)) *ᵥ f') r =
      if p r = Sum.inr c then (Y *ᵥ f') r else 0 := by
    intro r
    simp only [mulVec, dotProduct, blockIndicator_apply]
    split_ifs with hr
    · refine sum_congr rfl fun b _ ↦ ?_
      by_cases hb : qb b = Sum.inl (x, ν)
      · simp [hr, hb]
      · simp [hf'def, hb]
    · simp [hr]
  simp only [hX]
  rw [Fintype.sum_prod_type, sum_eq_single c (fun c' _ hc' ↦ by
    simp [p, hc']) (by simp)]
  simp only [p, ite_true]
  -- the row `c` of `Y f'` is the colour block applied to the coordinates of `f` on `(x, ν)`
  set fxf : κ → ℂ := fun i' ↦ f ((x, ν), i') with hfxf
  have hf0 : ∀ s : (ι → ZMod n) × ι, s ≠ (x, ν) → ∀ i' : κ, f' (s, i') = 0 := by
    intro s hs i'
    rw [hf'def]
    exact ite_eq_right fun h ↦ hs (Sum.inl_injective h)
  have hf1 : ∀ i' : κ, f' ((x, ν), i') = fxf i' := fun i' ↦ by
    rw [hf'def]
    exact ite_eq_left rfl
  have hYf : ∀ i, (Y *ᵥ f') (c, i) =
      ((√(levelBondWeight (Fintype.card ι) L c.1.1.1 a) * layerScale L k Ω x : ℝ) : ℂ) *
        ((Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i')) *ᵥ fxf) i := by
    intro i
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type, sum_eq_single (x, ν)
      (fun s _ hs ↦ sum_eq_zero fun i' _ ↦ by rw [hf0 s hs i', mul_zero])
      (fun h ↦ absurd (mem_univ _) h), mul_sum]
    refine sum_congr rfl fun i' _ ↦ ?_
    rw [hf1, hYdef, mul_diagonal, diagonal_mul, Matrix.of_apply]
    try dsimp only
    push_cast
    ring
  have hW0 : 0 ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a := by
    unfold levelBondWeight
    positivity
  have hsw : 0 ≤ √(levelBondWeight (Fintype.card ι) L c.1.1.1 a) * layerScale L k Ω x :=
    mul_nonneg (Real.sqrt_nonneg _) hℓ.le
  simp only [hYf, norm_mul, Complex.norm_real, Real.norm_of_nonneg hsw, mul_pow, ← mul_sum]
  rw [Real.sq_sqrt hW0]
  have hM := sum_norm_mulVec_sq_le (Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i')) fxf
  have hMK : ‖(Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i'))‖ ^ 2 ≤
      (K * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hKc 2
  have hfx2 : ∑ i', ‖fxf i'‖ ^ 2 ≤ ∑ b, ‖f b‖ ^ 2 := by
    rw [Fintype.sum_prod_type (fun b ↦ ‖f b‖ ^ 2)]
    exact single_le_sum (f := fun s ↦ ∑ i, ‖f (s, i)‖ ^ 2)
      (fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) (mem_univ (x, ν))
  have hp : layerScale L k Ω x ^ (Fintype.card ι + 2) ≤
      ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ (Fintype.card ι + 2) :=
    pow_le_pow_left₀ hℓ.le hball _
  have hC2 : C ^ 2 = a * K ^ 2 * ((L : ℝ) ^ (Fintype.card ι + 2) /
      layerScale L k Ω x ^ Fintype.card ι) := by
    rw [hCdef, mul_pow, mul_pow, mul_pow, Real.sq_sqrt ha,
      Real.sq_sqrt (pow_nonneg hL0.le _), inv_pow, Real.sq_sqrt (pow_nonneg hℓ.le _)]
    ring
  have hm' : (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 := hm.ne'
  have hw1 : levelBondWeight (Fintype.card ι) L c.1.1.1 a * layerScale L k Ω x ^ 2 *
      (K * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 = a * K ^ 2 *
        (layerScale L k Ω x ^ 2 / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)) := by
    unfold levelBondWeight
    field_simp
    ring
  have hw2 : layerScale L k Ω x ^ 2 / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) ≤
      (L : ℝ) ^ (Fintype.card ι + 2) / layerScale L k Ω x ^ Fintype.card ι := by
    rw [div_le_div_iff₀ (pow_pos hm _) (pow_pos hℓ _)]
    calc layerScale L k Ω x ^ 2 * layerScale L k Ω x ^ Fintype.card ι
        = layerScale L k Ω x ^ (Fintype.card ι + 2) := by ring
      _ ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) ^ (Fintype.card ι + 2) := hp
      _ = (L : ℝ) ^ (Fintype.card ι + 2) * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) := by
          ring
  have hkey : levelBondWeight (Fintype.card ι) L c.1.1.1 a * layerScale L k Ω x ^ 2 *
      (K * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 ≤ C ^ 2 := by
    rw [hw1, hC2]
    exact mul_le_mul_of_nonneg_left hw2 (by positivity)
  calc levelBondWeight (Fintype.card ι) L c.1.1.1 a * layerScale L k Ω x ^ 2 *
        ∑ i, ‖((Matrix.of fun i i' : κ ↦ Q (c, i) ((x, ν), i')) *ᵥ fxf) i‖ ^ 2
      ≤ levelBondWeight (Fintype.card ι) L c.1.1.1 a * layerScale L k Ω x ^ 2 *
          ((K * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 * ∑ i', ‖fxf i'‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hM.trans (mul_le_mul_of_nonneg_right hMK
          (sum_nonneg fun _ _ ↦ sq_nonneg _))) (by positivity)
    _ = levelBondWeight (Fintype.card ι) L c.1.1.1 a * layerScale L k Ω x ^ 2 *
          (K * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 * ∑ i', ‖fxf i'‖ ^ 2 := by ring
    _ ≤ C ^ 2 * ∑ b, ‖f b‖ ^ 2 :=
        mul_le_mul hkey hfx2 (sum_nonneg fun _ _ ↦ sq_nonneg _) (sq_nonneg _)

/-- **The rows of the mass term of a class of rows** (the row-to-cell bound): on a multiscale
geometry separated at `ϱ > 1` with `2 (R + 1) L ≤ ϱ`, for a rate `σ > 0` with the counting condition
and `μ ≥ 0`, for every matrix `Q` of averages of the `1`-forms whose rows `c` read only the bonds
within graph distance `R m_c` of their corner, satisfy the comparison of
`levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row` with unitaries `W_c` and have colour blocks
at most `K m_c`, the row of `S Qᴴ W Q S` at the bond `(x, ν)` maps `w` to a colour vector of norm
at most `v_Q ℓ(x)^{-d/2} ∑_z e^{-μ D(y, z)} ‖w_z‖` (`y` the corner of `x`, `w_z` the coordinates
of `w` on the bonds of the cell of `z`), with
`v_Q = √a K √(L^{d+2}) √(2 a (1 + q² L²)) e^{2 μ R_D} 2 d κ_σ e^{σ R_D}`, `R_D = (R + 1) L + d`:
`S Qᴴ W Q S = Yᴴ Y`; the bond blocks of `Y` are at most `√a K √(L^{d+2}) ℓ(x)^{-d/2}` and vanish
unless `x` lies in the ball of the row (`blockNorm_scale_mulVec_bond_le_of_row`); the cell blocks
of a row decay from its anchor (`blockNorm_scale_mulVec_le_exp_of_row`), whose layer distance to
`y` is at most `R_D` when `x` lies in the ball
(`layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le`); the rows whose ball contains
`x` are at most `2 d κ_σ e^{σ R_D}` (`sum_exp_neg_layerDist_anchor_le`). -/
theorem norm_euclideanField_scale_mass_scale_mulVec_le_of_rows (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    {R : ℕ} (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {q K : ℝ} (hK : 0 ≤ K) {μ : ℝ} (hμ : 0 ≤ μ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hB1 : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (b, i')) = 0)
    (hB2a : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∃ W : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : EuclideanSpace ℂ κ) -
            (W : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
          q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    (hB2b : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (b : (ι → ZMod n) × ι),
      ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (b, i'))‖ ≤ K * (L : ℝ) ^ (c.1.1.1 : ℕ))
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      √a * K * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) *
          Real.exp (2 * μ * (((R : ℝ) + 1) * L + Fintype.card ι)) *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
            Real.exp (σ * (((R : ℝ) + 1) * L + Fintype.card ι))) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) := by
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  set RD := ((R : ℝ) + 1) * L + Fintype.card ι with hRD
  set D := layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
    (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω with hDdef
  set y := layerCorner L k Ω x with hy
  set anc : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n := fun c ↦
    if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
    else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) with hanc
  set Y := diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) * Q *
    diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ ((layerScale L k Ω b.1.1 : ℝ) : ℂ)) with hYdef
  have hstar (t : ℝ) : star (t : ℂ) = t := Complex.conj_ofReal t
  have hYY : diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
      (Qᴴ * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q) *
      diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) = Yᴴ * Y := by
    have hW : diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) =
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) *
        diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          ((√(levelBondWeight (Fintype.card ι) L r.1.1.1.1 a) : ℝ) : ℂ)) := by
      rw [diagonal_mul_diagonal]
      congr 1
      funext r
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by unfold levelBondWeight; positivity)]
    rw [hYdef, conjTranspose_mul, conjTranspose_mul, diagonal_conjTranspose,
      diagonal_conjTranspose, hW]
    simp only [Pi.star_def, hstar, Matrix.mul_assoc]
  rw [hYY, ← mulVec_mulVec, norm_euclideanField_eq_sqrt_sum_filter]
  set u := Y *ᵥ w
  set Nw : (ι → ZMod n) → ℝ := fun z ↦ √(∑ b ∈ univ.filter
    (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z), ‖w b‖ ^ 2) with hNw
  set Nu : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ := fun c ↦ √(∑ r ∈ univ.filter
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦ r.1 = c), ‖u r‖ ^ 2) with hNu
  set sx := (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ with hsx
  set yb := √(2 * a * (1 + q ^ 2 * (L : ℝ) ^ 2)) with hyb
  set Cb := √a * K * √((L : ℝ) ^ (Fintype.card ι + 2)) with hCb
  set Sw := ∑ z, Real.exp (-(μ * D y z)) * Nw z with hSw
  set Rx := univ.filter fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
      x c.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) with hRx
  have hNw0 : ∀ z, 0 ≤ Nw z := fun z ↦ Real.sqrt_nonneg _
  have hSw0 : 0 ≤ Sw := sum_nonneg fun z _ ↦ mul_nonneg (Real.exp_pos _).le (hNw0 z)
  have hyb0 : 0 ≤ yb := Real.sqrt_nonneg _
  have hCb0 : 0 ≤ Cb := by positivity
  have hsx0 : 0 ≤ sx := inv_nonneg.2 (Real.sqrt_nonneg _)
  have hκ := layerSumConst_nonneg (Fintype.card ι) L σ
  -- step 1: the bond row of `Yᴴ`
  have h1 := Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul
    (fun b : ((ι → ZMod n) × ι) × κ ↦
      (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
    (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
    Yᴴ u (Sum.inl (x, ν))
  simp only [Sum.inl.injEq, Fintype.sum_sum_type, reduceCtorEq, filter_false, sum_empty,
    Real.sqrt_zero, mul_zero, sum_const_zero, zero_add, Sum.inr.injEq,
    Matrix.l2_blockNorm_conjTranspose] at h1
  refine h1.trans ?_
  -- step 2: the coarse coordinates of `u = Y w`, row by row
  have hNu' : ∀ c ∈ Rx, Nu c ≤ yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw) := by
    intro c hc
    obtain ⟨W, hW⟩ := hB2a c
    have h2 := Matrix.sqrt_sum_norm_sq_mulVec_le_sum_blockNorm_mul
      (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl (layerCorner L k Ω b.1.1) :
          (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω)) Y w (Sum.inr c)
    simp only [Sum.inr.injEq, Fintype.sum_sum_type, reduceCtorEq, filter_false, sum_empty,
      Real.sqrt_zero, mul_zero, sum_const_zero, add_zero, Sum.inl.injEq] at h2
    refine h2.trans ?_
    have hDa : D (anc c) y ≤ RD :=
      (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR c
        (mem_filter.1 hc).2).2
    have hterm : ∀ z, blockNorm
        (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (Sum.inr r.1 : (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl (layerCorner L k Ω b.1.1) :
            (ι → ZMod n) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω)) Y
        (Sum.inr c) (Sum.inl z) * Nw z ≤
        yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * (Real.exp (-(μ * D y z)) * Nw z)) := by
      intro z
      have hb := blockNorm_scale_mulVec_le_exp_of_row o hgeom hsep hR U ha Q c (hB1 c) W hW hμ z
      have ht : D y z ≤ D y (anc c) + D (anc c) z :=
        layerDist_triangle (k := k) (Ω := Ω) torus_connected hL0' y (anc c) z
      have hcomm : D y (anc c) = D (anc c) y :=
        layerDist_comm (k := k) (Ω := Ω) hL0' y (anc c)
      have he : Real.exp (-(μ * D (anc c) z)) ≤ Real.exp (μ * RD) * Real.exp (-(μ * D y z)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h5 := mul_le_mul_of_nonneg_left hDa hμ
        have h6 := mul_le_mul_of_nonneg_left ht hμ
        rw [hcomm, mul_add] at h6
        linarith
      calc _ ≤ yb * Real.exp (μ * RD) * Real.exp (-(μ * D (anc c) z)) * Nw z :=
            mul_le_mul_of_nonneg_right hb (hNw0 z)
        _ ≤ yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Real.exp (-(μ * D y z))) * Nw z := by
            refine mul_le_mul_of_nonneg_right ?_ (hNw0 z)
            exact mul_le_mul_of_nonneg_left he (mul_nonneg hyb0 (Real.exp_pos _).le)
        _ = _ := by ring
    calc _ ≤ ∑ z, yb * Real.exp (μ * RD) * (Real.exp (μ * RD) *
          (Real.exp (-(μ * D y z)) * Nw z)) := sum_le_sum fun z _ ↦ hterm z
      _ = yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw) := by
          rw [← mul_sum, ← mul_sum]
  -- step 3: the bond blocks and the rows through `x`
  have hbond : ∀ c, blockNorm (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦
        (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω)) Y
      (Sum.inr c) (Sum.inl (x, ν)) * Nu c ≤
      if c ∈ Rx then Cb * sx * (yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw)) else 0 := by
    intro c
    split_ifs with hc
    · exact mul_le_mul (blockNorm_scale_mulVec_bond_le_of_row hgeom hsep hR ha hK Q c x ν
        (hB1 c (x, ν)) (hB2b c (x, ν))) (hNu' c hc) (Real.sqrt_nonneg _) (by positivity)
    · rw [l2_blockNorm_eq_zero_of_apply_eq_zero fun r b hr hb ↦ ?_, zero_mul]
      obtain ⟨c'', i⟩ := r
      obtain ⟨b', i'⟩ := b
      have hrc : c'' = c := Sum.inr_injective hr
      have hbx : b' = (x, ν) := Sum.inl_injective hb
      have hfar : (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))).dist x c.1.1.2 : ℝ) :=
        lt_of_not_ge fun hle ↦ hc (mem_filter.2 ⟨mem_univ _, hle⟩)
      have hQ0 : Q (c'', i) (b', i') = 0 := by
        rw [hrc, hbx]
        have h0 := congrFun (congrFun (hB1 c (x, ν) hfar) i) i'
        simpa using h0
      rw [hYdef, mul_diagonal, diagonal_mul, hQ0, mul_zero, zero_mul]
  have hcount : (Rx.card : ℝ) ≤
      2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ * Real.exp (σ * RD) := by
    have hsum := sum_exp_neg_layerDist_anchor_le hgeom hϱ hsep hσ hcond anc
      (fun c ↦ layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2)
      (fun z ↦ card_filter_anchor_eq_le hgeom z) y
    have hone : ∀ c ∈ Rx, (1 : ℝ) ≤ Real.exp (σ * RD) * Real.exp (-(σ * D y (anc c))) := by
      intro c hc
      have hDa : D (anc c) y ≤ RD :=
        (layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le hgeom hsep hR c
          (mem_filter.1 hc).2).2
      have hcomm : D y (anc c) = D (anc c) y :=
        layerDist_comm (k := k) (Ω := Ω) hL0' y (anc c)
      rw [← Real.exp_add, hcomm]
      have h5 := mul_le_mul_of_nonneg_left hDa hσ.le
      exact Real.one_le_exp (by linarith)
    calc (Rx.card : ℝ) = ∑ _c ∈ Rx, (1 : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ ∑ c ∈ Rx, Real.exp (σ * RD) * Real.exp (-(σ * D y (anc c))) := sum_le_sum hone
      _ ≤ ∑ c, Real.exp (σ * RD) * Real.exp (-(σ * D y (anc c))) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ by positivity
      _ = Real.exp (σ * RD) * ∑ c, Real.exp (-(σ * D y (anc c))) := by rw [mul_sum]
      _ ≤ Real.exp (σ * RD) * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = _ := by ring
  have hP : 0 ≤ Cb * sx * (yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw)) := by positivity
  calc ∑ c, blockNorm (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (Sum.inr r.1 : ((ι → ZMod n) × ι) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω))
        (fun b : ((ι → ZMod n) × ι) × κ ↦
          (Sum.inl b.1 : ((ι → ZMod n) × ι) ⊕ LevelBond (univ : Finset (ι → ZMod n)) L k Ω)) Y
        (Sum.inr c) (Sum.inl (x, ν)) * Nu c
      ≤ ∑ c, if c ∈ Rx then Cb * sx * (yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw))
          else 0 := sum_le_sum fun c _ ↦ hbond c
    _ = Rx.card * (Cb * sx * (yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw))) := by
        rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ * Real.exp (σ * RD)) *
          (Cb * sx * (yb * Real.exp (μ * RD) * (Real.exp (μ * RD) * Sw))) :=
        mul_le_mul_of_nonneg_right hcount hP
    _ = Cb * yb * Real.exp (2 * μ * RD) * (2 * Fintype.card ι *
          layerSumConst (Fintype.card ι) L σ * Real.exp (σ * RD)) * sx * Sw := by
        rw [show Real.exp (2 * μ * RD) = Real.exp (μ * RD) * Real.exp (μ * RD) by
          rw [← Real.exp_add]
          ring_nf]
        ring

end LatticeGauge.Multiscale

namespace LatticeGauge.Multiscale

/-! ### The covariant line sums satisfy the hypotheses on the rows -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

attribute [local instance] instDecidableEqLevelBondRows

/-- **The covariant line sums read the ball of radius `(d + 1) m_c`**: for every unitary field, a
colour block of the line sums at the row `c` and a bond `b` vanishes if the graph distance of `b`
from the corner `y_c` of `c` exceeds `(d + 1) m_c`, `m_c = L^{lev c}`: the line sum reads only the
blocks of side `m_c` of `y_c` and of `y_c + m_c e_μ` (`levelLineSumMatrix_apply_eq_zero`), which
lie within `ℓ¹` distance `d m_c + m_c` of `y_c` (`torusDist_le_of_blockCorner_eq`). -/
theorem levelLineSumMatrix_block_eq_zero_of_lt_dist (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c : LevelBond S L k Ω) (b : (ι → ZMod n) × ι)
    (h : ((Fintype.card ι : ℝ) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ)) :
    (Matrix.of fun i i' : κ ↦ levelLineSumMatrix S o L k Ω U (c, i) (b, i')) = 0 := by
  have hL : 0 < L := hgeom.one_le
  ext i i'
  rw [Matrix.of_apply, Matrix.zero_apply]
  refine levelLineSumMatrix_apply_eq_zero o hgeom U (c, i) (b, i') fun hcb ↦ ?_
  obtain ⟨-, hw⟩ := hcb
  dsimp only at hw
  have h1 : torusDist b.1 (blockCorner L c.1.1.1 b.1) ≤
      Fintype.card ι * (L : ℝ) ^ (c.1.1.1 : ℕ) :=
    torusDist_le_of_blockCorner_eq hL (blockCorner_blockCorner hL _ b.1).symm
  have h2 : torusDist (blockCorner L c.1.1.1 b.1) c.1.1.2 ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by
    rcases hw with hw | hw
    · rw [hw, torusDist_self]
      positivity
    · rw [hw]
      exact_mod_cast Abelian.torusDist_add_nsmul_single_le c.1.1.2 (L ^ (c.1.1.1 : ℕ)) c.1.2
  have h3 := torusDist_triangle b.1 (blockCorner L c.1.1.1 b.1) c.1.1.2
  have h4 : torusDist b.1 c.1.1.2 = ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
      (Pi.single μ 1 : ι → ZMod n))).dist b.1 c.1.1.2 : ℝ) := torusDist_eq_dist _ _
  linarith

/-- **Witness of the hypotheses of
`blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows`**:
at the covariant line sums of every unitary field (curved fields included), on every multiscale
geometry separated at `ϱ > 1` with `2 (d + 2) L ≤ ϱ`, the rows read the ball of radius
`(d + 1) m_c` of their corner (`levelLineSumMatrix_block_eq_zero_of_lt_dist`) and are their own
unitary images (`W_c = 1`, `q = 0`), so the mass term is at most
`(√(2 a) e^{(ν + σ) R_D} (1 + 2 d) κ_σ)²`, `R_D = (d + 2) L + d`.
Exercises: (i) premise satisfiability of the two hypotheses on the rows, jointly, at every unitary
field and every geometry; the conclusion is the model bound `blockSchurNorm_scale_lineMass_scale_le`
up to the constant. -/
theorem blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows_lineSum (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {ν : ℝ} (hν : 0 ≤ ν)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) :
    (blockSchurNorm (expWeight ν (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω U)ᴴ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) : ℝ) ≤
      (√(2 * a * (1 + 0 ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((ν + σ) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L σ)) ^ 2 :=
  blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows o hgeom hϱ hsep hR hσ hcond hν U
    ha (levelLineSumMatrix univ o L k Ω U)
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom U c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun v ↦ by simp⟩)

/-- **The joint instance of the hypotheses of
`blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows`**: on the torus `(ℤ/n)^ι` with
`L^k ∣ n`, at the constant domains `Ω j = univ`, the separation `ϱ = 2 (d + 2) L + 4 d L + 2`, the
rate `σ = 1` and `ν = 0`, all hypotheses hold together at the covariant line sums of every unitary
field (`W_c = 1`, `q = 0`, `R = d + 1`; `isMultiscaleGeometry_const_univ_and_separated`,
`blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows_lineSum`).
Exercises: (i) premise satisfiability, every premise jointly at one geometry and every field. -/
theorem blockSchurNorm_scale_mul_scale_le_sq_of_rows_lineSum_const_univ
    (hL : 1 ≤ L) (hLn : L ^ k ∣ n) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) :
    (blockSchurNorm (expWeight 0 (layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k (fun _ ↦ univ)))
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k (fun _ ↦ univ) b.1.1)
      (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k (fun _ ↦ univ) b.1.1)
      (diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k (fun _ ↦ univ) b.1.1 : ℂ)) *
        ((levelLineSumMatrix univ o L k (fun _ ↦ univ) U)ᴴ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k (fun _ ↦ univ) U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k (fun _ ↦ univ) b.1.1 : ℂ))) : ℝ) ≤
      (√(2 * a * (1 + 0 ^ 2 * (L : ℝ) ^ 2)) *
        Real.exp ((0 + 1) * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
        ((1 + 2 * Fintype.card ι) * layerSumConst (Fintype.card ι) L 1)) ^ 2 := by
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hL0) hd0
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL hLn
    (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + 4 * Fintype.card ι * L + 2)
  have h4 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have h5 : 0 ≤ 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L := by positivity
  exact blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows_lineSum o hgeom
    (by linarith) hsep (by linarith) one_pos (by linarith) le_rfl U ha

/-- **The colour blocks of the covariant line sums are at most `m_c`**: for every unitary field,
the colour block of the line sums at the row `c` and a bond `b` has `ℓ²` operator norm at most
`m_c = L^{lev c}`: a `1`-form carried by one bond is read by a line sum through at most `m_c`
unitary transports (`norm_levelLineSum_le_of_bond`). -/
theorem norm_levelLineSumMatrix_block_le (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c : LevelBond S L k Ω) (b : (ι → ZMod n) × ι) :
    ‖(Matrix.of fun i i' : κ ↦ levelLineSumMatrix S o L k Ω U (c, i) (b, i'))‖ ≤
      1 * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
  rw [one_mul]
  refine l2_opNorm_le_of_sum_norm_mulVec_sq_le (by positivity) fun g ↦ ?_
  set v : ((ι → ZMod n) × ι) × κ → ℂ := fun b' ↦ if b'.1 = b then g b'.2 else 0 with hv
  have hvb : ∀ b', v b' ≠ 0 → b'.1 = (b.1, b.2) := fun b' h ↦ by
    by_contra hb
    exact h (by rw [hv]; exact ite_eq_right hb)
  have hQv : ∀ i, (levelLineSumMatrix S o L k Ω U *ᵥ v) (c, i) =
      ∑ i', levelLineSumMatrix S o L k Ω U (c, i) (b, i') * g i' := by
    intro i
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type, sum_eq_single b (fun s _ hs ↦ sum_eq_zero fun i' _ ↦ by
      rw [hv]
      simp [hs]) (fun h ↦ absurd (mem_univ _) h)]
    refine sum_congr rfl fun i' _ ↦ ?_
    rw [hv]
    simp
  have hMv : ∀ i, ((Matrix.of fun i i' : κ ↦ levelLineSumMatrix S o L k Ω U (c, i) (b, i')) *ᵥ
      g) i = levelLineSum o L c.1.1.1 U v c.1.1.2 c.1.2 i := by
    intro i
    refine Eq.trans ?_ ((hQv i).symm.trans (levelLineSumMatrix_mulVec S o L k Ω U v (c, i)))
    simp only [mulVec, dotProduct, Matrix.of_apply]
  simp only [hMv]
  rw [← EuclideanSpace.norm_sq_eq]
  have h1 := norm_levelLineSum_le_of_bond o L c.1.1.1 U (v := v) (x := b.1) (ν := b.2) hvb
    c.1.1.2 c.1.2
  have h2 : ‖euclideanField v (b.1, b.2)‖ ^ 2 = ∑ i', ‖g i'‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i' _ ↦ ?_
    simp [euclideanField, hv]
  calc ‖levelLineSum o L c.1.1.1 U v c.1.1.2 c.1.2‖ ^ 2
      ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ) * ‖euclideanField v (b.1, b.2)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 * ∑ i', ‖g i'‖ ^ 2 := by rw [mul_pow, h2]

/-- **Witness of the hypotheses of `norm_euclideanField_scale_mass_scale_mulVec_le_of_rows`**: at
the covariant line sums of every unitary field (curved fields included), on every multiscale
geometry separated at `ϱ > 1` with `2 (d + 2) L ≤ ϱ`, the rows read the ball of radius
`(d + 1) m_c` of their corner (`levelLineSumMatrix_block_eq_zero_of_lt_dist`), are their own
unitary images (`W_c = 1`, `q = 0`) and have colour blocks at most `m_c`
(`norm_levelLineSumMatrix_block_le`, `K = 1`), so the rows of the mass term satisfy the
row-to-cell bound with `v_Q = √a √(L^{d+2}) √(2 a) e^{2 μ R_D} 2 d κ_σ e^{σ R_D}`,
`R_D = (d + 2) L + d`.
Exercises: (i) premise satisfiability of the three hypotheses on the rows, jointly, at every
unitary field and every geometry; the conclusion is the model row bound
`norm_euclideanField_scale_lineMass_scale_mulVec_le` up to the constant. -/
theorem norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum (o : List ι)
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (hR : 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {μ : ℝ} (hμ : 0 ≤ μ)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ)) *
        ((levelLineSumMatrix univ o L k Ω U)ᴴ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k Ω U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦ (layerScale L k Ω b.1.1 : ℂ))) *ᵥ w)
          (x, ν)‖ ≤
      √a * 1 * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + 0 ^ 2 * (L : ℝ) ^ 2)) *
          Real.exp (2 * μ * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
            Real.exp (σ * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι))) *
        (√(layerScale L k Ω x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k Ω (layerCorner L k Ω x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦ layerCorner L k Ω b.1.1 = z),
            ‖w b‖ ^ 2) :=
  norm_euclideanField_scale_mass_scale_mulVec_le_of_rows o hgeom hϱ hsep hR hσ hcond U ha
    zero_le_one hμ (levelLineSumMatrix univ o L k Ω U)
    (fun c b h ↦ levelLineSumMatrix_block_eq_zero_of_lt_dist o hgeom U c b (by
      push_cast at h
      exact h))
    (fun c ↦ ⟨1, fun v ↦ by simp⟩) (fun c b ↦ norm_levelLineSumMatrix_block_le o U c b) w x ν

/-- **The joint instance of the hypotheses of
`norm_euclideanField_scale_mass_scale_mulVec_le_of_rows`**: on the torus `(ℤ/n)^ι` with `L^k ∣ n`,
at the constant domains `Ω j = univ`, the separation `ϱ = 2 (d + 2) L + 4 d L + 2` and the rate
`σ = 1`, all hypotheses hold together at the covariant line sums of every unitary field
(`W_c = 1`, `q = 0`, `K = 1`, `R = d + 1`; `isMultiscaleGeometry_const_univ_and_separated`,
`norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum`), for every rate `μ ≥ 0`.
Exercises: (i) premise satisfiability, every premise jointly at one geometry and every field. -/
theorem norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum_const_univ
    (hL : 1 ≤ L) (hLn : L ^ k ∣ n) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {a : ℝ} (ha : 0 ≤ a) {μ : ℝ} (hμ : 0 ≤ μ)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField ((diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k (fun _ ↦ univ) b.1.1 : ℂ)) *
        ((levelLineSumMatrix univ o L k (fun _ ↦ univ) U)ᴴ *
          diagonal (fun r : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) *
          levelLineSumMatrix univ o L k (fun _ ↦ univ) U) *
        diagonal (fun b : ((ι → ZMod n) × ι) × κ ↦
          (layerScale L k (fun _ ↦ univ) b.1.1 : ℂ))) *ᵥ w) (x, ν)‖ ≤
      √a * 1 * √((L : ℝ) ^ (Fintype.card ι + 2)) * √(2 * a * (1 + 0 ^ 2 * (L : ℝ) ^ 2)) *
          Real.exp (2 * μ * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι)) *
          (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L 1 *
            Real.exp (1 * ((((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + Fintype.card ι))) *
        (√(layerScale L k (fun _ ↦ univ) x ^ Fintype.card ι))⁻¹ *
        ∑ z, Real.exp (-(μ * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod n))) (L : ℝ) k (fun _ ↦ univ)
              (layerCorner L k (fun _ ↦ univ) x) z)) *
          √(∑ b ∈ univ.filter (fun b : ((ι → ZMod n) × ι) × κ ↦
            layerCorner L k (fun _ ↦ univ) b.1.1 = z), ‖w b‖ ^ 2) := by
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hL0) hd0
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL hLn
    (2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L + 4 * Fintype.card ι * L + 2)
  have h4 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have h5 : 0 ≤ 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) + 1) * L := by positivity
  exact norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum o hgeom (by linarith)
    hsep (by linarith) one_pos (by linarith) U ha hμ w x ν

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_lineSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_lineSum

/-- info:
'LatticeGauge.Multiscale.layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.layerScale_le_and_layerDist_anchor_layerCorner_le_of_dist_le

/-- info:
'LatticeGauge.Multiscale.levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelBondWeight_mul_norm_mulVec_scale_sq_le_of_row

/-- info:
'LatticeGauge.Multiscale.sum_norm_sq_mulVec_scale_apply_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_sq_mulVec_scale_apply_eq

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_mulVec_le_of_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_scale_mulVec_le_of_row

/-- info:
'LatticeGauge.Multiscale.sum_exp_neg_layerDist_corner_add_anchor_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_exp_neg_layerDist_corner_add_anchor_le

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_of_rows

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows

/-- info:
'LatticeGauge.Multiscale.levelLineSumMatrix_block_eq_zero_of_lt_dist'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.levelLineSumMatrix_block_eq_zero_of_lt_dist

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows_lineSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_conjTranspose_mul_mul_scale_le_sq_of_rows_lineSum

/-- info:
'LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_sq_of_rows_lineSum_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.blockSchurNorm_scale_mul_scale_le_sq_of_rows_lineSum_const_univ

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_mulVec_le_exp_of_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_scale_mulVec_le_exp_of_row

/-- info:
'LatticeGauge.Multiscale.blockNorm_scale_mulVec_bond_le_of_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_scale_mulVec_bond_le_of_row

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows

/-- info:
'LatticeGauge.Multiscale.norm_levelLineSumMatrix_block_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_levelLineSumMatrix_block_le

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_scale_mass_scale_mulVec_le_of_rows_lineSum_const_univ
