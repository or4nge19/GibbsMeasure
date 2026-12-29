/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedColumn
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockColumn
public import GibbsMeasure.Mathlib.Analysis.Matrix.BlockSchurWeighted
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.ApproximateRightInverse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineCovarianceDecay

/-!
# The framed exact lift of the line sums at a background

On the torus `(ℤ/n)^ι` with the bonds of the levels (`LevelBond univ L k Ω`, T. Bałaban, CMP 99
(1985), 389, (3.16)), at a gauge field `U`, the covariant line sums `Q(U)` (`levelLineSumMatrix`;
the transported sums of CMP 99 (3.15), normalised as sums) are read on a matrix `J` whose column
`(c, i)` is the exact flat column `J_c` (`liftExactProfile`) with the colour `g_c(y_c) e_i`
transported back from a gauge `g_c` chosen for the column, divided by the weight `m_c^{d+2}`:

* `framedLiftMatrix`: the matrix `J`, with a gauge per column as data;
* `framedLiftMatrix_mulVec_of_support`: on a datum supported on the colours of one bond `c`,
  `J f = m_c^{-(d+2)} g_c⁻¹ (J_c ⊗ g_c(y_c) f_c)`;
* `blockNorm_levelLineSumMatrix_mul_framedLiftMatrix_sub_one_le`: **the block `(c', c)` of
  `Q(U) J - 1`** has `ℓ²` operator norm at most `m_c^{-(d+2)} (d + 1) m_{c'} η S_{c'c}`,
  `S_{c'c}` the sum of `|J_c|` on the lines of `c'`, when the links of `U^{g_c}` in a box are
  within `η` of `1` and the box contains the block of every row that reads `J_c`
  (`norm_levelLineSum_gaugeField_liftExactProfile_sub_le`);
* `sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_row`, `…_le_col`: the row sums
  `≤ (d + 1) L^{d+2} K_J η₀` and the column sums `≤ (d + 1) L (1 + L) 12^d (1 + 12^d) η₀` of these
  bounds when `m_c η_c ≤ η₀` (`K_J = 2·6^d (1 + 2·6^d)`; a row reading `J_c` has the level of `c`
  or the next one, `lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero`);
* `sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le`: **`J` is an approximate
  right inverse of `Q(U)` in the weighted norm** `∑_c m_c^{-(d+4)} ‖z_c‖²`, with
  `δ₁² = (d + 1)² L^{d+3} (1 + L) K_J 12^d (1 + 12^d) η₀²` (the weighted block Schur test
  `Matrix.sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le`; the weight ratio of a read block
  is at most `1`);
* `exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le`: at a gauge field with
  `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` on a separated geometry with `12 L^{k+1} + 2 ≤ n`, the gauges `g_c`
  exist (the axial gauges of the boxes of the exact columns) and the bound holds at
  `η₀ = 14 d L³ κ₀`.
* `exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le`: **the rows
  `Q` have an exact right inverse with bounded energy** when they are close to `W Q(U)` on the range
  of `J` (an explicit premise `δ₂`) and `δ₁ + δ₂ < 1`
  (`Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model`).
* `exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette`: the same at a gauge field
  with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, the gauges chosen (the axial gauges of the boxes of the exact
  columns), with the comparison `δ₂` an explicit premise at the framed lift of every choice of
  gauges.
* `norm_euclideanField_framedLiftMatrix_mulVec_le`,
  `sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le`: **the weighted `ℓ²` norm of
  `J z`**: `∑_{x, ν} ‖(J z)(x, ν)‖² / ℓ(x)² ≤ L² K_J 12^d (1 + 12^d) ∑ m^{-(d+4)} ‖z‖²` for every
  choice of gauges, when `lev c ≤ layer(x) + 1` on the support of `J_c`.
* `sum_inv_sq_filter_dist_corner_le`: **the read count**: the bonds `c` of the levels with corner
  within graph distance `R m_c` of a site `x` have `∑_c m_c⁻² ≤ 2 d κ_σ e^{σ (R + 1) L} L² ℓ(x)⁻²`
  on a geometry separated at `ϱ ≥ 2 (R + 1) L` (the anchors of the bonds counted at a rate `σ`).
* `sum_mul_norm_sub_mul_mulVec_sq_le_of_rows`: **the weighted defect of rows close to unitary
  images of model rows**: a row-by-row comparison
  `‖(Q v)_c - V_c (Qm v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²` and a `W` acting on the
  block of the row `c` as `V_c` give
  `∑ m^{-(d+4)} ‖((Q - W Qm) v)‖² ≤ q² 2 d κ_σ e^{σ (R + 1) L} L² ∑ ℓ⁻² ‖v‖²`.
* `exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows`: **the right inverse of rows
  close to the covariant line sums, row by row**: the comparison `δ₂` of
  `exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette` holds at
  `δ₂ = q (N_R L² M_J)^{1/2}` with `W` the block-diagonal matrix of the row unitaries; the row
  comparison is the only hypothesis on the rows.
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L : ℕ}
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

attribute [local instance] instDecidableEqLevelBondRows

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The framed exact lift**: the matrix whose column `(c, i)` is the `1`-form
`m_c^{-(d+2)} g_c⁻¹ (J_c ⊗ g_c(y_c) e_i)`: the exact flat column `J_c` of the bond `c`
(`liftExactProfile`) with the colour `g_c(y_c) e_i`, transported back from the gauge `g_c` of the
column (`gaugeField` of `g_c⁻¹`), `y_c` the corner of `c`, `e_i` the unit colour `i`,
`m_c = L^j` for `c` of level `j`. -/
noncomputable def framedLiftMatrix {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) :
    Matrix (((ι → ZMod n) × ι) × κ) (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ :=
  of fun l c ↦ (Complex.ofReal (((L : ℝ) ^ (c.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ *
    gaugeField (fun p : (ι → ZMod n) × ι ↦ (g c.1 p.1)⁻¹)
      (fun p ↦ (liftExactProfile c.1 p.1.2 p.1.1 : ℂ) *
        ((g c.1 c.1.1.1.2 : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single c.2 1)) p.2) l

/-- **The framed exact lift on the colours of one bond**: for a datum `f` supported on the colours
of the bond `c`, `J f = m_c^{-(d+2)} g_c⁻¹ (J_c ⊗ g_c(y_c) f_c)`, `f_c` the colour vector of `f`
at `c`. -/
theorem framedLiftMatrix_mulVec_of_support {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {f : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ} (hf : ∀ j, f j ≠ 0 → j.1 = c) :
    framedLiftMatrix g *ᵥ f =
      (Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ •
        gaugeField (fun p : (ι → ZMod n) × ι ↦ (g c p.1)⁻¹)
          (fun p ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) *
            ((g c c.1.1.2 : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ f (c, i))) p.2) := by
  funext l
  have hsum : (framedLiftMatrix g *ᵥ f) l = ∑ i, framedLiftMatrix g l (c, i) * f (c, i) := by
    simp only [mulVec, dotProduct]
    rw [Fintype.sum_prod_type]
    refine Fintype.sum_eq_single c fun c'' hc'' ↦ sum_eq_zero fun i _ ↦ ?_
    have h0 : f (c'', i) = 0 := by
      by_contra h
      exact hc'' (hf _ h)
    rw [h0, mul_zero]
  have hev : ∀ (a : ℂ) (x : 𝔼), (WithLp.toLp 2 fun j ↦ a * x j : 𝔼) = a • x := fun a x ↦ by
    ext j
    simp
  have hentry : ∀ i, framedLiftMatrix g l (c, i) =
      (Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ *
        ((liftExactProfile c l.1.2 l.1.1 : ℂ) *
          ((((g c l.1.1)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            ((g c c.1.1.2 : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single i 1))) l.2) := by
    intro i
    simp only [framedLiftMatrix, of_apply, gaugeField, euclideanField, hev, map_smul,
      PiLp.smul_apply, smul_eq_mul]
  have hsplit := apply_eq_sum_apply_single
    ((((g c l.1.1)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼).comp
      ((g c c.1.1.2 : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)) (WithLp.toLp 2 fun i ↦ f (c, i)) l.2
  simp only [ContinuousLinearMap.comp_apply] at hsplit
  rw [hsum, Pi.smul_apply, smul_eq_mul]
  simp only [gaugeField, euclideanField, hev, map_smul, PiLp.smul_apply, smul_eq_mul]
  rw [hsplit, mul_sum, mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [hentry]
  ring

/-- **The block `(c', c)` of the defect of the framed exact lift**: if every link of `U^{g_c}` in
the box `b + [0, R)^d` (`R ≤ n`) is within `η` of `1` and the box contains, with the margin of
`norm_levelLineSum_gaugeField_liftExactProfile_sub_le`, the block of `c'` whenever `c'` reads a
link of `J_c`, then the block `(c', c)` of `Q(U) J - 1` has `ℓ²` operator norm at most
`m_c^{-(d+2)} (d + 1) m_{c'} η S_{c'c}`, `S_{c'c} = ∑_{x ∈ B(c')} ∑_{t < m_{c'}} |J_c(x + t e)|`
the sum of `|J_c|` on the lines of `c'`. -/
theorem blockNorm_levelLineSumMatrix_mul_framedLiftMatrix_sub_one_le {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (c' c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) {η : ℝ} (hη : 0 ≤ η)
    {b : ι → ZMod n} {R : ℕ} (hRn : R ≤ n)
    (hV : ∀ (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b ν).val < R) → (z μ - b μ).val + 1 < R →
      ‖((gaugeLink (g c) U ⟨z, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    (hbox : ∀ (x : ι → ZMod n) (t : ℕ), blockCorner L c'.1.1.1 x = c'.1.1.2 →
      t < L ^ (c'.1.1.1 : ℕ) →
      (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
        ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
          liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
      ∀ ν, (c'.1.1.2 ν - b ν).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤ R) :
    blockNorm Prod.fst Prod.fst
        (levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g - 1) c' c ≤
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
            ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)),
              |liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n))|) := by
  have hL : 0 < L := hgeom.one_le
  have hm : (0 : ℝ) < ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) := by positivity
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x ∈ univ.filter (fun x ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
      ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)),
        |liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n))| := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [← hS]
  -- the sums over the colours of one bond
  have hrow : ∀ (c'' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (F : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℝ),
      ∑ i ∈ univ.filter (fun i : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦ i.1 = c''),
        F i = ∑ a, F (c'', a) := fun c'' F ↦ by
    rw [sum_filter, Fintype.sum_prod_type, Fintype.sum_eq_single c'']
    · exact sum_congr rfl fun a _ ↦ ite_eq_left rfl
    · exact fun d hd ↦ sum_eq_zero fun a _ ↦ ite_eq_right hd
  have hC0 : 0 ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
      ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η * S) := by positivity
  refine l2_blockNorm_le_of_sum_norm_sq_mulVec_le hC0 fun f hf ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : 𝔼, w = WithLp.toLp 2 fun i ↦ f (c, i) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : 𝔼, e = (g c c.1.1.2 : 𝔼 →L[ℂ] 𝔼) w := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : 𝔼, Q' = levelLineSum o L c'.1.1.1 U
      (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g c p.1)⁻¹)
        (fun p ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) * e p.2)) c'.1.1.2 c'.1.2 := ⟨_, rfl⟩
  have hbd := norm_levelLineSum_gaugeField_liftExactProfile_sub_le ho ho' hgeom hϱ hsep c c' hη
    hRn hV hbox e
  rw [← hQ', ← hS] at hbd
  -- the row block of the defect as one colour vector
  have hX : ∀ a, ((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g - 1) *ᵥ f) (c', a) =
      ((Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ • Q' -
        if c' = c then w else 0) a := by
    intro a
    rw [sub_mulVec, ← mulVec_mulVec, one_mulVec, Pi.sub_apply, levelLineSumMatrix_mulVec]
    dsimp only
    rw [framedLiftMatrix_mulVec_of_support g c hf, levelLineSum_smul, ← hw, ← he, ← hQ',
      PiLp.sub_apply]
    congr 1
    by_cases hcc : c' = c
    · rw [ite_eq_left hcc, hw, PiLp.toLp_apply, hcc]
    · rw [ite_eq_right hcc, PiLp.zero_apply]
      by_contra h
      exact hcc (hf _ h)
  -- the flat reading cancels the datum
  have hcancel : (Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ •
      ((((g c c'.1.1.2)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        ((((if c' = c then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0 : ℝ)) :
          ℂ) • e)) = if c' = c then w else 0 := by
    by_cases hcc : c' = c
    · subst hcc
      rw [ite_eq_left rfl, ite_eq_left rfl, map_smul, he, coe_unitary_inv_apply_apply,
        smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hm.ne'), one_smul]
    · rw [ite_eq_right hcc, ite_eq_right hcc, Complex.ofReal_zero, zero_smul, map_zero,
        smul_zero]
  have hV' : ‖(Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ • Q' -
      (if c' = c then w else 0)‖ ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η * S) * ‖w‖ := by
    rw [← hcancel, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hm.le]
    rw [he, Unitary.norm_map, ← he] at hbd
    calc (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ‖Q' - ((((g c c'.1.1.2)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            ((((if c' = c then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0 : ℝ)) :
              ℂ) • e))‖
        ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η * (S * ‖w‖)) :=
          mul_le_mul_of_nonneg_left hbd (inv_pos.2 hm).le
      _ = _ := by ring
  have hfw : ∑ j, ‖f j‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, hw]
    simp only
    rw [← sum_filter_of_ne (p := fun j : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      j.1 = c) fun j _ hj ↦ hf j fun h ↦ hj (by rw [h, norm_zero, zero_pow two_ne_zero]),
      hrow c]
  have hsq : ∑ a, ‖((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g - 1) *ᵥ f)
      (c', a)‖ ^ 2 = ‖(Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ •
        Q' - (if c' = c then w else 0)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact sum_congr rfl fun a _ ↦ by rw [hX a]
  rw [hrow c', hfw, hsq, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) hV' 2

/-- **A row that reads the exact column has the level of the column or the next one**: if the sum
of `|J_c|` on the lines of `c'` does not vanish, `c'` has the level of `c` or the next one
(`lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero`). -/
theorem lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (h : blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2 ≠ 0) :
    (c'.1.1.1 : ℕ) = c.1.1.1 ∨ (c'.1.1.1 : ℕ) = c.1.1.1 + 1 := by
  obtain ⟨x, hx, hx'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨t, ht, ht'⟩ := exists_ne_zero_of_sum_ne_zero hx'
  exact lev_eq_or_eq_add_one_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hsep c c'
    (mem_filter.1 hx).2 (mem_range.1 ht)
    (liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero c (abs_ne_zero.1 ht'))

/-- **The weight of a block bound under a scale window**: for `a, a' > 0` with `a' ≤ L a`,
`0 ≤ e`, `a e ≤ η₀` and `S, K ≥ 0`,
`a^{-(N+2)} K a' e S ≤ K L^{N+2} η₀ a'^{-(N+1)} a⁻¹ S` (the power `a'^{N+2} ≤ L^{N+2} a^{N+2}`). -/
theorem inv_pow_mul_le_of_le_mul {K S e η₀ a a' Lr : ℝ} (N : ℕ) (hK : 0 ≤ K) (hS : 0 ≤ S)
    (he : 0 ≤ e) (ha : 0 < a) (ha' : 0 < a') (hle : a' ≤ Lr * a)
    (hη : a * e ≤ η₀) :
    (a ^ (N + 2))⁻¹ * (K * a' * e * S) ≤
      K * Lr ^ (N + 2) * η₀ * ((a' ^ (N + 1))⁻¹ * (a⁻¹ * S)) := by
  have h1 : a' ^ (N + 2) ≤ Lr ^ (N + 2) * a ^ (N + 2) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ ha'.le hle _
  have ha0 : a ≠ 0 := ha.ne'
  have ha0' : a' ≠ 0 := ha'.ne'
  have hLHS : (a ^ (N + 2))⁻¹ * (K * a' * e * S) =
      K * S * (a * e) * a' ^ (N + 2) * ((a ^ (N + 2))⁻¹ * (a' ^ (N + 1))⁻¹ * a⁻¹) := by
    field_simp
    ring
  have hRHS : K * Lr ^ (N + 2) * η₀ * ((a' ^ (N + 1))⁻¹ * (a⁻¹ * S)) =
      K * S * η₀ * (Lr ^ (N + 2) * a ^ (N + 2)) *
        ((a ^ (N + 2))⁻¹ * (a' ^ (N + 1))⁻¹ * a⁻¹) := by
    field_simp
  have hη0 : 0 ≤ η₀ := (mul_nonneg ha.le he).trans hη
  rw [hLHS, hRHS]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hη
    (mul_nonneg hK hS)) h1 (by positivity) (mul_nonneg (mul_nonneg hK hS) hη0)) (by positivity)

/-- **The row sums of the block bounds of the framed exact lift**: for a row `c'` and numbers
`η_c ≥ 0` with `m_c η_c ≤ η₀`,
`∑_c m_c^{-(d+2)} (d + 1) m_{c'} η_c S_{c'c} ≤ (d + 1) L^{d+2} η₀ K_J`, `K_J = 2·6^d (1 + 2·6^d)`,
`S_{c'c}` the sum of `|J_c|` on the lines of `c'`: a column read by `c'` has `m_{c'} ≤ L m_c`
(`lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero`), and the exact columns
meeting a link carry `∑_c m_c⁻¹ |J_c| ≤ K_J` (`sum_inv_mul_abs_liftExactProfile_le`). -/
theorem sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_row {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} (hη : ∀ c, 0 ≤ η c) {η₀ : ℝ}
    (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) :
    ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η c *
          blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2) ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
        (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) := by
  have hL : 0 < L := hgeom.one_le
  have hm' : (0 : ℝ) < (L : ℝ) ^ (c'.1.1.1 : ℕ) := by positivity
  have hη0 : 0 ≤ η₀ := (mul_nonneg hm'.le (hη c')).trans (hη₀ c')
  have hS0 : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 ≤ blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2 :=
    fun c ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hterm : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η c *
          blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2) ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
        ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
          (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
            blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2)) := by
    intro c
    have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    by_cases hS : blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2 = 0
    · rw [hS, mul_zero, mul_zero, mul_zero, mul_zero, mul_zero]
    · have hle : (L : ℝ) ^ (c'.1.1.1 : ℕ) ≤ L * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
        rcases lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero hgeom hϱ₁ hϱ₂
          hsep c c' hS with h | h
        · rw [h]
          exact le_mul_of_one_le_left hm.le (Nat.one_le_cast.2 hL)
        · rw [h, pow_succ, mul_comm]
      exact inv_pow_mul_le_of_le_mul (Fintype.card ι) (by positivity) (hS0 c) (hη c) hm hm'
        hle (hη₀ c)
  have hrk : (c'.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c'.1.1.1.2
  have hLn : L ^ (c'.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hrk).trans hgeom.pow_dvd
  have hcard : ((univ.filter fun x : ι → ZMod n ↦ blockCorner L c'.1.1.1 x = c'.1.1.2).card :
      ℝ) = ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ Fintype.card ι := by
    have h := card_filter_blockCorner_eq (ι := ι) hL hLn c'.1.1.2
    rw [c'.2.1] at h
    rw [h]
    push_cast
    ring
  have hsumc : ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
        blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2 ≤
      ((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) *
        (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) := by
    calc ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
            blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2
        = ∑ x ∈ univ.filter (fun x : ι → ZMod n ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
            ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)),
              ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
                |liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n))| := by
          simp only [blockLineSum, mul_sum]
          exact sum_comm.trans (sum_congr rfl fun x _ ↦ sum_comm)
      _ ≤ ∑ x ∈ univ.filter (fun x : ι → ZMod n ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
            ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)),
              (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι) : ℝ) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun t _ ↦ sum_inv_mul_abs_liftExactProfile_le hgeom _ _
      _ = _ := by
          rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul, hcard]
          push_cast
          ring
  calc ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η c *
          blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2)
      ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
            ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
              (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
                blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2)) :=
        sum_le_sum fun c _ ↦ hterm c
    _ = (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
          ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
            ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ *
              blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2) := by
        rw [← mul_sum, ← mul_sum]
    _ ≤ (Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
          ((((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
            (((L : ℝ) ^ (c'.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) *
              (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumc (by positivity))
          (by positivity)
    _ = _ := by rw [inv_mul_cancel_left₀ (pow_pos hm' _).ne']

/-- **The column sums of the block bounds of the framed exact lift**: for a column `c` with
`η ≥ 0` and `m_c η ≤ η₀`,
`∑_{c'} m_c^{-(d+2)} (d + 1) m_{c'} η S_{c'c} ≤ (d + 1) L (1 + L) 12^d (1 + 12^d) η₀`,
`S_{c'c}` the sum of `|J_c|` on the lines of `c'`: the rows reading `J_c` have level `j` or
`j + 1` (`lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero`), the rows of one
level `i` read `|J_c|` at most `L^i` times (`sum_ite_abs_blockLineSum_le`) and
`‖J_c‖₁ ≤ 12^d (1 + 12^d) m_c^{d+1}` (`sum_sum_abs_liftExactProfile_le`). -/
theorem sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_col {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) {η η₀ : ℝ} (hη : 0 ≤ η)
    (hη₀ : (L : ℝ) ^ (c.1.1.1 : ℕ) * η ≤ η₀) :
    ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η *
          blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2) ≤
      (Fintype.card ι + 1) * L * (1 + L) *
        (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * η₀ := by
  have hL : 0 < L := hgeom.one_le
  have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  obtain ⟨A, hA⟩ : ∃ A : ι → (ι → ZMod n) → ℝ, A = fun μ x ↦ |liftExactProfile c μ x| :=
    ⟨_, rfl⟩
  rw [← hA]
  have hS0 : ∀ (i : ℕ) (c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω),
      0 ≤ blockLineSum L i A c'.1.2 c'.1.1.2 := fun i c' ↦
    sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by rw [hA]; exact abs_nonneg _
  have hterm : ∀ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η *
          blockLineSum L c'.1.1.1 A c'.1.2 c'.1.1.2) ≤
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L * (L : ℝ) ^ (c.1.1.1 : ℕ)) * η *
          ((if (c'.1.1.1 : ℕ) = c.1.1.1 then
              |blockLineSum L c.1.1.1 A c'.1.2 c'.1.1.2| else 0) +
            (if (c'.1.1.1 : ℕ) = c.1.1.1 + 1 then
              |blockLineSum L (c.1.1.1 + 1) A c'.1.2 c'.1.1.2| else 0))) := by
    intro c'
    by_cases hS : blockLineSum L c'.1.1.1 A c'.1.2 c'.1.1.2 = 0
    · rw [hS, mul_zero, mul_zero]
      positivity
    · refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 (pow_pos hm _)).le
      have hw := lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero hgeom hϱ₁
        hϱ₂ hsep c c' (by rw [← hA]; exact hS)
      rcases hw with h | h
      · have hle : (L : ℝ) ^ (c'.1.1.1 : ℕ) ≤ L * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
          rw [h]
          exact le_mul_of_one_le_left hm.le (Nat.one_le_cast.2 hL)
        have hSeq : blockLineSum L c'.1.1.1 A c'.1.2 c'.1.1.2 =
            |blockLineSum L c.1.1.1 A c'.1.2 c'.1.1.2| := by
          rw [h, abs_of_nonneg (hS0 _ _)]
        rw [ite_eq_left h, ite_eq_right (show ¬((c'.1.1.1 : ℕ) = c.1.1.1 + 1) by omega),
          add_zero, ← hSeq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by positivity)) hη) (hS0 _ _)
      · have hle : (L : ℝ) ^ (c'.1.1.1 : ℕ) ≤ L * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
          rw [h, pow_succ, mul_comm]
        have hSeq : blockLineSum L c'.1.1.1 A c'.1.2 c'.1.1.2 =
            |blockLineSum L (c.1.1.1 + 1) A c'.1.2 c'.1.1.2| := by
          rw [h, abs_of_nonneg (hS0 _ _)]
        rw [ite_eq_right (show ¬((c'.1.1.1 : ℕ) = c.1.1.1) by omega), ite_eq_left h, zero_add,
          ← hSeq]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hle (by positivity)) hη) (hS0 _ _)
  have hA1 : ∑ μ, ∑ x, |A μ x| ≤ 12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι) *
      ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by
    simp only [hA, abs_abs]
    exact sum_sum_abs_liftExactProfile_le hgeom c
  have hm0 : (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 := hm.ne'
  calc ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η *
          blockLineSum L c'.1.1.1 A c'.1.2 c'.1.1.2)
      ≤ ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            ((Fintype.card ι + 1) * (L * (L : ℝ) ^ (c.1.1.1 : ℕ)) * η *
              ((if (c'.1.1.1 : ℕ) = c.1.1.1 then
                  |blockLineSum L c.1.1.1 A c'.1.2 c'.1.1.2| else 0) +
                (if (c'.1.1.1 : ℕ) = c.1.1.1 + 1 then
                  |blockLineSum L (c.1.1.1 + 1) A c'.1.2 c'.1.1.2| else 0))) :=
        sum_le_sum fun c' _ ↦ hterm c'
    _ = (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ((Fintype.card ι + 1) * (L * (L : ℝ) ^ (c.1.1.1 : ℕ)) * η *
            (∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
                (if (c'.1.1.1 : ℕ) = c.1.1.1 then
                  |blockLineSum L c.1.1.1 A c'.1.2 c'.1.1.2| else 0) +
              ∑ c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
                (if (c'.1.1.1 : ℕ) = c.1.1.1 + 1 then
                  |blockLineSum L (c.1.1.1 + 1) A c'.1.2 c'.1.1.2| else 0))) := by
        rw [← mul_sum, ← mul_sum, sum_add_distrib]
    _ ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ((Fintype.card ι + 1) * (L * (L : ℝ) ^ (c.1.1.1 : ℕ)) * η *
            ((L : ℝ) ^ (c.1.1.1 : ℕ) * ∑ μ, ∑ x, |A μ x| +
              (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) * ∑ μ, ∑ x, |A μ x|)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (add_le_add (sum_ite_abs_blockLineSum_le A) (sum_ite_abs_blockLineSum_le A))
          (by positivity)) (by positivity)
    _ ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ((Fintype.card ι + 1) * (L * (L : ℝ) ^ (c.1.1.1 : ℕ)) * η *
            ((L : ℝ) ^ (c.1.1.1 : ℕ) * (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι) *
                ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1)) +
              (L : ℝ) ^ ((c.1.1.1 : ℕ) + 1) * (12 ^ Fintype.card ι *
                (1 + 12 ^ Fintype.card ι) *
                  ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1)))) := by
        gcongr
    _ = (Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * ((L : ℝ) ^ (c.1.1.1 : ℕ) * η) := by
        rw [pow_succ (L : ℝ) (c.1.1.1 : ℕ)]
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hη₀ (by positivity)

/-- **The framed exact lift is an approximate right inverse of the line sums at a background, in
the weighted norm** `∑_c m_c^{-(d+4)} ‖z_c‖²` (the premise `hJ` of
`Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model`): for gauges `g_c`, boxes
`b_c + [0, R_c)^d` (`R_c ≤ n`) in which the links of `U^{g_c}` are within `η_c` of `1`, each
containing with the margin of `norm_levelLineSum_gaugeField_liftExactProfile_sub_le` the block of
every row that reads `J_c`, and `0 ≤ η_c`, `m_c η_c ≤ η₀`,
`∑ m^{-(d+4)} ‖(Q(U) J z - z)‖² ≤ δ₁² ∑ m^{-(d+4)} ‖z‖²` with
`δ₁² = (d + 1)² L^{d+3} (1 + L) K_J 12^d (1 + 12^d) η₀²`, `K_J = 2·6^d (1 + 2·6^d)`: the block
bounds (`blockNorm_levelLineSumMatrix_mul_framedLiftMatrix_sub_one_le`), the row and column sums
(`sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_row`, `…_col`), the weight ratio at most
`1` on the read blocks (a row reading `J_c` has `m_c ≤ m_{c'}`) and the weighted block Schur test
(`Matrix.sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le`). -/
theorem sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (R : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℕ) (hRn : ∀ c, R c ≤ n)
    {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} (hη : ∀ c, 0 ≤ η c) {η₀ : ℝ}
    (hη₀0 : 0 ≤ η₀) (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (hV : ∀ c (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b c ν).val < R c) →
      (z μ - b c μ).val + 1 < R c →
      ‖((gaugeLink (g c) U ⟨z, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η c)
    (hbox : ∀ (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (t : ℕ),
      blockCorner L c'.1.1.1 x = c'.1.1.2 → t < L ^ (c'.1.1.1 : ℕ) →
      (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
        ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
          liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
      ∀ ν, (c'.1.1.2 ν - b c ν).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤ R c)
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ z - z) q‖ ^ 2 ≤
      ((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * η₀) *
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  obtain ⟨w, hw⟩ : ∃ w : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ,
      w = fun c ↦ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ := ⟨_, rfl⟩
  have hw0 : ∀ c, 0 < w c := fun c ↦ by rw [hw]; positivity
  -- the block bound, weighted
  have hentry : ∀ c' c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      √(w c') / √(w c) * blockNorm Prod.fst Prod.fst
          (levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g - 1) c' c ≤
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η c *
            blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2) := by
    intro c' c
    have hb := blockNorm_levelLineSumMatrix_mul_framedLiftMatrix_sub_one_le ho ho' hgeom hϱ hsep U
      g c' c (hη c) (hRn c) (hV c) (hbox c c')
    have hr0 : 0 ≤ √(w c') / √(w c) := by positivity
    have hB0 : 0 ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η c *
          blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2) := by
      have := hη c
      have : 0 ≤ blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2 :=
        sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
      positivity
    refine (mul_le_mul_of_nonneg_left hb hr0).trans ?_
    by_cases hS : blockLineSum L c'.1.1.1 (fun μ x ↦ |liftExactProfile c μ x|) c'.1.2 c'.1.1.2 = 0
    · have hz : ∑ x ∈ univ.filter (fun x ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
          ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)),
            |liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n))| = 0 := hS
      rw [hz, hS]
      simp only [mul_zero, le_refl]
    · have hw' := lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero hgeom hϱ₁
        hϱ₂ hsep c c' hS
      have hmle : (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ (L : ℝ) ^ (c'.1.1.1 : ℕ) :=
        pow_le_pow_right₀ (Nat.one_le_cast.2 hL) (by omega)
      have hwle : w c' ≤ w c := by
        rw [hw]
        exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hmle _)
      have hr1 : √(w c') / √(w c) ≤ 1 :=
        (div_le_one (Real.sqrt_pos.2 (hw0 c))).2 (Real.sqrt_le_sqrt hwle)
      exact mul_le_of_le_one_left hB0 hr1
  have hsub : (levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ z - z =
      (levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g - 1) *ᵥ z := by
    rw [sub_mulVec, one_mulVec]
  rw [hsub]
  have h := sum_mul_norm_sq_mulVec_le_of_blockNorm_row_col_sum_le (p := Prod.fst)
    (A := levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g - 1) hw0 (by positivity)
    (fun c' ↦ (sum_le_sum fun c _ ↦ hentry c' c).trans
      (sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_row hgeom hϱ₁ hϱ₂ hsep hη hη₀ c'))
    (fun c ↦ (sum_le_sum fun c' _ ↦ hentry c' c).trans
      (sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_col hgeom hϱ₁ hϱ₂ hsep c (hη c)
        (hη₀ c))) z
  simpa only [hw] using h

/-- **The framed exact lift at a background with small plaquettes**: on a geometry separated at
`ϱ`, at a gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, if `12 L^{k+1} + 2 ≤ n`, there are gauges
`g_c`, one per column (the axial gauges of the boxes of the exact columns,
`exists_box_of_reads_liftProfile_ne_zero`, `exists_gaugeTransform_norm_sub_one_le_of_box`), for
which `∑ m^{-(d+4)} ‖Q(U) J z - z‖² ≤ δ₁² ∑ m^{-(d+4)} ‖z‖²` with the constant of
`sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le` at `η₀ = 14 d L³ κ₀`:
the box of a column of level `j` has side `R = 12 L^{j+1} + 2`, its links are within
`d R L² κ₀ / L^{2j}` of `1`, and `L^j d R L² κ₀ / L^{2j} ≤ 14 d L³ κ₀`. -/
theorem exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hn : 12 * L ^ (k + 1) + 2 ≤ n) :
    ∃ g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼),
      ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
            ‖((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ z - z) q‖ ^ 2 ≤
          ((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
              (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
              (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
            ((Fintype.card ι + 1) * L * (1 + L) *
              (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
              (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀)) *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  have hRn : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n := fun c ↦ by
    have hck : (c.1.1.1 : ℕ) + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 c.1.1.1.2)
    have := Nat.pow_le_pow_right hL hck
    omega
  choose b hb using fun c ↦ exists_box_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c (hRn c)
  choose g hg using fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    exists_gaugeTransform_norm_sub_one_le_of_box hgeom ho ho' hκ₀ hU (hRn c) (b c) (hb c).1
  refine ⟨g, fun z ↦ ?_⟩
  have hη : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 ≤ (Fintype.card ι : ℝ) * ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
        ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) := fun c ↦ by positivity
  have hη₀ : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (L : ℝ) ^ (c.1.1.1 : ℕ) * ((Fintype.card ι : ℝ) *
        ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)) ≤
        14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀ := fun c ↦ by
    have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := one_le_pow₀ hL1
    have hm0 : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    have hcast : ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) =
        12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2 := by
      push_cast
      rw [pow_succ]
    have hkey : (L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) ≤
        14 * L * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL1) hm0.le) hm0.le,
        mul_nonneg hm0.le (sub_nonneg.2 hm1)]
    have hfrac : (L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤ 14 * L := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hkey
    rw [hcast]
    calc (L : ℝ) ^ (c.1.1.1 : ℕ) * ((Fintype.card ι : ℝ) *
          (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
            ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2))
        = (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * κ₀ *
          ((L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * κ₀ * (14 * L) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀ := by ring
  exact sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le ho ho' hgeom hϱ hϱ₂
    hsep U g b (fun c ↦ 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2) hRn hη (by positivity) hη₀
    (fun c ↦ hg c) (fun c c' ↦ (hb c).2 c') z

/-- **The curl energy is at most four times the covariant gradient energy of the components**: at
every gauge field, `∑ ‖C(U) A‖² ≤ 4 ∑_{x, μ, ν} ‖U(x, μ) A(x + e_μ, ν) - A(x, ν)‖²`; the curl at
`(x, (μ, ν))` is the difference of the covariant differences of the components `ν` along `μ` and
`μ` along `ν` (`euclideanField_covariantCurlMatrix_mulVec`). -/
theorem sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 ≤
      4 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)‖ ^ 2 := by
  obtain ⟨G, hG⟩ : ∃ G : (ι → ZMod n) → ι → ι → 𝔼, ∀ x μ ν, G x μ ν =
      (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
        euclideanField A (x, ν) := ⟨_, fun _ _ _ ↦ rfl⟩
  have h2 : ∀ a b : 𝔼, ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b ↦ by
    have h := norm_sub_le a b
    nlinarith [norm_nonneg (a - b), norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]
  rw [sum_norm_sq_eq_sum_norm_euclideanField_sq, Fintype.sum_prod_type]
  calc ∑ x : ι → ZMod n, ∑ q : ι × ι,
        ‖euclideanField (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) (x, q)‖ ^ 2
      ≤ ∑ x : ι → ZMod n, ∑ q : ι × ι, (2 * ‖G x q.1 q.2‖ ^ 2 + 2 * ‖G x q.2 q.1‖ ^ 2) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun q _ ↦ by
          obtain ⟨μ, ν⟩ := q
          rw [euclideanField_covariantCurlMatrix_mulVec, hG, hG]
          exact h2 _ _
    _ = 4 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, ‖G x μ ν‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        have hc : ∑ μ : ι, ∑ ν : ι, ‖G x ν μ‖ ^ 2 = ∑ μ : ι, ∑ ν : ι, ‖G x μ ν‖ ^ 2 := sum_comm
        rw [Fintype.sum_prod_type]
        simp only [sum_add_distrib, ← mul_sum]
        rw [hc]
        ring
    _ = _ := by simp only [hG]

/-- **The divergence energy is at most `d` times the covariant gradient energy along the bonds**:
at every gauge field, `∑ ‖D(U)ᴴ A‖² ≤ d ∑_{x, μ} ‖U(x, μ) A(x + e_μ, μ) - A(x, μ)‖²`:
`D(U)ᴴ A` is the sum over `μ` of the adjoint covariant differences of the components
(`conjTranspose_covariantDiffMatrix_mulVec`), and the adjoint of the transported shift moves the
sum by `e_μ` and costs a unitary. -/
theorem sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (A : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ r, ‖((torusDiffMatrix U)ᴴ *ᵥ A) r‖ ^ 2 ≤
      Fintype.card ι * ∑ x : ι → ZMod n, ∑ μ : ι,
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, μ)) -
          euclideanField A (x, μ)‖ ^ 2 := by
  have hsum : (torusDiffMatrix U)ᴴ *ᵥ A = ∑ μ : ι,
      (covariantStep (Pi.single · 1) U μ)ᴴ *ᵥ fun s ↦ A ((s.1, μ), s.2) := by
    funext r
    rw [Finset.sum_apply]
    exact conjTranspose_covariantDiffMatrix_mulVec _ U A r
  have hpt : ∀ (μ : ι) (y : ι → ZMod n),
      euclideanField ((covariantStep (Pi.single · 1) U μ)ᴴ *ᵥ fun s ↦ A ((s.1, μ), s.2)) y =
        star (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (y - Pi.single μ 1, μ)) -
          euclideanField A (y, μ) := fun μ y ↦ by
    rw [covariantStep, conjTranspose_sub, conjTranspose_one, sub_mulVec, one_mulVec,
      euclideanField_sub, euclideanField_conjTranspose_transportShift_mulVec]
    rfl
  have hun : ∀ (u : unitary (𝔼 →L[ℂ] 𝔼)) (v w : 𝔼),
      ‖star (u : 𝔼 →L[ℂ] 𝔼) v - w‖ = ‖(u : 𝔼 →L[ℂ] 𝔼) w - v‖ := fun u v w ↦ by
    rw [← Unitary.norm_map u, map_sub, ← Unitary.coe_star, Unitary.star_eq_inv,
      coe_unitary_apply_inv_apply, norm_sub_rev]
  rw [sum_norm_sq_eq_sum_norm_euclideanField_sq]
  calc ∑ y : ι → ZMod n, ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ A) y‖ ^ 2
      ≤ ∑ y : ι → ZMod n, Fintype.card ι * ∑ μ : ι,
          ‖star (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (y - Pi.single μ 1, μ)) -
            euclideanField A (y, μ)‖ ^ 2 := sum_le_sum fun y _ ↦ by
        rw [hsum, euclideanField_sum]
        simp only [hpt]
        refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
        have h := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun μ ↦
          ‖star (U ⟨y - Pi.single μ 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (y - Pi.single μ 1, μ)) -
            euclideanField A (y, μ)‖)
        simpa only [card_univ] using h
    _ = Fintype.card ι * ∑ x : ι → ZMod n, ∑ μ : ι,
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, μ)) -
          euclideanField A (x, μ)‖ ^ 2 := by
        rw [← mul_sum, sum_comm, sum_comm (s := (univ : Finset (ι → ZMod n)))]
        congr 1
        refine sum_congr rfl fun μ _ ↦ ?_
        refine Fintype.sum_equiv (Equiv.subRight (Pi.single μ 1 : ι → ZMod n)) _ _ fun y ↦ ?_
        simp only [Equiv.subRight_apply, sub_add_cancel]
        rw [hun]

/-- **Witness of the hypotheses of `exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le`,
jointly**: on the torus of side `n = 13 L^{k+1}` (`L ≥ 2`) with the constant domains `Ω j = univ`
(a multiscale geometry separated at every `ϱ`, `isMultiscaleGeometry_const_univ_and_separated`), at
`ϱ = 2 d (L + 2) + 3 + 4 d L + 2 d (6 L + 1) L`, the trivial gauge field and `κ₀ = 0`, all the
hypotheses hold together: the geometry, the three separations, the plaquette bound and
`12 L^{k+1} + 2 ≤ n`.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion (at `κ₀ = 0`
its constant vanishes). The separations and the plaquette bound hold here for every `ϱ` and every
`κ₀ ≥ 0`; on a geometry with proper domains they are regime-dependent (large `ϱ`, small `κ₀`). -/
theorem exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le_const_univ {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} (hL : 2 ≤ L) (hn : n = 13 * L ^ (k + 1)) :
    ∃ g : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) → (ι → ZMod n) →
        unitary (𝔼 →L[ℂ] 𝔼),
      ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ → ℂ,
        ∑ q : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ,
          (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
            ‖((levelLineSumMatrix univ o L k (fun _ ↦ univ)
              (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) * framedLiftMatrix g) *ᵥ z -
                z) q‖ ^ 2 ≤
          ((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
              (14 * Fintype.card ι * (L : ℝ) ^ 3 * 0) *
              (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
            ((Fintype.card ι + 1) * L * (1 + L) *
              (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
              (14 * Fintype.card ι * (L : ℝ) ^ 3 * 0)) *
            ∑ q : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ,
              (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ n := ⟨13 * L, by rw [hn, pow_succ]; ring⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn
    (2 * Fintype.card ι * ((L : ℝ) + 2) + 3 + 4 * Fintype.card ι * L +
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
  have h1 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have h2 : 0 ≤ 2 * ((Fintype.card ι : ℝ) * (6 * (L : ℝ) + 1)) * L := by positivity
  have h3 : 0 ≤ 2 * (Fintype.card ι : ℝ) * ((L : ℝ) + 2) := by positivity
  have hpow : 2 ≤ L ^ (k + 1) := hL.trans (le_self_pow hL1 (Nat.succ_ne_zero k))
  exact exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le ho ho' hgeom (by linarith)
    (by linarith) (by linarith) hsep 1 le_rfl
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (by omega)

omit [Fintype ι] [NeZero n] [DecidableEq κ] in
/-- **The covariant gradient of a framed profile column**: for a real profile `J`, a colour `w` and
a gauge `g`, the `1`-form `F = g⁻¹ (J ⊗ w)` (transformed at the base sites) has
`‖U(x, μ) F(x + e_μ, ν) - F(x, ν)‖ ≤ (|J_ν(x + e_μ) - J_ν(x)| + |J_ν(x)| ‖U^g(x, μ) - 1‖) ‖w‖`:
in the gauge `g` the transport is `U^g(x, μ)`, and only the link at the base site `x` enters the
defect. -/
theorem norm_transport_gaugeField_profile_sub_le (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (J : ι → (ι → ZMod n) → ℝ) (w : 𝔼)
    (x : ι → ZMod n) (μ ν : ι) :
    ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹)
        (fun p ↦ (J p.1.2 p.1.1 : ℂ) * w p.2)) (x + Pi.single μ 1, ν)) -
      euclideanField (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹)
        (fun p ↦ (J p.1.2 p.1.1 : ℂ) * w p.2)) (x, ν)‖ ≤
      (|J ν (x + Pi.single μ 1) - J ν x| +
        |J ν x| * ‖((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖) * ‖w‖ := by
  have hF : ∀ y : ι → ZMod n, euclideanField (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹)
      (fun p ↦ (J p.1.2 p.1.1 : ℂ) * w p.2)) (y, ν) =
        (J ν y : ℂ) • (((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) w := fun y ↦ by
    have hX : euclideanField (fun p : ((ι → ZMod n) × ι) × κ ↦ (J p.1.2 p.1.1 : ℂ) * w p.2)
        (y, ν) = (J ν y : ℂ) • w := by
      ext i
      simp [euclideanField]
    rw [euclideanField_gaugeField, hX, map_smul]
  set V : 𝔼 →L[ℂ] 𝔼 := ((gaugeLink g U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hVdef
  have hV : V w = (g x : 𝔼 →L[ℂ] 𝔼) ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)
      ((((g (x + Pi.single μ 1))⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) w)) := by
    simp only [hVdef, gaugeLink, gaugeTransform_apply, LatticeLink.target_mk, coe_unitary_mul_apply]
  have hVn : ‖V w‖ = ‖w‖ := Unitary.norm_map _ w
  have hVw : ‖V w - w‖ ≤ ‖V - 1‖ * ‖w‖ := by
    simpa using (V - 1).le_opNorm w
  rw [hF, hF, map_smul, ← Unitary.norm_map (g x), map_sub, map_smul, map_smul,
    coe_unitary_apply_inv_apply, ← hV]
  have hsplit : (J ν (x + Pi.single μ 1) : ℂ) • V w - (J ν x : ℂ) • w =
      ((J ν (x + Pi.single μ 1) - J ν x : ℝ) : ℂ) • V w + (J ν x : ℂ) • (V w - w) := by
    rw [Complex.ofReal_sub, sub_smul, smul_sub]
    abel
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs, hVn]
  have hb := mul_le_mul_of_nonneg_left hVw (abs_nonneg (J ν x))
  nlinarith [abs_nonneg (J ν (x + Pi.single μ 1) - J ν x), norm_nonneg w]

/-- **The covariant gradient of the framed exact lift, column by column**: at every gauge field
`U`, `‖U(x, μ) (J z)(x + e_μ, ν) - (J z)(x, ν)‖` is at most the sum over the bonds `c` of
`m_c^{-(d+2)} (|J_c(x + e_μ, ν) - J_c(x, ν)| + |J_c(x, ν)| ‖U^{g_c}(x, μ) - 1‖) ‖z_c‖`, `z_c` the
colour vector of `z` at `c`: `J z` is the sum of the framed columns
(`framedLiftMatrix_mulVec_of_support`), and each column is bounded by
`norm_transport_gaugeField_profile_sub_le` at the colour `g_c(y_c) z_c`, of norm `‖z_c‖`. -/
theorem norm_transport_framedLiftMatrix_mulVec_sub_le {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (x : ι → ZMod n) (μ ν : ι) :
    ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField (framedLiftMatrix g *ᵥ z) (x + Pi.single μ 1, ν)) -
        euclideanField (framedLiftMatrix g *ᵥ z) (x, ν)‖ ≤
      ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        ((|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| +
          |liftExactProfile c ν x| *
            ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖) *
          ‖(WithLp.toLp 2 fun i ↦ z (c, i) : 𝔼)‖) := by
  obtain ⟨zc, hzc⟩ : ∃ zc : LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∀ c q, zc c q = if q.1 = c then z q else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hz : z = ∑ c, zc c := by
    funext q
    rw [Finset.sum_apply]
    simp only [hzc]
    exact (Finset.sum_ite_eq_of_mem univ q.1 (fun _ ↦ z q) (mem_univ _)).symm
  have hJ : framedLiftMatrix g *ᵥ z = ∑ c, framedLiftMatrix g *ᵥ zc c := by
    rw [← mulVec_sum]
    exact congrArg (framedLiftMatrix g *ᵥ ·) hz
  have hcol : ∀ c, framedLiftMatrix g *ᵥ zc c =
      (Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ •
        gaugeField (fun p : (ι → ZMod n) × ι ↦ (g c p.1)⁻¹)
          (fun p ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) *
            ((g c c.1.1.2 : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ z (c, i))) p.2) := by
    intro c
    have h := framedLiftMatrix_mulVec_of_support g c (f := zc c) fun j hj ↦ by
      by_contra hjc
      rw [hzc, ite_eq_right hjc] at hj
      exact hj rfl
    have hw : (WithLp.toLp 2 fun i ↦ zc c (c, i) : 𝔼) = WithLp.toLp 2 fun i ↦ z (c, i) := by
      congr 1
      funext i
      rw [hzc]
      exact ite_eq_left rfl
    rw [hw] at h
    exact h
  have hsm : ∀ (a : ℂ) (F : ((ι → ZMod n) × ι) × κ → ℂ) (y : (ι → ZMod n) × ι),
      euclideanField (a • F) y = a • euclideanField F y := fun a F y ↦ by
    ext i
    simp [euclideanField]
  rw [hJ, euclideanField_sum, euclideanField_sum, map_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  rw [hcol c, hsm, hsm, map_smul, ← smul_sub, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
  refine (norm_transport_gaugeField_profile_sub_le (g c) U (liftExactProfile c)
    ((g c c.1.1.2 : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ z (c, i))) x μ ν).trans_eq ?_
  rw [Unitary.norm_map]

/-- **The error sum of the framed exact lift**: for `V ≥ 0` with `V_c(x, μ) ≤ η_c` wherever
`J_c(x, ν) ≠ 0`, `m_c η_c ≤ η₀` and `s ≥ 0`,
`∑_{x, μ, ν} (∑_c m_c^{-(d+2)} |J_c(x, ν)| V_c(x, μ) s_c)² ≤
d η₀² K_J 12^d (1 + 12^d) ∑_c m_c^{-(d+4)} s_c²`, `K_J = 2·6^d (1 + 2·6^d)`: Cauchy–Schwarz with the
weights `m_c⁻¹ |J_c(x, ν)|`, whose sum is at most `K_J` (`sum_inv_mul_abs_liftExactProfile_le`),
then the `ℓ¹` masses `∑_ν ∑_x |J_c| ≤ 12^d (1 + 12^d) m_c^{d+1}`
(`sum_sum_abs_liftExactProfile_le`). -/
theorem sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (V : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → ι → ℝ)
    (η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ) {η₀ : ℝ}
    (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀) (hV0 : ∀ c x μ, 0 ≤ V c x μ)
    (hV : ∀ c x μ ν, liftExactProfile c ν x ≠ 0 → V c x μ ≤ η c)
    (s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ) (hs : ∀ c, 0 ≤ s c) :
    ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          (|liftExactProfile c ν x| * V c x μ * s c)) ^ 2 ≤
      Fintype.card ι * η₀ ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
        (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
        ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι) :=
    ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  rw [← hK, ← hM]
  obtain ⟨a, ha⟩ : ∃ a : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → (ι → ZMod n) → ℝ,
      ∀ c ν x, a c ν x = ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftExactProfile c ν x| :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ,
      ∀ c, b c = (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ * s c :=
    ⟨_, fun _ ↦ rfl⟩
  have ha0 : ∀ c ν x, 0 ≤ a c ν x := fun c ν x ↦ by
    rw [ha]
    positivity
  -- the pointwise Cauchy–Schwarz bound
  have hpt : ∀ x μ ν, (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
      (|liftExactProfile c ν x| * V c x μ * s c)) ^ 2 ≤
        η₀ ^ 2 * K * ∑ c, a c ν x * b c ^ 2 := by
    intro x μ ν
    have hX0 : 0 ≤ ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftExactProfile c ν x| * V c x μ * s c) := sum_nonneg fun c _ ↦ by
      have := hV0 c x μ
      have := hs c
      positivity
    have hterm : ∀ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftExactProfile c ν x| * V c x μ * s c) ≤ η₀ * (a c ν x * b c) := fun c ↦ by
      rw [ha, hb]
      rcases eq_or_ne (liftExactProfile c ν x) 0 with h0 | h0
      · simp [h0]
      · have hm0 : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
        have hmV : (L : ℝ) ^ (c.1.1.1 : ℕ) * V c x μ ≤ η₀ :=
          (mul_le_mul_of_nonneg_left (hV c x μ ν h0) hm0.le).trans (hη₀ c)
        have he : (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            (|liftExactProfile c ν x| * V c x μ * s c) =
              (L : ℝ) ^ (c.1.1.1 : ℕ) * V c x μ *
                (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * |liftExactProfile c ν x| *
                  ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ * s c)) := by
          calc _ = ((L : ℝ) ^ (c.1.1.1 : ℕ) * ((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹) *
                ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
                  (|liftExactProfile c ν x| * V c x μ * s c)) := by
                rw [mul_inv_cancel₀ hm0.ne', one_mul]
            _ = _ := by ring
        rw [he]
        refine mul_le_mul_of_nonneg_right hmV ?_
        have := hs c
        positivity
    have hXY : ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftExactProfile c ν x| * V c x μ * s c) ≤ η₀ * ∑ c, a c ν x * b c := by
      rw [mul_sum]
      exact sum_le_sum fun c _ ↦ hterm c
    have hCS : (∑ c, a c ν x * b c) ^ 2 ≤ (∑ c, a c ν x) * ∑ c, a c ν x * b c ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun c _ ↦ ha0 c ν x)
        (fun c _ ↦ mul_nonneg (ha0 c ν x) (sq_nonneg _)) fun c _ ↦ le_of_eq (by ring)
    have hA : ∑ c, a c ν x ≤ K := by
      rw [hK]
      simpa only [ha] using sum_inv_mul_abs_liftExactProfile_le hgeom ν x
    have hB : 0 ≤ ∑ c, a c ν x * b c ^ 2 := sum_nonneg fun c _ ↦
      mul_nonneg (ha0 c ν x) (sq_nonneg _)
    calc _ ≤ (η₀ * ∑ c, a c ν x * b c) ^ 2 := pow_le_pow_left₀ hX0 hXY 2
      _ = η₀ ^ 2 * (∑ c, a c ν x * b c) ^ 2 := by ring
      _ ≤ η₀ ^ 2 * ((∑ c, a c ν x) * ∑ c, a c ν x * b c ^ 2) :=
          mul_le_mul_of_nonneg_left hCS (sq_nonneg _)
      _ ≤ η₀ ^ 2 * (K * ∑ c, a c ν x * b c ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hB) (sq_nonneg _)
      _ = η₀ ^ 2 * K * ∑ c, a c ν x * b c ^ 2 := by ring
  -- the `ℓ¹` mass of one column
  have hcol : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∑ ν : ι, ∑ x : ι → ZMod n, a c ν x * b c ^ 2 ≤
        M * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2) := fun c ↦ by
    have hm0 : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    have hm0' : (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 := hm0.ne'
    have hmass : ∑ ν : ι, ∑ x : ι → ZMod n, |liftExactProfile c ν x| ≤
        M * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1) := by
      rw [hM]
      exact sum_sum_abs_liftExactProfile_le hgeom c
    calc ∑ ν : ι, ∑ x : ι → ZMod n, a c ν x * b c ^ 2
        = (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * b c ^ 2) *
            ∑ ν : ι, ∑ x : ι → ZMod n, |liftExactProfile c ν x| := by
          rw [mul_sum]
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [ha]
          ring
      _ ≤ (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ * b c ^ 2) *
            (M * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1)) :=
          mul_le_mul_of_nonneg_left hmass (by positivity)
      _ = M * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2) := by
          rw [hb]
          field_simp
          ring
  calc ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          (|liftExactProfile c ν x| * V c x μ * s c)) ^ 2
      ≤ ∑ x : ι → ZMod n, ∑ _μ : ι, ∑ ν : ι, η₀ ^ 2 * K * ∑ c, a c ν x * b c ^ 2 :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt x μ ν
    _ = Fintype.card ι * (η₀ ^ 2 * K) *
          ∑ x : ι → ZMod n, ∑ ν : ι, ∑ c, a c ν x * b c ^ 2 := by
        simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        ring
    _ = Fintype.card ι * (η₀ ^ 2 * K) *
          ∑ c, ∑ ν : ι, ∑ x : ι → ZMod n, a c ν x * b c ^ 2 := by
        congr 1
        calc ∑ x : ι → ZMod n, ∑ ν : ι, ∑ c, a c ν x * b c ^ 2
            = ∑ x : ι → ZMod n, ∑ c, ∑ ν : ι, a c ν x * b c ^ 2 :=
              sum_congr rfl fun x _ ↦ sum_comm
          _ = ∑ c, ∑ x : ι → ZMod n, ∑ ν : ι, a c ν x * b c ^ 2 := sum_comm
          _ = ∑ c, ∑ ν : ι, ∑ x : ι → ZMod n, a c ν x * b c ^ 2 :=
              sum_congr rfl fun c _ ↦ sum_comm
    _ ≤ Fintype.card ι * (η₀ ^ 2 * K) *
          ∑ c, M * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hcol c)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) hK0))
    _ = Fintype.card ι * η₀ ^ 2 * K * M *
          ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 := by
        rw [← mul_sum]
        ring

/-- **The end profile is the normal profile reflected on the torus**: for `0 < m`, `2 m ≤ n` and
every `s : ℤ/n`, `f^E_m(s) = f_m(2 m - 2 - s)`, the reflection read on the cycle. -/
theorem liftEndProfile_val_eq_liftNormalProfile_val_sub {m : ℕ} (hm : 0 < m)
    (h2m : 2 * m ≤ n) (s : ZMod n) :
    liftEndProfile m s.val = liftNormalProfile m (((2 * m - 2 : ℕ) : ZMod n) - s).val := by
  have hv : s.val < n := ZMod.val_lt s
  have hs : s = ((s.val : ℕ) : ZMod n) := (ZMod.natCast_zmod_val s).symm
  have hsub : ((2 * m - 2 : ℕ) : ZMod n) - s = ((n + (2 * m - 2) - s.val : ℕ) : ZMod n) := by
    conv_lhs => rw [hs]
    rw [Nat.cast_sub (show s.val ≤ n + (2 * m - 2) by omega), Nat.cast_add, ZMod.natCast_self,
      zero_add]
  rw [hsub, ZMod.val_natCast]
  rcases le_or_gt s.val (2 * m - 2) with h | h
  · rw [show n + (2 * m - 2) - s.val = 2 * m - 2 - s.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    rcases le_or_gt m (s.val + 1) with h' | h'
    · unfold liftEndProfile
      rw [ite_eq_left ⟨h', by omega⟩]
    · rw [liftEndProfile_eq_zero_of_lt h', liftNormalProfile_eq_zero (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega), liftEndProfile_eq_zero_of_le (by omega),
      liftNormalProfile_eq_zero (by omega)]

/-- **The differences of the end profile along an axis of the torus** (the ends and the seam
included): `∑_s (f^E_m(s + 1) - f^E_m(s))² ≤ 2 · 73² / m` for `0 < m`, `2 m ≤ n`: the reflection
`liftEndProfile_val_eq_liftNormalProfile_val_sub` carries the differences of `f^E_m` to those of
`f_m` (`sum_liftNormalProfile_val_add_one_sub_sq_le`). -/
theorem sum_liftEndProfile_val_add_one_sub_sq_le {m : ℕ} (hm : 0 < m)
    (h2m : 2 * m ≤ n) :
    ∑ s : ZMod n, (liftEndProfile m (s + 1).val - liftEndProfile m s.val) ^ 2 ≤
      2 * 73 ^ 2 / m := by
  calc ∑ s : ZMod n, (liftEndProfile m (s + 1).val - liftEndProfile m s.val) ^ 2
      = ∑ s : ZMod n, (liftNormalProfile m (s + 1).val - liftNormalProfile m s.val) ^ 2 := by
        simp only [liftEndProfile_val_eq_liftNormalProfile_val_sub hm h2m]
        refine Fintype.sum_equiv (Equiv.subLeft (((2 * m - 2 : ℕ) : ZMod n) - 1)) _ _
          fun s ↦ ?_
        rw [Equiv.subLeft_apply,
          show ((2 * m - 2 : ℕ) : ZMod n) - 1 - s + 1 = ((2 * m - 2 : ℕ) : ZMod n) - s by ring,
          show ((2 * m - 2 : ℕ) : ZMod n) - (s + 1) = ((2 * m - 2 : ℕ) : ZMod n) - 1 - s by ring]
        ring
    _ ≤ 2 * 73 ^ 2 / m := sum_liftNormalProfile_val_add_one_sub_sq_le hm (by omega)

/-- **The differences of a column along its bond, whichever block carries the layer**: for a bond
`c` of level `j` with `2 L^j ≤ n`, `∑_x (Ψ_c(x + e_μ) - Ψ_c(x))² ≤ 2 · 73² · 16^{d-1} m^d` along
`μ = dir c`, `m = L^j`. Along the bond the factor of `Ψ_c` is the normal profile when the block of
the corner has the layer `j` and the end profile otherwise; both have
`∑_s (f(s + 1) - f(s))² ≤ 2 · 73² / m` (`sum_liftNormalProfile_val_add_one_sub_sq_le`,
`sum_liftEndProfile_val_add_one_sub_sq_le`); across it the tent has `∑_s g² ≤ 16 m`. -/
theorem sum_liftProfile_add_single_dir_sub_sq_le_of_two_mul_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (c : LevelBond S L k Ω)
    (h2m : 2 * L ^ (c.1.1.1 : ℕ) ≤ n) :
    ∑ x, (liftProfile L k Ω c c.1.2 (x + Pi.single c.1.2 1) - liftProfile L k Ω c c.1.2 x) ^ 2 ≤
      2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by
  have hL : 0 < L := hgeom.one_le
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
  have hLn : L ^ (c.1.1.1 : ℕ) ∣ n := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  have hmn : L ^ (c.1.1.1 : ℕ) ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n)) hLn
  have hm0 : 0 < L ^ (c.1.1.1 : ℕ) := pow_pos hL _
  have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
  set m : ℝ := (L : ℝ) ^ (c.1.1.1 : ℕ) with hmdef
  set ψ : ι → ZMod n → ℝ := fun ν s ↦ liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν s with hψ
  have hw : ∀ z, liftProfile L k Ω c c.1.2 z = m * ∏ ν, ψ ν (z ν) := fun z ↦ by
    rw [liftProfile_self]
    rfl
  have hsq : ∀ ν, ∑ s, ψ ν s ^ 2 = ∑ s, liftFactor L k Ω c.1.1.1 c.1.1.2 c.1.2 ν
      (s + c.1.1.2 ν) ^ 2 := fun ν ↦
    (Fintype.sum_equiv (Equiv.addRight (c.1.1.2 ν)) _ _ fun s ↦ rfl).symm
  have h1 : ∀ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2 ≤ 16 * m := fun ν hν ↦ by
    have hν' : ν ≠ c.1.2 := (mem_erase.1 hν).1
    rw [hsq]
    simp only [liftFactor, hν', ↓reduceIte, add_sub_cancel_right]
    have := sum_liftTentProfile_val_sq_le (m := L ^ (c.1.1.1 : ℕ)) hmn
    push_cast at this
    exact this
  have h0 : ∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2 ≤ 2 * 73 ^ 2 / m := by
    by_cases hl : layer k Ω c.1.1.2 = c.1.1.1
    · have e : ∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2 =
          ∑ s : ZMod n, (liftNormalProfile (L ^ (c.1.1.1 : ℕ)) (s + 1).val -
            liftNormalProfile (L ^ (c.1.1.1 : ℕ)) s.val) ^ 2 := by
        refine Fintype.sum_equiv (Equiv.subRight (c.1.1.2 c.1.2)) _ _ fun s ↦ ?_
        simp only [hψ, liftFactor, ↓reduceIte, hl, Equiv.subRight_apply, sub_add_eq_add_sub]
      rw [e]
      have := sum_liftNormalProfile_val_add_one_sub_sq_le hm0 hmn
      push_cast at this
      exact this
    · have e : ∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2 =
          ∑ s : ZMod n, (liftEndProfile (L ^ (c.1.1.1 : ℕ)) (s + 1).val -
            liftEndProfile (L ^ (c.1.1.1 : ℕ)) s.val) ^ 2 := by
        refine Fintype.sum_equiv (Equiv.subRight (c.1.1.2 c.1.2)) _ _ fun s ↦ ?_
        simp only [hψ, liftFactor, ↓reduceIte, hl, Equiv.subRight_apply, sub_add_eq_add_sub]
      rw [e]
      have := sum_liftEndProfile_val_add_one_sub_sq_le hm0 h2m
      push_cast at this
      exact this
  have hnn : ∀ ν, 0 ≤ ∑ s, ψ ν s ^ 2 := fun ν ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hprod : ∏ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2 ≤ (16 * m) ^ (Fintype.card ι - 1) := by
    rw [← card_univ, ← card_erase_of_mem (mem_univ c.1.2), ← prod_const]
    exact prod_le_prod₀ (fun ν _ ↦ hnn ν) h1
  have e : ∑ x, (liftProfile L k Ω c c.1.2 (x + Pi.single c.1.2 1) -
      liftProfile L k Ω c c.1.2 x) ^ 2 = m ^ 2 * ((∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2) *
        ∏ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2) := by
    simp only [hw, ← mul_sub, mul_pow, ← mul_sum]
    rw [Fintype.sum_prod_add_single_sub_prod_sq ψ c.1.2 1]
  rw [e]
  have hd1 : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨c.1.2⟩
  calc m ^ 2 * ((∑ s, (ψ c.1.2 (s + 1) - ψ c.1.2 s) ^ 2) *
        ∏ ν ∈ univ.erase c.1.2, ∑ s, ψ ν s ^ 2)
      ≤ m ^ 2 * (2 * 73 ^ 2 / m * (16 * m) ^ (Fintype.card ι - 1)) := by
        gcongr
    _ = 2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) * m ^ Fintype.card ι := by
        rw [mul_pow]
        rw [show m ^ Fintype.card ι = m * m ^ (Fintype.card ι - 1) by
          rw [← pow_succ']; congr 1; omega]
        field_simp

/-- **The gradient energy of a column of the lift**: for a bond `c` of level `j` with `2 L^j ≤ n`,
`∑_x ∑_μ ∑_ν (Ψ_c(x + e_μ, ν) - Ψ_c(x, ν))² ≤ d (2 · 73² · 16^{d-1} + 1152 · 16^{d-2}) m^d`,
`m = L^j`: only the component `ν = dir c` is not zero (`liftProfile_of_ne`); along the bond
`sum_liftProfile_add_single_dir_sub_sq_le_of_two_mul_le`, across it
`sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le`. -/
theorem sum_sum_sum_liftProfile_add_single_sub_sq_le {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    {S : Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (c : LevelBond S L k Ω)
    (h2m : 2 * L ^ (c.1.1.1 : ℕ) ≤ n) :
    ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        (liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x) ^ 2 ≤
      Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) *
        ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by
  have hν : ∀ (x : ι → ZMod n) (μ : ι), ∑ ν : ι,
      (liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x) ^ 2 =
        (liftProfile L k Ω c c.1.2 (x + Pi.single μ 1) - liftProfile L k Ω c c.1.2 x) ^ 2 :=
    fun x μ ↦ Fintype.sum_eq_single c.1.2 fun ν hν ↦ by
      rw [liftProfile_of_ne c hν, liftProfile_of_ne c hν, sub_zero, zero_pow two_ne_zero]
  simp only [hν]
  rw [sum_comm]
  have hm : (0 : ℝ) ≤ ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := by positivity
  have hA : (0 : ℝ) ≤ 2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) := by positivity
  have hB : (0 : ℝ) ≤ 1152 * 16 ^ (Fintype.card ι - 2) := by positivity
  have hμ : ∀ μ : ι, ∑ x : ι → ZMod n,
      (liftProfile L k Ω c c.1.2 (x + Pi.single μ 1) - liftProfile L k Ω c c.1.2 x) ^ 2 ≤
        (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) *
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι := fun μ ↦ by
    by_cases h : μ = c.1.2
    · rw [h]
      exact (sum_liftProfile_add_single_dir_sub_sq_le_of_two_mul_le hgeom c h2m).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB) hm)
    · exact ((sum_liftProfile_sq_le_and_sum_add_single_sub_sq_le hgeom c).2 μ h).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) hm)
  refine (sum_le_sum fun μ _ ↦ hμ μ).trans_eq ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  ring

/-- **The flat gradient sum of the columns of the lift**: for every `σ` and `2 L^k ≤ n`,
`∑_{x, μ, ν} (∑_c m_c^{-(d+2)} |Ψ_c(x + e_μ, ν) - Ψ_c(x, ν)| σ_c)² ≤ 4 e_♭ ∑_c m_c^{-(d+4)} σ_c²`,
`e_♭ = d (2 · 73² · 16^{d-1} + 1152 · 16^{d-2})`: at most two columns meet a link
(`card_filter_liftProfile_ne_zero_le_two`), so at most four have a difference at `(x, μ, ν)`
(Cauchy–Schwarz on four terms), and the gradient energy of one column is at most `e_♭ m_c^d`
(`sum_sum_sum_liftProfile_add_single_sub_sq_le`). -/
theorem sum_sq_sum_inv_pow_mul_abs_liftProfile_add_single_sub_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (h2n : 2 * L ^ k ≤ n) (σ : LevelBond S L k Ω → ℝ) :
    ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          (|liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x| * σ c)) ^ 2 ≤
      4 * (Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
        ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * σ c ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Fintype.card ι *
      (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) := ⟨_, rfl⟩
  rw [← he]
  obtain ⟨F, hF⟩ : ∃ F : LevelBond S L k Ω → (ι → ZMod n) → ι → ι → ℝ, ∀ c x μ ν, F c x μ ν =
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x| * σ c) :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  simp only [← hF]
  -- at most four columns have a difference at `(x, μ, ν)`
  have hpt : ∀ (x : ι → ZMod n) (μ ν : ι), (∑ c, F c x μ ν) ^ 2 ≤ 4 * ∑ c, F c x μ ν ^ 2 := by
    intro x μ ν
    obtain ⟨T, hT⟩ : ∃ T : Finset (LevelBond S L k Ω), T = univ.filter fun c ↦
        liftProfile L k Ω c ν (x + Pi.single μ 1) ≠ 0 ∨ liftProfile L k Ω c ν x ≠ 0 :=
      ⟨_, rfl⟩
    have hcard : (#T : ℝ) ≤ 4 := by
      have h1 := card_filter_liftProfile_ne_zero_le_two (S := S) hgeom ν (x + Pi.single μ 1)
      have h2 := card_filter_liftProfile_ne_zero_le_two (S := S) hgeom ν x
      have h4 : #T ≤ 4 := by
        rw [hT, filter_or]
        exact (card_union_le _ _).trans (by omega)
      exact_mod_cast h4
    have hsub : ∑ c, F c x μ ν = ∑ c ∈ T, F c x μ ν := by
      refine (sum_subset (subset_univ T) fun c _ hc ↦ ?_).symm
      rw [hT] at hc
      simp only [mem_filter, mem_univ, true_and, not_or, not_not] at hc
      rw [hF, hc.1, hc.2, sub_zero, abs_zero, zero_mul, mul_zero]
    rw [hsub]
    calc (∑ c ∈ T, F c x μ ν) ^ 2 ≤ #T * ∑ c ∈ T, F c x μ ν ^ 2 := sq_sum_le_card_mul_sum_sq
      _ ≤ 4 * ∑ c, F c x μ ν ^ 2 :=
          mul_le_mul hcard (sum_le_sum_of_subset_of_nonneg (subset_univ T)
            fun _ _ _ ↦ sq_nonneg _) (sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)
  -- the gradient energy of one column
  have hcol : ∀ c : LevelBond S L k Ω, ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F c x μ ν ^ 2 ≤
      e * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * σ c ^ 2) := fun c ↦ by
    have hm0 : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    have hm0' : (L : ℝ) ^ (c.1.1.1 : ℕ) ≠ 0 := hm0.ne'
    have h2m : 2 * L ^ (c.1.1.1 : ℕ) ≤ n :=
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right hL (Nat.lt_succ_iff.1 c.1.1.1.2))).trans h2n
    have hD := sum_sum_sum_liftProfile_add_single_sub_sq_le hgeom c h2m
    rw [← he] at hD
    calc ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F c x μ ν ^ 2
        = ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ * σ c) ^ 2 *
            ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
              (liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun μ _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun ν _ ↦ ?_
          rw [hF]
          simp only [mul_pow, sq_abs]
          ring
      _ ≤ ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ * σ c) ^ 2 *
            (e * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι) :=
          mul_le_mul_of_nonneg_left hD (sq_nonneg _)
      _ = e * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * σ c ^ 2) := by
          field_simp
          ring
  calc ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, (∑ c, F c x μ ν) ^ 2
      ≤ ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, 4 * ∑ c, F c x μ ν ^ 2 :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ hpt x μ ν
    _ = 4 * ∑ c, ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F c x μ ν ^ 2 := by
        simp only [← mul_sum]
        congr 1
        calc ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, ∑ c, F c x μ ν ^ 2
            = ∑ x : ι → ZMod n, ∑ μ : ι, ∑ c, ∑ ν : ι, F c x μ ν ^ 2 :=
              sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_comm
          _ = ∑ x : ι → ZMod n, ∑ c, ∑ μ : ι, ∑ ν : ι, F c x μ ν ^ 2 :=
              sum_congr rfl fun x _ ↦ sum_comm
          _ = ∑ c, ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F c x μ ν ^ 2 := sum_comm
    _ ≤ 4 * ∑ c, e * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * σ c ^ 2) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hcol c) (by norm_num)
    _ = 4 * e * ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * σ c ^ 2 := by
        rw [← mul_sum]
        ring

omit [Fintype ι] [LinearOrder ι] [NeZero n] in
/-- **A weighted Schur bound for coefficients that raise the side**: for positive sides `w`,
coefficients `E` with `w_c ≤ w_r` wherever `E_{cr} ≠ 0`, the row sums
`∑_c w_c⁻¹ |E_{cr}| ≤ A w_r⁻¹` (`A ≥ 0`) and the column sums `∑_r w_r^{d+1} |E_{cr}| ≤ B w_c^{d+1}`,
`∑_r w_r^d (∑_c w_c^{-(d+2)} |E_{cr}| σ_c)² ≤ A B ∑_c w_c^{-(d+4)} σ_c²`: Cauchy–Schwarz with the
weights `w_c⁻¹ |E_{cr}|`, then `w_r^{d-1} ≤ w_r^{d+1} w_c^{-2}`. -/
theorem sum_pow_mul_sq_sum_inv_pow_mul_abs_le_of_row_col {C : Type*} [Fintype C] (d : ℕ)
    (w : C → ℝ) (hw : ∀ c, 0 < w c) (E : C → C → ℝ) {A B : ℝ} (hA : 0 ≤ A)
    (hrow : ∀ r, ∑ c, (w c)⁻¹ * |E c r| ≤ A * (w r)⁻¹)
    (hcol : ∀ c, ∑ r, w r ^ (d + 1) * |E c r| ≤ B * w c ^ (d + 1))
    (hsupp : ∀ c r, E c r ≠ 0 → w c ≤ w r) (σ : C → ℝ) :
    ∑ r, w r ^ d * (∑ c, (w c ^ (d + 2))⁻¹ * (|E c r| * σ c)) ^ 2 ≤
      A * B * ∑ c, (w c ^ (d + 4))⁻¹ * σ c ^ 2 := by
  -- the comparison of the sides on one coefficient
  have key : ∀ a b : ℝ, 0 < a → a ≤ b →
      b ^ d * b⁻¹ * (a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2) ≤
        b ^ (d + 1) * ((a ^ (d + 4))⁻¹ * (a ^ (d + 1))⁻¹) := by
    intro a b ha hab
    have hb : 0 < b := ha.trans_le hab
    have hv : b⁻¹ ≤ a⁻¹ := inv_anti₀ ha hab
    have hv0 : 0 ≤ b⁻¹ := inv_nonneg.2 hb.le
    have e0 : b ^ (d + 1) = b ^ d * b := pow_succ b d
    have e1 : b ^ d * b⁻¹ = b ^ (d + 1) * b⁻¹ ^ 2 := by
      rw [e0, sq, ← mul_assoc, mul_assoc (b ^ d) b b⁻¹, mul_inv_cancel₀ hb.ne', mul_one]
    have e2 : (a ^ (d + 4))⁻¹ * (a ^ (d + 1))⁻¹ = a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2 * a⁻¹ ^ 2 := by
      simp only [← inv_pow]
      ring
    rw [e1, e2]
    have hpos : 0 ≤ b ^ (d + 1) * (a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2) := by positivity
    calc b ^ (d + 1) * b⁻¹ ^ 2 * (a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2)
        = b ^ (d + 1) * (a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2) * b⁻¹ ^ 2 := by ring
      _ ≤ b ^ (d + 1) * (a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2) * a⁻¹ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hv 2) hpos
      _ = b ^ (d + 1) * (a⁻¹ * ((a ^ (d + 1))⁻¹) ^ 2 * a⁻¹ ^ 2) := by ring
  -- one coefficient
  have hterm : ∀ c r, w r ^ d * (w r)⁻¹ *
      ((w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) ^ 2) ≤
        w r ^ (d + 1) * |E c r| * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) := by
    intro c r
    rcases eq_or_ne (E c r) 0 with h0 | h0
    · simp [h0]
    · have hk := key (w c) (w r) (hw c) (hsupp c r h0)
      have hE0 : 0 ≤ |E c r| * σ c ^ 2 := by positivity
      calc w r ^ d * (w r)⁻¹ * ((w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) ^ 2)
          = |E c r| * σ c ^ 2 *
              (w r ^ d * (w r)⁻¹ * ((w c)⁻¹ * ((w c ^ (d + 1))⁻¹) ^ 2)) := by ring
        _ ≤ |E c r| * σ c ^ 2 *
              (w r ^ (d + 1) * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹)) :=
            mul_le_mul_of_nonneg_left hk hE0
        _ = w r ^ (d + 1) * |E c r| * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) := by
            ring
  -- one row, by Cauchy–Schwarz
  have hr : ∀ r, w r ^ d * (∑ c, (w c ^ (d + 2))⁻¹ * (|E c r| * σ c)) ^ 2 ≤
      A * ∑ c, w r ^ (d + 1) * |E c r| * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) := by
    intro r
    have ha0 : ∀ c, 0 ≤ (w c)⁻¹ * |E c r| := fun c ↦
      mul_nonneg (inv_nonneg.2 (hw c).le) (abs_nonneg _)
    have hrc : ∀ c, (w c ^ (d + 2))⁻¹ * (|E c r| * σ c) =
        (w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) := fun c ↦ by
      have h2 : (w c ^ (d + 2))⁻¹ = (w c)⁻¹ * (w c ^ (d + 1))⁻¹ := by
        rw [← mul_inv]
        congr 1
        ring
      rw [h2]
      ring
    have hCS : (∑ c, (w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c)) ^ 2 ≤
        (∑ c, (w c)⁻¹ * |E c r|) * ∑ c, (w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) ^ 2 :=
      sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun c _ ↦ ha0 c)
        (fun c _ ↦ mul_nonneg (ha0 c) (sq_nonneg _)) fun c _ ↦ le_of_eq (by ring)
    have hB0 : 0 ≤ ∑ c, (w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) ^ 2 :=
      sum_nonneg fun c _ ↦ mul_nonneg (ha0 c) (sq_nonneg _)
    have hwr : 0 ≤ w r ^ d := pow_nonneg (hw r).le _
    rw [sum_congr rfl fun c _ ↦ hrc c]
    calc w r ^ d * (∑ c, (w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c)) ^ 2
        ≤ w r ^ d * ((A * (w r)⁻¹) *
            ∑ c, (w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) ^ 2) :=
          mul_le_mul_of_nonneg_left (hCS.trans (mul_le_mul_of_nonneg_right (hrow r) hB0)) hwr
      _ = A * ∑ c, w r ^ d * (w r)⁻¹ *
            ((w c)⁻¹ * |E c r| * ((w c ^ (d + 1))⁻¹ * σ c) ^ 2) := by
          simp only [mul_sum]
          refine sum_congr rfl fun c _ ↦ ?_
          ring
      _ ≤ A * ∑ c, w r ^ (d + 1) * |E c r| *
            ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun c _ ↦ hterm c r) hA
  have hG0 : ∀ c, 0 ≤ (w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2 := fun c ↦
    mul_nonneg (mul_nonneg (inv_nonneg.2 (pow_nonneg (hw c).le _))
      (inv_nonneg.2 (pow_nonneg (hw c).le _))) (sq_nonneg _)
  have hGc : ∀ c, B * w c ^ (d + 1) * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) =
      B * ((w c ^ (d + 4))⁻¹ * σ c ^ 2) := fun c ↦ by
    have hne : w c ^ (d + 1) ≠ 0 := pow_ne_zero _ (hw c).ne'
    calc B * w c ^ (d + 1) * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2)
        = B * (w c ^ (d + 1) * (w c ^ (d + 1))⁻¹) * ((w c ^ (d + 4))⁻¹ * σ c ^ 2) := by ring
      _ = B * ((w c ^ (d + 4))⁻¹ * σ c ^ 2) := by rw [mul_inv_cancel₀ hne, mul_one]
  calc ∑ r, w r ^ d * (∑ c, (w c ^ (d + 2))⁻¹ * (|E c r| * σ c)) ^ 2
      ≤ ∑ r, A * ∑ c, w r ^ (d + 1) * |E c r| *
          ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) := sum_le_sum fun r _ ↦ hr r
    _ = A * ∑ c, (∑ r, w r ^ (d + 1) * |E c r|) *
          ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) := by
        rw [← mul_sum, sum_comm]
        congr 1
        exact sum_congr rfl fun c _ ↦ (sum_mul _ _ _).symm
    _ ≤ A * ∑ c, B * w c ^ (d + 1) * ((w c ^ (d + 4))⁻¹ * (w c ^ (d + 1))⁻¹ * σ c ^ 2) :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_right (hcol c) (hG0 c)) hA
    _ = A * B * ∑ c, (w c ^ (d + 4))⁻¹ * σ c ^ 2 := by
        rw [mul_assoc]
        congr 1
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ hGc c

/-- **The correction weights of the exact columns**: for every `σ`,
`∑_r m_r^d (∑_c m_c^{-(d+2)} |E_{cr}| σ_c)² ≤ 2·6^d·12^d ∑_c m_c^{-(d+4)} σ_c²`, `E_{cr}` the
coefficient of `Ψ_r` in the exact column `J_c` (`liftExactProfile`): the row sums
`sum_inv_mul_abs_ite_blockLineSum_liftProfile_le`, the column sums
`sum_pow_mul_abs_ite_blockLineSum_liftProfile_le`, and `m_c ≤ m_r` where `E_{cr} ≠ 0`
(`sum_pow_mul_sq_sum_inv_pow_mul_abs_le_of_row_col`). -/
theorem sum_pow_mul_sq_sum_inv_pow_mul_abs_ite_blockLineSum_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (σ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ) :
    ∑ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
        ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι *
          (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            (|if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
              (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
                blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0| * σ c)) ^ 2 ≤
      2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι *
        ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * σ c ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  refine sum_pow_mul_sq_sum_inv_pow_mul_abs_le_of_row_col (Fintype.card ι)
    (fun c ↦ (L : ℝ) ^ (c.1.1.1 : ℕ)) (fun c ↦ by positivity)
    (fun c r ↦ if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
      (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0)
    (by positivity) (fun r ↦ sum_inv_mul_abs_ite_blockLineSum_liftProfile_le hgeom r)
    (fun c ↦ sum_pow_mul_abs_ite_blockLineSum_liftProfile_le hgeom c) (fun c r h ↦ ?_) σ
  by_cases hcr : (c.1.1.1 : ℕ) + 1 = r.1.1.1
  · exact pow_le_pow_right₀ hL1 (by omega)
  · exact (h (ite_eq_right hcr)).elim

/-- **The flat gradient sum of the exact columns**: for `s ≥ 0` and `2 L^k ≤ n`,
`∑_{x, μ, ν} (∑_c m_c^{-(d+2)} |J_c(x + e_μ, ν) - J_c(x, ν)| s_c)² ≤
8 e_♭ (1 + 2·6^d·12^d) ∑_c m_c^{-(d+4)} s_c²`, `e_♭ = d (2 · 73² · 16^{d-1} + 1152 · 16^{d-2})`:
`J_c = Ψ_c - ∑_r E_{cr} Ψ_r` (`liftExactProfile`), so the inner sum is at most the flat sums of
the columns `Ψ` at `s` and at `s'_r = m_r^{d+2} ∑_c m_c^{-(d+2)} |E_{cr}| s_c`
(`sum_sq_sum_inv_pow_mul_abs_liftProfile_add_single_sub_le`), and
`∑_r m_r^{-(d+4)} s'_r² ≤ 2·6^d·12^d ∑_c m_c^{-(d+4)} s_c²`
(`sum_pow_mul_sq_sum_inv_pow_mul_abs_ite_blockLineSum_le`). -/
theorem sum_sq_sum_inv_pow_mul_abs_liftExactProfile_add_single_sub_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (h2n : 2 * L ^ k ≤ n)
    (s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ) (hs : ∀ c, 0 ≤ s c) :
    ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
          (|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| * s c)) ^ 2 ≤
      8 * (Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
        (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) *
        ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 := by
  have hsq : ∀ a b c : ℝ, 0 ≤ a → a ≤ b + c → a ^ 2 ≤ 2 * b ^ 2 + 2 * c ^ 2 :=
    fun a b c ha h ↦ by nlinarith [sq_nonneg (b - c)]
  have hL : 0 < L := hgeom.one_le
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = Fintype.card ι *
      (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2)) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by
    rw [he]
    positivity
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι := ⟨_, rfl⟩
  rw [← he, ← hK]
  obtain ⟨E, hE⟩ : ∃ E : LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ, ∀ c r, E c r =
        if (c.1.1.1 : ℕ) + 1 = r.1.1.1 then
          (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 else 0 :=
    ⟨_, fun _ _ ↦ rfl⟩
  obtain ⟨W, hW⟩ : ∃ W : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ,
      ∀ c, W c = (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ := ⟨_, fun _ ↦ rfl⟩
  have hW0 : ∀ c, 0 ≤ W c := fun c ↦ by
    rw [hW]
    positivity
  obtain ⟨D, hD⟩ : ∃ D : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → ι → ι → ℝ,
      ∀ c x μ ν, D c x μ ν =
        |liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x| :=
    ⟨_, fun _ _ _ _ ↦ rfl⟩
  obtain ⟨s', hs'⟩ : ∃ s' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ, ∀ r, s' r =
      ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) * ∑ c, W c * (|E c r| * s c) :=
    ⟨_, fun _ ↦ rfl⟩
  -- the three bounds, in the local names
  have hB1 := sum_sq_sum_inv_pow_mul_abs_liftProfile_add_single_sub_le hgeom h2n s
  have hB2 := sum_sq_sum_inv_pow_mul_abs_liftProfile_add_single_sub_le hgeom h2n s'
  have hE5 := sum_pow_mul_sq_sum_inv_pow_mul_abs_ite_blockLineSum_le hgeom s
  rw [← he] at hB1 hB2
  rw [← hK] at hE5
  simp only [← hW, ← hD] at hB1 hB2
  simp only [← hE] at hE5
  simp only [← hW] at hE5
  simp only [← hW]
  -- the difference of an exact column
  have hdJ : ∀ c x μ ν, |liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| ≤
      D c x μ ν + ∑ r, |E c r| * D r x μ ν := by
    intro c x μ ν
    have h : liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x =
        (liftProfile L k Ω c ν (x + Pi.single μ 1) - liftProfile L k Ω c ν x) -
          ∑ r, E c r * (liftProfile L k Ω r ν (x + Pi.single μ 1) - liftProfile L k Ω r ν x) := by
      simp only [liftExactProfile, ← hE, mul_sub, sum_sub_distrib]
      ring
    rw [h, hD]
    refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans_eq ?_))
    exact sum_congr rfl fun r _ ↦ by rw [abs_mul, hD]
  -- pointwise: the flat sums of the columns at `s` and at `s'`
  have hpt : ∀ x μ ν, ∑ c, W c *
      (|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| * s c) ≤
        ∑ c, W c * (D c x μ ν * s c) + ∑ r, W r * (D r x μ ν * s' r) := by
    intro x μ ν
    have h2 : ∀ r, W r * (D r x μ ν * s' r) = ∑ c, W c * (|E c r| * s c) * D r x μ ν := by
      intro r
      have hm : ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) ≠ 0 := by positivity
      rw [hs', hW, ← sum_mul]
      calc (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ * (D r x μ ν *
            (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) * ∑ c, W c * (|E c r| * s c)))
          = (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
              ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
                (∑ c, W c * (|E c r| * s c)) * D r x μ ν := by ring
        _ = (∑ c, W c * (|E c r| * s c)) * D r x μ ν := by rw [inv_mul_cancel₀ hm, one_mul]
    calc ∑ c, W c * (|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| * s c)
        ≤ ∑ c, W c * ((D c x μ ν + ∑ r, |E c r| * D r x μ ν) * s c) :=
          sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hdJ c x μ ν) (hs c)) (hW0 c)
      _ = ∑ c, W c * (D c x μ ν * s c) +
            ∑ c, ∑ r, W c * (|E c r| * s c) * D r x μ ν := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun c _ ↦ ?_
          rw [add_mul, mul_add, sum_mul, mul_sum]
          congr 1
          refine sum_congr rfl fun r _ ↦ ?_
          ring
      _ = ∑ c, W c * (D c x μ ν * s c) + ∑ r, W r * (D r x μ ν * s' r) := by
          rw [sum_comm]
          congr 1
          exact sum_congr rfl fun r _ ↦ (h2 r).symm
  -- the second weight
  have hs'2 : ∑ r, (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s' r ^ 2 =
      ∑ r, ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * (∑ c, W c * (|E c r| * s c)) ^ 2 := by
    refine sum_congr rfl fun r _ ↦ ?_
    have hm : (L : ℝ) ^ (r.1.1.1 : ℕ) ≠ 0 := by positivity
    rw [hs']
    field_simp
    ring
  calc ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, (∑ c, W c *
        (|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| * s c)) ^ 2
      ≤ ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, (2 * (∑ c, W c * (D c x μ ν * s c)) ^ 2 +
          2 * (∑ r, W r * (D r x μ ν * s' r)) ^ 2) :=
        sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦
          hsq _ _ _ (sum_nonneg fun c _ ↦ mul_nonneg (hW0 c)
            (mul_nonneg (abs_nonneg _) (hs c))) (hpt x μ ν)
    _ = 2 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, (∑ c, W c * (D c x μ ν * s c)) ^ 2 +
          2 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, (∑ r, W r * (D r x μ ν * s' r)) ^ 2 := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 2 * (4 * e * ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2) +
          2 * (4 * e * ∑ r, (((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s' r ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hB1 (by norm_num))
          (mul_le_mul_of_nonneg_left hB2 (by norm_num))
    _ ≤ 2 * (4 * e * ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2) +
          2 * (4 * e * (K * ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
            s c ^ 2)) := by
        rw [hs'2]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hE5 (by positivity)) (by norm_num))
    _ = 8 * e * (1 + K) *
          ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 := by ring

/-- **The covariant gradient energy of the framed exact lift**: if the links of `U^{g_c}` at the
base sites of `J_c` are within `η_c` of `1` (`m_c η_c ≤ η₀`) and `2 L^k ≤ n`, then
`∑_{x, μ, ν} ‖U(x, μ) (J z)(x + e_μ, ν) - (J z)(x, ν)‖² ≤ 2 (C_♭ + C_η) ∑_q m_q^{-(d+4)} ‖z_q‖²`,
`C_♭ = 8 e_♭ (1 + 2·6^d·12^d)`, `e_♭ = d (2 · 73² · 16^{d-1} + 1152 · 16^{d-2})`,
`C_η = d η₀² K_J 12^d (1 + 12^d)`, `K_J = 2·6^d (1 + 2·6^d)`: column by column
(`norm_transport_framedLiftMatrix_mulVec_sub_le`), the flat sum
(`sum_sq_sum_inv_pow_mul_abs_liftExactProfile_add_single_sub_le`) and the error sum
(`sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le`). -/
theorem sum_norm_transport_framedLiftMatrix_mulVec_sub_sq_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (h2n : 2 * L ^ k ≤ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} {η₀ : ℝ}
    (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (hclose : ∀ c x μ ν, liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η c)
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField (framedLiftMatrix g *ᵥ z) (x + Pi.single μ 1, ν)) -
          euclideanField (framedLiftMatrix g *ᵥ z) (x, ν)‖ ^ 2 ≤
      2 * (8 * (Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
            (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
          Fintype.card ι * η₀ ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
            (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι))) *
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hsq : ∀ p q r : ℝ, 0 ≤ p → p ≤ q + r → p ^ 2 ≤ 2 * q ^ 2 + 2 * r ^ 2 :=
    fun p q r hp h ↦ by nlinarith [sq_nonneg (q - r)]
  obtain ⟨C₅, hC₅⟩ : ∃ C : ℝ, C = 8 * (Fintype.card ι *
      (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
        (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) := ⟨_, rfl⟩
  obtain ⟨C₄, hC₄⟩ : ∃ C : ℝ, C = Fintype.card ι * η₀ ^ 2 *
      (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
        (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) := ⟨_, rfl⟩
  rw [← hC₅, ← hC₄]
  obtain ⟨A, hA⟩ : ∃ A : ((ι → ZMod n) × ι) × κ → ℂ, A = framedLiftMatrix g *ᵥ z := ⟨_, rfl⟩
  rw [← hA]
  obtain ⟨s, hs⟩ : ∃ s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ,
      ∀ c, s c = ‖(WithLp.toLp 2 fun i ↦ z (c, i) : 𝔼)‖ := ⟨_, fun _ ↦ rfl⟩
  have hs0 : ∀ c, 0 ≤ s c := fun c ↦ by
    rw [hs]
    exact norm_nonneg _
  -- the weighted norm of `z` by columns
  have hz : ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 =
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hs, EuclideanSpace.norm_sq_eq, mul_sum]
  -- the covariant gradient energy
  have hF := sum_sq_sum_inv_pow_mul_abs_liftExactProfile_add_single_sub_le hgeom h2n s hs0
  have hR := sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le hgeom
    (fun c x μ ↦ ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖) η hη₀
    (fun _ _ _ ↦ norm_nonneg _) hclose s hs0
  rw [← hC₅] at hF
  rw [← hC₄] at hR
  rw [hz] at hF hR
  calc ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
        ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
          euclideanField A (x, ν)‖ ^ 2
      ≤ ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
          (2 * (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            (|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| * s c)) ^ 2 +
          2 * (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            (|liftExactProfile c ν x| *
              ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ *
                s c)) ^ 2) := by
        refine sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦ sum_le_sum fun ν _ ↦ ?_
        refine hsq _ _ _ (norm_nonneg _) ?_
        rw [hA]
        refine (norm_transport_framedLiftMatrix_mulVec_sub_le g U z x μ ν).trans_eq ?_
        rw [← sum_add_distrib]
        refine sum_congr rfl fun c _ ↦ ?_
        rw [hs]
        ring
    _ = 2 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
          (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            (|liftExactProfile c ν (x + Pi.single μ 1) - liftExactProfile c ν x| * s c)) ^ 2 +
        2 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι,
          (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
            (|liftExactProfile c ν x| *
              ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ *
                s c)) ^ 2 := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ 2 * (C₅ * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2) +
        2 * (C₄ * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hF (by norm_num))
          (mul_le_mul_of_nonneg_left hR (by norm_num))
    _ = 2 * (C₅ + C₄) *
          ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by ring

/-- **The energy of the framed exact lift** (hE of the approximate right inverse): if the links
of `U^{g_c}` at the base sites of `J_c` are within `η_c` of `1` (`m_c η_c ≤ η₀`) and
`2 L^k ≤ n`, then for every `z`, `Re ⟨J z, T J z⟩` (`T` the operator of the `1`-forms of the torus,
any averaging `Q'`, any line sums `Q`, any `a`) is at most
`(2 + d) · 2 (C_♭ + C_η) ∑_q m_q^{-(d+4)} ‖z_q‖² + ∑_r W_r ‖(Q J z)_r‖²`,
`C_♭ = 8 e_♭ (1 + 2·6^d·12^d)`, `e_♭ = d (2 · 73² · 16^{d-1} + 1152 · 16^{d-2})`,
`C_η = d η₀² K_J 12^d (1 + 12^d)`, `K_J = 2·6^d (1 + 2·6^d)`: the energy is at most its three parts
(`re_star_dotProduct_multiscaleOneFormOperator_univ_le`), the curl and divergence energies are at
most `(2 + d)` times the covariant gradient energy
(`sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul`,
`sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul`), which is bounded by
(`sum_norm_transport_framedLiftMatrix_mulVec_sub_sq_le`). -/
theorem re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω) (h2n : 2 * L ^ k ≤ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (a : ℝ) {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} {η₀ : ℝ}
    (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (hclose : ∀ c x μ ν, liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η c)
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    RCLike.re (star (fun i : BondOn (univ : Finset (ι → ZMod n)) κ ↦
        (framedLiftMatrix g *ᵥ z) i.1) ⬝ᵥ (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ
          fun i ↦ (framedLiftMatrix g *ᵥ z) i.1)) ≤
      (2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
            (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
          Fintype.card ι * η₀ ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
            (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) *
          ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ (framedLiftMatrix g *ᵥ z)) r‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ((ι → ZMod n) × ι) × κ → ℂ, A = framedLiftMatrix g *ᵥ z := ⟨_, rfl⟩
  have hGle := sum_norm_transport_framedLiftMatrix_mulVec_sub_sq_le hgeom h2n U g hη₀ hclose z
  rw [← hA] at hGle ⊢
  obtain ⟨F, hF⟩ : ∃ F : (ι → ZMod n) → ι → ι → ℝ, ∀ x μ ν, F x μ ν =
      ‖(U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x + Pi.single μ 1, ν)) -
        euclideanField A (x, ν)‖ ^ 2 := ⟨_, fun _ _ _ ↦ rfl⟩
  have hC := sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul U A
  have hD := sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul U A
  simp only [← hF] at hC hD hGle
  -- the divergence part reads the diagonal of the gradient
  have hdiag : ∑ x : ι → ZMod n, ∑ μ : ι, F x μ μ ≤ ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν :=
    sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦
      single_le_sum (fun ν _ ↦ by rw [hF]; positivity) (mem_univ μ)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  refine (re_star_dotProduct_multiscaleOneFormOperator_univ_le U Q' Q a A).trans ?_
  refine add_le_add ?_ le_rfl
  calc 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ A) x‖ ^ 2
      ≤ 1 / 2 * (4 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν) +
          Fintype.card ι * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν :=
        add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num))
          (hD.trans (mul_le_mul_of_nonneg_left hdiag hd0))
    _ = (2 + Fintype.card ι) * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hGle (by positivity)).trans_eq (by ring)

/-- **The exact right inverse of the line sums at a background, with its energy** (reduction of
the right inverse of the rows `Q` to their comparison with the covariant line sums `Q(U)` on the
range of the framed exact lift `J`): for gauges `g_c` and boxes as in
`sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le` (`m_c η_c ≤ η₀`), the
links of `U^{g_c}` at the base sites of `J_c` within `η_c` of `1` (`hclose`), `2 L^k ≤ n`, a matrix
`W` with `W Wᴴ = 1` preserving the weighted norm `∑ m^{-(d+4)} ‖y‖²` and the explicit premise
`∑ m^{-(d+4)} ‖((Q - W Q(U)) J z)‖² ≤ δ₂² ∑ m^{-(d+4)} ‖z‖²` (`hQ`, read on the `1`-form coordinates
of the torus), with `δ₁ = √(δ₁²)` the constant of the approximate right inverse, `a, δ₂ ≥ 0` and
`δ₁ + δ₂ < 1`, the rows `Q` have a right inverse `T` with
`Re ⟨T y, 𝒯 T y⟩ ≤ (C_E + a (1 + δ₁ + δ₂)²) (1 - δ₁ - δ₂)⁻² ∑ m^{-(d+4)} ‖y‖²`, `𝒯` the operator of
the `1`-forms with the line sums `Q` (`multiscaleOneFormOperator`, any averaging `Q'`) and
`C_E = (2 + d) · 2 (C_♭ + C_η)` the constant of
`re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le`:
`Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model`, with `hJ` from
`sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le` and the averaging part of
the energy bounded by `Matrix.sum_mul_norm_mul_mulVec_sq_le_of_model`. -/
theorem exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) (h2n : 2 * L ^ k ≤ n) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (R : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℕ) (hRn : ∀ c, R c ≤ n)
    {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} (hη : ∀ c, 0 ≤ η c) {η₀ : ℝ}
    (hη₀0 : 0 ≤ η₀) (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (hV : ∀ c (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b c ν).val < R c) →
      (z μ - b c μ).val + 1 < R c →
      ‖((gaugeLink (g c) U ⟨z, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η c)
    (hbox : ∀ (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (t : ℕ),
      blockCorner L c'.1.1.1 x = c'.1.1.2 → t < L ^ (c'.1.1.1 : ℕ) →
      (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
        ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
          liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
      ∀ ν, (c'.1.1.2 ν - b c ν).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤ R c)
    (hclose : ∀ c x μ ν, liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η c)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ) (hWW : W * Wᴴ = 1)
    (hWω : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * η₀)))
    (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1)
    (hQ : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) -
            W * (levelLineSumMatrix univ o L k Ω U).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
            (framedLiftMatrix g).submatrix Subtype.val id) *ᵥ z) q‖ ^ 2 ≤
        δ₂ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2) :
    ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
        (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
      Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 ∧
        ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * η₀ ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hδ₁0 : 0 ≤ δ₁ := hδ₁ ▸ Real.sqrt_nonneg _
  have hω : ∀ q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
      0 < (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ := fun q ↦ by positivity
  -- the `1`-form coordinates of the torus are all links
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, Or.inl (mem_univ _)⟩, rfl⟩⟩
  have hmul : ∀ X : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (((ι → ZMod n) × ι) × κ) ℂ,
      X.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
        (framedLiftMatrix g).submatrix Subtype.val id = X * framedLiftMatrix g := fun X ↦ by
    rw [← submatrix_mul X (framedLiftMatrix g) id _ id hbij, submatrix_id_id]
  -- the approximate right inverse of the covariant line sums
  have hJ : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((levelLineSumMatrix (κ := κ) univ o L k Ω U).submatrix id
            (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) *
          (framedLiftMatrix g).submatrix Subtype.val id) *ᵥ z - z :
            LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) q‖ ^ 2 ≤
        δ₁ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 :=
    fun z ↦ by
      rw [hmul, hδ₁, Real.sq_sqrt (by positivity)]
      exact sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le ho ho' hgeom hϱ
        hϱ₂ hsep U g b R hRn hη hη₀0 hη₀ hV hbox z
  -- the averaging part of the energy
  have hQJ : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ,
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(Q *ᵥ (framedLiftMatrix g *ᵥ z)) q‖ ^ 2 ≤
        (1 + δ₁ + δ₂) ^ 2 *
          ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 :=
    fun z ↦ by
      have h := Matrix.sum_mul_norm_mul_mulVec_sq_le_of_model
        (ω := fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
          (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) hω hWω hδ₁0 hδ₂ hJ hQ z
      rwa [hmul, ← mulVec_mulVec] at h
  have hE : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      RCLike.re (star ((framedLiftMatrix g).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) id *ᵥ z) ⬝ᵥ
        (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ
          ((framedLiftMatrix g).submatrix Subtype.val id *ᵥ z))) ≤
      ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
            (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
          Fintype.card ι * η₀ ^ 2 *
            (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
            (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
        a * (1 + δ₁ + δ₂) ^ 2) *
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := fun z ↦ by
    have e : (framedLiftMatrix g).submatrix
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) id *ᵥ z =
        fun i ↦ (framedLiftMatrix g *ᵥ z) i.1 := rfl
    have h6 := re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le hgeom h2n
      U g Q' Q a hη₀ hclose z
    have hterm : ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(Q *ᵥ (framedLiftMatrix g *ᵥ z)) r‖ ^ 2 =
        a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖(Q *ᵥ (framedLiftMatrix g *ᵥ z)) q‖ ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [levelBondWeight, div_eq_mul_inv, mul_assoc]
    rw [hterm] at h6
    rw [e]
    refine h6.trans (le_of_le_of_eq
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hQJ z) ha)) ?_)
    ring
  exact Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model
    (ω := fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹)
    (M := multiscaleOneFormOperator univ L k Ω U Q' Q a) hω hWW hWω hδ₁0 hδ₂ hδ hJ hQ
    (by positivity) hE

/-- **The exact right inverse of the line sums at a background with small plaquettes** (reduction
of the right inverse of the rows `Q` to their comparison with `W Q(U)` on the range of the framed
exact lift, at every choice of gauges): on a geometry separated at `ϱ`, at a gauge field with
`‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` (`κ₀ ≥ 0`), if `12 L^{k+1} + 2 ≤ n`, `W Wᴴ = 1` preserves the weighted
norm `∑ m^{-(d+4)} ‖y‖²`, `∑ m^{-(d+4)} ‖((Q - W Q(U)) J_g z)‖² ≤ δ₂² ∑ m^{-(d+4)} ‖z‖²` for the
framed exact lift `J_g` of EVERY choice of gauges `g` (`hQ`, the explicit premise `δ₂`),
`a, δ₂ ≥ 0`, `δ₁ = √(δ₁²)` is the constant of
`exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le` at `η₀ = 14 d L³ κ₀` and `δ₁ + δ₂ < 1`,
then the rows `Q` have a right inverse `T` with
`Re ⟨T y, 𝒯 T y⟩ ≤ (C_E + a (1 + δ₁ + δ₂)²) (1 - δ₁ - δ₂)⁻² ∑ m^{-(d+4)} ‖y‖²`, `𝒯` the operator of
the `1`-forms with the line sums `Q` (`multiscaleOneFormOperator`) and `C_E` the constant of
`re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le` at `η₀ = 14 d L³ κ₀`.
The gauges are the axial gauges of the boxes of the exact columns at their explicit corners
(`box_of_layer_of_reads_liftProfile_ne_zero`, `exists_gaugeTransform_norm_sub_one_le_of_box`); the
support conjunct of the box gives the closeness at the base sites of `J_c`
(`liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero`), and
`exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le` applies. -/
theorem exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hn : 12 * L ^ (k + 1) + 2 ≤ n)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ) (hWW : W * Wᴴ = 1)
    (hWω : ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))))
    (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1)
    (hQ : ∀ (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
        unitary (𝔼 →L[ℂ] 𝔼)) (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ),
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) -
            W * (levelLineSumMatrix univ o L k Ω U).submatrix id
              (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
            (framedLiftMatrix g).submatrix Subtype.val id) *ᵥ z) q‖ ^ 2 ≤
        δ₂ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2) :
    ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
        (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
      Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 ∧
        ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  have hRn : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n := fun c ↦ by
    have hck : (c.1.1.1 : ℕ) + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 c.1.1.1.2)
    have := Nat.pow_le_pow_right hL hck
    omega
  have h2n : 2 * L ^ k ≤ n := by
    have := Nat.pow_le_pow_right hL (Nat.le_add_right k 1)
    omega
  -- a site of the layer of the bond in its blocks, and the box at the explicit corner
  choose w hw hwl using fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    (show ∃ w : ι → ZMod n, (w = c.1.1.2 ∨
        w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) ∧
        layer k Ω w = c.1.1.1 from by
      obtain ⟨-, -, -, hlayc, -⟩ := c.2
      rcases hlayc with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩)
  have hb := fun c ↦
    box_of_layer_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c (hRn c) (hw c) (hwl c)
  choose g hg using fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    exists_gaugeTransform_norm_sub_one_le_of_box hgeom ho ho' hκ₀ hU (hRn c)
      (fun ν ↦ w c ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n)) (hb c).1
  have hη : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 ≤ (Fintype.card ι : ℝ) * ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
        ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) := fun c ↦ by positivity
  have hη₀ : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (L : ℝ) ^ (c.1.1.1 : ℕ) * ((Fintype.card ι : ℝ) *
        ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)) ≤
        14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀ := fun c ↦ by
    have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := one_le_pow₀ hL1
    have hm0 : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    have hcast : ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) =
        12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2 := by
      push_cast
      rw [pow_succ]
    have hkey : (L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) ≤
        14 * L * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL1) hm0.le) hm0.le,
        mul_nonneg hm0.le (sub_nonneg.2 hm1)]
    have hfrac : (L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤ 14 * L := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hkey
    rw [hcast]
    calc (L : ℝ) ^ (c.1.1.1 : ℕ) * ((Fintype.card ι : ℝ) *
          (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
            ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2))
        = (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * κ₀ *
          ((L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * κ₀ * (14 * L) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀ := by ring
  -- the closeness at the base sites of the exact columns, from the support conjunct
  have hclose : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (μ ν : ι),
      liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        (Fintype.card ι : ℝ) * ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) := fun c x μ ν hx ↦ by
    have hs := (hb c).2.2 ν x (liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero c hx)
    exact hg c x μ (fun ν' ↦ (Nat.lt_add_of_pos_right (by norm_num)).trans_le (hs ν'))
      ((Nat.add_lt_add_left (by norm_num) _).trans_le (hs μ))
  exact exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le ho ho' hgeom h2n
    hϱ hϱ₂ hsep U g (fun c ν ↦ w c ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n))
    (fun c ↦ 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2) hRn hη (by positivity) hη₀ (fun c ↦ hg c)
    (fun c c' ↦ (hb c).2.1 c') hclose Q' Q ha W hWW hWω hδ₁ hδ₂ hδ (hQ g)

/-- **Witness of the hypotheses of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette`, jointly**: on the torus of
side `n = 13 L^{k+1}` (`L ≥ 2`) with the constant domains `Ω j = univ`, at the `ϱ` of
`exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le_const_univ`, the trivial gauge field,
`κ₀ = 0`, the rows `Q = Q(1)` (the covariant line sums themselves), `W = 1`, `δ₁ = √0` and
`δ₂ = 0`, all the hypotheses hold together, for every averaging `Q'` and every `a ≥ 0`.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion beyond the
existence of the right inverse with some constant. The separations, the plaquette bound, the
comparison `hQ` and `δ₁ + δ₂ < 1` hold here trivially (`κ₀ = 0`, `Q = Q(U)`, `W = 1`); at a
curved background with rows other than `Q(U)` they are regime-dependent (large `ϱ`, small `κ₀`,
the row comparison with a small constant). -/
theorem exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_const_univ {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} (hL : 2 ≤ L) (hn : n = 13 * L ^ (k + 1))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
        (LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ) ℂ,
      (levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 ∧
        ∃ C : ℝ, ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
                (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q'
                (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) a *ᵥ (T *ᵥ y))) ≤
            C * ∑ q : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ,
              (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ n := ⟨13 * L, by rw [hn, pow_succ]; ring⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn
    (2 * Fintype.card ι * ((L : ℝ) + 2) + 3 + 4 * Fintype.card ι * L +
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L)
  have h1 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have h2 : 0 ≤ 2 * ((Fintype.card ι : ℝ) * (6 * (L : ℝ) + 1)) * L := by positivity
  have h3 : 0 ≤ 2 * (Fintype.card ι : ℝ) * ((L : ℝ) + 2) := by positivity
  have hpow : 2 ≤ L ^ (k + 1) := hL.trans (le_self_pow hL1 (Nat.succ_ne_zero k))
  exact (exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette ho ho' hgeom
    (by linarith) (by linarith) (by linarith) hsep 1 le_rfl
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (by omega) Q'
    (levelLineSumMatrix univ o L k (fun _ ↦ univ) 1) ha 1 (by simp) (fun y ↦ by rw [one_mulVec])
    rfl le_rfl (by simp) (fun g z ↦ by simp)).imp fun T hT ↦ ⟨hT.1, _, hT.2⟩

/-- **The framed exact lift at a link**: `‖(J z)(x, ν)‖ ≤ ∑_c m_c^{-(d+2)} |J_c(x, ν)| ‖z_c‖`, `z_c`
the colour vector of `z` at `c`: `J z` is the sum of the framed columns
(`framedLiftMatrix_mulVec_of_support`), and the gauge `g_c(x)⁻¹` and the colour frame `g_c(y_c)` of
a column are unitary. -/
theorem norm_euclideanField_framedLiftMatrix_mulVec_le {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) (x : ι → ZMod n) (ν : ι) :
    ‖euclideanField (framedLiftMatrix g *ᵥ z) (x, ν)‖ ≤
      ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftExactProfile c ν x| * ‖(WithLp.toLp 2 fun i ↦ z (c, i) : 𝔼)‖) := by
  obtain ⟨zc, hzc⟩ : ∃ zc : LevelBond (univ : Finset (ι → ZMod n)) L k Ω →
      LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∀ c q, zc c q = if q.1 = c then z q else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hz : z = ∑ c, zc c := by
    funext q
    rw [Finset.sum_apply]
    simp only [hzc]
    exact (Finset.sum_ite_eq_of_mem univ q.1 (fun _ ↦ z q) (mem_univ _)).symm
  have hJ : framedLiftMatrix g *ᵥ z = ∑ c, framedLiftMatrix g *ᵥ zc c := by
    rw [← mulVec_sum]
    exact congrArg (framedLiftMatrix g *ᵥ ·) hz
  have hcol : ∀ c, framedLiftMatrix g *ᵥ zc c =
      (Complex.ofReal (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2)))⁻¹ •
        gaugeField (fun p : (ι → ZMod n) × ι ↦ (g c p.1)⁻¹)
          (fun p ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) *
            ((g c c.1.1.2 : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ z (c, i))) p.2) := by
    intro c
    have h := framedLiftMatrix_mulVec_of_support g c (f := zc c) fun j hj ↦ by
      by_contra hjc
      rw [hzc, ite_eq_right hjc] at hj
      exact hj rfl
    have hw : (WithLp.toLp 2 fun i ↦ zc c (c, i) : 𝔼) = WithLp.toLp 2 fun i ↦ z (c, i) := by
      congr 1
      funext i
      rw [hzc]
      exact ite_eq_left rfl
    rw [hw] at h
    exact h
  have hsm : ∀ (a : ℂ) (F : ((ι → ZMod n) × ι) × κ → ℂ) (y : (ι → ZMod n) × ι),
      euclideanField (a • F) y = a • euclideanField F y := fun a F y ↦ by
    ext i
    simp [euclideanField]
  have hX : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (w : 𝔼),
      euclideanField (fun p : ((ι → ZMod n) × ι) × κ ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) * w p.2)
        (x, ν) = (liftExactProfile c ν x : ℂ) • w := fun c w ↦ by
    ext i
    simp [euclideanField]
  rw [hJ, euclideanField_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun c _ ↦ ?_)
  rw [hcol c, hsm, norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), euclideanField_gaugeField, Unitary.norm_map, hX, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, Unitary.norm_map]

/-- **The weighted `ℓ²` norm of the framed exact lift** (the constant `M_J`): if
`lev c ≤ layer(x) + 1` wherever `J_c(x, ν) ≠ 0` (`le_layer_add_one_of_liftExactProfile_ne_zero`),
then for every choice of gauges
`∑_{x, ν} ‖(J z)(x, ν)‖² / ℓ(x)² ≤ L² K_J 12^d (1 + 12^d) ∑_q m_q^{-(d+4)} ‖z_q‖²`,
`K_J = 2·6^d (1 + 2·6^d)`, `ℓ(x) = L^{layer(x)}`: pointwise
`‖(J z)(x, ν)‖ ≤ ∑_c m_c^{-(d+2)} |J_c(x, ν)| ‖z_c‖`
(`norm_euclideanField_framedLiftMatrix_mulVec_le`), `ℓ(x)⁻¹ ≤ L m_c⁻¹` on the support of `J_c`,
and the error sum `sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le` at `V = ℓ⁻¹`,
`η_c = L m_c⁻¹`, `η₀ = L`, whose `d` directions `μ` give the same term. -/
theorem sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le {k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    (hsupp : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (ν : ι) (x : ι → ZMod n),
      liftExactProfile c ν x ≠ 0 → (c.1.1.1 : ℕ) ≤ layer k Ω x + 1)
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼))
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    ∑ x : ι → ZMod n, ∑ ν : ι,
        ‖euclideanField (framedLiftMatrix g *ᵥ z) (x, ν)‖ ^ 2 / layerScale L k Ω x ^ 2 ≤
      (L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
        (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hℓ : ∀ x : ι → ZMod n, 0 < layerScale L k Ω x := fun x ↦ by
    unfold layerScale
    positivity
  obtain ⟨s, hs⟩ : ∃ s : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ,
      ∀ c, s c = ‖(WithLp.toLp 2 fun i ↦ z (c, i) : 𝔼)‖ := ⟨_, fun _ ↦ rfl⟩
  have hs0 : ∀ c, 0 ≤ s c := fun c ↦ by
    rw [hs]
    exact norm_nonneg _
  have hz : ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 =
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun c _ ↦ ?_
    rw [hs, EuclideanSpace.norm_sq_eq, mul_sum]
  obtain ⟨G, hG⟩ : ∃ G : (ι → ZMod n) → ι → ℝ, ∀ x ν, G x ν =
      ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftExactProfile c ν x| * (layerScale L k Ω x)⁻¹ * s c) := ⟨_, fun _ _ ↦ rfl⟩
  -- the pointwise bound
  have hpt : ∀ x ν, ‖euclideanField (framedLiftMatrix g *ᵥ z) (x, ν)‖ ^ 2 /
      layerScale L k Ω x ^ 2 ≤ G x ν ^ 2 := fun x ν ↦ by
    have h3 := norm_euclideanField_framedLiftMatrix_mulVec_le g z x ν
    simp only [← hs] at h3
    have hGx : G x ν ^ 2 = (∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2))⁻¹ *
        (|liftExactProfile c ν x| * s c)) ^ 2 / layerScale L k Ω x ^ 2 := by
      rw [hG, div_eq_mul_inv, ← inv_pow, ← mul_pow, sum_mul]
      congr 1
      refine sum_congr rfl fun c _ ↦ ?_
      ring
    rw [hGx]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) (by positivity)
  -- `ℓ⁻¹ ≤ L m_c⁻¹` on the support
  have hVle : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (_ : ι) (ν : ι),
      liftExactProfile c ν x ≠ 0 →
        (layerScale L k Ω x)⁻¹ ≤ (L : ℝ) / (L : ℝ) ^ (c.1.1.1 : ℕ) := fun c x _ ν hx ↦ by
    have hm : (L : ℝ) ^ (c.1.1.1 : ℕ) ≤ layerScale L k Ω x * L := by
      rw [layerScale, ← pow_succ]
      exact pow_le_pow_right₀ hL1 (hsupp c ν x hx)
    rw [le_div_iff₀ (by positivity), inv_mul_le_iff₀ (hℓ x)]
    exact hm
  -- the error sum at `V = ℓ⁻¹`, every direction `μ` giving the same term
  have h4 := sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le hgeom
    (fun (_ : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (_ : ι) ↦
      (layerScale L k Ω x)⁻¹)
    (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦ (L : ℝ) / (L : ℝ) ^ (c.1.1.1 : ℕ))
    (η₀ := L) (fun c ↦ (mul_div_cancel₀ (L : ℝ) (pow_ne_zero _ hL0.ne')).le)
    (fun _ x _ ↦ (inv_pos.2 (hℓ x)).le) hVle s hs0
  have hL4 : ∑ x : ι → ZMod n, ∑ _μ : ι, ∑ ν : ι, G x ν ^ 2 ≤
      Fintype.card ι * (L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
        (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
        ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 := by
    refine le_of_eq_of_le ?_ h4
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ ?_
    rw [hG]
  simp only [sum_const, card_univ, nsmul_eq_mul] at hL4
  rw [← mul_sum] at hL4
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with hd | hd
  · -- no direction: the left side is an empty sum
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hd
    refine le_of_eq_of_le (sum_eq_zero fun x _ ↦ Fintype.sum_empty _) ?_
    positivity
  · have hdR : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 hd
    have key : ∑ x : ι → ZMod n, ∑ ν : ι, G x ν ^ 2 ≤
        (L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          ∑ c, (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * s c ^ 2 :=
      le_of_mul_le_mul_left (hL4.trans_eq (by ring)) hdR
    rw [← hz]
    exact (sum_le_sum fun x _ ↦ sum_le_sum fun ν _ ↦ hpt x ν).trans key

/-- **The bonds of the levels with corner near a site, weighted by `m_c⁻²`**: on a geometry
separated at `ϱ > 1`, for `R` with `2 (R + 1) L ≤ ϱ` and a rate `σ > 0` with the counting condition
`2 d log L ≤ (σ / 2)(ϱ - 1)`, the bonds `c` of the levels whose corner `y_c` lies within graph
distance `R m_c` of a site `x` have `∑_c m_c⁻² ≤ 2 d κ_σ e^{σ (R + 1) L} L² ℓ(x)⁻²`,
`m_c = L^{lev c}`, `ℓ(x) = L^{layer(x)}`, `κ_σ = layerSumConst d L σ`: the anchor `a_c` of such a
bond (its end of layer `lev c`) is within `ℓ¹` distance `(R + 1) m_c` of `x`, so
`layer(x) ≤ lev c + 1` and the layer distance of `x` and `a_c` is at most `(R + 1) L`
(`local_layers_radius`), and the anchors are counted by `sum_exp_neg_layerDist_anchor_le`. -/
theorem sum_inv_sq_filter_dist_corner_le {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (R : ℕ) (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) (x : ι → ZMod n) :
    ∑ c ∈ univ.filter (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
        ((𝕋 : SimpleGraph (ι → ZMod n)).dist x c.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤
      2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * ((L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hL0 : (0 : ℝ) < L := by positivity
  have hℓ0 : 0 < layerScale L k Ω x := by
    unfold layerScale
    positivity
  obtain ⟨r, hr⟩ : ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n, ∀ c,
      r c = if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
        else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) :=
    ⟨_, fun _ ↦ rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = Real.exp (σ * (((R : ℝ) + 1) * L)) *
      ((L : ℝ) ^ 2 / layerScale L k Ω x ^ 2) := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hA]
    positivity
  -- the weight of a bond with corner near `x`
  have hterm : ∀ c ∈ univ.filter (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      ((𝕋 : SimpleGraph (ι → ZMod n)).dist x c.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
      (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤
        A * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c))) := by
    intro c hc
    have hc' := (mem_filter.1 hc).2
    have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.lt_succ_iff.1 c.1.1.1.2
    have hlay : layer k Ω (r c) = c.1.1.1 := by
      rw [hr]
      exact (layer_anchor_of_isLevelBond hgeom hjk c.2).1
    have hry : torusDist (r c) c.1.1.2 ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := by
      rw [hr]
      split_ifs
      · rw [torusDist_self]
        positivity
      · have h := Abelian.torusDist_add_nsmul_single_le c.1.1.2 (L ^ (c.1.1.1 : ℕ)) c.1.2
        exact_mod_cast h
    have hyx : torusDist c.1.1.2 x ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) := by
      rw [torusDist_eq_dist, SimpleGraph.dist_comm]
      exact hc'
    have hrx : torusDist (r c) x ≤ ((R : ℝ) + 1) * (L : ℝ) ^ layer k Ω (r c) := by
      rw [hlay]
      linarith [torusDist_triangle (r c) c.1.1.2 x]
    obtain ⟨-, hlx, hD⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep
      (by positivity) hR hrx
    have hℓ : layerScale L k Ω x ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) * L := by
      rw [layerScale, ← pow_succ]
      exact pow_le_pow_right₀ hL1 (by omega)
    have h1 : (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 := by
      rw [le_div_iff₀ (pow_pos hℓ0 2), inv_mul_le_iff₀ (pow_pos (pow_pos hL0 _) 2), ← mul_pow]
      exact pow_le_pow_left₀ hℓ0.le hℓ 2
    have hD' : layerDist 𝕋 (L : ℝ) k Ω x (r c) ≤ ((R : ℝ) + 1) * L := by
      rw [layerDist_comm hL0.le]
      exact hD
    have h2 : 1 ≤ Real.exp (σ * (((R : ℝ) + 1) * L)) *
        Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c))) := by
      rw [← Real.exp_add]
      have := mul_le_mul_of_nonneg_left hD' hσ.le
      exact Real.one_le_exp (by linarith)
    calc (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤ (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 := h1
      _ ≤ (L : ℝ) ^ 2 / layerScale L k Ω x ^ 2 * (Real.exp (σ * (((R : ℝ) + 1) * L)) *
          Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c)))) :=
          le_mul_of_one_le_right (by positivity) h2
      _ = A * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c))) := by
          rw [hA]
          ring
  have hfib : ∀ z, (univ.filter fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      r c = z).card ≤ 2 * Fintype.card ι := fun z ↦ by
    have he : (univ.filter fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦ r c = z) =
        univ.filter fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
          (if layer k Ω c.1.1.2 = c.1.1.1 then c.1.1.2
            else c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) = z :=
      filter_congr fun c _ ↦ by rw [hr]
    rw [he]
    exact card_filter_anchor_eq_le hgeom z
  have hcorner : ∀ c, layerCorner L k Ω (r c) = r c := fun c ↦ by
    rw [hr]
    exact layerCorner_anchor_of_isLevelBond hgeom (Nat.lt_succ_iff.1 c.1.1.1.2) c.2
  calc _ ≤ ∑ c ∈ univ.filter (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
        ((𝕋 : SimpleGraph (ι → ZMod n)).dist x c.1.1.2 : ℝ) ≤ (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
          A * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c))) := sum_le_sum hterm
    _ ≤ ∑ c, A * Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c))) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = A * ∑ c, Real.exp (-(σ * layerDist 𝕋 (L : ℝ) k Ω x (r c))) := (mul_sum _ _ _).symm
    _ ≤ A * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ) :=
        mul_le_mul_of_nonneg_left
          (sum_exp_neg_layerDist_anchor_le hgeom hϱ1 hsep hσ hcond r hcorner hfib x) hA0
    _ = _ := by
        rw [hA]
        ring

omit [DecidableEq κ] in
/-- **The weighted defect of rows close to unitary images of model rows**: if every row `c` of `Q`
satisfies `‖(Q v)_c - V_c (Qm v)_c‖² ≤ q² m_c^{d+2} ∑_{b : dist(b, y_c) ≤ R m_c} ‖v_b‖²` for every
`1`-form `v` (`V_c` unitary, `(·)_c` the colour vector of the row `c`, `y_c` its corner) and `W`
acts on the block of every row `c` as `V_c`, then on a geometry separated at `ϱ > 1` with
`2 (R + 1) L ≤ ϱ`, for a rate `σ > 0` with the counting condition,
`∑_q m_q^{-(d+4)} ‖((Q - W Qm) v)_q‖² ≤ q² N_R L² ∑_p ℓ(p)⁻² ‖v_p‖²`,
`N_R = 2 d κ_σ e^{σ (R + 1) L}`: the weight is `m_c^{-(d+4)} m_c^{d+2} = m_c⁻²`, the sums over the
rows and the links are exchanged, and `sum_inv_sq_filter_dist_corner_le` bounds the rows read at
every link. -/
theorem sum_mul_norm_sub_mul_mulVec_sq_le_of_rows {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ} (hϱ1 : 1 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (R : ℕ) (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1))
    (Q Qm : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (q₂ : ℝ) (V : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → unitary (𝔼 →L[ℂ] 𝔼))
    (hV : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
      (v : ((ι → ZMod n) × ι) × κ → ℂ),
      ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : 𝔼) -
          ((V c : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ (Qm *ᵥ v) (c, i))‖ ^ 2 ≤
        q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
            ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    (W : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ)
    (hW : ∀ (y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) c,
      (WithLp.toLp 2 fun i ↦ (W *ᵥ y) (c, i) : 𝔼) =
        ((V c : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ y (c, i)))
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((Q - W * Qm) *ᵥ v) q‖ ^ 2 ≤
      q₂ ^ 2 * (2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2) *
        ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
      Real.exp (σ * (((R : ℝ) + 1) * L)) := ⟨_, rfl⟩
  have hn : ∀ f : κ → ℂ, ∑ i, ‖f i‖ ^ 2 = ‖(WithLp.toLp 2 f : 𝔼)‖ ^ 2 :=
    fun f ↦ (EuclideanSpace.norm_sq_eq _).symm
  -- the defect at a row is the comparison of the row
  have hrow : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      ∑ i, ‖((Q - W * Qm) *ᵥ v) (c, i)‖ ^ 2 =
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : 𝔼) -
          ((V c : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (WithLp.toLp 2 fun i ↦ (Qm *ᵥ v) (c, i))‖ ^ 2 := fun c ↦ by
    have he : (fun i ↦ ((Q - W * Qm) *ᵥ v) (c, i)) =
        (fun i ↦ (Q *ᵥ v) (c, i)) - fun i ↦ (W *ᵥ (Qm *ᵥ v)) (c, i) := by
      funext i
      rw [sub_mulVec, ← mulVec_mulVec]
      rfl
    rw [hn (fun i ↦ ((Q - W * Qm) *ᵥ v) (c, i)), he, WithLp.toLp_sub, hW (Qm *ᵥ v) c]
  -- the weight of a row
  have hw : ∀ m S : ℝ, m ≠ 0 → (m ^ (Fintype.card ι + 4))⁻¹ *
      (q₂ ^ 2 * m ^ (Fintype.card ι + 2) * S) = q₂ ^ 2 * ((m ^ 2)⁻¹ * S) := fun m S hm ↦ by
    have h := mul_inv_cancel₀ (pow_ne_zero (Fintype.card ι + 2) hm)
    rw [show m ^ (Fintype.card ι + 4) = m ^ (Fintype.card ι + 2) * m ^ 2 by ring, mul_inv]
    calc (m ^ (Fintype.card ι + 2))⁻¹ * (m ^ 2)⁻¹ * (q₂ ^ 2 * m ^ (Fintype.card ι + 2) * S)
        = q₂ ^ 2 * ((m ^ 2)⁻¹ * S) *
          (m ^ (Fintype.card ι + 2) * (m ^ (Fintype.card ι + 2))⁻¹) := by ring
      _ = q₂ ^ 2 * ((m ^ 2)⁻¹ * S) := by rw [h, mul_one]
  -- the weighted `ℓ²` sum of the links
  have hsum : ∑ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ^ 2 *
      (N * ((L : ℝ) ^ 2 / layerScale L k Ω b.1 ^ 2)) =
      N * (L : ℝ) ^ 2 * ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 := by
    rw [Fintype.sum_prod_type (f := fun p : ((ι → ZMod n) × ι) × κ ↦
      (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2), mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    have he : ‖euclideanField v b‖ ^ 2 = ∑ i, ‖v (b, i)‖ ^ 2 := (hn fun i ↦ v (b, i)).symm
    rw [he, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [div_eq_mul_inv]
    ring
  calc ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((Q - W * Qm) *ᵥ v) q‖ ^ 2
      = ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
            ∑ i, ‖((Q - W * Qm) *ᵥ v) (c, i)‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun c _ ↦ ?_
        dsimp only
        rw [mul_sum]
    _ ≤ ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          q₂ ^ 2 * ((((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2) :=
        sum_le_sum fun c _ ↦ by
          rw [hrow c]
          exact (mul_le_mul_of_nonneg_left (hV c v) (inv_nonneg.2 (by positivity))).trans_eq
            (hw _ _ (pow_ne_zero _ hL0.ne'))
    _ = q₂ ^ 2 * ∑ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
          (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2 :=
        (mul_sum _ _ _).symm
    _ = q₂ ^ 2 * ∑ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ^ 2 *
          ∑ c ∈ univ.filter (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
            ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
              (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ := by
        congr 1
        simp only [sum_filter, mul_sum]
        refine Finset.sum_comm.trans (sum_congr rfl fun b _ ↦ sum_congr rfl fun c _ ↦ ?_)
        split_ifs <;> ring
    _ ≤ q₂ ^ 2 * ∑ b : (ι → ZMod n) × ι, ‖euclideanField v b‖ ^ 2 *
          (N * ((L : ℝ) ^ 2 / layerScale L k Ω b.1 ^ 2)) := by
        gcongr with b
        rw [hN]
        exact sum_inv_sq_filter_dist_corner_le hgeom hϱ1 hsep R hR hσ hcond b.1
    _ = _ := by
        rw [hsum, hN]
        ring

/-- **The exact right inverse of rows close to the covariant line sums, row by row, at a background
with small plaquettes** (REDUCTION of the right inverse of the rows `Q` to the row comparison below,
which is a hypothesis on the rows; everything else proved): on a geometry separated at `ϱ`, at a
gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` (`κ₀ ≥ 0`), if `12 L^{k+1} + 2 ≤ n`, every row `c` of
`Q` has a unitary `W_c` with
`‖(Q v)_c - W_c (Q(U) v)_c‖² ≤ q² m_c^{d+2} ∑_{dist(b, y_c) ≤ R m_c} ‖v_b‖²` for every `1`-form `v`
(`q ≥ 0`, `Q(U)` the covariant line sums, `y_c` the corner of `c`), `2 (R + 1) L ≤ ϱ`, the
counting condition holds at a rate `σ > 0`, `δ₁` is the constant of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette`,
`δ₂ = q (N_R L² M_J)^{1/2}` with `N_R = 2 d κ_σ e^{σ (R + 1) L}` (the read count
`sum_inv_sq_filter_dist_corner_le`) and `M_J = L² K_J 12^d (1 + 12^d)`, `K_J = 2·6^d (1 + 2·6^d)`
(the weighted `ℓ²` norm of the framed lift,
`sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le`), and `δ₁ + δ₂ < 1`, then the rows
`Q` have a right inverse `T` with the energy bound of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette`: `W` is the block-diagonal
matrix of the `W_c` (`Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq`), and the
comparison on the range of the framed lift, at every choice of gauges, is
`sum_mul_norm_sub_mul_mulVec_sq_le_of_rows` at `v = J_g z` followed by the bound `M_J`. -/
theorem exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hgeom : IsMultiscaleGeometry L k Ω) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hn : 12 * L ^ (k + 1) + 2 ≤ n)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a) (R : ℕ) (hR : 2 * ((R : ℝ) + 1) * L ≤ ϱ) {σ : ℝ} (hσ : 0 < σ)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ σ / 2 * (ϱ - 1)) {q₂ : ℝ} (hq₂ : 0 ≤ q₂)
    (hrows : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, ∃ Wc : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
        ‖(WithLp.toLp 2 fun i ↦ (Q *ᵥ v) (c, i) : 𝔼) - ((Wc : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (WithLp.toLp 2 fun i ↦ (levelLineSumMatrix univ o L k Ω U *ᵥ v) (c, i))‖ ^ 2 ≤
          q₂ ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
            ∑ b ∈ univ.filter (fun b : (ι → ZMod n) × ι ↦
              ((𝕋 : SimpleGraph (ι → ZMod n)).dist b.1 c.1.1.2 : ℝ) ≤
                (R : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)), ‖euclideanField v b‖ ^ 2)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))))
    (hδ₂ : δ₂ = q₂ * √(2 * Fintype.card ι * layerSumConst (Fintype.card ι) L σ *
        Real.exp (σ * (((R : ℝ) + 1) * L)) * (L : ℝ) ^ 2 *
        ((L : ℝ) ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))))
    (hδ : δ₁ + δ₂ < 1) :
    ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
        (LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ) ℂ,
      Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 ∧
        ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator univ L k Ω U Q' Q a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ1 : 1 < ϱ := by
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * ((L : ℝ) + 2) := by positivity
    linarith
  have hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  have hκσ := (layerSumConst_pos (Fintype.card ι) L hL hσ).le
  have hRn : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n := fun c ↦ by
    have hck : (c.1.1.1 : ℕ) + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 c.1.1.1.2)
    have := Nat.pow_le_pow_right hL hck
    omega
  have hbij : Function.Bijective
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → ((ι → ZMod n) × ι) × κ) :=
    ⟨Subtype.val_injective, fun p ↦ ⟨⟨p, Or.inl (mem_univ _)⟩, rfl⟩⟩
  -- the scale-weighted `ℓ²` sum of a `1`-form through its colour vectors
  have hconv : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ,
      ∑ p, (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2 =
        ∑ x : ι → ZMod n, ∑ ν : ι, ‖euclideanField v (x, ν)‖ ^ 2 / layerScale L k Ω x ^ 2 :=
    fun v ↦ by
      rw [Fintype.sum_prod_type (f := fun p : ((ι → ZMod n) × ι) × κ ↦
        (layerScale L k Ω p.1.1 ^ 2)⁻¹ * ‖v p‖ ^ 2), Fintype.sum_prod_type]
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun ν _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq, div_eq_inv_mul, mul_sum]
      rfl
  choose V hV using hrows
  obtain ⟨W, hWW, hWV, hWn⟩ := Matrix.exists_mul_conjTranspose_eq_one_and_toLp_mulVec_eq V
  refine exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette ho ho' hgeom hϱ hϱ₂
    hϱ₃ hsep U hκ₀ hU hn Q' Q ha W hWW
    (fun y ↦ hWn (fun c ↦ (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) y) hδ₁
    (hδ₂ ▸ mul_nonneg hq₂ (Real.sqrt_nonneg _)) hδ fun g z ↦ ?_
  -- the comparison on the range of the framed lift
  have h1 : (W * levelLineSumMatrix (κ := κ) univ o L k Ω U).submatrix id
      (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
      W * (levelLineSumMatrix (κ := κ) univ o L k Ω U).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := by
    rw [submatrix_mul W _ id id _ Function.bijective_id, submatrix_id_id]
  have hmat : (Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) -
      W * (levelLineSumMatrix (κ := κ) univ o L k Ω U).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _)) *
      (framedLiftMatrix g).submatrix Subtype.val id =
      (Q - W * levelLineSumMatrix (κ := κ) univ o L k Ω U) * framedLiftMatrix g := by
    have h2 : Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) -
        (W * levelLineSumMatrix (κ := κ) univ o L k Ω U).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) =
        (Q - W * levelLineSumMatrix (κ := κ) univ o L k Ω U).submatrix id
          (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) := rfl
    rw [← h1, h2, ← submatrix_mul _ (framedLiftMatrix g) id _ id hbij, submatrix_id_id]
  rw [hmat, ← mulVec_mulVec]
  refine (sum_mul_norm_sub_mul_mulVec_sq_le_of_rows hgeom hϱ1 hsep R hR hσ hcond Q
    (levelLineSumMatrix univ o L k Ω U) q₂ V hV W hWV (framedLiftMatrix g *ᵥ z)).trans ?_
  rw [hconv (framedLiftMatrix g *ᵥ z)]
  refine (mul_le_mul_of_nonneg_left (sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le
    hgeom (fun c ν x h ↦ le_layer_add_one_of_liftExactProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c
      (hRn c) h) g z) (by positivity)).trans_eq ?_
  rw [hδ₂, mul_pow, Real.sq_sqrt (by positivity)]
  ring

/-- **Witness of the hypotheses of
`exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows`, jointly**: on the torus of side
`n = 13 L^{k+1}` (`L ≥ 2`) with the constant domains `Ω j = univ`, separated at an explicit `ϱ`,
at the trivial gauge field, `κ₀ = 0`, the rows `Q = Q(1)` (the covariant line sums themselves) with
the row unitaries `W_c = 1`, `q = 0`, `R = 0`, the rate `σ = 1`, `δ₁ = √0` and `δ₂ = 0 · √(…)`, all
the hypotheses hold together, for every averaging `Q'` and every `a ≥ 0`.
Exercises: (i) premise satisfiability only; nothing is claimed about the conclusion beyond the
existence of the right inverse with some constant. The row comparison holds here with both sides
zero; at a curved background with rows other than `Q(U)` it is a hypothesis on the rows, and the
separations, the counting condition, the plaquette bound and `δ₁ + δ₂ < 1` are regime-dependent
(large `ϱ`, small `κ₀`, small `q`). -/
theorem exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows_const_univ {o : List ι}
    (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {k : ℕ} (hL : 2 ≤ L) (hn : n = 13 * L ^ (k + 1))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ T : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ)
        (LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ) ℂ,
      (levelLineSumMatrix univ o L k (fun _ ↦ univ)
          (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))).submatrix id
        (Subtype.val : BondOn (univ : Finset (ι → ZMod n)) κ → _) * T = 1 ∧
        ∃ C : ℝ, ∀ y : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator univ L k (fun _ ↦ univ)
                (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) Q'
                (levelLineSumMatrix univ o L k (fun _ ↦ univ)
                  (1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))) a *ᵥ (T *ᵥ y))) ≤
            C * ∑ q : LevelBond (univ : Finset (ι → ZMod n)) L k (fun _ ↦ univ) × κ,
              (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL1 : 1 ≤ L := by omega
  have hLn : L ^ k ∣ n := ⟨13 * L, by rw [hn, pow_succ]; ring⟩
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  obtain ⟨hgeom, hsep⟩ := isMultiscaleGeometry_const_univ_and_separated (ι := ι) hL1 hLn
    (2 * Fintype.card ι * ((L : ℝ) + 2) + 3 + 4 * Fintype.card ι * L +
      2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L + 2 * L)
  have h1 : 0 ≤ 4 * (Fintype.card ι : ℝ) * L := by positivity
  have h2 : 0 ≤ 2 * ((Fintype.card ι : ℝ) * (6 * (L : ℝ) + 1)) * L := by positivity
  have h3 : 0 ≤ 2 * (Fintype.card ι : ℝ) * ((L : ℝ) + 2) := by positivity
  have hlog : (Fintype.card ι : ℝ) * Real.log L ≤ Fintype.card ι * L :=
    mul_le_mul_of_nonneg_left (Real.log_le_self hL0) hd0
  have hpow : 2 ≤ L ^ (k + 1) := hL.trans (le_self_pow hL1 (Nat.succ_ne_zero k))
  exact (exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows ho ho' hgeom
    (by linarith) (by linarith) (by linarith) hsep 1 le_rfl
    (fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]) (by omega) Q'
    (levelLineSumMatrix univ o L k (fun _ ↦ univ) 1) ha 0 (by push_cast; linarith) one_pos
    (by linarith) le_rfl (fun c ↦ ⟨1, fun v ↦ by simp⟩) rfl rfl
    (by simp)).imp fun T hT ↦ ⟨hT.1, _, hT.2⟩

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.framedLiftMatrix_mulVec_of_support'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.framedLiftMatrix_mulVec_of_support

/-- info:
'LatticeGauge.Multiscale.framedLiftMatrix'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.framedLiftMatrix

/-- info:
'LatticeGauge.Multiscale.blockNorm_levelLineSumMatrix_mul_framedLiftMatrix_sub_one_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.blockNorm_levelLineSumMatrix_mul_framedLiftMatrix_sub_one_le

/-- info:
'LatticeGauge.Multiscale.lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.lev_eq_or_eq_add_one_of_blockLineSum_abs_liftExactProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.inv_pow_mul_le_of_le_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.inv_pow_mul_le_of_le_mul

/-- info:
'LatticeGauge.Multiscale.sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_row'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_row

/-- info:
'LatticeGauge.Multiscale.sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_col'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_pow_mul_blockLineSum_abs_liftExactProfile_le_col

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le

/-- info:
'LatticeGauge.Multiscale.exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le

/-- info:
'LatticeGauge.Multiscale.sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul

/-- info:
'LatticeGauge.Multiscale.sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul

/-- info:
'LatticeGauge.Multiscale.exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_framedLiftMatrix_sum_mul_norm_mulVec_sub_sq_le_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_transport_gaugeField_profile_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_transport_gaugeField_profile_sub_le

/-- info:
'LatticeGauge.Multiscale.norm_transport_framedLiftMatrix_mulVec_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_transport_framedLiftMatrix_mulVec_sub_le

/-- info:
'LatticeGauge.Multiscale.sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sq_sum_inv_pow_mul_abs_liftExactProfile_mul_le

/-- info:
'LatticeGauge.Multiscale.liftEndProfile_val_eq_liftNormalProfile_val_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.liftEndProfile_val_eq_liftNormalProfile_val_sub

/-- info:
'LatticeGauge.Multiscale.sum_liftEndProfile_val_add_one_sub_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_liftEndProfile_val_add_one_sub_sq_le

/-- info:
'LatticeGauge.Multiscale.sum_liftProfile_add_single_dir_sub_sq_le_of_two_mul_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_liftProfile_add_single_dir_sub_sq_le_of_two_mul_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_sum_liftProfile_add_single_sub_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_sum_liftProfile_add_single_sub_sq_le

/-- info:
'LatticeGauge.Multiscale.sum_sq_sum_inv_pow_mul_abs_liftProfile_add_single_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sq_sum_inv_pow_mul_abs_liftProfile_add_single_sub_le

/-- info:
'LatticeGauge.Multiscale.sum_pow_mul_sq_sum_inv_pow_mul_abs_le_of_row_col'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_pow_mul_sq_sum_inv_pow_mul_abs_le_of_row_col

/-- info:
'LatticeGauge.Multiscale.sum_pow_mul_sq_sum_inv_pow_mul_abs_ite_blockLineSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_pow_mul_sq_sum_inv_pow_mul_abs_ite_blockLineSum_le

/-- info:
'LatticeGauge.Multiscale.sum_sq_sum_inv_pow_mul_abs_liftExactProfile_add_single_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sq_sum_inv_pow_mul_abs_liftExactProfile_add_single_sub_le

/-- info:
'LatticeGauge.Multiscale.sum_norm_transport_framedLiftMatrix_mulVec_sub_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_norm_transport_framedLiftMatrix_mulVec_sub_sq_le

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_const_univ

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_framedLiftMatrix_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_framedLiftMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_sum_norm_euclideanField_framedLiftMatrix_mulVec_sq_div_le

/-- info:
'LatticeGauge.Multiscale.sum_inv_sq_filter_dist_corner_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_inv_sq_filter_dist_corner_le

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sub_mul_mulVec_sq_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.sum_mul_norm_sub_mul_mulVec_sq_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows_const_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_rows_const_univ
