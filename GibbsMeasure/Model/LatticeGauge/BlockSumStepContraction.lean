/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.TowerGaugeAverageOnto
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCentraliser
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceCoordinates

/-!
# One step of the block-sum average of the `1`-forms in the trace norm

The one-step operator `Q(V)` of T. Bałaban, CMP 99 (1985), 389, (3.15) (the linear part of the new
average of CMP 98 (1985), 17; the carrier's `stepBlockSumAverage contourFamily V = L Q(V)`) in the
coordinates of a basis `b` of the Lie algebra orthonormal for a cyclic `τ`, `|y|² = τ (y²)`,
at the carrier's averaging `contourFamily` (CMP 109 (0.4)); the print's (3.15) is at CMP 98's
one-contour average, and the two linear parts differ at non-flat backgrounds: a READING
(DATA-ID, rv80 F2 / rv81).

SAID FIRST. `Q Qᴴ` is not a multiple of the identity (the rows of neighbouring coarse links read
common fine links): only the inequality is proved. The bound is not a consequence of unitarity
alone: `Q(V)` is the transported flat average up to a remainder of the order of the plaquettes
(CMP 98 (139), `norm_stepBlockSumAverage_sub_baseFrame_le`); the trace norm makes the transports
isometries (`dotProduct_equivFun_unitaryConjLinear`), and the remainder is compared through the
`C⋆`-norm. In the counting norm of the two lattices the constant of the block SUM is
`L² L^{-d} (1 + E δ)²`, `δ` the bound of the plaquettes: a contraction for `d ≥ 3` only; for the
print's `Q(V) = L⁻¹ Q^B(V)` it is `L^{-d} (1 + E δ)²`. NO PRINTED COUNTERPART: the print states
the pointwise bound (CMP 98 (139)) and no `L²` bound of one step.

* `norm_toLp_equivFun_stepBlockSumAverage_one_le`: the flat step,
  `|Q^B(1) Y (c)| ≤ torusLineAverage |Y| (c)` in the trace norm;
* `norm_toLp_equivFun_stepBlockSumAverage_le`: at a background with plaquettes within `δ` of `1`,
  `|Q^B(V) B (c)| ≤ torusLineAverage |B| (c) + g δ ∑_{two blocks} |B|`,
  `g = √‖τ‖ C_B (1 + R) √(∑_a ‖b_a‖²)`, `R = 2 (d + 1) L`;
* `sum_sq_blockPairSum_torusBlockIndex_le`: the support sum of one step in `L²`,
  `∑_c (∑_{two blocks of c} f)² ≤ 4 d² L^d ∑ f²`;
* `sum_dotProduct_equivFun_stepBlockSumAverage_le`: **one step in `L²`**,
  `∑_c |Q^B(V) B (c)|² ≤ L² L^{-d} (1 + E δ)² ∑_l |B(l)|²`, `E = stepBlockSumTraceConst`;
* `exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le`: **along the tower**, with
  `E` and `ρ > 0` depending on `d`, `L`, `A`, `τ`, `b` only: at every fine field whose plaquettes
  are within `α₀ η²` of `1`, `α₀ ≤ ρ`, every step `Q^B(Ū^{i+1})`, `i < K`, has the constant
  `L² L^{-d} (1 + E α₀)²`; at the plaquette bound `2 α₀ L^{-2(i+1)}` of its level the constant is
  `L² L^{-d} (1 + E α₀ L^{-2(i+1)})²`
  (`exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level`, of which the
  former is the corollary).
-/

@[expose] public section

open Finset

open scoped Matrix

namespace LatticeGauge

variable {ι A κ : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] [Fintype κ]
  {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ (selfAdjoint A)}

/-! ### The trace norm in coordinates -/

section TraceNorm

omit [Fintype ι] [LinearOrder ι] in
/-- The coordinate square length is the square of the Euclidean norm of the coordinates. -/
theorem dotProduct_equivFun_eq_norm_toLp_sq (y : selfAdjoint A) :
    b.equivFun y ⬝ᵥ b.equivFun y =
      ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  change ∑ a, b.equivFun y a * b.equivFun y a = _
  refine sum_congr rfl fun a _ ↦ ?_
  rw [PiLp.toLp_apply, Real.norm_eq_abs, sq_abs, sq]

omit [Fintype ι] [LinearOrder ι] in
/-- **The trace norm is at most `√‖τ‖` times the `C⋆`-norm** (`dotProduct_equivFun_le_norm_sq`). -/
theorem norm_toLp_equivFun_le [DecidableEq κ]
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (y : selfAdjoint A) :
    ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ ≤ Real.sqrt ‖τ‖ * ‖(y : A)‖ := by
  have h := dotProduct_equivFun_le_norm_sq b hb y
  rw [dotProduct_equivFun_eq_norm_toLp_sq] at h
  calc ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖
      = Real.sqrt (‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (‖τ‖ * ‖(y : A)‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = Real.sqrt ‖τ‖ * ‖(y : A)‖ := by
        rw [Real.sqrt_mul (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [Fintype ι] [LinearOrder ι] in
/-- **The `C⋆`-norm is at most `√(∑_a ‖b_a‖²)` times the trace norm**
(`norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun`). -/
theorem norm_le_sqrt_mul_norm_toLp_equivFun (b : Module.Basis κ ℝ (selfAdjoint A))
    (y : selfAdjoint A) :
    ‖(y : A)‖ ≤ Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2) *
      ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ := by
  have h := norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b y
  rw [dotProduct_equivFun_eq_norm_toLp_sq] at h
  calc ‖(y : A)‖ = Real.sqrt (‖(y : A)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((∑ a, ‖(b a : A)‖ ^ 2) *
          ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = _ := by
        rw [Real.sqrt_mul (sum_nonneg fun a _ ↦ sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

omit [Fintype ι] [LinearOrder ι] in
/-- **Conjugation by a unitary is an isometry of the trace norm**
(`dotProduct_equivFun_unitaryConjLinear`). -/
theorem norm_toLp_equivFun_unitaryConjLinear [DecidableEq κ]
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (u : unitary A)
    (y : selfAdjoint A) :
    ‖(WithLp.toLp 2 (b.equivFun (selfAdjoint.unitaryConjLinear u y)) : EuclideanSpace ℝ κ)‖ =
      ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← dotProduct_equivFun_eq_norm_toLp_sq, ← dotProduct_equivFun_eq_norm_toLp_sq]
  exact dotProduct_equivFun_unitaryConjLinear hτ hb u y

omit [Fintype ι] [LinearOrder ι] in
/-- **Cauchy–Schwarz for the trace form**: `τ (x y) ≤ |x| |y|` (`Matrix.sq_dotProduct_le`). -/
theorem trace_mul_le_norm_toLp_equivFun_mul [DecidableEq κ]
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (x y : selfAdjoint A) :
    τ ((x : A) * y) ≤ ‖(WithLp.toLp 2 (b.equivFun x) : EuclideanSpace ℝ κ)‖ *
      ‖(WithLp.toLp 2 (b.equivFun y) : EuclideanSpace ℝ κ)‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
  rw [mul_pow, ← dotProduct_equivFun_eq_norm_toLp_sq, ← dotProduct_equivFun_eq_norm_toLp_sq]
  have h : τ ((x : A) * y) = b.equivFun x ⬝ᵥ b.equivFun y :=
    selfAdjoint.trace_mul_eq_sum_repr_mul hb x y
  rw [h]
  exact Matrix.sq_dotProduct_le _ _

end TraceNorm

/-! ### One step -/

section Step

variable {L M : ℕ} [NeZero L] [NeZero M]

/-- **The flat step in the trace norm** (CMP 98 (139), first inequality, at the trivial field):
`|Q^B(1) Y (c)| ≤ torusLineAverage |Y| (c)`. In the coordinate `τ (· z)`, `z = Q^B(1) Y (c)`, the
flat step is the line average (`map_stepBlockSumAverage_one`), and `τ (y z) ≤ |y| |z|`. -/
theorem norm_toLp_equivFun_stepBlockSumAverage_one_le [DecidableEq κ]
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (Y : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖(WithLp.toLp 2 (b.equivFun (stepBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c)) : EuclideanSpace ℝ κ)‖ ≤
      Abelian.torusLineAverage L M
        (fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖) c := by
  obtain ⟨z, hz⟩ : ∃ z : selfAdjoint A, z = stepBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A) Y c := ⟨_, rfl⟩
  rw [← hz]
  have h : τ ((z : A) * z) = Abelian.torusLineAverage L M (fun l ↦ τ ((Y l : A) * z)) c := by
    have h' := map_stepBlockSumAverage_one
      ((τ.comp ((ContinuousLinearMap.mul ℝ A).flip (z : A)) : A →L[ℝ] ℝ) : A →ₗ[ℝ] ℝ)
      (V := (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)) rfl Y c
    rw [← hz] at h'
    exact h'
  have hmono : Abelian.torusLineAverage L M (fun l ↦ τ ((Y l : A) * z)) c ≤
      Abelian.torusLineAverage L M (fun l ↦
        ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ *
          ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖) c :=
    Abelian.torusLineAverage_mono (fun l ↦
      (trace_mul_le_norm_toLp_equivFun_mul hb (Y l) z).trans_eq (mul_comm _ _)) c
  have hsm : Abelian.torusLineAverage L M (fun l ↦
      ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ *
        ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖) c =
      ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ * Abelian.torusLineAverage L M
        (fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖) c := by
    have e : (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦
        ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ *
          ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖) =
        ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ •
          fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖ := rfl
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hsm, ← h] at hmono
  have h00 := Abelian.torusLineAverage_mono (L := L) (M := M) (f := fun _ ↦ (0 : ℝ))
    (g := fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (Y l)) : EuclideanSpace ℝ κ)‖)
    (fun l ↦ norm_nonneg _) c
  have hz0 : Abelian.torusLineAverage L M (fun _ ↦ (0 : ℝ)) c = 0 := by
    have e : (fun _ : LatticeLink (ι → ZMod (L * M)) ι ↦ (0 : ℝ)) = 0 := rfl
    rw [e, map_zero, Pi.zero_apply]
  rw [hz0] at h00
  rcases (norm_nonneg (WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)).eq_or_lt with h1 | h1
  · rw [← h1]
    exact h00
  · refine le_of_mul_le_mul_left ?_ h1
    have hsq : τ ((z : A) * z) = ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ *
        ‖(WithLp.toLp 2 (b.equivFun z) : EuclideanSpace ℝ κ)‖ :=
      (selfAdjoint.trace_mul_eq_sum_repr_mul hb z z).trans
        ((dotProduct_equivFun_eq_norm_toLp_sq z).trans (sq _))
    rw [← hsq]
    exact hmono

/-- **One step at a background in the trace norm** (CMP 98 (139) in the trace norm): on the torus
`(ℤ/LM)^ι`, `L M ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, at a background `V` whose plaquettes are within
`δ < stepCompareRadius` of `1`,
`|Q^B(V) B (c)| ≤ torusLineAverage |B| (c) + √‖τ‖ C_B (1 + R) √(∑_a ‖b_a‖²) δ ∑_{two blocks} |B|`.
The transported flat average (`norm_stepBlockSumAverage_sub_baseFrame_le`) is bounded by the flat
step, the transports being isometries of the trace norm; the remainder is compared through the
`C⋆`-norm. -/
theorem norm_toLp_equivFun_stepBlockSumAverage_le [DecidableEq κ]
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L)
    (hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) (c : LatticeLink (ι → ZMod M) ι) :
    ‖(WithLp.toLp 2 (b.equivFun (stepBlockSumAverage contourFamily V B c)) :
        EuclideanSpace ℝ κ)‖ ≤
      Abelian.torusLineAverage L M
          (fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖) c +
        Real.sqrt ‖τ‖ * (stepBlockSumConst ι A L *
          (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ))) * Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2) * δ *
          blockPairSum (torusBlockIndex L M)
            (fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖) c := by
  have hrem := norm_stepBlockSumAverage_sub_baseFrame_le hRM hδ hδρ hV B c
  have hY'n : ∀ l, ‖(WithLp.toLp 2 (b.equivFun (frameConjInv
      (fun x ↦ (baseFrame V (torusBlockCenter L M c.site) x)⁻¹) B l)) : EuclideanSpace ℝ κ)‖ =
      ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖ := fun l ↦ by
    have e : frameConjInv (fun x ↦ (baseFrame V (torusBlockCenter L M c.site) x)⁻¹) B l =
        selfAdjoint.unitaryConjLinear
          ((baseFrame V (torusBlockCenter L M c.site) l.site)⁻¹)⁻¹ (B l) :=
      Subtype.ext ((coe_frameConjInv_apply _ B l).trans rfl)
    rw [e, norm_toLp_equivFun_unitaryConjLinear hτ hb]
  have hmain := norm_toLp_equivFun_stepBlockSumAverage_one_le hb
    (frameConjInv (fun x ↦ (baseFrame V (torusBlockCenter L M c.site) x)⁻¹) B) c
  simp only [hY'n] at hmain
  generalize stepBlockSumAverage contourFamily
    (1 : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (frameConjInv (fun x ↦ (baseFrame V (torusBlockCenter L M c.site) x)⁻¹) B) c = z₀
    at hrem hmain
  have hsplit : stepBlockSumAverage contourFamily V B c =
      selfAdjoint.unitaryConjLinear
          (baseFrame V (torusBlockCenter L M c.site) (torusBlockCenter L M c.site))⁻¹ z₀ +
        (stepBlockSumAverage contourFamily V B c - selfAdjoint.unitaryConjLinear
          (baseFrame V (torusBlockCenter L M c.site) (torusBlockCenter L M c.site))⁻¹ z₀) :=
    (add_sub_cancel _ _).symm
  have hw : ‖((stepBlockSumAverage contourFamily V B c - selfAdjoint.unitaryConjLinear
      (baseFrame V (torusBlockCenter L M c.site) (torusBlockCenter L M c.site))⁻¹ z₀ :
        selfAdjoint A) : A)‖ ≤
      stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * δ *
        blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c := hrem
  have hC : 0 ≤ stepBlockSumConst ι A L * (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ)) * δ :=
    mul_nonneg (mul_nonneg (stepBlockSumConst_nonneg L) (by positivity)) hδ
  rw [hsplit, map_add, WithLp.toLp_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_toLp_equivFun_unitaryConjLinear hτ hb]
    exact hmain
  · refine (norm_toLp_equivFun_le hb _).trans ?_
    refine (mul_le_mul_of_nonneg_left hw (Real.sqrt_nonneg _)).trans ?_
    have hpair : blockPairSum (torusBlockIndex L M) (fun l ↦ ‖B l‖) c ≤
        blockPairSum (torusBlockIndex L M) (fun l ↦ Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2) *
          ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖) c :=
      blockPairSum_mono _ (fun l ↦ norm_le_sqrt_mul_norm_toLp_equivFun b (B l)) c
    have e : (fun l : LatticeLink (ι → ZMod (L * M)) ι ↦ Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2) *
        ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖) =
        Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2) •
          fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖ := rfl
    rw [e, map_smul, Pi.smul_apply, smul_eq_mul] at hpair
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpair hC)
      (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    ring

/-- **The support sum of one step in `L²`** (CMP 98 (140), the Schur test;
`sum_sq_towerPairMajorant_le` on the tower of one step): `∑_c (∑_{two blocks of c} f)² ≤
4 d² L^d ∑_b f(b)²`. -/
theorem sum_sq_blockPairSum_torusBlockIndex_le (f : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    ∑ c : LatticeLink (ι → ZMod M) ι, blockPairSum (torusBlockIndex L M) f c ^ 2 ≤
      4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι * ∑ l, f l ^ 2 := by
  have hπ : (towerIndex L M (0 + 1) 0 : (ι → ZMod (towerSize L M (0 + 1))) →
      ι → ZMod (towerSize L M 0)) = torusBlockIndex L M := funext fun y ↦
    (towerIndex_succ_eq_towerIndex_torusBlockIndex le_rfl y).trans (towerIndex_self _)
  have h := sum_sq_towerPairMajorant_le (L := L) (N := M) (K := 0 + 1) (i := 0) (Nat.zero_le _) f
  rw [hπ] at h
  simp only [Nat.zero_add, Nat.sub_zero, mul_one] at h
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hP : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  have e : ∀ c : LatticeLink (ι → ZMod M) ι, blockPairSum (torusBlockIndex L M) f c ^ 2 =
      ((L : ℝ) ^ Fintype.card ι) ^ 2 * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
        blockPairSum (torusBlockIndex L M) f c) ^ 2 := fun c ↦ by
    rw [mul_pow, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hP.ne', one_pow, one_mul]
  calc ∑ c : LatticeLink (ι → ZMod M) ι, blockPairSum (torusBlockIndex L M) f c ^ 2
      = ((L : ℝ) ^ Fintype.card ι) ^ 2 * ∑ c : LatticeLink (ι → ZMod M) ι,
          (((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L M) f c) ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ e c
    _ ≤ ((L : ℝ) ^ Fintype.card ι) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 *
          ((L : ℝ) ^ Fintype.card ι)⁻¹ * ∑ l, f l ^ 2) :=
        mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by
        have e2 : ((L : ℝ) ^ Fintype.card ι) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ =
            (L : ℝ) ^ Fintype.card ι := by
          rw [sq, mul_assoc, mul_inv_cancel₀ hP.ne', mul_one]
        linear_combination (4 * (Fintype.card ι : ℝ) ^ 2 * ∑ l, f l ^ 2) * e2

variable (ι) in
/-- **The constant of one step of the block-sum average in the trace norm**
(`sum_dotProduct_equivFun_stepBlockSumAverage_le`): `E = 2 d L^d L⁻¹ g`,
`g = √‖τ‖ C_B (1 + R) √(∑_a ‖b_a‖²)`, `R = 2 (d + 1) L`, `C_B = stepBlockSumConst`. It depends
on `d`, `L`, `A`, `τ` and `b` only. -/
noncomputable def stepBlockSumTraceConst (L : ℕ) [NeZero L] (τ : A →L[ℝ] ℝ)
    (b : Module.Basis κ ℝ (selfAdjoint A)) : ℝ :=
  2 * Fintype.card ι * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) *
    (Real.sqrt ‖τ‖ * (stepBlockSumConst ι A L *
      (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ))) * Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2))

theorem stepBlockSumTraceConst_nonneg (L : ℕ) [NeZero L] (τ : A →L[ℝ] ℝ)
    (b : Module.Basis κ ℝ (selfAdjoint A)) : 0 ≤ stepBlockSumTraceConst ι L τ b := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hC := stepBlockSumConst_nonneg (ι := ι) (A := A) L
  unfold stepBlockSumTraceConst
  exact mul_nonneg (mul_nonneg (by positivity) (mul_nonneg (pow_pos hL0 _).le
    (inv_nonneg.2 hL0.le))) (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg hC (by positivity))) (Real.sqrt_nonneg _))

/-- **One step of the block-sum average of the `1`-forms in `L²`, in the trace norm**: on the
torus `(ℤ/LM)^ι`, `L M ≥ 2 (R + 1)`, `R = 2 (d + 1) L`, at a background `V` whose plaquettes are
within `δ < stepCompareRadius` of `1`, for a basis `b` orthonormal for a cyclic `τ`,
`∑_c |Q^B(V) B (c)|² ≤ L² L^{-d} (1 + E δ)² ∑_l |B(l)|²`, `E = stepBlockSumTraceConst`. The
pointwise bound `norm_toLp_equivFun_stepBlockSumAverage_le`, the Schur bounds
`Abelian.sum_sq_torusLineAverage_le` and `sum_sq_blockPairSum_torusBlockIndex_le`, and
Cauchy–Schwarz for the cross term. -/
theorem sum_dotProduct_equivFun_stepBlockSumAverage_le [DecidableEq κ]
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * M)
    {V : LatticeLink (ι → ZMod (L * M)) ι → unitary A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδρ : δ < stepCompareRadius ι A L)
    (hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) V p : unitary A) : A) - 1‖ ≤ δ)
    (B : LatticeLink (ι → ZMod (L * M)) ι → selfAdjoint A) :
    ∑ c, b.equivFun (stepBlockSumAverage contourFamily V B c) ⬝ᵥ
        b.equivFun (stepBlockSumAverage contourFamily V B c) ≤
      (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + stepBlockSumTraceConst ι L τ b * δ) ^ 2 *
        ∑ l, b.equivFun (B l) ⬝ᵥ b.equivFun (B l) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hP0 : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos hL0 _
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Real.sqrt ‖τ‖ * (stepBlockSumConst ι A L *
      (1 + ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ))) * Real.sqrt (∑ a, ‖(b a : A)‖ ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : LatticeLink (ι → ZMod (L * M)) ι → ℝ,
      f = fun l ↦ ‖(WithLp.toLp 2 (b.equivFun (B l)) : EuclideanSpace ℝ κ)‖ := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = stepBlockSumTraceConst ι L τ b * δ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ l, f l ^ 2 := ⟨_, rfl⟩
  have hεg : ε = 2 * Fintype.card ι * ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) * g * δ := by
    rw [hε, hg]
    rfl
  have hε0 : 0 ≤ ε := by
    rw [hε]
    exact mul_nonneg (stepBlockSumTraceConst_nonneg L τ b) hδ
  have hq0 : 0 ≤ q := by
    rw [hq]
    exact mul_nonneg (sq_nonneg _) (inv_nonneg.2 hP0.le)
  have hS0 : 0 ≤ S := by
    rw [hS]
    exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hSeq : ∑ l, b.equivFun (B l) ⬝ᵥ b.equivFun (B l) = S := by
    rw [hS, hf]
    exact sum_congr rfl fun l _ ↦ dotProduct_equivFun_eq_norm_toLp_sq (B l)
  have hpt : ∀ c : LatticeLink (ι → ZMod M) ι,
      b.equivFun (stepBlockSumAverage contourFamily V B c) ⬝ᵥ
        b.equivFun (stepBlockSumAverage contourFamily V B c) ≤
      (Abelian.torusLineAverage L M f c +
        g * δ * blockPairSum (torusBlockIndex L M) f c) ^ 2 := fun c ↦ by
    rw [dotProduct_equivFun_eq_norm_toLp_sq, hf, hg]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (norm_toLp_equivFun_stepBlockSumAverage_le hτ hb hRM hδ hδρ hV B c) 2
  have hx : ∑ c, Abelian.torusLineAverage L M f c ^ 2 ≤ q * S := by
    rw [hq, hS]
    exact Abelian.sum_sq_torusLineAverage_le f
  have hy : ∑ c : LatticeLink (ι → ZMod M) ι,
      (g * δ * blockPairSum (torusBlockIndex L M) f c) ^ 2 ≤ q * ε ^ 2 * S := by
    have h := sum_sq_blockPairSum_torusBlockIndex_le (L := L) (M := M) f
    rw [← hS] at h
    have e1 : (L : ℝ) ^ 2 * ((L : ℝ)⁻¹) ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hL0.ne', one_pow]
    have e2 : ((L : ℝ) ^ Fintype.card ι)⁻¹ * ((L : ℝ) ^ Fintype.card ι) ^ 2 =
        (L : ℝ) ^ Fintype.card ι := by
      rw [sq, ← mul_assoc, inv_mul_cancel₀ hP0.ne', one_mul]
    calc ∑ c : LatticeLink (ι → ZMod M) ι,
          (g * δ * blockPairSum (torusBlockIndex L M) f c) ^ 2
        = (g * δ) ^ 2 * ∑ c : LatticeLink (ι → ZMod M) ι,
            blockPairSum (torusBlockIndex L M) f c ^ 2 := by
          rw [mul_sum]
          exact sum_congr rfl fun c _ ↦ mul_pow _ _ _
      _ ≤ (g * δ) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 * (L : ℝ) ^ Fintype.card ι * S) :=
          mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = q * ε ^ 2 * S := by
          rw [hq, hεg]
          linear_combination (-(4 * (Fintype.card ι : ℝ) ^ 2 * g ^ 2 * δ ^ 2 * S)) * e2 -
            (4 * (Fintype.card ι : ℝ) ^ 2 * g ^ 2 * δ ^ 2 * S *
              (((L : ℝ) ^ Fintype.card ι)⁻¹ * ((L : ℝ) ^ Fintype.card ι) ^ 2)) * e1
  have hxy : ∑ c : LatticeLink (ι → ZMod M) ι, Abelian.torusLineAverage L M f c *
      (g * δ * blockPairSum (torusBlockIndex L M) f c) ≤ q * ε * S := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (mul_nonneg hq0 hε0) hS0) ?_
    calc (∑ c : LatticeLink (ι → ZMod M) ι, Abelian.torusLineAverage L M f c *
          (g * δ * blockPairSum (torusBlockIndex L M) f c)) ^ 2
        ≤ (∑ c, Abelian.torusLineAverage L M f c ^ 2) *
            ∑ c : LatticeLink (ι → ZMod M) ι,
              (g * δ * blockPairSum (torusBlockIndex L M) f c) ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ (q * S) * (q * ε ^ 2 * S) :=
          mul_le_mul hx hy (sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hq0 hS0)
      _ = (q * ε * S) ^ 2 := by ring
  rw [hSeq, ← hq, ← hε]
  calc ∑ c, b.equivFun (stepBlockSumAverage contourFamily V B c) ⬝ᵥ
        b.equivFun (stepBlockSumAverage contourFamily V B c)
      ≤ ∑ c : LatticeLink (ι → ZMod M) ι, (Abelian.torusLineAverage L M f c +
          g * δ * blockPairSum (torusBlockIndex L M) f c) ^ 2 := sum_le_sum fun c _ ↦ hpt c
    _ = ∑ c, Abelian.torusLineAverage L M f c ^ 2 +
          2 * ∑ c : LatticeLink (ι → ZMod M) ι, Abelian.torusLineAverage L M f c *
            (g * δ * blockPairSum (torusBlockIndex L M) f c) +
          ∑ c : LatticeLink (ι → ZMod M) ι,
            (g * δ * blockPairSum (torusBlockIndex L M) f c) ^ 2 := by
        rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_congr rfl fun c _ ↦ by ring
    _ ≤ q * S + 2 * (q * ε * S) + q * ε ^ 2 * S := by linarith
    _ = q * (1 + ε) ^ 2 * S := by ring

end Step

/-! ### Along the tower -/

section Tower

variable {L : ℕ} [NeZero L]

/-- **The steps of the block-sum average along the tower in `L²`, at the plaquette bound of their
level**: for `L ≥ 2` and a basis `b` orthonormal for a cyclic `τ` there are `E ≥ 0` and `ρ > 0`,
depending on `d`, `L`, `A`, `τ`, `b` only, such that on every tower of tori `(ℤ/L^K N)^ι` with
`2 ((2 d + 3) L + 1) ≤ L N`, at every fine field `U` whose plaquettes are within `α₀ η²` of `1`
(`η = L^{-K}`, CMP 98 (52)) with `0 ≤ α₀ ≤ ρ`, every step `Q^B(Ū^{i+1}(U))` from level `i + 1` to
level `i < K` satisfies
`∑_c |Q^B(Ū^{i+1}) Y (c)|² ≤ L² L^{-d} (1 + E α₀ L^{-2(i+1)})² ∑_l |Y(l)|²` in the trace norm:
the plaquettes of level `i + 1` are within `δ_i = 2 α₀ L^{-2(i+1)}` of `1`
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`), `E = 2 stepBlockSumTraceConst`,
`ρ = min (ρ_step / 4, 1 / (1296 κ²))`, `κ = π (d + 1) (2 d + 3)`. The steps are those of the
carrier's averaging `contourFamily` (CMP 109 (0.4)); the print's (3.15) is at CMP 98's
one-contour average, and the two linear parts differ at non-flat backgrounds: a READING
(DATA-ID, rv80 F2 / rv81). -/
theorem exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level [DecidableEq κ]
    (hL : 2 ≤ L) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ E ρ : ℝ, 0 ≤ E ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i < K, ∀ Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A,
        ∑ c, b.equivFun (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
            (levelFieldN A L N K U (i + 1)) Y c) ⬝ᵥ
          b.equivFun (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
            (levelFieldN A L N K U (i + 1)) Y c) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ *
            (1 + E * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2) ^ 2 *
            ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
  set κc : ℝ := Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) with hκdef
  have hκ0 : 0 < κc := by positivity
  have hρs := stepCompareRadius_pos (ι := ι) (A := A) L
  have hE := stepBlockSumTraceConst_nonneg (ι := ι) L τ b
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  refine ⟨2 * stepBlockSumTraceConst ι L τ b,
    min (stepCompareRadius ι A L / 4) (1 / (1296 * κc ^ 2)), mul_nonneg zero_le_two hE,
    lt_min (by positivity) (by positivity), fun N K _ hN U α₀ hα₀ hρ hU i hi Y ↦ ?_⟩
  have h1 : α₀ ≤ stepCompareRadius ι A L / 4 := hρ.trans (min_le_left _ _)
  have h2 : α₀ ≤ 1 / (1296 * κc ^ 2) := hρ.trans (min_le_right _ _)
  have hκ : 432 * κc ^ 2 * α₀ ≤ 1 / 3 := by
    have : 432 * κc ^ 2 * α₀ ≤ 432 * κc ^ 2 * (1 / (1296 * κc ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    refine this.trans (le_of_eq ?_)
    field_simp
    norm_num
  have hlev := norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul hL hN hα₀ hκ hU
    (Nat.succ_le_of_lt hi)
  have hLK : (L : ℝ) ^ (K - (i + 1)) * ((L : ℝ) ^ K)⁻¹ = ((L : ℝ) ^ (i + 1))⁻¹ := by
    have e : (L : ℝ) ^ K = (L : ℝ) ^ (K - (i + 1)) * (L : ℝ) ^ (i + 1) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.succ_le_of_lt hi)]
    rw [e, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hL0.ne'), one_mul]
  have ht1 : (((L : ℝ) ^ (i + 1))⁻¹) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by
      exact_mod_cast NeZero.one_le)))
  have hV : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1)) p :
      unitary A) : A) - 1‖ ≤ 2 * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2 := fun p ↦ by
    rw [← hLK]
    exact hlev p
  have hδ : 2 * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2 ≤ 2 * α₀ :=
    mul_le_of_le_one_right (by positivity) ht1
  have hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * towerSize L N i :=
    le_trans (by nlinarith) (hN.trans (Nat.mul_le_mul_left L (le_towerSize i)))
  have h := sum_dotProduct_equivFun_stepBlockSumAverage_le (M := towerSize L N i) hτ hb hRM
    (V := levelFieldN A L N K U (i + 1)) (δ := 2 * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2)
    (by positivity) (by linarith) hV Y
  have e : 1 + stepBlockSumTraceConst ι L τ b * (2 * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2) =
      1 + 2 * stepBlockSumTraceConst ι L τ b * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2 := by ring
  rw [e] at h
  exact h

/-- **The steps of the block-sum average along the tower in `L²`, volume-uniformly**: for `L ≥ 2`
and a basis `b` orthonormal for a cyclic `τ` there are `E ≥ 0` and `ρ > 0`, depending on `d`, `L`,
`A`, `τ`, `b` only, such that on every tower of tori `(ℤ/L^K N)^ι` with
`2 ((2 d + 3) L + 1) ≤ L N`, at every fine field `U` whose plaquettes are within `α₀ η²` of `1`
(`η = L^{-K}`, CMP 98 (52)) with `0 ≤ α₀ ≤ ρ`, every step `Q^B(Ū^{i+1}(U))` from level `i + 1` to
level `i < K` (the factors of CMP 99 (3.15), times `L`, at the carrier's averaging
`contourFamily` (CMP 109 (0.4)); the print's (3.15) is at CMP 98's one-contour average, and the
two linear parts differ at non-flat backgrounds: a READING (DATA-ID, rv80 F2 / rv81)) satisfies
`∑_c |Q^B(Ū^{i+1}) Y (c)|² ≤ L² L^{-d} (1 + E α₀)² ∑_l |Y(l)|²` in the trace norm: the plaquettes
of the levels are within `2 α₀` of `1`
(`norm_plaquetteHolonomy_levelFieldN_sub_one_le_two_mul`), `E = 2 stepBlockSumTraceConst`,
`ρ = min (ρ_step / 4, 1 / (1296 κ²))`, `κ = π (d + 1) (2 d + 3)`. -/
theorem exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le [DecidableEq κ]
    (hL : 2 ≤ L) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ E ρ : ℝ, 0 ≤ E ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i < K, ∀ Y : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → selfAdjoint A,
        ∑ c, b.equivFun (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
            (levelFieldN A L N K U (i + 1)) Y c) ⬝ᵥ
          b.equivFun (stepBlockSumAverage (L := L) (M := towerSize L N i) contourFamily
            (levelFieldN A L N K U (i + 1)) Y c) ≤
          (L : ℝ) ^ 2 * ((L : ℝ) ^ Fintype.card ι)⁻¹ * (1 + E * α₀) ^ 2 *
            ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
  obtain ⟨E, ρ, hE, hρ, H⟩ :=
    exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level (ι := ι) hL hτ hb
  refine ⟨E, ρ, hE, hρ, fun N K _ hN U α₀ hα₀ hαρ hU i hi Y ↦
    (H N K hN U hα₀ hαρ hU i hi Y).trans ?_⟩
  have ht1 : (((L : ℝ) ^ (i + 1))⁻¹) ^ 2 ≤ 1 :=
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ (by
      exact_mod_cast NeZero.one_le)))
  have hY : 0 ≤ ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := sum_nonneg fun l _ ↦ by
    rw [dotProduct_equivFun_eq_norm_toLp_sq]
    positivity
  have hEα : 0 ≤ E * α₀ := mul_nonneg hE hα₀
  have h1 : 1 + E * α₀ * (((L : ℝ) ^ (i + 1))⁻¹) ^ 2 ≤ 1 + E * α₀ := by
    have := mul_le_of_le_one_right hEα ht1
    linarith
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    h1 2) (by positivity)) hY

end Tower

end LatticeGauge

/-- info:
'LatticeGauge.dotProduct_equivFun_eq_norm_toLp_sq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.dotProduct_equivFun_eq_norm_toLp_sq

/-- info:
'LatticeGauge.norm_toLp_equivFun_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_toLp_equivFun_le

/-- info:
'LatticeGauge.norm_le_sqrt_mul_norm_toLp_equivFun' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_le_sqrt_mul_norm_toLp_equivFun

/-- info:
'LatticeGauge.norm_toLp_equivFun_unitaryConjLinear' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_toLp_equivFun_unitaryConjLinear

/-- info:
'LatticeGauge.trace_mul_le_norm_toLp_equivFun_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.trace_mul_le_norm_toLp_equivFun_mul

/-- info:
'LatticeGauge.norm_toLp_equivFun_stepBlockSumAverage_one_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_toLp_equivFun_stepBlockSumAverage_one_le

/-- info:
'LatticeGauge.norm_toLp_equivFun_stepBlockSumAverage_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_toLp_equivFun_stepBlockSumAverage_le

/-- info:
'LatticeGauge.sum_sq_blockPairSum_torusBlockIndex_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_sq_blockPairSum_torusBlockIndex_le

/-- info:
'LatticeGauge.stepBlockSumTraceConst' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumTraceConst

/-- info:
'LatticeGauge.stepBlockSumTraceConst_nonneg' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.stepBlockSumTraceConst_nonneg

/-- info:
'LatticeGauge.sum_dotProduct_equivFun_stepBlockSumAverage_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_dotProduct_equivFun_stepBlockSumAverage_le

/-- info:
'LatticeGauge.exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le

/-- info:
'LatticeGauge.exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sum_dotProduct_equivFun_stepBlockSumAverage_levelFieldN_le_level
