/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePureGaugeRow
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchLine

/-!
# The print's line sums against the covariant line sums with one unitary per row

NO PRINTED COUNTERPART for the comparison. The print's line sums are the carrier's block-sum
averages `Q^B_i(U)` along the tower (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389,
(3.15), over CMP 98 (1985), 17, (42)), in the coordinates of a trace-orthonormal basis `b`; the
covariant line sums `levelLineSum` at the field `R ∘ U`, `R` the adjoint representation in the
coordinates of `b`, are ANOTHER OBJECT. At a pure gauge the two rows differ by exactly one unitary
(`toLp_smul_towerBlockSumAverage_gaugeTransform_one_eq`); here the decomposition at every field.

* `toLp_smul_towerBlockSumAverage_one`: the print's rows at `U = 1` are the line sums of the
  coordinates;
* `toLp_smul_towerBlockSumAverage_sub_adjointColour_levelLineSum_eq`: for every field `U` and
  every gauge `u`, the print's row minus `R(u(z)⁻¹ u(y))` times the covariant row is the print's
  tower against the flat one in the frame `u` plus `R(u(z))⁻¹` times the flat line sums against the
  covariant ones at `U^u`, EXACTLY (`z` the iterated block centre, `y` the corner);
* `sq_repr_apply_le_of_sum_abs_toMatrix_le`: Cauchy–Schwarz in one row with an `ℓ¹` bound,
  bounded entries and a support;
* `toMatrix_sub_frame_apply_eq_zero_of_not_mem`: a row dominated by the support sum of the two
  blocks of the link vanishes off them;
* `exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_frame_le_of_layer`: at a row of a layer
  with small plaquettes on its ball, in ONE frame `u` (links near `1`), the first term in `ℓ²`:
  `‖L^{dj} (Q^B_i(U) - Ad(ū)⁻¹ Q^B_i(1) Ad(u)) Y (c)‖² ≤ |κ| R e L^{(d+2) j} ∑_{pair} |Y|²`, `R` the
  `ℓ¹` row bound (`Θ`, small with `ε₀`) and `e` the entry bound (CMP 98 (147));
* `norm_blockLineSum_sub_levelLineSum_adjointColour_le_of_near`,
  `norm_blockLineSum_gaugeField_sub_levelLineSum_le_of_frame`: the second term, of order `ε₀`;
* `norm_add_unitary_apply_sq_le`, `sq_sum_sum_le_card_mul_sum_sum_sq`,
  `card_filter_blockCorner_towerCorner_mul_card_range`: the assembling;
* `exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_of_layer`: at a row of a layer,
  ONE unitary `W` with `‖L^{dj} Q^B_i(U) Y (c) - W (Q_j(R ∘ U) v)(y, μ)‖²` at most the two bounds
  (the `ℓ²` form; the rows whose corner lies in a block of the layer `j - 1` are not covered).
* the coefficient forms, at every `L ≥ 2`:
  `exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff`,
  `exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff`, with the
  entry bound `e = 2 χ (1 + ρ E L^{K-i} / ℓ(z₀)) ∑_a ‖b_a‖` under
  `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` (the count `2 - L⁻¹` of CMP 98 (154)); the statements at
  `L ≥ 3` are their instances `ρ = 3`.
-/

@[expose] public section

open Finset
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [Fintype κ] in
/-- **The print's line sums at the trivial field in the adjoint coordinates** (CMP 99 (1985), 389,
(3.15) at `U = 1`, `towerBlockSumAverage_one_coe`; the carrier's block-sum averages, a READING of
the print's `Q_j(U)`): with `j = K - i`,
`L^{d j} Q^B_i(1) Y (c) = ∑_{x ∈ B_j(c)} ∑_{t < L^j} Y(x + t e_μ, μ)` in the coordinates of `b`. -/
theorem toLp_smul_towerBlockSumAverage_one [Finite κ] (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
        (towerBlockSumAverage contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c) a : ℂ)) =
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
        ∑ t ∈ range (L ^ (K - i)), WithLp.toLp 2 (fun a ↦ (b.repr
          (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) := by
  cases nonempty_fintype κ
  obtain ⟨f, -, -, hcoord⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b (τ := τ) hb
  have hpos : ((L : ℝ) ^ (Fintype.card ι * (K - i))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [← hcoord (towerBlockSumAverage contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i Y c),
    towerBlockSumAverage_one_coe hi, map_smul, smul_smul, mul_inv_cancel₀ hpos, one_smul]
  simp only [map_sum, hcoord]

/-- **The print's row minus one unitary times the covariant row, exactly** (NO PRINTED
COUNTERPART; the print's line sums are the carrier's block-sum averages, a READING of `Q_j(U)` of
CMP 99 (3.15); the covariant line sums are ANOTHER OBJECT): for every field `U`, every gauge
transformation `u`, with `z` the iterated block centre of the site of `c`, `y` the corner of its
block, `j = K - i`, `R` the adjoint representation and `v` the coordinates of `Y`,
`L^{dj} Q^B_i(U) Y (c) - R(u(z)⁻¹ u(y)) (Q_j(R ∘ U) v)(y, μ) =
L^{dj} (Q^B_i(U) - Ad(ū)⁻¹ Q^B_i(1) Ad(u)) Y (c) +
R(u(z))⁻¹ (∑_{B_j(y)} ∑_{t < L^j} (R(u) v)(x + t e_μ) - (Q_j(R ∘ U^u) (R(u) v))(y, μ))`:
the first term is the print's tower against the flat one in the frame `u`, the second the flat
line sums against the covariant ones at `U^u`. -/
theorem toLp_smul_towerBlockSumAverage_sub_adjointColour_levelLineSum_eq
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L N K : ℕ} [NeZero L] [NeZero N] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {i : ℕ} (hi : i ≤ K) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
        (towerBlockSumAverage contourFamily U i Y c) a : ℂ)) -
      (selfAdjoint.adjointColour b τ hτ hb
          ((u (levelEmbedN L N K i c.site))⁻¹ * u (towerCorner L N K i c.site)) : 𝔼 →L[ℂ] 𝔼)
        (levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site) c.dir) =
    ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
        ((towerBlockSumAverage contourFamily U i -
          (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
            towerBlockSumAverage contourFamily
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
            (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) Y c) a : ℂ)) +
      (((selfAdjoint.adjointColour b τ hτ hb (u (levelEmbedN L N K i c.site)))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (blockLineSum L (K - i) (fun μ x ↦ euclideanField (gaugeField
            (fun p : (ι → ZMod (towerSize L N K)) × ι ↦
              selfAdjoint.adjointColour b τ hτ hb (u p.1))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) (x, μ)) c.dir
            (towerCorner L N K i c.site) -
          levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l))
            (gaugeField (fun p : (ι → ZMod (towerSize L N K)) × ι ↦
                selfAdjoint.adjointColour b τ hτ hb (u p.1))
              (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)))
            (towerCorner L N K i c.site) c.dir) := by
  obtain ⟨f, -, -, hcoord⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b (τ := τ) hb
  have hf : ∀ (w : unitary A) (z : selfAdjoint A), f (unitaryConj w z) =
      (selfAdjoint.adjointColour b τ hτ hb w : 𝔼 →L[ℂ] 𝔼) (f (z : A)) := fun w z ↦ by
    change f (selfAdjoint.unitaryConjLinear w z : A) = _
    rw [hcoord, hcoord, selfAdjoint.adjointColour_toLp]
  -- the flat rows of the transported field are the flat line sums of `R(u) v`
  have hP1 : ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
      (towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i
        (frameConjInv (fun x ↦ (u x)⁻¹) Y) c) a : ℂ)) =
      blockLineSum L (K - i) (fun μ x ↦ euclideanField (gaugeField
          (fun p : (ι → ZMod (towerSize L N K)) × ι ↦
            selfAdjoint.adjointColour b τ hτ hb (u p.1))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) (x, μ)) c.dir
        (towerCorner L N K i c.site) := by
    rw [toLp_smul_towerBlockSumAverage_one b hb hi]
    simp only [blockLineSum, euclideanField_gaugeField]
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [← hcoord, coe_frameConjInv_apply, ← unitaryConj_apply, hf, hcoord, inv_inv]
    rfl
  -- the covariant line sums at `U^u` of `R(u) v` are `R(u(y))` times those at `U`
  have hcov : levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l))
      (gaugeField (fun p : (ι → ZMod (towerSize L N K)) × ι ↦
          selfAdjoint.adjointColour b τ hτ hb (u p.1))
        (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) (towerCorner L N K i c.site) c.dir =
      (selfAdjoint.adjointColour b τ hτ hb (u (towerCorner L N K i c.site)) : 𝔼 →L[ℂ] 𝔼)
        (levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site) c.dir) := by
    have hU : (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l)) =
        gaugeLink (fun x ↦ selfAdjoint.adjointColour b τ hτ hb (u x))
          (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l)) := by
      funext l
      simp [gaugeLink, gaugeTransform_apply, map_mul, map_inv]
    rw [hU]
    exact levelLineSum_gaugeLink (L := L) ho ho' (K - i)
      (fun x ↦ selfAdjoint.adjointColour b τ hτ hb (u x)) _ _ _ _
  -- the print's tower against the flat one in the frame
  have hfr : ∀ Z : LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A,
      f (frameConjInv (levelGaugeN A L N K u i) Z c : A) =
        (((selfAdjoint.adjointColour b τ hτ hb (u (levelEmbedN L N K i c.site)))⁻¹ :
          unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (f (Z c : A)) := fun Z ↦ by
    rw [coe_frameConjInv_apply, ← unitaryConj_apply, hf, levelGaugeN_eq u hi, map_inv]
  rw [hcov, ← hP1]
  simp only [← hcoord]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
    Pi.sub_apply, AddSubgroupClass.coe_sub, map_sub, hfr, smul_sub,
    ContinuousLinearMap.map_smul_of_tower, map_mul (selfAdjoint.adjointColour b τ hτ hb),
    map_inv (selfAdjoint.adjointColour b τ hτ hb), coe_unitary_mul_apply]
  abel

/-- Said first: linear algebra in the carrier's coordinates (no printed counterpart).

**One row with an `ℓ¹` bound, bounded entries and a support**: if the row `(c, a)` of the matrix
of `T` in the bases `levelBasis b` has `∑_p |T_{(c,a),p}| ≤ R`, entries at most `e` and vanishes
at the links off `S`, then `b_a(T Y (c))² ≤ R e ∑_{l ∈ S} ∑_{a'} b_{a'}(Y l)²`. -/
theorem sq_repr_apply_le_of_sum_abs_toMatrix_le {L N K i : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (T : (LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) →ₗ[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (a : κ) {R e : ℝ}
    (S : Finset (LatticeLink (ι → ZMod (towerSize L N K)) ι))
    (hR : ∑ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c, a) p| ≤ R)
    (he : ∀ p, |LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c, a) p| ≤ e)
    (hS : ∀ l a', l ∉ S →
      LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c, a) (l, a') = 0)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    b.repr (T Y c) a ^ 2 ≤ R * e * ∑ l ∈ S, ∑ a', b.repr (Y l) a' ^ 2 := by
  set m := LinearMap.toMatrix (levelBasis b K) (levelBasis b i) T (c, a) with hm
  set X : levelCoordIndex ι κ L N K → ℝ := fun p ↦ (levelBasis b K).repr Y p with hX
  have hrow : b.repr (T Y c) a = ∑ p, m p * X p := by
    have h := congrFun (LinearMap.toMatrix_mulVec_repr (levelBasis b K) (levelBasis b i) T Y)
      (c, a)
    simp only [levelBasis_repr_apply] at h
    rw [← h]
    rfl
  have h1 : (∑ p, m p * X p) ^ 2 ≤ (∑ p, |m p|) * ∑ p, |m p| * X p ^ 2 :=
    sum_sq_le_sum_mul_sum_of_sq_le_mul univ (fun p _ ↦ abs_nonneg (m p))
      (fun p _ ↦ mul_nonneg (abs_nonneg (m p)) (sq_nonneg (X p)))
      (fun p _ ↦ le_of_eq (by rw [mul_pow, ← sq_abs (m p)]; ring))
  have h2 : ∑ p, |m p| * X p ^ 2 ≤ e * ∑ l ∈ S, ∑ a', b.repr (Y l) a' ^ 2 := by
    rw [Fintype.sum_prod_type, ← sum_filter_add_sum_filter_not univ (· ∈ S)]
    have h0 : ∑ l ∈ univ.filter (fun l ↦ ¬l ∈ S), ∑ a', |m (l, a')| * X (l, a') ^ 2 = 0 :=
      sum_eq_zero fun l hl ↦ sum_eq_zero fun a' _ ↦ by
        rw [hS l a' (mem_filter.1 hl).2, abs_zero, zero_mul]
    rw [h0, add_zero, filter_mem_eq_inter, univ_inter, mul_sum]
    refine sum_le_sum fun l _ ↦ ?_
    rw [mul_sum]
    refine sum_le_sum fun a' _ ↦ ?_
    simp only [hX, levelBasis_repr_apply]
    exact mul_le_mul_of_nonneg_right (he _) (sq_nonneg _)
  rw [hrow]
  have hR0 : 0 ≤ R := (sum_nonneg fun p _ ↦ abs_nonneg (m p)).trans hR
  calc (∑ p, m p * X p) ^ 2 ≤ (∑ p, |m p|) * ∑ p, |m p| * X p ^ 2 := h1
    _ ≤ R * (e * ∑ l ∈ S, ∑ a', b.repr (Y l) a' ^ 2) :=
        mul_le_mul hR h2 (sum_nonneg fun p _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _)) hR0
    _ = R * e * ∑ l ∈ S, ∑ a', b.repr (Y l) a' ^ 2 := by ring

/-- Said first: a support statement in the carrier's coordinates (no printed counterpart).

**A row dominated by the support sum of the two blocks vanishes off them**: if
`‖P Y (c)‖ ≤ C ∑_{pair} ‖Y‖` and `‖P₁ Y (c)‖ ≤ C₁ ∑_{pair} ‖Y‖` for every field (the support sum
`blockPairSum` of CMP 98 (1985), 17, (140)–(141)), then for all frames `w`, `u` the row `c` of
`P - Ad(w⁻¹) P₁ Ad(u⁻¹)` has zero entries at every link `l` not joining the two blocks of `c`. -/
theorem toMatrix_sub_frame_apply_eq_zero_of_not_mem {L N K i : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (P P₁ : (LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) →ₗ[ℝ]
      LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) {C C₁ : ℝ}
    (hP : ∀ Y, ‖(P Y c : A)‖ ≤ C * blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)
    (hP₁ : ∀ Y, ‖(P₁ Y c : A)‖ ≤ C₁ * blockPairSum (towerIndex L N K i) (fun l ↦ ‖Y l‖) c)
    (w : (ι → ZMod (towerSize L N i)) → unitary A) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : ¬(towerIndex L N K i l.site ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
      towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))))
    (a a' : κ) :
    LinearMap.toMatrix (levelBasis b K) (levelBasis b i)
      (P - (frameConjInv w).toLinearMap ∘ₗ P₁ ∘ₗ (frameConjInv u).toLinearMap) (c, a) (l, a') =
        0 := by
  have hpair : ∀ y : selfAdjoint A, blockPairSum (towerIndex L N K i)
      (fun l' ↦ ‖(Pi.single l y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
        l'‖) c = 0 := by
    intro y
    rw [blockPairSum_apply]
    refine sum_eq_zero fun l' hl' ↦ ?_
    have hne : l' ≠ l := fun h ↦ hl (h ▸ (mem_filter.1 hl').2)
    rw [Pi.single_eq_of_ne hne, norm_zero]
  have h0 : ∀ y : selfAdjoint A, P (Pi.single l y) c = 0 := fun y ↦ by
    have h := hP (Pi.single l y)
    rw [hpair, mul_zero] at h
    exact Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact norm_le_zero_iff.1 h)
  have h1 : ∀ y : selfAdjoint A, P₁ (Pi.single l y) c = 0 := fun y ↦ by
    have h := hP₁ (Pi.single l y)
    rw [hpair, mul_zero] at h
    exact Subtype.ext (by rw [ZeroMemClass.coe_zero]; exact norm_le_zero_iff.1 h)
  have hz : (P - (frameConjInv w).toLinearMap ∘ₗ P₁ ∘ₗ (frameConjInv u).toLinearMap)
      (Pi.single l (b a')) c = 0 := by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
      Pi.sub_apply]
    rw [frameConjInv_single u l (b a'), h0]
    apply Subtype.ext
    rw [AddSubgroupClass.coe_sub, coe_frameConjInv_apply, h1]
    simp
  rw [LinearMap.toMatrix_apply, levelBasis_apply, levelBasis_repr_apply]
  change b.repr ((P - (frameConjInv w).toLinearMap ∘ₗ P₁ ∘ₗ (frameConjInv u).toLinearMap)
    (Pi.single l (b a')) c) a = 0
  rw [hz, map_zero, Finsupp.zero_apply]

omit [DecidableEq κ] in
/-- **The print's tower against the flat one in one frame, in `ℓ²`, at a row of a layer, every
`L ≥ 2`, with a coefficient `ρ`**: as
`exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_frame_le_of_layer`, with `2 ≤ L` in the place
of `3 ≤ L`, the entry bound `e = 2 χ (1 + ρ E L^{K-i} / ℓ(z₀)) ∑_a ‖b_a‖` in the place of the
coefficient `3 E`, and the hypotheses `0 ≤ ρ` and `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the
place of `d E ≤ 1` (the entry bound (147) of CMP 98 at every `L ≥ 2`). `χ` depends on `b`, `r` on
the colour algebra and `L`; both are bound before `N`, `K` and `ρ`. -/
theorem exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          s * layerScale L k Ω (towerCorner L N K i c.site) - 2 * (Fintype.card ι + 1) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site)) ∧
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            ((towerBlockSumAverage contourFamily U i -
              (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
                towerBlockSumAverage contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
                (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) Y c) a : ℂ))‖ ^ 2 ≤
          Fintype.card κ *
            (χ * (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
              ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
              Real.exp (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) * ∑ a', ‖b a'‖) *
            (2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
              layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖) *
            (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                towerIndex L N K i l.site ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))),
              ∑ a, b.repr (Y l) a ^ 2 := by
  classical
  obtain ⟨χ, hχ, r₁, hr₁, H₁⟩ :=
    exists_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer_coeff
      (ι := ι) (A := A) hL b
  obtain ⟨r₂, hr₂, H₂⟩ :=
    exists_towerBlockSumAverageNormalized_pair_and_single_le_of_layer_coeff (ι := ι) (A := A) hL
  refine ⟨χ, hχ, min r₁ r₂, lt_min hr₁ hr₂,
    fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE ρ hρ0 hcoef i hi c hji hU ↦ ?_⟩
  have hεr₁ : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₁ := hεr.trans_le (min_le_left _ _)
  have hεr₂ : 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r₂ := hεr.trans_le (min_le_right _ _)
  obtain ⟨u, hlink, hu⟩ := H₁ N K hN hkK Ω U hε₀ hC hρ hεr₁ hs hsN hE hρ0 hcoef hi c hji hU
  have hs₂ : 2 * Fintype.card ι + 3 ≤ s := by omega
  have hp1 : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ((plaquetteHolonomy (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p : unitary A) : A) = 1 :=
    fun p ↦ by simp [plaquetteHolonomy, squareHolonomy]
  obtain ⟨hdomU, -⟩ := H₂ N K hN hkK Ω U hε₀ hC hρ hεr₂ hs₂ hsN hE hρ0 hcoef hi c hji hU
  obtain ⟨hdom1, -⟩ := H₂ N K hN hkK Ω 1 hε₀ hC hρ hεr₂ hs₂ hsN hE hρ0 hcoef hi c hji
    (fun p _ ↦ by rw [hp1, sub_self, norm_zero]; exact div_nonneg hε₀ (sq_nonneg _))
  refine ⟨u, hlink, fun Y ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hPj : (0 : ℝ) < (L : ℝ) ^ (Fintype.card ι * (K - i)) := pow_pos hL0 _
  have hQj : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos hL0 _
  set Mn := towerBlockSumAverageNormalized contourFamily U i -
    (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
      towerBlockSumAverageNormalized contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
      (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap with hMn
  set Mb := towerBlockSumAverage contourFamily U i -
    (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
      towerBlockSumAverage contourFamily
        (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
      (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap with hMb
  have hscale : Mn Y c = ((L : ℝ) ^ (K - i))⁻¹ • Mb Y c := by
    simp only [hMn, hMb, towerBlockSumAverageNormalized_eq_smul, LinearMap.sub_apply,
      LinearMap.comp_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe, Pi.sub_apply,
      Pi.smul_apply, map_smul, smul_sub]
  have hcoord : ∀ a, b.repr (Mb Y c) a = (L : ℝ) ^ (K - i) * b.repr (Mn Y c) a := fun a ↦ by
    rw [hscale, map_smul, Finsupp.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hQj.ne',
      one_mul]
  -- the row bound, the entry bound and the support of the rows of `Mn`
  set S := univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
    towerIndex L N K i l.site ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
    towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))) with hS
  have hrow : ∀ a, b.repr (Mn Y c) a ^ 2 ≤
      (χ * (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
        ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
        Real.exp (blockSumCompareConst ι A L ε₀
          ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀))) *
        ∑ a', ‖b a'‖) *
      (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * (2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
        layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖)) *
      ∑ l ∈ S, ∑ a', b.repr (Y l) a' ^ 2 := by
    intro a
    obtain ⟨hR, he⟩ := hu a
    refine sq_repr_apply_le_of_sum_abs_toMatrix_le b Mn c a S hR (fun p ↦ ?_) (fun l a' hl ↦ ?_) Y
    · have h := he p.1 p.2
      rw [le_inv_mul_iff₀ hPj]
      refine h.trans ?_
      have hb' : ‖b p.2‖ ≤ ∑ a', ‖b a'‖ :=
        single_le_sum (f := fun a' ↦ ‖b a'‖) (fun _ _ ↦ norm_nonneg _) (mem_univ _)
      have hE0 : 0 ≤ 1 + ρ * E * ((L : ℝ) ^ (K - i) /
          layerScale L k Ω (towerCorner L N K i c.site)) := by
        have hE' : 0 ≤ E := le_trans (mul_nonneg (mul_nonneg (mul_nonneg
          (stepBlockSumConst_nonneg (ι := ι) (A := A) L) (by positivity)) hε₀)
          (by positivity)) hE
        have hR' : 0 ≤ ρ * E * ((L : ℝ) ^ (K - i) /
            layerScale L k Ω (towerCorner L N K i c.site)) :=
          mul_nonneg (mul_nonneg hρ0 hE')
            (div_nonneg (pow_nonneg hL0.le _) (pow_nonneg hL0.le _))
        linarith
      exact mul_le_mul_of_nonneg_left hb' (mul_nonneg (mul_nonneg (by norm_num) hχ.le) hE0)
    · refine toMatrix_sub_frame_apply_eq_zero_of_not_mem b _ _ c
        (fun Y' ↦ (hdomU Y').trans_eq (mul_assoc _ _ _).symm)
        (fun Y' ↦ (hdom1 Y').trans_eq (mul_assoc _ _ _).symm)
        _ _ (fun h ↦ hl (mem_filter.2 ⟨mem_univ _, h⟩)) a a'
  -- assembling
  have hnorm : ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦
      (b.repr (Mb Y c) a : ℂ))‖ ^ 2 =
      ((L : ℝ) ^ (Fintype.card ι * (K - i))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ 2 *
        ∑ a, b.repr (Mn Y c) a ^ 2 := by
    rw [norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Real.norm_of_nonneg hPj.le, mul_sum,
      mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [PiLp.toLp_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, hcoord]
    ring
  rw [hnorm]
  calc ((L : ℝ) ^ (Fintype.card ι * (K - i))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ 2 *
        ∑ a, b.repr (Mn Y c) a ^ 2
      ≤ ((L : ℝ) ^ (Fintype.card ι * (K - i))) ^ 2 * ((L : ℝ) ^ (K - i)) ^ 2 * ∑ _a : κ,
          (χ * (blockSumCompareConst ι A L ε₀
              ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
            ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
            Real.exp (blockSumCompareConst ι A L ε₀
              ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                ε₀))) * ∑ a', ‖b a'‖) *
          (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * (2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
            layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖)) *
          ∑ l ∈ S, ∑ a', b.repr (Y l) a' ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ ↦ hrow a) (by positivity)
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        have hpow : (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) =
            (L : ℝ) ^ (Fintype.card ι * (K - i)) * ((L : ℝ) ^ (K - i)) ^ 2 := by
          rw [add_mul, pow_add, ← pow_mul, mul_comm (K - i) 2]
        rw [hpow]
        field_simp

omit [DecidableEq κ] in
/-- Said first: about the carrier's block-sum averages over the block average (0.4) of CMP 109 (a
READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)), in the coordinates `levelBasis b`;
NO PRINTED COUNTERPART for the comparison in a frame; ONE row `c` of a layer; `L ≥ 3` (for
CMP 98 (147)); the hypothesis is the fine plaquette bound on the ball of the corner `z₀` of the
row, in the place of CMP 99 (3.35); `χ` depends on `b`, `r` on the colour algebra and `L`; the
volume hypotheses stay. The bound is of order `Θ`, not `Θ²`: only the row sums are small.

**The print's tower against the flat one in one frame, in `ℓ²`, at a row of a layer**: under the
hypotheses of `exists_sum_abs_and_abs_toMatrix_towerBlockSumAverageNormalized_sub_frame_le_of_layer`
there is ONE gauge `u` with the fine links near `z₀` within
`(2 d (s + 1) + 8 π (d + 1)²) ε₀ / ℓ(z₀)` of `1`, such that for every field `Y`, with `j = K - i`,
`‖L^{dj} (Q^B_i(U) - Ad(ū)⁻¹ Q^B_i(1) Ad(u)) Y (c)‖² ≤ |κ| R e L^{(d+2) j} ∑_{l} ∑_a b_a(Y l)²`,
the sum over the links joining the two blocks of `c`, `R = χ Θ L^{K-j(z₀)} L^{-i} e^Θ ∑_a ‖b_a‖`
the row bound and `e = 2 χ (1 + 3 E L^{K-i} / ℓ(z₀)) ∑_a ‖b_a‖` the entry bound. -/
theorem exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_frame_le_of_layer {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∃ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        torusDist l.site (towerCorner L N K i c.site) ≤
          s * layerScale L k Ω (towerCorner L N K i c.site) - 2 * (Fintype.card ι + 1) →
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
          unitary A) : A) - 1‖ ≤
          (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
            layerScale L k Ω (towerCorner L N K i c.site)) ∧
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            ((towerBlockSumAverage contourFamily U i -
              (frameConjInv (levelGaugeN A L N K u i)).toLinearMap ∘ₗ
                towerBlockSumAverage contourFamily
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) i ∘ₗ
                (frameConjInv (fun x ↦ (u x)⁻¹)).toLinearMap) Y c) a : ℂ))‖ ^ 2 ≤
          Fintype.card κ *
            (χ * (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
              ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
              Real.exp (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) * ∑ a', ‖b a'‖) *
            (2 * χ * (1 + 3 * E * ((L : ℝ) ^ (K - i) /
              layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖) *
            (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                towerIndex L N K i l.site ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))),
              ∑ a, b.repr (Y l) a ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff (ι := ι) (A := A)
      (by omega : 2 ≤ L) b
  exact ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hi c hji hU ↦
    H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE (by norm_num)
      (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE) hi c hji hU⟩

/-- Said first: about the covariant model of the line sums (ANOTHER OBJECT than CMP 99 (1985),
389, (3.15)); no printed counterpart.

**The flat line sums against the covariant ones in the adjoint representation, near `1`**: if every
link within `d · 2 L^j` of the corner `y` of a block of side `L^j` is within `η` of `1`, then
`‖∑_{B_j(y)} ∑_{t < L^j} w(x + t e_μ) - (Q_j(R ∘ V) w)(y, μ)‖ ≤
C_R (d + 1) L^j η ∑_{B_j(y)} ∑_{t < L^j} ‖w(x + t e_μ)‖`, `C_R = 4 ∑_{a,a'} ‖τ‖ ‖b_a‖ ‖b_{a'}‖`. -/
theorem norm_blockLineSum_sub_levelLineSum_adjointColour_le_of_near
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {n : ℕ} [NeZero n]
    {o : List ι} (ho : o.Nodup) {L j : ℕ} (hL : 0 < L) (hLn : 2 * L ^ j ≤ n)
    (V : LatticeLink (ι → ZMod n) ι → unitary A) {η : ℝ} (hη : 0 ≤ η) {y : ι → ZMod n}
    (hV : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist l.site y ≤ Fintype.card ι * (2 * (L : ℝ) ^ j) →
        ‖((V l : unitary A) : A) - 1‖ ≤ η)
    (w : ((ι → ZMod n) × ι) × κ → ℂ) (μ : ι) :
    ‖blockLineSum L j (fun μ x ↦ euclideanField w (x, μ)) μ y -
        levelLineSum o L j (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (V l)) w y μ‖ ≤
      (4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * (L : ℝ) ^ j * η) *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ∑ t ∈ range (L ^ j),
          ‖euclideanField w (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ := by
  refine norm_blockLineSum_sub_levelLineSum_le w y μ fun x hx t ht ↦ ?_
  have hmap : blockTransport o L j (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (V l)) x *
      lineTransport (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (V l)) x μ t =
      selfAdjoint.adjointColour b τ hτ hb (blockTransport o L j V x * lineTransport V x μ t) := by
    rw [map_mul]
    exact congrArg₂ (· * ·)
      (map_pathHolonomy (U := V) (selfAdjoint.adjointColour b τ hτ hb) _ _).symm
      (map_pathHolonomy (U := V) (selfAdjoint.adjointColour b τ hτ hb) _ _).symm
  rw [hmap]
  have hC : 0 ≤ 4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖ :=
    mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity)
  refine (selfAdjoint.norm_adjointColour_sub_one_le_mul_norm b hτ hb _).trans
    (mul_le_mul_of_nonneg_left ?_ hC)
  refine norm_blockTransport_mul_lineTransport_sub_one_le_of_box hL ho hη (b := y)
    (R := 2 * L ^ j) hLn (fun z ν hz _ ↦ hV ⟨z, ν⟩ ?_) (fun ν ↦ ?_) μ ht
  · unfold torusDist
    calc ∑ ν', (((z ν' - y ν').valMinAbs.natAbs : ℕ) : ℝ)
        ≤ ∑ _ν' : ι, (2 * (L : ℝ) ^ j) := by
          refine sum_le_sum fun ν' _ ↦ ?_
          have h3 : (z ν' - y ν').valMinAbs.natAbs ≤ 2 * L ^ j := by
            rw [ZMod.valMinAbs_natAbs_eq_min]
            exact (min_le_left _ _).trans (hz ν').le
          exact_mod_cast h3
      _ = Fintype.card ι * (2 * (L : ℝ) ^ j) := by rw [sum_const, card_univ, nsmul_eq_mul]
  · rw [hx, sub_self, ZMod.val_zero, zero_add]

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- Said first: linear algebra (no printed counterpart).

**Two terms, one rotated by a unitary**: if `‖x₁‖² ≤ A₁`, `‖x₂‖ ≤ ε S₁` and `S₁² ≤ P S₂`,
then `‖x₁ + w x₂‖² ≤ 2 A₁ + 2 ε² P S₂` for every unitary `w`. -/
theorem norm_add_unitary_apply_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (w : unitary (E →L[ℂ] E)) (x₁ x₂ : E) {A₁ ε S₁ P S₂ : ℝ}
    (h₁ : ‖x₁‖ ^ 2 ≤ A₁) (h₂ : ‖x₂‖ ≤ ε * S₁) (hS : S₁ ^ 2 ≤ P * S₂) :
    ‖x₁ + (w : E →L[ℂ] E) x₂‖ ^ 2 ≤ 2 * A₁ + 2 * ε ^ 2 * P * S₂ := by
  have h0 : ‖x₁ + (w : E →L[ℂ] E) x₂‖ ≤ ‖x₁‖ + ‖x₂‖ :=
    (norm_add_le _ _).trans_eq (by rw [Unitary.norm_map])
  have h0' := pow_le_pow_left₀ (norm_nonneg _) h0 2
  have h2 : ‖x₂‖ ^ 2 ≤ ε ^ 2 * (P * S₂) := by
    calc ‖x₂‖ ^ 2 ≤ (ε * S₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
      _ = ε ^ 2 * S₁ ^ 2 := by ring
      _ ≤ ε ^ 2 * (P * S₂) := mul_le_mul_of_nonneg_left hS (sq_nonneg _)
  nlinarith [sq_nonneg (‖x₁‖ - ‖x₂‖)]

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- Said first: linear algebra (no printed counterpart).

**Cauchy–Schwarz for a double sum**:
`(∑_{x ∈ s} ∑_{t ∈ T} g x t)² ≤ #s #T ∑_{x ∈ s} ∑_{t ∈ T} (g x t)²`. -/
theorem sq_sum_sum_le_card_mul_sum_sum_sq {α β : Type*} (s : Finset α) (T : Finset β)
    (g : α → β → ℝ) :
    (∑ x ∈ s, ∑ t ∈ T, g x t) ^ 2 ≤ ((s.card : ℝ) * T.card) * ∑ x ∈ s, ∑ t ∈ T, g x t ^ 2 := by
  calc (∑ x ∈ s, ∑ t ∈ T, g x t) ^ 2 ≤ (s.card : ℝ) * ∑ x ∈ s, (∑ t ∈ T, g x t) ^ 2 :=
        sq_sum_le_card_mul_sum_sq
    _ ≤ (s.card : ℝ) * ∑ x ∈ s, ((T.card : ℝ) * ∑ t ∈ T, g x t ^ 2) := by
        gcongr with x
        exact sq_sum_le_card_mul_sum_sq
    _ = ((s.card : ℝ) * T.card) * ∑ x ∈ s, ∑ t ∈ T, g x t ^ 2 := by
        rw [← mul_sum]
        ring

omit [Fintype κ] [DecidableEq κ] [CStarAlgebra A] in
/-- The lines of a block of side `L^j` of the tower: `#B_j(y) · L^j = (L^j)^{d+1}`. -/
theorem card_filter_blockCorner_towerCorner_mul_card_range {L N K : ℕ} [NeZero L] [NeZero N]
    {i : ℕ} (hi : i ≤ K) (s : ι → ZMod (towerSize L N i)) :
    ((univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i s)).card : ℝ) *
        (range (L ^ (K - i))).card = ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) := by
  have hdvd : L ^ (K - i) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N
  have h := card_filter_blockCorner_eq (NeZero.pos L) hdvd (towerCorner L N K i s)
  rw [blockCorner_towerCorner hi] at h
  rw [h, card_range]
  push_cast
  ring

/-- Said first: about the covariant model of the line sums (ANOTHER OBJECT than CMP 99 (1985),
389, (3.15)); no printed counterpart; ONE row `c` whose corner has layer at least `j`.

**The flat line sums of the transported field against the covariant ones, at a row in a frame
near `1`**: if the links of `U^u` within `s ℓ(y) - 2 (d + 1)` of the corner `y` are within `η` of
`1`, `s ≥ 8 d + 6` and `2 (s + 1) ≤ N`, then with `g = R ∘ u` and `v` the coordinates of `Y`,
`‖∑_{B_j(y)} ∑_{t < L^j} (g v)(x + t e_μ) - (Q_j(R ∘ U^u) (g v))(y, μ)‖ ≤
C_R (d + 1) L^j η ∑_{B_j(y)} ∑_{t < L^j} ‖Y(x + t e_μ)‖`. -/
theorem norm_blockLineSum_gaugeField_sub_levelLineSum_le_of_frame
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L N K k : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {o : List ι} (ho : o.Nodup) {i : ℕ} (hi : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι)
    (hji : K - layer k Ω (towerCorner L N K i c.site) ≤ i) {s : ℕ}
    (hs : 8 * Fintype.card ι + 6 ≤ s) (hsN : 2 * (s + 1) ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (u : (ι → ZMod (towerSize L N K)) → unitary A) {η : ℝ} (hη : 0 ≤ η)
    (hlink : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        s * layerScale L k Ω (towerCorner L N K i c.site) - 2 * (Fintype.card ι + 1) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ η)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ‖blockLineSum L (K - i) (fun μ x ↦ euclideanField (gaugeField
          (fun p : (ι → ZMod (towerSize L N K)) × ι ↦
            selfAdjoint.adjointColour b τ hτ hb (u p.1))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))) (x, μ)) c.dir
          (towerCorner L N K i c.site) -
        levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l))
          (gaugeField (fun p : (ι → ZMod (towerSize L N K)) × ι ↦
              selfAdjoint.adjointColour b τ hτ hb (u p.1))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)))
          (towerCorner L N K i c.site) c.dir‖ ≤
      (4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
          ((Fintype.card ι + 1) * (L : ℝ) ^ (K - i) * η) *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
          ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
            (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) :
              𝔼)‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 (NeZero.pos L)
  have hLj1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ hL1
  have hlay : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω (towerCorner L N K i c.site) :=
    pow_le_pow_right₀ hL1 (by omega)
  have hs' : ((8 * Fintype.card ι + 6 : ℕ) : ℝ) ≤ s := by exact_mod_cast hs
  push_cast at hs'
  have hrad : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      torusDist l.site (towerCorner L N K i c.site) ≤
        Fintype.card ι * (2 * (L : ℝ) ^ (K - i)) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ η := fun l hl ↦ by
    refine hlink l (hl.trans ?_)
    have h1 := mul_le_mul_of_nonneg_left hlay (by positivity : (0 : ℝ) ≤ s)
    have h2 := mul_le_mul_of_nonneg_right hs' (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ (K - i))
    have h3 : (0 : ℝ) ≤ Fintype.card ι := by positivity
    nlinarith
  have hLn : 2 * L ^ (K - i) ≤ towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ (K - i) ≤ L ^ K := Nat.pow_le_pow_right (NeZero.pos L) (Nat.sub_le K i)
    have h2 : 2 ≤ N := by omega
    calc 2 * L ^ (K - i) ≤ N * L ^ K := Nat.mul_le_mul h2 h1
      _ = L ^ K * N := mul_comm _ _
  refine (norm_blockLineSum_sub_levelLineSum_adjointColour_le_of_near b hτ hb ho
    (NeZero.pos L) hLn (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)
    hη hrad _ c.dir).trans_eq ?_
  congr 1
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  rw [euclideanField_gaugeField, Unitary.norm_map]
  rfl

/-- **The print's line sums against the covariant ones with ONE unitary per row, every `L ≥ 2`,
with a coefficient `ρ`**: as
`exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_of_layer`, with `2 ≤ L` in the
place of `3 ≤ L`, the entry bound `e = 2 χ (1 + ρ E L^{K-i} / ℓ(z₀)) ∑_a ‖b_a‖` in the place of the
coefficient `3 E`, and the hypotheses `0 ≤ ρ` and `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L` in the
place of `d E ≤ 1`. `χ` depends on `b`, `r` on the colour algebra and `L`; both are bound before
`N`, `K` and `ρ`. -/
theorem exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff {L : ℕ}
    [NeZero L] (hL : 2 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    ∀ {ρ : ℝ}, 0 ≤ ρ →
    (2 - (L : ℝ)⁻¹) * ρ + 1 + 2 * ρ * (Fintype.card ι * E) * (L : ℝ)⁻¹ ≤ ρ * L →
    ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U i Y c) a : ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L (K - i)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site)
            c.dir)‖ ^ 2 ≤
          2 * (Fintype.card κ *
            (χ * (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
              ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
              Real.exp (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) * ∑ a', ‖b a'‖) *
            (2 * χ * (1 + ρ * E * ((L : ℝ) ^ (K - i) /
              layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖) *
            (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                towerIndex L N K i l.site ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))),
              ∑ a, b.repr (Y l) a ^ 2) +
          2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) * (L : ℝ) ^ (K - i) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
                  layerScale L k Ω (towerCorner L N K i c.site)))) ^ 2 *
            ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) *
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
              ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
                (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) :
                  𝔼)‖ ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff (ι := ι) (A := A)
      (κ := κ) hL b
  refine ⟨χ, hχ, r, hr,
    fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE ρ hρ0 hcoef i hi c hji hU o ho ho' ↦ ?_⟩
  obtain ⟨u, hlink, ha⟩ := H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE hρ0 hcoef hi c hji hU
  refine ⟨selfAdjoint.adjointColour b τ hτ hb
    ((u (levelEmbedN L N K i c.site))⁻¹ * u (towerCorner L N K i c.site)), fun Y ↦ ?_⟩
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hlay : (L : ℝ) ^ (K - i) ≤ layerScale L k Ω (towerCorner L N K i c.site) :=
    pow_le_pow_right₀ (Nat.one_le_cast.2 (NeZero.pos L)) (by omega)
  have hη : 0 ≤ (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
      layerScale L k Ω (towerCorner L N K i c.site) :=
    div_nonneg (mul_nonneg (by positivity) hε₀) ((pow_pos hL0 _).le.trans hlay)
  have hb₂ := norm_blockLineSum_gaugeField_sub_levelLineSum_le_of_frame b hτ hb ho hi c hji hs
    hsN U u hη hlink Y
  have hcs : (∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
      ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
        (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) : 𝔼)‖) ^ 2 ≤
      ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
          ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
            (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) :
              𝔼)‖ ^ 2 := by
    have h := sq_sum_sum_le_card_mul_sum_sum_sq
      (univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site))
      (range (L ^ (K - i))) (fun x t ↦ ‖(WithLp.toLp 2 (fun a ↦ (b.repr
        (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) : 𝔼)‖)
    rw [card_filter_blockCorner_towerCorner_mul_card_range hi] at h
    exact h
  rw [toLp_smul_towerBlockSumAverage_sub_adjointColour_levelLineSum_eq b hτ hb ho ho' hi U u Y c]
  exact norm_add_unitary_apply_sq_le _ _ _ (ha Y) hb₂ hcs

/-- Said first: about the carrier's block-sum averages over the block average (0.4) of CMP 109 (a
READING of `Q_j(U)` of CMP 99 (1985), 389, over CMP 98 (42)) against the covariant model of the
line sums (ANOTHER OBJECT); NO PRINTED COUNTERPART for the comparison; ONE row `c` of a layer (its
corner of layer at least `j`; the rows of the bonds of the levels whose corner lies in a block of
the layer `j - 1` are not covered); `L ≥ 3` (for CMP 98 (147)); the hypothesis is the fine
plaquette bound on the ball of the corner, in the place of CMP 99 (3.35); `χ` depends on `b`, `r` on
the colour algebra and `L`; the volume hypotheses stay. The first term is of order `Θ` (only row
sums are small), the second of order `ε₀²`. The `ℓ²` form, not the `ℓ¹` form of the comparison of
the averages of gauge transformations
(`exists_norm_smul_toLp_towerGaugeAverage_sub_layerCellSumMatrix_mulVec_le`): the print's tower at
`U` is controlled by row sums and entries only.

**The print's line sums against the covariant ones with ONE unitary per row**: under the
hypotheses of `exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_frame_le_of_layer` there is ONE
unitary `W` (`R(u(z)⁻¹ u(y))` for the frame `u` of that statement, `z` the iterated block centre,
`y` the corner) such that for every field `Y`, with `j = K - i` and `v` the coordinates of `Y`,
`‖L^{dj} Q^B_i(U) Y (c) - W (Q_j(R ∘ U) v)(y, μ)‖² ≤ 2 |κ| R e L^{(d+2) j} ∑_{pair} |Y|² +
2 (C_R (d + 1) L^j η)² L^{(d+1) j} ∑_{B_j(y)} ∑_{t < L^j} |Y(x + t e_μ)|²`, `η` the bound of the
links of the frame, `C_R = 4 ∑_{a,a'} ‖τ‖ ‖b_a‖ ‖b_{a'}‖`. -/
theorem exists_norm_sq_toLp_smul_towerBlockSumAverage_sub_levelLineSum_le_of_layer {L : ℕ}
    [NeZero L] (hL : 3 ≤ L) (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ χ > 0, ∃ r > 0, ∀ (N K : ℕ) [NeZero N], 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
    ∀ {k : ℕ}, k ≤ K → ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {ε₀ : ℝ}, 0 ≤ ε₀ →
    432 * (π * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * ε₀ ≤ 1 / 3 →
    2 * ε₀ < stepCompareRadius ι A L → 8 * (Fintype.card ι + 1) ^ 2 * ε₀ < r →
    ∀ {s : ℕ}, 8 * Fintype.card ι + 6 ≤ s → 2 * (s + 1) ≤ N → ∀ {E : ℝ},
    stepBlockSumConst ι A L *
        (2 + (2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2))) * ε₀ *
          ((L : ℝ) ^ Fintype.card ι * (L : ℝ)⁻¹) ≤ E →
    Fintype.card ι * E ≤ 1 → ∀ {i : ℕ}, i ≤ K →
    ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
    K - layer k Ω (towerCorner L N K i c.site) ≤ i →
    (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      torusDist p.site (towerCorner L N K i c.site) ≤ (Fintype.card ι + 1) *
        (3 * s + 5 * L + 2) * layerScale L k Ω (towerCorner L N K i c.site) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₀ / layerScale L k Ω (towerCorner L N K i c.site) ^ 2) →
    ∀ {o : List ι}, o.Nodup → (∀ μ, μ ∈ o) →
    ∃ W : unitary (𝔼 →L[ℂ] 𝔼),
      ∀ Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        ‖((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
            (towerBlockSumAverage contourFamily U i Y c) a : ℂ)) -
          (W : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L (K - i)
            (fun l ↦ selfAdjoint.adjointColour b τ hτ hb (U l))
            (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site)
            c.dir)‖ ^ 2 ≤
          2 * (Fintype.card κ *
            (χ * (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀) *
              ((L : ℝ) ^ (K - layer k Ω (towerCorner L N K i c.site)) * ((L : ℝ) ^ i)⁻¹) *
              Real.exp (blockSumCompareConst ι A L ε₀
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) *
                  ε₀))) * ∑ a', ‖b a'‖) *
            (2 * χ * (1 + 3 * E * ((L : ℝ) ^ (K - i) /
              layerScale L k Ω (towerCorner L N K i c.site))) * ∑ a', ‖b a'‖) *
            (L : ℝ) ^ ((Fintype.card ι + 2) * (K - i)) *
            ∑ l ∈ univ.filter (fun l : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
                towerIndex L N K i l.site ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) ∧
                towerIndex L N K i (l.site + Pi.single l.dir 1) ∈
                  ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i)))),
              ∑ a, b.repr (Y l) a ^ 2) +
          2 * ((4 * ∑ a, ∑ a', ‖τ‖ * ‖(b a : A)‖ * ‖(b a' : A)‖) *
              ((Fintype.card ι + 1) * (L : ℝ) ^ (K - i) *
                ((2 * Fintype.card ι * (s + 1) + 2 * (4 * π * (Fintype.card ι + 1) ^ 2)) * ε₀ /
                  layerScale L k Ω (towerCorner L N K i c.site)))) ^ 2 *
            ((L : ℝ) ^ (K - i)) ^ (Fintype.card ι + 1) *
            ∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
              ∑ t ∈ range (L ^ (K - i)), ‖(WithLp.toLp 2 (fun a ↦ (b.repr
                (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a : ℂ)) :
                  𝔼)‖ ^ 2 := by
  obtain ⟨χ, hχ, r, hr, H⟩ :=
    exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff (ι := ι)
      (A := A) (κ := κ) (by omega : 2 ≤ L) b hτ hb
  exact ⟨χ, hχ, r, hr, fun N K _ hN k hkK Ω U ε₀ hε₀ hC hρ hεr s hs hsN E hE hdE i hi c hji hU o ho
    ho' ↦ H N K hN hkK Ω U hε₀ hC hρ hεr hs hsN hE (by norm_num)
      (two_sub_inv_mul_three_add_one_add_le_of_three_le (by exact_mod_cast hL) hdE) hi c hji hU ho
      ho'⟩

end LatticeGauge.Multiscale

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.Multiscale.exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_norm_sq_toLp_towerBlockSumAverage_sub_frame_le_of_layer_coeff

/-- info:
'LatticeGauge.Multiscale.exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff'
depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
open LatticeGauge.Multiscale in
#print axioms exists_norm_sq_towerBlockSumAverage_sub_levelLineSum_le_of_layer_coeff
