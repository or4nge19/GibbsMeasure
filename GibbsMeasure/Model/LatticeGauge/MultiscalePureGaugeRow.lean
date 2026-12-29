/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowEntry
public import GibbsMeasure.Model.LatticeGauge.MultiscaleSliceGauge
public import GibbsMeasure.Model.LatticeGauge.OneFormSliceFlat
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.BlockSumChart
public import GibbsMeasure.Model.LatticeGauge.TowerAxialSlice
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSplit
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli

/-!
# The print's line sums against the covariant line sums at a pure gauge: one unitary per row

NO PRINTED COUNTERPART for the comparison. The print's line sums are the carrier's block-sum
averages `Q^B_i(U)` along the tower (a READING of `Q_j(U)` of T. Bałaban, CMP 99 (1985), 389,
(3.15), over the block average of CMP 98 (1985), 17, (42)), in the coordinates of a
trace-orthonormal basis `b` of `selfAdjoint A`; the covariant line sums `levelLineSum` (the axial
transports from the CORNER of the block, ANOTHER OBJECT) are taken at the field `R ∘ U`, `R` the
adjoint representation in the coordinates of `b` (`selfAdjoint.adjointColour`). The print's
coarse frame is the gauge at the iterated block CENTRE (the covariance (3.32) of CMP 99,
`coe_towerBlockSumAverage_gaugeTransform`), the covariant model's at the corner
(`levelLineSum_gaugeLink`).

* `levelLineSum_adjointColour_gaugeTransform_one`: the covariant line sums at a pure gauge
  `1^u` of the trivial field;
* `toLp_smul_towerBlockSumAverage_gaugeTransform_one`: the print's line sums at `1^u`;
* `toLp_smul_towerBlockSumAverage_gaugeTransform_one_eq`: at every pure gauge of the trivial
  field and every row, `L^{d j} Q^B_i(1^u) Y (c) = R(u(z) u(y)⁻¹) (Q_j(R ∘ 1^u) Y)(y, μ)`,
  `z` the iterated block centre and `y` the corner of the block of `c`: the two rows differ by
  EXACTLY one unitary of the row;
* `exists_pauli_toLp_smul_towerBlockSumAverage_eq_neg_levelLineSum`: at the complex `2 × 2`
  matrices, `d = 2`, `L = 2`, depth one, the gauge `u(x) = σ₃^{x₀}` and the field `R(u) σ₁`, the
  print's row is MINUS the covariant row, which is not zero, while every plaquette is `1`; at
  `R(u) σ₃` the two rows agree.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant line sums at a pure gauge of the trivial field** (NO PRINTED COUNTERPART; the
covariant model of the line sums, ANOTHER OBJECT than CMP 99 (3.15)): in the adjoint
representation `R` in the coordinates of a trace-orthonormal basis `b`, at `U = 1^u`,
`(Q_j(R ∘ U) v)(y, μ) = R(u(y)) ∑_{x ∈ B_j(y)} ∑_{t < L^j} R(u(x + t e_μ))⁻¹ v(x + t e_μ, μ)`. -/
theorem levelLineSum_adjointColour_gaugeTransform_one (b : Module.Basis κ ℝ (selfAdjoint A))
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {n : ℕ} [NeZero n]
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (L j : ℕ) (u : (ι → ZMod n) → unitary A)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L j (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)) v y μ =
      (selfAdjoint.adjointColour b τ hτ hb (u y) : 𝔼 →L[ℂ] 𝔼)
        (∑ x ∈ univ.filter (fun x ↦ blockCorner L j x = y), ∑ t ∈ range (L ^ j),
          (((selfAdjoint.adjointColour b τ hτ hb (u (x + t • (Pi.single μ 1 : ι → ZMod n))))⁻¹ :
            unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
            (euclideanField v (x + t • (Pi.single μ 1 : ι → ZMod n), μ))) := by
  have hU : (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l)) =
      gaugeLink (fun x ↦ selfAdjoint.adjointColour b τ hτ hb (u x)) 1 := by
    funext l
    simp [gaugeLink, gaugeTransform_apply, map_mul, map_inv]
  have hv : gaugeField (fun p : (ι → ZMod n) × ι ↦ selfAdjoint.adjointColour b τ hτ hb (u p.1))
      (gaugeField (fun p : (ι → ZMod n) × ι ↦ (selfAdjoint.adjointColour b τ hτ hb (u p.1))⁻¹)
        v) = v := by
    refine eq_of_euclideanField_eq fun p ↦ ?_
    simp only [euclideanField_gaugeField, coe_unitary_apply_inv_apply]
  have key := levelLineSum_gaugeLink (L := L) ho ho' j
    (fun x ↦ selfAdjoint.adjointColour b τ hτ hb (u x)) 1
    (gaugeField (fun p : (ι → ZMod n) × ι ↦ (selfAdjoint.adjointColour b τ hτ hb (u p.1))⁻¹)
      v) y μ
  rw [hv] at key
  rw [hU, key, levelLineSum_one_eq_blockLineSum]
  simp only [blockLineSum, euclideanField_gaugeField]

/-- **The print's line sums at a pure gauge of the trivial field** (CMP 99 (3.32) for `Q_j(U)` at
`U = 1^u`, `coe_towerBlockSumAverage_gaugeTransform`, and (3.15) at `U = 1`,
`towerBlockSumAverage_one_coe`; the carrier's block-sum averages, a READING of the print's
`Q_j(U)`): in the coordinates of a trace-orthonormal basis `b`, with `z` the iterated block centre
of the site of `c` (`levelEmbedN`) and `j = K - i`,
`L^{d j} Q^B_i(1^u) Y (c) = R(u(z)) ∑_{x ∈ B_j(c)} ∑_{t < L^j} R(u(x + t e_μ))⁻¹ Y(x + t e_μ, μ)`.
-/
theorem toLp_smul_towerBlockSumAverage_gaugeTransform_one
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L N K : ℕ} [NeZero L] [NeZero N] {i : ℕ} (hi : i ≤ K)
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
        (towerBlockSumAverage contourFamily
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) i Y c) a :
          ℂ)) =
      (selfAdjoint.adjointColour b τ hτ hb (u (levelEmbedN L N K i c.site)) : 𝔼 →L[ℂ] 𝔼)
        (∑ x ∈ univ.filter (fun x ↦ blockCorner L (K - i) x = towerCorner L N K i c.site),
          ∑ t ∈ range (L ^ (K - i)),
            (((selfAdjoint.adjointColour b τ hτ hb
                (u (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)))))⁻¹ :
              unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
              (WithLp.toLp 2 fun a ↦ (b.repr
                (Y ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N K)), c.dir⟩) a :
                  ℂ))) := by
  obtain ⟨f, -, -, hcoord⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr b (τ := τ) hb
  have hf : ∀ (w : unitary A) (z : selfAdjoint A), f (unitaryConj w z) =
      (selfAdjoint.adjointColour b τ hτ hb w : 𝔼 →L[ℂ] 𝔼) (f (z : A)) := fun w z ↦ by
    change f (selfAdjoint.unitaryConjLinear w z : A) = _
    rw [hcoord, hcoord, selfAdjoint.adjointColour_toLp]
  obtain ⟨r, hr, H⟩ := exists_coe_towerBlockSumAverage_gaugeTransform (ι := ι) (A := A) (L := L)
  have hcov := H N K 1 (towerLoopsNear_one hr) u contourFamily hi Y c
  rw [levelGaugeN_eq u hi, towerBlockSumAverage_one_coe hi] at hcov
  have hpos : ((L : ℝ) ^ (Fintype.card ι * (K - i))) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [← hcoord, hcov]
  simp only [map_smul, map_sum]
  rw [smul_smul, mul_inv_cancel₀ hpos, one_smul]
  refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
  rw [hf, coe_frameConjInv_apply, ← unitaryConj_apply, hf, hcoord, map_inv]

/-- **At a pure gauge of the trivial field the print's row is ONE unitary times the covariant
row** (NO PRINTED COUNTERPART; the print's line sums are the carrier's block-sum averages, a
READING of `Q_j(U)` of CMP 99 (3.15); the covariant line sums are ANOTHER OBJECT): for every gauge
transformation `u`, every level `i ≤ K`, every field `Y` and every link `c` of level `i`, with
`j = K - i`, `z` the iterated block centre of the site of `c` and `y` the corner of its block,
`L^{d j} Q^B_i(1^u) Y (c) = R(u(z) u(y)⁻¹) (Q_j(R ∘ 1^u) Y)(y, μ)` in the coordinates of a
trace-orthonormal basis, `R` the adjoint representation. The unitary `R(u(z) u(y)⁻¹)` is not
controlled by the plaquettes, which are all `1`. -/
theorem toLp_smul_towerBlockSumAverage_gaugeTransform_one_eq
    (b : Module.Basis κ ℝ (selfAdjoint A)) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {L N K : ℕ} [NeZero L] [NeZero N] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {i : ℕ} (hi : i ≤ K) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ (Fintype.card ι * (K - i))) • WithLp.toLp 2 (fun a ↦ (b.repr
        (towerBlockSumAverage contourFamily
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) i Y c) a :
          ℂ)) =
      (selfAdjoint.adjointColour b τ hτ hb
          (u (levelEmbedN L N K i c.site) * (u (towerCorner L N K i c.site))⁻¹) : 𝔼 →L[ℂ] 𝔼)
        (levelLineSum o L (K - i) (fun l ↦ selfAdjoint.adjointColour b τ hτ hb
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
          (fun r ↦ (b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ)) (towerCorner L N K i c.site) c.dir) := by
  rw [toLp_smul_towerBlockSumAverage_gaugeTransform_one b hτ hb hi u Y c,
    levelLineSum_adjointColour_gaugeTransform_one b hτ hb ho ho' L (K - i) u _ _ c.dir,
    map_mul (selfAdjoint.adjointColour b τ hτ hb), map_inv (selfAdjoint.adjointColour b τ hτ hb),
    coe_unitary_mul_apply, coe_unitary_inv_apply_apply]
  rfl

/-- The complex `2 × 2` matrices. -/
local notation "𝕄" => Matrix (Fin 2) (Fin 2) ℂ

/-- The coordinate space of `𝕄`. -/
local notation "𝔼₂" => EuclideanSpace ℂ (Fin 2 × Fin 2)

/-- The adjoint representation of `𝕄` in its Hermitian coordinates. -/
local notation "𝒜" => selfAdjoint.adjointColour (Matrix.hermitianBasis (n := Fin 2))
  (reTrace (Fin 2)) (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin 2))

open scoped Matrix.Norms.L2Operator in
/-- Said first: a PURE GAUGE of the trivial field (every plaquette `1`), so the datum meets every
plaquette bound and shows nothing at curvature; ONE row at a time; `d = 2`,
`L = 2`, depth one (`K = 1`, `i = 0`), every coarsest side `N`; the ROW NORMS agree, so it shows
nothing against a comparison of the energies. NO PRINTED COUNTERPART: the print's line sums are
the carrier's block-sum averages (a READING of `Q_j(U)` of CMP 99 (1985), 389, (3.15)); the
covariant line sums are ANOTHER OBJECT.

**At a pure gauge the print's row is minus the covariant row**: at the complex `2 × 2` matrices
with the `L²` operator norm, the Hermitian coordinates and `τ = re tr`, for the unitary `w = σ₃`,
the gauge `u(x) = w^{x₀}` on the finest torus `(ℤ/2N)²` of the tower of depth one, the field
`Y(l) = u(l) σ₁ u(l)⋆` and every coarse link `c` of direction `0`:
`4 Q^B_0(1^u) Y (c) = - (Q_1(R ∘ 1^u) Y)(y, 0)` with the covariant row NOT zero, so the two rows
differ by twice the covariant row while every plaquette of `1^u` is `1`; the norms of the rows
agree; and for `Y'(l) = u(l) σ₃ u(l)⋆` the two rows AGREE (`σ₃` commutes with the gauge). -/
theorem exists_pauli_toLp_smul_towerBlockSumAverage_eq_neg_levelLineSum :
    ∃ w : unitary 𝕄, (w : 𝕄) = Matrix.pauli 2 ∧ ∃ X Z : selfAdjoint 𝕄,
      (X : 𝕄) = Matrix.pauli 0 ∧ (Z : 𝕄) = Matrix.pauli 2 ∧
      ∀ (N : ℕ) [NeZero N] (u : (Fin 2 → ZMod (towerSize 2 N 1)) → unitary 𝕄),
        (∀ x, u x = w ^ (x 0).val) →
      ∀ Y Y' : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) → selfAdjoint 𝕄,
        (∀ l, Y l = selfAdjoint.unitaryConjLinear (u l.site) X) →
        (∀ l, Y' l = selfAdjoint.unitaryConjLinear (u l.site) Z) →
      ∀ c : LatticeLink (Fin 2 → ZMod (towerSize 2 N 0)) (Fin 2), c.dir = 0 →
        (4 : ℝ) • WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr
            (towerBlockSumAverage contourFamily
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) 0 Y c)
              a : ℂ)) =
          -levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
            (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
            (towerCorner 2 N 1 0 c.site) 0 ∧
        levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
            (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
            (towerCorner 2 N 1 0 c.site) 0 ≠ 0 ∧
        ‖(4 : ℝ) • WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr
            (towerBlockSumAverage contourFamily
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) 0 Y c)
              a : ℂ))‖ =
          ‖levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
            (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
            (towerCorner 2 N 1 0 c.site) 0‖ ∧
        (4 : ℝ) • WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr
            (towerBlockSumAverage contourFamily
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) 0 Y' c)
              a : ℂ)) =
          levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
            (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Y' ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
            (towerCorner 2 N 1 0 c.site) 0 ∧
        ∀ p : LatticePlaquette (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2),
          plaquetteHolonomy (Pi.single · 1)
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) p = 1 := by
  have hs2 : star (Matrix.pauli 2) = Matrix.pauli 2 := by
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.isHermitian_pauli 2).eq
  have hs0 : star (Matrix.pauli 0) = Matrix.pauli 0 := by
    rw [Matrix.star_eq_conjTranspose]
    exact (Matrix.isHermitian_pauli 0).eq
  have hw : Matrix.pauli 2 ∈ unitary 𝕄 :=
    Unitary.mem_iff.2 ⟨by rw [hs2, Matrix.pauli_mul_self], by rw [hs2, Matrix.pauli_mul_self]⟩
  refine ⟨⟨Matrix.pauli 2, hw⟩, rfl, ⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩,
    ⟨Matrix.pauli 2, selfAdjoint.mem_iff.2 hs2⟩, rfl, rfl, ?_⟩
  intro N _ u hu Y Y' hY hY' c hc
  obtain ⟨f, -, -, hcoord⟩ := selfAdjoint.exists_continuousLinearMap_eq_repr
    (Matrix.hermitianBasis (n := Fin 2)) (τ := reTrace (Fin 2)) (reTrace_hermitianBasis_mul (Fin 2))
  have ho : ([0, 1] : List (Fin 2)).Nodup := by decide
  have ho' : ∀ μ : Fin 2, μ ∈ ([0, 1] : List (Fin 2)) := by decide
  -- the iterated block centre is one step from the corner along every axis
  have hzc : levelEmbedN 2 N 1 0 c.site = torusBlockCenter 2 (towerSize 2 N 0) c.site := by
    rw [← levelEmbedN_succ_torusBlockCenter (L := 2) (N := N) (K := 1) zero_lt_one c.site]
    exact congrFun (levelEmbedN_self_eq_id (ι := Fin 2) (L := 2) (N := N) (K := 1)) _
  have hz : (levelEmbedN 2 N 1 0 c.site 0).val = (towerCorner 2 N 1 0 c.site 0).val + 1 := by
    have h1 : (levelEmbedN 2 N 1 0 c.site 0).val = 2 * (c.site 0).val + 2 / 2 := by
      rw [hzc]
      exact val_torusBlockCenter c.site 0
    rw [h1, val_towerCorner zero_le_one, Nat.sub_zero, pow_one]
    omega
  have hzw : u (levelEmbedN 2 N 1 0 c.site) * (u (towerCorner 2 N 1 0 c.site))⁻¹ =
      ⟨Matrix.pauli 2, hw⟩ := by
    rw [hu, hu, hz, pow_succ', mul_inv_cancel_right]
  have h4 : ((2 : ℕ) : ℝ) ^ (Fintype.card (Fin 2) * (1 - 0)) = 4 := by norm_num
  -- the rows at a field `u V u⋆`: the print's row is `R(w)` of the covariant row, and the
  -- covariant row is `R(u(y))` of the line sums of the constant coordinates of `V`
  have hrow : ∀ (V : selfAdjoint 𝕄)
      (Yv : LatticeLink (Fin 2 → ZMod (towerSize 2 N 1)) (Fin 2) → selfAdjoint 𝕄),
      (∀ l, Yv l = selfAdjoint.unitaryConjLinear (u l.site) V) →
      (4 : ℝ) • WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr
          (towerBlockSumAverage contourFamily
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) 0 Yv c)
            a : ℂ)) =
        (𝒜 ⟨Matrix.pauli 2, hw⟩ : 𝔼₂ →L[ℂ] 𝔼₂)
          (levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
              (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
            (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Yv ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
            (towerCorner 2 N 1 0 c.site) 0) ∧
      levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
          (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Yv ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
          (towerCorner 2 N 1 0 c.site) 0 =
        (𝒜 (u (towerCorner 2 N 1 0 c.site)) : 𝔼₂ →L[ℂ] 𝔼₂)
          (∑ x ∈ univ.filter (fun x ↦ blockCorner 2 1 x = towerCorner 2 N 1 0 c.site),
            ∑ t ∈ range (2 ^ 1),
              WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr V a : ℂ))) := by
    intro V Yv hYv
    refine ⟨?_, ?_⟩
    · have h := toLp_smul_towerBlockSumAverage_gaugeTransform_one_eq
        (Matrix.hermitianBasis (n := Fin 2)) (fun x y ↦ reTrace_mul_comm x y)
        (reTrace_hermitianBasis_mul (Fin 2)) ho ho' zero_le_one u Yv c
      rw [hzw, hc, h4] at h
      exact h
    · rw [levelLineSum_adjointColour_gaugeTransform_one (Matrix.hermitianBasis (n := Fin 2))
        (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin 2)) ho ho' 2 1 u]
      congr 1
      refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
      simp only [euclideanField, hYv]
      rw [← selfAdjoint.adjointColour_toLp (Matrix.hermitianBasis (n := Fin 2))
        (fun x y ↦ reTrace_mul_comm x y) (reTrace_hermitianBasis_mul (Fin 2)),
        coe_unitary_inv_apply_apply]
  -- the conjugation by `σ₃`
  have hconjX : selfAdjoint.unitaryConjLinear ⟨Matrix.pauli 2, hw⟩
      (⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩ : selfAdjoint 𝕄) =
      -⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩ := by
    apply Subtype.ext
    have hac : Matrix.pauli 2 * Matrix.pauli 0 + Matrix.pauli 0 * Matrix.pauli 2 = 0 := by
      simpa using Matrix.pauli_mul_add_pauli_mul 2 0
    have h20 : Matrix.pauli 2 * Matrix.pauli 0 = -(Matrix.pauli 0 * Matrix.pauli 2) :=
      eq_neg_of_add_eq_zero_left hac
    rw [selfAdjoint.coe_unitaryConjLinear_apply, NegMemClass.coe_neg]
    change Matrix.pauli 2 * Matrix.pauli 0 * star (Matrix.pauli 2) = -Matrix.pauli 0
    rw [hs2, h20, neg_mul, mul_assoc, Matrix.pauli_mul_self, mul_one]
  have hconjZ : selfAdjoint.unitaryConjLinear ⟨Matrix.pauli 2, hw⟩
      (⟨Matrix.pauli 2, selfAdjoint.mem_iff.2 hs2⟩ : selfAdjoint 𝕄) =
      ⟨Matrix.pauli 2, selfAdjoint.mem_iff.2 hs2⟩ := by
    apply Subtype.ext
    rw [selfAdjoint.coe_unitaryConjLinear_apply]
    change Matrix.pauli 2 * Matrix.pauli 2 * star (Matrix.pauli 2) = Matrix.pauli 2
    rw [hs2, Matrix.pauli_mul_self, one_mul]
  -- `σ₃` commutes with the gauge at the corner
  have hcomm : (⟨Matrix.pauli 2, hw⟩ : unitary 𝕄) * u (towerCorner 2 N 1 0 c.site) =
      u (towerCorner 2 N 1 0 c.site) * ⟨Matrix.pauli 2, hw⟩ := by
    rw [hu]
    exact (Commute.self_pow _ _).eq
  have hAd : ∀ S : EuclideanSpace ℂ (Fin 2 × Fin 2),
      (𝒜 ⟨Matrix.pauli 2, hw⟩ : 𝔼₂ →L[ℂ] 𝔼₂)
        ((𝒜 (u (towerCorner 2 N 1 0 c.site)) : 𝔼₂ →L[ℂ] 𝔼₂) S) =
      (𝒜 (u (towerCorner 2 N 1 0 c.site)) : 𝔼₂ →L[ℂ] 𝔼₂)
        ((𝒜 ⟨Matrix.pauli 2, hw⟩ : 𝔼₂ →L[ℂ] 𝔼₂) S) := by
    intro S
    have h := congrArg (fun g ↦ ((𝒜 g : unitary (𝔼₂ →L[ℂ] 𝔼₂)) : 𝔼₂ →L[ℂ] 𝔼₂) S) hcomm
    simpa only [map_mul, coe_unitary_mul_apply] using h
  obtain ⟨hpX, hcX⟩ := hrow _ Y hY
  obtain ⟨hpZ, hcZ⟩ := hrow _ Y' hY'
  set S : EuclideanSpace ℂ (Fin 2 × Fin 2) :=
    ∑ x ∈ univ.filter (fun x ↦ blockCorner 2 1 x = towerCorner 2 N 1 0 c.site),
      ∑ t ∈ range (2 ^ 1), WithLp.toLp 2 (fun a ↦
        ((Matrix.hermitianBasis (n := Fin 2)).repr (⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩ :
          selfAdjoint 𝕄) a : ℂ)) with hSdef
  have hwS : (𝒜 ⟨Matrix.pauli 2, hw⟩ : 𝔼₂ →L[ℂ] 𝔼₂) S = -S := by
    rw [hSdef, map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [map_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [selfAdjoint.adjointColour_toLp, hconjX, ← hcoord, ← hcoord, NegMemClass.coe_neg, map_neg]
  have hS : S ≠ 0 := by
    intro h0
    have hmem : towerCorner 2 N 1 0 c.site ∈
        univ.filter (fun x ↦ blockCorner 2 1 x = towerCorner 2 N 1 0 c.site) :=
      mem_filter.2 ⟨mem_univ _, blockCorner_towerCorner zero_le_one c.site⟩
    have hcard : (univ.filter (fun x ↦ blockCorner 2 1 x =
        towerCorner 2 N 1 0 c.site)).card ≠ 0 := card_ne_zero_of_mem hmem
    rw [hSdef, sum_const, sum_const, card_range, smul_smul, ← Nat.cast_smul_eq_nsmul ℂ] at h0
    have hx0 : (WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr
        (⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩ : selfAdjoint 𝕄) a : ℂ)) :
          EuclideanSpace ℂ (Fin 2 × Fin 2)) ≠ 0 := by
      intro hx
      have hX0 : (⟨Matrix.pauli 0, selfAdjoint.mem_iff.2 hs0⟩ : selfAdjoint 𝕄) = 0 := by
        apply (Matrix.hermitianBasis (n := Fin 2)).repr.injective
        ext a
        have ha := congrArg (fun v : EuclideanSpace ℂ (Fin 2 × Fin 2) ↦ v a) hx
        simpa using ha
      have h01 := congrArg (fun M : selfAdjoint 𝕄 ↦ (M : 𝕄) 0 1) hX0
      simp [Matrix.pauli] at h01
    exact smul_ne_zero (Nat.cast_ne_zero.2 (Nat.mul_ne_zero hcard (by norm_num))) hx0 h0
  have hcov : levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
      (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
      (towerCorner 2 N 1 0 c.site) 0 =
      (𝒜 (u (towerCorner 2 N 1 0 c.site)) : 𝔼₂ →L[ℂ] 𝔼₂) S :=
    hcX
  have hneg : (4 : ℝ) • WithLp.toLp 2 (fun a ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr
      (towerBlockSumAverage contourFamily
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1) 0 Y c)
        a : ℂ)) =
      -levelLineSum [0, 1] 2 1 (fun l ↦ 𝒜
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 l))
        (fun r ↦ ((Matrix.hermitianBasis (n := Fin 2)).repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℂ))
        (towerCorner 2 N 1 0 c.site) 0 := by
    rw [hpX, hcov, hAd S, hwS, map_neg]
  refine ⟨hneg, ?_, ?_, ?_, ?_⟩
  · rw [hcov]
    intro h0
    apply hS
    have := congrArg (fun v ↦ (((𝒜 (u (towerCorner 2 N 1 0 c.site)))⁻¹ :
      unitary (𝔼₂ →L[ℂ] 𝔼₂)) : 𝔼₂ →L[ℂ] 𝔼₂) v) h0
    simpa [coe_unitary_inv_apply_apply] using this
  · rw [hneg, norm_neg]
  · rw [hpZ, hcZ, hAd]
    congr 1
    rw [map_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [selfAdjoint.adjointColour_toLp, hconjZ]
  · intro p
    rw [plaquetteHolonomy_gaugeTransform]
    simp [plaquetteHolonomy, squareHolonomy]

end LatticeGauge.Multiscale
