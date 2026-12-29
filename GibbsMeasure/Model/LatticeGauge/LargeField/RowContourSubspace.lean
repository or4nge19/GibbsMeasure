/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.TraceBasisExists
public import GibbsMeasure.Model.LatticeGauge.LargeField.ColourInclusion
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatCurlUnbounded
public import GibbsMeasure.Model.LatticeGauge.LevelBondAverageMatrix
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrameSubspace
public import GibbsMeasure.Model.LatticeGauge.MultiscaleRowContourColour

/-!
# The rows of the averages on a colour subspace

T. Bałaban, CMP 99 (1985), 389, imposes the averages (3.15) on fields with values in the Lie
algebra `𝔤` of a compact group `G ⊂ U(N)` ((3.110), p. 417). For a real subspace `𝔤` of the
self-adjoint elements which is invariant under the conjugations, the matrix of the averages in the
trace coordinates of an orthonormal basis `b` of `𝔤` is a block of the matrix in an adapted
orthonormal basis of all self-adjoint elements. The six properties of the rows pass to this block:
`exists_towerBlockSumAverage_rows_subrepresentation`. The unitary of the comparison (2) is the
colour of `𝔤` at an element of `unitary A`, which is what makes it reducible to the block. The
gauge kernel of (4) is the tower average of the field represented by the colour of `𝔤`, and its
coarse operator is inverted on `𝔤` itself.
-/

@[expose] public section

open Finset Matrix Function
open scoped Real

namespace LatticeGauge.Multiscale

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {𝔤 : Submodule ℝ A}
  [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) {τ : A →L[ℝ] ℝ}
  (hτ : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b hτ hb

open scoped Matrix.Norms.L2Operator in
/-- **The rows of the averages on a colour subspace at small plaquettes, every `L ≥ 2`**: the
subspace `𝔤` of the self-adjoint elements is invariant under the conjugations, `b` is a basis of
`𝔤` orthonormal for the trace form `τ (x y)`, which is definite on the self-adjoint elements. There
are `K_Q, C_Ξ ≥ 0` and, for every `q > 0`, constants `α₁ > 0`, `ϱ₂`, `ν₁`, all bound before the
volume, the depth, the geometry and the background, such that the matrix `Q` of the trace
coordinates of the block-sum averages of `𝔤`-valued fields on the bonds of the levels satisfies: (1)
the colour block of `Q` at `(c, x)` is `0` beyond the distance `R L^{j(c)}`, `R = 2 (d + 1) L`; (2)
for every bond `c` there is `u : unitary A` with
`‖(Q v)_c - ρ(u) (Q^m v)_c‖² ≤ q² (L^{j(c)})^{d+2} ∑_{dist(x, y_c) ≤ R L^{j(c)}} ‖v(x)‖²`, `ρ` the
colour of `𝔤` and `Q^m` the covariant line sums at `ρ(W)`; (3) every colour block on the row of `c`
has norm at most `K_Q L^{j(c)}`; (4) `Q₁ D G' R = 0`, `G'` the inverse of the multiscale operator
and `R` the Landau projection of the cell averages of the field represented by `ρ`, at the penalty
`a`; (5), (6) the matrix of the trace coordinates of the second jets of the rows at a multiplier of
size `B_φ L^{d j(c)} / L^{4 j(c)}` is bounded by `C_Ξ B_φ ℓ(x)⁻²` and is Hermitian for a real
multiplier. The averages of a `𝔤`-valued field are not assumed to be `𝔤`-valued. The rows of `Q` are
the averages times `L^{d j}` (`levelBondAverageMatrix`), and the invariance of `𝔤` under all
unitaries is more than that under a gauge group with Lie algebra `𝔤`. -/
theorem exists_towerBlockSumAverage_rows_subrepresentation [Nonempty ι] [FiniteDimensional ℂ A]
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ KQ CΞ : ℝ, 0 ≤ KQ ∧ 0 ≤ CΞ ∧ ∀ q : ℝ, 0 < q → ∃ α₁ ϱ₂ : ℝ, ∃ ν₁ : ℕ, 0 < α₁ ∧
    ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ν₁ ≤ N →
    ∀ ϱ : ℝ, ϱ₂ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
    ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α₁ / layerScale L k Ω p.site ^ 2) →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τ h𝔤 W k Ω →
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ) <
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) →
        (Matrix.of fun i i' : κ ↦ Q (c, i) (x, i')) = 0) ∧
      (∀ c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω,
        ∃ u : unitary A, ∀ v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
            (ρ𝔤 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
              (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω
                (fun l ↦ ρ𝔤 (W l)) *ᵥ v) (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
              ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N K)) × ι ↦
                ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
                  (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2) ∧
      (∀ (c : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω)
          (x : (ι → ZMod (towerSize L N K)) × ι),
        ‖(Matrix.of fun i i' : κ ↦ Q (c, i) (x, i'))‖ ≤ KQ * (L : ℝ) ^ (c.1.1.1 : ℕ)) ∧
      Q.submatrix id (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _) *
        (torusDiffMatrix (fun e ↦ ρ𝔤 (W e))).submatrix
          (Subtype.val : BondOn (univ : Finset (ι → ZMod (towerSize L N K))) κ → _)
          (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
            x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
        (multiscaleOperatorOn univ L k Ω (fun e ↦ ρ𝔤 (W e))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤))
            a)⁻¹ *
        multiscaleLandauProjection univ L k Ω (fun e ↦ ρ𝔤 (W e))
          (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤))
            a = 0 ∧
      (∀ (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) (Bφ : ℝ),
        0 ≤ Bφ → (∀ c i, ‖φm c i‖ ≤ Bφ * (((L : ℝ) ^ Fintype.card ι) ^ (c.1.1.1 : ℕ) /
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)) →
        ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (x : (ι → ZMod (towerSize L N K)) × ι),
          ‖euclideanField ((Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((τ ((b i : A) * (fderiv ℝ (fun Yf : FineField ι A L N K ↦
              fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                  0 (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
                    (Pi.single ⟨q.1.1, q.1.2⟩ (Submodule.inclusion h𝔤 (b q.2))) :
                      selfAdjoint A)) : ℝ) : ℂ)) *ᵥ v) x‖ ≤
            CΞ * Bφ / layerScale L k Ω x.1 ^ 2 *
              ⨆ b' : {b' : (ι → ZMod (towerSize L N K)) × ι // ((SimpleGraph.addCayley (Set.range
                fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist b'.1 x.1 : ℝ) ≤
                  ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) * layerScale L k Ω x.1},
                ‖euclideanField v b'.1‖) ∧
      ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ,
        (∀ c i, star (φm c i) = φm c i) →
          (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            ∑ c, ∑ i : κ, φm c i * ((τ ((b i : A) * (fderiv ℝ (fun Yf : FineField ι A L N K ↦
              fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
                (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                  0 (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
                    (Pi.single ⟨q.1.1, q.1.2⟩ (Submodule.inclusion h𝔤 (b q.2))) :
                      selfAdjoint A)) : ℝ) : ℂ)).IsHermitian := by
  obtain ⟨η, _, _, B, hB⟩ := selfAdjoint.exists_basis_of_trace_mul_self_pos hτ hτ0
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B) (τ := τ) h𝔤 hb hB
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  obtain ⟨KQ, CΞ, hKQ, hCΞ, HA⟩ :=
    exists_towerLevelLineSum_rows_adjointColour (ι := ι) B₁ hτ hB' hL
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame_subrepresentation (ι := ι) b hτ hb hL ha
  have hg : 0 ≤ gaugeAverageConst (Fintype.card ι) := by unfold gaugeAverageConst; positivity
  obtain ⟨B₀, β, ϱ₀, ε₂, -, -, hε₂, HK⟩ := hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁
    (by positivity) (Cρ := 4 * ∑ i, ∑ j, ‖τ‖ * ‖(b i : A)‖ * ‖(b j : A)‖) (by positivity)
    (fun u ↦ Unitary.norm_toEuclideanUnitary_restrict_conjRep_sub_one_le_mul_norm b hτ hb
      (Submodule.IsUnitaryConjInvariant.le_comap u)) hL ha
  refine ⟨KQ, CΞ, hKQ, hCΞ, fun q hq ↦ ?_⟩
  obtain ⟨α₁, ϱ₂, ν₁, hα₁, H⟩ := HA q hq
  refine ⟨min α₁ ε₂, max ϱ₂ ϱ₀, ν₁, lt_min hα₁ hε₂,
    fun N K _ k Ω hgeom hkK hN ϱ hϱ hsep o ho ho' W hW Q hQ ↦ ?_⟩
  obtain ⟨P, hP⟩ : ∃ P : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × η)
      (((ι → ZMod (towerSize L N K)) × ι) × η) ℂ,
      P = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis B₁ K) (levelBasis B₁ (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) := ⟨_, rfl⟩
  obtain ⟨H1, H2, H3, H4, H5, H6⟩ := H N K k Ω hgeom hkK hN ϱ ((le_max_left _ _).trans hϱ) hsep
    o ho ho' W (fun p ↦ (hW p).trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (sq_nonneg _))) P hP
  -- the inclusion of the colours
  have hbe (i : κ) : B₁ (e i) = Submodule.inclusion h𝔤 (b i) := Subtype.ext (he i)
  have hrepr (x : selfAdjoint A) (i : κ) : B₁.repr x (e i) = τ ((b i : A) * x) :=
    (selfAdjoint.repr_eq_trace_mul B₁ hB' x (e i)).trans
      (congrArg (fun y : A ↦ τ (y * x)) (he i))
  have hQP (c) (i : κ) (x) (i' : κ) : Q (c, i) (x, i') = P (c, e i) (x, e i') := by
    simp only [hQ, levelBondAverageMatrix, hP, of_apply,
      LinearMap.toMatrix_apply, levelBasis_repr_apply,
      levelBasis_apply, hbe, hrepr]
  have hj : Injective (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (p.1, e p.2)) := by
    rintro ⟨x, a⟩ ⟨y, b⟩
    simp
  let J := LinearIsometry.piLpExtendByZero 2 ℂ ℂ e
  have hJ (u : unitary A) (v : EuclideanSpace ℂ κ) :
      (selfAdjoint.adjointColour B₁ τ hτ hB' u :
        EuclideanSpace ℂ η →L[ℂ] EuclideanSpace ℂ η) (J v) =
        J ((ρ𝔤 u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) v) :=
    adjointColour_piLpExtendByZero b B₁ e he hτ hb hB' u
      (Submodule.IsUnitaryConjInvariant.le_comap u) v
  have hJe (v : EuclideanSpace ℂ κ) (i : κ) : J v (e i) = v i := by
    simp only [J, LinearIsometry.piLpExtendByZero_apply_ofLp, e.injective.extend_apply]
  have hres (T : EuclideanSpace ℂ η) (z : EuclideanSpace ℂ κ) (hz : ∀ i, z i = T (e i)) :
      ‖z‖ ≤ ‖T‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    simp only [hz]
    rw [← Finset.sum_map univ e (fun j ↦ ‖T j‖ ^ 2)]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
  have hQv (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (c) (i : κ) : (Q *ᵥ v) (c, i) =
      (P *ᵥ extend (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (p.1, e p.2)) v 0)
        (c, e i) := by
    rw [show Q = P.submatrix (fun r ↦ (r.1, e r.2)) (fun p ↦ (p.1, e p.2)) from
      Matrix.ext fun r p ↦ hQP r.1 r.2 p.1 p.2, submatrix_mulVec_eq_mulVec_extend hj]
  -- the second jets on `𝔤` are a block of those on all self-adjoint elements
  have hΞ (T : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω →
      FineField ι A L N K →L[ℝ] FineField ι A L N K →L[ℝ] selfAdjoint A)
      (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω → κ → ℂ) :
      (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ ∑ c, ∑ i : κ, φm c i *
        ((τ ((b i : A) * (T c (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
          (Pi.single ⟨q.1.1, q.1.2⟩ (Submodule.inclusion h𝔤 (b q.2))) : selfAdjoint A)) : ℝ) :
            ℂ)) =
      (Matrix.of fun p q : ((ι → ZMod (towerSize L N K)) × ι) × η ↦ ∑ c, ∑ i : η,
        extend e (φm c) 0 i * ((B₁.repr (T c (Pi.single ⟨p.1.1, p.1.2⟩ (B₁ p.2))
          (Pi.single ⟨q.1.1, q.1.2⟩ (B₁ q.2))) i : ℝ) : ℂ)).submatrix
            (fun p ↦ (p.1, e p.2)) (fun p ↦ (p.1, e p.2)) := by
    ext p q
    simp only [of_apply, submatrix_apply, hbe]
    refine Finset.sum_congr rfl fun c _ ↦ Fintype.sum_of_injective e e.injective _ _ ?_ ?_
    · intro i hi
      rw [extend_apply' _ _ _ hi, Pi.zero_apply, zero_mul]
    · intro i
      rw [e.injective.extend_apply, hrepr]
  refine ⟨fun c x hx ↦ ?_, fun c ↦ ?_, fun c x ↦ ?_, ?_, fun φm Bφ hBφ hφ v x ↦ ?_,
    fun φm hreal ↦ ?_⟩
  · ext i i'
    exact (hQP c i x i').trans (congrFun (congrFun (H1 c x hx) (e i)) (e i'))
  · obtain ⟨u, hu⟩ := H2 c
    refine ⟨u, fun v ↦ ?_⟩
    have h := hu (extend (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (p.1, e p.2)) v 0)
    simp only [norm_euclideanField_extend] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) (hres _ _ fun i ↦ ?_) 2).trans h
    have hs : WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω
        (fun l ↦ selfAdjoint.adjointColour B₁ τ hτ hB' (W l)) *ᵥ extend
          (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (p.1, e p.2)) v 0) (c, i)) =
        J (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω
          (fun l ↦ ρ𝔤 (W l)) *ᵥ v) (c, i))) := by
      simp only [levelLineSumMatrix_mulVec]
      exact levelLineSum_of_intertwines J.toLinearMap hJ o L c.1.1.1 W
        (euclideanField_extend e v) c.1.1.2 c.1.2
    rw [hs, hJ, PiLp.sub_apply, PiLp.sub_apply, hJe]
    exact congrArg (· - _) (hQv v c i)
  · refine le_trans (le_of_eq ?_) ((l2_opNorm_submatrix_le
      (Matrix.of fun i i' : η ↦ P (c, i) (x, i')) e.injective e.injective).trans (H3 c x))
    exact congrArg norm (Matrix.ext fun i i' ↦ hQP c i x i')
  · -- the columns of `G' R` have cell averages zero, before and after the inclusion
    have hK := (HK N K k Ω hgeom hkK (Nat.zero_le _) (fun j h1 h2 x hx y hy ↦
      (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hϱ) (by positivity)).trans_lt
        (hsep j h1 h2 x hx y hy)) o ho ho' contourFamily isContourChoice_contourFamily W
      (min α₁ ε₂) (lt_min hα₁ hε₂).le (min_le_right _ _) hW univ (fun x _ ↦ mem_univ x)).1
    have h0 := averageOn_mul_inv_multiscaleOperatorOn_mul_multiscaleLandauProjection univ
      (fun e ↦ ρ𝔤 (W e)) (cellKernelMatrix L k Ω
        (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) a hK
    refine Matrix.ext_iff_mulVec.2 fun w ↦ ?_
    have hz := congrArg (· *ᵥ w) h0
    simp only [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec] at hz ⊢
    generalize (multiscaleOperatorOn univ L k Ω (fun e ↦ ρ𝔤 (W e)) (cellKernelMatrix L k Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)) a)⁻¹ *ᵥ _ = z at hz ⊢
    let z₀ : (ι → ZMod (towerSize L N K)) × κ → ℂ := fun p ↦ z ⟨p, mem_univ _⟩
    let z₁ := extend (fun p : (ι → ZMod (towerSize L N K)) × κ ↦ (p.1, e p.2)) z₀ 0
    have hz₁ (x) : euclideanField z₁ x = J.toLinearMap (euclideanField z₀ x) :=
      euclideanField_extend e z₀ x
    have hzero : averageOn univ L k Ω (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
        contourFamily k Ω W c z (selfAdjoint.adjointColour B₁ τ hτ hB'))) *ᵥ
          (fun y ↦ z₁ y.1) = 0 := by
      funext r
      rw [averageOn, submatrix_val_mulVec_of_forall (fun _ ↦ mem_univ _)]
      have h := cellKernelMatrix_mulVec_of_intertwines (L := L) (k := k) (Ω := Ω) J.toLinearMap
        (M := fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z ρ𝔤)
        (M' := fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z
          (selfAdjoint.adjointColour B₁ τ hτ hB'))
        (fun c x v ↦ contourFrame_apply_of_intertwines J.toLinearMap hJ contourFamily W _ x v)
        hz₁ r.1.1
      have h' : euclideanField (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K
          contourFamily k Ω W c z ρ𝔤) *ᵥ z₀) r.1.1 = 0 := by
        ext i
        have := congrFun hz ⟨(r.1.1, i), r.2⟩
        rw [averageOn, submatrix_val_mulVec_of_forall (fun _ ↦ mem_univ _)] at this
        exact this
      rw [h', map_zero] at h
      exact congrFun (congrArg WithLp.ofLp h) r.1.2
    have h4 := H4 _ hzero
    rw [submatrix_id_bondOn_univ_mulVec] at h4 ⊢
    funext r
    refine (hQv _ r.1 r.2).trans (Eq.trans ?_ (congrFun h4 (r.1, e r.2)))
    refine congrArg (fun y ↦ (P *ᵥ y) (r.1, e r.2)) (funext fun p ↦ ?_)
    have hd := torusDiffMatrix_mulVec_of_intertwines J.toLinearMap (fun l v ↦ hJ (W l) v) hz₁ p.1
    simp only [submatrix_val_mulVec_of_forall (fun _ ↦ mem_univ _)]
    exact congrFun (congrArg WithLp.ofLp
      ((euclideanField_extend e (torusDiffMatrix (fun l ↦ ρ𝔤 (W l)) *ᵥ z₀) p.1).trans hd.symm)) p.2
  · have h := H5 (fun c ↦ extend e (φm c) 0) Bφ hBφ (fun c i ↦ ?_)
      (extend (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (p.1, e p.2)) v 0) x
    · simp only [norm_euclideanField_extend] at h
      refine (hres _ _ fun i ↦ ?_).trans h
      exact (congrFun (congrArg (· *ᵥ v) (hΞ _ φm)) (x, i)).trans
        (congrFun (submatrix_mulVec_eq_mulVec_extend hj _ _ v) (x, i))
    · by_cases hi : i ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hi
        rw [e.injective.extend_apply]
        exact hφ c i
      · rw [extend_apply' _ _ _ hi, Pi.zero_apply, norm_zero]
        positivity
  · refine (congrArg Matrix.IsHermitian (hΞ _ φm)).mpr
      ((H6 (fun c ↦ extend e (φm c) 0) fun c i ↦ ?_).submatrix _)
    by_cases hi : i ∈ Set.range e
    · obtain ⟨i, rfl⟩ := hi
      rw [e.injective.extend_apply, hreal]
    · rw [extend_apply' _ _ _ hi, Pi.zero_apply, star_zero]

end LatticeGauge.Multiscale
