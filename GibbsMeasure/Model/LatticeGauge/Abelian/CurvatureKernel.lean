/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockCoercive
public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.CondExpLinear
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.Periodise
public import GibbsMeasure.Model.LatticeGauge.TorusMirror
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order

/-!
# The Gaussian curvature kernel of the averaged Maxwell field

On the torus `(ℤ/L^s N)^ι`, consider the Maxwell Gaussian `exp (-(1/2) ‖curl A‖²)`
(`curlMatrix`) on the fields modulo gauge and harmonic modes; its plaquette field `F = curl 𝒜` is
the standard Gaussian on the subspace `V = range curl` of the plaquette space (`EuclideanSpace`).
Modulo the coarse gauge and harmonic modes the `s`-fold block average `Q = iterBlockAverage s`
is its coarse curl `curl Q 𝒜`, a linear function of `F` with kernel in `V` the space `K` of the
curls of the fine fields whose average has zero curl (`averageNullCurls`), so that by Gaussian
conditioning `F_B = curl 𝔼[𝒜 | Q 𝒜] = P_W F` with `W = V ⊓ Kᗮ` (`averageCurls`), of covariance the
Gram matrix of the projected unit vectors (`G(p, p') = ⟪P_W e_p, P_W e_{p'}⟫ = ⟪e_p, P_W e_{p'}⟫`,
`averageCurlCovariance_apply`). This file defines `G` by this formula (`averageCurlCovariance`)
and proves the identification: for the Maxwell curvature `F = P_V X`, `X` the standard Gaussian
(covariance `P_V = P_ex`), `𝔼[F | curl Q 𝒜] = P_W X` almost surely (`condExp_maxwellCurvature`,
through `coarseCurvatureMap`, `orthogonal_ker_coarseCurvatureMap`, and the Gaussian theorem
`ProbabilityTheory.condExp_comp_comap_stdGaussian`), and `𝔼[F_B(p) F_B(p')] = G(p, p')`
(`integral_condExp_maxwellCurvature_mul`). The conditioning is on the coarse curvature of the
average, the gauge-invariant content of [Y] Def 8.1 (3): there `A_B = 𝔼[𝒜 | B]` is the minimiser
of CMP95 (1.19), whose curvature depends on `B` through its coarse curvature only.

**The average.** `iterBlockAverage` is the composite of `s` linearised double-contour averages
of the carrier (blocks `L z + [0, L)^ι`, contours from the block centre `L z + ⌊L/2⌋`, the
symmetric averages of CMP109 (0.10)–(0.12) for odd `L`). [Y] Def 8.1 uses instead the
linearised average `Q_{k₀}` of CMP95 (1.18): straight lines over the corner blocks
`B^{k₀}(y) = y + [0, L^{k₀})^ι`.
The two have the same coarse curls, so the same `averageNullCurls`, hence the same kernel
(`averageNullCurls_eq_lineAverage`): the double-contour average is the straight-line average up
to a coarse gradient (`iterBlockAverage_eq_iterLineAverage_sub_gradient`), `s` straight-line
averages of side `L` are one of side `L^s` (`iterLineAverage_eq_torusLineAverage_pow`), and the
blocks of `torusLineAverage (L^s) N` are the corner blocks `L^s z + [0, L^s)^ι` of CMP95 (1.6).
`torusLineAverage (L^s)` is `L^s Q_s` (CMP95 normalises by `L^{-s(d+1)}`, the carrier by
`L^{-sd}`); the kernel of `curl ∘ Q` does not see the normalisation. The corner lattice is
`L^s ℤ^ι` in the labels `[0, M)^ι` of the torus, whose sites sit at `ε (x + ½)` (`torusBarycentre`).

* `curvatureKernelOf L N s ε f₁ f₂ = ∑_{p, p'} f₁ (x p) f₂ (x p') G(p, p')²`, `x p` the plaquette
  barycentre at spacing `ε` (`torusBarycentre`, sites at `ε (x + ½)` as in `rectBarycentre`);
* `curvatureKernel L m K s f₁ f₂`: **the kernel `𝒦_{K,s}` of [Y] Def 8.1** (`def-background-kernel`,
  eq-background-kernel-2), the kernel `𝒦⋆_s` of (3.1:eq-main-3): on the bare torus
  `(ℤ/2 L^{m+K})⁴` at spacing `L^{-K}`, the `k₀ = K - s` averages down to the torus
  `(ℤ/2 L^{m+s})⁴` of spacing `L^{-s}`, for `s ≤ K`. [Y] Def 8.1 evaluates `f₁`, `f₂` at the
  attachment point `x_p` (the base site) of `p`, Thm 3.1 (iv) at the barycentre `x(p)`; the kernel
  here uses the barycentre; the two differ by `ε (e_μ + e_ν) / 2`, `ε = L^{-K}`.

API: symmetry (`curvatureKernelOf_comm`), bilinearity (`curvatureKernelOf_add_left`,
`curvatureKernelOf_smul_left`, and on the right by symmetry), positivity:
`curvatureKernelOf_nonneg` (for nonnegative `f₁`, `f₂`, the sense of the bounds
`c_𝒦 b₁ b₂ ≤ 𝒦` of `curvatureTwoPoint_relative`) and `curvatureKernelOf_self_nonneg`
(`𝒦(f, f) ≥ 0` for every `f`: `G ⊙ G` is positive semidefinite by the Schur product theorem,
`Matrix.PosSemidef.hadamard`, `G` being a Gram matrix, `Matrix.posSemidef_gram`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Kernel

variable (ι) in
/-- **The plaquette field** of a link field of `(ℤ/M)^ι`: its curl, in the Euclidean space of the
plaquettes. -/
noncomputable def plaquetteField (M : ℕ) [NeZero M] :
    (LatticeLink (ι → ZMod M) ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (LatticePlaquette (ι → ZMod M) ι) :=
  (WithLp.linearEquiv 2 ℝ (LatticePlaquette (ι → ZMod M) ι → ℝ)).symm.toLinearMap ∘ₗ
    curl (Pi.single · 1)

omit [Fintype ι] in
theorem plaquetteField_apply {M : ℕ} [NeZero M] (X : LatticeLink (ι → ZMod M) ι → ℝ)
    (p : LatticePlaquette (ι → ZMod M) ι) :
    plaquetteField ι M X p = curl (Pi.single · 1) X p :=
  rfl

variable (L N s : ℕ) [NeZero L] [NeZero N]

variable (ι) in
/-- **The curls of the fine fields whose `s`-fold average has zero curl**: the kernel, in the
range of the curl, of the coarse curl of the average. -/
noncomputable def averageNullCurls :
    Submodule ℝ (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι)) :=
  (LinearMap.ker ((curl (Pi.single · 1) :
    (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] LatticePlaquette (ι → ZMod N) ι → ℝ) ∘ₗ
      iterBlockAverage L N s)).map (plaquetteField ι (towerSize L N s))

variable (ι) in
/-- **The plaquette fields determined by the average**: `W = range curl ⊓ (averageNullCurls)ᗮ`,
the range of the conditional expectation of the plaquette field given the average. -/
noncomputable def averageCurls :
    Submodule ℝ (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι)) :=
  LinearMap.range (plaquetteField ι (towerSize L N s)) ⊓ (averageNullCurls ι L N s)ᗮ

variable (ι) in
/-- **The covariance of the averaged curvature** `F_B = P_W F`: the Gram matrix of the projections
of the unit vectors onto `W`, `G(p, p') = ⟪P_W e_p, P_W e_{p'}⟫`. -/
noncomputable def averageCurlCovariance :
    Matrix (LatticePlaquette (ι → ZMod (towerSize L N s)) ι)
      (LatticePlaquette (ι → ZMod (towerSize L N s)) ι) ℝ :=
  gram ℝ fun p ↦ (averageCurls ι L N s).starProjection (EuclideanSpace.single p 1)

/-- The covariance is `⟪e_p, P_W e_{p'}⟫`. -/
theorem averageCurlCovariance_apply (p p' : LatticePlaquette (ι → ZMod (towerSize L N s)) ι) :
    averageCurlCovariance ι L N s p p' =
      inner ℝ (EuclideanSpace.single p (1 : ℝ))
        ((averageCurls ι L N s).starProjection (EuclideanSpace.single p' 1)) := by
  rw [averageCurlCovariance, gram_apply, Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)]

theorem averageCurlCovariance_comm (p p' : LatticePlaquette (ι → ZMod (towerSize L N s)) ι) :
    averageCurlCovariance ι L N s p p' = averageCurlCovariance ι L N s p' p := by
  rw [averageCurlCovariance, gram_apply, gram_apply, real_inner_comm]

theorem posSemidef_averageCurlCovariance : (averageCurlCovariance ι L N s).PosSemidef :=
  posSemidef_gram ℝ _

/-- **The barycentre of a plaquette** of `(ℤ/M)^ι` at spacing `ε`, the sites at `ε (x + ½)`: the
point at which the smeared action density reads its test function (`rectBarycentre`,
`torusBarycentre_eq_rectBarycentre`). -/
noncomputable def torusBarycentre {M : ℕ} (ε : ℝ) (p : LatticePlaquette (ι → ZMod M) ι) :
    ι → ℝ :=
  fun ν ↦ ε * ((p.site ν).val + 1 / 2 + ((if ν = p.dir1 then 1 / 2 else 0) +
    (if ν = p.dir2 then 1 / 2 else 0)))

variable (ι) in
/-- **The curvature kernel of the `s`-fold average** at spacing `ε`, on functions of the torus
coordinates: `∑_{p, p'} f₁ (x p) f₂ (x p') G(p, p')²`, `x p = torusBarycentre ε p`. -/
noncomputable def curvatureKernelOf (ε : ℝ) (f₁ f₂ : (ι → ℝ) → ℝ) : ℝ :=
  ∑ p, ∑ p', f₁ (torusBarycentre ε p) * f₂ (torusBarycentre ε p') *
    averageCurlCovariance ι L N s p p' ^ 2

/-- **Symmetry.** -/
theorem curvatureKernelOf_comm (ε : ℝ) (f₁ f₂ : (ι → ℝ) → ℝ) :
    curvatureKernelOf ι L N s ε f₁ f₂ = curvatureKernelOf ι L N s ε f₂ f₁ := by
  rw [curvatureKernelOf, curvatureKernelOf, sum_comm]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun p' _ ↦ ?_
  rw [averageCurlCovariance_comm]
  ring

/-- **Additivity in the first function.** -/
theorem curvatureKernelOf_add_left (ε : ℝ) (f g h : (ι → ℝ) → ℝ) :
    curvatureKernelOf ι L N s ε (f + g) h =
      curvatureKernelOf ι L N s ε f h + curvatureKernelOf ι L N s ε g h := by
  simp only [curvatureKernelOf, Pi.add_apply, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun p' _ ↦ ?_
  ring

/-- **Homogeneity in the first function.** -/
theorem curvatureKernelOf_smul_left (ε c : ℝ) (f h : (ι → ℝ) → ℝ) :
    curvatureKernelOf ι L N s ε (c • f) h = c * curvatureKernelOf ι L N s ε f h := by
  simp only [curvatureKernelOf, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun p' _ ↦ ?_
  ring

/-- **Additivity in the second function.** -/
theorem curvatureKernelOf_add_right (ε : ℝ) (f g h : (ι → ℝ) → ℝ) :
    curvatureKernelOf ι L N s ε f (g + h) =
      curvatureKernelOf ι L N s ε f g + curvatureKernelOf ι L N s ε f h := by
  rw [curvatureKernelOf_comm, curvatureKernelOf_add_left, curvatureKernelOf_comm,
    curvatureKernelOf_comm _ _ _ _ h]

/-- **Homogeneity in the second function.** -/
theorem curvatureKernelOf_smul_right (ε c : ℝ) (f h : (ι → ℝ) → ℝ) :
    curvatureKernelOf ι L N s ε f (c • h) = c * curvatureKernelOf ι L N s ε f h := by
  rw [curvatureKernelOf_comm, curvatureKernelOf_smul_left, curvatureKernelOf_comm]

/-- **Positivity for nonnegative functions**: `𝒦(f₁, f₂) ≥ 0` for `f₁, f₂ ≥ 0`. -/
theorem curvatureKernelOf_nonneg (ε : ℝ) {f₁ f₂ : (ι → ℝ) → ℝ} (h₁ : ∀ x, 0 ≤ f₁ x)
    (h₂ : ∀ x, 0 ≤ f₂ x) : 0 ≤ curvatureKernelOf ι L N s ε f₁ f₂ :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (h₁ _) (h₂ _)) (sq_nonneg _)

/-- **Positivity on the diagonal**: `𝒦(f, f) ≥ 0` for every `f`, the Hadamard square of the Gram
matrix `G` being positive semidefinite (Schur). -/
theorem curvatureKernelOf_self_nonneg (ε : ℝ) (f : (ι → ℝ) → ℝ) :
    0 ≤ curvatureKernelOf ι L N s ε f f := by
  have hG := posSemidef_averageCurlCovariance (ι := ι) L N s
  have hGG := hG.hadamard hG
  set v : LatticePlaquette (ι → ZMod (towerSize L N s)) ι → ℝ := fun p ↦ f (torusBarycentre ε p)
  have h := hGG.dotProduct_mulVec_nonneg v
  have e : star v ⬝ᵥ ((averageCurlCovariance ι L N s ⊙ averageCurlCovariance ι L N s) *ᵥ v) =
      curvatureKernelOf ι L N s ε f f := by
    simp only [curvatureKernelOf, dotProduct, mulVec, hadamard_apply, star_trivial, mul_sum, v]
    refine sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ ?_
    ring
  rw [← e]
  exact h

/-- **The kernel is positive at a plaquette carrying curvature**: for `f ≥ 0` with
`f(x p) > 0` and `G(p, p) > 0`, `𝒦(f, f) > 0`. -/
theorem curvatureKernelOf_pos (ε : ℝ) {f : (ι → ℝ) → ℝ} (hf : ∀ x, 0 ≤ f x)
    {p : LatticePlaquette (ι → ZMod (towerSize L N s)) ι} (hfp : 0 < f (torusBarycentre ε p))
    (hp : 0 < averageCurlCovariance ι L N s p p) : 0 < curvatureKernelOf ι L N s ε f f := by
  have hnn : ∀ q q' : LatticePlaquette (ι → ZMod (towerSize L N s)) ι,
      0 ≤ f (torusBarycentre ε q) * f (torusBarycentre ε q') *
        averageCurlCovariance ι L N s q q' ^ 2 := fun q q' ↦
    mul_nonneg (mul_nonneg (hf _) (hf _)) (sq_nonneg _)
  have hpp : 0 < f (torusBarycentre ε p) * f (torusBarycentre ε p) *
      averageCurlCovariance ι L N s p p ^ 2 := by positivity
  calc 0 < f (torusBarycentre ε p) * f (torusBarycentre ε p) *
        averageCurlCovariance ι L N s p p ^ 2 := hpp
    _ ≤ ∑ q', f (torusBarycentre ε p) * f (torusBarycentre ε q') *
        averageCurlCovariance ι L N s p q' ^ 2 :=
      Finset.single_le_sum (fun q' _ ↦ hnn p q') (Finset.mem_univ p)
    _ ≤ curvatureKernelOf ι L N s ε f f :=
      Finset.single_le_sum (f := fun q ↦ ∑ q', f (torusBarycentre ε q) *
          f (torusBarycentre ε q') * averageCurlCovariance ι L N s q q' ^ 2)
        (fun q _ ↦ Finset.sum_nonneg fun q' _ ↦ hnn q q') (Finset.mem_univ p)

end Kernel

/-! ### The background curvature as a conditional expectation -/

section CondExp

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

variable (L N s : ℕ) [NeZero L] [NeZero N]

omit [NeZero N] in
/-- **The `s`-fold average of a closed field is closed.** -/
theorem curl_iterBlockAverage_of_curl_eq_zero [NeZero N] (k : ℕ)
    {X : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ} (hX : curl (Pi.single · 1) X = 0) :
    curl (Pi.single · 1) (iterBlockAverage L N k X) = 0 := by
  induction k with
  | zero => exact hX
  | succ k ih => exact ih (curl_torusBlockAverage_of_curl_eq_zero hX)

omit [NeZero L] [NeZero N] [Fintype ι] in
theorem plaquetteField_eq_zero_iff {M : ℕ} [NeZero M] {X : LatticeLink (ι → ZMod M) ι → ℝ} :
    plaquetteField ι M X = 0 ↔ curl (Pi.single · 1) X = 0 := by
  change (WithLp.linearEquiv 2 ℝ _).symm (curl (Pi.single · 1) X) = 0 ↔ _
  rw [LinearEquiv.map_eq_zero_iff]

/-- The closed fine fields have closed averages: `ker (plaquetteField) ≤ ker (curl ∘ Q)`. -/
theorem ker_plaquetteField_le_ker :
    LinearMap.ker (plaquetteField ι (towerSize L N s)) ≤
      LinearMap.ker (plaquetteField ι N ∘ₗ iterBlockAverage L N s) := fun X hX ↦
  (plaquetteField_eq_zero_iff (X := iterBlockAverage L N s X)).2
    (curl_iterBlockAverage_of_curl_eq_zero L N s
      ((plaquetteField_eq_zero_iff (X := X)).1 hX))

variable (ι) in
/-- **The coarse curvature of the average, on the curvatures**: on the range of the curl, the
linear map `curl X ↦ curl (Q_s X)` (well defined by `ker_plaquetteField_le_ker`). -/
noncomputable def coarseCurvatureOnRange :
    LinearMap.range (plaquetteField ι (towerSize L N s)) →ₗ[ℝ]
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod N) ι) :=
  ((LinearMap.ker (plaquetteField ι (towerSize L N s))).liftQ
    (plaquetteField ι N ∘ₗ iterBlockAverage L N s) (ker_plaquetteField_le_ker L N s)) ∘ₗ
    (plaquetteField ι (towerSize L N s)).quotKerEquivRange.symm.toLinearMap

theorem coarseCurvatureOnRange_apply (X : LatticeLink (ι → ZMod (towerSize L N s)) ι → ℝ) :
    coarseCurvatureOnRange ι L N s ⟨_, LinearMap.mem_range_self _ X⟩ =
      plaquetteField ι N (iterBlockAverage L N s X) := by
  rw [coarseCurvatureOnRange, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image]
  exact Submodule.liftQ_apply _ _ X

variable (ι) in
/-- **The coarse curvature of the average of the Maxwell field**, as an observation of the fine
plaquette fields: `X ↦ curl (Q_s 𝒜)` for any `𝒜` with `curl 𝒜 = P_V X`, `V` the range of the
curl. The Maxwell curvature `F = P_V X`, `X` standard Gaussian, has covariance `P_V`, the free
curvature covariance `P_ex` of [Y] Lemma 8.1 (`8.1:lem-free-curvature-covariance`). -/
noncomputable def coarseCurvatureMap :
    EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι) →L[ℝ]
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod N) ι) :=
  LinearMap.toContinuousLinearMap (coarseCurvatureOnRange ι L N s ∘ₗ
    (LinearMap.range (plaquetteField ι (towerSize L N s))).orthogonalProjectionOnto.toLinearMap)

/-- **The observation sees exactly `averageNullCurls ⊔ Vᗮ`**, so its orthogonal is
`averageCurls`. -/
theorem orthogonal_ker_coarseCurvatureMap :
    (LinearMap.ker (coarseCurvatureMap ι L N s :
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι) →ₗ[ℝ]
        EuclideanSpace ℝ (LatticePlaquette (ι → ZMod N) ι)))ᗮ = averageCurls ι L N s := by
  set V := LinearMap.range (plaquetteField ι (towerSize L N s))
  set K := averageNullCurls ι L N s
  have hker : LinearMap.ker (coarseCurvatureMap ι L N s :
      EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι) →ₗ[ℝ]
        EuclideanSpace ℝ (LatticePlaquette (ι → ZMod N) ι)) = K ⊔ Vᗮ := by
    ext x
    rw [LinearMap.mem_ker]
    constructor
    · intro hx
      change coarseCurvatureMap ι L N s x = 0 at hx
      have hdec := Submodule.starProjection_add_starProjection_orthogonal (K := V) x
      obtain ⟨X, hX⟩ := (V.orthogonalProjectionOnto x).2
      have hS : coarseCurvatureMap ι L N s x =
          plaquetteField ι N (iterBlockAverage L N s X) := by
        rw [← coarseCurvatureOnRange_apply]
        change coarseCurvatureOnRange ι L N s (V.orthogonalProjectionOnto x) = _
        congr 1
        exact Subtype.ext hX.symm
      rw [hS] at hx
      rw [← hdec]
      refine Submodule.add_mem_sup ?_ (Submodule.starProjection_apply_mem _ _)
      refine ⟨X, plaquetteField_eq_zero_iff.1 hx, ?_⟩
      rw [Submodule.starProjection_apply, ← hX]
    · intro hx
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨X, hX0, rfl⟩ := hy
      have hz0 : V.orthogonalProjectionOnto z = 0 :=
        (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := V)).2 hz
      have hy0 : V.orthogonalProjectionOnto (plaquetteField ι (towerSize L N s) X) =
          ⟨_, LinearMap.mem_range_self _ X⟩ :=
        Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
          (⟨_, LinearMap.mem_range_self _ X⟩ : V)
      change coarseCurvatureOnRange ι L N s (V.orthogonalProjectionOnto _) = 0
      rw [map_add, hz0, add_zero, hy0, coarseCurvatureOnRange_apply]
      exact plaquetteField_eq_zero_iff.2 hX0
  rw [hker, ← Submodule.inf_orthogonal, Submodule.orthogonal_orthogonal, inf_comm]
  rfl

/-- **The background curvature of [Y] Def 8.1 is `P_W F`**: for the Maxwell curvature
`F = P_V X`, `X` the standard Gaussian of the fine plaquette fields, the conditional expectation of
`F` given the coarse curvature of its `s`-fold average is the projection of `X` onto
`W = averageCurls`, almost surely. -/
theorem condExp_maxwellCurvature :
    (stdGaussian (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι)))[
        fun X ↦ (LinearMap.range (plaquetteField ι (towerSize L N s))).starProjection X |
          MeasurableSpace.comap (coarseCurvatureMap ι L N s) inferInstance] =ᵐ[stdGaussian _]
      (averageCurls ι L N s).starProjection := by
  have h := condExp_comp_comap_stdGaussian_of_eq (coarseCurvatureMap ι L N s)
    (LinearMap.range (plaquetteField ι (towerSize L N s))).starProjection
    (orthogonal_ker_coarseCurvatureMap L N s)
  refine h.trans (Filter.Eventually.of_forall fun X ↦ ?_)
  exact Submodule.starProjection_eq_self_iff.2
    ((inf_le_left : averageCurls ι L N s ≤ _) (Submodule.starProjection_apply_mem _ _))

/-- **The covariance of the background curvature is the kernel matrix**:
`𝔼[F_B(p) F_B(p')] = G(p, p')`, `F_B = 𝔼[F | curl Q_s 𝒜]` (`condExp_maxwellCurvature`), the
values `F_B(p) = ⟪e_p, F_B⟫`. This is `C^bg_{K,s}` of [Y] Def 8.1 (eq-background-kernel-1). -/
theorem integral_condExp_maxwellCurvature_mul
    (p p' : LatticePlaquette (ι → ZMod (towerSize L N s)) ι) :
    ∫ X, ⟪EuclideanSpace.single p (1 : ℝ),
        (stdGaussian (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι)))[
          fun X ↦ (LinearMap.range (plaquetteField ι (towerSize L N s))).starProjection X |
            MeasurableSpace.comap (coarseCurvatureMap ι L N s) inferInstance] X⟫ *
      ⟪EuclideanSpace.single p' (1 : ℝ),
        (stdGaussian (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι)))[
          fun X ↦ (LinearMap.range (plaquetteField ι (towerSize L N s))).starProjection X |
            MeasurableSpace.comap (coarseCurvatureMap ι L N s) inferInstance] X⟫ ∂(stdGaussian _) =
      averageCurlCovariance ι L N s p p' := by
  rw [integral_congr_ae ((condExp_maxwellCurvature L N s).mono fun X hX ↦ by rw [hX])]
  simp_rw [← Submodule.inner_starProjection_left_eq_right]
  rw [integral_inner_mul_inner_stdGaussian, averageCurlCovariance, gram_apply]

end CondExp

/-- **The kernel reads the coarse curls of the CMP95 (1.18) average**: the curls of the fine
fields whose `s` double-contour averages have zero curl are those whose straight-line average over
the corner blocks of side `L^s` has zero curl. -/
theorem averageNullCurls_eq_lineAverage (L N s : ℕ) [NeZero L] [NeZero N] :
    averageNullCurls ι L N s = (LinearMap.ker ((curl (Pi.single · 1) :
      (LatticeLink (ι → ZMod N) ι → ℝ) →ₗ[ℝ] LatticePlaquette (ι → ZMod N) ι → ℝ) ∘ₗ
        torusLineAverage (L ^ s) N ∘ₗ (linkTransport (towerSize_eq s)).toLinearMap)).map
          (plaquetteField ι (towerSize L N s)) := by
  rw [averageNullCurls]
  congr 2
  refine LinearMap.ext fun X ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [iterBlockAverage_eq_iterLineAverage_sub_gradient, map_sub, curl_gradient, sub_zero,
    iterLineAverage_eq_torusLineAverage_pow]

/-! ### The kernel `𝒦⋆_s` of [CA] (3.1:eq-main-3) -/

section Named

/-- **The barycentres are those of the smeared action density**: on `(ℤ/M)^{d+1}` the barycentre
is `rectBarycentre` of the rectangular torus of sides `M`, at which `smearedAction` reads its
test function. -/
theorem torusBarycentre_eq_rectBarycentre {d M : ℕ} (ε : ℝ)
    (p : LatticePlaquette (Fin (d + 1) → ZMod M) (Fin (d + 1))) :
    torusBarycentre ε p = rectBarycentre (𝔫 := fun _ ↦ M) ε p :=
  rfl

variable (ι) in
/-- **The curvature kernel `𝒦_s` of [CA] (3.1:eq-main-3) on the torus `𝕋_m`** (I L2735–2739;
[Y] Def 8.1, `8.1:def-background-kernel`), in dimension `ι`: on the bare torus `(ℤ/2 L^{m+K})^ι`
of spacing `L^{-K}` (physical side `2 L^m`), with the block field `B = Q 𝒜` of the `K - s`
averages down to `(ℤ/2 L^{m+s})^ι` (spacing `L^{-s}`),

  `𝒦_s(f₁, f₂) = ∑_{p, p'} f̃₁(x p) f̃₂(x p') (𝔼[F_B(p) F_B(p')])²`,

`f̃ = periodise (2 L^m) f` the test function on the torus, read at the barycentres `x p`, as the
smeared action density reads it (`smearedAction`, `torusBarycentre_eq_rectBarycentre`), and
`𝔼[F_B(p) F_B(p')] = averageCurlCovariance` (`integral_condExp_maxwellCurvature_mul`). For
`s ≤ K` the bare torus is `towerSize L (2 L^{m+s}) (K - s) = 2 L^{m+K}`
(`towerSize_curvatureKernel`). `𝒦⋆_s` is `curvatureKernel (Fin 4) L m⋆ K s` on the reference
torus `m⋆ = m_𝕋(g₋(g))`. -/
noncomputable def curvatureKernel (L m K s : ℕ) [NeZero L] (f₁ f₂ : EuclideanSpace ℝ ι → ℝ) :
    ℝ :=
  haveI : NeZero (2 * L ^ (m + s)) := ⟨Nat.mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))⟩
  curvatureKernelOf ι L (2 * L ^ (m + s)) (K - s) ((L : ℝ) ^ K)⁻¹
    (periodise (2 * (L : ℝ) ^ m) (f₁ ∘ WithLp.toLp 2))
    (periodise (2 * (L : ℝ) ^ m) (f₂ ∘ WithLp.toLp 2))

/-- The bare torus of `curvatureKernel L m K s` is `(ℤ/2 L^{m+K})^ι` for `s ≤ K`. -/
theorem towerSize_curvatureKernel (L m K s : ℕ) (hs : s ≤ K) :
    towerSize L (2 * L ^ (m + s)) (K - s) = 2 * L ^ (m + K) := by
  rw [towerSize_eq, ← mul_assoc, mul_comm (L ^ (K - s)) 2, mul_assoc, ← pow_add]
  congr 2
  omega

/-- The period of the test functions is the side of the torus: `L^{-K} · 2 L^{m+K} = 2 L^m`, the
period `ε · 2N` of `smearedAction` at `ε = L^{-K}`, `N = L^{m+K}`. -/
theorem curvatureKernel_period (L m K : ℕ) [NeZero L] :
    ((L : ℝ) ^ K)⁻¹ * (2 * ((L ^ (m + K) : ℕ) : ℝ)) = 2 * (L : ℝ) ^ m := by
  have hL : (L : ℝ) ^ K ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  push_cast
  rw [pow_add]
  field_simp

theorem two_mul_pow_pos (L m : ℕ) [NeZero L] : (0 : ℝ) < 2 * (L : ℝ) ^ m := by
  have : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  positivity

variable {L m K s : ℕ} [NeZero L]

/-- **Symmetry.** -/
theorem curvatureKernel_comm (f₁ f₂ : EuclideanSpace ℝ ι → ℝ) :
    curvatureKernel ι L m K s f₁ f₂ = curvatureKernel ι L m K s f₂ f₁ :=
  curvatureKernelOf_comm _ _ _ _ _ _

/-- **Additivity in the first function**, for compactly supported functions. -/
theorem curvatureKernel_add_left {f g : EuclideanSpace ℝ ι → ℝ} (hf : HasCompactSupport f)
    (hg : HasCompactSupport g) (h : EuclideanSpace ℝ ι → ℝ) :
    curvatureKernel ι L m K s (f + g) h =
      curvatureKernel ι L m K s f h + curvatureKernel ι L m K s g h := by
  have hf' : HasCompactSupport (f ∘ WithLp.toLp 2) :=
    hf.comp_homeomorph (PiLp.homeomorph (p := 2) (β := fun _ : ι ↦ ℝ)).symm
  have hg' : HasCompactSupport (g ∘ WithLp.toLp 2) :=
    hg.comp_homeomorph (PiLp.homeomorph (p := 2) (β := fun _ : ι ↦ ℝ)).symm
  have e : (f + g) ∘ WithLp.toLp 2 = f ∘ WithLp.toLp 2 + g ∘ WithLp.toLp 2 := rfl
  simp only [curvatureKernel]
  rw [e, periodise_add_of_hasCompactSupport (two_mul_pow_pos L m) hf' hg',
    curvatureKernelOf_add_left]

/-- **Homogeneity in the first function.** -/
theorem curvatureKernel_smul_left (c : ℝ) (f h : EuclideanSpace ℝ ι → ℝ) :
    curvatureKernel ι L m K s (c • f) h = c * curvatureKernel ι L m K s f h := by
  have e : (c • f) ∘ WithLp.toLp 2 = c • (f ∘ WithLp.toLp 2) := rfl
  simp only [curvatureKernel]
  rw [e, periodise_smul, curvatureKernelOf_smul_left]

/-- **Additivity in the second function**, for compactly supported functions. -/
theorem curvatureKernel_add_right (f : EuclideanSpace ℝ ι → ℝ) {g h : EuclideanSpace ℝ ι → ℝ}
    (hg : HasCompactSupport g) (hh : HasCompactSupport h) :
    curvatureKernel ι L m K s f (g + h) =
      curvatureKernel ι L m K s f g + curvatureKernel ι L m K s f h := by
  rw [curvatureKernel_comm, curvatureKernel_add_left hg hh, curvatureKernel_comm,
    curvatureKernel_comm _ h]

/-- **Homogeneity in the second function.** -/
theorem curvatureKernel_smul_right (c : ℝ) (f h : EuclideanSpace ℝ ι → ℝ) :
    curvatureKernel ι L m K s f (c • h) = c * curvatureKernel ι L m K s f h := by
  rw [curvatureKernel_comm, curvatureKernel_smul_left, curvatureKernel_comm]

/-- **Positivity for nonnegative test functions** (the sense of `c_𝒦 ‖f₁‖ ‖f₂‖ ≤ 𝒦⋆_s`). -/
theorem curvatureKernel_nonneg {f₁ f₂ : EuclideanSpace ℝ ι → ℝ} (h₁ : ∀ x, 0 ≤ f₁ x)
    (h₂ : ∀ x, 0 ≤ f₂ x) : 0 ≤ curvatureKernel ι L m K s f₁ f₂ :=
  curvatureKernelOf_nonneg _ _ _ _ (fun _ ↦ tsum_nonneg fun _ ↦ h₁ _)
    (fun _ ↦ tsum_nonneg fun _ ↦ h₂ _)

/-- **Positivity on the diagonal** (Schur). -/
theorem curvatureKernel_self_nonneg (f : EuclideanSpace ℝ ι → ℝ) :
    0 ≤ curvatureKernel ι L m K s f f :=
  curvatureKernelOf_self_nonneg _ _ _ _ _

end Named

/-! ### The kernel is not degenerate -/

section Witness

variable (L N : ℕ) [NeZero L] [NeZero N]

/-- **The `k`-fold average is onto**: the face fields (`torusBlockAverage_faceField`). -/
theorem iterBlockAverage_surjective (k : ℕ) :
    Function.Surjective (iterBlockAverage (ι := ι) L N k) := by
  induction k with
  | zero => exact fun B ↦ ⟨B, rfl⟩
  | succ k ih =>
    intro B
    obtain ⟨X, hX⟩ := ih B
    exact ⟨faceField L (towerSize L N k) X, by
      change iterBlockAverage L N k (torusBlockAverage L (towerSize L N k) _) = B
      rw [torusBlockAverage_faceField, hX]⟩

omit [NeZero N] in
/-- **A single link carries curvature**: on `(ℤ/N)^ι`, `N ≥ 2`, the indicator of the link
`(0, μ)` has curl `1` on the plaquette `(0; μ, ν)`. -/
theorem curl_single_link (hN : 2 ≤ N) {μ ν : ι} (h : μ < ν) :
    curl (Pi.single · 1) (Pi.single (⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι) (1 : ℝ))
      ⟨0, μ, ν, h⟩ = 1 := by
  have hν : (Pi.single ν (1 : ZMod N) : ι → ZMod N) ≠ 0 := by
    intro h0
    have h1 := congrFun h0 ν
    simp only [Pi.single_eq_same, Pi.zero_apply] at h1
    have : Fact (1 < N) := ⟨hN⟩
    exact one_ne_zero h1
  have hμν : μ ≠ ν := h.ne
  rw [curl_apply]
  simp [hμν.symm, hν]

/-- **The background curvature is not identically zero**: for two directions `μ < ν` and a
coarse torus of side `N ≥ 2`, some plaquette has `G(p, p) = 𝔼[F_B(p)²] > 0`. -/
theorem exists_averageCurlCovariance_pos (hN : 2 ≤ N) {μ ν : ι} (hμν : μ < ν)
    (s : ℕ) : ∃ p, 0 < averageCurlCovariance ι L N s p p := by
  set S := coarseCurvatureMap ι L N s
  set V := LinearMap.range (plaquetteField ι (towerSize L N s))
  -- the observation is not zero
  obtain ⟨X, hX⟩ := iterBlockAverage_surjective (ι := ι) L N s
    (Pi.single (⟨0, μ⟩ : LatticeLink (ι → ZMod N) ι) 1)
  have hS : S (plaquetteField ι (towerSize L N s) X) ≠ 0 := by
    have hy0 : V.orthogonalProjectionOnto (plaquetteField ι (towerSize L N s) X) =
        ⟨_, LinearMap.mem_range_self _ X⟩ :=
      Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
        (⟨_, LinearMap.mem_range_self _ X⟩ : V)
    change coarseCurvatureOnRange ι L N s (V.orthogonalProjectionOnto _) ≠ 0
    rw [hy0, coarseCurvatureOnRange_apply, hX]
    intro h0
    have h1 := congrArg (fun F : EuclideanSpace ℝ (LatticePlaquette (ι → ZMod N) ι) ↦
      F ⟨0, μ, ν, hμν⟩) h0
    simp only [plaquetteField_apply, curl_single_link N hN hμν, PiLp.zero_apply] at h1
    exact one_ne_zero h1
  -- so `W ≠ ⊥`
  have hW : averageCurls ι L N s ≠ ⊥ := by
    intro hbot
    have hker := orthogonal_ker_coarseCurvatureMap (ι := ι) L N s
    rw [hbot, Submodule.orthogonal_eq_bot_iff] at hker
    have hmem : plaquetteField ι (towerSize L N s) X ∈ LinearMap.ker (S :
        EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N s)) ι) →ₗ[ℝ]
          EuclideanSpace ℝ (LatticePlaquette (ι → ZMod N) ι)) := by
      rw [hker]
      exact Submodule.mem_top
    exact hS hmem
  -- a unit vector has a nonzero projection
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  obtain ⟨p, hp⟩ : ∃ p, w p ≠ 0 := by
    by_contra h
    push Not at h
    exact hw0 (PiLp.ext fun p ↦ h p)
  refine ⟨p, ?_⟩
  rw [averageCurlCovariance, gram_apply]
  refine real_inner_self_pos.2 fun h0 ↦ hp ?_
  have h₁ := Submodule.inner_starProjection_left_eq_right (averageCurls ι L N s)
    (EuclideanSpace.single p (1 : ℝ)) w
  rw [h0, inner_zero_left, Submodule.starProjection_eq_self_iff.2 hw,
    EuclideanSpace.inner_single_left] at h₁
  simpa using h₁.symm

end Witness

section WitnessNamed

/-- **The kernel of [CA] is not degenerate** (witness for `curvatureKernel`): there is a smooth,
compactly supported, nonnegative test function `f` with `𝒦_s(f, f) > 0`, for every `L`, `m`, `K`,
`s` and two directions `μ < ν`. -/
theorem exists_curvatureKernel_pos {μ ν : ι} (hμν : μ < ν) (L m K s : ℕ)
    [NeZero L] :
    ∃ f : EuclideanSpace ℝ ι → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ HasCompactSupport f ∧
      (∀ x, 0 ≤ f x) ∧
      0 < curvatureKernel ι L m K s f f := by
  have : NeZero (2 * L ^ (m + s)) := ⟨Nat.mul_ne_zero two_ne_zero (pow_ne_zero _ (NeZero.ne L))⟩
  have hN : 2 ≤ 2 * L ^ (m + s) :=
    le_mul_of_one_le_right (by norm_num) (Nat.one_le_pow _ _ (NeZero.pos L))
  obtain ⟨p, hp⟩ := exists_averageCurlCovariance_pos (ι := ι) L (2 * L ^ (m + s)) hN hμν (K - s)
  set ε : ℝ := ((L : ℝ) ^ K)⁻¹
  set c : EuclideanSpace ℝ ι := WithLp.toLp 2 (torusBarycentre ε p)
  let φ : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, fun x ↦ φ.nonneg, ?_⟩
  set P : ℝ := 2 * (L : ℝ) ^ m
  have hP : 0 < P := two_mul_pow_pos L m
  have hφ' : HasCompactSupport ((φ : EuclideanSpace ℝ ι → ℝ) ∘ WithLp.toLp 2) :=
    φ.hasCompactSupport.comp_homeomorph (PiLp.homeomorph (p := 2) (β := fun _ : ι ↦ ℝ)).symm
  set g := periodise P ((φ : EuclideanSpace ℝ ι → ℝ) ∘ WithLp.toLp 2)
  have hg0 : ∀ x, 0 ≤ g x := fun x ↦ tsum_nonneg fun _ ↦ φ.nonneg
  have hgp : 1 ≤ g (torusBarycentre ε p) := by
    have hsum := summable_periodise_of_hasCompactSupport hP hφ' (torusBarycentre ε p)
    have h0 := hsum.le_tsum 0 (fun _ _ ↦ φ.nonneg)
    have hc : ((φ : EuclideanSpace ℝ ι → ℝ) ∘ WithLp.toLp 2)
        (fun μ ↦ torusBarycentre ε p μ + P * ((0 : ι → ℤ) μ)) = 1 := by
      simp only [Function.comp_apply, Pi.zero_apply, Int.cast_zero, mul_zero, add_zero]
      exact φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
    rw [hc] at h0
    exact h0
  exact curvatureKernelOf_pos _ _ _ ε hg0 (lt_of_lt_of_le one_pos hgp) hp

end WitnessNamed

end LatticeGauge.Abelian
