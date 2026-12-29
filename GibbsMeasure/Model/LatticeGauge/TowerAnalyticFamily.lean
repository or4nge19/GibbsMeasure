/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.SectorColumnJet
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.AnalyticPartial

/-!
# The matrices of the Gaussian tower along an analytic family of backgrounds

For a family `s ↦ V s` of backgrounds of the finest torus whose links are analytic in `s` at `0`
(the constant curvature backgrounds `curvatureBackground`, the centred frame
`centredCurvatureBackground`):

* `analyticAt_towerAverageDeriv_of_analyticAt`: if `V 0 = 1`, the linearised averages `Q_i(V s) Y`
  are analytic in `s` at `0`;
* `analyticAt_towerHessianMatrix_of_analyticAt`: the entries of the Hessian matrix of the tower
  (zero multipliers, all plaquettes) are analytic in `s` at `0`;
* `analyticAt_coe_centredCurvatureBackground`: the links of the centred frame are analytic in `s`;
* `analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt`: if `V 0 = 1`, the entries of the
  composed constraint `Q_k(V s)` are analytic in `s` at `0`;
* `analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt`: so are those of the composed slice;
* `analyticAt_fromBlocks_towerHessianMatrix_of_analyticAt`: so are those of the saddle matrix
  `[[H + Sᵀ S, Qᵀ], [-Q, 0]]` of the tower.

The phased column of the centred frame and its jet are in `SectorColumnFrame`.
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The linearised averages along an analytic family of backgrounds are analytic**: if every
link of the backgrounds `V s` is analytic in `s` at `0` and `V 0 = 1`, then for every field `Y`,
`s ↦ Q_i(V s) Y` is analytic at `0`, for every level `i ≤ K` (the proof of
`analyticAt_towerAverageDeriv_curvatureBackground` for an arbitrary family: the coordinates of the
twisted backgrounds are jointly analytic near `(0, 0)`, `analyticAt_fderiv_apply_of_analyticAt`). -/
theorem analyticAt_towerAverageDeriv_of_analyticAt {A : Type*} [CStarAlgebra A] {N K : ℕ}
    [NeZero N] {V : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hV : ∀ l, AnalyticAt ℝ (fun s ↦ (V s l : A)) 0) (hV0 : V 0 = 1) {i : ℕ} (hi : i ≤ K)
    (Y : FineField ι A L N K) :
    AnalyticAt ℝ (fun s ↦ towerAverageDeriv (V s) i Y) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set F : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField (V p.1) p.2 with hFdef
  set U : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ V p.1 with hUdef
  have hU : ∀ l, AnalyticAt ℝ (fun p ↦ (U p l : A)) (0, 0) := fun l ↦
    (hV l).comp_of_eq (f := fun p : ℝ × FineField ι A L N K ↦ p.1) analyticAt_fst rfl
  have hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) (0, 0) := fun l ↦ by
    have h₁ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
        (twistField (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p.2 l : A))
        (0, 0) := (analyticAt_coe_twistField
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l
          (0 : FineField ι A L N K)).comp_of_eq
          (f := fun p : ℝ × FineField ι A L N K ↦ p.2) analyticAt_snd rfl
    refine (h₁.mul (hU l)).congr (Eventually.of_forall fun p ↦ ?_)
    simp [F, U, twistField]
  have h1 : F (0, 0) = 1 := by simp [F, hV0, twistField_zero]
  have h1' : U (0, 0) = 1 := by simp [U, hV0]
  have hF0 : TowerLoopsNear A L N K r (F (0, 0)) := by rw [h1]; exact towerLoopsNear_one hr
  have hU0 : TowerLoopsNear A L N K r (U (0, 0)) := by rw [h1']; exact towerLoopsNear_one hr
  set G : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
    fun p c ↦ Unitary.argSelfAdjoint (levelFieldN A L N K (F p) i c *
      (levelFieldN A L N K (U p) i c)⁻¹) with hGdef
  have hG : AnalyticAt ℝ G (0, 0) := by
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun p ↦ levelFieldN A L N K (F p) i c * (levelFieldN A L N K (U p) i c)⁻¹)
      ?_ ?_
    · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      refine (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hF hF0 hi c).mul ?_
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
        (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hU hU0 hi c)
    · simp [h1, h1', levelFieldN_one, hr]
  -- near `s = 0` the coordinates are differentiable, so `Q_i` is their derivative
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ G (s, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      hG.eventually_analyticAt
  refine (analyticAt_fderiv_apply_of_analyticAt hG Y).congr ?_
  filter_upwards [hev] with s hs
  have hd : DifferentiableAt ℝ (fun Z ↦ G (s, Z)) 0 :=
    hs.differentiableAt.comp (𝕜 := ℝ) (0 : FineField ι A L N K)
      ((differentiableAt_const s).prodMk differentiableAt_id)
  change fderiv ℝ (levelCoord (V s) i) 0 Y = _
  rw [(hasFDerivAt_levelCoord (U := V s) (i := i) hd).fderiv]

/-- **The Hessian matrix along an analytic family of backgrounds is analytic**: if every link of
the backgrounds `V s` is analytic in `s` at `0`, every entry of the Hessian matrix of the tower
with zero multipliers over all plaquettes, `s ↦ H(V s)(y, y')`, is analytic at `0`: it is the
second derivative at `Y = 0` of the plaquette action of `exp (i Y) V s`, which is jointly analytic
in `(s, Y)` (`analyticAt_coe_pathHolonomy`), in the directions of the basis fields
(`AnalyticAt.analyticAt_fderiv_fderiv_prodMk_apply`). -/
theorem analyticAt_towerHessianMatrix_of_analyticAt {A κ : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) {N K : ℕ} [NeZero N]
    {V : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hV : ∀ l, AnalyticAt ℝ (fun s ↦ (V s l : A)) 0) (m : ℕ) (y y' : levelCoordIndex ι κ L N K) :
    AnalyticAt ℝ (fun s ↦ towerHessianMatrix b τ Finset.univ (V s) m 0 y y') 0 := by
  have hF : ∀ l, AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦ (twistField (V p.1) p.2 l : A))
      (0, 0) := fun l ↦ by
    have h₁ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
        (twistField (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p.2 l : A))
        (0, 0) := (analyticAt_coe_twistField
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) l
          (0 : FineField ι A L N K)).comp_of_eq
          (f := fun p : ℝ × FineField ι A L N K ↦ p.2) analyticAt_snd rfl
    have h₂ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦ (V p.1 l : A)) (0, 0) :=
      (hV l).comp_of_eq (f := fun p : ℝ × FineField ι A L N K ↦ p.1) analyticAt_fst rfl
    refine (h₁.mul h₂).congr (Eventually.of_forall fun p ↦ ?_)
    simp [twistField]
  have hG : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      plaquetteAction (Pi.single · 1) τ Finset.univ (twistField (V p.1) p.2)) (0, 0) := by
    unfold plaquetteAction
    refine Finset.analyticAt_fun_sum _ fun p _ ↦ ?_
    have h := analyticAt_coe_pathHolonomy (Pi.single · 1) hF p.site (squareWord p)
    refine (τ.analyticAt _).comp (analyticAt_const.sub (h.congr (Eventually.of_forall fun Y ↦ ?_)))
    simp only [plaquetteHolonomy, squareHolonomy_eq_pathHolonomy, squareWord]
  refine (hG.analyticAt_fderiv_fderiv_prodMk_apply (levelBasis b K y)
    (levelBasis b K y')).congr (Eventually.of_forall fun s ↦ ?_)
  have hL : towerLagrangian τ Finset.univ (V s) m 0 =
      fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField (V s) Y) := by
    funext Y
    simp [towerLagrangian]
  simp only [towerHessianMatrix, Matrix.of_apply, hL]

omit [Fintype ι] [NeZero L] in
/-- **The links of the centred frame are analytic in the flux** (the hypothesis of
`analyticAt_towerAverageDeriv_of_analyticAt` and `analyticAt_towerHessianMatrix_of_analyticAt`
for `V = centredCurvatureBackground`, with `V 0 = 1` by `centredCurvatureBackground_zero`): each
link is `exp (s i B t₀)` for a fixed real `B`. -/
theorem analyticAt_coe_centredCurvatureBackground {A : Type*} [CStarAlgebra A] {N K : ℕ}
    [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    AnalyticAt ℝ (fun s ↦ (centredCurvatureBackground L N K t₀ θ c s l : A)) 0 := by
  simp only [centredCurvatureBackground, fieldShift_apply, coe_curvatureBackground_apply]
  exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_id.smul analyticAt_const)

/-- **The composed constraint along an analytic family of backgrounds is analytic**: if every link
of the backgrounds `V s` is analytic in `s` at `0` and `V 0 = 1`, every entry of
`Q_k(V s) = Matrix.towerConstraint (gaussianStepMatrix b (V s)) k`, `k ≤ K`, is analytic in `s` at
`0`: near `0` the loops of `V s` are near `1` (`eventually_towerLoopsNear`), so `Q_k(V s)` is the
matrix of the linearised average `Q_{K-k}(V s)`
(`exists_towerConstraint_gaussianStepMatrix_uniform`), whose entries are coordinates of
`s ↦ Q_{K-k}(V s) Y` (`analyticAt_towerAverageDeriv_of_analyticAt`). -/
theorem analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt {A κ : Type*}
    [CStarAlgebra A] [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ}
    [NeZero N] {V : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hV : ∀ l, AnalyticAt ℝ (fun s ↦ (V s l : A)) 0) (hV0 : V 0 = 1) {k : ℕ} (hk : k ≤ K)
    (c : levelCoordIndex ι κ L N (K - k)) (y : levelCoordIndex ι κ L N K) :
    AnalyticAt ℝ (fun s ↦ Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (V s)) k c y) 0 := by
  obtain ⟨r, hr, H⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (L := L) b
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  have h1 := analyticAt_towerAverageDeriv_of_analyticAt hV hV0 (Nat.sub_le K k)
    (levelBasis b K y)
  have h1' : AnalyticAt ℝ (fun s ↦ towerAverageDeriv (V s) (K - k) (levelBasis b K y) c.1) 0 :=
    analyticAt_pi_iff.1 h1 c.1
  have h2 : AnalyticAt ℝ (fun s ↦
      b.repr (towerAverageDeriv (V s) (K - k) (levelBasis b K y) c.1) c.2) 0 :=
    ((LinearMap.toContinuousLinearMap (b.coord c.2)).analyticAt _).comp h1'
  refine h2.congr ?_
  filter_upwards [eventually_towerLoopsNear hV hV0 hr] with s hs
  rw [H N K (V s) hs k hk, LinearMap.toMatrix_apply, levelBasis_repr_apply]
  rfl

/-- **The composed slice along an analytic family of backgrounds is analytic**: with the hypotheses
of `analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt`, for any slices `σ₀`, `σ_{j+1}`
every entry of `Matrix.towerSlice (gaussianStepMatrix b (V s)) σ₀ σ k`, `k ≤ K`, is analytic in `s`
at `0`: its rows are the constant rows of `σ₀` and the rows of `σ_{j+1} Q_{j+1}(V s)`. -/
theorem analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt {A κ : Type*} [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) {N K : ℕ} [NeZero N]
    {V : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hV : ∀ l, AnalyticAt ℝ (fun s ↦ (V s l : A)) 0) (hV0 : V 0 = 1) {G : ℕ → Type*}
    (σ₀ : Matrix (G 0) (levelCoordIndex ι κ L N (K - 0)) ℝ)
    (σ : ∀ j, Matrix (G (j + 1)) (levelCoordIndex ι κ L N (K - (j + 1))) ℝ) {k : ℕ} (hk : k ≤ K)
    (r : G 0 ⊕ (Σ j : Fin k, G (j + 1))) (x : levelCoordIndex ι κ L N (K - 0)) :
    AnalyticAt ℝ (fun s ↦ Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (V s)) σ₀ σ k r x) 0 := by
  rcases r with r | ⟨j, r⟩
  · simp only [Matrix.towerSlice, Matrix.fromRows_apply_inl]
    exact analyticAt_const
  · simp only [Matrix.towerSlice, Matrix.fromRows_apply_inr, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.analyticAt_fun_sum _ fun y _ ↦ analyticAt_const.mul ?_
    exact analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt b hV hV0
      (by omega : (j : ℕ) + 1 ≤ K) y x

/-- **The saddle matrix of the tower along an analytic family of backgrounds is analytic**: with
the hypotheses of `analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt`, every entry of
`[[H(V s) + S(V s)ᵀ S(V s), Q_k(V s)ᵀ], [-Q_k(V s), 0]]` (Hessian matrix at zero multipliers over
all plaquettes, composed axial slice, composed constraint), `k ≤ K`, is analytic in `s` at `0`
(`analyticAt_towerHessianMatrix_of_analyticAt`,
`analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt`). -/
theorem analyticAt_fromBlocks_towerHessianMatrix_of_analyticAt {A κ : Type*} [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (o : List ι) {N K : ℕ} [NeZero N]
    {V : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hV : ∀ l, AnalyticAt ℝ (fun s ↦ (V s l : A)) 0) (hV0 : V 0 = 1) {k : ℕ} (hk : k ≤ K)
    (i j : levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k)) :
    AnalyticAt ℝ (fun s ↦ Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ (V s) k 0 +
        (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (V s)) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k).transpose *
        Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b (V s)) (levelAxialSlice ι κ L N K o k 0)
          (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)
      (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (V s)) k).transpose
      (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (V s)) k) 0 i j) 0 := by
  rcases i with i | i <;> rcases j with j | j
  · simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.mul_apply,
      Matrix.transpose_apply]
    refine (analyticAt_towerHessianMatrix_of_analyticAt b τ hV k i j).add ?_
    refine Finset.analyticAt_fun_sum _ fun r _ ↦ ?_
    exact (analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt b hV hV0 _ _ hk r i).mul
      (analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt b hV hV0 _ _ hk r j)
  · simp only [Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply]
    exact analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt b hV hV0 hk j i
  · simp only [Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    exact (analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt b hV hV0 hk i j).neg
  · simp only [Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]
    exact analyticAt_const

end LatticeGauge

/-- info:
'LatticeGauge.analyticAt_towerAverageDeriv_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_towerAverageDeriv_of_analyticAt

/-- info:
'LatticeGauge.analyticAt_towerHessianMatrix_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_towerHessianMatrix_of_analyticAt

/-- info:
'LatticeGauge.analyticAt_coe_centredCurvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_centredCurvatureBackground

/-- info:
'LatticeGauge.analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_towerConstraint_gaussianStepMatrix_of_analyticAt

/-- info:
'LatticeGauge.analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_towerSlice_gaussianStepMatrix_of_analyticAt

/-- info:
'LatticeGauge.analyticAt_fromBlocks_towerHessianMatrix_of_analyticAt' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_fromBlocks_towerHessianMatrix_of_analyticAt
