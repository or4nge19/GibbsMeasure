/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerCentralSplit
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvature
public import GibbsMeasure.Model.LatticeGauge.BackgroundHessian
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerKernel
public import GibbsMeasure.Model.LatticeGauge.PlaquetteCritical
public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerCentraliser
public import GibbsMeasure.Model.LatticeGauge.MultiscaleColumnRowSum
public import GibbsMeasure.Model.LatticeGauge.TowerCurvatureCoeff

/-!
# The neutral sector of the tower of `U(2)` and the coefficient of the tower of `SU(2)`

At the constant curvature backgrounds `U_s` along a traceless diagonal generator `t₀`, the
directions of the Hermitian `2 × 2` matrices commuting with `t₀` are the centre `1` and the
diagonal traceless direction `σ₃`. This file compares the two:

* `backgroundHessian_smul_eq_of_commute`: **the Hessian of the plaquette action at a background
  along a direction `y X` commuting with it depends only on `X²`** (the background generators of
  every plaquette are multiples of `X`);
* `towerHessianMatrix_apply_eq_of_commute`: **the Hessian matrix of the tower has the same entries
  on two such directions whose squares agree** (polarisation; the Lagrangian with zero multipliers
  is analytic, so its second derivative is symmetric);
* `exists_fromBlocks_curvatureBackground_submatrix_eq_of_commute`: **the saddle matrix
  `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` of the tower at `U_s` has the same block on two
  colours commuting with `t₀` whose basis vectors have the same square** (the columns of the steps
  on such a colour are flat and colourwise, `exists_gaussianStepMatrix_curvatureBackground_eq_one`;
  only columns enter);
* `basis_central_diagonal_pair`: a basis orthonormal for `α re tr` with a central vector `r • 1`
  and a diagonal traceless vector `diag (w, -w)`: the two have the same square, the others have
  zero diagonal, and the central vector is the only one that is not traceless;
* `exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero`: **the central block
  `Σ_c` of the saddle matrix of the tower of `U(2)` and the neutral sector `Ξ_{00}` of its entry
  congruence: `(det Σ_c)² = α^{2 m} det Ξ_{00}`** (`m` links), at the traceless diagonal `t₀`;
* `inv_mul_eq_sub_sum_of_log_det_eq_traceless`,
  `exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum` (S19c on `su(2)`):
  **the per-site normaliser of the tower of `SU(2)` is
  `3 |ι| ((L^{k|ι|} - 1)/2 log 2π - (L^{k|ι|} + 1)/2 log α)`
  `- ½ ∑_a w_a N'^{-|ι|} log |det Ξ_{aa}|`**,
  the charge sectors of the tower of `U(2)` with the neutral sector's weight `w_0 = ½`;
* `exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff` (S19 on
  `su(2)`): **the per-site normaliser of the tower of `SU(2)` converges along the quantized sides,
  and the coefficient of `s²` of its limit is `normalisedCurvatureCoeff` of the charge sector jets
  with the neutral sector's weight halved**: the carrier's constant-curvature reading of `B_k` on
  the print's group `SU(2)` ([CA] I `original.tex` L3882-3893; its identification with the print's
  `B_k`, ID-REAL, and its comparison with the regulated reference, CMP-WB, are owed); together
  with each sector's jet `J` at the chosen scale `s₀` (`HasTwistedJet 1`, symbol of order zero
  invertible and accretive,
  exported by S19b, `exists_tendsto_torusLogDetPerSite_centred_column`);
* `exists_abs_neutral_regulatedReference_le`: the neutral part of
  `regulatedReferenceCoeff` (the pairs of equal charges; that reference weights every pair by `1`,
  the reference of `U(N)`) is bounded uniformly in the scale;
* `exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le`: with those
  jets and rational phases the coefficient is `4 / ∑ f² · ∑_a c_a Re 𝒯₂(1 → J_a)` and satisfies the
  one-loop law `|B - k c₀| ≤ C' + C` under the comparison (CMP-WB, a premise) with the reference
  whose neutral part is weighted by `1 - w`: for `SU(2)` (neutral sector weight `½`) the matching
  reference is `w = ½`.
* `exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground`,
  `exists_basis_traceless_nonflat_curvatureBackground_joint`: **joint example**: the basis
  `(1, σ₁, σ₂, σ₃)` at `τ = ½ re tr` and `t₀ = diag (1, -1)` satisfy all hypotheses of the
  statements above together, the quantized fluxes accumulate at `0`, the regime premises hold for
  large sides, and the backgrounds are nonflat.

The basis vectors `1 / √(2α)` and `σ₃ / √(2α)` of a basis orthonormal for `τ = α re tr` have the
same square `1 / (2α)`, so the central and the `σ₃` blocks of the saddle matrix agree; with the
decoupling of the centre (`TowerCentralSplit`) this gives `det Σ_{su(2)} = det Σ / det Σ_c` with
`(det Σ_c)² = α^{2 m} det Ξ_{00}`: the coefficient of the tower of `SU(2)` is that of `U(2)` with
the neutral sector counted with weight `½`. No mass gap is claimed.
-/

@[expose] public section

namespace LatticeGauge

open Complex

/-- **The Hessian at a background along a direction commuting with it depends only on the square
of the direction**: if the links of `W` commute with `X₁` and with `X₂` and `X₁² = X₂²`, then the
Hessians of the plaquette action at `W` along `l ↦ y(l) X₁` and `l ↦ y(l) X₂` agree. The background
generators of a plaquette are `(i y₁ X, i y₂ X, -i y₃ X, -i y₄ X)` (the adjoint action of `W` is
trivial on `X`, `unitaryConj_eq_of_commute`), multiples of one element, so
`f''_p(0) = (i y₁ + i y₂ - i y₃ - i y₄)² X²` (`backgroundHessian_eq`). -/
theorem backgroundHessian_smul_eq_of_commute {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X]
    [LinearOrder ι] (e : ι → X) (W : LatticeLink X ι → unitary A) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette X ι)) (y : LatticeLink X ι → ℝ) {X₁ X₂ : selfAdjoint A}
    (h₁ : ∀ l, Commute (W l : A) X₁) (h₂ : ∀ l, Commute (W l : A) X₂)
    (h : (X₁ : A) * X₁ = X₂ * X₂) :
    backgroundHessian e W τ P (fun l ↦ y l • X₁) =
      backgroundHessian e W τ P (fun l ↦ y l • X₂) := by
  have hsum : ∀ (cs : List ℂ) (z : A), (cs.map (· • z)).sum = cs.sum • z := by
    intro cs z
    induction cs with
    | nil => simp
    | cons c cs ih => simp [ih, add_smul]
  have hlist : ∀ (cs : List ℂ) (z : A),
      List.expProdDeriv₂ (cs.map (· • z)) = (cs.sum * cs.sum) • (z * z) := by
    intro cs z
    induction cs with
    | nil => simp [List.expProdDeriv₂]
    | cons c cs ih =>
      simp only [List.map_cons, List.expProdDeriv₂, List.sum_cons, ih, hsum, smul_mul_smul_comm,
        ← add_smul]
      congr 1
      ring
  have hgen : ∀ (X' : selfAdjoint A), (∀ l, Commute (W l : A) X') → ∀ p : LatticePlaquette X ι,
      backgroundGenerators e W (fun l ↦ y l • X') p.site (squareWord p) =
        [I * y ⟨p.site, p.dir1⟩, I * y ⟨p.site + e p.dir1, p.dir2⟩,
          -(I * y ⟨p.site + e p.dir1 + e p.dir2 - e p.dir1, p.dir1⟩),
          -(I * y ⟨p.site + e p.dir1 + e p.dir2 - e p.dir1 - e p.dir2, p.dir2⟩)].map
          (· • (X' : A)) := by
    intro X' hX' p
    have hc : ∀ (l : LatticeLink X ι) (r : ℝ), unitaryConj (W l) (r • (X' : A)) = r • (X' : A) :=
      fun l r ↦ unitaryConj_eq_of_commute ((hX' l).smul_right r)
    have hc' : ∀ (l : LatticeLink X ι) (r : ℝ),
        unitaryConj (W l)⁻¹ (r • (X' : A)) = r • (X' : A) :=
      fun l r ↦ unitaryConj_eq_of_commute (commute_coe_inv_of_commute ((hX' l).smul_right r))
    rw [squareWord, backgroundGenerators_squareWord]
    simp only [selfAdjoint.val_smul, hc, hc', List.map_cons, List.map_nil, mul_smul,
      Complex.coe_smul, smul_neg, neg_smul]
  rw [backgroundHessian_eq, backgroundHessian_eq]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [hgen X₁ h₁ p, hgen X₂ h₂ p, hlist, hlist, h]

/-- **The Hessian matrix of the tower on two directions commuting with the background whose
squares agree**: with zero multipliers, if the links of `U` commute with `b a₁` and with `b a₂`
and `(b a₁)² = (b a₂)²`, then `A (l, a₁) (l', a₁) = A (l, a₂) (l', a₂)` for all links `l, l'`
(`backgroundHessian_smul_eq_of_commute` on the fields `y b_a`, `y` supported on `{l, l'}`; the
polarisation of the second derivative, symmetric since the Lagrangian is analytic). -/
theorem towerHessianMatrix_apply_eq_of_commute {ι A κ : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {L N K : ℕ} [NeZero L] [NeZero N]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ) {a₁ a₂ : κ}
    (h₁ : ∀ l, Commute (U l : A) (b a₁)) (h₂ : ∀ l, Commute (U l : A) (b a₂))
    (h : (b a₁ : A) * b a₁ = b a₂ * b a₂) (l l' : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    towerHessianMatrix b τ P U m 0 (l, a₁) (l', a₁) =
      towerHessianMatrix b τ P U m 0 (l, a₂) (l', a₂) := by
  classical
  have hf : towerLagrangian τ P U m 0 =
      fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y) := by
    funext Y
    simp [towerLagrangian]
  have han : AnalyticAt ℝ (towerLagrangian τ P U m 0) 0 := by
    rw [hf]
    exact analyticAt_plaquetteAction_twistField _ τ P U 0
  have hsymm := han.contDiffAt.isSymmSndFDerivAt_of_omega
  have hline : ∀ Y : FineField ι A L N K,
      fderiv ℝ (fderiv ℝ (towerLagrangian τ P U m 0)) 0 Y Y =
        backgroundHessian (Pi.single · 1) U τ P Y := fun Y ↦ by
    have h2 := deriv_deriv_comp_add_smul (han.contDiffAt (n := 2)) Y
    simp only [zero_add] at h2
    rw [← h2, hf]
    rfl
  obtain ⟨δ, hδ⟩ : ∃ δ : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ, δ = fun l₀ ↦ Pi.single l₀ 1 := ⟨_, rfl⟩
  have hpol : ∀ a : κ, towerHessianMatrix b τ P U m 0 (l, a) (l', a) =
      (backgroundHessian (Pi.single · 1) U τ P
          (fun l'' ↦ (δ l l'' + δ l' l'') •
            b a) -
        backgroundHessian (Pi.single · 1) U τ P
          (fun l'' ↦ δ l l'' • b a) -
        backgroundHessian (Pi.single · 1) U τ P
          (fun l'' ↦ δ l' l'' • b a)) / 2 := by
    intro a
    have hv : ∀ l₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        levelBasis b K (l₀, a) = fun l'' ↦ δ l₀ l'' • b a := by
      intro l₀
      rw [levelBasis_apply]
      funext l''
      by_cases hl : l'' = l₀
      · subst hl
        simp [hδ]
      · simp [hδ, hl]
    have hadd : (fun l'' ↦ (δ l l'' +
        δ l' l'') • b a) =
        (fun l'' ↦ δ l l'' • b a) +
          fun l'' ↦ δ l' l'' • b a := by
      funext l''
      simp [add_smul]
    have hs := hsymm (fun l'' ↦ δ l l'' • b a)
      (fun l'' ↦ δ l' l'' • b a)
    rw [← hline, ← hline, ← hline, hadd]
    simp only [towerHessianMatrix, Matrix.of_apply, hv, map_add,
      _root_.add_apply]
    linarith
  rw [hpol a₁, hpol a₂]
  rw [backgroundHessian_smul_eq_of_commute _ U τ P _ h₁ h₂ h,
    backgroundHessian_smul_eq_of_commute _ U τ P _ h₁ h₂ h,
    backgroundHessian_smul_eq_of_commute _ U τ P _ h₁ h₂ h]

end LatticeGauge

namespace LatticeGauge

open scoped _root_.Matrix

/-- **The saddle matrix of the tower at the constant curvature backgrounds has the same block on two
directions commuting with `t₀` whose squares agree** (the commuting-direction lemma): there is
`κ₀ > 0` such that on every tower with fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`,
for `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` at `U_s` and basis vectors `b a₁`, `b a₂`
commuting with `t₀` with `(b a₁)² = (b a₂)²`, the blocks of `Σ` on the coordinates of colour `a₁`
and of colour `a₂` (every link of both levels) agree. The columns of the steps on such a colour are
flat and colourwise (`exists_gaussianStepMatrix_curvatureBackground_eq_one`,
`exists_gaussianStepMatrix_one_eq_ite`), so are those of `Q_k` and `σ_tot`
(`Matrix.towerConstraint_apply_mk_eq_ite`, `Matrix.transpose_towerSlice_mul_self_apply_mk`); the
Hessian block is `towerHessianMatrix_apply_eq_of_commute`. Only the columns enter: no row of a
noncommuting colour is used. -/
theorem exists_fromBlocks_curvatureBackground_submatrix_eq_of_commute {ι A κ : Type*}
    [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ]
    (L : ℕ) [NeZero L] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (o : List ι) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k : ℕ,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ a₁ a₂ : κ, Commute (t₀ : A) (b a₁) → Commute (t₀ : A) (b a₂) →
      (b a₁ : A) * b a₁ = b a₂ * b a₂ →
      R.submatrix
          (Sum.map (fun l : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι ↦ (l, a₁))
            (fun l : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦ (l, a₁)))
          (Sum.map (fun l : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι ↦ (l, a₁))
            (fun l : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦ (l, a₁))) =
        R.submatrix
          (Sum.map (fun l : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι ↦ (l, a₂))
            (fun l : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦ (l, a₂)))
          (Sum.map (fun l : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι ↦ (l, a₂))
            (fun l : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι ↦ (l, a₂))) := by
  obtain ⟨κ₀, hκ₀, H⟩ := exists_gaussianStepMatrix_curvatureBackground_eq_one (ι := ι) L b
  refine ⟨κ₀, hκ₀, fun N K _ t₀ θ c s Θ hq hΘ hκ k Q hQ S hS R hR a₁ a₂ h₁ h₂ h ↦ ?_⟩
  choose g hg using fun j ↦ exists_gaussianStepMatrix_one_eq_ite (ι := ι) (A := A) L N K b j
  have hcol : ∀ a : κ, Commute (t₀ : A) (b a) → ∀ (j : ℕ)
      (l' : LatticeLink (ι → ZMod (towerSize L N (K - (j + 1)))) ι) (a' : κ)
      (l : LatticeLink (ι → ZMod (towerSize L N (K - j))) ι),
      gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s) j (l', a') (l, a) =
        if a' = a then g j l' l else 0 := fun a ha j l' a' l ↦
    (H N K t₀ θ c s Θ hq hΘ hκ j (l', a') (l, a) ha).trans (hg j l' a' l a)
  have hσ : ∀ (d : ℕ) (γ : towerDepthSites ι L N K k d) (c' : κ)
      (l : LatticeLink (ι → ZMod (towerSize L N (K - d))) ι) (a : κ),
      levelAxialSlice ι κ L N K o k d (γ, c') (l, a) =
        if c' = a then
          (if levelAxialLink L N o (K - d) (towerIndex L N K (K - d) γ.1) = some l then (1 : ℝ)
            else 0)
        else 0 := by
    intro d γ c' l a
    simp only [levelAxialSlice, Matrix.of_apply]
    by_cases hc : c' = a <;> simp [hc]
  have hU : ∀ a : κ, Commute (t₀ : A) (b a) →
      ∀ l, Commute (curvatureBackground L N K t₀ θ c s l : A) (b a) :=
    fun a ha l ↦ commute_coe_expUnitary_smul ha _
  have hST : ∀ a : κ, Commute (t₀ : A) (b a) →
      ∀ l l' : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι,
      (Sᵀ * S) (l, a) (l', a) =
        ((Matrix.towerSlice (Y := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
          (G := fun j ↦ towerDepthSites ι L N K k j) g
          (fun γ l ↦ if levelAxialLink L N o (K - 0) (towerIndex L N K (K - 0) γ.1) = some l
            then (1 : ℝ) else 0)
          (fun j γ l ↦ if levelAxialLink L N o (K - (j + 1))
            (towerIndex L N K (K - (j + 1)) γ.1) = some l then (1 : ℝ) else 0) k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
          (G := fun j ↦ towerDepthSites ι L N K k j) g
          (fun γ l ↦ if levelAxialLink L N o (K - 0) (towerIndex L N K (K - 0) γ.1) = some l
            then (1 : ℝ) else 0)
          (fun j γ l ↦ if levelAxialLink L N o (K - (j + 1))
            (towerIndex L N K (K - (j + 1)) γ.1) = some l then (1 : ℝ) else 0) k) l l' := by
    intro a ha l l'
    subst hS
    exact Matrix.transpose_towerSlice_mul_self_apply_mk
      (Λ := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (K - j))) ι)
      (Γ := fun j ↦ towerDepthSites ι L N K k j) _ g a (hcol a ha) _ _
      (fun γ c' l ↦ hσ 0 γ c' l a) _ _ (fun j γ c' l ↦ hσ (j + 1) γ c' l a) k l l'
  have hQc : ∀ a : κ, Commute (t₀ : A) (b a) →
      ∀ (m : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)
        (l : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι),
      Q (m, a) (l, a) = Matrix.towerConstraint
        (Y := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) g k m l := by
    intro a ha m l
    subst hQ
    rw [Matrix.towerConstraint_apply_mk_eq_ite
      (Λ := fun j ↦ LatticeLink (ι → ZMod (towerSize L N (K - j))) ι) _ g a (hcol a ha) k m a l,
      ite_eq_left rfl]
  subst hR
  ext (u | u) (v | v)
  · simp only [Matrix.submatrix_apply, Sum.map_inl, Matrix.fromBlocks_apply₁₁, Matrix.add_apply]
    rw [towerHessianMatrix_apply_eq_of_commute b τ _ _ k (hU a₁ h₁) (hU a₂ h₂) h, hST a₁ h₁,
      hST a₂ h₂]
  · simp only [Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.transpose_apply]
    rw [hQc a₁ h₁, hQc a₂ h₂]
  · simp only [Matrix.submatrix_apply, Sum.map_inl, Sum.map_inr, Matrix.fromBlocks_apply₂₁,
      Matrix.neg_apply]
    rw [hQc a₁ h₁, hQc a₂ h₂]
  · simp only [Matrix.submatrix_apply, Sum.map_inr, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

end LatticeGauge

namespace LatticeGauge

open scoped _root_.Matrix

/-- **The central and the diagonal traceless vector of a basis of the Hermitian `2 × 2` matrices**:
for a basis `b` orthonormal for `τ = α re tr` (`α > 0`), each of whose vectors is traceless or
central, with `b (e 0) = r • 1` and `b (e 1) = diag (w, -w)`: `e` is injective; the two vectors
have the same square; every other basis vector has zero diagonal; the only vector that is not
traceless is `b (e 0)`; and the matrix `B i j = (b (e j))_{ii}` has `Bᴴ B = α⁻¹ 1`. -/
theorem basis_central_diagonal_pair {κ : Type*} [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hbτ : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    (e : Fin 2 → κ) {r w : ℝ} (hr : b (e 0) = r • 1)
    (hw : (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(w : ℂ), -(w : ℂ)]) :
    Function.Injective e ∧
    (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) * b (e 1) =
      (b (e 0) : Matrix (Fin 2) (Fin 2) ℂ) * b (e 0) ∧
    (∀ a, a ∉ Set.range e → ∀ i, (b a : Matrix (Fin 2) (Fin 2) ℂ) i i = 0) ∧
    (∀ a, ¬Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ↔ a = e 0) ∧
    (Matrix.of fun i j : Fin 2 ↦ (b (e j) : Matrix (Fin 2) (Fin 2) ℂ) i i)ᴴ *
        (Matrix.of fun i j : Fin 2 ↦ (b (e j) : Matrix (Fin 2) (Fin 2) ℂ) i i) =
      ((α : ℂ)⁻¹) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hr' : (b (e 0) : Matrix (Fin 2) (Fin 2) ℂ) = (r : ℂ) • 1 := by
    rw [hr, selfAdjoint.val_smul, selfAdjoint.val_one, Complex.coe_smul]
  have hr2 : 2 * α * r ^ 2 = 1 := by
    have h := hbτ (e 0) (e 0)
    rw [ite_eq_left rfl, hτ, hr'] at h
    have h' : α * (r * (r * 2)) = 1 := by simpa using h
    linear_combination h'
  have hw2 : 2 * α * w ^ 2 = 1 := by
    have h := hbτ (e 1) (e 1)
    rw [ite_eq_left rfl, hτ, hw] at h
    have h' : α * (w * w + w * w) = 1 := by simpa using h
    linear_combination h'
  have hr0 : r ≠ 0 := fun h ↦ by rw [h] at hr2; norm_num at hr2
  have hw0 : w ≠ 0 := fun h ↦ by rw [h] at hw2; norm_num at hw2
  have hrw : r ^ 2 = w ^ 2 := by
    have h2 : 2 * α * r ^ 2 = 2 * α * w ^ 2 := by rw [hr2, hw2]
    exact mul_left_cancel₀ (by positivity) h2
  have hne : ¬e 0 = e 1 := by
    intro hij
    have hm : (r : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(w : ℂ), -(w : ℂ)] :=
      hr'.symm.trans ((congrArg (fun a ↦ (b a : Matrix (Fin 2) (Fin 2) ℂ)) hij).trans hw)
    have h0 : r = w := by simpa using congrFun (congrFun hm 0) 0
    have h1 : (r : ℂ) = -(w : ℂ) := by simpa using congrFun (congrFun hm 1) 1
    have h1' : r = -w := by exact_mod_cast h1
    exact hw0 (by linarith)
  have hinj : Function.Injective e := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · rfl
    · exact absurd hij hne
    · exact absurd hij.symm hne
    · rfl
  have kr : (2 : ℂ) * (r : ℂ) ^ 2 = (α : ℂ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    exact_mod_cast (by linarith : 2 * r ^ 2 * α = 1)
  have kw : (2 : ℂ) * (w : ℂ) ^ 2 = (α : ℂ)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    exact_mod_cast (by linarith : 2 * w ^ 2 * α = 1)
  refine ⟨hinj, ?_, ?_, ?_, ?_⟩
  · rw [hw, hr', Matrix.diagonal_mul_diagonal, smul_mul_smul_comm, Matrix.mul_one]
    have hrw' : (r : ℂ) * r = w * w := by exact_mod_cast (by nlinarith : r * r = w * w)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hrw']
  · intro a ha i
    have ha0 : a ≠ e 0 := fun h ↦ ha ⟨0, h.symm⟩
    have ha1 : a ≠ e 1 := fun h ↦ ha ⟨1, h.symm⟩
    have hd : ∀ i, ((b a : Matrix (Fin 2) (Fin 2) ℂ) i i).im = 0 := fun i ↦ by
      have h := congrFun (congrFun (b a).2 i) i
      rw [Matrix.star_apply] at h
      exact Complex.conj_eq_iff_im.1 h
    have h0 := hbτ a (e 0)
    have h1 := hbτ a (e 1)
    rw [ite_eq_right ha0, hτ, hr'] at h0
    rw [ite_eq_right ha1, hτ, hw] at h1
    have h0' : r * ((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re +
        r * ((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = 0 := by
      simpa [Matrix.trace_fin_two, hα.ne', hd] using h0
    have h1' : ((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re * w +
        -(((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re * w) = 0 := by
      simpa [Matrix.trace_fin_two, hα.ne', hd] using h1
    have hsum : ((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re +
        ((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = 0 := by
      have h' : r * (((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re +
          ((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re) = 0 := by linear_combination h0'
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hr0
      · exact h
    have hdif : ((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re -
        ((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = 0 := by
      have h' : w * (((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re -
          ((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re) = 0 := by linear_combination h1'
      rcases mul_eq_zero.1 h' with h | h
      · exact absurd h hw0
      · exact h
    have hs0 : ((b a : Matrix (Fin 2) (Fin 2) ℂ) 0 0).re = 0 := by linarith
    have hs1 : ((b a : Matrix (Fin 2) (Fin 2) ℂ) 1 1).re = 0 := by linarith
    fin_cases i
    · exact Complex.ext hs0 (hd 0)
    · exact Complex.ext hs1 (hd 1)
  · intro a
    constructor
    · intro hn
      by_contra ha
      obtain ⟨c, hc⟩ := (hb a).resolve_left hn
      have h0 := hbτ a (e 0)
      rw [ite_eq_right ha, hτ, hr', hc, selfAdjoint.val_smul, selfAdjoint.val_one] at h0
      have hc0 : c = 0 := by simpa [hα.ne', hr0] using h0
      exact b.ne_zero a (by rw [hc, hc0, zero_smul])
    · rintro rfl
      rw [hr', Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      simp [hr0]
  · ext i j
    fin_cases i <;> fin_cases j
    · simp [Matrix.mul_apply, hr']
      linear_combination kr
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hr', hw]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hr', hw]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hw]
      linear_combination kw

end LatticeGauge

namespace LatticeGauge

open scoped _root_.Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The central block of the saddle matrix of the tower of `U(2)` and the neutral sector** (b2):
for a basis `b` of the Hermitian `2 × 2` matrices orthonormal for `τ = α re tr` (`α > 0`), each of
whose vectors is traceless or central, with a central vector `b (e 0) = r • 1` and a diagonal
traceless vector `b (e 1) = diag (w, -w)`, there is `κ₀ > 0` such that on every tower with fluxes
quantized along a traceless `t₀ = diag d` (`d 0 ≠ d 1`) and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every
`k ≤ K`, with `Σ = [[A + σ_totᵀ σ_tot, Q_kᵀ], [-Q_k, 0]]` at `U_s`, `Σ_c` its block on the indices
whose basis vector is not traceless and `Ξ = E Σ Eᴴ` its entry congruence:
`(det Σ_c)² = α^{2 m} det Ξ_{00}`, `Ξ_{00}` the block of the neutral charge `d_i - d_j = 0` and
`m` the number of links of the two levels. The `σ₃` block equals the central one
(`exists_fromBlocks_curvatureBackground_submatrix_eq_of_commute`), the two do not couple
(`exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff`), and the neutral rows of `E`
see only those two colours (`Matrix.sq_det_toSquareBlockProp_not_eq_det_toSquareBlock_zero`,
`basis_central_diagonal_pair`). -/
theorem exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero
    [Nonempty ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hbτ : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    (o : List ι) (e : Fin 2 → κ) {r w : ℝ} (hr : b (e 0) = r • 1)
    (hw : (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(w : ℂ), -(w : ℂ)]) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) {d : Fin 2 → ℝ},
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun i ↦ (d i : ℂ)) → d 0 ≠ d 1 →
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 →
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c s))
        (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ [DecidableEq (levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k))],
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L N K t₀ θ c s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ p, p = Sum.elim (fun x : levelCoordIndex ι κ L N (K - 0) ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
          (fun x : levelCoordIndex ι κ L N (K - k) ↦
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) →
      ∀ [DecidablePred p],
      ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
        LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))],
      ∀ E₀, E₀ = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
        (y : levelCoordIndex ι κ L N (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
      ∀ E₁, E₁ = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
        (y : levelCoordIndex ι κ L N (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
      ∀ q, q = Sum.elim
        (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
          d x.2.1 - d x.2.2)
        (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2) ↦
          d x.2.1 - d x.2.2) →
      ((R.toSquareBlockProp fun i ↦ ¬p i).det : ℂ) ^ 2 =
        (α : ℂ) ^ (2 * Fintype.card (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι ⊕
          LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)) *
          ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q 0).det := by
  obtain ⟨hinj, hsq, hdiag, hnp, hB⟩ := basis_central_diagonal_pair b hb hα hτ hbτ e hr hw
  obtain ⟨κ₁, hκ₁, H₁⟩ := exists_fromBlocks_curvatureBackground_submatrix_eq_of_commute
    (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) L b τ o
  obtain ⟨κ₂, hκ₂, H₂⟩ := exists_fromBlocks_curvatureBackground_apply_eq_zero_of_not_iff
    (L := L) b hb hτ o
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun N K _ t₀ d ht hd ht₀ θ c s Θ hq hΘ hκ k hk Q hQ S hS
    _ R hR p hp _ _ E₀ hE₀ E₁ hE₁ q hq' ↦ ?_⟩
  have hc0 : Commute (t₀ : Matrix (Fin 2) (Fin 2) ℂ) (b (e 0)) := by
    rw [hr, selfAdjoint.val_smul, selfAdjoint.val_one]
    exact (Commute.one_right _).smul_right r
  have hc1 : Commute (t₀ : Matrix (Fin 2) (Fin 2) ℂ) (b (e 1)) := by
    rw [ht, hw]
    change Matrix.diagonal _ * Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hRe := H₁ N K t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _)) k Q hQ S hS R hR (e 1) (e 0)
    hc1 hc0 hsq
  have hZ := H₂ N K t₀ ht₀ θ c s Θ hq hΘ (hκ.trans (min_le_right _ _)) k hk Q hQ S hS
  rw [← hR] at hZ
  have h0 : ¬Matrix.trace (b (e 0) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := (hnp (e 0)).2 rfl
  have h1 : Matrix.trace (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
    by_contra h
    exact hinj.ne (by decide : (1 : Fin 2) ≠ 0) ((hnp (e 1)).1 h)
  refine Matrix.sq_det_toSquareBlockProp_not_eq_det_toSquareBlock_zero
    (fun a ↦ (b a : Matrix (Fin 2) (Fin 2) ℂ)) e hinj hdiag hα hB hd R hRe
    (fun u w ↦ hZ _ _ ?_) (fun u w ↦ hZ _ _ ?_) p ?_ E₀ hE₀ E₁ hE₁ q hq'
  · rcases u with u | u <;> rcases w with w | w <;> simp [h0, h1]
  · rcases u with u | u <;> rcases w with w | w <;> simp [h0, h1]
  · subst hp
    rintro (⟨l, a⟩ | ⟨l, a⟩)
    · exact hnp a
    · exact hnp a

end LatticeGauge

namespace LatticeGauge

/-- **The per-site normaliser of the tower of `SU(2)` from the determinant identities** (the
bookkeeping of S19c on `su(2)`): if the `su(2)` normaliser is
`(3 m₀ - 3 m₁)/2 log 2π - ½ log det Σ_{su(2)}`, `det Σ = det Σ_{su(2)} det Σ_c` with both factors
positive, `log det Σ = 4 (m₀ + m₁) log α + ∑_a f_a` (the charge sectors) and
`2 log det Σ_c = 2 (m₀ + m₁) log α + f_0` (the neutral sector), with `m₀ = L' M D`, `m₁ = M D`,
then `M⁻¹ ·` the normaliser is
`3 D ((L' - 1)/2 log 2π - (L' + 1)/2 log α) - ½ ∑_a w_a M⁻¹ f_a`, `w_0 = ½` and `w_a = 1` otherwise.
-/
theorem inv_mul_eq_sub_sum_of_log_det_eq_traceless {X : Finset ℝ} (hX : (0 : ℝ) ∈ X) (f : ℝ → ℝ)
    {Nsu dR dRp dRc α M D L' m₀ m₁ : ℝ} (hM : 0 < M) (hdRp : 0 < dRp) (hdRc : 0 < dRc)
    (hN : Nsu = (3 * m₀ - 3 * m₁) / 2 * Real.log (2 * Real.pi) - Real.log dRp / 2)
    (hdR : dR = dRp * dRc) (hlog : Real.log dR = 4 * (m₀ + m₁) * Real.log α + ∑ a ∈ X, f a)
    (hc : 2 * Real.log dRc = 2 * (m₀ + m₁) * Real.log α + f 0) (hm₀ : m₀ = L' * M * D)
    (hm₁ : m₁ = M * D) :
    M⁻¹ * Nsu = D * 3 * ((L' - 1) / 2 * Real.log (2 * Real.pi) - (L' + 1) / 2 * Real.log α) -
      (∑ a ∈ X, (if a = 0 then (1 / 2 : ℝ) else 1) * (M⁻¹ * f a)) / 2 := by
  have hsplit : ∑ a ∈ X, (if a = 0 then (1 / 2 : ℝ) else 1) * (M⁻¹ * f a) =
      M⁻¹ * (∑ a ∈ X, f a) - M⁻¹ * f 0 / 2 := by
    have h : ∀ a ∈ X, (if a = 0 then (1 / 2 : ℝ) else 1) * (M⁻¹ * f a) =
        M⁻¹ * f a - (if a = 0 then M⁻¹ * f a / 2 else 0) := fun a _ ↦ by
      split_ifs <;> ring
    rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_ite_eq'
      X 0 (fun a ↦ M⁻¹ * f a / 2), ite_eq_left hX]
  have hp : Real.log dRp = Real.log dR - Real.log dRc := by
    rw [hdR, Real.log_mul hdRp.ne' hdRc.ne']
    ring
  rw [hsplit, hN, hp, hlog, hm₀, hm₁]
  have hc' : Real.log dRc = (M * D + L' * M * D) * Real.log α + f 0 / 2 := by
    rw [hm₀, hm₁] at hc
    linarith
  rw [hc']
  field_simp
  ring

end LatticeGauge

namespace LatticeGauge

open scoped _root_.Matrix Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The per-site normaliser of the tower of `SU(2)` at the constant curvature backgrounds is a
constant minus half the weighted sum of the per-site sector log-determinants, the neutral sector
with weight `½`** (S19c on `su(2)`): for `L ≥ 2`, a basis `b` of the Hermitian `2 × 2` matrices
orthonormal for `τ = α re tr` (`α > 0`), each of whose vectors is traceless or central, with
`b (e 0) = r • 1` and `b (e 1) = diag (w, -w)`, a traceless `t₀ = diag d` with `d 0 ≠ d 1` and
`k ≤ K`, there is `s₁ > 0` such that for `|s| ≤ s₁` and every side `N` with `2 R < L N` on whose
finest torus `s θ` is link quantized along `t₀`, with `N' = L^{K-k} N`, the tower of `SU(2)` (the
tower of `U(2)` restricted to the traceless basis vectors) has
`N'^{-|ι|} ∑_{j<k} log Z^{(j)}_{su(2)} =`
`3 |ι| ((L^{k|ι|} - 1)/2 · log 2π - (L^{k|ι|} + 1)/2 · log α)
- ½ ∑_a w_a N'^{-|ι|} log |det Ξ_{a a}|`, the sum over the charges `a = d_j - d_k` of the
diagonal blocks of `Ξ = E Σ Eᴴ` (the saddle matrix of the tower of `U(2)`), `w_0 = ½`, `w_a = 1`
for `a ≠ 0`: `det Σ_{su(2)} = det Σ / det Σ_c`
(`towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground`,
`exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp`) and
`(det Σ_c)² = α^{2 m} det Ξ_{00}`
(`exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero`). No frame and no
limit enter. -/
theorem exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum [Nonempty ι]
    (hL : 2 ≤ L) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ} (hα : 0 < α)
    (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hbτ : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (e : Fin 2 → κ) {r w : ℝ}
    (hr : b (e 0) = r • 1)
    (hw : (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(w : ℂ), -(w : ℂ)])
    {t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)} {d : Fin 2 → ℝ}
    (ht : (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal fun i ↦ (d i : ℂ)) (hd : d 0 ≠ d 1)
    (ht₀ : Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) {K k : ℕ} (hk : k ≤ K) :
    ∃ s₁ > 0, ∀ s, |s| ≤ s₁ → ∀ (N : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀ →
    ∀ [DecidableEq (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ⊕
      LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))],
    ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s)) k →
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s))
      (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
    ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
      (curvatureBackground L N K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 →
    ∀ E₀, E₀ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι κ L N (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun
      (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2))
      (y : levelCoordIndex ι κ L N (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ q, q = Sum.elim
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2)
      (fun x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (Fin 2 × Fin 2) ↦
        d x.2.1 - d x.2.2) →
    ((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L N (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b (curvatureBackground L N K t₀ θ c₀ s) j).submatrix
            Subtype.val Subtype.val)
          (fun j ↦ ((levelAxialSlice ι κ L N K o k (j + 1)).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L N K k (j + 1) //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L N K o k (j + 1)).submatrix Subtype.val Subtype.val)
          ((towerHessianMatrix b τ Finset.univ (curvatureBackground L N K t₀ θ c₀ s) k
              0).submatrix Subtype.val Subtype.val +
            ((levelAxialSlice ι κ L N K o k 0).submatrix
              (Subtype.val : {g : towerGaugeIndex ι κ L N K k 0 //
                Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L N K o k 0).submatrix Subtype.val Subtype.val) k =
      Fintype.card ι * 3 * ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 * Real.log (2 * Real.pi) -
          (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log α) -
        (∑ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
          (if a = 0 then (1 / 2 : ℝ) else 1) *
            (((towerSize L N (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
              Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
                (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖)) / 2 := by
  classical
  have hτc : ∀ x y : Matrix (Fin 2) (Fin 2) ℂ, τ (x * y) = τ (y * x) := fun x y ↦ by
    rw [hτ, hτ, Matrix.trace_mul_comm]
  obtain ⟨-, -, -, hnp, -⟩ := basis_central_diagonal_pair b hb hα hτ hbτ e hr hw
  obtain ⟨κa, hκa, Ha⟩ :=
    towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground (ι := ι) (L := L) hL b hb hτ
      hbτ ho ho'
  obtain ⟨κf, hκf, Hf⟩ :=
    exists_det_fromBlocks_curvatureBackground_eq_mul_toSquareBlockProp (ι := ι) (L := L) b hb
      hτ o
  obtain ⟨κb, hκb, Hb⟩ :=
    exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero (ι := ι)
      (L := L) b hb hα hτ hbτ o e hr hw
  obtain ⟨κs, hκs, Hs⟩ := towerLogNormaliser_eq_sub_log_det_fromBlocks_curvatureBackground
    (ι := ι) (A := Matrix (Fin 2) (Fin 2) ℂ) (L := L) hL b τ hτc hbτ ho ho'
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℝ, Θ = ∑ μ : ι, ∑ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| := ⟨_, rfl⟩
  have hΘ0 : 0 ≤ Θ := hΘ ▸ Finset.sum_nonneg fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ abs_nonneg _
  have hΘle : ∀ μ ν : ι,
      |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ := by
    intro μ ν
    rw [hΘ]
    exact (Finset.single_le_sum (f := fun ν ↦
        |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)|)
        (fun ν _ ↦ abs_nonneg _) (Finset.mem_univ ν)).trans
      (Finset.single_le_sum (f := fun μ ↦ ∑ ν : ι,
        |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)|)
        (fun μ _ ↦ Finset.sum_nonneg fun ν _ ↦ abs_nonneg _) (Finset.mem_univ μ))
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = min (min κa κf) (min κb κs) := ⟨_, rfl⟩
  have hκ₀p : 0 < κ₀ := hκ₀ ▸ lt_min (lt_min hκa hκf) (lt_min hκb hκs)
  have hL0 : (0 : ℝ) < ((L : ℝ) ^ K) ^ 2 := pow_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) K) 2
  have hX0 : 0 < (Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2 :=
    mul_pos (mul_pos (by linarith) (by linarith [norm_nonneg t₀])) hL0
  refine ⟨κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2), div_pos hκ₀p hX0,
    fun s hs N _ hNR hq _ Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' ↦ ?_⟩
  have hκ : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ := by
    have hc : 0 ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := (div_pos hκ₀p hX0).le
    have h1 : |s| * Θ ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) :=
      mul_le_mul hs (by linarith) hΘ0 hc
    have h2 : |s| * Θ * ‖t₀‖ ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) *
        (‖t₀‖ + 1) :=
      mul_le_mul h1 (by linarith [norm_nonneg t₀]) (norm_nonneg _) (mul_nonneg hc (by linarith))
    calc |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2
        ≤ κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) * (Θ + 1) * (‖t₀‖ + 1) *
          ((L : ℝ) ^ K) ^ 2 := mul_le_mul_of_nonneg_right h2 hL0.le
      _ = κ₀ / ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) *
          ((Θ + 1) * (‖t₀‖ + 1) * ((L : ℝ) ^ K) ^ 2) := by ring
      _ = κ₀ := div_mul_cancel₀ κ₀ hX0.ne'
  have hκa' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κa :=
    hκ.trans (hκ₀ ▸ (min_le_left _ _).trans (min_le_left _ _))
  have hκf' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κf :=
    hκ.trans (hκ₀ ▸ (min_le_left _ _).trans (min_le_right _ _))
  have hκb' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κb :=
    hκ.trans (hκ₀ ▸ (min_le_right _ _).trans (min_le_left _ _))
  have hκs' : |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κs :=
    hκ.trans (hκ₀ ▸ (min_le_right _ _).trans (min_le_right _ _))
  have hqf := hq.isFluxQuantizedAlong
  let _ : DecidableEq (levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k)) :=
    instDecidableEqSum
  obtain ⟨p, hp⟩ : ∃ p : levelCoordIndex ι κ L N (K - 0) ⊕ levelCoordIndex ι κ L N (K - k) → Prop,
      p = Sum.elim (fun x : levelCoordIndex ι κ L N (K - 0) ↦
        Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0)
        (fun x : levelCoordIndex ι κ L N (K - k) ↦
          Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0) := ⟨_, rfl⟩
  have Hsu := Ha N K hNR t₀ ht₀ θ c₀ s Θ hqf hΘle hκa' k hk Q hQ S hS R hR p hp
  have Hfac := Hf N K t₀ ht₀ θ c₀ s Θ hqf hΘle hκf' k hk Q hQ S hS R hR p hp
  have Hb2 := Hb N K t₀ ht hd ht₀ θ c₀ s Θ hqf hΘle hκb' k hk Q hQ S hS R hR p hp E₀ hE₀ E₁ hE₁
    q hq'
  have Hsad := (Hs N K hNR t₀ θ c₀ s Θ hqf hΘle hκs' _ rfl k hk Q hQ S hS).1
  rw [← hR] at Hsad
  have Hdet := det_fromBlocks_towerHessianMatrix_add_curvatureBackground_of_smul_reTrace
    (L := L) (N := N) hα hτ hbτ o ht θ c₀ s hk Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq'
  have himg : Finset.univ.image q = Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2 := by
    subst hq'
    ext a
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x | x, rfl⟩
      · exact ⟨x.2, rfl⟩
      · exact ⟨x.2, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨Sum.inl (⟨0, Classical.arbitrary ι⟩, p), rfl⟩
  rw [himg] at Hdet
  have hRn : R.det = α ^ Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) * ∏ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦
        d p.1 - d p.2,
        ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ := by
    rw [← Real.norm_of_nonneg Hsad.le, ← Complex.norm_real, Hdet, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hα.le, norm_prod]
  have hne : ∀ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
      ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ ≠ 0 := by
    refine Finset.prod_ne_zero_iff.1 fun h0 ↦ ?_
    have hp0 := Hsad
    rw [hRn, h0, mul_zero] at hp0
    exact lt_irrefl _ hp0
  have hlog : Real.log R.det = (Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) : ℝ) * Real.log α +
      ∑ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
        Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det‖ := by
    rw [hRn, Real.log_mul (pow_ne_zero _ hα.ne') (Finset.prod_ne_zero_iff.2 hne), Real.log_pow,
      Real.log_prod hne]
  have hRc : 0 < (R.toSquareBlockProp fun i ↦ ¬p i).det := by
    have h := Hsad
    rw [Hfac] at h
    exact pos_of_mul_pos_right h Hsu.1.le
  have hcn : (R.toSquareBlockProp fun i ↦ ¬p i).det ^ 2 =
      α ^ (2 * Fintype.card (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι ⊕
        LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)) *
        ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q 0).det‖ := by
    have h := congrArg (‖·‖) Hb2
    simp only [norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg hRc.le,
      Real.norm_of_nonneg hα.le] at h
    exact h
  have hc : 2 * Real.log (R.toSquareBlockProp fun i ↦ ¬p i).det =
      2 * ((Fintype.card (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι) : ℝ) +
        Fintype.card (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)) * Real.log α +
        Real.log ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q 0).det‖ := by
    have h0 : ‖((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q 0).det‖ ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hcn
      exact (pow_pos hRc 2).ne' hcn
    have h := congrArg Real.log hcn
    rw [Real.log_pow, Real.log_mul (pow_ne_zero _ hα.ne') h0, Real.log_pow, Fintype.card_sum]
      at h
    push_cast at h
    linarith
  have hκ4 : Fintype.card κ = 4 := by
    rw [← Module.finrank_eq_card_basis b, Module.finrank_eq_card_basis Matrix.hermitianBasis]
    simp
  have hκ3 : Fintype.card {a : κ // Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0} = 3 := by
    have h1 : Fintype.card {a : κ // ¬Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0} = 1 := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hnp), Fintype.card_subtype_eq]
    have h2 := Fintype.card_subtype_compl (fun a : κ ↦
      Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    rw [h1, hκ4] at h2
    omega
  have hcardT : ∀ m, Fintype.card {x : levelCoordIndex ι κ L N m //
      Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} =
      Fintype.card (LatticeLink (ι → ZMod (towerSize L N m)) ι) * 3 := fun m ↦ by
    rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      fun (_ : LatticeLink (ι → ZMod (towerSize L N m)) ι) (a : κ) ↦
        Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0), Fintype.card_sigma, Finset.sum_const,
      Finset.card_univ, smul_eq_mul, hκ3]
  have hcardL : ∀ m, (Fintype.card (LatticeLink (ι → ZMod (towerSize L N m)) ι) : ℝ) =
      (towerSize L N m : ℝ) ^ Fintype.card ι * Fintype.card ι := fun m ↦ by
    rw [Fintype.card_congr LatticeLink.equivProd, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    ring
  have hcardI : (Fintype.card (levelCoordIndex ι κ L N (K - 0) ⊕
      levelCoordIndex ι κ L N (K - k)) : ℝ) =
      4 * ((Fintype.card (LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι) : ℝ) +
        Fintype.card (LatticeLink (ι → ZMod (towerSize L N (K - k))) ι)) := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hκ4]
    push_cast
    ring
  have hsize : towerSize L N (K - 0) = L ^ k * towerSize L N (K - k) := by
    rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have h0X : (0 : ℝ) ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2 :=
    Finset.mem_image.2 ⟨(0, 0), Finset.mem_univ _, sub_self _⟩
  have hM : (0 : ℝ) < (towerSize L N (K - k) : ℝ) ^ Fintype.card ι :=
    pow_pos (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))) _
  refine inv_mul_eq_sub_sum_of_log_det_eq_traceless h0X _ hM Hsu.1 hRc ?_ Hfac (hlog.trans ?_) hc
    ((hcardL (K - 0)).trans ?_) (hcardL (K - k))
  · rw [Hsu.2, hcardT, hcardT]
    push_cast
    ring
  · rw [hcardI]
  · rw [hsize]
    push_cast
    ring

end LatticeGauge

namespace LatticeGauge

open Filter Topology

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **The carrier's constant-curvature reading of `B_k` on `SU(2)` at fixed `k`: the coefficient of
`s²` of the per-site normaliser of the tower of `SU(2)` is the normalised constant-curvature
coefficient of the charge sector jets with the neutral sector's weight halved** (S19 on `su(2)`):
under the hypotheses of
`exists_tendsto_towerLogNormaliser_curvatureBackground_normalisedCurvatureCoeff` at `n = 2`, for a
basis `b` each of whose vectors is traceless or central, with a central vector
`b (e 0) = r₀ • 1` and a diagonal traceless vector `b (e 1) = diag (w, -w)`, and a traceless
`t₀ = diag d` with `d 0 ≠ d 1`, there are `s₁ > 0` and the jet scales `s₀(p₀) > 0` of the sector
columns, with a jet `J` of `σ ↦ h_{p₀}(s₀(p₀) σ)` (`HasTwistedJet 1`) whose symbol of order zero is
invertible and accretive at every momentum, such that, with `Θ`, `T` as there and
`P(s) = 3 |ι| ((L^{k|ι|} - 1) / 2 · log 2π - (L^{k|ι|} + 1) / 2 · log α) - ½ ∑_a w_a T_{r a}(s)`,
`w_0 = ½`, `w_a = 1` for `a ≠ 0`:
* for `|s| ≤ s₁`, `N'^{-|ι|} ∑_{j<k} log Z^{(j)}_{su(2)}(U_s)` (the tower of `U(2)` restricted to
  the traceless basis vectors, the tower of `SU(2)`) tends to `P(s)` along the sides `N` (written
  `N + 1`) on whose finest torus `s θ` is link quantized along `t₀`;
* for every `f`, `4 / ∑ f² · (P(s) + P(-s) - 2 P(0)) / (2 s²)` tends, as `s → 0` through the nonzero
  fluxes link quantized on some side of the tower, to
  `normalisedCurvatureCoeff f c Θ δ₀ (σ ↦ h(s₀ σ))` with `c_a = -w_a / (2 s₀(r a)²)`.
Proof: the per-site normaliser of the tower of `SU(2)` is the constant minus half the weighted sum
of the per-site sector log-determinants
(`exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum`), each of which
converges as in the tower of `U(2)` (`exists_tendsto_torusLogDetPerSite_centred_column`). The
group is the print's `SU(2)` ([CA] I `original.tex` L3882-3893); the identification of this
reading with the print's `B_k` (ID-REAL) and its comparison with the regulated reference (CMP-WB)
are owed. -/
theorem exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
    (hb : ∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1)
    [DecidablePred fun a : κ ↦ Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
    {τ : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] ℝ} {α : ℝ}
    (hα : 0 < α) (hτ : ∀ x, τ x = α * (Matrix.trace x).re)
    (hbτ : ∀ a a', τ ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') = if a = a' then 1 else 0)
    {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (e : Fin 2 → κ) {r₀ w : ℝ}
    (hr₀ : b (e 0) = r₀ • 1)
    (hw : (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![(w : ℂ), -(w : ℂ)])
    (N₁ K : ℕ) [NeZero N₁]
    {t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)} {d : Fin 2 → ℝ}
    (ht : (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal fun k ↦ (d k : ℂ)) (hd : d 0 ≠ d 1)
    (ht₀ : Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c₀ : ι → ℝ) {k : ℕ} (hk : k ≤ K)
    (hN₁ : 3 ≤ towerSize L N₁ (K - k))
    (hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ)) (r : ℝ → Fin 2 × Fin 2)
    (hr : ∀ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
      d (r a).1 - d (r a).2 = a) :
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k))
        (levelCoordIndex ι κ L N₁ (K - 0) ⊕ levelCoordIndex ι κ L N₁ (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι κ L N₁ K o k 0) (fun j ↦ levelAxialSlice ι κ L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι κ L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι κ L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂ : (p₀ : Fin 2 × Fin 2) → (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} → ι → ℤ,
      (∀ p₀, ρ₂ p₀ = fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂ : (p₀ : Fin 2 × Fin 2) → (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι)
        ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) →
        LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
          LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2),
      (∀ p₀, x₂ p₀ = fun α : (ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
              ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : (p₀ : Fin 2 × Fin 2) → ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ℂ,
      (∀ p₀ s, X₂ p₀ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ p₀ α) (x₂ p₀ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : (p₀ : Fin 2 × Fin 2) → ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ p₀ s, h p₀ s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ p₀ s (u, i) (0, j))) →
    ∃ s₁ > 0, ∃ s₀ : Fin 2 × Fin 2 → ℝ, (∀ p₀, 0 < s₀ p₀) ∧
    (∀ p₀, ∃ (J : MagneticKernel.TJet ι ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})) (B : ℝ),
      MagneticKernel.HasTwistedJet 1 (fun σ ↦ ⇑(h p₀ (s₀ p₀ * σ))) J B ∧
      (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
      ∀ ξ (v : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} → ℂ),
        0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re) ∧
    ∀ Θ : Fin 2 × Fin 2 → ι → ι → ℝ, (∀ p₀, Θ p₀ = fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀ p₀)) * θ (Pi.single b 1) (Pi.single a 1)) →
    ∀ T : Fin 2 × Fin 2 → ℝ → ℝ, (∀ p₀ s, T p₀ s = MagneticKernel.perSiteLogDet ((s / s₀ p₀) •
        MagneticKernel.intPhase (Θ p₀))
        ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h p₀ s)) →
    ∀ P : ℝ → ℝ, P = (fun s ↦ Fintype.card ι * 3 *
        ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 * Real.log (2 * Real.pi) -
          (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log α) -
        (∑ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
          (if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) s) / 2) →
    (∀ s, |s| ≤ s₁ → Tendsto (fun N : ℕ ↦ ((towerSize L (N + 1) (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι κ L (N + 1) (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s) j).submatrix
            Subtype.val Subtype.val)
          (fun j ↦ ((levelAxialSlice ι κ L (N + 1) K o k (j + 1)).submatrix
            (Subtype.val : {g : towerGaugeIndex ι κ L (N + 1) K k (j + 1) //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L (N + 1) K o k (j + 1)).submatrix Subtype.val Subtype.val)
          ((towerHessianMatrix b τ Finset.univ (curvatureBackground L (N + 1) K t₀ θ c₀ s) k
              0).submatrix Subtype.val Subtype.val +
            ((levelAxialSlice ι κ L (N + 1) K o k 0).submatrix
              (Subtype.val : {g : towerGaugeIndex ι κ L (N + 1) K k 0 //
                Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι κ L (N + 1) K o k 0).submatrix Subtype.val Subtype.val) k)
      (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
      (𝓝 (P s))) ∧
    ∀ f : ι → ι → ℝ, Tendsto (fun s ↦ 4 / (∑ a, ∑ b, f a b ^ 2) *
        ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2)))
      (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
      (𝓝 (normalisedCurvatureCoeff f
        (fun i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2} ↦
          (if i.1 = 0 then (1 / 2 : ℝ) else 1) * (-(s₀ (r i) ^ 2)⁻¹ / 2))
        (fun i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2} ↦ Θ (r i))
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ((((ι → ZMod (L ^ k)) × ι)
              ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ℂ)))
        (fun i σ ↦ ⇑(h (r i) (s₀ (r i) * σ))))) := by
  intro R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ ρ₂ hρ₂ x₂ hx₂ X₂ hX₂ h hh
  have hτ' : ∃ α > 0, ∀ x, τ x = α * (Matrix.trace x).re := ⟨α, hα, hτ⟩
  have key := fun p₀ : Fin 2 × Fin 2 ↦
    exists_tendsto_torusLogDetPerSite_centred_column b hτ' hbτ ho ho' N₁ K ht θ c₀ p₀ hk hN₁ hρ
      R₂ hR₂ F₀ hF₀ F₁ hF₁ e₂ (ρ₂ p₀) (hρ₂ p₀) (x₂ p₀) (hx₂ p₀) (X₂ p₀) (hX₂ p₀) (h p₀) (hh p₀)
  choose s₀ hs₀ s₂ hs₂ H using key
  refine (exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum hL b hb hα hτ
    hbτ ho ho' e hr₀ hw ht hd ht₀ θ c₀ hk).elim fun s₃ hs₃ ↦ ?_
  obtain ⟨s₄, hs₄, hs₄le⟩ : ∃ s₄ > 0, ∀ p, s₄ ≤ s₀ p * s₂ p := by
    rcases isEmpty_or_nonempty (Fin 2 × Fin 2) with hn | hn
    · exact ⟨1, one_pos, fun p ↦ (IsEmpty.false p).elim⟩
    · exact ⟨Finset.univ.inf' Finset.univ_nonempty fun p ↦ s₀ p * s₂ p,
        (Finset.lt_inf'_iff _).2 fun p _ ↦ mul_pos (hs₀ p) (hs₂ p),
        fun p ↦ Finset.inf'_le (fun p ↦ s₀ p * s₂ p) (Finset.mem_univ p)⟩
  have hle : ∀ N : ℕ, N + 1 ≤ towerSize L (N + 1) (K - k) := fun N ↦ by
    rw [towerSize_eq]
    exact Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _)
  refine ⟨min s₃ s₄, lt_min hs₃.1 hs₄, s₀, hs₀, fun p₀ ↦ (H p₀).2.2.2.2,
    fun Θ hΘ T hT P hP ↦ ⟨fun s hs ↦ ?_, fun f ↦ ?_⟩⟩
  · have hsq : ∀ p, |s / s₀ p| ≤ s₂ p := fun p ↦ by
      rw [abs_div, abs_of_pos (hs₀ p), div_le_iff₀ (hs₀ p), mul_comm]
      exact (hs.trans (min_le_right _ _)).trans (hs₄le p)
    rcases (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀}).eq_or_neBot
      with h0 | h0
    · rw [h0]
      exact tendsto_bot
    obtain ⟨N₀, hN₀⟩ := h0.nonempty_of_mem (mem_inf_of_right (mem_principal_self _))
    have hterm : ∀ p : Fin 2 × Fin 2, Tendsto (fun N : ℕ ↦ MagneticKernel.torusLogDetPerSite
        (towerSize L (N + 1) (K - k)) ((s / s₀ p) • MagneticKernel.intPhase (Θ p))
        ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p s))
        (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
        (𝓝 (T p s)) := by
      intro p
      have hq0 := (H p).1 s (N₀ + 1) hN₀
      have hl := (H p).2.1 (s / s₀ p) (hsq p) _ (Nat.lt_of_lt_of_le (Nat.succ_pos N₀) (hle N₀))
        hq0
      rw [mul_div_cancel₀ s (hs₀ p).ne', ← hΘ p] at hl
      rw [hT p s]
      refine hl.comp ?_
      unfold MagneticKernel.quantizedAtTop
      refine tendsto_inf.2 ⟨tendsto_atTop_mono hle ((tendsto_add_atTop_nat 1).mono_left
        inf_le_left), tendsto_principal.2 ?_⟩
      refine Filter.mem_of_superset (mem_inf_of_right (mem_principal_self _)) fun N hN ↦ ?_
      have hqN := (H p).1 s (N + 1) hN
      rw [← hΘ p] at hqN
      exact hqN
    have hev : ∀ᶠ N in atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀},
        (2 * stepFrameRadius ι L < L * (N + 1) ∧ 3 ≤ towerSize L (N + 1) (K - k)) ∧
        IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀ := by
      refine Filter.Eventually.and (Filter.Eventually.filter_mono inf_le_left
        (Filter.eventually_atTop.2 ⟨2 * stepFrameRadius ι L + 3, fun N hN ↦ ⟨?_, ?_⟩⟩))
        (mem_inf_of_right (mem_principal_self _))
      · exact lt_of_lt_of_le (by omega : 2 * stepFrameRadius ι L < N + 1)
          (Nat.le_mul_of_pos_left (N + 1) (by omega : 0 < L))
      · exact (by omega : 3 ≤ N + 1).trans (hle N)
    rw [hP]
    refine Tendsto.congr' ?_ (tendsto_const_nhds.sub
      ((tendsto_finsetSum _ fun a _ ↦ (hterm (r a)).const_mul
        (if a = 0 then (1 / 2 : ℝ) else 1)).div_const 2))
    refine hev.mono fun N hN ↦ ?_
    beta_reduce
    obtain ⟨⟨hNR, h3⟩, hqN⟩ := hN
    let _ : DecidableEq (LatticeLink (ι → ZMod (towerSize L (N + 1) (K - 0))) ι × (Fin 2 × Fin 2) ⊕
        LatticeLink (ι → ZMod (towerSize L (N + 1) (K - k))) ι × (Fin 2 ×
            Fin 2)) := instDecidableEqSum
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = Matrix.towerConstraint
        (Y := fun j ↦ levelCoordIndex ι κ L (N + 1) (K - j))
        (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s)) k := ⟨_, rfl⟩
    obtain ⟨S, hS⟩ : ∃ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L (N + 1) (K - j))
        (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s))
        (levelAxialSlice ι κ L (N + 1) K o k 0)
        (fun j ↦ levelAxialSlice ι κ L (N + 1) K o k (j + 1)) k := ⟨_, rfl⟩
    obtain ⟨R, hR⟩ : ∃ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
        (curvatureBackground L (N + 1) K t₀ θ c₀ s) k 0 + Sᵀ * S) Qᵀ (-Q) 0 := ⟨_, rfl⟩
    obtain ⟨E₀, hE₀⟩ : ∃ E₀, E₀ = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - 0))) ι × (Fin 2 × Fin 2))
        (y : levelCoordIndex ι κ L (N + 1) (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) := ⟨_, rfl⟩
    obtain ⟨E₁, hE₁⟩ : ∃ E₁, E₁ = (Matrix.of fun
        (x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - k))) ι × (Fin 2 × Fin 2))
        (y : levelCoordIndex ι κ L (N + 1) (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) := ⟨_, rfl⟩
    obtain ⟨q, hq'⟩ : ∃ q, q = Sum.elim
        (fun x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - 0))) ι × (Fin 2 × Fin 2) ↦
          d x.2.1 - d x.2.2)
        (fun x : LatticeLink (ι → ZMod (towerSize L (N + 1) (K - k))) ι × (Fin 2 × Fin 2) ↦
          d x.2.1 - d x.2.2) := ⟨_, rfl⟩
    have hsize : towerSize L (N + 1) (K - 0) = L ^ k * towerSize L (N + 1) (K - k) := by
      rw [Nat.sub_zero, towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add,
        Nat.add_sub_cancel' hk]
    rw [hs₃.2 s (hs.trans (min_le_left _ _)) (N + 1) hNR hqN Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq',
      sub_right_inj, div_left_inj' two_ne_zero]
    refine Finset.sum_congr rfl fun a ha ↦
      congrArg ((if a = 0 then (1 / 2 : ℝ) else 1) * ·) ?_
    have hD := (H (r a)).2.2.2.1 s ((hs.trans (min_le_right _ _)).trans (hs₄le (r a))) (N + 1) hqN
      h3 Q hQ S hS R hR E₀ hE₀ E₁ hE₁ q hq' (ZMod.ringEquivCongr hsize.symm) _ rfl _ rfl _ rfl
    have hblk : ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q (d (r a).1 - d (r a).2)).det =
        ((Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ).toSquareBlock q a).det := by
      rw [hr a ha]
    rw [hblk, ← hΘ (r a)] at hD
    exact hD.symm
  · have hC : ∀ p : Fin 2 × Fin 2, Tendsto (fun σ ↦ (MagneticKernel.perSiteLogDet
          (σ • MagneticKernel.intPhase (Θ p))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕
                ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p (s₀ p * σ)) +
        MagneticKernel.perSiteLogDet ((-σ) • MagneticKernel.intPhase (Θ p))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕
                ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p (s₀ p * -σ)) -
        2 * MagneticKernel.perSiteLogDet ((0 : ℝ) • MagneticKernel.intPhase (Θ p))
          ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕
                ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)) ⇑(h p (s₀ p * 0))) /
          (2 * σ ^ 2))
        (𝓝[MagneticKernel.quantizedFluxes ι (Θ p)] 0)
        (𝓝 (MagneticKernel.curvatureCoeff (Θ p)
          (fun _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕
                ι) ×
            {p' : Fin 2 × Fin 2 // d p'.1 - d p'.2 = d p.1 - d p.2}) ℂ)))
          (fun σ ↦ ⇑(h p (s₀ p * σ))))) := fun p ↦ by
      have hc := (H p).2.2.1
      rw [← hΘ p] at hc
      exact hc
    have hmap : ∀ p : Fin 2 × Fin 2, Tendsto (fun s ↦ s / s₀ p)
        (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
        (𝓝[MagneticKernel.quantizedFluxes ι (Θ p)] 0) := fun p ↦ by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun s : ℝ ↦ s / s₀ p) (𝓝 0) (𝓝 (0 / s₀ p)) :=
          (continuous_id.div_const _).tendsto 0
        rw [zero_div] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
        change s / s₀ p ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ MagneticKernel.IsTorusQuantized N
          ((s / s₀ p) • MagneticKernel.intPhase (Θ p))
        refine ⟨div_ne_zero hs.1 (hs₀ p).ne', hs.2.elim fun N hN ↦ ?_⟩
        have hqN := (H p).1 s N hN.2
        rw [← hΘ p] at hqN
        refine ⟨towerSize L N (K - k), ?_, hqN⟩
        rw [towerSize_eq]
        exact Nat.mul_pos (pow_pos (NeZero.pos L) _) hN.1
    unfold normalisedCurvatureCoeff
    refine Tendsto.const_mul _ ?_
    refine Tendsto.congr' ?_ (tendsto_finsetSum Finset.univ fun
      (i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2}) _ ↦
      ((hC (r i)).comp (hmap (r i))).const_mul
        ((if i.1 = 0 then (1 / 2 : ℝ) else 1) * (-(s₀ (r i) ^ 2)⁻¹ / 2)))
    refine eventually_nhdsWithin_of_forall fun s hs ↦ ?_
    have hs0 : s ≠ 0 := hs.1
    have hhelp : ∀ (A B C' u : ℝ), u ≠ 0 →
        -(u ^ 2)⁻¹ / 2 * ((A + B - 2 * C') / (2 * (s / u) ^ 2)) =
          -(A + B - 2 * C') / (4 * s ^ 2) := fun A B C' u hu ↦ by
      field_simp
      ring
    calc _ = ∑ i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2},
          -((if i.1 = 0 then (1 / 2 : ℝ) else 1) * T (r i) s +
            (if i.1 = 0 then (1 / 2 : ℝ) else 1) * T (r i) (-s) -
            2 * ((if i.1 = 0 then (1 / 2 : ℝ) else 1) * T (r i) 0)) / (4 * s ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Function.comp_apply]
          rw [hT (r i) s, hT (r i) (-s), hT (r i) 0, neg_div (s₀ (r i)) s, zero_div, mul_neg,
            mul_zero, mul_div_cancel₀ s (hs₀ (r i)).ne', mul_assoc,
            hhelp _ _ _ _ (hs₀ (r i)).ne']
          ring
      _ = ∑ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
          -((if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) s +
            (if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) (-s) -
            2 * ((if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) 0)) / (4 * s ^ 2) :=
          Finset.sum_coe_sort (Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2)
            (fun a ↦ -((if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) s +
              (if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) (-s) -
              2 * ((if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) 0)) / (4 * s ^ 2))
      _ = (P s + P (-s) - 2 * P 0) / (2 * s ^ 2) := by
          rw [hP, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum]
          field_simp
          ring
end LatticeGauge

namespace LatticeGauge

open scoped Matrix.Norms.L2Operator in
/-- **A traceless nonflat link quantized constant curvature background** (the traceless variant of
`exists_diagonal_nonflat_isLinkQuantizedAlong_curvatureBackground`): on
`Matrix (Fin 2) (Fin 2) ℂ`, `t₀ = diag (1, -1)` (so `tr t₀ = 0`, `t₀ ∈ su(2)` up to `i`) is such
that for every `κ₀ > 0`, every depth `K` and every `N ≥ 2 R + ⌈2π ‖t₀‖ L^K / κ₀⌉ + 2`, the form
`s θ` of curvature `s = 2π / (L^K N)` in the plane `(a, b)` is link quantized along `t₀` on the
finest torus, the regime `|s| · 1 · ‖t₀‖ L^{2K} ≤ κ₀` and `2 R < L N` hold, and the background has
a plaquette holonomy `≠ 1` (`nonflat_isLinkQuantizedAlong_curvatureBackground`). -/
theorem exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground {ι : Type*}
    [Fintype ι] [LinearOrder ι] (L : ℕ) [NeZero L] {a b : ι} (hab : a < b) :
    ∃ (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧
      d 0 = 1 ∧ d 1 = -1 ∧ Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (K N : ℕ) [NeZero N],
        2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
        2 * stepFrameRadius ι L < L * N ∧
        IsLinkQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
          MagneticKernel.intPhase (planeCurvature a b)) t₀ ∧
        (∀ μ ν : ι, |MagneticKernel.intPhase (planeCurvature a b) (Pi.single μ 1) (Pi.single ν 1) -
          MagneticKernel.intPhase (planeCurvature a b) (Pi.single ν 1) (Pi.single μ 1)| ≤ 1) ∧
        |2 * Real.pi / (towerSize L N K : ℝ)| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
        ∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature a b)) c
            (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, a, b, hab⟩ ≠ 1 := by
  have hH : (Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ)).IsHermitian := by
    refine Matrix.isHermitian_diagonal_of_self_adjoint _ ?_
    funext k
    simp
  obtain ⟨t₀, ht⟩ : ∃ t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ),
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) =
        Matrix.diagonal fun k : Fin 2 ↦ (((![(1 : ℤ), -1] k : ℤ) : ℝ) : ℂ) := ⟨⟨_, hH⟩, rfl⟩
  have hper : selfAdjoint.expUnitary ((2 * Real.pi) • t₀) = 1 :=
    Matrix.expUnitary_two_pi_smul_eq_one_of_coe_eq_diagonal (d := ![(1 : ℤ), -1]) ht
  have hmin : ∀ r : ℝ, 0 < r → r < 2 * Real.pi → selfAdjoint.expUnitary (r • t₀) ≠ 1 := by
    intro r hr0 hr2 h
    obtain ⟨m, hm⟩ := (Matrix.expUnitary_smul_eq_one_iff_of_coe_eq_diagonal
      (d := fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ)) ht r).1 h 0
    have hm' : r = m * (2 * Real.pi) := by simpa using hm
    have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
    have hm0 : 0 < m := by
      by_contra hle
      have h1 : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hle
      have h2 := mul_nonpos_of_nonpos_of_nonneg h1 h2π.le
      linarith
    have hm1 : m < 1 := by
      by_contra hge
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast not_lt.1 hge
      have h2 := mul_le_mul_of_nonneg_right h1 h2π.le
      linarith
    omega
  have hv0 : ((![(1 : ℤ), -1] 0 : ℤ) : ℝ) = 1 := by simp
  have hv1 : ((![(1 : ℤ), -1] 1 : ℤ) : ℝ) = -1 := by simp
  refine ⟨t₀, fun k : Fin 2 ↦ ((![(1 : ℤ), -1] k : ℤ) : ℝ), ht, hv0, hv1, ?_,
    fun {κ₀} hκ₀ K N _ hN ↦ ?_⟩
  · rw [ht, Matrix.trace_diagonal, Fin.sum_univ_two, hv0, hv1]
    push_cast
    ring
  · have hw := nonflat_isLinkQuantizedAlong_curvatureBackground L hab hper hmin hκ₀ K N hN
    exact ⟨hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2⟩

end LatticeGauge

namespace LatticeGauge

open Filter Topology

/-- **The sides on which a link-quantized flux stays quantized are unbounded**: if the
form `φ` is link quantized along `t₀` on the finest torus of the tower above the side `N₀ > 0`, it
is on the tower above every multiple `m N₀` (`IsLinkQuantizedAlong.mul`), so the filter of the
large sides `N + 1` on which it is link quantized, along which the per-site normaliser converges
(`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff`), is nontrivial. -/
theorem neBot_atTop_inf_isLinkQuantizedAlong {A : Type*} [CStarAlgebra A] {ι : Type*}
    {L K N₀ : ℕ} (hN₀ : 0 < N₀) {φ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsLinkQuantizedAlong (towerSize L N₀ K) φ t₀) :
    (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) φ t₀}).NeBot := by
  refine Filter.frequently_iff_neBot.1 (Filter.frequently_atTop.2 fun M ↦
    ⟨(M + 1) * N₀ - 1, ?_, ?_⟩)
  · have : M + 1 ≤ (M + 1) * N₀ := Nat.le_mul_of_pos_right _ hN₀
    omega
  · have hpos : 0 < (M + 1) * N₀ := Nat.mul_pos M.succ_pos hN₀
    have e : towerSize L ((M + 1) * N₀ - 1 + 1) K = (M + 1) * towerSize L N₀ K := by
      rw [Nat.sub_add_cancel hpos, towerSize_eq, towerSize_eq]
      ring
    change IsLinkQuantizedAlong (towerSize L ((M + 1) * N₀ - 1 + 1) K) φ t₀
    rw [e]
    exact hq.mul (M + 1)

/-- **The zero flux is link quantized on every side**: `exp (i 0 t₀) = 1`. -/
theorem isLinkQuantizedAlong_zero_smul {A : Type*} [CStarAlgebra A] {ι : Type*} (M : ℕ)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (t₀ : selfAdjoint A) :
    IsLinkQuantizedAlong M ((0 : ℝ) • θ) t₀ := fun v w ↦ by
  simp [selfAdjoint.expUnitary_zero]

/-- **Link quantization of `s θ` gives that of `(-s) θ`**: `exp (-i r t₀) = exp (i r t₀)⁻¹`. -/
theorem IsLinkQuantizedAlong.neg_smul {A : Type*} [CStarAlgebra A] {ι : Type*} {M : ℕ}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} {s : ℝ}
    (hq : IsLinkQuantizedAlong M (s • θ) t₀) : IsLinkQuantizedAlong M ((-s) • θ) t₀ :=
  fun v w ↦ by
    have hneg : ∀ {r : ℝ}, selfAdjoint.expUnitary (r • t₀) = 1 →
        selfAdjoint.expUnitary ((-r) • t₀) = 1 := fun h ↦ by
      rw [_root_.neg_smul, ← expUnitary_inv, h, inv_one]
    have e : ∀ x y : ι → ℤ, ((-s) • θ) x y = -((s • θ) x y) := fun x y ↦ by
      simp only [AddMonoidHom.smul_apply, smul_eq_mul, neg_mul]
    rw [e, e]
    exact ⟨hneg (hq v w).1, hneg (hq v w).2⟩

open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal in
/-- **Joint example of the hypotheses of the tower of `SU(2)` at `τ = ½ re tr`, a traceless nonflat
background and the plane curvature** (joint witness of
`towerLogNormaliser_traceless_eq_sub_log_det_curvatureBackground`,
`exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero`,
`exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum` and
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff`): the
basis `(1, σ₁, σ₂, σ₃)` (`exists_basis_one_pauli`), each vector traceless or central and orthonormal
for `½ re tr`, with the central vector `b (e 0) = 1` and the diagonal traceless vector
`b (e 1) = σ₃ = diag (1, -1)`, and `t₀ = diag (1, -1)` (`d 0 ≠ d 1`, `tr t₀ = 0`,
`exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground`): a pair of each
charge exists; for every depth `K` the fluxes link quantized on some side of the tower accumulate
at `0` (so the second statement of the `SU(2)` coefficient theorem is not empty), and at each flux
`s = 2π / (L^K N₀)` of large `N₀` the sides `N + 1` on which `s` is link quantized are unbounded
(`neBot_atTop_inf_isLinkQuantizedAlong`: the first statement is not empty); and for every
`κ₀ > 0` and every large side `N` the regime premises of the normaliser theorems hold together at
`s = 2π / (L^K N)` (`2 R < L N`, link quantization, `Θ = 1`, `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`) and the
background is nonflat. All these hypotheses hold together here. -/
theorem exists_basis_traceless_nonflat_curvatureBackground_joint {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] {μ ν : ι} (hμν : μ < ν) :
    ∃ (b : Module.Basis (Option (Fin 3)) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
      (e : Fin 2 → Option (Fin 3)) (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (∀ a, Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∨ ∃ c : ℝ, b a = c • 1) ∧
      (∀ a a', ((1 / 2 : ℝ) • reTrace (Fin 2)) ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') =
        if a = a' then 1 else 0) ∧
      b (e 0) = (1 : ℝ) • 1 ∧
      (b (e 1) : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![((1 : ℝ) : ℂ), -((1 : ℝ) : ℂ)] ∧
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 ≠ d 1 ∧
      Matrix.trace (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = 0 ∧
      (∃ r : ℝ → Fin 2 × Fin 2, ∀ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
        d (r a).1 - d (r a).2 = a) ∧
      (2 ≤ L → ∀ τ, τ = (1 / 2 : ℝ) • reTrace (Fin 2) →
        ∀ θ, θ = MagneticKernel.intPhase (planeCurvature μ ν) →
        ∀ [DecidablePred fun a : Option (Fin 3) ↦
          Matrix.trace (b a : Matrix (Fin 2) (Fin 2) ℂ) = 0]
        (K : ℕ) {k : ℕ}, k ≤ K → ∀ (c₀ : ι → ℝ) (o : List ι),
        o = (Finset.univ : Finset ι).sort (· ≤ ·) →
        ∀ (N₁ : ℕ) [NeZero N₁], 2 * ⌈((2 * Fintype.card ι + 3 : ℝ) +
          (3 * Fintype.card ι + 2) * L * k) * (L : ℝ) ^ k⌉₊ + 3 ≤ N₁ →
        ∀ r : ℝ → Fin 2 × Fin 2, (∀ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
          d (r a).1 - d (r a).2 = a) →
    ∀ R₂ : ℝ → Matrix (levelCoordIndex ι (Option (Fin 3)) L N₁ (K - 0) ⊕ levelCoordIndex ι (Option
        (Fin 3)) L N₁ (K - k))
        (levelCoordIndex ι (Option (Fin 3)) L N₁ (K - 0) ⊕ levelCoordIndex ι (Option (Fin 3)) L N₁
            (K - k)) ℝ,
      (∀ s, R₂ s = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (centredCurvatureBackground L N₁ K t₀ θ c₀ s) k 0 +
          (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Option (Fin 3)) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι (Option (Fin 3)) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Option
                (Fin 3)) L N₁ K o k (j + 1))
            k)ᵀ *
          Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι (Option (Fin 3)) L N₁ (K - j))
            (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s))
            (levelAxialSlice ι (Option (Fin 3)) L N₁ K o k 0) (fun j ↦ levelAxialSlice ι (Option
                (Fin 3)) L N₁ K o k (j + 1)) k)
        (Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Option (Fin 3)) L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k)ᵀ
        (-Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι (Option (Fin 3)) L N₁ (K - j))
          (gaussianStepMatrix b (centredCurvatureBackground L N₁ K t₀ θ c₀ s)) k) 0) →
    ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι (Option (Fin 3)) L N₁ (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 ×
        Fin 2))
      (y : levelCoordIndex ι (Option (Fin 3)) L N₁ (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 x.2.2 else 0) →
    ∀ e₂ : ZMod (L ^ k * towerSize L N₁ (K - k)) ≃+* ZMod (towerSize L N₁ (K - 0)),
    ∀ ρ₂ : (p₀ : Fin 2 × Fin 2) → (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} → ι → ℤ,
      (∀ p₀, ρ₂ p₀ = fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N₁ K (K - k) 0)) g.1) →
    ∀ x₂ : (p₀ : Fin 2 × Fin 2) → (ι → ZMod (towerSize L N₁ (K - k))) × ((((ι → ZMod (L ^ k)) × ι)
        ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) →
        LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
          LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2),
      (∀ p₀, x₂ p₀ = fun α : (ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
              ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₂ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N₁ (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N₁ (K - 0))) ι × (Fin 2 × Fin 2) ⊕
                LatticeLink (ι → ZMod (towerSize L N₁ (K - k))) ι × (Fin 2 × Fin 2)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
    ∀ X₂ : (p₀ : Fin 2 × Fin 2) → ℝ → Matrix ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}))
        ((ι → ZMod (towerSize L N₁ (K - k))) ×
          ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d
              p₀.2})) ℂ,
      (∀ p₀ s, X₂ p₀ s = Matrix.of fun α β ↦
        (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ α.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (α.1 a).valMinAbs))⁻¹ *
        (Matrix.fromBlocks F₀ 0 0 F₁ * (R₂ s).map (algebraMap ℝ ℂ) *
          (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x₂ p₀ α) (x₂ p₀ β) *
        MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₂ p₀ β.2)
          (((L ^ k : ℕ) : ℤ) • fun a ↦ (β.1 a).valMinAbs)) →
    ∀ h : (p₀ : Fin 2 × Fin 2) → ℝ → (ι → ℤ) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})
        ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
      (∀ p₀ s, h p₀ s = Finsupp.mapDomain
        (fun (u : ι → ZMod (towerSize L N₁ (K - k))) (a : ι) ↦ (u a).valMinAbs)
        (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₂ p₀ s (u, i) (0, j))) →
    ∃ s₁ > 0, ∃ s₀ : Fin 2 × Fin 2 → ℝ, (∀ p₀, 0 < s₀ p₀) ∧
    (∀ p₀, ∃ (J : MagneticKernel.TJet ι ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2})) (B : ℝ),
      MagneticKernel.HasTwistedJet 1 (fun σ ↦ ⇑(h p₀ (s₀ p₀ * σ))) J B ∧
      (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
      ∀ ξ (v : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2} → ℂ),
        0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re) ∧
    ∀ Θ : Fin 2 × Fin 2 → ι → ι → ℝ, (∀ p₀, Θ p₀ = fun a b ↦ -((((L ^ k : ℕ) : ℝ) ^ 2) *
        ((d p₀.1 - d p₀.2) * s₀ p₀)) * θ (Pi.single b 1) (Pi.single a 1)) →
    ∀ T : Fin 2 × Fin 2 → ℝ → ℝ, (∀ p₀ s, T p₀ s = MagneticKernel.perSiteLogDet ((s / s₀ p₀) •
        MagneticKernel.intPhase (Θ p₀))
        ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ)) ⇑(h p₀ s)) →
    ∀ P : ℝ → ℝ, P = (fun s ↦ Fintype.card ι * 3 *
        ((((L : ℝ) ^ k) ^ Fintype.card ι - 1) / 2 * Real.log (2 * Real.pi) -
          (((L : ℝ) ^ k) ^ Fintype.card ι + 1) / 2 * Real.log (1 / 2)) -
        (∑ a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2,
          (if a = 0 then (1 / 2 : ℝ) else 1) * T (r a) s) / 2) →
    (∀ s, |s| ≤ s₁ → Tendsto (fun N : ℕ ↦ ((towerSize L (N + 1) (K - k) : ℝ) ^ Fintype.card ι)⁻¹ *
        Matrix.towerLogNormaliser (Y := fun j ↦ {x : levelCoordIndex ι (Option (Fin 3)) L (N + 1)
            (K - j) //
            Matrix.trace (b x.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0})
          (fun j ↦ (gaussianStepMatrix b (curvatureBackground L (N + 1) K t₀ θ c₀ s) j).submatrix
            Subtype.val Subtype.val)
          (fun j ↦ ((levelAxialSlice ι (Option (Fin 3)) L (N + 1) K o k (j + 1)).submatrix
            (Subtype.val : {g : towerGaugeIndex ι (Option (Fin 3)) L (N + 1) K k (j + 1) //
              Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι (Option (Fin 3)) L (N + 1) K o k (j + 1)).submatrix Subtype.val
                Subtype.val)
          ((towerHessianMatrix b τ Finset.univ (curvatureBackground L (N + 1) K t₀ θ c₀ s) k
              0).submatrix Subtype.val Subtype.val +
            ((levelAxialSlice ι (Option (Fin 3)) L (N + 1) K o k 0).submatrix
              (Subtype.val : {g : towerGaugeIndex ι (Option (Fin 3)) L (N + 1) K k 0 //
                Matrix.trace (b g.2 : Matrix (Fin 2) (Fin 2) ℂ) = 0} → _) Subtype.val)ᵀ *
            (levelAxialSlice ι (Option (Fin 3)) L (N + 1) K o k 0).submatrix Subtype.val
                Subtype.val) k)
      (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K) (s • θ) t₀})
      (𝓝 (P s))) ∧
    ∀ f : ι → ι → ℝ, Tendsto (fun s ↦ 4 / (∑ a, ∑ b, f a b ^ 2) *
        ((P s + P (-s) - 2 * P 0) / (2 * s ^ 2)))
      (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K) (s • θ) t₀}] 0)
      (𝓝 (normalisedCurvatureCoeff f
        (fun i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2} ↦
          (if i.1 = 0 then (1 / 2 : ℝ) else 1) * (-(s₀ (r i) ^ 2)⁻¹ / 2))
        (fun i : {a // a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2} ↦ Θ (r i))
        (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ((((ι → ZMod (L ^ k)) × ι)
              ⊕ ι) ×
          {p : Fin 2 × Fin 2 // d p.1 - d p.2 = d (r i).1 - d (r i).2}) ℂ)))
        (fun i σ ↦ ⇑(h (r i) (s₀ (r i) * σ)))))) ∧
      ∀ K : ℕ, (𝓝[{s | s ≠ 0 ∧ ∃ N : ℕ, 0 < N ∧ IsLinkQuantizedAlong (towerSize L N K)
          (s • MagneticKernel.intPhase (planeCurvature μ ν)) t₀}] (0 : ℝ)).NeBot ∧
        (∀ (N₀ : ℕ) [NeZero N₀],
          2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2 ≤ N₀ →
          (atTop ⊓ 𝓟 {N : ℕ | IsLinkQuantizedAlong (towerSize L (N + 1) K)
            ((2 * Real.pi / (towerSize L N₀ K : ℝ)) • MagneticKernel.intPhase (planeCurvature μ ν))
              t₀}).NeBot) ∧
        ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ (N : ℕ) [NeZero N],
          2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2 ≤ N →
          2 * stepFrameRadius ι L < L * N ∧
          IsLinkQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
            MagneticKernel.intPhase (planeCurvature μ ν)) t₀ ∧
          (∀ μ' ν' : ι, |MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single μ' 1)
            (Pi.single ν' 1) - MagneticKernel.intPhase (planeCurvature μ ν) (Pi.single ν' 1)
              (Pi.single μ' 1)| ≤ 1) ∧
          |2 * Real.pi / (towerSize L N K : ℝ)| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
          ∀ c : ι → ℝ, plaquetteHolonomy (Pi.single · 1)
            (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature μ ν)) c
              (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, μ, ν, hμν⟩ ≠ 1 := by
  obtain ⟨b, hb1, hbp, hb, hbτ⟩ := exists_basis_one_pauli
  obtain ⟨t₀, d, ht, hd0, hd1, htr, hW⟩ :=
    exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := ι) L hμν
  have hbτ' : ∀ a a', ((1 / 2 : ℝ) • reTrace (Fin 2)) ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') =
      if a = a' then 1 else 0 := fun a a' ↦ by
    rw [← hbτ a a']
    simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
  have hr₀ : b (![none, some 2] 0) = (1 : ℝ) • 1 := by
    refine Subtype.ext ?_
    change (b none : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [hb1, selfAdjoint.val_smul, selfAdjoint.val_one, one_smul]
  have hw : (b (![none, some 2] 1) : Matrix (Fin 2) (Fin 2) ℂ) =
      Matrix.diagonal ![((1 : ℝ) : ℂ), -((1 : ℝ) : ℂ)] := by
    change (b (some 2) : Matrix (Fin 2) (Fin 2) ℂ) = _
    rw [hbp]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.pauli]
  have hd : d 0 ≠ d 1 := by
    rw [hd0, hd1]
    norm_num
  refine ⟨b, ![none, some 2], t₀, d, hb, hbτ', hr₀, hw, ht, hd, htr, ?_, ?_,
    fun K ↦ ⟨?_, fun N₀ _ hN₀ ↦ neBot_atTop_inf_isLinkQuantizedAlong (NeZero.pos N₀)
      (hW one_pos K N₀ hN₀).2.1, fun {κ₀} hκ₀ N _ hN ↦ hW hκ₀ K N hN⟩⟩
  · have hex : ∀ a : ℝ, ∃ p : Fin 2 × Fin 2,
        a ∈ Finset.univ.image (fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2) → d p.1 - d p.2 = a :=
      fun a ↦ by
        by_cases ha : a ∈ Finset.univ.image fun p : Fin 2 × Fin 2 ↦ d p.1 - d p.2
        · obtain ⟨p, -, hp⟩ := Finset.mem_image.1 ha
          exact ⟨p, fun _ ↦ hp⟩
        · exact ⟨(0, 0), fun h ↦ absurd h ha⟩
    choose r' hr' using hex
    exact ⟨r', fun a ha ↦ hr' a ha⟩
  · intro hL τ hτ θ hθ _ K k hk c₀ o ho N₁ _ hN₁ r hr
    have hle : ∀ (M j : ℕ), M ≤ towerSize L M j := fun M j ↦ by
      rw [towerSize_eq]
      exact Nat.le_mul_of_pos_left M (pow_pos (NeZero.pos L) j)
    have h3 : 3 ≤ towerSize L N₁ (K - k) := (by omega : 3 ≤ N₁).trans (hle N₁ (K - k))
    have hN₁r : ((2 * ⌈((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
        (L : ℝ) ^ k⌉₊ + 3 : ℕ) : ℝ) ≤ (towerSize L N₁ K : ℝ) := by
      exact_mod_cast hN₁.trans (hle N₁ K)
    have hc := Nat.le_ceil (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
      (L : ℝ) ^ k)
    have hρ : 2 * (((2 * Fintype.card ι + 3 : ℝ) + (3 * Fintype.card ι + 2) * L * k) *
        (L : ℝ) ^ k + 1) < (towerSize L N₁ K : ℝ) := by
      push_cast at hN₁r
      linarith
    have hnd : o.Nodup := by
      rw [ho]
      exact Finset.sort_nodup _ _
    have hall : ∀ a, a ∈ o := fun a ↦ by
      rw [ho]
      exact (Finset.mem_sort _).2 (Finset.mem_univ a)
    have : Nonempty ι := ⟨μ⟩
    subst hτ hθ
    have hτ' : ∀ x : Matrix (Fin 2) (Fin 2) ℂ,
        ((1 / 2 : ℝ) • reTrace (Fin 2)) x = 1 / 2 * (Matrix.trace x).re := fun x ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
    exact exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff hL b hb
      (by norm_num) hτ' hbτ' hnd hall ![none, some 2] hr₀ hw N₁ K ht hd htr _ c₀ hk h3 hρ r hr
  · obtain ⟨N₀, hN₀⟩ : ∃ N₀ : ℕ,
        N₀ = 2 * stepFrameRadius ι L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / 1⌉₊ + 2 := ⟨_, rfl⟩
    have hpos : ∀ m : ℕ, 0 < towerSize L (m + N₀) K := fun m ↦ by
      rw [towerSize_eq]
      exact Nat.mul_pos (pow_pos (NeZero.pos L) K) (by omega)
    have hle' : ∀ m : ℕ, m ≤ towerSize L (m + N₀) K := fun m ↦ by
      rw [towerSize_eq]
      exact (Nat.le_add_right m N₀).trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) K))
    refine mem_closure_iff_nhdsWithin_neBot.1 (mem_closure_of_tendsto
      (f := fun m : ℕ ↦ 2 * Real.pi / (towerSize L (m + N₀) K : ℝ)) (b := atTop) ?_
      (Eventually.of_forall fun m ↦ ⟨?_, m + N₀, by omega, ?_⟩))
    · exact (tendsto_const_div_atTop_nhds_zero_nat (2 * Real.pi)).comp
        (tendsto_atTop_mono hle' tendsto_id)
    · exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Nat.cast_ne_zero.2 (hpos m).ne')
    · have : NeZero (m + N₀) := ⟨by omega⟩
      exact (hW one_pos K (m + N₀) (by omega)).2.1

end LatticeGauge

namespace LatticeGauge

open Real MagneticSymbol
open scoped _root_.Matrix Matrix.Norms.L2Operator NNReal

/-- **The neutral part of the regulated reference is bounded uniformly in the scale**:
in four dimensions there is `C` with
`|4 / ∑ f² · ∑_{j, j'} [τ_j = τ_{j'}] sectorRegulated (τ_j - τ_{j'}) ((τ_j + τ_{j'}) / 2) f η| ≤ C`
for every antisymmetric `f ≠ 0` and `0 < η ≤ 1`. `regulatedReferenceCoeff` weights every pair
`(j, j')` by `1` (the reference of `U(N)`); its pairs of equal charges are the neutral sectors, of
charge `0`, whose heat coefficient has no logarithm (`exists_abs_sectorReference_sub_le` at
`q = 0`) and which the regulator changes by `O(∑ f²)` (`exists_abs_sectorRegulated_sub_le`). So a
coefficient whose neutral sector carries a weight other than that of `U(N)` (the neutral weight
`½` of `SU(2)`, `exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff`) is compared
with the reference whose neutral part is reweighted, at the cost of a constant uniform in `k`. -/
theorem exists_abs_neutral_regulatedReference_le {ι N : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype N] (hd : Fintype.card ι = 4) (τ : N → ℝ) :
    ∃ C, ∀ f : ι → ι → ℝ, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ η : ℝ, 0 < η → η ≤ 1 →
      |4 / (∑ a, ∑ b, f a b ^ 2) * ∑ j, ∑ j', if τ j = τ j' then
        sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η else 0| ≤ C := by
  choose C₀ hC₀ using fun j j' : N ↦
    exists_abs_sectorReference_sub_le (ι := ι) hd (τ j - τ j') ((τ j + τ j') / 2)
  choose C₁ hC₁ using fun j j' : N ↦
    exists_abs_sectorRegulated_sub_le (ι := ι) hd (τ j - τ j') ((τ j + τ j') / 2)
  refine ⟨4 * ∑ j, ∑ j', (|C₀ j j'| + |C₁ j j'|), fun f hf hf0 η hη hη1 ↦ ?_⟩
  have hFpos : 0 < ∑ a, ∑ b, f a b ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hf0
    obtain ⟨b, hb⟩ := Function.ne_iff.1 ha
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hb) ?_
    calc f a b ^ 2 ≤ ∑ b', f a b' ^ 2 :=
          Finset.single_le_sum (fun b' _ ↦ sq_nonneg (f a b')) (Finset.mem_univ b)
      _ ≤ ∑ a, ∑ b, f a b ^ 2 := Finset.single_le_sum (f := fun a' ↦ ∑ b', f a' b' ^ 2)
          (fun a' _ ↦ Finset.sum_nonneg fun b' _ ↦ sq_nonneg _) (Finset.mem_univ a)
  have hterm : ∀ j j' : N, |if τ j = τ j' then
      sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η else 0| ≤
        (|C₀ j j'| + |C₁ j j'|) * ∑ a, ∑ b, f a b ^ 2 := fun j j' ↦ by
    split_ifs with hjj
    · have hq : τ j - τ j' = 0 := sub_eq_zero.2 hjj
      have hs := hC₀ j j' f hf η hη hη1
      have hr := hC₁ j j' f η hη hη1
      have h0 : 11 / (96 * π ^ 2) * (τ j - τ j') ^ 2 * (∑ a, ∑ b, f a b ^ 2) * Real.log η⁻¹ =
          0 := by rw [hq]; ring
      rw [h0, sub_zero] at hs
      calc |sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η|
          ≤ |sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η -
              sectorReference (τ j - τ j') ((τ j + τ j') / 2) f η| +
            |sectorReference (τ j - τ j') ((τ j + τ j') / 2) f η| := by
            linarith [abs_sub_abs_le_abs_sub (sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η)
              (sectorReference (τ j - τ j') ((τ j + τ j') / 2) f η)]
        _ ≤ C₁ j j' * (∑ a, ∑ b, f a b ^ 2) + C₀ j j' * (∑ a, ∑ b, f a b ^ 2) := add_le_add hr hs
        _ ≤ (|C₀ j j'| + |C₁ j j'|) * ∑ a, ∑ b, f a b ^ 2 := by
            rw [add_mul, add_comm]
            exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hFpos.le)
              (mul_le_mul_of_nonneg_right (le_abs_self _) hFpos.le)
    · rw [abs_zero]
      positivity
  have hsum : |∑ j, ∑ j', if τ j = τ j' then
      sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η else 0| ≤
        (∑ j, ∑ j', (|C₀ j j'| + |C₁ j j'|)) * ∑ a, ∑ b, f a b ^ 2 := by
    rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j' _ ↦ hterm j j')
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 / ∑ a, ∑ b, f a b ^ 2)]
  calc 4 / (∑ a, ∑ b, f a b ^ 2) * |∑ j, ∑ j', if τ j = τ j' then
        sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f η else 0|
      ≤ 4 / (∑ a, ∑ b, f a b ^ 2) *
          ((∑ j, ∑ j', (|C₀ j j'| + |C₁ j j'|)) * ∑ a, ∑ b, f a b ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 4 * ∑ j, ∑ j', (|C₀ j j'| + |C₁ j j'|) := by field_simp

/-- **The one-loop law for families with exported jets** (with the
matching reference): for every weight `w` of the neutral part there is a constant `C`, depending on
the dimension `4`, on `τ` and on `w` alone, such that for every antisymmetric `f ≠ 0`, every
`L > 1`, every scale `k` and every weighted family `hᵢ(σ)` each of which has a jet `Jᵢ`
(`HasTwistedJet 1`) whose symbol of order zero is invertible and accretive at every momentum (the
data exported by S19b, `exists_tendsto_torusLogDetPerSite_centred_column`, and by
`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff` for `hᵢ(σ) = h(s₀ σ)`), with
phases of rational direction, there are such jets `J` with: the normalised coefficient is
`4 / ∑ f² · ∑_i c_i Re 𝒯₂(1 → Jᵢ)` (`normalisedCurvatureCoeff_single_zero_one_eq`), and if that
number is within `C'` of the reference `R - w R⁰` at the scale `L^{-k}` (`R` =
`regulatedReferenceCoeff`, the reference of `U(N)`, `R⁰` its neutral part,
`exists_abs_neutral_regulatedReference_le`) then `|B - k c₀| ≤ C' + C`
(`exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le`). **Which reference**:
the coefficient of `SU(2)` counts the neutral sector with weight `½`
(`exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff`), so its matching reference
is `w = ½`; `w = 0` is the reference of `U(N)`. The neutral part is
bounded uniformly in `k`, so the two comparisons differ by a constant. The comparison (CMP-WB) is
the premise; it is not proved here. -/
theorem exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le {ι N : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype N] (hd : Fintype.card ι = 4) (τ : N → ℝ) (w : ℝ) :
    ∃ C : ℝ, ∀ {f : ι → ι → ℝ}, (∀ a b, f b a = -f a b) → f ≠ 0 → ∀ {L : ℝ}, 1 < L →
      ∀ (k : ℕ) {S : Type*} [Fintype S] {n : S → Type*} [∀ i, Fintype (n i)]
        [∀ i, DecidableEq (n i)] (c : S → ℝ) {Θ : S → ι → ι → ℝ}
        {h : ∀ i, ℝ → (ι → ℤ) → Matrix (n i) (n i) ℂ},
      (∀ i, ∃ (J : MagneticKernel.TJet ι (n i)) (B : ℝ), MagneticKernel.HasTwistedJet 1 (h i) J B ∧
        (∀ ξ, IsUnit (MagneticKernel.symbT J.k₀ ξ)) ∧
        ∀ ξ (v : n i → ℂ), 0 ≤ (star v ⬝ᵥ (MagneticKernel.symbT J.k₀ ξ *ᵥ v)).re) →
      (∀ i, ∃ r : ℝ, r ≠ 0 ∧ ∀ a b, ∃ z : ℤ, r * Θ i a b = z) →
      ∃ J : ∀ i, MagneticKernel.TJet ι (n i),
        (∀ i, ∃ B, MagneticKernel.HasTwistedJet 1 (h i) (J i) B) ∧
        normalisedCurvatureCoeff f c Θ
            (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h =
          4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i * (regulatorTransgression (Θ i) 0
            (MagneticKernel.TJet.one : MagneticKernel.TJet ι (n i)).symb (J i).symb).re ∧
        ∀ {C' : ℝ}, |4 / (∑ a, ∑ b, f a b ^ 2) * ∑ i, c i *
            (regulatorTransgression (Θ i) 0
              (MagneticKernel.TJet.one : MagneticKernel.TJet ι (n i)).symb (J i).symb).re -
          (regulatedReferenceCoeff τ f (L ^ k)⁻¹ - w * (4 / (∑ a, ∑ b, f a b ^ 2) *
            ∑ j, ∑ j', if τ j = τ j' then
              sectorRegulated (τ j - τ j') ((τ j + τ j') / 2) f (L ^ k)⁻¹ else 0))| ≤ C' →
        |normalisedCurvatureCoeff f c Θ
            (fun i _ ↦ ⇑(Finsupp.single (0 : ι → ℤ) (1 : Matrix (n i) (n i) ℂ))) h -
          k * oneLoopConstant (casimirConstant τ) L| ≤ C' + C := by
  classical
  obtain ⟨C, hC⟩ := exists_forall_abs_normalisedCurvatureCoeff_single_zero_one_sub_le hd τ
  obtain ⟨Cn, hCn⟩ := exists_abs_neutral_regulatedReference_le (ι := ι) hd τ
  have key : ∀ {C' T R X : ℝ}, |T - (R - w * X)| ≤ C' → |X| ≤ Cn → |T - R| ≤ C' + |w| * Cn :=
    fun {C' T R X} h1 h2 ↦ by
      calc |T - R| = |(T - (R - w * X)) - w * X| := by ring_nf
        _ ≤ |T - (R - w * X)| + |w * X| := abs_sub _ _
        _ ≤ C' + |w| * Cn := by
            rw [abs_mul]
            exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg w))
  refine ⟨C + |w| * Cn, fun {f} hf hf0 {L} hL k S _ n _ _ c Θ h hjet hΘ ↦ ?_⟩
  choose J B hB hu hacc using hjet
  have hη : 0 < (L ^ k)⁻¹ := inv_pos.2 (pow_pos (zero_lt_one.trans hL) k)
  have hη1 : (L ^ k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hL.le)
  exact ⟨J, fun i ↦ ⟨B i, hB i⟩,
    normalisedCurvatureCoeff_single_zero_one_eq f c (ε := fun _ ↦ 1) (fun _ ↦ one_pos) hB hu hacc
      hΘ,
    fun hreg ↦ (hC hf hf0 hL k c (ε := fun _ ↦ 1) (fun _ ↦ one_pos) hB hu hacc hΘ
      (key hreg (hCn f hf hf0 _ hη hη1))).trans_eq (by ring)⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.backgroundHessian_smul_eq_of_commute' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.backgroundHessian_smul_eq_of_commute

/-- info:
'LatticeGauge.towerHessianMatrix_apply_eq_of_commute' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_apply_eq_of_commute

/-- info:
'LatticeGauge.exists_fromBlocks_curvatureBackground_submatrix_eq_of_commute' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fromBlocks_curvatureBackground_submatrix_eq_of_commute

/-- info:
'LatticeGauge.basis_central_diagonal_pair' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.basis_central_diagonal_pair

/-- info:
'LatticeGauge.exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sq_det_toSquareBlockProp_eq_det_toSquareBlock_zero

/-- info:
'LatticeGauge.inv_mul_eq_sub_sum_of_log_det_eq_traceless' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.inv_mul_eq_sub_sum_of_log_det_eq_traceless

/-- info:
'LatticeGauge.exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_inv_mul_towerLogNormaliser_traceless_curvatureBackground_eq_sub_sum

/-- info:
'LatticeGauge.exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_tendsto_towerLogNormaliser_traceless_normalisedCurvatureCoeff

/-- info:
'LatticeGauge.exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground

/-- info:
'LatticeGauge.exists_basis_traceless_nonflat_curvatureBackground_joint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_basis_traceless_nonflat_curvatureBackground_joint

/-- info:
'LatticeGauge.neBot_atTop_inf_isLinkQuantizedAlong' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.neBot_atTop_inf_isLinkQuantizedAlong

/-- info:
'LatticeGauge.isLinkQuantizedAlong_zero_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isLinkQuantizedAlong_zero_smul

/-- info:
'LatticeGauge.IsLinkQuantizedAlong.neg_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.IsLinkQuantizedAlong.neg_smul

/-- info:
'LatticeGauge.exists_abs_neutral_regulatedReference_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_abs_neutral_regulatedReference_le

/-- info:
'LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_forall_abs_normalisedCurvatureCoeff_of_exists_jet_sub_le
