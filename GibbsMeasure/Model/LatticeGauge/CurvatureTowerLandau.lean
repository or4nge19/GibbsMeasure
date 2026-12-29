/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerGlue
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.GaugeShearLandau
public import GibbsMeasure.Model.LatticeGauge.TowerNeutralSector

/-!
# The tower normaliser in the Landau slice of the corrected block-sum average

The matrices of the determinant-one shear (`Matrix.det_one_sub_mul_mul_eq_one_and`) at the Gaussian
tower of a background `U`, in the coordinates `levelBasis b` of the fields and `levelSiteBasis b`
of the gauge functions: the fine gauge directions `X = D(U)`, the coarse ones `X_c = D(Ū^{K-k}(U))`,
the restriction `ρ` to the sites of level `K - k`, the average of gauge functions `T = Q'_{K-k}(U)`,
the contour potential `Λ = Λ_{K-k}(U)`, the block-sum average `Q^B = Q^B_{K-k}(U)` and the
coordinate isometry `C_R` of the gauge columns of the tower (`X C_R = towerGaugeMatrix`):

* `exists_towerGaugeIndex_sum_equiv`: the columns of the tower and the sites of level `K - k`
  partition the fine sites (with the basis index);
* `exists_towerGaugeIndex_frame`: `[C_R | ρᵀ]` is orthogonal and `X C_R = towerGaugeMatrix`;
* `exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq`: **the identities of the shear at the
  tower**, uniformly in the volume at every background whose loops are near `1`:
  `Q_k X = X_c ρ` (the root covariance of the averages), `Λ X = ρ - T` (the contour potential of a
  gauge direction) and `Q^B = Q_k - X_c Λ` (the block-sum average is the root average corrected by
  the coarse gauge direction of the contour potential), with `Q_k` the composed constraint of the
  Gaussian tower (the block-sum average of T. Bałaban, CMP 99 (1985), 389, (3.13)–(3.15), and the
  contour potential of CMP 98 (1985), 17, (111)–(112));
* `exists_mul_eq_one_towerGaugeAverage_curvatureBackground`: at the constant curvature backgrounds
  `U_s` a simultaneous right inverse `ρ E = T E = 1` exists (the onto property of `Q'` on the gauge
  functions vanishing at the sites of level `K - k`);
* `exists_posDef_landau_curvatureBackground`: in four dimensions, the Landau form
  `A + X R Xᵀ + Q^Bᵀ Q^B` at `U_s` is positive definite (the gauge-fixed coercivity of the block-sum
  form, `exists_forall_le_gaugeFixed_curvatureBackground`, with weight `m^{d-4} = 1`, and the
  identification of its projection with `R = K (Kᵀ K)⁻¹ Kᵀ`, `K = Xᵀ X C_B`);
* `towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero`: at a critical point of the
  plaquette action, `A X = 0` for the Hessian matrix `A` and the matrix `X` of `D(U)`;
* `towerLogNormaliser_eq_landau_curvatureBackground`: **the tower normaliser at `U_s` in the
  Landau slice of the corrected block-sum average** (four dimensions):
  `∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + X R Xᵀ + Q^Bᵀ Q^B)
    + ½ log det (1 + M(A + X R Xᵀ, Q^B)) + log det P_s + ½ log det K_s`
  for every basis `C_B` of `ker T` (`R = K (Kᵀ K)⁻¹ Kᵀ`, `K = Xᵀ X C_B`, `P_s = Xᵀ X + a Tᵀ T`,
  `K_s = T P_s⁻² Tᵀ`, `a > 0`): `Matrix.towerLogNormaliser_eq_landau` at `U_s` with the data above
  (the Gram matrix of the Landau slice by `Matrix.isUnit_det_landauGram_of_shear`, the basis of
  `ker T` by `Matrix.exists_kernelBasis_of_shear`);
* `exists_landau_curvatureBackground_joint`: all its hypotheses hold together at a nonflat
  background (`Fin 4`, `2 × 2` matrices, `τ = ½ re tr`, `t₀ = diag (1, -1)`, every `κ₀`, large
  sides).
-/

@[expose] public section

open Matrix

namespace LatticeGauge

/-- **The gauge columns of a tower of `k` steps and the sites of level `K - k` partition the fine
sites**: `g ↦ (site g, basisIndex g)` on the columns of `towerGaugeMatrix` and
`(z, a) ↦ (levelEmbedN z, a)` on the sites of level `K - k` form together an equivalence onto the
fine sites (with a basis index): a fine site is a root of depth `k` or has a unique depth `j < k`
(`towerGaugeIndex.eq_of_site_eq`, `towerGaugeIndex.site_notMem`). -/
theorem exists_towerGaugeIndex_sum_equiv {ι κ : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
    [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K) :
    ∃ eg : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ⊕
        ((ι → ZMod (towerSize L N (K - k))) × κ) ≃ (ι → ZMod (towerSize L N K)) × κ,
      (∀ g, eg (Sum.inl g) = (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g)) ∧
      ∀ z a, eg (Sum.inr (z, a)) = (levelEmbedN L N K (K - k) z, a) := by
  classical
  let F : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ⊕
      ((ι → ZMod (towerSize L N (K - k))) × κ) → (ι → ZMod (towerSize L N K)) × κ :=
    Sum.elim (fun g ↦ (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g))
      (fun p ↦ (levelEmbedN L N K (K - k) p.1, p.2))
  have hroot : ∀ z : ι → ZMod (towerSize L N (K - k)),
      levelEmbedN L N K (K - k) z ∈ towerRoots L N K k :=
    fun z ↦ (mem_towerRoots_iff rfl).2 ⟨z, rfl⟩
  have hinj : Function.Injective F := by
    rintro (g | ⟨z, a⟩) (g' | ⟨z', a'⟩) h
    · exact congrArg Sum.inl (towerGaugeIndex.eq_of_site_eq hk (congrArg Prod.fst h)
        (congrArg Prod.snd h))
    · have h1 : towerGaugeIndex.site g = levelEmbedN L N K (K - k) z' := congrArg Prod.fst h
      exact (towerGaugeIndex.site_notMem hk g (by rw [h1]; exact hroot z')).elim
    · have h1 : levelEmbedN L N K (K - k) z = towerGaugeIndex.site g' := congrArg Prod.fst h
      exact (towerGaugeIndex.site_notMem hk g' (by rw [← h1]; exact hroot z)).elim
    · have h1 : levelEmbedN L N K (K - k) z = levelEmbedN L N K (K - k) z' :=
        congrArg Prod.fst h
      have h2 : a = a' := congrArg Prod.snd h
      rw [levelEmbedN_injective (Nat.sub_le K k) h1, h2]
  have hsurj : Function.Surjective F := by
    rintro ⟨x, a⟩
    by_cases hx : x ∈ towerRoots L N K k
    · obtain ⟨w, hw⟩ := (mem_towerRoots_iff rfl).1 hx
      exact ⟨Sum.inr (w, a), by simp [F, hw]⟩
    · have hx0 : x ∈ towerRoots L N K 0 :=
        (mem_towerRoots_iff (Nat.sub_zero K)).2 ⟨x, by rw [levelEmbedN_self_eq_id]; rfl⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero fun h0 ↦ hx (h0 ▸ hx0)
      have hex : ∃ d, x ∉ towerRoots L N K (d + 1) := ⟨k - 1, by rwa [Nat.sub_add_cancel hk0]⟩
      obtain ⟨d, hd1, hdmin⟩ : ∃ d, x ∉ towerRoots L N K (d + 1) ∧
          ∀ m < d, x ∈ towerRoots L N K (m + 1) :=
        ⟨Nat.find hex, Nat.find_spec hex, fun m hm ↦ not_not.1 (Nat.find_min hex hm)⟩
      have hdk : d < k := by
        by_contra hdk
        have h' := hdmin (k - 1) (by omega)
        rw [Nat.sub_add_cancel hk0] at h'
        exact hx h'
      rcases d with _ | j
      · exact ⟨Sum.inl (Sum.inl (⟨x, hx0, hd1, hdk⟩, a)), rfl⟩
      · have hxj : x ∈ towerRoots L N K (j + 1) := hdmin j (Nat.lt_succ_self j)
        exact ⟨Sum.inl (Sum.inr ⟨⟨j, by omega⟩, (⟨x, hxj, hd1, hdk⟩, a)⟩), rfl⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun g ↦ rfl, fun z a ↦ rfl⟩

/-- **The coordinate frame of the gauge columns**: for `k ≤ K`, the coordinate isometry `C_R` of
the columns (`C_R x g = [x = (site g, basisIndex g)]`), the restriction `ρ` to the sites of level
`K - k` (the matrix of `ω ↦ ω ∘ levelEmbedN` in `levelSiteBasis`) and the matrix `X` of the gauge
directions `D(U)` have `C_Rᵀ C_R = 1`, `ρ ρᵀ = 1`, `ρ C_R = 0` (`[C_R | ρᵀ]` is the matrix of
the bijection `eg` of `exists_towerGaugeIndex_sum_equiv`, with entry `[eg y = x]` at `(x, y)`) and
`X C_R = towerGaugeMatrix b U k`. -/
theorem exists_towerGaugeIndex_frame {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
    [Fintype κ] [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N] {k : ℕ} (hk : k ≤ K)
    (b : Module.Basis κ ℝ (selfAdjoint A))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (CR : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ)
    (hCR : CR = Matrix.of fun x g ↦
      if (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g) = x then 1 else 0)
    (ρ : Matrix ((ι → ZMod (towerSize L N (K - k))) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ)
    (hρ : ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K (K - k))))
    (X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ)
    (hX : X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
      (gaugeDirection (Pi.single · 1) U).toLinearMap) :
    ∃ _ : (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ⊕
        ((ι → ZMod (towerSize L N (K - k))) × κ) ≃ (ι → ZMod (towerSize L N K)) × κ,
      CRᵀ * CR = 1 ∧ ρ * ρᵀ = 1 ∧ ρ * CR = 0 ∧ X * CR = towerGaugeMatrix b U k := by
  obtain ⟨eg, hl, hr⟩ := exists_towerGaugeIndex_sum_equiv (ι := ι) (κ := κ) (L := L) (N := N) hk
  have hrepr : ∀ (i : ℕ) (f : (ι → ZMod (towerSize L N i)) → selfAdjoint A)
      (g : (ι → ZMod (towerSize L N i)) × κ),
      (levelSiteBasis (ι := ι) (L := L) (N := N) b i).repr f g = b.repr (f g.1) g.2 :=
    fun i f g ↦ by simp [levelSiteBasis]
  have hCR' : ∀ x g, CR x g = if eg (Sum.inl g) = x then 1 else 0 := fun x g ↦ by
    rw [hCR, hl]
    rfl
  have hρ' : ∀ i x, ρ i x = if eg (Sum.inr i) = x then 1 else 0 := by
    rintro ⟨z, a⟩ ⟨x, a'⟩
    rw [hρ, hr, LinearMap.toMatrix_apply, hrepr, levelSiteBasis_apply, LinearMap.funLeft_apply]
    dsimp only
    by_cases h1 : levelEmbedN L N K (K - k) z = x
    · subst h1
      by_cases h2 : a' = a
      · subst h2
        simp
      · simp [Ne.symm h2]
    · simp [h1]
  have hXC : X * CR = towerGaugeMatrix b U k := by
    ext r g
    simp only [Matrix.mul_apply, hCR', mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
    rw [hl, hX, LinearMap.toMatrix_apply, levelSiteBasis_apply]
    rfl
  obtain ⟨h1, h2, h3⟩ := Matrix.transpose_mul_self_eq_one_and_of_sum_equiv eg hCR' hρ'
  exact ⟨eg, h1, h2, h3, hXC⟩

/-- **The identities of the shear at a tower**: there is `r > 0` such that on every tower, at
every background whose loops of every level are within `r` of `1`, for every choice of contours
and `k ≤ K`, in the bases `levelBasis b` and `levelSiteBasis b`: `Q_k X = X_c ρ`, `Λ X = ρ - T`
and `Q^B = Q_k - X_c Λ`. Here `Q_k` is the composed constraint of the Gaussian tower
(`exists_towerConstraint_gaussianStepMatrix_uniform`), `X`, `X_c` the matrices of the gauge
directions of `U` and of `Ū^{K-k}(U)`, `ρ` the restriction to the sites of level `K - k`, and `T`,
`Λ`, `Q^B` the matrices of `towerGaugeAverage`, `towerContourPotential`, `towerBlockSumAverage`
of level `K - k` (`exists_towerAverageDeriv_gaugeDirection`,
`exists_towerBlockSumAverage_gaugeDirection`, `exists_towerBlockSumAverage_eq_sub`): the
hypotheses `hQX`, `hΛX`, `hQB` of `Matrix.towerLogNormaliser_eq_landau`. -/
theorem exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq {ι A κ : Type*} [Fintype ι]
    [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] (L : ℕ) [NeZero L]
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
      TowerLoopsNear A L N K r U → ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))},
      IsContourChoice F → ∀ k ≤ K,
      ∀ X, X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
        (gaugeDirection (Pi.single · 1) U).toLinearMap →
      ∀ Xc, Xc = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (levelBasis b (K - k))
        (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k))).toLinearMap →
      ∀ ρ, ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K (K - k))) →
      ∀ T, T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)) (towerGaugeAverage F U (K - k)) →
      ∀ Λ, Λ = LinearMap.toMatrix (levelBasis b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)) (towerContourPotential F U (K - k)) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage F U (K - k)) →
      Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k * X = Xc * ρ ∧ Λ * X = ρ - T ∧
        QB = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k - Xc * Λ := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerConstraint_gaussianStepMatrix_uniform (ι := ι) (A := A)
    (L := L) b
  obtain ⟨r₂, hr₂, H₂⟩ := exists_towerAverageDeriv_gaugeDirection (ι := ι) (A := A) (L := L)
  obtain ⟨r₃, hr₃, H₃⟩ := exists_towerBlockSumAverage_gaugeDirection (ι := ι) (A := A) (L := L)
  obtain ⟨r₄, hr₄, H₄⟩ := exists_towerBlockSumAverage_eq_sub (ι := ι) (A := A) (L := L)
  refine ⟨min (min r₁ r₂) (min r₃ r₄), lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),
    fun N K _ U hU F hF k hk X hX Xc hXc ρ hρ T hT Λ hΛ QB hQB ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hU₃ : TowerLoopsNear A L N K r₃ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hU₄ : TowerLoopsNear A L N K r₄ U := fun i hi c t ht ↦
    (hU i hi c t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  rw [H₁ N K U hU₁ k hk]
  subst hX hXc hρ hT hΛ hQB
  refine ⟨?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_comp]
    refine congrArg (LinearMap.toMatrix _ _) (LinearMap.ext fun ω ↦ ?_)
    change towerAverageDeriv U (K - k) (gaugeDirection (Pi.single · 1) U ω) =
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k))
        (ω ∘ levelEmbedN L N K (K - k))
    exact H₂ N K U hU₂ (Nat.sub_le K k) ω
  · rw [← LinearMap.toMatrix_comp]
    refine (congrArg (LinearMap.toMatrix _ _) (LinearMap.ext fun ω ↦ ?_)).trans
      (map_sub (LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))) _ _)
    change towerContourPotential F U (K - k) (gaugeDirection (Pi.single · 1) U ω) =
      ω ∘ levelEmbedN L N K (K - k) - towerGaugeAverage F U (K - k) ω
    exact (H₃ N K U hU₃ hF (Nat.sub_le K k) ω).2
  · rw [← LinearMap.toMatrix_comp]
    refine (congrArg (LinearMap.toMatrix _ _) (LinearMap.ext fun Y ↦ ?_)).trans
      (map_sub (LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))) _ _)
    change towerBlockSumAverage F U (K - k) Y = towerAverageDeriv U (K - k) Y -
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k))
        (towerContourPotential F U (K - k) Y)
    exact H₄ N K U hU₄ F (Nat.sub_le K k) Y

/-- **A simultaneous right inverse at the constant curvature backgrounds**: there is `κ₀ > 0` such
that for `L ≥ 2`, every choice of contours and every `U_s` in the regime, for `k ≤ K` with
`ρ ρᵀ = 1` some `E` has `ρ E = T E = 1`, `T` the matrix of `Q'_{K-k}(U_s)`: at `k = 0`, `T = ρ` and
`E = ρᵀ`; at `k ≥ 1` by the onto property of `Q'` on the gauge functions vanishing at the sites of
level `K - k` (`exists_towerGaugeAverage_eq_curvatureBackground`,
`Matrix.exists_mul_eq_one_and_mul_eq_one_of_forall_exists`). -/
theorem exists_mul_eq_one_towerGaugeAverage_curvatureBackground {ι A κ : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] (L : ℕ) [NeZero L]
    (hL : 1 < L) (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
      (c : ι → ℝ) (s Θ : ℝ), IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s →
      ∀ {F : (ι → ℤ) → Finset (List (ι × Bool))}, IsContourChoice F → ∀ k ≤ K,
      ∀ ρ, ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K (K - k))) →
      ∀ T, T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)) (towerGaugeAverage F U (K - k)) →
      ρ * ρᵀ = 1 → ∃ E : Matrix ((ι → ZMod (towerSize L N K)) × κ)
        ((ι → ZMod (towerSize L N (K - k))) × κ) ℝ, ρ * E = 1 ∧ T * E = 1 := by
  obtain ⟨κ₀, hκ₀, H⟩ := exists_towerGaugeAverage_eq_curvatureBackground (ι := ι) (A := A) L hL
  refine ⟨κ₀, hκ₀, fun N K _ t₀ θ c s Θ hq hΘ hκ U hU F hF k hk ρ hρ T hT hρρ ↦ ?_⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨ρᵀ, hρρ, ?_⟩
    have hTρ : T = ρ := by
      rw [hT, hρ, towerGaugeAverage_of_le F U (le_of_eq (Nat.sub_zero K).symm)]
    rw [hTρ]
    exact hρρ
  · refine Matrix.exists_mul_eq_one_and_mul_eq_one_of_forall_exists hρρ fun y ↦ ?_
    subst hU
    obtain ⟨ω, hω0, hωζ⟩ := H N K t₀ θ c s Θ hq hΘ hκ hF (i := K - k) (by omega)
      ((levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)).equivFun.symm y)
    refine ⟨(levelSiteBasis (ι := ι) (L := L) (N := N) b K).equivFun ω, ?_, ?_⟩
    · rw [hρ, toMatrix_mulVec_eq_equivFun, LinearEquiv.symm_apply_apply]
      change (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)).equivFun
        (ω ∘ levelEmbedN L N K (K - k)) = 0
      rw [hω0, map_zero]
    · rw [hT, toMatrix_mulVec_eq_equivFun, LinearEquiv.symm_apply_apply, hωζ,
        LinearEquiv.apply_symm_apply]

/-- **`hL` at the constant curvature backgrounds in four dimensions**: there is `κ₀ > 0` such that
for `L ≥ 2`, a basis `b` orthonormal for a cyclic `τ` and every tower with `2 R < L N`, at every
`U_s` in the regime, for `k ≤ K` and every `C_B` with `T C_B = 0` spanning `ker T` and `Kᵀ K`
invertible (`K = Xᵀ X C_B`), the Landau form `A + X R Xᵀ + Q^Bᵀ Q^B`, `R = K (Kᵀ K)⁻¹ Kᵀ`, with `A`
the Hessian matrix, is positive definite: the gauge-fixed coercivity of the block-sum form
(`exists_forall_le_gaugeFixed_curvatureBackground`, weight `m^{d-4} = 1` at `d = 4`) and
`Matrix.posDef_landau_of_forall_le`. -/
theorem exists_posDef_landau_curvatureBackground {ι A κ : Type*} [Fintype ι] [LinearOrder ι]
    [Nonempty ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L] (hL : 2 ≤ L)
    (hd : Fintype.card ι = 4) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ X, X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
        (gaugeDirection (Pi.single · 1) U).toLinearMap →
      ∀ T, T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (towerGaugeAverage contourFamily U (K - k)) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∀ CB : Matrix ((ι → ZMod (towerSize L N K)) × κ)
        (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
      T * CB = 0 → (∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
      IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det →
      (towerHessianMatrix b τ Finset.univ U k 0 +
        X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ +
        QBᵀ * QB).PosDef := by
  obtain ⟨κ₀, hκ₀, K', hK', Hc⟩ := exists_forall_le_gaugeFixed_curvatureBackground (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk X hX T hT QB hQB CB hTCB hker hKK ↦
    ?_⟩
  have hX' : X = Matrix.of fun r g ↦ (levelBasis b K).repr
      (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r := by
    rw [hX, of_repr_gaugeDirection_eq_toMatrix]
  obtain ⟨R, hRN, -, hkill, hco⟩ := Hc N K hN t₀ θ c s Θ hq hΘ hκ U hU k hk X hX' QB hQB
  have hS : ∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ↔
      T *ᵥ μ = 0 := by
    intro μ
    rw [hT, toMatrix_mulVec_eq_equivFun, levelSiteBasis_equivFun_symm_apply,
      LinearEquiv.map_eq_zero_iff]
  have hA : (towerHessianMatrix b τ Finset.univ U k 0)ᵀ =
      towerHessianMatrix b τ Finset.univ U k 0 := by
    subst hU
    exact (towerHessianMatrix_curvatureBackground b τ hτ c hq k k).1
  have hm : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  refine Matrix.posDef_landau_of_forall_le (S := fun μ ↦ T *ᵥ μ = 0) (R := R)
    (γ := (((L : ℝ) ^ k) ^ 2)⁻¹) hA (by positivity) hK' (fun w ↦ ?_) hker hKK
    (fun μ hμ ↦ hRN μ ((hS μ).2 hμ)) (fun v hv ↦ hkill v fun μ hμ ↦ hv μ ((hS μ).1 hμ))
    (fun x ↦ ?_)
  · rw [mulVec_mulVec, hTCB, zero_mulVec]
  · have h := hco x
    simpa only [hd, Nat.cast_ofNat, sub_self, zpow_zero, one_mul] using h

/-- **At a critical point of the plaquette action the Hessian annihilates the gauge directions**
(matrix form): if `d S(exp (i Y) U)|₀ = 0` for the plaquette action `S` of a trace, the Hessian
matrix with zero multipliers times the matrix `X` of `D(U)` (in `levelSiteBasis b`, `levelBasis b`)
is `0` (`towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero`). -/
theorem towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero {ι A κ : Type*}
    [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {L N K : ℕ}
    [NeZero L] [NeZero N] (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι))
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hcrit : fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ P (twistField U Y)) 0 = 0)
    (m : ℕ) :
    towerHessianMatrix b τ P U m 0 *
      LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
        (gaugeDirection (Pi.single · 1) U).toLinearMap = 0 := by
  rw [← of_repr_gaugeDirection_eq_toMatrix]
  ext i g
  have h := congrFun ((towerHessianMatrix_mulVec_repr_gaugeDirection_of_fderiv_eq_zero b τ hτ P
    hcrit m).2 (Pi.single g.1 (b g.2))) i
  simpa [Matrix.mul_apply, mulVec, dotProduct] using h

/-- **The tower normaliser at the constant curvature backgrounds in the Landau slice of the
corrected block-sum average** (four dimensions): there is `κ₀ > 0` such that for `L ≥ 2`, a cyclic
`τ`, a basis `b` orthonormal for `τ` and every tower with `2 R < L N`, at every background
`U = U_s` with fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every tower of
`k ≤ K` steps, with `X` the matrix of the gauge directions `D(U)`, `T` that of the average of gauge
functions `Q'_{K-k}(U)` and `Q^B` that of the block-sum average `Q^B_{K-k}(U)` (canonical contours
`contourFamily`): a basis `C_B` of `ker T` with `Kᵀ K` invertible exists, `K = Xᵀ X C_B`, and for
every such basis and every `a > 0`,
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + X R Xᵀ + Q^Bᵀ Q^B)
  + ½ log det (1 + M(A + X R Xᵀ, Q^B)) + log det P_s + ½ log det K_s`,
with `R = K (Kᵀ K)⁻¹ Kᵀ` the Landau projection (independent of the basis,
`Matrix.landauProjection_eq_of_forall_span`), `P_s = Xᵀ X + a Tᵀ T`, `K_s = T P_s⁻² Tᵀ`, `A` the
Hessian matrix of the plaquette action with zero multipliers and `Z^{(j)}` the normalisers of the
tower with the axial slices of the levels. Every Jacobian, coarea and ghost factor is kept. Proof:
`Matrix.towerLogNormaliser_eq_landau` at `U_s`, with the shear identities
(`exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq`), the frame
(`exists_towerGaugeIndex_frame`), the right inverse
(`exists_mul_eq_one_towerGaugeAverage_curvatureBackground`), the basis
(`Matrix.exists_kernelBasis_of_shear`), `|det (σ_tot D)| = 1`
(`exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix`), `A X = 0`
(`towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero`) and the positivity of the
Landau form (`exists_posDef_landau_curvatureBackground`). -/
theorem towerLogNormaliser_eq_landau_curvatureBackground {ι A κ : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (hd : Fintype.card ι = 4) {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x))
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ X, X = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K) (levelBasis b K)
        (gaugeDirection (Pi.single · 1) U).toLinearMap →
      ∀ T, T = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
        (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
        (towerGaugeAverage contourFamily U (K - k)) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      (∃ CB : Matrix ((ι → ZMod (towerSize L N K)) × κ)
          (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
        T * CB = 0 ∧ (∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) ∧
          IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det) ∧
      ∀ CB : Matrix ((ι → ZMod (towerSize L N K)) × κ)
          (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
        T * CB = 0 → (∀ μ, T *ᵥ μ = 0 → ∃ w, CB *ᵥ w = μ) →
        IsUnit ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB)).det → ∀ a : ℝ, 0 < a →
        Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U)
            (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ *
              levelAxialSlice ι κ L N K o k (j + 1))
            (towerHessianMatrix b τ Finset.univ U k 0 +
              (levelAxialSlice ι κ L N K o k 0)ᵀ * levelAxialSlice ι κ L N K o k 0) k =
          ((Fintype.card (levelCoordIndex ι κ L N (K - 0)) : ℝ) -
              Fintype.card (levelCoordIndex ι κ L N (K - k))) / 2 * Real.log (2 * Real.pi) -
            Real.log (towerHessianMatrix b τ Finset.univ U k 0 + X * (Xᵀ * X * CB *
              ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ + QBᵀ * QB).det / 2 +
            Real.log (1 + Matrix.marginalPrecision (towerHessianMatrix b τ Finset.univ U k 0 +
              X * (Xᵀ * X * CB * ((Xᵀ * X * CB)ᵀ * (Xᵀ * X * CB))⁻¹ * (Xᵀ * X * CB)ᵀ) * Xᵀ)
                QB).det / 2 +
            Real.log (Xᵀ * X + a • (Tᵀ * T)).det +
            Real.log (T * ((Xᵀ * X + a • (Tᵀ * T))⁻¹ * (Xᵀ * X + a • (Tᵀ * T))⁻¹) * Tᵀ).det /
              2 := by
  obtain ⟨κ₁, hκ₁, Hσ⟩ :=
    exists_curvatureBackground_abs_det_towerSlice_mul_towerGaugeMatrix (A := A) L b ho ho'
  obtain ⟨κ₂, hκ₂, Hq⟩ := exists_curvatureBackground_isUnit_det_gaussianStepMatrix (ι := ι) L b
  obtain ⟨r₃, hr₃, H9⟩ :=
    exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq (ι := ι) (A := A) L b
  obtain ⟨κ₃, hκ₃, Hl⟩ := exists_towerLoopsNear_curvatureBackground (ι := ι) (A := A) L hr₃
  obtain ⟨κ₄, hκ₄, HE⟩ :=
    exists_mul_eq_one_towerGaugeAverage_curvatureBackground (ι := ι) (A := A) L (by omega) b
  obtain ⟨κ₅, hκ₅, HL⟩ := exists_posDef_landau_curvatureBackground hL hd hτ hb
  refine ⟨min κ₁ (min κ₂ (min κ₃ (min κ₄ κ₅))),
    lt_min hκ₁ (lt_min hκ₂ (lt_min hκ₃ (lt_min hκ₄ hκ₅))),
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk X hX T hT QB hQB ↦ ?_⟩
  have h₁ := hκ.trans (min_le_left _ _)
  have h₂ := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₃ := ((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have h₄ := (((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_left _ _)
  have h₅ := (((hκ.trans (min_le_right _ _)).trans (min_le_right _ _)).trans
    (min_le_right _ _)).trans (min_le_right _ _)
  obtain ⟨CR, hCRdef⟩ : ∃ CR : Matrix ((ι → ZMod (towerSize L N K)) × κ)
      (towerGaugeIndex ι κ L N K k 0 ⊕ Σ j : Fin k, towerGaugeIndex ι κ L N K k (j + 1)) ℝ,
      CR = Matrix.of fun x g ↦
        if (towerGaugeIndex.site g, towerGaugeIndex.basisIndex g) = x then 1 else 0 := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = LinearMap.toMatrix (levelSiteBasis (ι := ι) (L := L) (N := N) b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (LinearMap.funLeft ℝ (selfAdjoint A) (levelEmbedN L N K (K - k))) := ⟨_, rfl⟩
  obtain ⟨Xc, hXc⟩ : ∃ Xc, Xc = LinearMap.toMatrix
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k)) (levelBasis b (K - k))
      (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U (K - k))).toLinearMap := ⟨_, rfl⟩
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = LinearMap.toMatrix (levelBasis b K)
      (levelSiteBasis (ι := ι) (L := L) (N := N) b (K - k))
      (towerContourPotential contourFamily U (K - k)) := ⟨_, rfl⟩
  obtain ⟨eg, hCRR, hρρ, hρC, hXC⟩ := exists_towerGaugeIndex_frame hk b U CR hCRdef ρ hρdef X hX
  have hl : TowerLoopsNear A L N K r₃ U := by
    rw [hU]
    exact Hl N K t₀ θ c s Θ hq hΘ h₃
  obtain ⟨hQX, hΛX, hQB'⟩ := H9 N K U hl (isContourChoice_contourFamily (ι := ι)) k hk X hX Xc hXc
    ρ hρdef T hT Λ hΛ QB hQB
  obtain ⟨E, hρE, hTE⟩ := HE N K t₀ θ c s Θ hq hΘ h₄ U hU (isContourChoice_contourFamily (ι := ι))
    k hk ρ hρdef T hT hρρ
  obtain ⟨CB₀, hΦC, hTCB₀, hker₀⟩ := Matrix.exists_kernelBasis_of_shear eg hρE hTE hρC hCRR hρρ
  have hσD : |(Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k * (X * CR)).det| = 1 := by
    rw [hXC, hU]
    exact Hσ N K t₀ θ c s Θ hq hΘ h₁ k hk
  have hσu : IsUnit (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
      (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
      (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k * (X * CR)).det :=
    isUnit_iff_ne_zero.2 fun h0 ↦ by
      rw [h0, abs_zero] at hσD
      exact zero_ne_one hσD
  have hGram₀ := Matrix.isUnit_det_landauGram_of_shear eg hΛX hρE hTE hρC hCRR hρρ hΦC hσu
  have hA : (towerHessianMatrix b τ Finset.univ U k 0)ᵀ =
      towerHessianMatrix b τ Finset.univ U k 0 := by
    rw [hU]
    exact (towerHessianMatrix_curvatureBackground b τ hτ c hq k k).1
  have hAX : towerHessianMatrix b τ Finset.univ U k 0 * X = 0 := by
    rw [hX, hU]
    exact towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero b τ hτ _
      (fderiv_plaquetteAction_twistField_curvatureBackground_eq_zero τ hτ c hq) k
  have hL' := HL N K hN t₀ θ c s Θ hq hΘ h₅ U hU k hk X hX T hT QB hQB CB₀ hTCB₀ hker₀ hGram₀
  have hqU : ∀ j < k, IsUnit (gaussianStepMatrix b U j * (gaussianStepMatrix b U j)ᵀ).det := by
    intro j hj
    rw [hU]
    exact Hq N K hN t₀ θ c s Θ hq hΘ h₂ j (hj.trans_le hk)
  refine ⟨⟨CB₀, hTCB₀, hker₀, hGram₀⟩, fun CB hTCB hker hGram a ha ↦ ?_⟩
  have hP := Matrix.landauProjection_eq_of_forall_span (Δ := Xᵀ * X) (C := CB₀) (C' := CB)
    (S := fun μ ↦ T *ᵥ μ = 0)
    (fun w ↦ show T *ᵥ (CB₀ *ᵥ w) = 0 by rw [mulVec_mulVec, hTCB₀, zero_mulVec]) hker₀
    (fun w ↦ show T *ᵥ (CB *ᵥ w) = 0 by rw [mulVec_mulVec, hTCB, zero_mulVec]) hker hGram₀ hGram
  rw [hP]
  exact Matrix.towerLogNormaliser_eq_landau (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
    (G := towerGaugeIndex ι κ L N K k) (gaussianStepMatrix b U) hA
    (levelAxialSlice ι κ L N K o k 0) (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k hqU eg ha
    hAX hQX hΛX hQB' hρE hTE hρC hCRR hρρ hΦC hσD hL'

open scoped Matrix.Norms.L2Operator in
/-- **Joint example of the hypotheses of `towerLogNormaliser_eq_landau_curvatureBackground` at a
nonflat background**: in four dimensions (`ι = Fin 4`), on `A = Matrix (Fin 2) (Fin 2) ℂ` with
`τ = ½ re tr` (cyclic) and the basis `(1, σ₁, σ₂, σ₃)` (orthonormal for `τ`,
`exists_basis_one_pauli`), the directions of `Fin 4` listed in order (no repetition, every
direction) and `t₀ = diag (1, -1)`: for every `κ₀ > 0` and every depth `K` there is `N₀` such that
for every `N ≥ N₀` the form `s θ` of curvature `s = 2π / (L^K N)` in the plane `(0, 1)` is
quantized along `t₀` on the finest torus, `Θ = 1` bounds its curvatures,
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, `2 R < L N`, and the background `U_s` has a plaquette holonomy `≠ 1`
(`exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground`). With `L ≥ 2` these
are all the hypotheses of the theorem; the regime premises hold for every `κ₀`, in particular for
the theorem's. -/
theorem exists_landau_curvatureBackground_joint (L : ℕ) [NeZero L] :
    ∃ (b : Module.Basis (Option (Fin 3)) ℝ (selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)))
      (t₀ : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) (d : Fin 2 → ℝ),
      (∀ x y : Matrix (Fin 2) (Fin 2) ℂ, ((1 / 2 : ℝ) • reTrace (Fin 2)) (x * y) =
        ((1 / 2 : ℝ) • reTrace (Fin 2)) (y * x)) ∧
      (∀ a a', ((1 / 2 : ℝ) • reTrace (Fin 2)) ((b a : Matrix (Fin 2) (Fin 2) ℂ) * b a') =
        if a = a' then 1 else 0) ∧
      ((Finset.univ : Finset (Fin 4)).sort (· ≤ ·)).Nodup ∧
      (∀ μ : Fin 4, μ ∈ (Finset.univ : Finset (Fin 4)).sort (· ≤ ·)) ∧
      (t₀ : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun k ↦ (d k : ℂ)) ∧ d 0 = 1 ∧
      d 1 = -1 ∧
      ∀ {κ₀ : ℝ}, 0 < κ₀ → ∀ K : ℕ, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N →
        2 * stepFrameRadius (Fin 4) L < L * N ∧
        IsFluxQuantizedAlong (towerSize L N K) ((2 * Real.pi / (towerSize L N K : ℝ)) •
          MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1)) t₀ ∧
        (∀ μ ν : Fin 4, |MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1) (Pi.single μ 1)
          (Pi.single ν 1) - MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1)
            (Pi.single ν 1) (Pi.single μ 1)| ≤ 1) ∧
        |2 * Real.pi / (towerSize L N K : ℝ)| * 1 * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ ∧
        ∀ c : Fin 4 → ℝ, plaquetteHolonomy (Pi.single · 1)
          (curvatureBackground L N K t₀ (MagneticKernel.intPhase (planeCurvature (0 : Fin 4) 1)) c
            (2 * Real.pi / (towerSize L N K : ℝ))) ⟨0, 0, 1, by decide⟩ ≠ 1 := by
  obtain ⟨b, -, -, -, hbτ⟩ := exists_basis_one_pauli
  obtain ⟨t₀, d, ht, hd0, hd1, -, hW⟩ :=
    exists_diagonal_traceless_nonflat_isLinkQuantizedAlong_curvatureBackground (ι := Fin 4) L
      (show (0 : Fin 4) < 1 by decide)
  refine ⟨b, t₀, d, fun x y ↦ ?_, fun a a' ↦ ?_, Finset.sort_nodup _ _,
    fun μ ↦ (Finset.mem_sort _).2 (Finset.mem_univ μ), ht, hd0, hd1, fun {κ₀} hκ₀ K ↦
      ⟨2 * stepFrameRadius (Fin 4) L + ⌈2 * Real.pi * ‖t₀‖ * (L : ℝ) ^ K / κ₀⌉₊ + 2,
        fun N _ hN ↦ ?_⟩⟩
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rw [reTrace_mul_comm]
  · rw [← hbτ a a']
    simp only [FunLike.coe_smul, Pi.smul_apply, reTrace_apply, smul_eq_mul]
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hW hκ₀ K N hN
    exact ⟨h1, h2.isFluxQuantizedAlong, h3, h4, h5⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.exists_towerGaugeIndex_sum_equiv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerGaugeIndex_sum_equiv

/-- info:
'LatticeGauge.exists_towerGaugeIndex_frame' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerGaugeIndex_frame

/-- info:
'LatticeGauge.exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerConstraint_mul_eq_and_towerBlockSumAverage_eq

/-- info:
'LatticeGauge.exists_mul_eq_one_towerGaugeAverage_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mul_eq_one_towerGaugeAverage_curvatureBackground

/-- info:
'LatticeGauge.exists_posDef_landau_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_posDef_landau_curvatureBackground

/-- info:
'LatticeGauge.towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_mul_toMatrix_gaugeDirection_of_fderiv_eq_zero

/-- info:
'LatticeGauge.towerLogNormaliser_eq_landau_curvatureBackground' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerLogNormaliser_eq_landau_curvatureBackground

/-- info:
'LatticeGauge.exists_landau_curvatureBackground_joint' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_landau_curvatureBackground_joint
