/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LandauTowerColour
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainHessianCoercive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementCurved
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeComplementTraceless

/-!
# Coercivity and the constrained Green operator on the chosen colours

On the joint kernel of the actual tower rows the gauge term and the bond penalty
vanish after inclusion into the ambient colour space. The second variation on
the smaller space is the principal submatrix, so no invariance of the Hessian
is needed. The constrained inverse is taken on the smaller space itself.
-/

@[expose] public section

open Finset Matrix Function
open scoped ComplexOrder

variable {ι A κ η : Type*} [Fintype ι] [LinearOrder ι]
  [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Fintype κ] [DecidableEq κ]
  [Fintype η] [DecidableEq η] {𝔤 : Submodule ℝ A}

local notation "τᵣ" t:arg => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass t : A →L[ℂ] ℂ))

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows

omit [Fintype η] in
/-- The weighted lower bound on the joint kernel and the resulting energy estimate
for the constrained Green operator. The perturbation is controlled only from above
on this kernel. All constants precede both the tower depth and the averaging depth. -/
theorem exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le_of_colour
    (b : Module.Basis κ ℝ 𝔤)
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
    (hb : ∀ c c', (τᵣ τ) ((b c : A) * b c') = if c = c' then 1 else 0)
    [Finite η] (B : Module.Basis η ℝ (selfAdjoint A))
    (hB : ∀ i j, (τᵣ τ) ((B i : A) * B j) = if i = j then 1 else 0)
    [Nonempty ι] [Nontrivial A] [FiniteDimensional ℂ A] {L : ℕ} [NeZero L]
    (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C αs ϱs : ℝ, ∃ νs : ℕ, 0 < C ∧ 0 < αs ∧
    ∀ (N K : ℕ) [NeZero N], νs ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), k ≤ K →
      IsMultiscaleGeometry L k Ω →
      ∀ ϱ : ℝ, ϱs ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          αs / layerScale L k Ω p.site ^ 2) →
      ∀ hW : ∀ l, 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A (W l)),
      (∀ i Y, (∀ l, (Y l : A) ∈ 𝔤) → ∀ c,
        (towerBlockSumAverage contourFamily W i Y c : A) ∈ 𝔤) →
      (∀ c, layerCorner L k Ω c = c → ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        (∀ x, ∀ y ∈ 𝔤, (τᵣ τ) (y * (ω x : A)) = 0) → ∀ y ∈ 𝔤, (τᵣ τ) (y *
          (towerGaugeAverage contourFamily W (K - layer k Ω c) ω
            (towerIndex L N K (K - layer k Ω c) c) : A)) = 0) →
      let U := fun l ↦
        LinearMap.toEuclideanUnitary (LinearMap.restrict (Unitary.conjRep ℝ A (W l)) (hW l)) b
          (Unitary.transpose_toMatrix_restrict_conjRep_mul_self
            (τ := τᵣ τ) (fun x y ↦ congrArg Complex.re (htr x y)) hb (hW l))
      ∀ Qb : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L k Ω × κ)
        (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Qb = Matrix.of (fun r p ↦
        (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
          (τᵣ τ) ((b r.2 : A) * (towerBlockSumAverage contourFamily W (K - r.1.1.1.1)
            (Pi.single ⟨p.1.1, p.1.2⟩ (Submodule.inclusion h𝔤 (b p.2)))
            ⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩ : A)) : ℝ) : ℂ)) →
      ∀ Q' : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℂ,
      Q' = Matrix.of (fun r p ↦ if layerCorner L k Ω r.1 = r.1 then
        ((L : ℂ) ^ (Fintype.card ι * layer k Ω r.1)) *
          ((τᵣ τ) ((b r.2 : A) * (towerGaugeAverage contourFamily W (K - layer k Ω r.1)
            (Pi.single p.1 (Submodule.inclusion h𝔤 (b p.2)))
            (towerIndex L N K (K - layer k Ω r.1) r.1) : A)) : ℂ) else 0) →
      let X := ι → ZMod (towerSize L N K)
      let D := (torusDiffMatrix U).submatrix id
        (Subtype.val : {x : X × κ // x.1 ∈ (univ : Finset X)} → _)
      let R := multiscaleLandauProjection univ L k Ω U Q' a
      let Sπ := 1 - D * multiscaleLandauGauge univ L k Ω U Q' a
      let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) (τᵣ τ) univ W
      let Δπ := Sπᴴ * H * Sπ
      let Z := LinearMap.ker (Qb.toEuclideanLin.restrictScalars ℝ) ⊓
        LinearMap.ker ((R * Dᴴ).toEuclideanLin.restrictScalars ℝ)
      let Γ := fun i : (X × ι) × κ ↦ (layerScale L k Ω i.1.1 ^ 2)⁻¹
      (∀ v ∈ Z, ∑ i, Γ i * ‖v i‖ ^ 2 ≤ C * RCLike.re (star v.ofLp ⬝ᵥ (Δπ *ᵥ v.ofLp))) ∧
      ∀ (Ξ : Matrix ((X × ι) × κ) ((X × ι) × κ) ℂ) (δ : ℝ), C * δ < 1 →
        (∀ v ∈ Z, RCLike.re (star v.ofLp ⬝ᵥ (Ξ *ᵥ v.ofLp)) ≤ δ * ∑ i, Γ i * ‖v i‖ ^ 2) →
        ∃ hp : Z.IsPosOn ((Δπ - Ξ).toEuclideanLin.restrictScalars ℝ),
          ∀ f : EuclideanSpace ℂ ((X × ι) × κ),
            let u : EuclideanSpace ℂ ((X × ι) × κ) :=
              Z.constrainedGreen ((Δπ - Ξ).toEuclideanLin.restrictScalars ℝ) hp f
            ∑ i, Γ i * ‖u i‖ ^ 2 ≤ (C / (1 - C * δ)) ^ 2 * ∑ i, ‖f i‖ ^ 2 / Γ i := by
  let := Fintype.ofFinite η
  obtain ⟨B', e, hB', he⟩ := Submodule.exists_basis_extension_of_trace_mul
    (b := b) (B := B) (τ := τᵣ τ) h𝔤 hb hB
  let B₁ : Module.Basis η ℝ (selfAdjoint A) := B'
  let : Nonempty η := B₁.ofSelfAdjoint.index_nonempty
  have ht : ∀ x y, (τᵣ τ) (x * y) = (τᵣ τ) (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨C, ϱs, αs, hC, hαs, HC⟩ :=
    exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on
      B₁ τ htr hB' (ι := ι) hL ha
  obtain ⟨ϱ₀, ε, ν₀, hε, HP⟩ :=
    exists_gaugeComplementHessian_premises_and_isUnit_of_plaquette B₁ τ htr hB' (ι := ι) hL ha
  refine ⟨C, min αs ε, max ϱs ϱ₀, max (12 * L + 16 * Fintype.card ι + 16) ν₀,
    hC, lt_min hαs hε, ?_⟩
  intro N K _ hN k Ω hk hgeom ϱ hϱ hs W hWp hW hQ hperp U Qb hQb Q' hQ' X D R
    Sπ H Δπ Z Γ
  obtain ⟨hN₁, hN₂⟩ := max_le_iff.mp hN
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.mp hϱ
  let V := selfAdjoint.adjointColour B₁ (τᵣ τ) ht hB'
  let Q₁ : Matrix (LevelBond (univ : Finset X) L k Ω × η) ((X × ι) × η) ℂ :=
    Matrix.of fun r p ↦
      (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis B₁ K) (levelBasis B₁ (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
          (⟨p.1.1, p.1.2⟩, p.2) : ℝ) : ℂ)
  let Q₂ := cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z V)
  let D₁ := (torusDiffMatrix (fun l ↦ V (W l))).submatrix id
    (Subtype.val : {x : X × η // x.1 ∈ (univ : Finset X)} → _)
  let R₁ := multiscaleLandauProjection univ L k Ω (fun l ↦ V (W l)) Q₂ a
  obtain ⟨hM, hK, -⟩ := HP N K hN₂ k Ω hk hgeom ϱ hϱ₂
    hs W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right (min_le_right _ _) (sq_nonneg _))) Q₁ rfl
  obtain ⟨hvol, hbase, hsize, -⟩ :=
    le_towerSize_of_twelve_mul_add_le (Fintype.card ι) hk hN₁
  let o := (univ : Finset ι).toList
  have hc := HC N K hvol hbase k Ω o hk hgeom hsize (nodup_toList _)
    (fun _ ↦ mem_toList.2 (mem_univ _)) ϱ hϱ₁ hs contourFamily isContourChoice_contourFamily W
    (fun p ↦ (hWp p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _)))
    univ (subset_univ _) (fun x hx ↦ (hx (mem_univ _)).elim) Q₁ rfl
  have hP : (univ.filter fun p : LatticePlaquette X ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ (univ : Finset X) ∨ l.site + Pi.single l.dir 1 ∈ (univ : Finset X)) = univ := by
    simp
  rw [hP, torusHessianMatrixOn_univ] at hc
  let j := fun r : (X × ι) × κ ↦ (r.1, e r.2)
  have hj : Injective j := by
    rintro ⟨x, i⟩ ⟨y, k⟩
    simp [j]
  have hH : H = (torusHessianMatrix B₁ (τᵣ τ) W).submatrix j j := by
    have hbe : (fun i ↦ Submodule.inclusion h𝔤 (b i)) = B₁ ∘ e :=
      funext fun i ↦ Subtype.ext (he i).symm
    unfold H
    rw [hbe]
    exact torusHessianMatrixOfFamily_comp B₁ e (τᵣ τ) univ W
  let Γ₁ := fun i : (X × ι) × η ↦ (layerScale L k Ω i.1.1 ^ 2)⁻¹
  let Wb := diagonal (fun r : LevelBond univ L k Ω × η ↦
    ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ))
  let T := torusHessianMatrix B₁ (τᵣ τ) W + D₁ * R₁ * D₁ᴴ + Q₁ᴴ * Wb * Q₁
  have hco : ∀ v ∈ Z, ∑ i, Γ i * ‖v i‖ ^ 2 ≤
      C * RCLike.re (star v.ofLp ⬝ᵥ (Δπ *ᵥ v.ofLp)) := by
    intro v hv
    have hQv : Qb *ᵥ v.ofLp = 0 :=
      congrArg WithLp.ofLp (show Qb.toEuclideanLin v = 0 from hv.1)
    have hRv : (R * Dᴴ) *ᵥ v.ofLp = 0 :=
      congrArg WithLp.ofLp (show (R * Dᴴ).toEuclideanLin v = 0 from hv.2)
    have hfix : Sπ *ᵥ v.ofLp = v.ofLp := by
      let M := (multiscaleOperatorOn univ L k Ω U Q' a)⁻¹
      change (1 - D * (M * R * Dᴴ)) *ᵥ v.ofLp = _
      rw [Matrix.mul_assoc M, sub_mulVec, one_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
        hRv, mulVec_zero, mulVec_zero, sub_zero]
    let w := extend j v.ofLp 0
    have hQw : Q₁ *ᵥ w = 0 := by
      have hh := towerLevelLineSum_mulVec_extend b B₁ e he ht hB' h𝔤 hQ Qb hQb Q₁ rfl v.ofLp
      rw [hQv] at hh
      refine hh.trans ?_
      funext r
      by_cases hr : r ∈ Set.range (fun p : LevelBond univ L k Ω × κ ↦ (p.1, e p.2))
      · obtain ⟨p, rfl⟩ := hr
        have hi : Injective (fun p : LevelBond univ L k Ω × κ ↦ (p.1, e p.2)) := by
          rintro ⟨x, i⟩ ⟨y, l⟩
          simp
        rw [hi.extend_apply]
        rfl
      · rw [extend_apply' _ _ _ hr]
    rw [← mulVec_mulVec] at hRv
    have hRw : R₁ *ᵥ (D₁ᴴ *ᵥ w) = 0 :=
      landau_towerGaugeAverage_of_inclusion b B₁ e he ht hb hB'
        isContourChoice_contourFamily hgeom hk hperp h𝔤 hQ' hW univ (fun _ _ ↦ mem_univ _)
        v.ofLp hM hK hRv
    have hform : star w ⬝ᵥ (T *ᵥ w) = star v.ofLp ⬝ᵥ (Δπ *ᵥ v.ofLp) := by
      unfold T Δπ
      rw [add_mulVec, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hRw, mulVec_zero,
        ← mulVec_mulVec, hQw, mulVec_zero, add_zero, add_zero,
        ← mulVec_mulVec, hfix, ← mulVec_mulVec, star_dotProduct_conjTranspose_mulVec, hfix,
        hH, star_dotProduct_submatrix_mulVec hj]
    have hi : Injective (Subtype.val : BondOn (univ : Finset X) η → _) := Subtype.val_injective
    have hw : ∑ i : BondOn (univ : Finset X) η, Γ₁ i.1 * ‖w i.1‖ ^ 2 ≤
        C * RCLike.re (star (fun i : BondOn (univ : Finset X) η ↦ w i.1) ⬝ᵥ
          (T.submatrix Subtype.val Subtype.val *ᵥ fun i : BondOn (univ : Finset X) η ↦ w i.1)) :=
      hc (fun i ↦ w i.1)
    rw [← sum_mul_norm_sq_extend hi Γ₁ (fun i ↦ w i.1), star_dotProduct_submatrix_mulVec hi T,
      extend_val_bondOn_univ, hform] at hw
    exact (sum_mul_norm_sq_extend hj Γ₁ v.ofLp).symm.le.trans hw
  refine ⟨hco, fun Ξ δ hδ hΞ ↦ ?_⟩
  exact Matrix.exists_isPosOn_and_sum_mul_norm_constrainedGreen_sq_le Z
    (Γ := Γ) (fun i ↦ inv_pos.2 (pow_pos (layerScale_pos (NeZero.pos L) _) 2)) hC hδ hco hΞ

end LatticeGauge.Multiscale
