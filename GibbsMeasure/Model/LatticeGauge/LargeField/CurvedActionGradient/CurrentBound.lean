/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.Variation
public import GibbsMeasure.Model.LatticeGauge.LargeField.LayeredChartCovariantProposition
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapCurlForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground

/-!
# The current term (85)–(86) of the gradient at the class (2)

T. Bałaban, CMP 102 (1985), 277, (28), (85)–(86): the dual form of the current bound (28), the
row sizes `‖J H δ_p‖ ≤ M′ s_p^{d-4}` that the term (85) feeds to the transposed clause of the
kernel package, and (86) in the form of (98).

* `norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet`,
  `norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet`: (28), dual form;
* `norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet`: the
  row sizes at the class (2);
* `exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq`: (86)
  as `‖J (H D₃′(A′) δ_l u)‖ ≤ K ‖A′‖² ℓ(l)⁻³ ‖u‖`, a reduction to the properties of `H`.
-/

@[expose] public section

namespace LatticeGauge

/-- The current pairing through `H` at one row is of order `s_p^{d-4}` (CMP 102, (85)–(86)): if
`‖J h‖ ≤ ε₁ Σ_l ℓ(l)⁻³ ‖h(l)‖` and the kernel of `H` has the value bound
`B₀ e^{-δ₀ D(l̄, p₋)} s_p⁻¹`, then `‖J (H δ_p w)‖ ≤ ε₁ B₀ |ι| L^{d+3} S(ν) s_p^{d-4} ‖w‖`,
`s_p = L^{K-j(p)}`, uniformly in the volume, the depth and the domains: the family size of the
transposed clause of `exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer`, `r = d - 4`.
-/
theorem norm_apply_toFun_single_le_of_current {ι A : Type*} [CStarAlgebra A] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 1 < ϱ) {κ : Type*} [Fintype κ]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) {B₀ δ₀ : ℝ}
    (hB₀ : 0 ≤ B₀)
    (hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ) {ε₁ : ℝ} (hε₁ : 0 ≤ ε₁)
    (hJ : ∀ h, ‖J h‖ ≤ ε₁ * ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖)
    {ν : ℝ} (hν : 0 < ν)
    (hνδ : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A) :
    ‖J (ScaledSup.toFun (H fun j b ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩))‖ ≤
      ε₁ * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        Multiscale.layerSumConst (Fintype.card ι) L ν *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ := by
  have hgeom := hΩ.isMultiscaleGeometry
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne L))
  obtain ⟨y, hy⟩ : ∃ y : ι → ZMod (towerSize L N K), y =
      (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
        towerCorner L N K p.1 p.2.1.site
      else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
        (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))) := ⟨_, rfl⟩
  have hla := Multiscale.layer_anchor_of_isLevelBond hgeom (Nat.sub_le K p.1)
    (isLevelBond_towerCorner_of_mem_retainedBonds hΩ p.2.2)
  have hsa : Multiscale.layerScale L K Ω y = (L : ℝ) ^ (K - (p.1 : ℕ)) := by
    rw [hy, Multiscale.layerScale, hla.1]
  have hs : 0 < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
  have hk : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      ‖ScaledSup.toFun (H fun j b ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
        B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l.site) y)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ := by
    intro l
    rw [hy]
    exact hker p w l
  have hsum := Multiscale.sum_inv_layerScale_pow_three_mul_exp_neg_layerDist_le hgeom hϱ
    hΩ.separated_of_one_le hν hνδ hcond y
  rw [hsa] at hsum
  have h1 : ‖J (ScaledSup.toFun (H fun j b ↦
        (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩))‖ ≤
      ε₁ * ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
          (B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site) y)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) := by
    refine (hJ _).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun l _ ↦ ?_) hε₁)
    exact mul_le_mul_of_nonneg_left (hk l) (inv_nonneg.2 (pow_nonneg
      (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) l.site).le _))
  have h2 : ∑ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
        (B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω l.site) y)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) =
      Fintype.card ι * (B₀ * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ *
        ∑ x, (Multiscale.layerScale L K Ω x ^ 3)⁻¹ * Real.exp (-(δ₀ * Multiscale.layerDist
          (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x) y))) := by
    have hF : ∀ x : ι → ZMod (towerSize L N K), (Multiscale.layerScale L K Ω x ^ 3)⁻¹ *
        (B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x) y)) * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) =
        B₀ * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ * ((Multiscale.layerScale L K Ω x ^ 3)⁻¹ *
          Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
            fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
          (Multiscale.layerCorner L K Ω x) y))) := fun x ↦ by ring
    rw [Abelian.sum_latticeLink_eq]
    simp only [hF, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hBw : 0 ≤ B₀ * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖ :=
    mul_nonneg (mul_nonneg hB₀ (inv_nonneg.2 hs.le)) (norm_nonneg w)
  have hz : ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 3)⁻¹ *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by
    rw [zpow_sub₀ hs.ne', zpow_natCast, div_eq_mul_inv, mul_assoc, ← mul_inv, ← pow_succ]
    norm_num
  refine (h1.trans_eq (congrArg (ε₁ * ·) h2)).trans (le_of_le_of_eq
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hBw)
      (Nat.cast_nonneg _)) hε₁) ?_)
  rw [hz]
  ring

/-- The current bound (28) in dual form at the class (2) with Bałaban's `D⋆ ∂U` (on the torus,
unit spacing): with link thresholds at most `c ≥ 0`, `‖𝒜′(0) h‖ ≤ ‖τ‖ c ∑_l ℓ(l)⁻³ ‖h(l)‖`. -/
theorem norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet {ι A : Type*}
    [CStarAlgebra A] [Nontrivial A] [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {L K : ℕ} (hL : 1 ≤ L)
    {Ω : ℕ → Finset (ι → ZMod n)} {ε εl : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hεl : ∀ j ≤ K, εl j ≤ c) {W : LatticeLink (ι → ZMod n) ι → unitary A}
    (hW : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L ε εl
      Ω K Set.univ) (h : LatticeLink (ι → ZMod n) ι → A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 h‖ ≤
      ‖τ‖ * c * ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
  have hcur : current (Pi.single · 1) (ContinuousLinearMap.id ℂ A) 1
      ((MonoidHom.smulOneHom : unitary A →* A).toHomUnits ∘ W) =
      current (Pi.single · 1) (ContinuousLinearMap.id ℂ A) 1 W :=
    current_map (ContinuousLinearMap.id ℂ A) 1 _ (fun g ↦ by simp [Units.smul_def]) W
  rw [fderiv_weightedWilsonActionC_zero_apply_eq_current (Pi.single · 1) τ hτ
    (ContinuousLinearMap.id ℂ A) one_ne_zero W h (fun _ _ ↦ rfl), hcur, Complex.ofReal_one,
    one_pow, one_mul, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ ?_)
  have h1 : ‖current (Pi.single · 1) (ContinuousLinearMap.id ℂ A) 1 W l‖ ≤
      c / Multiscale.layerScale L K Ω l.site ^ 3 := by
    rw [current_eq_inv_sq_smul_imaginaryPart_plaquetteDivergence (Pi.single · 1) one_ne_zero,
      one_pow, inv_one, one_smul]
    exact (norm_coe_imaginaryPart_le _).trans
      (norm_le_div_layerScale_pow_three_of_mem_domainRegularSet hL hc hεl hW l)
  calc ‖τ (h l * current (Pi.single · 1) (ContinuousLinearMap.id ℂ A) 1 W l)‖
      ≤ ‖τ‖ * (‖h l‖ * ‖current (Pi.single · 1) (ContinuousLinearMap.id ℂ A) 1 W l‖) :=
        (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ ‖τ‖ * (‖h l‖ * (c / Multiscale.layerScale L K Ω l.site ^ 3)) := by gcongr
    _ = ‖τ‖ * c * ((Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖) := by ring

/-- The current bound (28) in dual form at the cube class of CMP 99, (3.35)–(3.36), through its
inclusion in the class (2): `‖𝒜′(0) h‖ ≤ ‖τ‖ β ∑_l ℓ(l)⁻³ ‖h(l)‖` above the polynomial margins of
`cubeGaugeRegularSet_subset_domainRegularSet`. -/
theorem norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet
    {ι A : Type*} [CStarAlgebra A] [Nontrivial A] [Fintype ι] [LinearOrder ι]
    {L N K M B m r : ℕ} [NeZero L] [NeZero N] {ϱ a β : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (h0 : Ω 0 = Finset.univ) {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))}
    (hB : 0 < B) (hm : B + 3 ≤ m * B)
    (hsep : (Fintype.card ι : ℝ) * (2 * ((m + r : ℕ) : ℝ) * B) * L ≤ ϱ) (ha : 0 ≤ a)
    (hsmall : (L : ℝ) ^ 3 * a ≤ 1)
    (hl : (L : ℝ) ^ 3 * a + 86 * Fintype.card ι * ((L : ℝ) ^ 3 * a) ^ 2 < β)
    (hp : 2 * ((L : ℝ) ^ 3 * a) + 8 * ((L : ℝ) ^ 3 * a) ^ 2 < β)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hW : W ∈ cubeGaugeRegularSet G hG L B m r a Ω K ∩
      cubeGaugeRegularSet G hG L B ((m + r) * L - r) r a Ω K)
    (h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0 h‖ ≤
      ‖τ‖ * β * ∑ l, (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖h l‖ := by
  have hβ : 0 ≤ β := le_of_lt (lt_of_le_of_lt (add_nonneg (mul_nonneg zero_le_two
    (mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 3) ha)) (mul_nonneg (by norm_num)
      (sq_nonneg _))) hp)
  exact norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet τ hτ
    NeZero.one_le hβ (fun _ _ ↦ le_rfl) (cubeGaugeRegularSet_subset_domainRegularSet hΩ h0
      le_rfl hB hm hsep ha hsmall hl hp hW) h

/-- `norm_apply_toFun_single_le_of_current` at `J = 𝒜′(0)`, the current premise discharged at
the class (2): `‖𝒜′(0) (H δ_p w)‖ ≤ ‖τ‖ c B₀ |ι| L^{d+3} S(ν) s_p^{d-4} ‖w‖`. -/
theorem norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet
    {ι A : Type*} [CStarAlgebra A] [Nontrivial A] [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (hϱ : 1 < ϱ) {κ : Type*} [Fintype κ]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S) {B₀ δ₀ : ℝ}
    (hB₀ : 0 ≤ B₀)
    (hker : ∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a)) {ε εl : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hεl : ∀ j ≤ K, εl j ≤ c) {W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hW : W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L ε εl
      Ω K Set.univ)
    {ν : ℝ} (hν : 0 < ν)
    (hνδ : ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀)
    (hcond : 2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1))
    (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A) :
    ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0
        (ScaledSup.toFun (H fun j b ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩))‖ ≤
      ‖τ‖ * c * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        Multiscale.layerSumConst (Fintype.card ι) L ν *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖w‖ :=
  norm_apply_toFun_single_le_of_current hΩ hϱ S H hB₀ hker _ (mul_nonneg (norm_nonneg τ) hc)
    (norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet τ hτ NeZero.one_le
      hc hεl hW) hν hνδ hcond p w

/-- The pairing through `H` is the sum over its rows: `J (H w) = Σ_p J (H δ_p (w p))`. -/
theorem apply_toFun_eq_sum_apply_toFun_single {ι A : Type*} [CStarAlgebra A]
    [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {κ : Type*} [Fintype κ]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) :
    J (ScaledSup.toFun (H w)) = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      J (ScaledSup.toFun (H fun j b ↦ (Pi.single p (w p.1 p.2) :
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩)) := by
  have hw : w = ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      fun j b ↦ (Pi.single p (w p.1 p.2) :
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩ := by
    funext j b
    simp [Finset.sum_apply, Pi.single_apply]
  have hlin : ∀ v, J (ScaledSup.toFun (H v)) = (J.comp ((ScaledSup.equiv S :
      ScaledSup S →L[ℂ] (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp H)) v :=
    fun _ ↦ rfl
  rw [hlin]
  conv_lhs => rw [hw]
  rw [map_sum]
  exact Finset.sum_congr rfl fun p _ ↦ (hlin _).symm

/-- `x^{d-4} · x / x^d = x⁻³` for `x ≠ 0` (the power count of (86)). -/
theorem zpow_sub_four_mul_div_pow_eq_inv_pow_three {x : ℝ} (hx : x ≠ 0) (d : ℕ) :
    x ^ ((d : ℤ) - 4) * (x / x ^ d) = (x ^ 3)⁻¹ := by
  rw [zpow_sub₀ hx, zpow_natCast, zpow_ofNat]
  field_simp

/-- A reduction of CMP 102, (85)–(86), to (45), (46) and the kernel value bound of `H` (the
operator `H` of the print at `W` is owed by its construction): the derivative of `-⟨H D₃, J⟩` is
quadratic in the field, in the form of (98). For `2 ≤ L` there are `α₀ > 0`, `C`, `ν₁`, `ϱ₀`
(depending on `d`, `L` and the algebra) such that for all `B₀ > 0`, `δ ≥ 0`, `g > 0` there is
`a₃ > 0`, chosen before the volume, the depth, the domains, the background, `H`, `τ` and the
rates, with `‖J (H D₃′(A′) δ_l u)‖ ≤ K ‖A′‖² ℓ(l)⁻³ ‖u‖` for `‖A′‖ < a₃` at every background of
the class (2) (`ε_j ≤ α ≤ α₀`, `εl_j ≤ c`), `J = 𝒜′(0)`, `D₃ = D - ½ Φ″(0)`. -/
theorem exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq
    {ι A : Type*} [CStarAlgebra A] [Nontrivial A] [FiniteDimensional ℂ A] [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C ≥ 0, ∃ ν₁ : ℕ, ∃ ϱ₀ : ℝ, ∀ B₀ : ℝ, 0 < B₀ → ∀ δ g : ℝ, 0 ≤ δ → 0 < g →
      ∃ a₃ > 0, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K Mc ϱ Ω →
      ϱ₀ ≤ ϱ →
      ∀ τ : A →L[ℂ] ℂ, (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (ε εl : ℕ → ℝ) (α c : ℝ),
      0 ≤ α → α ≤ α₀ → 0 ≤ c → (∀ j ≤ K, ε j ≤ α) → (∀ j ≤ K, εl j ≤ c) →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L ε εl Ω K
        Set.univ →
      ∀ (κ : Type*) [Fintype κ]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) κ A),
      (∀ l, Multiscale.layerScale L K Ω l.site ≤ S.weight l) →
      ∀ (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S),
      (∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A) (j : Fin (K + 1))
        (b : retainedBonds L N K Ω j),
        (towerBlockSumAverage contourFamily W j
            (fun l ↦ realPart (ScaledSup.toFun (H w) l)) b.1 : A) +
          Complex.I • (towerBlockSumAverage contourFamily W j
            (fun l ↦ imaginaryPart (ScaledSup.toFun (H w) l)) b.1 : A) = w j b) →
      ‖H‖ ≤ B₀ → ∀ δ₀ : ℝ,
      (∀ (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (w : A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
        ‖ScaledSup.toFun (H fun j b ↦
            (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩) l‖ ≤
          B₀ * Real.exp (-(δ₀ * Multiscale.layerDist (SimpleGraph.addCayley (Set.range
              fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) K Ω
            (Multiscale.layerCorner L K Ω l.site)
            (if Multiscale.layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
              towerCorner L N K p.1 p.2.1.site
            else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
              (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
            ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖w‖) →
      Real.log L / (ϱ - 1) ≤ δ₀ - (δ + g) → Real.log L / (ϱ - 1) ≤ g / 2 →
      2 * Fintype.card ι * Real.log L ≤ g / 2 / 4 / 2 * (ϱ - 1) →
      ∀ ζ : ℝ, 0 < ζ → Real.log L / (ϱ - 1) ≤ ζ / 2 →
      2 * Fintype.card ι * Real.log L ≤ ζ / 2 / 4 / 2 * (ϱ - 1) →
      ζ + ((Fintype.card ι : ℤ) - 4).natAbs * (Real.log L / (ϱ - 1)) ≤ δ →
      ∀ ν : ℝ, 0 < ν → ν + ((Fintype.card ι : ℝ) + 3) * (Real.log L / (ϱ - 1)) ≤ δ₀ →
      2 * Fintype.card ι * Real.log L ≤ ν / 2 * (ϱ - 1) →
      let Φ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun Z ↦
        structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z)
      let D := linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H
      let D₃ : ScaledSup S → (j : Fin (K + 1)) → retainedBonds L N K Ω j → A := fun A' ↦
        D A' - (1 / 2 : ℂ) • fderiv ℂ (fderiv ℂ Φ) 0 A' A'
      ∀ A' : ScaledSup S, ‖A'‖ < a₃ →
      ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0
            (ScaledSup.toFun (H (fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)))))‖ ≤
          (L : ℝ) ^ ((Fintype.card ι : ℤ) - 4).natAbs *
              (L * (2 * Fintype.card ι * (L * (1 + 2 / (ζ / 2)) *
                Multiscale.layerSumConst (Fintype.card ι) L (ζ / 2 / 4)))) *
              (8 * L * C * Real.exp (δ * (2 * ((Fintype.card ι : ℝ) + 1) * L +
                Fintype.card ι))) *
              (‖τ‖ * c * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
                Multiscale.layerSumConst (Fintype.card ι) L ν) / a₃ *
            ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨α₀, hα₀, C₂, hC₂, c₄, hc₄, C, hC, ρT, hρT, ρc, hρc, M, hM, ν₁, ϱ₀, HP⟩ :=
    exists_linearizingMap_structureNewCoordC_spec_kernel_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, C, hC, ν₁, max ϱ₀ 2, fun B₀ hB₀ δ g hδ hg ↦ ?_⟩
  obtain ⟨a₃, ha₃, hc₄', hεC, ha1, ha2, ha3, ha4, ha5⟩ :=
    exists_pos_radius_linearizingMap_structureNewCoordC_spec (ι := ι) (L := L) (δ := δ) hC₂ hc₄
      hC hρT hρc hM hB₀ hg
  refine ⟨a₃, ha₃, fun N K Mc _ hN ϱ Ω hΩ hϱ τ hτ W ε εl α c hα hαα hc hεα hεl hW κ _ S hS H hH
    hHB δ₀ hker hθ hθg hcond ζ hζ hθζ hcondζ hζr ν hν hνδ hcondν ↦ ?_⟩
  intro Φ D D₃ A' hA' l u
  have hϱ1 : 1 < ϱ := one_lt_two.trans_le ((le_max_right _ _).trans hϱ)
  have hWp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
        α / Multiscale.layerScale L K Ω p.site ^ 2 :=
    norm_plaquetteHolonomy_sub_one_le_div_layerScale_of_mem_domainRegularSet NeZero.one_le hα
      hεα hW
  have hP := HP N K Mc hN ϱ Ω hΩ ((le_max_left _ _).trans hϱ) W α hα hαα hWp κ S hS H B₀ hH
    hHB hB₀ a₃ ha₃ hc₄' hεC
  have hT := (hP.2.2.2.2 δ₀ δ g hδ hg hker hθ hθg hcond ha1 ha2 ha3 ha4 ha5).2 ζ hζ hθζ
    hcondζ ((Fintype.card ι : ℤ) - 4) hζr A' hA'
  obtain ⟨φ, hφ⟩ : ∃ φ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A →L[ℂ] ℂ, ∀ p w,
      φ p w = fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0
        (ScaledSup.toFun (H fun j b ↦
          (Pi.single p w : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, b⟩)) :=
    ⟨fun p ↦ (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0).comp
      ((ScaledSup.equiv S : ScaledSup S →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)).comp
        (H.comp (ContinuousLinearMap.pi fun j ↦ ContinuousLinearMap.pi fun b ↦
          (ContinuousLinearMap.proj (R := ℂ)
            (φ := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) ⟨j, b⟩).comp
            (ContinuousLinearMap.single ℂ
              (fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p)))),
      fun _ _ ↦ rfl⟩
  have hM' : 0 ≤ ‖τ‖ * c * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
      Multiscale.layerSumConst (Fintype.card ι) L ν :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg τ) hc) hB₀.le)
      (Nat.cast_nonneg _)) (pow_nonneg (Nat.cast_nonneg L) _))
      (Multiscale.layerSumConst_nonneg _ _ _)
  have hφb : ∀ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), ‖φ p‖ ≤
      (‖τ‖ * c * B₀ * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι + 3) *
        Multiscale.layerSumConst (Fintype.card ι) L ν) *
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg hM' (zpow_nonneg (pow_nonneg (Nat.cast_nonneg L) _) _)) fun w ↦ ?_
    rw [hφ]
    exact norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet
      hΩ hϱ1 S H hB₀.le hker τ hτ hc hεl hW hν hνδ hcondν p w
  have hb := (hT ℂ φ _ hM' hφb l u).2
  have hsum := apply_toFun_eq_sum_apply_toFun_single S H
    (fderiv ℂ (weightedWilsonActionC (Pi.single · 1) τ (fun _ ↦ 1) W) 0)
    (fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)))
  have hℓ := zpow_sub_four_mul_div_pow_eq_inv_pow_three
    (Multiscale.layerScale_pos (k := K) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site).ne'
    (Fintype.card ι)
  calc _ = ‖∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
          φ p (fderiv ℂ D₃ A' (ScaledSup.ofFun S (Pi.single l u)) p.1 p.2)‖ := by
        rw [hsum]
        exact congrArg norm (Finset.sum_congr rfl fun p _ ↦ (hφ p _).symm)
    _ ≤ _ := hb
    _ = _ := by
        rw [← hℓ]
        ring

/-- info:
'LatticeGauge.norm_apply_toFun_single_le_of_current' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_apply_toFun_single_le_of_current

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_le_of_mem_cubeGaugeRegularSet

/-- info:
'LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_fderiv_weightedWilsonActionC_zero_apply_toFun_single_le_of_mem_domainRegularSet

/-- info:
'LatticeGauge.apply_toFun_eq_sum_apply_toFun_single' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.apply_toFun_eq_sum_apply_toFun_single

/-- info:
'LatticeGauge.zpow_sub_four_mul_div_pow_eq_inv_pow_three' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.zpow_sub_four_mul_div_pow_eq_inv_pow_three

/-- info:
'LatticeGauge.exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_fderiv_weightedWilsonActionC_zero_apply_toFun_fderiv_sub_quadratic_le_sq

end LatticeGauge
