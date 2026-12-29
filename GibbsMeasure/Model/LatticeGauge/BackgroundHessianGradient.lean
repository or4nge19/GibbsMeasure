/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundHessianDecay
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Covariant

/-!
# Trace Hilbert kernels of the raw Wilson inverse

Research reconstruction rs58, level zero. The kernels reconstruct the actual Dirichlet
inverse in Mathlib's GNS space. Output differences include all exterior base points;
their transports use the original connection, with no exterior smallness assumption.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
open Finset Matrix

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A] {n : ℕ} [NeZero n]

open Classical in
/-- Research reconstruction rs58 (1.12) and both physical gradient sums in (1.15),
on all Dirichlet supports and periodic volumes, with the corresponding adjoint bounds.
The trace-isometric colour reconstruction takes values in the native GNS Hilbert space;
the colour family need not span the ambient algebra. -/
theorem exists_dirichlet_backgroundHessian_gradient_bounds [Nonempty ι]
    {κ : Type*} [Fintype κ] (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (τ : A →ₚ[ℂ] ℂ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (b : κ → selfAdjoint A)
    (hb : ∀ i j, (τ ((b i : A) * b j)).re = if i = j then 1 else 0)
    (S : Set (ι → ZMod n)) {a ε : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ min 1 (a / (16 * Fintype.card ι)))
    (hW : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.Meets (Pi.single · 1) S →
      ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤ ε) :
    let s := Finset.univ.filter fun l : LatticeLink (ι → ZMod n) ι ↦
      l.Meets (Pi.single · 1) S
    let τℝ := Complex.reCLM.comp
      ((PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ).restrictScalars ℝ)
    let q := 1 - a / (2 * (a + 16 * Fintype.card ι))
    let α := -Real.log q / 2
    letI := InnerProductSpace.rclikeToReal ℂ τ.GNS
    ∃ φ : EuclideanSpace ℝ (s × κ) →L[ℝ]
        (LatticeLink (ι → ZMod n) ι → selfAdjoint A),
      (∀ u l, φ u l = if h : l ∈ s then ∑ i, u (⟨l, h⟩, i) • b i else 0) ∧
      let M := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
        (backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1)
      let v := fun (y : s) (z : EuclideanSpace ℝ κ) ↦
        WithLp.toLp 2 (fun i ↦ ∑ j, M⁻¹ i (y, j) * z j)
      IsUnit M ∧ M⁻¹.IsHermitian ∧ 0 < α ∧
      ∃ (T : LatticeLink (ι → ZMod n) ι → s → EuclideanSpace ℝ κ →L[ℝ] τ.GNS)
        (D : LatticeLink (ι → ZMod n) ι → ι → s →
          EuclideanSpace ℝ κ →L[ℝ] τ.GNS),
        (∀ l y z, T l y z = (τ.toPreGNS (φ (v y z) l : A) : τ.GNS)) ∧
        (∀ l ν y z, D l ν y z = (τ.toPreGNS
          (CubicalCochain.covariantFwdDiff (Pi.single ν 1)
            (fun x ↦ (Unitary.conjStarAlgAut ℂ A (W ⟨x, ν⟩)).toAlgEquiv.toLinearEquiv)
            (fun x ↦ (φ (v y z) ⟨x, l.dir⟩ : A)) l.site) : τ.GNS)) ∧
        (∀ l y, ‖T l y‖ ≤ (2 / a) * Real.exp (-(α * torusDist l.site y.1.site))) ∧
        (∀ l ν y, ‖D l ν y‖ ≤ (2 * (1 + Real.exp α) / a) *
          Real.exp (-(α * torusDist l.site y.1.site))) ∧
        (∀ η : ℝ, 0 < η →
          (∀ l y, ‖η ^ (2 - (Fintype.card ι : ℤ)) • T l y‖ ≤
            (2 / a) * η ^ (2 - (Fintype.card ι : ℤ)) *
              Real.exp (-(α * torusDist l.site y.1.site))) ∧
          (∀ l ν y, ‖η ^ (1 - (Fintype.card ι : ℤ)) • D l ν y‖ ≤
            (2 * (1 + Real.exp α) / a) * η ^ (1 - (Fintype.card ι : ℤ)) *
              Real.exp (-(α * torusDist l.site y.1.site)))) ∧
        (∀ w < α, ∀ η : ℝ, 0 < η →
          (∀ l ν, ∑ y : s, Real.exp (w * torusDist l.site y.1.site) *
            (η ^ (Fintype.card ι : ℤ) * η ^ (-1 : ℤ) *
              ‖η ^ (1 - (Fintype.card ι : ℤ)) • D l ν y‖) ≤
                (Fintype.card ι : ℝ) ^ 2 * (2 * (1 + Real.exp α) / a) *
                  ((1 + Real.exp (-(α - w))) /
                    (1 - Real.exp (-(α - w)))) ^ Fintype.card ι) ∧
          (∀ y : s, ∑ l : LatticeLink (ι → ZMod n) ι, ∑ ν : ι,
            Real.exp (w * torusDist l.site y.1.site) *
              (η ^ (Fintype.card ι : ℤ) * η ^ (-1 : ℤ) *
                ‖η ^ (1 - (Fintype.card ι : ℤ)) • D l ν y‖) ≤
                  (Fintype.card ι : ℝ) ^ 2 * (2 * (1 + Real.exp α) / a) *
                    ((1 + Real.exp (-(α - w))) /
                      (1 - Real.exp (-(α - w)))) ^ Fintype.card ι)) ∧
        (letI := InnerProductSpace.rclikeToReal ℂ τ.GNS
         (∀ l y, ‖ContinuousLinearMap.adjoint (T l y)‖ ≤
           (2 / a) * Real.exp (-(α * torusDist l.site y.1.site))) ∧
         (∀ l ν y, ‖ContinuousLinearMap.adjoint (D l ν y)‖ ≤
           (2 * (1 + Real.exp α) / a) *
             Real.exp (-(α * torusDist l.site y.1.site)))) := by
  intro s τℝ q α
  let := InnerProductSpace.rclikeToReal ℂ τ.GNS
  let : NormedSpace ℝ (EuclideanSpace ℝ κ →L[ℝ] τ.GNS) :=
    ContinuousLinearMap.toNormedSpace
  let : NormSMulClass ℝ (EuclideanSpace ℝ κ →L[ℝ] τ.GNS) :=
    NormedSpace.toNormSMulClass (𝕜 := ℝ) (E := EuclideanSpace ℝ κ →L[ℝ] τ.GNS)
  obtain ⟨φ, hφ, hM, -, hq₀, hq₁, -, hdecay, -⟩ :=
    exists_dirichlet_backgroundHessian_inv_decay W τ htr b hb S ha hε hε₁ hW
  let M := (Matrix.toEuclideanCLM (n := s × κ) (𝕜 := ℝ)).symm
    (backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1)
  have hH : M⁻¹.IsHermitian := by
    apply Matrix.IsHermitian.inv
    rw [Matrix.isHermitian_iff_isSelfAdjoint]
    have hK : IsSelfAdjoint
        (backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ + a • 1) :=
      (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.2
        (isSymmetric_backgroundHessianOp (Pi.single · 1) W τℝ Finset.univ φ)).add
          ((isSelfAdjoint_iff.2 (star_trivial a)).smul (IsSelfAdjoint.one _))
    exact IsSelfAdjoint.map
      (R := EuclideanSpace ℝ (s × κ) →L[ℝ] EuclideanSpace ℝ (s × κ))
      (S := Matrix (s × κ) (s × κ) ℝ) (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm hK
  let F (y : s) : EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ (s × κ) :=
    ∑ j, (EuclideanSpace.projₗ j).smulRight
      (WithLp.toLp 2 (fun i ↦ M⁻¹ i (y, j)))
  have hF (y : s) (z : EuclideanSpace ℝ κ) :
      F y z = WithLp.toLp 2 (fun i ↦ ∑ j, M⁻¹ i (y, j) * z j) := by
    ext i
    simp [F, mul_comm]
  let J : A →ₗ[ℝ] τ.GNS :=
    (UniformSpace.Completion.toComplL : τ.PreGNS →L[ℝ] τ.GNS).toLinearMap.comp
      (τ.toPreGNS.restrictScalars ℝ).toLinearMap
  let B (l : LatticeLink (ι → ZMod n) ι) : EuclideanSpace ℝ (s × κ) →ₗ[ℝ] A :=
    (selfAdjoint.submodule ℝ A).subtype.comp
      ((LinearMap.proj l).comp φ.toLinearMap)
  let C (l : LatticeLink (ι → ZMod n) ι) (ν : ι) :=
    (((Unitary.conjStarAlgAut ℂ A (W ⟨l.site, ν⟩)).toAlgEquiv.toLinearMap.restrictScalars ℝ).comp
      (B ⟨l.site + Pi.single ν 1, l.dir⟩)) - B l
  let T (l : LatticeLink (ι → ZMod n) ι) (y : s) :=
    (J.comp ((B l).comp (F y))).toContinuousLinearMap
  let D (l : LatticeLink (ι → ZMod n) ι) (ν : ι) (y : s) :=
    (J.comp ((C l ν).comp (F y))).toContinuousLinearMap
  have hT (l : LatticeLink (ι → ZMod n) ι) (y : s) (z : EuclideanSpace ℝ κ) :
      T l y z = (τ.toPreGNS (φ (F y z) l : A) : τ.GNS) := rfl
  have hα : 0 < α := by
    have hlog := Real.log_neg hq₀ hq₁
    dsimp only [α]
    linarith only [hlog]
  have hTb (l : LatticeLink (ι → ZMod n) ι) (y : s) :
      ‖T l y‖ ≤ (2 / a) * Real.exp (-(α * torusDist l.site y.1.site)) := by
    apply (T l y).opNorm_le_bound (by positivity)
    intro z
    rw [hT, UniformSpace.Completion.norm_coe, hφ]
    split_ifs with hl
    · simp only [AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul]
      have hb' : ∀ i j, (τ (star (b i : A) * b j)).re = if i = j then 1 else 0 := by
        intro i j
        rw [(b i).property]
        exact hb i j
      change ‖τ.toPreGNS (∑ i, (F y z) (⟨l, hl⟩, i) • (b i : A))‖ ≤ _
      rw [τ.norm_toPreGNS_sum_real_smul (fun i ↦ (b i : A)) hb'
        (WithLp.toLp 2 (fun i ↦ (F y z) (⟨l, hl⟩, i)))]
      rw [hF]
      refine (Matrix.norm_toLp_prod_mulVec_single_le_blockNorm M⁻¹ ⟨l, hl⟩ y z).trans ?_
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
      simpa only [α, q, neg_div, neg_mul, neg_neg] using hdecay ⟨l, hl⟩ y
    · change ‖τ.toPreGNS (0 : A)‖ ≤ _
      simp only [map_zero, norm_zero]
      positivity
  have hAd (u : unitary A) (x : A) :
      ‖J ((Unitary.conjStarAlgAut ℂ A u) x)‖ = ‖J x‖ := by
    change ‖(τ.toPreGNS ((u : A) * x * star (u : A)) : τ.GNS)‖ =
      ‖(τ.toPreGNS x : τ.GNS)‖
    rw [UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      τ.norm_toPreGNS, τ.norm_toPreGNS, τ.map_star_unitary_conj_mul htr u.property]
  have hDb (l : LatticeLink (ι → ZMod n) ι) (ν : ι) (y : s) :
      ‖D l ν y‖ ≤ (2 * (1 + Real.exp α) / a) *
        Real.exp (-(α * torusDist l.site y.1.site)) := by
    have hshift : Real.exp (-(α * torusDist (l.site + Pi.single ν 1) y.1.site)) ≤
        Real.exp α * Real.exp (-(α * torusDist l.site y.1.site)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have ht := torusDist_triangle l.site (l.site + Pi.single ν 1) y.1.site
      have hs := torusDist_add_single_le l.site ν
      nlinarith only [ht, hs, hα]
    apply (D l ν y).opNorm_le_bound (by positivity)
    intro z
    have hd : ‖D l ν y z‖ ≤
        ‖T ⟨l.site + Pi.single ν 1, l.dir⟩ y z‖ + ‖T l y z‖ := by
      change ‖J ((Unitary.conjStarAlgAut ℂ A (W ⟨l.site, ν⟩))
        (B ⟨l.site + Pi.single ν 1, l.dir⟩ (F y z)) - B l (F y z))‖ ≤ _
      rw [map_sub]
      exact (norm_sub_le _ _).trans_eq (by rw [hAd]; rfl)
    calc
      ‖D l ν y z‖ ≤ _ := hd
      _ ≤ (‖T ⟨l.site + Pi.single ν 1, l.dir⟩ y‖ + ‖T l y‖) * ‖z‖ := by
        rw [add_mul]
        exact add_le_add ((T _ _).le_opNorm z) ((T _ _).le_opNorm z)
      _ ≤ ((2 / a) * Real.exp (-(α * torusDist (l.site + Pi.single ν 1) y.1.site)) +
          (2 / a) * Real.exp (-(α * torusDist l.site y.1.site))) * ‖z‖ :=
        mul_le_mul_of_nonneg_right (add_le_add (hTb _ y) (hTb l y)) (norm_nonneg z)
      _ ≤ ((2 / a) * (Real.exp α * Real.exp (-(α * torusDist l.site y.1.site))) +
          (2 / a) * Real.exp (-(α * torusDist l.site y.1.site))) * ‖z‖ := by
        gcongr
      _ = _ := by ring
  refine ⟨φ, hφ, hM, hH, hα, T, D, ?_, ?_, hTb, hDb, ?_, ?_, ?_⟩
  · intro l y z
    exact (hT l y z).trans (congrArg
      (fun u : EuclideanSpace ℝ (s × κ) ↦ (τ.toPreGNS (φ u l : A) : τ.GNS)) (hF y z))
  · intro l ν y z
    have hd : D l ν y z = (τ.toPreGNS
        (CubicalCochain.covariantFwdDiff (Pi.single ν 1)
          (fun x ↦ (Unitary.conjStarAlgAut ℂ A (W ⟨x, ν⟩)).toAlgEquiv.toLinearEquiv)
          (fun x ↦ (φ (F y z) ⟨x, l.dir⟩ : A)) l.site) : τ.GNS) := rfl
    exact hd.trans (congrArg (fun u : EuclideanSpace ℝ (s × κ) ↦ (τ.toPreGNS
      (CubicalCochain.covariantFwdDiff (Pi.single ν 1)
        (fun x ↦ (Unitary.conjStarAlgAut ℂ A (W ⟨x, ν⟩)).toAlgEquiv.toLinearEquiv)
        (fun x ↦ (φ u ⟨x, l.dir⟩ : A)) l.site) : τ.GNS)) (hF y z))
  · intro η hη
    constructor
    · intro l y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hη _)]
      convert mul_le_mul_of_nonneg_left (hTb l y) (zpow_pos hη _).le using 1; ring
    · intro l ν y
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hη _)]
      convert mul_le_mul_of_nonneg_left (hDb l ν y) (zpow_pos hη _).le using 1; ring
  · intro w hw η hη
    let c := 2 * (1 + Real.exp α) / a
    let Z := ((1 + Real.exp (-(α - w))) / (1 - Real.exp (-(α - w)))) ^ Fintype.card ι
    have hc : 0 ≤ c := by positivity
    have he : Real.exp (-(α - w)) < 1 :=
      Real.exp_lt_one_iff.2 (neg_lt_zero.2 (sub_pos.2 hw))
    have hZ : 0 ≤ Z := pow_nonneg (div_nonneg (by positivity) (sub_nonneg.2 he.le)) _
    have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hcount (x : ι → ZMod n) :=
      sum_exp_neg_mul_torusDist_bond_le s x (sub_pos.2 hw)
    have hweight (l : LatticeLink (ι → ZMod n) ι) (ν : ι) (y : s) :
        Real.exp (w * torusDist l.site y.1.site) * ‖D l ν y‖ ≤
          c * Real.exp (-((α - w) * torusDist l.site y.1.site)) := by
      refine (mul_le_mul_of_nonneg_left (hDb l ν y) (Real.exp_pos _).le).trans_eq ?_
      calc
        _ = c * (Real.exp (w * torusDist l.site y.1.site) *
            Real.exp (-(α * torusDist l.site y.1.site))) := by ring
        _ = _ := by rw [← Real.exp_add]; congr 2; ring
    have hfactor : η ^ (Fintype.card ι : ℤ) * η ^ (-1 : ℤ) *
        η ^ (1 - (Fintype.card ι : ℤ)) = 1 := by
      rw [← zpow_add₀ hη.ne', ← zpow_add₀ hη.ne']
      have he : (Fintype.card ι : ℤ) + -1 + (1 - (Fintype.card ι : ℤ)) = 0 := by ring
      rw [he, zpow_zero]
    have hscale (l : LatticeLink (ι → ZMod n) ι) (ν : ι) (y : s) :
        η ^ (Fintype.card ι : ℤ) * η ^ (-1 : ℤ) *
          ‖η ^ (1 - (Fintype.card ι : ℤ)) • D l ν y‖ = ‖D l ν y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (zpow_pos hη _),
        ← mul_assoc, hfactor, one_mul]
    constructor
    · intro l ν
      simp_rw [hscale]
      calc
        _ ≤ ∑ y : s, c * Real.exp (-((α - w) * torusDist l.site y.1.site)) :=
          Finset.sum_le_sum fun y _ ↦ hweight l ν y
        _ = c * ∑ y : s, Real.exp (-((α - w) * torusDist l.site y.1.site)) :=
          (Finset.mul_sum ..).symm
        _ ≤ c * (Fintype.card ι * Z) := mul_le_mul_of_nonneg_left (hcount l.site) hc
        _ ≤ (Fintype.card ι : ℝ) ^ 2 * c * Z := by
          have hs : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
            nlinarith only [hd]
          nlinarith only [mul_le_mul_of_nonneg_right hs (mul_nonneg hc hZ)]
    · intro y
      simp_rw [hscale]
      have hfull := sum_exp_neg_mul_torusDist_bond_le
        (Finset.univ : Finset (LatticeLink (ι → ZMod n) ι)) y.1.site (sub_pos.2 hw)
      have hfull' : (∑ l : LatticeLink (ι → ZMod n) ι,
          Real.exp (-((α - w) * torusDist l.site y.1.site))) ≤ Fintype.card ι * Z := by
        have heq := Finset.sum_subtype
          (F := Finset.fintypeCoeSort (Finset.univ : Finset (LatticeLink (ι → ZMod n) ι)))
          (Finset.univ : Finset (LatticeLink (ι → ZMod n) ι)) (fun _ ↦ Iff.rfl)
          (fun l ↦ Real.exp (-((α - w) * torusDist y.1.site l.site)))
        rw [← heq] at hfull
        simpa only [torusDist_comm] using hfull
      calc
        _ ≤ ∑ l : LatticeLink (ι → ZMod n) ι, ∑ ν : ι,
            c * Real.exp (-((α - w) * torusDist l.site y.1.site)) :=
          Finset.sum_le_sum fun l _ ↦ Finset.sum_le_sum fun ν _ ↦ hweight l ν y
        _ = (Fintype.card ι : ℝ) * c *
            ∑ l : LatticeLink (ι → ZMod n) ι,
              Real.exp (-((α - w) * torusDist l.site y.1.site)) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
          ring
        _ ≤ (Fintype.card ι : ℝ) * c * (Fintype.card ι * Z) :=
          mul_le_mul_of_nonneg_left hfull' (mul_nonneg (Nat.cast_nonneg _) hc)
        _ = _ := by ring
  · let := InnerProductSpace.rclikeToReal ℂ τ.GNS
    constructor
    · intro l y
      simpa only [LinearIsometryEquiv.norm_map] using hTb l y
    · intro l ν y
      simpa only [LinearIsometryEquiv.norm_map] using hDb l ν y

end LatticeGauge
