/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePulledMinimizerLiftGradient

/-!
# Sums over the retained rows of a domain sequence

On a domain sequence, an operator from the fields on the bonds of the levels whose value on the
data of one coarse bond decays exponentially from this bond is bounded on the data of all retained
rows. The statement holds for the composition of the operator with any linear map into a normed
space, so it applies to the values and to the covariant gradient at the same time, at any colour.

* `layerScale_mul_sum_exp_neg_layerDist_retainedLevelBond_le`: the geometric sum;
* `norm_apply_retained_mulVec_le_sum`: the operator as a sum over the rows;
* `layerScale_mul_norm_apply_retained_mulVec_le`: its bound in the supremum norm of the data.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [DecidableEq κ] {L : ℕ} [NeZero L]

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The geometric sum over the retained rows**: on a domain sequence with separation
`ϱ ≥ 2 + 64 (d + 1) log L / δ`, `δ > 0`, the sum over the retained rows `p` of
`e^{-δ D(x, a_p)} m_p⁻¹`, `m_p` the scale and `a_p` the anchor of the bond of the levels of `p`, is
at most `C ℓ(x)⁻¹`, with `C` depending on `d`, `L` and `δ` only. -/
theorem layerScale_mul_sum_exp_neg_layerDist_retainedLevelBond_le [Nonempty ι] {N K Mc : ℕ}
    [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) {δ : ℝ} (hδ : 0 < δ)
    (hϱ : 2 + 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ ≤ ϱ)
    (x : ι → ZMod (towerSize L N K)) :
    layerScale L K Ω x * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω x
          (if layer K Ω (retainedLevelBond hΩ p.1 p.2).1.1.2 =
              (retainedLevelBond hΩ p.1 p.2).1.1.1 then (retainedLevelBond hΩ p.1 p.2).1.1.2
            else (retainedLevelBond hΩ p.1 p.2).1.1.2 +
              (L ^ ((retainedLevelBond hΩ p.1 p.2).1.1.1 : ℕ)) •
                (Pi.single (retainedLevelBond hΩ p.1 p.2).1.2 1 :
                  ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ ((retainedLevelBond hΩ p.1 p.2).1.1.1 : ℕ))⁻¹ ≤
      Real.exp (δ * Fintype.card ι) * (L * (L * (2 * Fintype.card ι * ((L : ℝ) *
        (1 + 2 / (δ / 2 / 2)) * layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4))))) := by
  obtain ⟨ν⟩ := ‹Nonempty ι›
  have := Nonempty.intro ν
  -- the kernel read at the corner of the cell
  obtain ⟨e, he⟩ : ∃ e : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ, e = fun p l ↦
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω (layerCorner L K Ω l.site)
          (if layer K Ω (towerCorner L N K p.1 p.2.1.site) = K - p.1 then
            towerCorner L N K p.1 p.2.1.site
          else towerCorner L N K p.1 p.2.1.site + (L ^ (K - (p.1 : ℕ))) •
            (Pi.single p.2.1.dir 1 : ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := ⟨_, rfl⟩
  have he0 : ∀ p l, 0 ≤ e p l := fun p l ↦ by rw [he]; positivity
  let T : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → ℂ) →ₗ[ℂ]
      LatticeLink (ι → ZMod (towerSize L N K)) ι → ℂ :=
    { toFun := fun w l ↦ ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        (e p l : ℂ) * w p.1 p.2
      map_add' := fun w w' ↦ funext fun l ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ funext fun l ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ ↦ by ring }
  let H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → ℂ) →L[ℂ]
      ScaledSup (layerCurlScaling ℂ L K N Ω) :=
    (ScaledSup.equiv (layerCurlScaling ℂ L K N Ω)).symm.toContinuousLinearMap.comp
      (LinearMap.toContinuousLinearMap T)
  have hH : ∀ w l, ScaledSup.toFun (H w) l =
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), (e p l : ℂ) * w p.1 p.2 :=
    fun _ _ ↦ rfl
  have h := layerScale_mul_norm_toFun_le_of_entry hΩ hδ hϱ H (B := 1) zero_le_one
    (fun p w l ↦ by
      rw [hH, Finset.sum_eq_single p (fun q _ hq ↦ by
        rw [show (⟨q.1, q.2⟩ : Σ j : Fin (K + 1), retainedBonds L N K Ω j) = q from rfl,
          Pi.single_eq_of_ne hq, mul_zero]) (fun hp ↦ absurd (Finset.mem_univ p) hp),
        show (⟨p.1, p.2⟩ : Σ j : Fin (K + 1), retainedBonds L N K Ω j) = p from rfl,
        Pi.single_eq_same, norm_mul, Complex.norm_real, Real.norm_of_nonneg (he0 p l), he, one_mul])
    (fun _ _ ↦ 1) ⟨x, ν⟩
  have h1 : ‖(fun _ _ ↦ 1 : (j : Fin (K + 1)) → retainedBonds L N K Ω j → ℂ)‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦
      (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ ↦ norm_one.le
  have h2 : ‖ScaledSup.toFun (H fun _ _ ↦ 1) ⟨x, ν⟩‖ =
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), e p ⟨x, ν⟩ := by
    rw [hH]
    simp only [mul_one]
    rw [← Complex.ofReal_sum, Complex.norm_real,
      Real.norm_of_nonneg (Finset.sum_nonneg fun p _ ↦ he0 p _)]
  rw [h2, one_mul] at h
  have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
  have hS := layerSumConst_nonneg (Fintype.card ι) L (δ / 2 / 2 / 4)
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = L * (L * (2 * Fintype.card ι * ((L : ℝ) *
        (1 + 2 / (δ / 2 / 2)) * layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))) := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := by rw [hCs]; positivity
  rw [← hCs] at h ⊢
  calc _ ≤ layerScale L K Ω x * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (δ * Fintype.card ι) * e p ⟨x, ν⟩ := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦ ?_) hx.le
        rw [he, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (exp_neg_mul_layerDist_le_mul_layerCorner hΩ.isMultiscaleGeometry hδ.le x _)
          (by positivity)
    _ = Real.exp (δ * Fintype.card ι) * (layerScale L K Ω x *
        ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), e p ⟨x, ν⟩) := by
        rw [← Finset.mul_sum]
        ring
    _ ≤ Real.exp (δ * Fintype.card ι) * (Cs * 1) :=
        mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left h1 hCs0))
          (Real.exp_pos _).le
    _ = _ := by rw [mul_one]

/-- **The operator of the retained rows from its values on the data of one coarse bond, as a sum
over the rows**: let `M` be a matrix from the bonds of the levels to the bonds of the torus and
`M₀ = M(·, bond of p) · diag(L^{d (K - j(p))})` its restriction to the retained rows `p`. Let `T` be
a linear map from the `1`-forms to a normed space such that, for the data `g` on one coarse bond
`u` of scale `m`, `‖T (M diag(L^i) g)‖ ≤ B m^{-d} e^{-δ D(x, a_u)} ‖g‖`. Then
`‖T (M₀ c)‖ ≤ B ∑_p e^{-δ D(x, a_p)} m_p⁻¹ ‖c_p‖` for all data `c` on the retained rows. -/
theorem norm_apply_retained_mulVec_le_sum {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω) {δ : ℝ}
    (M : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (T : (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) →ₗ[ℂ] V)
    (x : ι → ZMod (towerSize L N K)) {B : ℝ}
    (hT : ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) →
      ‖T ((M * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)‖ ≤
        B * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω x
            (if layer K Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) * √(∑ r, ‖g r‖ ^ 2))
    (c : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ → ℂ) :
    ‖T ((M.submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ c)‖ ≤
      B * ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω x
          (if layer K Ω (retainedLevelBond hΩ p.1 p.2).1.1.2 =
              (retainedLevelBond hΩ p.1 p.2).1.1.1 then (retainedLevelBond hΩ p.1 p.2).1.1.2
            else (retainedLevelBond hΩ p.1 p.2).1.1.2 +
              (L ^ ((retainedLevelBond hΩ p.1 p.2).1.1.1 : ℕ)) •
                (Pi.single (retainedLevelBond hΩ p.1 p.2).1.2 1 :
                  ι → ZMod (towerSize L N K))))) *
          ((L : ℝ) ^ ((retainedLevelBond hΩ p.1 p.2).1.1.1 : ℕ))⁻¹ * ‖euclideanField c p‖ := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  -- the datum of one row, on its bond of the levels
  obtain ⟨g, hg⟩ : ∃ g : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) →
      LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ, g = fun p r ↦
        if r.1 = retainedLevelBond hΩ p.1 p.2 then
          (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) ^ Fintype.card ι *
            (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ)⁻¹ * c (p, r.2) else 0 := ⟨_, rfl⟩
  have hsum : (M.submatrix id (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ c =
      ∑ p : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), (M * diagonal
        (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ ↦
          (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g p := by
    funext e
    rw [Finset.sum_apply]
    simp only [mulVec, dotProduct, mul_diagonal, submatrix_apply, id_eq]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (retainedLevelBond hΩ p.1 p.2)
      (fun u _ hu ↦ Finset.sum_eq_zero fun i _ ↦ by rw [hg]; simp only [hu, ite_false, mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hm : (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (pow_pos hL0 _).ne'
    rw [hg]
    simp only [ite_true]
    change _ = M e (retainedLevelBond hΩ p.1 p.2, i) * (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) * _
    rw [show (L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) =
      (((L : ℝ) ^ (K - (p.1 : ℕ)) : ℝ) : ℂ) ^ Fintype.card ι by
        push_cast
        rw [mul_comm, pow_mul]]
    field_simp
  have hnorm : ∀ p, √(∑ r, ‖g p r‖ ^ 2) =
      ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
        ‖euclideanField c p‖ := by
    intro p
    have hm : (0 : ℝ) ≤ ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ := by positivity
    have h1 : ∑ r, ‖g p r‖ ^ 2 = (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι *
        ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹) ^ 2 * ∑ i, ‖c (p, i)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single (retainedLevelBond hΩ p.1 p.2)
        (fun u _ hu ↦ Finset.sum_eq_zero fun i _ ↦ by
          rw [hg]
          simp only [hu, ite_false, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
            zero_pow])
        (fun h ↦ absurd (Finset.mem_univ _) h), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hg]
      simp only [ite_true]
      rw [norm_mul, norm_mul, norm_pow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (pow_pos hL0 _).le, mul_pow]
    rw [h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hm, EuclideanSpace.norm_eq]
    rfl
  rw [hsum, map_sum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
  refine (hT (retainedLevelBond hΩ p.1 p.2) (g p) fun r hr ↦ ?_).trans_eq ?_
  · by_contra h
    exact hr (by rw [hg]; simp only [h, ite_false])
  · rw [hnorm p]
    have hm : (0 : ℝ) < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos hL0 _
    have hD : (0 : ℝ) < ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι := pow_pos hm _
    have h3 : ∀ E : ℝ, B * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι)⁻¹ * E *
        (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ *
          ‖euclideanField c p‖) =
        B * (E * ((L : ℝ) ^ (K - (p.1 : ℕ)))⁻¹ * ‖euclideanField c p‖) := fun E ↦ by
      field_simp
    exact h3 _

/-- **The operator of the retained rows in the supremum norm of the data**: in the situation of
`norm_apply_retained_mulVec_le_sum`, on a domain sequence with separation
`ϱ ≥ 2 + 64 (d + 1) log L / δ`, `ℓ(x) ‖T (M₀ c)‖ ≤ B C X` when the colour vectors of `c` have norm
at most `X`, with the constant `C` of
`layerScale_mul_sum_exp_neg_layerDist_retainedLevelBond_le`. -/
theorem layerScale_mul_norm_apply_retained_mulVec_le [Nonempty ι] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω) {δ : ℝ}
    (hδ : 0 < δ) (hϱ : 2 + 64 * ((Fintype.card ι : ℝ) + 1) * Real.log L / δ ≤ ϱ)
    (M : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ)
    {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℂ V]
    (T : (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) →ₗ[ℂ] V)
    (x : ι → ZMod (towerSize L N K)) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ (u : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω)
      (g : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ),
      (∀ r, g r ≠ 0 → r.1 = u) →
      ‖T ((M * diagonal (fun r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ ↦
        (((L : ℝ) ^ (r.1.1.1.1 : ℕ) : ℝ) : ℂ))) *ᵥ g)‖ ≤
        B * (((L : ℝ) ^ (u.1.1.1 : ℕ)) ^ Fintype.card ι)⁻¹ *
          Real.exp (-(δ * layerDist 𝕋 (L : ℝ) K Ω x
            (if layer K Ω u.1.1.2 = u.1.1.1 then u.1.1.2
              else u.1.1.2 + (L ^ (u.1.1.1 : ℕ)) •
                (Pi.single u.1.2 1 : ι → ZMod (towerSize L N K))))) * √(∑ r, ‖g r‖ ^ 2))
    (c : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ → ℂ) {X : ℝ} (hX : 0 ≤ X)
    (hc : ∀ p, ‖euclideanField c p‖ ≤ X) :
    layerScale L K Ω x * ‖T ((M.submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
        diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ c)‖ ≤
      B * (Real.exp (δ * Fintype.card ι) * (L * (L * (2 * Fintype.card ι * ((L : ℝ) *
        (1 + 2 / (δ / 2 / 2)) * layerSumConst (Fintype.card ι) L (δ / 2 / 2 / 4)))))) * X := by
  have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
  refine (mul_le_mul_of_nonneg_left (norm_apply_retained_mulVec_le_sum hΩ M T x hT c)
    hx.le).trans ?_
  rw [mul_left_comm, mul_assoc B]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (mul_le_mul_of_nonneg_right
    (layerScale_mul_sum_exp_neg_layerDist_retainedLevelBond_le hΩ hδ hϱ x) hX)) hB
  rw [mul_assoc, Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ ↦
    mul_le_mul_of_nonneg_left (hc p) (by positivity)) hx.le

end LatticeGauge.Multiscale
