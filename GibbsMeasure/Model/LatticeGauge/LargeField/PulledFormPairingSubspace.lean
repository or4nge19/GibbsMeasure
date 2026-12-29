/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CoarseOperatorSubspace
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.CoarseFamily

/-!
# The pairings of the pulled form with a lift on a colour subspace

T. Bałaban, CMP 102 (1985), 277, (88)–(89), p. 291, at a real subspace `𝔤` of the self-adjoint
elements which is invariant under the conjugations, for every `L ≥ 2`: the form `Δ_π` paired with a
lift tested on one retained row, and with a lift tested on one link. Only the trace coordinates of
the lift along `𝔤` enter.

* `exists_retainedData_levelBond`: the data of the retained rows on the bonds of the levels;
* `norm_form_lift_pairing_le_of_mul_eq_conjTranspose_mul`: from a factorisation `Δ M = Qᴴ X`;
* `exists_norm_pulledForm_lift_pairing_le_subrepresentation`: at `𝔤`.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] {𝔤 : Submodule ℝ A} [Fintype κ] [DecidableEq κ]
  (b : Module.Basis κ ℝ 𝔤) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))

local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

omit [Fintype ι] [LinearOrder ι] [DecidableEq κ] [StarOrderedRing A] in
/-- The coordinates `τ(e_i Z(l))` of a field at one link, in the Euclidean norm. -/
theorem norm_euclideanField_map_mul_le {X : Type*} (e : κ → A) {Cb : ℝ}
    (hc : ∀ z : A, √(∑ i, ‖τ (e i * z)‖ ^ 2) ≤ Cb * ‖z‖) (Z : LatticeLink X ι → A) (x : X × ι) :
    ‖euclideanField (fun p : (X × ι) × κ ↦ τ (e p.2 * Z ⟨p.1.1, p.1.2⟩)) x‖ ≤
      Cb * ‖Z ⟨x.1, x.2⟩‖ := by
  rw [EuclideanSpace.norm_eq]
  exact hc (Z ⟨x.1, x.2⟩)

omit [StarOrderedRing A] in
/-- **The data of the retained rows on the bonds of the levels**: for data `w` on the retained rows
there is a coarse field `d(w)` on the bonds of the levels with `d(w)_p = m_p^d τ(e_i w(p))` at the
retained rows `p`, `m_p = L^{K - j(p)}`, and `0` elsewhere. -/
theorem exists_retainedData_levelBond (e : κ → A) {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω) {Cb : ℝ}
    (hCb0 : 0 ≤ Cb) (hc : ∀ z : A, √(∑ i, ‖τ (e i * z)‖ ^ 2) ≤ Cb * ‖z‖) :
    ∃ d : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →
        LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ,
      (∀ w (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        (∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), q ≠ p → w q.1 q.2 = 0) →
        ∀ r, r.1 ≠ retainedLevelBond hΩ p.1 p.2 → d w r = 0) ∧
      (∀ w (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        √(∑ i, ‖d w (retainedLevelBond hΩ p.1 p.2, i)‖ ^ 2) ≤
          ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (Cb * ‖w p.1 p.2‖)) ∧
      (∀ w (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
        √(∑ i, ‖d w (r, i)‖ ^ 2) ≤ ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * (Cb * ‖w‖)) ∧
      ∀ {m : Type*} (M : Matrix m
          (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ) w,
        (M.submatrix id (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
          diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
          (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            τ (e q.2 * w q.1.1 q.1.2)) = M *ᵥ d w := by
  obtain ⟨d, hd⟩ : ∃ d : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →
      LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ, ∀ w r, d w r =
        ∑ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
          if (retainedLevelBond hΩ q.1.1 q.1.2, q.2) = r then
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))) * τ (e q.2 * w q.1.1 q.1.2)
          else 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hdr : ∀ w (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) i,
      d w (retainedLevelBond hΩ p.1 p.2, i) =
        (L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ))) * τ (e i * w p.1 p.2) := fun w p i ↦ by
    rw [hd]
    refine (Finset.sum_eq_single (p, i) (fun q _ hq ↦ ite_eq_right fun h ↦ hq ?_)
      fun h ↦ absurd (Finset.mem_univ _) h).trans (ite_eq_left rfl)
    exact Prod.ext (retainedLevelBond_injective hΩ (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hd0 : ∀ w r, (∀ p : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
      retainedLevelBond hΩ p.1 p.2 ≠ r.1) → d w r = 0 := fun w r hr ↦ by
    rw [hd]
    exact Finset.sum_eq_zero fun q _ ↦ ite_eq_right fun h ↦ hr q.1 (congrArg Prod.fst h)
  have hscale : ∀ p : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
      ‖(L : ℂ) ^ (Fintype.card ι * (K - (p.1 : ℕ)))‖ =
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι := fun p ↦ by
    rw [norm_pow, Complex.norm_natCast, pow_mul']
  have hdp : ∀ w (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      √(∑ i, ‖d w (retainedLevelBond hΩ p.1 p.2, i)‖ ^ 2) ≤
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (Cb * ‖w p.1 p.2‖) := fun w p ↦ by
    simp only [hdr, norm_mul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), hscale]
    exact mul_le_mul_of_nonneg_left (hc _) (by positivity)
  have hdn : ∀ w (r : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω),
      √(∑ i, ‖d w (r, i)‖ ^ 2) ≤
        ((L : ℝ) ^ (r.1.1.1 : ℕ)) ^ Fintype.card ι * (Cb * ‖w‖) := fun w r ↦ by
    by_cases hr : ∃ p : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
        retainedLevelBond hΩ p.1 p.2 = r
    · obtain ⟨p, rfl⟩ := hr
      refine (hdp w p).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((norm_le_pi_norm (w p.1) p.2).trans (norm_le_pi_norm w p.1)) hCb0) (by positivity))
    · have h1 : ∀ i, d w (r, i) = 0 := fun i ↦ hd0 w (r, i) fun p hp ↦ hr ⟨p, hp⟩
      simp only [h1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        Finset.sum_const_zero, Real.sqrt_zero]
      positivity
  refine ⟨d, fun w p hw r hr ↦ ?_, hdp, hdn, fun M w ↦ funext fun p ↦ ?_⟩
  · by_cases hr' : ∃ p' : Σ j : Fin (K + 1), retainedBonds L N K Ω j,
        retainedLevelBond hΩ p'.1 p'.2 = r.1
    · obtain ⟨p', hp'⟩ := hr'
      have h2 : p' ≠ p := fun h ↦ hr (by rw [← hp', h])
      have h3 : r = (retainedLevelBond hΩ p'.1 p'.2, r.2) := Prod.ext hp'.symm rfl
      rw [h3, hdr, hw p' h2, mul_zero, map_zero, mul_zero]
    · exact hd0 w r fun p' hp' ↦ hr' ⟨p', hp'⟩
  · simp only [mulVec, dotProduct, mul_diagonal, submatrix_apply, id_eq, hd, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]

omit [StarOrderedRing A] in
/-- **The pairings of a form with a lift, from a factorisation through the averages**: let `Δ` be a
symmetric matrix on the coordinates `c(Z) = τ(e_i Z(l))` of the fields, `M` a matrix from the bonds
of the levels to the links and `Q` a real matrix with `Δ M = Qᴴ X`, `X` symmetric, with the bounds
of `exists_coarseOperator_norm_le_subrepresentation` and the constant `K_c`. For every operator `H`
from the data on the retained rows to the fields with coordinates `M c(X)`, up to the weights of the
rows, and `P(Z, Z') = c(Z) ⬝ Δ c(Z')`: `P` is symmetric, and with `C₈ = (K_c² + K_c) C_b²`
`|P(Y, H δ_p u)| ≤ C₈ ‖Y‖ m_p^{d-4} ‖u‖` and `|P(H w, δ_l u)| ≤ C₈ ‖w‖ ℓ(l)⁻³ ‖u‖`; and
`P(y, H w) = 0` if `Q c(y) = 0`. -/
theorem norm_form_lift_pairing_le_of_mul_eq_conjTranspose_mul (e : κ → A) {L N K Mc : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) {Kc Cb : ℝ} (hKc : 0 ≤ Kc) (hCb0 : 0 ≤ Cb)
    (hc : ∀ z : A, √(∑ i, ‖τ (e i * z)‖ ^ 2) ≤ Cb * ‖z‖)
    {Δ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ} (hsymm : Δ.IsSymm)
    {M : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ}
    {Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ} (hQr : Q.map (starRingEnd ℂ) = Q)
    {X : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ) ℂ} (hXs : X.IsSymm)
    (he : Δ * M = Qᴴ * X)
    (hcoarse : ∀ (v : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ → ℂ)
      (β : ℝ), 0 ≤ β → (∀ c, √(∑ i, ‖v (c, i)‖ ^ 2) ≤
          ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β) →
        (∀ c, √(∑ i, ‖(X *ᵥ v) (c, i)‖ ^ 2) ≤ Kc * (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 4)⁻¹ * β) ∧
        ∀ x, ‖euclideanField ((Δ * M) *ᵥ v) x‖ ≤ Kc * (layerScale L K Ω x.1 ^ 3)⁻¹ * β)
    (hrows : ∀ (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (β : ℝ), 0 ≤ β →
        (∀ x ν, layerScale L K Ω x * ‖euclideanField v (x, ν)‖ ≤ β) →
        ∀ c, √(∑ i, ‖(Q *ᵥ v) (c, i)‖ ^ 2) ≤
          Kc * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * β)
    {P₁ : Type*} [Fintype P₁]
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P₁ A)
    (hSw : ∀ l, layerScale L K Ω l.site ≤ S.weight l)
    (Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (hHl : ∀ X (p : ((ι → ZMod (towerSize L N K)) × ι) × κ),
      τ (e p.2 * ScaledSup.toFun (Hl X) ⟨p.1.1, p.1.2⟩) =
        ((M.submatrix id (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
          diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))) *ᵥ
          fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦ τ (e q.2 * X q.1.1 q.1.2)) p)
    (P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (hP : ∀ Z Z', P Z Z' = (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        τ (e p.2 * Z ⟨p.1.1, p.1.2⟩)) ⬝ᵥ
      (Δ *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ τ (e p.2 * Z' ⟨p.1.1, p.1.2⟩))) :
    (∀ x y, P x y = P y x) ∧
    (∀ y, (Q *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ τ (e p.2 * y ⟨p.1.1, p.1.2⟩)) = 0 →
      ∀ w, P y (ScaledSup.toFun (Hl w)) = 0) ∧
    (∀ (Y : ScaledSup S) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
      ‖P (ScaledSup.toFun Y) (ScaledSup.toFun (Hl fun j c ↦
          (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
        (Kc * Kc * Cb ^ 2 + Kc * Cb ^ 2) * ‖Y‖ *
          ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖) ∧
    ∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
        (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
      ‖P (ScaledSup.toFun (Hl w)) (Pi.single l u)‖ ≤
        (Kc * Kc * Cb ^ 2 + Kc * Cb ^ 2) * ‖w‖ * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  have hPs : ∀ x y, P x y = P y x := fun x y ↦ by
    rw [hP, hP]
    exact hsymm.dotProduct_mulVec_comm
  obtain ⟨c, hcd⟩ : ∃ c : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
      ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ, ∀ Z, c Z = fun p ↦
        τ (e p.2 * Z ⟨p.1.1, p.1.2⟩) := ⟨_, fun _ ↦ rfl⟩
  simp only [← hcd] at hP
  obtain ⟨d, hds, hdp, hdn, hdM⟩ := exists_retainedData_levelBond τ e hΩ hCb0 hc
  -- the coordinates of the lift
  have hcH : ∀ w, c (ScaledSup.toFun (Hl w)) = M *ᵥ d w := fun w ↦ by
    rw [hcd]
    funext p
    rw [hHl, hdM]
  have hΔH : ∀ w, Δ *ᵥ c (ScaledSup.toFun (Hl w)) =
      (Δ * M) *ᵥ d w := fun w ↦ by rw [hcH, mulVec_mulVec]
  refine ⟨hPs, fun y hy w ↦ ?_, fun Y p u ↦ ?_, fun w l u ↦ ?_⟩
  · have h2 : (Δ * M) *ᵥ d w = Qᴴ *ᵥ (X *ᵥ d w) := by
      rw [mulVec_mulVec]
      exact congrArg (· *ᵥ d w) he
    have h3 : Q *ᵥ c y = 0 := by rw [hcd]; exact hy
    rw [hP, hΔH, h2, Matrix.dotProduct_conjTranspose_mulVec_of_map_starRingEnd hQr, h3,
      zero_dotProduct]
  · obtain ⟨w, hw⟩ : ∃ w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A, w = fun j c ↦
        (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩ := ⟨_, rfl⟩
    have hwp : w p.1 p.2 = u := by
      rw [hw]
      exact Pi.single_eq_same (M := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A) p u
    have hw0 : ∀ q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j), q ≠ p → w q.1 q.2 = 0 :=
      fun q hq ↦ by
        rw [hw]
        exact Pi.single_eq_of_ne (M := fun _ : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) ↦ A)
          hq u
    rw [← hw, hP, hΔH]
    -- the pairing is read on the row `p` by the symmetry of `X`
    have h1 : c (ScaledSup.toFun Y) ⬝ᵥ ((Δ * M) *ᵥ d w) =
        d w ⬝ᵥ (X *ᵥ (Q *ᵥ c (ScaledSup.toFun Y))) := by
      have h2 : (Δ * M) *ᵥ d w = Qᴴ *ᵥ (X *ᵥ d w) := by
        rw [mulVec_mulVec]
        exact congrArg (· *ᵥ d w) he
      rw [h2, Matrix.dotProduct_conjTranspose_mulVec_of_map_starRingEnd hQr]
      exact hXs.dotProduct_mulVec_comm
    have hsupp := hds w p hw0
    have hYv : ∀ x ν, layerScale L K Ω x * ‖euclideanField (c (ScaledSup.toFun Y)) (x, ν)‖ ≤
        Cb * ‖Y‖ := fun x ν ↦ by
      have h2 : ‖euclideanField (c (ScaledSup.toFun Y)) (x, ν)‖ ≤
          Cb * ‖ScaledSup.toFun Y ⟨x, ν⟩‖ := by
        rw [hcd]
        exact norm_euclideanField_map_mul_le τ e hc _ (x, ν)
      have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) x
      calc _ ≤ layerScale L K Ω x * (Cb * ‖ScaledSup.toFun Y ⟨x, ν⟩‖) :=
            mul_le_mul_of_nonneg_left h2 hx.le
        _ = Cb * (layerScale L K Ω x * ‖ScaledSup.toFun Y ⟨x, ν⟩‖) := by ring
        _ ≤ Cb * ‖Y‖ := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (hSw ⟨x, ν⟩)
            (norm_nonneg _)).trans (ScaledSup.weight_mul_norm_le Y ⟨x, ν⟩)) hCb0
    have hYb : 0 ≤ Cb * ‖Y‖ := by positivity
    have h4 := (hcoarse (Q *ᵥ c (ScaledSup.toFun Y)) (Kc * (Cb * ‖Y‖)) (by positivity)
      (fun r ↦ (hrows (c (ScaledSup.toFun Y)) (Cb * ‖Y‖) hYb hYv r).trans_eq (by ring))).1
        (retainedLevelBond hΩ p.1 p.2)
    have h5 := hdp w p
    rw [hwp] at h5
    have hs : 0 < (L : ℝ) ^ (K - (p.1 : ℕ)) := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
    have hz : ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) =
        ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 4)⁻¹ := by
      rw [zpow_sub₀ hs.ne', zpow_natCast, div_eq_mul_inv]
      rfl
    rw [h1]
    refine (Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne hsupp).trans
      ((mul_le_mul h5 h4 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
    change ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ Fintype.card ι * (Cb * ‖u‖) *
      (Kc * (((L : ℝ) ^ (K - (p.1 : ℕ))) ^ 4)⁻¹ * (Kc * (Cb * ‖Y‖))) ≤ _
    calc _ = Kc * Kc * Cb ^ 2 * ‖Y‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) *
          ‖u‖ := by rw [hz]; ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ?_ (norm_nonneg Y)) (by positivity)) (norm_nonneg u)
          have : 0 ≤ Kc * Cb ^ 2 := by positivity
          linarith
  · rw [hPs, hP, hΔH]
    have h1 : ∀ q : ((ι → ZMod (towerSize L N K)) × ι) × κ, q.1 ≠ (l.site, l.dir) →
        c (Pi.single l u) q = 0 := fun q hq ↦ by
      have h2 : (⟨q.1.1, q.1.2⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ≠ l :=
        fun h ↦ hq (by rw [← h])
      rw [hcd]
      beta_reduce
      rw [Pi.single_eq_of_ne h2, mul_zero, map_zero]
    have h2 := (hcoarse (d w) (Cb * ‖w‖) (by positivity) (hdn w)).2 (l.site, l.dir)
    rw [EuclideanSpace.norm_eq] at h2
    have h3 : √(∑ i, ‖c (Pi.single l u) ((l.site, l.dir), i)‖ ^ 2) ≤ Cb * ‖u‖ := by
      rw [hcd]
      refine (congrArg Real.sqrt (Finset.sum_congr rfl fun i _ ↦ ?_)).trans_le (hc u)
      beta_reduce
      rw [show (⟨((l.site, l.dir) : _ × ι).1, ((l.site, l.dir) : _ × ι).2⟩ :
        LatticeLink (ι → ZMod (towerSize L N K)) ι) = l from rfl, Pi.single_eq_same]
    refine (Matrix.norm_dotProduct_le_of_eq_zero_of_fst_ne h1).trans
      ((mul_le_mul h3 h2 (Real.sqrt_nonneg _) (by positivity)).trans ?_)
    have hx := layerScale_pos (k := K) (Ω := Ω) (NeZero.pos L) l.site
    calc Cb * ‖u‖ * (Kc * (layerScale L K Ω l.site ^ 3)⁻¹ * (Cb * ‖w‖)) =
          Kc * Cb ^ 2 * ‖w‖ * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
            ?_ (norm_nonneg w)) (by positivity)) (norm_nonneg u)
          have : 0 ≤ Kc * Kc * Cb ^ 2 := by positivity
          linarith

variable (hb : ∀ i j, Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b i : A) * b j) =
      if i = j then 1 else 0)
  [𝔤.IsUnitaryConjInvariant]

/-- The colour of the invariant subspace, a homomorphism on the unitaries. -/
local notation "ρ𝔤" => Submodule.invariantColour b
  (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- The nearest-neighbour graph of the torus. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ Pi.single μ 1)

/-- **The pairings of `Δ_π` with a lift on a colour subspace, every `L ≥ 2`** (T. Bałaban, CMP 102
(1985), 277, (88)–(89), p. 291): `𝔤` is a real subspace of the self-adjoint elements invariant
under the conjugations. There are `C₈ ≥ 0`, `α_* > 0`, `ϱ_*`, `ν_*`, all bound before the volume,
the depth, the domain sequence and the background, with the following property at every background
of the class of (14), p. 280, `α ≤ α_*`. Let `H` be an operator from the data on the retained rows
to the fields with trace coordinates `M₀ c(X)` along `𝔤`, `M₀` the matrix of the constrained
minimiser, and `P(Z, Z') = c(Z) ⬝ Δ_π c(Z')`. Then `P` is symmetric, and with `m_p = L^{K - j(p)}`
the scale of the row `p`, `|P(Y, H δ_p u)| ≤ C₈ ‖Y‖ m_p^{d-4} ‖u‖` and
`|P(H w, δ_l u)| ≤ C₈ ‖w‖ ℓ(l)⁻³ ‖u‖`; and `P(y, H w) = 0` for the fields `y` with zero averages. -/
theorem exists_norm_pulledForm_lift_pairing_le_subrepresentation [Nonempty ι]
    [FiniteDimensional ℂ A] (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (hτ0 : ∀ x : selfAdjoint A, x ≠ 0 → 0 < τᵣ ((x : A) * x)) {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C₈ αs ϱs : ℝ, ∃ νs : ℕ, 0 ≤ C₈ ∧ 0 < αs ∧
    ∀ (N K Mc : ℕ) [NeZero N], νs ≤ N →
    ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (hΩ : IsDomainSequence L N K Mc ϱ Ω), ϱs ≤ ϱ →
    ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ αs →
      W ∈ domainRegularSet (Pi.single · 1) (plaquetteDivergence (Pi.single · 1) 1) L
        (fun _ ↦ α) (fun _ ↦ α) Ω K Set.univ →
    ∀ Q : Matrix (LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Q = levelBondAverageMatrix b τᵣ h𝔤 W K Ω →
    let Q' := cellKernelMatrix L K Ω
      (fun c z ↦ gaugeAverageKernel L N K contourFamily K Ω W c z ρ𝔤)
    let H := torusHessianMatrixOfFamily (fun i ↦ Submodule.inclusion h𝔤 (b i)) τᵣ univ W
    let D := (torusDiffMatrix (fun l ↦ ρ𝔤 (W l))).submatrix id
      (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ //
        x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _)
    let R := multiscaleLandauProjection univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Sπ := 1 - D * multiscaleLandauGauge univ L K Ω (fun l ↦ ρ𝔤 (W l)) Q' a
    let Δπ := Sπᴴ * H * Sπ
    let Tπ := Δπ + D * R * Dᴴ + Qᴴ * diagonal (fun r : LevelBond univ L K Ω × κ ↦
      ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q
    let M₀ := (constrainedMinimizer Tπ⁻¹ Q).submatrix id
        (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
          (retainedLevelBond hΩ q.1.1 q.1.2, q.2)) *
      diagonal (fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
        (L : ℂ) ^ (Fintype.card ι * (K - (q.1.1 : ℕ))))
    ∀ {P₁ : Type*} [Fintype P₁]
      (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P₁ A),
      (∀ l, layerScale L K Ω l.site ≤ S.weight l) →
    ∀ Hl : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S,
      (∀ X (p : ((ι → ZMod (towerSize L N K)) × ι) × κ),
        τ ((b p.2 : A) * ScaledSup.toFun (Hl X) ⟨p.1.1, p.1.2⟩) =
          (M₀ *ᵥ fun q : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ ↦
            τ ((b q.2 : A) * X q.1.1 q.1.2)) p) →
    ∀ P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ]
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ,
      (∀ Z Z', P Z Z' = (fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          τ ((b p.2 : A) * Z ⟨p.1.1, p.1.2⟩)) ⬝ᵥ
        (Δπ *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          τ ((b p.2 : A) * Z' ⟨p.1.1, p.1.2⟩))) →
      (∀ x y, P x y = P y x) ∧
      (∀ y, (Q *ᵥ fun p : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          τ ((b p.2 : A) * y ⟨p.1.1, p.1.2⟩)) = 0 →
        ∀ w, P y (ScaledSup.toFun (Hl w)) = 0) ∧
      (∀ (Y : ScaledSup S) (p : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (u : A),
        ‖P (ScaledSup.toFun Y) (ScaledSup.toFun (Hl fun j c ↦
            (Pi.single p u : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c⟩))‖ ≤
          C₈ * ‖Y‖ * ((L : ℝ) ^ (K - (p.1 : ℕ))) ^ ((Fintype.card ι : ℤ) - 4) * ‖u‖) ∧
      ∀ (w : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
          (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
        ‖P (ScaledSup.toFun (Hl w)) (Pi.single l u)‖ ≤
          C₈ * ‖w‖ * (layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
  obtain ⟨Kc, αs, ϱs, νs, hKc, hαs, H0⟩ :=
    exists_coarseOperator_norm_le_subrepresentation (ι := ι) b τ htr hb h𝔤 hτ0 hL ha
  obtain ⟨t, ht⟩ : ∃ t : A →L[ℂ] ℂ, ∀ z, t z = τ z :=
    ⟨PositiveContinuousLinearMap.ofClass τ, fun _ ↦ rfl⟩
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = ∑ i, ‖t‖ * ‖(b i : A)‖ := ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by rw [hCb]; positivity
  -- the trace coordinates of one value
  have hc : ∀ z : A, √(∑ i, ‖τ ((b i : A) * z)‖ ^ 2) ≤ Cb * ‖z‖ := fun z ↦ by
    have h1 : √(∑ i, ‖τ ((b i : A) * z)‖ ^ 2) =
        ‖euclideanField (fun r : Unit × κ ↦ τ ((b r.2 : A) * z)) ()‖ := by
      rw [EuclideanSpace.norm_eq]
      rfl
    rw [h1]
    refine (norm_euclideanField_le_sum (fun r : Unit × κ ↦ τ ((b r.2 : A) * z)) ()).trans ?_
    rw [hCb, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← ht, mul_assoc]
    exact (t.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg t))
  refine ⟨Kc * Kc * Cb ^ 2 + Kc * Cb ^ 2, αs, ϱs, νs, by positivity, hαs,
    fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW Q hQ ↦ ?_⟩
  obtain ⟨X, hXs, hsymm, hQr, he, hcoarse, hrows⟩ := H0 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW Q hQ
  intro Q' H D R Sπ Δπ Tπ M₀ P₁ _ S hSw Hl hHl P hP
  exact norm_form_lift_pairing_le_of_mul_eq_conjTranspose_mul τ (fun i ↦ (b i : A)) hΩ hKc hCb0 hc
    hsymm hQr hXs he hcoarse hrows S hSw Hl hHl P hP

end LatticeGauge.Multiscale
