/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedRowNorm

/-!
# The blocked chamber operator at small connections

A reduction of FBM1 Proposition 3.2 (`prop:small-connection-inverse`), the first bound, at the
depths `k ≥ 1` (the differences: `exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`):
replacing the trivial
link field by a link field `u` close to one, and the gauge phases of the means by phases close to
the zero-field ones, changes the blocked operator by `V` with `N(V) ≤ C_V δ`: the external hop
(`weightedRowNorm_chamberDirac_sub_le`, from `chamberDirac_sub_apply` and
`norm_bondPhase_sub_one_le`), the block means (`coe_weightedRowNorm_blockMean_sub_le`) and the
spin projections of the penalty (`coe_weightedRowNorm_spinProjection_le`). For
`N(V) N(F₀⁻¹) ≤ 1/2` the Neumann series
(`Matrix.isUnit_add_and_weightedRowNorm_ringInverse_add_le`) gives `N(F⁻¹) ≤ 2 N(F₀⁻¹)`
(`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`).

The phases of the means enter as arbitrary `U(1)`-valued functions within `ℓ₁ δ` of the
zero-field ones (the penalty coefficients are `O(b/ℓ₁)`); FBM1's covariant phases (`φ_A` of the
nested path means `τA`) are bounded on FBM1's domain in
`Model/ChamberDirac/DeterminantExpansionGauge` and `Model/ChamberDirac/LocalDeterminantDomain`.
The Hölder bound of Proposition 3.2 is `Model/ChamberDirac/BlockedSmallHolder`.

The norms are the row norms weighted by `exp ((ϑ/ℓ₁) d(x, x'))`, `d` the `ℓ¹` distance of the
torus between the photon sites, of `Model/ChamberDirac/BlockedRowNorm`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.2, Proposition 3.2 and its proof.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell
open scoped Kronecker NNReal

namespace AffineSignedPerm

section Hop

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X)
  {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

omit [DecidableEq X] in
/-- A link field within `δ` of one has bond phases within `δ` of one. -/
theorem norm_bondPhase_sub_one_le {u : CubicalCell X (Fin (n + 1)) 1 → Circle} {δ : ℝ}
    (hu : ∀ b, ‖(u b : ℂ) - 1‖ ≤ δ) (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖(bondPhase p u x i : ℂ) - 1‖ ≤ δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hu (linkEquiv (x.1, x.2.right 0)))
  unfold bondPhase
  split_ifs
  · exact hu _
  · rw [Circle.coe_inv_eq_conj, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj]
    exact hu _
  · simpa using hδ

/-- **The change of the chamber Dirac matrix with the link field** lives on the external bonds:
`(𝒟[u] - 𝒟[1])(a, b) = -(U(a, a^{(n+1)}) - 1) w(a, a^{(n+1)})` over the external bond. -/
theorem chamberDirac_sub_apply (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    (chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) a b =
      -(if chamberNeighbor p a.1 (Fin.last (n + 1)) = b.1 then
        ((bondPhase p u a.1 (Fin.last (n + 1)) : ℂ) - 1) *
          bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2 else 0) := by
  rw [Matrix.sub_apply, chamberDirac_apply, chamberDirac_apply, sub_sub_sub_cancel_left,
    ← sum_sub_distrib, ← neg_sub, sum_eq_single (Fin.last (n + 1))]
  · split_ifs <;> simp [bondPhase_one, sub_mul]
  · intro i _ hi
    have h1 : bondPhase p u a.1 i = 1 := by simp [bondPhase, hi]
    split_ifs <;> simp [h1, bondPhase_one]
  · simp

end Hop

/-! ### Weighted row norms on the torus -/

section Torus

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- The external bond moves the photon site by at most one step of the torus. -/
theorem torusDist_chamberNeighbor_last_le {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1)
    (x : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) :
    torusDist x.1 (chamberNeighbor p x (Fin.last (n + 1))).1 ≤ 1 := by
  rw [chamberNeighbor_last_fst, hp]
  rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h
  · rw [h, Units.val_one, one_smul]
    exact torusDist_add_single_le x.1 _
  · rw [h, Units.val_neg, Units.val_one, neg_smul, one_smul, ← sub_eq_add_neg, torusDist_comm]
    have := torusDist_add_single_le (x.1 - Pi.single (x.2.right 0) 1) (x.2.right 0)
    rwa [sub_add_cancel] at this

/-- **A row norm from row sums**: `‖A‖_w ≤ K` if every weighted row sum is at most `K`. -/
theorem coe_weightedRowNorm_le {m R : Type*} [Fintype m] [SeminormedAddCommGroup R]
    {ω : m → m → ℝ≥0} {A : Matrix m m R} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ a, ∑ b, (ω a b : ℝ) * ‖A a b‖ ≤ K) : (weightedRowNorm ω A : ℝ) ≤ K := by
  have h' : weightedRowNorm ω A ≤ K.toNNReal := by
    refine weightedRowNorm_le_iff.2 fun a ↦ ?_
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hK, NNReal.coe_sum]
    simpa only [NNReal.coe_mul, coe_nnnorm] using h a
  calc _ ≤ (K.toNNReal : ℝ) := NNReal.coe_le_coe.2 h'
    _ = K := Real.coe_toNNReal _ hK

/-- **The weighted row norm of a combination**: `‖∑ₐ cₐ Aₐ‖_w ≤ ∑ₐ ‖cₐ‖ ‖Aₐ‖_w`. -/
theorem coe_weightedRowNorm_sum_smul_le {m κ : Type*} [Fintype m] [Fintype κ]
    (ω : m → m → ℝ≥0) (c : κ → ℂ) (A : κ → Matrix m m ℂ) :
    (weightedRowNorm ω (∑ a, c a • A a) : ℝ) ≤ ∑ a, ‖c a‖ * weightedRowNorm ω (A a) := by
  refine coe_weightedRowNorm_le (sum_nonneg fun a _ ↦ by positivity) fun i ↦ ?_
  calc ∑ j, (ω i j : ℝ) * ‖(∑ a, c a • A a) i j‖ ≤ ∑ j, ∑ a, ‖c a‖ * ((ω i j : ℝ) * ‖A a i j‖) :=
        sum_le_sum fun j _ ↦ by
          rw [Matrix.sum_apply]
          refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
          rw [mul_sum]
          refine sum_le_sum fun a _ ↦ le_of_eq ?_
          rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
          ring
    _ = ∑ a, ‖c a‖ * ∑ j, (ω i j : ℝ) * ‖A a i j‖ := by
        rw [sum_comm]
        simp only [mul_sum]
    _ ≤ ∑ a, ‖c a‖ * weightedRowNorm ω (A a) := sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_left (by
          have := sum_le_weightedRowNorm (w := ω) (A := A a) i
          rw [← NNReal.coe_le_coe, NNReal.coe_sum] at this
          simpa only [NNReal.coe_mul, coe_nnnorm] using this) (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
/-- **The change of the chamber Dirac matrix with the link field** has weighted row norm at most
`e^α δ |s| (|w_{n+1}|/2)(|ρ| + 1)` if `|u - 1| ≤ δ` (FBM1, proof of Prop. 3.2: the external
hop, `|u_B - 1| ≤ η δ e^{η δ}`). -/
theorem weightedRowNorm_chamberDirac_sub_le {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {α : ℝ} (hα : 0 ≤ α)
    {u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle} {δ : ℝ}
    (hu : ∀ b, ‖(u b : ℂ) - 1‖ ≤ δ) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) : ℝ) ≤
      Real.exp α * δ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hu (linkEquiv (0, 0)))
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  rw [Fintype.sum_prod_type, sum_eq_single (chamberNeighbor p a.1 (Fin.last (n + 1)))]
  · have hw : ∀ β, (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a (chamberNeighbor p a.1 (Fin.last (n + 1)), β) : ℝ) ≤
        Real.exp α := fun β ↦ by
      rw [coe_expWeight, Real.exp_le_exp]
      exact mul_le_of_le_one_right hα (torusDist_chamberNeighbor_last_le hp a.1)
    calc ∑ β, (expWeight α _ a (chamberNeighbor p a.1 (Fin.last (n + 1)), β) : ℝ) *
          ‖(chamberDirac p γ w ρ M u - chamberDirac p γ w ρ M (fun _ ↦ 1)) a
            (chamberNeighbor p a.1 (Fin.last (n + 1)), β)‖
        ≤ ∑ β, Real.exp α * (δ * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖) :=
          sum_le_sum fun β _ ↦ by
            simp only [chamberDirac_sub_apply, ↓reduceIte, norm_neg, norm_mul]
            refine mul_le_mul (hw β) (mul_le_mul (norm_bondPhase_sub_one_le p hu _ _)
              (norm_apply_le_l2_opNorm _ _ _) (norm_nonneg _) hδ) (by positivity)
              (Real.exp_pos _).le
      _ = Real.exp α * δ * (Fintype.card s * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1))‖) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          gcongr
          exact l2_opNorm_bondHopping_le hγ hγγ w ρ _ _
  · intro b _ hb
    refine sum_eq_zero fun β _ ↦ ?_
    rw [chamberDirac_sub_apply]
    simp [Ne.symm hb]
  · simp

end Torus

/-! ### The means and the spin projections -/

section Means

/-- **The change of a block mean with its phases**: if `|φ' - φ| ≤ δ` and the weight is at most
`K` on each block, `‖Π(φ') - Π(φ)‖_w ≤ 2 K δ`. -/
theorem coe_weightedRowNorm_blockMean_sub_le {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] [Fintype s] (β : V → B) (φ φ' : V → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    (hφ : ∀ v, ‖(φ' v : ℂ) - φ v‖ ≤ δ) (ω : V × s → V × s → ℝ≥0) {K : ℝ} (hK : 0 ≤ K)
    (hω : ∀ a b : V × s, β a.1 = β b.1 → (ω a b : ℝ) ≤ K) :
    (weightedRowNorm ω (blockMean (s := s) β φ' - blockMean β φ) : ℝ) ≤ K * (2 * δ) := by
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  set Na := (#({v | β v = β a.1} : Finset V) : ℝ) with hNadef
  have hNa : 0 < Na := by
    rw [hNadef]
    exact_mod_cast card_filter_pos β a.1
  have hentry : ∀ b : V × s, β a.1 = β b.1 ∧ a.2 = b.2 →
      ‖(blockMean (s := s) β φ' - blockMean β φ : Matrix (V × s) (V × s) ℂ) a b‖ ≤
        2 * δ * Na⁻¹ := by
    intro b h
    rw [Matrix.sub_apply, blockMean_apply, blockMean_apply, ite_eq_left h, ite_eq_left h, ← sub_mul,
      norm_mul, norm_inv, Complex.norm_natCast]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have e : starRingEnd ℂ (φ' a.1 : ℂ) * φ' b.1 - starRingEnd ℂ (φ a.1 : ℂ) * φ b.1 =
        starRingEnd ℂ (φ' a.1 : ℂ) * ((φ' b.1 : ℂ) - φ b.1) +
          (starRingEnd ℂ (φ' a.1 : ℂ) - starRingEnd ℂ (φ a.1 : ℂ)) * φ b.1 := by ring
    rw [e]
    calc _ ≤ ‖starRingEnd ℂ (φ' a.1 : ℂ) * ((φ' b.1 : ℂ) - φ b.1)‖ +
          ‖(starRingEnd ℂ (φ' a.1 : ℂ) - starRingEnd ℂ (φ a.1 : ℂ)) * φ b.1‖ := norm_add_le _ _
      _ ≤ δ + δ := by
          rw [norm_mul, norm_mul, ← map_sub, Complex.norm_conj, Complex.norm_conj, Circle.norm_coe,
            Circle.norm_coe, one_mul, mul_one]
          exact add_le_add (hφ _) (hφ _)
      _ = 2 * δ := by ring
  have hzero : ∀ b : V × s, ¬ (β a.1 = β b.1 ∧ a.2 = b.2) →
      (blockMean (s := s) β φ' - blockMean β φ : Matrix (V × s) (V × s) ℂ) a b = 0 := fun b h ↦ by
    rw [Matrix.sub_apply, blockMean_apply, blockMean_apply, ite_eq_right h, ite_eq_right h,
      sub_zero]
  calc ∑ b, (ω a b : ℝ) * ‖(blockMean (s := s) β φ' - blockMean β φ : Matrix (V × s) (V × s) ℂ) a b‖
      ≤ ∑ b ∈ ({b : V × s | β b.1 = β a.1 ∧ b.2 = a.2} : Finset _), K * (2 * δ * Na⁻¹) := by
        rw [← sum_filter_add_sum_filter_not univ (fun b : V × s ↦ β b.1 = β a.1 ∧ b.2 = a.2)]
        have h2 : ∑ b ∈ ({b : V × s | ¬ (β b.1 = β a.1 ∧ b.2 = a.2)} : Finset _),
            (ω a b : ℝ) * ‖(blockMean (s := s) β φ' - blockMean β φ :
              Matrix (V × s) (V × s) ℂ) a b‖ = 0 :=
          sum_eq_zero fun b hb ↦ by
            simp only [mem_filter, mem_univ, true_and] at hb
            rw [hzero b fun h ↦ hb ⟨h.1.symm, h.2.symm⟩, norm_zero, mul_zero]
        rw [h2, add_zero]
        refine sum_le_sum fun b hb ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hb
        exact mul_le_mul (hω a b hb.1.symm) (hentry b ⟨hb.1.symm, hb.2.symm⟩) (norm_nonneg _) hK
    _ = K * (2 * δ) := by
        rw [sum_const, card_filter_fst, nsmul_eq_mul, ← hNadef]
        field_simp

open scoped Matrix.Norms.L2Operator in
/-- **The spin projections have weighted row norm at most `(1 + |s|)/2`** for the weight of a
distance of the photon sites: they act site by site. -/
theorem coe_weightedRowNorm_spinProjection_le {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s]
    [Fintype s] {Γ : Matrix s s ℂ} (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {α : ℝ} (σ : ℂ)
    (hσ : ‖σ‖ ≤ 1) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        ((1 / 2 : ℂ) • (1 + σ • ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ))) : ℝ) ≤
      (1 + Fintype.card s) / 2 := by
  have hΓn : ‖Γ‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self Γ
    rw [hΓ.eq, hΓΓ] at h
    nlinarith [l2_opNorm_one_le (n := s) (𝕜 := ℂ), norm_nonneg Γ]
  refine coe_weightedRowNorm_le (by positivity) fun a ↦ ?_
  rw [Fintype.sum_prod_type, sum_eq_single a.1]
  · calc ∑ β, (expWeight α _ a (a.1, β) : ℝ) * ‖((1 / 2 : ℂ) • (1 + σ • ((1 : Matrix _ _ ℂ) ⊗ₖ Γ)))
          a (a.1, β)‖
        ≤ ∑ β, (1 / 2) * ((if a.2 = β then 1 else 0) + 1) := sum_le_sum fun β _ ↦ by
          rw [coe_expWeight, torusDist_self, mul_zero, Real.exp_zero, one_mul]
          rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
            norm_mul, show a = (a.1, a.2) from rfl, kronecker_apply, one_apply_eq, one_mul]
          refine mul_le_mul (by norm_num) ((norm_add_le _ _).trans (add_le_add ?_ ?_))
            (norm_nonneg _) (by norm_num)
          · rw [Matrix.one_apply]
            by_cases hβ : a.2 = β
            · rw [ite_eq_left hβ]
              split_ifs <;> simp
            · rw [ite_eq_right hβ, ite_eq_right (fun h ↦ hβ (congrArg Prod.snd h))]
              simp
          · rw [norm_mul]
            calc ‖σ‖ * ‖Γ (a.1, a.2).2 β‖ ≤ 1 * 1 := mul_le_mul hσ
                  ((norm_apply_le_l2_opNorm _ _ _).trans hΓn) (norm_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      _ = (1 + Fintype.card s) / 2 := by
          rw [← mul_sum, sum_add_distrib, sum_ite_eq, ite_eq_left (mem_univ _), sum_const,
            card_univ,
            nsmul_eq_mul]
          ring
  · intro b _ hb
    refine sum_eq_zero fun β _ ↦ ?_
    rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      show a = (a.1, a.2) from rfl, kronecker_apply, one_apply_ne (Ne.symm hb), zero_mul,
      one_apply_ne (fun h ↦ hb (congrArg (fun z ↦ z.1) h).symm)]
    simp
  · simp

end Means

/-! ### Proposition 3.2 -/

section SmallField

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 3.2, the first bound, at `k ≥ 1`** (QED3.tex 31a47c5
`prop:small-connection-inverse` l.7164–7173, eq:small-row-bounds; NOT the source statement: the
depths `k ≥ 1` only (the case `k = 0` and its `N_γ^ker` sentence, l.7173, are not stated here),
abstract block data and phases within `ℓ₁ δ` of the zero-field ones in place of FBM1's blocks and
the covariant phases of `B`, `U(1)` link fields within `δ` of one in place of a complex connection
with `e_k ‖B‖_∞ ≤ δ`, `3 L δ ≤ 1`, a carrier constant `C_V` and `C_V δ C ℓ₁ ≤ 1/2` in place of the
printed `C_V = 2e(42 + 6b)` and `2 C_V a' δ ≤ 1`, and the carrier's `ℓ¹`-weighted row norm in
place of `N_γ`; Divergences DEF-W111-SCALE (13)): in the setting of
`exists_weightedRowNorm_blockedChamberDirac_inv_le`, let
the link field `u` be within `δ` of one and the phases `φ₁'`, `φ_L` of the unit and `L`-block
means within `ℓ₁ δ` of the zero-field ones (`φ₁`, `1`). If `C_V δ · C ℓ₁ ≤ 1/2`, the blocked
operator `F'` built from them is invertible and its inverse has weighted row norm at most
`2 C ℓ₁` (FBM1's `N_γ(F_y(B)⁻¹) ≤ 2 a' w_k(y)` in lattice units at mesh `1/ℓ₁`), with `C_V`
depending only on the dimension, the spins, the weights, `ρ`, `L` and `b`; the perturbation
itself has `N(F' - F₀) ≤ C_V δ`. The phases may deviate `ℓ₁` times more than the links since the
penalty coefficients are `O(b/ℓ₁)`: with link deviation `δ_u` and phase deviation `δ_φ` this is
the bound at `δ = δ_u + δ_φ/ℓ₁`, uniform in the scale when `ℓ₁ δ_u` and `δ_φ` are. -/
theorem exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹ : ℝ) ≤
        2 * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c -
          blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c) : ℝ) ≤ CV * δ := by
  obtain ⟨ϑ, hϑ, C, hC, hrow⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le γ w ρ hn hγ
    hγγ hw hρ hw0 L hb hκ (s := s)
  obtain ⟨cb', -, hL2⟩ := exists_isUnit_and_l2_opNorm_inv_le γ w ρ hγ hγγ hw hρ hw0
  set cw := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  set CV := Real.exp ϑ * (Fintype.card s * cw) +
    4 * b * ((1 + Fintype.card s) / 2) * (4 * Real.exp (ϑ * (n + 1) * L)) with hCVdef
  refine ⟨ϑ, hϑ, C, hC, CV, by positivity, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ
    hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  have hℓ₁1 : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hF'def
  obtain ⟨-, hU₀, -⟩ := hL2 N p hp β (L * ℓ₁) hβ Γ hΓ hΓΓ (blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁)
    (isHermitian_blockMean _ _) (blockMean_mul_self _ _) hL₁ (kronecker_one_mul_blockMean _ _ Γ)
    c (b / ℓ₁) (κ / ℓ₁) (by positivity) (by positivity) hdisk hfine hcoarse m hm0
  have hrow₀ : (weightedRowNorm ω (Ring.inverse F₀) : ℝ) ≤ C * ℓ₁ := by
    rw [← nonsing_inv_eq_ringInverse]
    exact hrow N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
  -- the perturbation
  set S : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ := 1 ⊗ₖ Γ with hSdef
  set P₁ := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁ with hP₁def
  set P₁' := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) φ₁' with hP₁'def
  set PL := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 with hPLdef
  set PL' := blockMean (s := s)
    (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL with hPL'def
  set V := F' - F₀ with hVdef
  have hdecomp : V = (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u -
      chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)) +
      ∑ a, c a • (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a) := by
    simp only [hVdef, hF'def, hF₀def, blockedChamberDirac, smul_sub, sum_sub_distrib]
    abel
  set K := Real.exp (ϑ * (n + 1) * L) with hKdef
  have hK0 : 0 ≤ K := (Real.exp_pos _).le
  have hK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K := by
    intro a a' h
    obtain ⟨k₀, -, hk⟩ := hβ a.1.1
    have h1 : a.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp
    have h2 : a'.1.1 ∈ photonCube p k₀ (L * ℓ₁) := by rw [← hk]; simp [h]
    have hd := torusDist_le_of_mem_photonCube hp h1 h2
    rw [hωdef, coe_expWeight, hKdef, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 a'.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * (n + 1) * L := by
          push_cast
          field_simp
  have hδ' : 0 ≤ (ℓ₁ : ℝ) * δ := by positivity
  have hδP₁ : (weightedRowNorm ω (P₁' - P₁) : ℝ) ≤ K * (2 * (ℓ₁ * δ)) :=
    coe_weightedRowNorm_blockMean_sub_le _ φ₁ φ₁' hδ' hφ₁ ω hK0 fun a a' h ↦
      hK a a' (hnest _ _ h)
  have hδPL : (weightedRowNorm ω (PL' - PL) : ℝ) ≤ K * (2 * (ℓ₁ * δ)) :=
    coe_weightedRowNorm_blockMean_sub_le _ 1 φL hδ' (fun v ↦ by simpa using hφL v) ω hK0
      fun a a' h ↦ hK a a' h
  have hpiece : ∀ a : Bool × Bool,
      (weightedRowNorm ω (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a) : ℝ) ≤
        (1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ)) := by
    intro a
    have e : penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a =
        ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          ((if a.2 then PL' else P₁' - PL') - (if a.2 then PL else P₁ - PL)) := by
      simp only [penaltyPiece, Matrix.mul_sub]
    rw [e]
    have hY : (weightedRowNorm ω ((if a.2 then PL' else P₁' - PL') -
        (if a.2 then PL else P₁ - PL)) : ℝ) ≤ 4 * K * (ℓ₁ * δ) := by
      split_ifs
      · exact hδPL.trans (by nlinarith [hK0, hδ'])
      · have e2 : P₁' - PL' - (P₁ - PL) = (P₁' - P₁) - (PL' - PL) := by abel
        rw [e2]
        calc (weightedRowNorm ω ((P₁' - P₁) - (PL' - PL)) : ℝ) ≤
              weightedRowNorm ω (P₁' - P₁) + weightedRowNorm ω (PL' - PL) := by
              exact_mod_cast weightedRowNorm_sub_le
          _ ≤ K * (2 * (ℓ₁ * δ)) + K * (2 * (ℓ₁ * δ)) := add_le_add hδP₁ hδPL
          _ = 4 * K * (ℓ₁ * δ) := by ring
    have hσ : ‖(if a.1 then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> simp
    calc (weightedRowNorm ω (((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          ((if a.2 then PL' else P₁' - PL') - (if a.2 then PL else P₁ - PL))) : ℝ)
        ≤ weightedRowNorm ω ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
          weightedRowNorm ω ((if a.2 then PL' else P₁' - PL') -
            (if a.2 then PL else P₁ - PL)) := by
          exact_mod_cast weightedRowNorm_mul_le hωm _ _
      _ ≤ (1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ)) :=
          mul_le_mul (coe_weightedRowNorm_spinProjection_le hΓ hΓΓ _ hσ) hY
            (NNReal.coe_nonneg _) (by positivity)
  have hc : ∀ a, ‖c a‖ ≤ b / ℓ₁ := fun a ↦ by
    have h := hdisk a
    have hb' : 0 ≤ b / ℓ₁ := by positivity
    have h' : ‖c a‖ ^ 2 ≤ b / ℓ₁ * ‖c a‖ :=
      h.trans (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hb')
    have h'' : ‖c a‖ ≤ b / ℓ₁ := by
      by_cases h0 : ‖c a‖ = 0
      · rw [h0]
        exact hb'
      · exact le_of_mul_le_mul_right (by rwa [sq] at h')
          (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
    exact h''
  have hV : (weightedRowNorm ω V : ℝ) ≤ CV * δ := by
    rw [hdecomp]
    have hhop := weightedRowNorm_chamberDirac_sub_le hp hγ hγγ w ρ (m + ρ / 2 * ∑ i, w i) hϑℓ
      (s := s) hu
    have hsum := coe_weightedRowNorm_sum_smul_le ω c
      (fun a ↦ penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a)
    calc (weightedRowNorm ω ((chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u -
          chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)) +
          ∑ a, c a • (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a)) : ℝ)
        ≤ weightedRowNorm ω (chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) u -
            chamberDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)) +
          weightedRowNorm ω (∑ a, c a • (penaltyPiece S P₁' PL' a - penaltyPiece S P₁ PL a)) := by
          exact_mod_cast weightedRowNorm_add_le
      _ ≤ Real.exp (ϑ / ℓ₁) * δ * (Fintype.card s * cw) +
          ∑ a : Bool × Bool, b / ℓ₁ * ((1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ))) := by
          refine add_le_add hhop (hsum.trans (sum_le_sum fun a _ ↦ ?_))
          exact mul_le_mul (hc a) (hpiece a) (NNReal.coe_nonneg _) (by positivity)
      _ ≤ Real.exp ϑ * δ * (Fintype.card s * cw) +
          ∑ a : Bool × Bool, b / ℓ₁ * ((1 + Fintype.card s) / 2 * (4 * K * (ℓ₁ * δ))) := by
          gcongr
          exact div_le_self hϑ.le hℓ₁1
      _ = CV * δ := by
          have hℓ₁0 : (ℓ₁ : ℝ) ≠ 0 := by positivity
          rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, hCVdef, hKdef]
          simp only [nsmul_eq_mul]
          push_cast
          field_simp
  -- the Neumann series
  have hF'eq : F' = F₀ + V := by rw [hVdef]; abel
  have hC' : 0 ≤ C * ℓ₁ := by positivity
  have hη : 0 ≤ CV * δ := by positivity
  obtain ⟨hU', hN'⟩ := isUnit_add_and_weightedRowNorm_ringInverse_add_le hω0 hωm hU₀
    (C := (C * ℓ₁).toNNReal) (η := (CV * δ).toNNReal)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hC']; exact hrow₀)
    (by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hη]; exact hV)
    (by
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ hC',
        Real.coe_toNNReal _ hη]
      push_cast
      linarith)
  rw [← hF'eq] at hU' hN'
  refine ⟨hU', ?_, hV⟩
  rw [nonsing_inv_eq_ringInverse]
  calc (weightedRowNorm ω (Ring.inverse F') : ℝ) ≤ ((2 * (C * ℓ₁).toNNReal : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 hN'
    _ = 2 * (C * ℓ₁) := by
        rw [NNReal.coe_mul, Real.coe_toNNReal _ hC']
        norm_num

end SmallField

end AffineSignedPerm
