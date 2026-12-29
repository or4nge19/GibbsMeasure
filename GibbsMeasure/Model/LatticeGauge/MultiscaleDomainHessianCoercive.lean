/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionOn
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletNonpositive
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormDirichletPointwise
public import GibbsMeasure.Model.LatticeGauge.RestrictedCurlForm
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal

/-!
# The `1`-form operator of a domain with the curl of its own plaquettes

The action of a domain `S` is the sum over the plaquettes `p ⊂ S` (T. Bałaban, CMP 102 (1985),
277, (5)); read with the Hessian of that action, the operator `Δ_a↾S` of CMP 99 (1985), 389,
(3.26)–(3.27), carries the curl of those plaquettes only. On the bonds of level `0` the averages
hold the mass `a`, which absorbs the curl of the plaquettes crossing `∂S`.

* `sum_norm_covariantCurlMatrix_mulVec_sq_le_add_of_ne`: the curl `C` exceeds the curl `C_P` of
  the squares of `P` by at most `16 d` times the norm on the coordinates where they differ;
* `mul_sum_ite_norm_sq_le_sum_levelBondWeight_mul_norm_mulVec_sq`: the averaging energy holds the
  mass `a` on the bonds of level `0`;
* `sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_half_curlOn_sub`: a lower bound of `T_S`
  passes to `T_S` with the curl on `P`, at the factor `1 + 8 d / a`;
* `isLevelBond_zero_of_covariantCurlMatrixOn_ne`: for the plaquettes of `S`, with `Sᶜ` more than
  `3` from `Ω 1`, the curl of the crossing squares reads only bonds of level `0`;
* `norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq`: the form bound of
  `Δ'_P = H_P - ½ C_Pᴴ C_P` from the plaquettes of `P` only;
* `sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le` (reduction to the lower bound of `T_S`)
  and `exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on` (small
  plaquettes on the whole torus): `(H_P + D R Dᴴ + Qᴴ W Q)↾S` is bounded below in the scale norm.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- **The curl outside a set of plaquettes, on the coordinates it reads**: if every entry at which
the curl `C_P` on the squares of `P` differs from the covariant curl `C` sits at a coordinate of
`Z` or where `A` vanishes, then `∑ ‖C A‖² ≤ ∑ ‖C_P A‖² + 16 d ∑_{b ∈ Z} ‖A b‖²`. -/
theorem sum_norm_covariantCurlMatrix_mulVec_sq_le_add_of_ne
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι)) (Z : ((ι → ZMod n) × ι) × κ → Prop)
    [DecidablePred Z] (A : ((ι → ZMod n) × ι) × κ → ℂ)
    (hZ : ∀ r b, covariantCurlMatrixOn (Pi.single · 1) P U r b ≠
      covariantCurlMatrix (Pi.single · 1) U r b → Z b ∨ A b = 0) :
    ∑ r, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) r‖ ^ 2 ≤
      ∑ r, ‖(covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) r‖ ^ 2 +
        16 * Fintype.card ι * ∑ b, if Z b then ‖A b‖ ^ 2 else 0 := by
  obtain ⟨w, hw⟩ : ∃ w : ((ι → ZMod n) × (ι × ι)) × κ → ℂ, ∀ r, w r =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) r.1.1 r.1.2.1 r.1.2.2 :=
    ⟨_, fun _ ↦ rfl⟩
  have hw01 : ∀ r, w r = 0 ∨ w r = 1 := fun r ↦ by
    rw [hw, symmPlaquette]
    split_ifs <;> simp
  have hon : ∀ r b, covariantCurlMatrixOn (Pi.single · 1) P U r b =
      w r * covariantCurlMatrix (Pi.single · 1) U r b := fun r b ↦ by
    rw [hw]
    rfl
  obtain ⟨AZ, hAZ⟩ : ∃ AZ : ((ι → ZMod n) × ι) × κ → ℂ, ∀ b, AZ b = if Z b then A b else 0 :=
    ⟨_, fun _ ↦ rfl⟩
  have hrow : ∀ r, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) r‖ ^ 2 ≤
      ‖(covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) r‖ ^ 2 +
        ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ AZ) r‖ ^ 2 := fun r ↦ by
    rcases hw01 r with h | h
    · have e : (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) r =
          (covariantCurlMatrix (Pi.single · 1) U *ᵥ AZ) r := by
        simp only [mulVec, dotProduct]
        refine sum_congr rfl fun b _ ↦ ?_
        by_cases hb : covariantCurlMatrix (Pi.single · 1) U r b = 0
        · rw [hb, zero_mul, zero_mul]
        · have hne : covariantCurlMatrixOn (Pi.single · 1) P U r b ≠
              covariantCurlMatrix (Pi.single · 1) U r b := by
            rw [hon, h, zero_mul]
            exact Ne.symm hb
          rcases hZ r b hne with hz | hz
          · simp [hAZ, hz]
          · simp [hAZ, hz]
      rw [e]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · have e : (covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) r =
          (covariantCurlMatrix (Pi.single · 1) U *ᵥ A) r := by
        simp only [mulVec, dotProduct, hon, h, one_mul]
      rw [e]
      exact le_add_of_nonneg_right (sq_nonneg _)
  have hZs : ∑ b, ‖AZ b‖ ^ 2 = ∑ b, if Z b then ‖A b‖ ^ 2 else 0 :=
    sum_congr rfl fun b _ ↦ by
      rw [hAZ]
      split_ifs <;> simp
  calc ∑ r, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) r‖ ^ 2
      ≤ ∑ r, (‖(covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) r‖ ^ 2 +
          ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ AZ) r‖ ^ 2) :=
        sum_le_sum fun r _ ↦ hrow r
    _ = ∑ r, ‖(covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) r‖ ^ 2 +
          ∑ r, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ AZ) r‖ ^ 2 := sum_add_distrib
    _ ≤ _ := add_le_add le_rfl
        ((sum_norm_covariantCurlMatrix_mulVec_sq_le_sixteen_mul U AZ).trans_eq (by rw [hZs]))

omit [DecidableEq κ] in
/-- **The averaging energy holds the mass `a` on the bonds of level `0`**: if the rows of level `0`
of `Q` read their own coordinate and `a ≥ 0`, then `a ∑_{b of level 0} ‖w b‖² ≤ ∑ W ‖Q w‖²`. -/
theorem mul_sum_ite_norm_sq_le_sum_levelBondWeight_mul_norm_mulVec_sq
    {S : Finset (ι → ZMod n)} {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a)
    (w : ((ι → ZMod n) × ι) × κ → ℂ)
    (hQ : ∀ r : LevelBond S L k Ω × κ, (r.1.1.1.1 : ℕ) = 0 →
      (Q *ᵥ w) r = w ((r.1.1.1.2, r.1.1.2), r.2)) :
    a * ∑ b, (if IsLevelBond S L k Ω 0 b.1.1 b.1.2 then ‖w b‖ ^ 2 else 0) ≤
      ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ w) r‖ ^ 2 := by
  have hW : ∀ r : LevelBond S L k Ω × κ,
      0 ≤ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ w) r‖ ^ 2 := fun r ↦
    mul_nonneg (by unfold levelBondWeight; exact div_nonneg ha (by positivity)) (sq_nonneg _)
  let g : {b : ((ι → ZMod n) × ι) × κ // IsLevelBond S L k Ω 0 b.1.1 b.1.2} ↪
      LevelBond S L k Ω × κ :=
    ⟨fun s ↦ (⟨((0, s.1.1.1), s.1.1.2), s.2⟩, s.1.2), fun s s' h ↦
      Subtype.ext (Prod.ext (Prod.ext (congrArg (fun r : LevelBond S L k Ω × κ ↦ r.1.1.1.2) h)
        (congrArg (fun r : LevelBond S L k Ω × κ ↦ r.1.1.2) h))
        (congrArg (fun r : LevelBond S L k Ω × κ ↦ r.2) h))⟩
  have hsum : ∑ b, (if IsLevelBond S L k Ω 0 b.1.1 b.1.2 then ‖w b‖ ^ 2 else 0) =
      ∑ s : {b : ((ι → ZMod n) × ι) × κ // IsLevelBond S L k Ω 0 b.1.1 b.1.2}, ‖w s.1‖ ^ 2 := by
    rw [← sum_filter]
    exact sum_subtype _ (fun b ↦ by simp) _
  rw [hsum, mul_sum]
  calc ∑ s : {b : ((ι → ZMod n) × ι) × κ // IsLevelBond S L k Ω 0 b.1.1 b.1.2},
        a * ‖w s.1‖ ^ 2 =
      ∑ s : {b : ((ι → ZMod n) × ι) × κ // IsLevelBond S L k Ω 0 b.1.1 b.1.2},
        levelBondWeight (Fintype.card ι) L (g s).1.1.1.1 a * ‖(Q *ᵥ w) (g s)‖ ^ 2 :=
        sum_congr rfl fun s _ ↦ by
          rw [hQ (g s) rfl]
          change a * ‖w s.1‖ ^ 2 = levelBondWeight (Fintype.card ι) L 0 a * ‖w s.1‖ ^ 2
          simp [levelBondWeight]
    _ = ∑ r ∈ univ.map g, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ w) r‖ ^ 2 := (sum_map univ g fun r : LevelBond S L k Ω × κ ↦
          levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ w) r‖ ^ 2).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun r _ _ ↦ hW r
/-- **A lower bound of `T_S` passes to `T_S` with the curl on the squares of `P`**: if the rows of
level `0` of `Q` read their own coordinate, `a > 0`, every entry at which `C_P` differs from `C`
on a link of `S` sits on a bond of level `0` of `S`, and `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T_S v⟩`, then
`∑ ℓ⁻² ‖v‖² ≤ K₃ (1 + 8 d / a) Re ⟨v, (T_S + (½ C_Pᴴ C_P - ½ Cᴴ C)↾S) v⟩`: the curl of the
squares outside `P` is at most `16 d` times the norm on those bonds, which the averages hold at
the mass `a`. -/
theorem sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_half_curlOn_sub
    (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a : ℝ} (ha : 0 < a)
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (r : LevelBond S L k Ω × κ),
      (r.1.1.1.1 : ℕ) = 0 → (Q *ᵥ w) r = w ((r.1.1.1.2, r.1.1.2), r.2))
    (hP : ∀ r (b : BondOn S κ), covariantCurlMatrixOn (Pi.single · 1) P U r b.1 ≠
      covariantCurlMatrix (Pi.single · 1) U r b.1 → IsLevelBond S L k Ω 0 b.1.1.1 b.1.1.2)
    (ℓ : (ι → ZMod n) → ℝ) {K₃ : ℝ} (hK₃ : 0 ≤ K₃) (v : BondOn S κ → ℂ)
    (h3 : ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ v))) :
    ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      K₃ * (1 + 8 * Fintype.card ι / a) * RCLike.re (star v ⬝ᵥ
        ((multiscaleOneFormOperator S L k Ω U Q' Q a +
          (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P U)ᴴ *
              covariantCurlMatrixOn (Pi.single · 1) P U) -
            ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val) *ᵥ
          v)) := by
  obtain ⟨A, hA⟩ : ∃ A : ((ι → ZMod n) × ι) × κ → ℂ,
      A = Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) v 0 :=
    ⟨_, rfl⟩
  have hC : ∀ M : Matrix (((ι → ZMod n) × (ι × ι)) × κ) (((ι → ZMod n) × ι) × κ) ℂ,
      RCLike.re (star A ⬝ᵥ ((((1 / 2 : ℝ) : ℂ) • (Mᴴ * M)) *ᵥ A)) =
        1 / 2 * ∑ p, ‖(M *ᵥ A) p‖ ^ 2 := fun M ↦ by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
      re_star_dotProduct_self]
  have h0 : (0 : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ).submatrix
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
      (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) = 0 := rfl
  have h1 := re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec S L k Ω U Q' Q a
    (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
      covariantCurlMatrix (Pi.single · 1) U)) v
  rw [sub_self, h0, add_zero, ← hA, hC] at h1
  have h2 := re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec S L k Ω U Q' Q a
    (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P U)ᴴ *
      covariantCurlMatrixOn (Pi.single · 1) P U)) v
  rw [← hA, hC] at h2
  have hcross := sum_norm_covariantCurlMatrix_mulVec_sq_le_add_of_ne U P
    (fun b ↦ IsLevelBond S L k Ω 0 b.1.1 b.1.2) A fun r b hne ↦ by
      by_cases hb : ∃ i : BondOn S κ, i.1 = b
      · obtain ⟨i, rfl⟩ := hb
        exact Or.inl (hP r i hne)
      · right
        rw [hA, Function.extend_apply' _ _ _ hb, Pi.zero_apply]
  have hmass := mul_sum_ite_norm_sq_le_sum_levelBondWeight_mul_norm_mulVec_sq Q ha.le A
    (hQ A)
  set g := ∑ x, ‖(multiscaleLandauProjection S L k Ω U Q' a *ᵥ
    (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ A)) x‖ ^ 2 with hg
  set q := ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a * ‖(Q *ᵥ A) r‖ ^ 2 with hq
  set c := ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 with hc
  set cP := ∑ p, ‖(covariantCurlMatrixOn (Pi.single · 1) P U *ᵥ A) p‖ ^ 2 with hcP
  set z := ∑ b : ((ι → ZMod n) × ι) × κ,
    (if IsLevelBond S L k Ω 0 b.1.1 b.1.2 then ‖A b‖ ^ 2 else 0) with hz
  have hg0 : 0 ≤ g := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcP0 : 0 ≤ cP := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hzq : z ≤ q / a := (le_div_iff₀ ha).2 (by rw [mul_comm]; exact hmass)
  have ht : 0 ≤ 8 * (Fintype.card ι : ℝ) / a * (g + 1 / 2 * cP) :=
    mul_nonneg (div_nonneg (by positivity) ha.le) (add_nonneg hg0 (mul_nonneg (by norm_num) hcP0))
  have he : 8 * (Fintype.card ι : ℝ) * (q / a) = 8 * (Fintype.card ι : ℝ) / a * q := by ring
  have hz8 : 8 * (Fintype.card ι : ℝ) * z ≤ 8 * (Fintype.card ι : ℝ) * (q / a) :=
    mul_le_mul_of_nonneg_left hzq (by positivity)
  have key : RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ v)) ≤
      (1 + 8 * Fintype.card ι / a) * RCLike.re (star v ⬝ᵥ
        ((multiscaleOneFormOperator S L k Ω U Q' Q a +
          (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P U)ᴴ *
              covariantCurlMatrixOn (Pi.single · 1) P U) -
            ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
              covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val) *ᵥ
          v)) := by
    rw [h1, h2]
    linarith [hcross, hz8, he, ht]
  calc ∑ i, (ℓ i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2
      ≤ K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ v)) := h3
    _ ≤ _ := (mul_le_mul_of_nonneg_left key hK₃).trans_eq (mul_assoc _ _ _).symm

omit [DecidableEq κ] in
/-- A site within one step of `x`: `x`, `x + e_μ` or `x + e_ν`. -/
theorem torusDist_le_one_of_eq_or {x y : ι → ZMod n} {μ ν : ι}
    (h : y = x ∨ y = x + Pi.single μ 1 ∨ y = x + Pi.single ν 1) : torusDist x y ≤ 1 := by
  rcases h with rfl | rfl | rfl
  · rw [torusDist_self]
    exact zero_le_one
  · exact torusDist_add_single_le x μ
  · exact torusDist_add_single_le x ν

/-- **The curl of the squares crossing `∂S` reads only bonds of level `0`**: if `Sᶜ` is more than
`3` from `Ω 1` in the `ℓ¹` distance of the torus, then at every entry where the curl on the
plaquettes of `S` (the squares whose four links are links of `S`) differs from the covariant curl,
the link of a `1`-form coordinate of `S` is a bond of level `0` of `S`: the entry lies on a square
with a link outside `S`, and its two end points are within `3` of that link. -/
theorem isLevelBond_zero_of_covariantCurlMatrixOn_ne {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j) {S : Finset (ι → ZMod n)}
    (hS : ∀ x ∉ S, ∀ y ∈ Ω 1, 3 < torusDist x y)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (r : ((ι → ZMod n) × (ι × ι)) × κ) (i : BondOn S κ)
    (h : covariantCurlMatrixOn (Pi.single · 1)
        (univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
          ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
            l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U r i.1 ≠
      covariantCurlMatrix (Pi.single · 1) U r i.1) :
    IsLevelBond S L k Ω 0 i.1.1.1 i.1.1.2 := by
  obtain ⟨P, hP⟩ : ∃ P : Finset (LatticePlaquette (ι → ZMod n) ι), P = univ.filter fun p ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S := ⟨_, rfl⟩
  rw [← hP] at h
  obtain ⟨⟨x, μ, ν⟩, c⟩ := r
  have hon : covariantCurlMatrixOn (Pi.single · 1) P U ((x, (μ, ν)), c) i.1 =
      symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν *
        covariantCurlMatrix (Pi.single · 1) U ((x, (μ, ν)), c) i.1 := rfl
  have hne0 : covariantCurlMatrix (Pi.single · 1) U ((x, (μ, ν)), c) i.1 ≠ 0 := fun h0 ↦
    h (by rw [hon, h0, mul_zero])
  have hw : symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν ≠ 1 := fun h1 ↦
    h (by rw [hon, h1, one_mul])
  -- a link of the square at `x` in the plane `μ, ν` is not a link of `S`
  have hout : ∃ z, z ∉ S ∧ torusDist x z ≤ 1 := by
    have hq : ∀ q : LatticePlaquette (ι → ZMod n) ι, q.site = x → q ∉ P →
        ∃ z, z ∉ S ∧ torusDist x z ≤ 1 := fun q hqx hqP ↦ by
      rw [hP, mem_filter] at hqP
      simp only [mem_univ, true_and, not_forall, not_or] at hqP
      obtain ⟨l, hl, hl1, -⟩ := hqP
      refine ⟨l.site, hl1, torusDist_le_one_of_eq_or (μ := q.dir1) (ν := q.dir2) ?_⟩
      rw [← hqx]
      exact site_eq_or_of_mem_pathLinks_squareWord _ q hl
    rcases lt_trichotomy μ ν with hlt | rfl | hgt
    · refine hq ⟨x, μ, ν, hlt⟩ rfl fun hm ↦ hw ?_
      simp only [symmPlaquette, hlt, ↓reduceDIte, hm, ↓reduceIte]
    · exact absurd (by simp [covariantCurlMatrix]) hne0
    · refine hq ⟨x, ν, μ, hgt⟩ rfl fun hm ↦ hw ?_
      simp only [symmPlaquette, not_lt.2 hgt.le, hgt, ↓reduceDIte, hm, ↓reduceIte]
  obtain ⟨z, hzS, hzx⟩ := hout
  have hy : torusDist x i.1.1.1 ≤ 1 :=
    torusDist_le_one_of_eq_or (eq_or_of_covariantCurlMatrix_apply_ne_zero _ U hne0)
  have hfar : ∀ e : ι → ZMod n, torusDist x e ≤ 2 → layer k Ω e = 0 := fun e he ↦ by
    by_contra h0
    have heΩ : e ∈ Ω 1 := mem_of_le_layer hΩ le_rfl (Nat.one_le_iff_ne_zero.2 h0)
    have h3 := hS z hzS e heΩ
    have hd : torusDist z e ≤ 3 := by
      rw [torusDist_comm] at hzx
      linarith [torusDist_triangle z x e]
    exact absurd hd (not_le.2 h3)
  refine isLevelBond_zero_of_layer_eq_zero i (hfar _ (hy.trans one_le_two)) (hfar _ ?_)
  linarith [torusDist_triangle x i.1.1.1 (i.1.1.1 + Pi.single i.1.1.2 1),
    torusDist_add_single_le i.1.1.1 i.1.1.2]

section Defect

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

omit [NeZero n] in
/-- The symmetric extension of the indicator of `P` in `ℂ` is the real one. -/
theorem symmPlaquette_indicator_complex (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (x : ι → ZMod n) (μ ν : ι) :
    symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) x μ ν =
      ((symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν : ℝ) : ℂ) := by
  unfold symmPlaquette
  split_ifs <;> (try dsimp only) <;> (try split_ifs) <;> simp

/-- **The curl form on the squares of `P` at `Ad W`**: for `b` orthonormal for the real part of
`τ`, on the coordinates `v` of a field `Y`, `v* (½ C_Pᴴ C_P) v = ∑_{p ∈ P} re τ (T_p(Y)²)`, `T_p`
the square curl of `p`. -/
theorem star_dotProduct_half_curlOn_mulVec_eq_sum_trace
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
        covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))) *ᵥ
          fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((∑ p ∈ P, (τ (covariantSquareCurl (Pi.single · 1) W
        (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re : ℝ) : ℂ) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨G, hG⟩ : ∃ G : (ι → ZMod n) → ι → ι → ℝ, ∀ x μ ν, G x μ ν = ∑ α, b.repr
      (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) - Y ⟨x, ν⟩ -
        (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) -
          Y ⟨x, μ⟩)) α ^ 2 := ⟨_, fun _ _ _ ↦ rfl⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : (ι → ZMod n) → ι → ι → ℝ, ∀ x μ ν,
      χ x μ ν = symmPlaquette (fun p ↦ if p ∈ P then (1 : ℝ) else 0) x μ ν :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hGs (x : ι → ZMod n) (μ ν : ι) : G x μ ν = G x ν μ := by
    rw [hG, hG]
    refine sum_congr rfl fun α _ ↦ ?_
    rw [← neg_sq, ← Pi.neg_apply (b.repr _), ← Finsupp.coe_neg, ← map_neg]
    congr 3
    abel
  have hχs (x : ι → ZMod n) (μ ν : ι) : χ x μ ν = χ x ν μ := by
    rw [hχ, hχ, symmPlaquette_swap]
  have hχd (x : ι → ZMod n) (μ : ι) : χ x μ μ = 0 := by
    rw [hχ]
    simp [symmPlaquette]
  have hχ01 (x : ι → ZMod n) (μ ν : ι) : χ x μ ν * χ x μ ν = χ x μ ν := by
    rw [hχ]
    unfold symmPlaquette
    split_ifs <;> simp
  have hrow (x : ι → ZMod n) (μ ν : ι) (α : κ) :
      ‖(covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) *ᵥ
          fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ((x, (μ, ν)), α)‖ ^ 2 =
        χ x μ ν * b.repr
          (selfAdjoint.unitaryConjLinear (W ⟨x, μ⟩) (Y ⟨x + Pi.single μ 1, ν⟩) - Y ⟨x, ν⟩ -
            (selfAdjoint.unitaryConjLinear (W ⟨x, ν⟩) (Y ⟨x + Pi.single ν 1, μ⟩) -
              Y ⟨x, μ⟩)) α ^ 2 := by
    have e : (covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ((x, (μ, ν)), α) =
        ((χ x μ ν : ℝ) : ℂ) * (covariantCurlMatrix (Pi.single · 1) (𝒰 W) *ᵥ
          fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ((x, (μ, ν)), α) := by
      simp only [mulVec, dotProduct, covariantCurlMatrixOn, of_apply, mul_sum, mul_assoc,
        symmPlaquette_indicator_complex, hχ]
    rw [e, LatticeGauge.covariantCurlMatrix_adjointColour_mulVec b hτ hb W Y x μ ν α,
      ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, sq (χ x μ ν),
      hχ01]
  have hsq : ∑ q, ‖(covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) *ᵥ
      fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) q‖ ^ 2 =
      2 * ∑ p ∈ P, (τ (covariantSquareCurl (Pi.single · 1) W
        (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re := by
    have h1 : ∑ q, ‖(covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) q‖ ^ 2 =
        ∑ x, ∑ μ, ∑ ν, χ x μ ν * G x μ ν := by
      simp only [Fintype.sum_prod_type, hrow, hG, mul_sum]
    have h2 : ∑ x, ∑ μ, ∑ ν, χ x μ ν * G x μ ν =
        2 * ∑ p : LatticePlaquette (ι → ZMod n) ι,
          χ p.site p.dir1 p.dir2 * G p.site p.dir1 p.dir2 := by
      calc ∑ x, ∑ μ, ∑ ν, χ x μ ν * G x μ ν
          = ∑ x, 2 * ∑ q : {q : ι × ι // q.1 < q.2},
              χ x q.1.1 q.1.2 * G x q.1.1 q.1.2 :=
            sum_congr rfl fun x _ ↦ Abelian.sum_sum_eq_two_mul_sum_lt
              (fun μ ν ↦ χ x μ ν * G x μ ν) (fun μ ν ↦ by rw [hχs, hGs])
              (fun μ ↦ by rw [hχd, zero_mul])
        _ = 2 * ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x,
              χ x q.1.1 q.1.2 * G x q.1.1 q.1.2 := by
            rw [← mul_sum, sum_comm]
        _ = _ := by
            rw [Abelian.sum_latticePlaquette_eq (fun p : LatticePlaquette (ι → ZMod n) ι ↦
              χ p.site p.dir1 p.dir2 * G p.site p.dir1 p.dir2)]
    have h3 (p : LatticePlaquette (ι → ZMod n) ι) :
        χ p.site p.dir1 p.dir2 * G p.site p.dir1 p.dir2 =
          if p ∈ P then (τ (covariantSquareCurl (Pi.single · 1) W
            (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re else 0 := by
      rw [hχ, hG, sum_repr_curl_sq_eq_re_trace_covariantSquareCurl b τ hb W Y p.site p.dir1 p.dir2]
      simp only [symmPlaquette, p.dir1_lt_dir2, ↓reduceDIte]
      split_ifs <;> simp
    rw [h1, h2]
    simp only [h3]
    rw [sum_ite_mem, univ_inter]
  have hn (z : ((ι → ZMod n) × (ι × ι)) × κ → ℂ) :
      star z ⬝ᵥ z = ((∑ q, ‖z q‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sum, Complex.ofReal_pow]
  rw [smul_mulVec, dotProduct_smul, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, hn, hsq,
    smul_eq_mul]
  push_cast
  ring
/-- **The form of `Δ'_P` on the coordinates of a field**: for `b` orthonormal for the real part of
`τ`, `v* Δ'_P v = Δ_P(Y) - ∑_{p ∈ P} re τ (T_p(Y)²)`, `Δ_P(Y)` the Hessian of the action of the
plaquettes of `P` along `Y` and `T_p` the square curl. -/
theorem star_dotProduct_hessianCurlDefectOn_mulVec (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefectOn b τ htr hb W P *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
      ((backgroundHessian (Pi.single · 1) W τᵣ P Y -
        ∑ p ∈ P, (τ (covariantSquareCurl (Pi.single · 1) W
          (fun l ↦ (Y l : A)) p.site p.dir1 p.dir2 ^ 2)).re : ℝ) : ℂ) := by
  rw [hessianCurlDefectOn, sub_mulVec, dotProduct_sub, star_dotProduct_torusHessianMatrixOn_mulVec,
    star_dotProduct_half_curlOn_mulVec_eq_sum_trace b τ htr hb W P Y, Complex.ofReal_sub]

/-- **`Δ'_P` against the plaquette defects of `P` in the scale norm**: for nested domains with
separation `ϱ ≥ 4 L` and `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` for the plaquettes `p ∈ P` only, on the
coordinates `v` of a field `Y`, `|v* Δ'_P v| ≤ 8 (d - 1) L² κ₁ ∑_l ℓ(l)⁻² ∑_c v(l, c)²`: each
plaquette of `P` costs `‖W(∂p) - 1‖` times the square of the trace mass of its boundary
(`abs_backgroundHessian_sub_sum_covariantSquareCurl_le` over `P`). -/
theorem norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_of_plaquette (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) :
    ‖star (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
      (hessianCurlDefectOn b τ htr hb W P *ᵥ
        fun r ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ))‖ ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ l : LatticeLink (ι → ZMod n) ι,
          (∑ c, b.repr (Y l) c ^ 2) / layerScale L k Ω l.site ^ 2 := by
  rw [star_dotProduct_hessianCurlDefectOn_mulVec, Complex.norm_real, Real.norm_eq_abs]
  have ht (l : LatticeLink (ι → ZMod n) ι) :
      (τ ((Y l : A) ^ 2)).re = ∑ c, b.repr (Y l) c ^ 2 := by
    simp only [sq]
    exact selfAdjoint.trace_mul_eq_sum_repr_mul hb (Y l) (Y l)
  simpa only [ht] using abs_backgroundHessian_sub_sum_covariantSquareCurl_le_of_plaquette
    L k Ω τ htr W P hκ₁ hL hΩ hsep hϱ hW Y

/-- The Hessian matrix of the action of `P` is Hermitian. -/
theorem isHermitian_torusHessianMatrixOn (P : Finset (LatticePlaquette (ι → ZMod n) ι)) :
    (torusHessianMatrixOn b τᵣ P W).IsHermitian := by
  exact isHermitian_torusHessianMatrixOfFamily b τᵣ P W

/-- **`Δ'_P` has real entries.** -/
theorem im_hessianCurlDefectOn_apply (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (i j : ((ι → ZMod n) × ι) × κ) : (hessianCurlDefectOn b τ htr hb W P i j).im = 0 := by
  have hC := im_covariantCurlMatrix_adjointColour_apply b (τ := τᵣ)
    (fun x y ↦ congrArg Complex.re (htr x y)) hb W
  have hH (i j : ((ι → ZMod n) × ι) × κ) : (torusHessianMatrixOn b τᵣ P W i j).im = 0 := by
    rw [torusHessianMatrixOn, torusHessianMatrixOfFamily_apply]
    exact Complex.ofReal_im _
  have hCP (r : ((ι → ZMod n) × (ι × ι)) × κ) (j : ((ι → ZMod n) × ι) × κ) :
      (covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) r j).im = 0 := by
    change (symmPlaquette (fun p ↦ if p ∈ P then (1 : ℂ) else 0) r.1.1 r.1.2.1 r.1.2.2 *
      covariantCurlMatrix (Pi.single · 1) (𝒰 W) r j).im = 0
    rw [symmPlaquette_indicator_complex, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
      hC, mul_zero, zero_mul, add_zero]
  simp only [hessianCurlDefectOn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hH, Matrix.mul_apply,
    conjTranspose_apply, Complex.im_sum, Complex.star_def, Complex.conj_im, Complex.conj_re, hCP,
    mul_zero, zero_mul, neg_zero, add_zero, Finset.sum_const_zero, sub_self]

/-- **`Δ'_P` is Hermitian.** -/
theorem isHermitian_hessianCurlDefectOn (P : Finset (LatticePlaquette (ι → ZMod n) ι)) :
    (hessianCurlDefectOn b τ htr hb W P).IsHermitian := by
  have hc : IsSelfAdjoint ((1 / 2 : ℝ) : ℂ) := by
    rw [IsSelfAdjoint, Complex.star_def, Complex.conj_ofReal]
  exact IsHermitian.sub (isHermitian_torusHessianMatrixOn b τ W P)
    (IsHermitian.smul (isHermitian_conjTranspose_mul_self _) hc)

/-- **The FORM bound of `Δ'_P` on complex vectors** from the plaquettes of `P` only: under the
hypotheses of `norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_of_plaquette`, for every complex
`v`, `|v* Δ'_P v| ≤ 8 (d - 1) L² κ₁ ∑_l ℓ(l)⁻² ∑_c |v(l, c)|²`: the form is real (`Δ'_P` is
Hermitian with real entries) and is the form on the real part plus that on the imaginary part. -/
theorem norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (P : Finset (LatticePlaquette (ι → ZMod n) ι)) {κ₁ ϱ : ℝ}
    (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) :
    ‖star v ⬝ᵥ (hessianCurlDefectOn b τ htr hb W P *ᵥ v)‖ ≤
      8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
        ∑ l : LatticeLink (ι → ZMod n) ι,
          (∑ c, ‖v ((l.site, l.dir), c)‖ ^ 2) / layerScale L k Ω l.site ^ 2 := by
  have hmap : ((hessianCurlDefectOn b τ htr hb W P).map Complex.re).map Complex.ofRealHom =
      hessianCurlDefectOn b τ htr hb W P := by
    ext i j
    rw [Matrix.map_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    exact Complex.ext (Complex.ofReal_re _)
      ((Complex.ofReal_im _).trans (im_hessianCurlDefectOn_apply b τ htr hb W P i j).symm)
  have key (x : ((ι → ZMod n) × ι) × κ → ℝ) :
      |x ⬝ᵥ ((hessianCurlDefectOn b τ htr hb W P).map Complex.re *ᵥ x)| ≤
        8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
          ∑ l : LatticeLink (ι → ZMod n) ι,
            (∑ c, x ((l.site, l.dir), c) ^ 2) / layerScale L k Ω l.site ^ 2 := by
    let Y : LatticeLink (ι → ZMod n) ι → selfAdjoint A := fun l ↦
      ∑ c, x ((l.site, l.dir), c) • b c
    have hY (l : LatticeLink (ι → ZMod n) ι) (c : κ) :
        b.repr (Y l) c = x ((l.site, l.dir), c) := by
      simp only [Y, b.repr_sum_self]
    have hYc : (fun r : ((ι → ZMod n) × ι) × κ ↦ ((b.repr (Y ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) =
        fun r ↦ ((x r : ℝ) : ℂ) := funext fun r ↦ by simp only [hY, Prod.mk.eta]
    have h1 := norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_of_plaquette b τ htr hb W L k Ω
      P hκ₁ hL hΩ hsep hϱ hW Y
    rw [hYc] at h1
    simp only [hY] at h1
    have hre := Matrix.re_star_dotProduct_map_ofReal_mulVec
      ((hessianCurlDefectOn b τ htr hb W P).map Complex.re) (fun r ↦ ((x r : ℝ) : ℂ))
    rw [hmap, RCLike.re_to_complex] at hre
    simp only [Complex.ofReal_re, Complex.ofReal_im, ← Pi.zero_def, mulVec_zero, dotProduct_zero,
      add_zero] at hre
    rw [← hre]
    exact (Complex.abs_re_le_norm _).trans h1
  have hH := isHermitian_hessianCurlDefectOn b τ htr hb W P
  have him : (star v ⬝ᵥ (hessianCurlDefectOn b τ htr hb W P *ᵥ v)).im = 0 := by
    have hstar : star v ⬝ᵥ ((hessianCurlDefectOn b τ htr hb W P)ᴴ *ᵥ v) =
        star (star v ⬝ᵥ (hessianCurlDefectOn b τ htr hb W P *ᵥ v)) := by
      rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
    rw [hH.eq] at hstar
    have h := congrArg Complex.im hstar
    rw [Complex.star_def, Complex.conj_im] at h
    linarith
  have hre := Matrix.re_star_dotProduct_map_ofReal_mulVec
    ((hessianCurlDefectOn b τ htr hb W P).map Complex.re) v
  rw [hmap, RCLike.re_to_complex] at hre
  rw [← Complex.abs_re_eq_norm.2 him, hre]
  refine (abs_add_le _ _).trans ((add_le_add (key _) (key _)).trans (le_of_eq ?_))
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [Complex.sq_norm, Complex.normSq_apply]
  ring
attribute [local instance] instDecidableEqLevelBondRows in
/-- **The `1`-form operator of `S` at the Hessian of the action of `P` is bounded below**
(REDUCTION; the premise named first is the lower bound `∑ ℓ⁻² ‖v‖² ≤ K₃ Re ⟨v, T_S v⟩` of
`T_S = multiscaleOneFormOperator S`, whose curl is on every square through a link of `S`): if the
rows of level `0` of `Q` read their own coordinate, `a > 0`, every entry where the curl on `P`
differs from the covariant curl on a link of `S` sits on a bond of level `0` of `S`, and
`‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` for the plaquettes `p ∈ P` with
`8 (d - 1) L² κ₁ ≤ (2 K₃ (1 + 8 d / a))⁻¹`, then for `Δ = (H_P + D R Dᴴ + Qᴴ W Q)↾S`, `H_P` the
Hessian matrix of the action of `P`, `∑ ℓ⁻² ‖v‖² ≤ 2 K₃ (1 + 8 d / a) Re ⟨v, Δ v⟩`. -/
theorem sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le
    {L k : ℕ} (Ω : ℕ → Finset (ι → ZMod n)) (S : Finset (ι → ZMod n))
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a : ℝ} (ha : 0 < a)
    (hQ : ∀ (w : ((ι → ZMod n) × ι) × κ → ℂ) (r : LevelBond S L k Ω × κ),
      (r.1.1.1.1 : ℕ) = 0 → (Q *ᵥ w) r = w ((r.1.1.1.2, r.1.1.2), r.2))
    (hP : ∀ r (i : BondOn S κ), covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W) r i.1 ≠
      covariantCurlMatrix (Pi.single · 1) (𝒰 W) r i.1 → IsLevelBond S L k Ω 0 i.1.1.1 i.1.1.2)
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    {K₃ : ℝ} (hK₃ : 0 < K₃)
    (hκ : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ ≤
      (2 * (K₃ * (1 + 8 * Fintype.card ι / a)))⁻¹)
    (h3 : ∀ v : BondOn S κ → ℂ, ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      K₃ * RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω (𝒰 W) Q' Q a *ᵥ v)))
    (v : BondOn S κ → ℂ) :
    ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      2 * (K₃ * (1 + 8 * Fintype.card ι / a)) * RCLike.re (star v ⬝ᵥ
        ((torusHessianMatrixOn b τᵣ P W +
          (torusDiffMatrix (𝒰 W)).submatrix id
              (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
            multiscaleLandauProjection S L k Ω (𝒰 W) Q' a *
            ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
          Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
            ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
          Subtype.val Subtype.val *ᵥ v)) := by
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℝ, c₀ = K₃ * (1 + 8 * Fintype.card ι / a) := ⟨_, rfl⟩
  have hc₀0 : 0 < c₀ := by
    rw [hc₀]
    exact mul_pos hK₃ (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) ha.le))
  have hA := sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_half_curlOn_sub S L k Ω (𝒰 W) Q'
    Q ha P hQ hP (layerScale L k Ω) hK₃.le v (h3 v)
  rw [← hc₀] at hA hκ ⊢
  have hE := norm_star_dotProduct_submatrix_bondOn_mulVec_le_of_torus S
    (hessianCurlDefectOn b τ htr hb W P) (layerScale L k Ω)
    (norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq b τ htr hb W L k Ω P hκ₁ hL
      hΩ hsep hϱ hW) v
  have e : (torusHessianMatrixOn b τᵣ P W +
        (torusDiffMatrix (𝒰 W)).submatrix id
            (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) *
          multiscaleLandauProjection S L k Ω (𝒰 W) Q' a *
          ((torusDiffMatrix (𝒰 W)).submatrix id Subtype.val)ᴴ +
        Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
          ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
        Subtype.val Subtype.val =
      (multiscaleOneFormOperator S L k Ω (𝒰 W) Q' Q a +
        (((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
            covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) -
          ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
            covariantCurlMatrix (Pi.single · 1) (𝒰 W))).submatrix Subtype.val Subtype.val) +
        (hessianCurlDefectOn b τ htr hb W P).submatrix Subtype.val Subtype.val := by
    ext i j
    simp only [multiscaleOneFormOperator, hessianCurlDefectOn, Matrix.add_apply,
      Matrix.sub_apply, submatrix_apply]
    ring
  rw [e, add_mulVec, dotProduct_add, map_add]
  have hR2 := (abs_le.1 ((RCLike.abs_re_le_norm _).trans hE)).1
  have hX : 0 ≤ ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    sum_nonneg fun i _ ↦ by positivity
  have h1 : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
      ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
      (2 * c₀)⁻¹ * ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hκ hX
  have h2 := mul_le_mul_of_nonneg_left ((neg_le_neg h1).trans hR2)
    (mul_pos two_pos hc₀0).le
  rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ (mul_pos two_pos hc₀0).ne', one_mul] at h2
  rw [mul_add]
  linarith

attribute [local instance] instDecidableEqLevelBondRows in
/-- WEAKER THAN THE PRINT, FIRST: the plaquettes of the whole torus are small (CMP 99 (3.35) asks
the regularity on `Ω₀` only, p. 396, and the operator below reads the plaquettes of `S` only); the
line sums are a READING of `Q_j(U)` of (3.15); `Sᶜ` is more than `3` steps from `Ω₁`; the volume
hypotheses and `L ≥ 3`. NO PRINTED COUNTERPART for the constant: Theorem 3.11 (p. 416) of the
print is qualitative.

**The `1`-form operator of `S` at the Hessian of the action of the plaquettes of `S` is bounded
below, uniformly** (T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.27), with the action of the domain
of CMP 102 (1985), 277, (5)): there are `C > 0`, `ϱ₀` and `ε₁ > 0`, bound after `L`, `b`, `τ`, `a`
and before `N`, `K`, `k`, `Ω`, `o`, `ϱ`, `F`, `U`, `S`, `Q` and `v`, such that under the hypotheses
of `exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on`,
`∑ ℓ⁻² ‖v‖² ≤ C Re ⟨v, (H_P + D R Dᴴ + Qᴴ W Q)↾S v⟩`, `H_P` the Hessian matrix of the action of the
plaquettes `P` whose four links are links of `S`. -/
theorem exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on
    [Nonempty ι] [Nonempty κ] {L : ℕ} [NeZero L] (hL : 3 ≤ L) {a : ℝ} (ha : 0 < a) :
    ∃ C ϱ₀ ε₁ : ℝ, 0 < C ∧ 0 < ε₁ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N → 2 * (8 * Fintype.card ι + 6 + 1) ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (o : List ι), k ≤ K →
      IsMultiscaleGeometry L k Ω → 4 * L ^ k ≤ towerSize L N K → o.Nodup → (∀ μ, μ ∈ o) →
      ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : (ι → ZMod (towerSize L N
            K))))).dist x y :
          ℝ)) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          ε₁ / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      (∀ x ∉ S, ∀ y ∈ Ω 1, 3 < (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      (Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))) →
      ∀ v : BondOn S κ → ℂ,
        ∑ i, (layerScale L k Ω i.1.1.1 ^ 2)⁻¹ * ‖v i‖ ^ 2 ≤
          C * RCLike.re (star v ⬝ᵥ ((torusHessianMatrixOn b τᵣ
              (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
                ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
                  l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) U +
            (torusDiffMatrix (𝒰 U)).submatrix id
                (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} → _) *
              multiscaleLandauProjection S L k Ω (𝒰 U)
                (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
                  (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb)))
                a *
              ((torusDiffMatrix (𝒰 U)).submatrix id Subtype.val)ᴴ +
            Qᴴ * diagonal (fun r : LevelBond S L k Ω × κ ↦
              ((levelBondWeight (Fintype.card ι) L r.1.1.1.1 a : ℝ) : ℂ)) * Q).submatrix
            Subtype.val Subtype.val *ᵥ v)) := by
  have hτ : ∀ x y : A, τᵣ (x * y) = τᵣ (y * x) := fun x y ↦ congrArg Complex.re (htr x y)
  obtain ⟨K₃, ϱ₀, ε₁, hK₃, hε₁, H⟩ :=
    exists_sum_mul_norm_sq_le_re_multiscaleOneFormOperator_gaugeAverage_towerLevelLineSum_on
      (ι := ι) (κ := κ) hL b hτ hb ha
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = K₃ * (1 + 8 * Fintype.card ι / a) := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    exact mul_pos hK₃ (add_pos_of_pos_of_nonneg one_pos (div_nonneg (by positivity) ha.le))
  have hd : (0 : ℝ) ≤ 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 := by positivity
  have h1 : 0 < 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1 := by linarith
  have hε₂ : 0 < (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
    inv_pos.2 (mul_pos (mul_pos two_pos hc0) h1)
  have hκ : 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
      min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (2 * c)⁻¹ := by
    calc 8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 *
          min ε₁ (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ ≤
        (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1) *
          (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹ :=
          mul_le_mul (by linarith) (min_le_right _ _) (le_min hε₁.le hε₂.le) h1.le
      _ = (2 * c)⁻¹ := by
        rw [mul_inv (2 * c), mul_comm, mul_assoc, inv_mul_cancel₀ h1.ne', mul_one]
  refine ⟨2 * c, max ϱ₀ (4 * (L : ℝ)), min ε₁
      (2 * c * (8 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 + 1))⁻¹,
    mul_pos two_pos hc0, lt_min hε₁ hε₂,
    fun N K _ hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ hϱ hsep F hF U hU S hS hsepS Q hQ v ↦ ?_⟩
  have hU₁ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        ε₁ / layerScale L k Ω p.site ^ 2 := fun p ↦
    (hU p).trans (div_le_div_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
  have h3 := H N K hN hN2 k Ω o hkK hgeom h4L ho ho' ϱ ((le_max_left _ _).trans hϱ) hsep F hF U
    hU₁ S hS (fun x hx y hy ↦ lt_trans (by norm_num) (hsepS x hx y hy)) Q hQ
  have key := sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le b τ htr
    hb U Ω S (univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
      ∀ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p),
        l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S)
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K F k Ω U c z
      (selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb))) Q ha
    (fun w r hr ↦ towerLevelLineSum_mulVec_apply_of_level_zero b S U hQ w r hr)
    (fun r i h ↦ isLevelBond_zero_of_covariantCurlMatrixOn_ne hgeom.nested
      (fun x hx y hy ↦ lt_of_lt_of_le (by exact_mod_cast hsepS x hx y hy) (dist_le_torusDist x y))
      _ r i h)
    (lt_min hε₁ hε₂).le (by omega) hgeom.nested hsep ((le_max_right _ _).trans hϱ)
    (fun p _ ↦ hU p) hK₃ (by rw [← hc]; exact hκ) h3 v
  rw [← hc] at key
  exact key
end Defect

/-- info:
'LatticeGauge.Multiscale.sum_norm_covariantCurlMatrix_mulVec_sq_le_add_of_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_covariantCurlMatrix_mulVec_sq_le_add_of_ne

/-- info:
'LatticeGauge.Multiscale.mul_sum_ite_norm_sq_le_sum_levelBondWeight_mul_norm_mulVec_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_sum_ite_norm_sq_le_sum_levelBondWeight_mul_norm_mulVec_sq

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_half_curlOn_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_sq_le_re_multiscaleOneFormOperator_add_half_curlOn_sub

/-- info:
'LatticeGauge.Multiscale.torusDist_le_one_of_eq_or'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.torusDist_le_one_of_eq_or

/-- info:
'LatticeGauge.Multiscale.isLevelBond_zero_of_covariantCurlMatrixOn_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isLevelBond_zero_of_covariantCurlMatrixOn_ne

/-- info:
'LatticeGauge.Multiscale.symmPlaquette_indicator_complex'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.symmPlaquette_indicator_complex

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_half_curlOn_mulVec_eq_sum_trace'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_dotProduct_half_curlOn_mulVec_eq_sum_trace

/-- info:
'LatticeGauge.Multiscale.star_dotProduct_hessianCurlDefectOn_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.star_dotProduct_hessianCurlDefectOn_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_of_plaquette

/-- info:
'LatticeGauge.Multiscale.isHermitian_torusHessianMatrixOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isHermitian_torusHessianMatrixOn

/-- info:
'LatticeGauge.Multiscale.im_hessianCurlDefectOn_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.im_hessianCurlDefectOn_apply

/-- info:
'LatticeGauge.Multiscale.isHermitian_hessianCurlDefectOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.isHermitian_hessianCurlDefectOn

/-- info:
'LatticeGauge.Multiscale.norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_star_dotProduct_hessianCurlDefectOn_mulVec_le_sum_norm_sq

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_of_le

/-- info:
'LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_sum_mul_norm_sq_le_re_torusHessianMatrixOn_add_towerLevelLineSum_on

end LatticeGauge.Multiscale
