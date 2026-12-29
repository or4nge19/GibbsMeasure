/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionFlat
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineLayerZero
public import GibbsMeasure.Model.LatticeGauge.MultiscaleTowerLineMassRows
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLevelBoundWitness
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormPointwise

/-!
# The compression of the `1`-form operator to a domain is not positive under interior regularity

On a domain `S` the operator `T_S = Ω₀ (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) Ω₀` plus `Δ' = H - ½ Cᴴ C`
compressed to the `1`-forms of `S` is the compression of the Hessian `H` of the action on all
plaquettes. Its form is computed here.

* `re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec`: the two curl halves
  cancel, `Re ⟨v, (T_S + (H - ½ Cᴴ C)↾S) v⟩ = ‖R Dᴴ v̂‖² + ∑ W ‖Q v̂‖² + Re ⟨v̂, H v̂⟩`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Form

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The curl halves cancel**: for every matrix `H` on the links, the form of
`T_S + (H - ½ Cᴴ C)↾S` on the `1`-forms `v` of `S` is
`‖R Dᴴ v̂‖² + ∑ W ‖Q v̂‖² + Re ⟨v̂, H v̂⟩`, `v̂` the zero extension of `v`. -/
theorem re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec {n : ℕ}
    [NeZero n] (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (H : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (v : BondOn S κ → ℂ) :
    RCLike.re (star v ⬝ᵥ ((multiscaleOneFormOperator S L k Ω U Q' Q a +
        (H - ((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
          covariantCurlMatrix (Pi.single · 1) U)).submatrix Subtype.val Subtype.val) *ᵥ v)) =
      ∑ x, ‖(multiscaleLandauProjection S L k Ω U Q' a *ᵥ
          (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
            Function.extend Subtype.val v 0)) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ Function.extend Subtype.val v 0) r‖ ^ 2 +
        RCLike.re (star (Function.extend Subtype.val v 0) ⬝ᵥ
          (H *ᵥ Function.extend Subtype.val v 0)) := by
  have hP := isStarProjection_multiscaleLandauProjection' S U Q' a (L := L) (k := k) (Ω := Ω)
  have h := re_star_dotProduct_half_gaugeFixed_mulVec
    ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U) Q
    (fun r : LevelBond S L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
    hP.isSelfAdjoint hP.isIdempotentElem.eq (Function.extend Subtype.val v 0)
  have hC : RCLike.re (star (Function.extend (Subtype.val : BondOn S κ → _) v 0) ⬝ᵥ
      ((((1 / 2 : ℝ) : ℂ) • ((covariantCurlMatrix (Pi.single · 1) U)ᴴ *
        covariantCurlMatrix (Pi.single · 1) U)) *ᵥ Function.extend Subtype.val v 0)) =
      1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
        Function.extend Subtype.val v 0) p‖ ^ 2 := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, RCLike.re_to_complex, Complex.re_ofReal_mul,
      ← RCLike.re_to_complex, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
      re_star_dotProduct_self]
  rw [add_mulVec, dotProduct_add, map_add, multiscaleOneFormOperator,
    star_dotProduct_submatrix_mulVec Subtype.val_injective,
    star_dotProduct_submatrix_mulVec Subtype.val_injective]
  refine (congrArg₂ (· + ·) h rfl).trans ?_
  rw [sub_mulVec, dotProduct_sub, map_sub, hC]
  ring

omit [Fintype κ] in
/-- The zero extension of a unit vector of the `1`-forms of `S` is the unit vector of its link. -/
theorem extend_val_single_bondOn {n : ℕ} (S : Finset (ι → ZMod n)) (i : BondOn S κ) :
    Function.extend (Subtype.val : BondOn S κ → _) (Pi.single i 1 : BondOn S κ → ℂ) 0 =
      Pi.single i.1 1 := by
  funext r
  by_cases h : ∃ j : BondOn S κ, j.1 = r
  · obtain ⟨j, rfl⟩ := h
    rw [Subtype.val_injective.extend_apply]
    by_cases hj : j = i
    · subst hj
      simp
    · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne fun h ↦ hj (Subtype.ext h)]
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply,
      Pi.single_eq_of_ne fun h' ↦ h ⟨i, h'.symm⟩]

/-- **The Landau part at a normal boundary link is at most one**: if `x₀ ∈ S` and
`x₀ + e_{μ₀} ∉ S`, then `‖R Dᴴ e‖² ≤ 1` for the unit vector `e` of `((x₀, μ₀), c)`, `D` the
covariant differences on the fields of `S` and `R` its Landau projection. -/
theorem sum_norm_multiscaleLandauProjection_mulVec_single_le_one {n : ℕ} [NeZero n]
    (S : Finset (ι → ZMod n)) (L k : ℕ) (Ω : ℕ → Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ) (a : ℝ) {x₀ : ι → ZMod n} {μ₀ : ι}
    (c : κ) (hx₀ : x₀ ∈ S) (hx₁ : x₀ + Pi.single μ₀ 1 ∉ S) :
    ∑ x, ‖(multiscaleLandauProjection S L k Ω U Q' a *ᵥ
        (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ
          Pi.single ((x₀, μ₀), c) 1)) x‖ ^ 2 ≤ 1 := by
  refine (sum_norm_sq_mulVec_le_of_isStarProjection
    (isStarProjection_multiscaleLandauProjection' S U Q' a (L := L) (k := k) (Ω := Ω)) _).trans
    (le_of_eq ?_)
  have hne : ∀ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, x.1.1 ≠ x₀ + Pi.single μ₀ 1 :=
    fun x h ↦ hx₁ (h ▸ x.2)
  rw [mulVec_single_one, Fintype.sum_eq_single ⟨(x₀, c), hx₀⟩ fun x hx ↦ ?_]
  · have hx0ne : x₀ ≠ x₀ + Pi.single μ₀ 1 := fun h ↦ hx₁ (h ▸ hx₀)
    simp [torusDiffMatrix, covariantDiffMatrix, hx0ne]
  · have hx' : x.1 ≠ (x₀, c) := fun h ↦ hx (Subtype.ext h)
    simp [torusDiffMatrix, covariantDiffMatrix, hne x, hx']

end Form

section Hessian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [CStarAlgebra A] {n : ℕ}

/-- **One plaquette term of the Hessian along a one-link field at a central background**: if every
link of `W` is `±1`, the term of `p` in `backgroundHessian_eq_sum_curlIncrements` along `δ_{l₀} y`
is `-τ(y²)` when `l₀` is a link of `p` (whose holonomy is then `-1`) and `0` otherwise. -/
theorem trace_expProdDeriv₂_curlIncrements_single_mul (τ : A →L[ℝ] ℝ)
    {W : LatticeLink (ι → ZMod n) ι → unitary A} (hW : ∀ l, W l = 1 ∨ W l = -1)
    (hn : (1 : ZMod n) ≠ 0) (l₀ : LatticeLink (ι → ZMod n) ι) (y : selfAdjoint A)
    (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
      plaquetteHolonomy (Pi.single · 1) W p = -1) :
    τ (List.expProdDeriv₂ (curlIncrements (Pi.single · 1) W (Pi.single l₀ y) p) *
        ((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A)) =
      if l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) then -τ ((y : A) * y) else 0 := by
  have hconj : ∀ l (z : A), unitaryConj (W l) z = z := fun l z ↦ by
    rcases hW l with h | h <;> simp [h, unitaryConj_apply, Unitary.coe_neg]
  have hY : ∀ l, ((Pi.single l₀ y : LatticeLink (ι → ZMod n) ι → selfAdjoint A) l : A) =
      if l = l₀ then (y : A) else 0 := fun l ↦ by
    rw [Pi.single_apply]
    split_ifs <;> simp
  have hsingle : ∀ α : ι, (Pi.single α (1 : ZMod n) : ι → ZMod n) ≠ 0 := fun α h ↦
    hn (by simpa using congrFun h α)
  rw [pathLinks_squareWord] at hp ⊢
  obtain ⟨x, μ, ν, hμν⟩ := p
  have hne : μ ≠ ν := hμν.ne
  have h1 := hsingle μ
  have h2 := hsingle ν
  simp only [curlIncrements, hconj, hY]
  by_cases e1 : (⟨x, μ⟩ : LatticeLink (ι → ZMod n) ι) = l₀
  · subst e1
    have hP := hp (by simp)
    simp [hP, hne, hne.symm, h1, h2, Unitary.coe_neg, List.expProdDeriv₂]
  by_cases e2 : (⟨x, ν⟩ : LatticeLink (ι → ZMod n) ι) = l₀
  · subst e2
    have hP := hp (by simp)
    simp [hP, hne, hne.symm, h1, h2, Unitary.coe_neg, List.expProdDeriv₂]
  by_cases e3 : (⟨x + Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod n) ι) = l₀
  · subst e3
    have hP := hp (by simp)
    simp [hP, hne, hne.symm, h1, Unitary.coe_neg, List.expProdDeriv₂]
  by_cases e4 : (⟨x + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod n) ι) = l₀
  · subst e4
    have hP := hp (by simp)
    simp [hP, hne, hne.symm, h2, Unitary.coe_neg, List.expProdDeriv₂]
  have f1 : l₀ ≠ ⟨x, μ⟩ := fun h ↦ e1 h.symm
  have f2 : l₀ ≠ ⟨x, ν⟩ := fun h ↦ e2 h.symm
  have f3 : l₀ ≠ ⟨x + Pi.single μ 1, ν⟩ := fun h ↦ e3 h.symm
  have f4 : l₀ ≠ ⟨x + Pi.single ν 1, μ⟩ := fun h ↦ e4 h.symm
  simp [e1, e2, e3, e4, f1, f2, f3, f4, List.expProdDeriv₂]

variable [NeZero n]

/-- **The Hessian along a one-link field at a central background**: if every link of `W` is `±1`
and every plaquette through `l₀` has holonomy `-1`, then the Hessian of the action along `δ_{l₀} y`
is `-N τ(y²)`, `N` the number of plaquettes through `l₀`. -/
theorem backgroundHessian_single_eq_neg_card_mul (τ : A →L[ℝ] ℝ)
    (htr : ∀ a b, τ (a * b) = τ (b * a)) {W : LatticeLink (ι → ZMod n) ι → unitary A}
    (hW : ∀ l, W l = 1 ∨ W l = -1) (hn : (1 : ZMod n) ≠ 0) (l₀ : LatticeLink (ι → ZMod n) ι)
    (y : selfAdjoint A) (hp : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p) →
        plaquetteHolonomy (Pi.single · 1) W p = -1) :
    backgroundHessian (Pi.single · 1) W τ univ (Pi.single l₀ y) =
      -((univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
        l₀ ∈ pathLinks (Pi.single · 1) p.site (squareWord p)).card * τ ((y : A) * y)) := by
  rw [backgroundHessian_eq_sum_curlIncrements _ W τ htr univ,
    Finset.sum_congr rfl fun p _ ↦ trace_expProdDeriv₂_curlIncrements_single_mul τ hW hn l₀ y p
      (hp p), Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_neg]

/-- **At least `2 (d - 1)` plaquettes pass through a link**: on a torus of side at least `2`, the
squares at `x₀` and at `x₀ - e_ν` spanned by `μ₀` and `ν ≠ μ₀` are distinct and contain the link
`(x₀, μ₀)`. -/
theorem two_mul_card_sub_one_le_card_filter_mem_pathLinks (hn : (1 : ZMod n) ≠ 0)
    (x₀ : ι → ZMod n) (μ₀ : ι) :
    2 * (Fintype.card ι - 1) ≤ (univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
      (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod n) ι) ∈
        pathLinks (Pi.single · 1) p.site (squareWord p)).card := by
  have hsingle : ∀ α : ι, (Pi.single α (1 : ZMod n) : ι → ZMod n) ≠ 0 := fun α h ↦
    hn (by simpa using congrFun h α)
  let f : {ν // ν ≠ μ₀} × Bool → LatticePlaquette (ι → ZMod n) ι := fun q ↦
    ⟨x₀ - if q.2 then Pi.single q.1.1 1 else 0, min μ₀ q.1.1, max μ₀ q.1.1,
      min_lt_max.2 (Ne.symm q.1.2)⟩
  have hother : ∀ ν : ι, ν ≠ μ₀ → (if min μ₀ ν = μ₀ then max μ₀ ν else min μ₀ ν) = ν := by
    intro ν hν
    rcases lt_or_gt_of_ne hν with h | h
    · rw [min_eq_right h.le, ite_eq_right h.ne]
    · rw [min_eq_left h.le, max_eq_right h.le, ite_eq_left rfl]
  have hf : Function.Injective f := by
    rintro ⟨⟨ν, hν⟩, σ⟩ ⟨⟨ν', hν'⟩, σ'⟩ h
    have h1 : min μ₀ ν = min μ₀ ν' := congrArg LatticePlaquette.dir1 h
    have h2 : max μ₀ ν = max μ₀ ν' := congrArg LatticePlaquette.dir2 h
    have hs : (x₀ - if σ then Pi.single ν 1 else 0) = x₀ - if σ' then Pi.single ν' 1 else 0 :=
      congrArg LatticePlaquette.site h
    have hνν : ν = ν' := by rw [← hother ν hν, ← hother ν' hν', h1, h2]
    subst hνν
    have h' := sub_right_injective hs
    cases σ <;> cases σ' <;> first
      | rfl
      | exact absurd (by simpa using h') (hsingle ν)
      | exact absurd (by simpa using h'.symm) (hsingle ν)
  have hmem : ∀ q, f q ∈ univ.filter fun p : LatticePlaquette (ι → ZMod n) ι ↦
      (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod n) ι) ∈
        pathLinks (Pi.single · 1) p.site (squareWord p) := by
    rintro ⟨⟨ν, hν⟩, σ⟩
    rw [mem_filter, pathLinks_squareWord]
    refine ⟨mem_univ _, ?_⟩
    rcases lt_or_gt_of_ne hν with h | h <;> cases σ <;>
      simp [f, min_eq_left h.le, min_eq_right h.le, max_eq_left h.le, max_eq_right h.le]
  calc 2 * (Fintype.card ι - 1) = Fintype.card ({ν // ν ≠ μ₀} × Bool) := by
        rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype, filter_ne',
          card_erase_of_mem (mem_univ _), card_univ, mul_comm]
    _ = (univ.image f).card := (card_image_of_injective _ hf).symm
    _ ≤ _ := card_le_card fun p hp ↦ by
        obtain ⟨q, -, rfl⟩ := mem_image.1 hp
        exact hmem q

end Hessian

section Rows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The averaging energy of a link of level `0` away from the higher bonds is `a`**: for the
print's line sums `Q` on the bonds of the levels of `S`, if `(x₀, μ₀)` is a bond of level `0` of
`S` and lies outside the two blocks of every bond of positive level, then the unit vector `e` of
`((x₀, μ₀), c)` has `∑ W ‖Q e‖² = a`. -/
theorem sum_levelBondWeight_mul_norm_mulVec_single_eq {A : Type*} [CStarAlgebra A]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K k : ℕ} [NeZero L] [NeZero N] (hkK : k ≤ K)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (S : Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ}
    (hQ : Q = Matrix.of fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
      LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
        (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
          (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
            ℝ) : ℂ)))
    (a : ℝ) {x₀ : ι → ZMod (towerSize L N K)} {μ₀ : ι} (c : κ)
    (hlev : IsLevelBond S L k Ω 0 x₀ μ₀)
    (hfar : ∀ j, 1 ≤ j → ∀ y μ, IsLevelBond S L k Ω j y μ →
      blockCorner L j x₀ ≠ y ∧
        blockCorner L j x₀ ≠ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K))) :
    ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
      ‖(Q *ᵥ Pi.single ((x₀, μ₀), c) 1) r‖ ^ 2 = a := by
  let r₀ : LevelBond S L k Ω × κ := (⟨((0, x₀), μ₀), hlev⟩, c)
  rw [Fintype.sum_eq_single r₀ fun r hr ↦ ?_]
  · rw [towerLevelLineSum_mulVec_apply_of_level_zero b S U hQ _ r₀ rfl]
    simp [r₀, levelBondWeight]
  · by_cases hj : (r.1.1.1.1 : ℕ) = 0
    · have hne : ((r.1.1.1.2, r.1.1.2), r.2) ≠ ((x₀, μ₀), c) := fun h ↦ by
        simp only [Prod.mk.injEq] at h
        exact hr (Prod.ext (Subtype.ext (Prod.ext (Prod.ext (Fin.ext (by simp [hj, r₀])) h.1.1)
          h.1.2)) h.2)
      rw [towerLevelLineSum_mulVec_apply_of_level_zero b S U hQ _ r hj, Pi.single_eq_of_ne hne,
        norm_zero]
      ring
    · have hjK : (r.1.1.1.1 : ℕ) ≤ K := (Nat.lt_succ_iff.1 r.1.1.1.1.isLt).trans hkK
      have hfar' := hfar _ (Nat.one_le_iff_ne_zero.2 hj) _ _ r.1.2
      have hentry : (Q *ᵥ Pi.single ((x₀, μ₀), c) 1) r = 0 := by
        rw [mulVec_single_one, col_apply, hQ, of_apply]
        by_contra hne
        have hM : LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
            (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
              (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                (⟨x₀, μ₀⟩, c) ≠ 0 := fun h0 ↦ hne (by
          change (((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) * LinearMap.toMatrix
            (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
              (towerBlockSumAverage contourFamily U (K - r.1.1.1.1))
                (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2)
                  (⟨x₀, μ₀⟩, c) : ℝ) : ℂ) = 0
          rw [h0, mul_zero, Complex.ofReal_zero])
        rcases blockCorner_eq_or_eq_add_of_towerLevelLineSum_ne_zero b U hjK r.1.2.1 r.1.1.2 r.2
          ⟨x₀, μ₀⟩ c hM with h | h
        · exact hfar'.1 h
        · exact hfar'.2 h
      rw [hentry, norm_zero]
      ring

end Rows

section Diagonal

open scoped ComplexOrder

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The adjoint representation in the coordinates of `b`, at the real part of the trace. -/
local notation "𝒜" =>
  selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb

/-- **The diagonal of `Δ_a↾S + Δ'↾S` at a normal boundary link, at a central background**: for
the operator of the `1`-forms of `S` at the print's averages plus `Δ'` (the multiplier `φ = 0`),
at a background `W` with values `±1` whose plaquettes through the link `(x₀, μ₀)` all have
holonomy `-1`, if `x₀ ∈ S`, `x₀ + e_{μ₀} ∉ S`, the link is a bond of level `0` of `S` outside the
two blocks of every bond of positive level, the real part of the diagonal entry at
`((x₀, μ₀), c)` is at most `1 + a - 2 (d - 1)`: the Landau part is at most `1`, the averaging
part is `a` and the Hessian is minus the number of plaquettes through the link. -/
theorem re_multiscaleOneFormOperator_add_hessianCurlDefect_apply_le {L N K k : ℕ} [NeZero L]
    [NeZero N] (hkK : k ≤ K) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (S : Finset (ι → ZMod (towerSize L N K)))
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (QbS : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hQbS : QbS = Matrix.of (fun r p ↦ ((((L : ℝ) ^ (Fintype.card ι * (r.1.1.1.1 : ℕ)) *
        LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - r.1.1.1.1))
          (towerBlockSumAverage contourFamily W (K - r.1.1.1.1))
            (⟨towerIndex L N K (K - r.1.1.1.1) r.1.1.1.2, r.1.1.2⟩, r.2) (⟨p.1.1, p.1.2⟩, p.2) :
              ℝ) : ℂ))))
    (a : ℝ) (x₀ : ι → ZMod (towerSize L N K)) (μ₀ : ι) (c : κ)
    (hn : (1 : ZMod (towerSize L N K)) ≠ 0) (hx₀ : x₀ ∈ S) (hx₁ : x₀ + Pi.single μ₀ 1 ∉ S)
    (hW : ∀ l, W l = 1 ∨ W l = -1)
    (hp : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p) →
        plaquetteHolonomy (Pi.single · 1) W p = -1)
    (hlev : IsLevelBond S L k Ω 0 x₀ μ₀)
    (hfar : ∀ j, 1 ≤ j → ∀ y μ, IsLevelBond S L k Ω j y μ →
      blockCorner L j x₀ ≠ y ∧
        blockCorner L j x₀ ≠ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod (towerSize L N K))) :
    RCLike.re ((multiscaleOneFormOperator S L k Ω (fun l ↦ 𝒜 (W l))
        (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
        QbS a + (hessianCurlDefect b τ htr hb W).submatrix Subtype.val Subtype.val :
          Matrix (BondOn S κ) (BondOn S κ) ℂ)
          ⟨((x₀, μ₀), c), Or.inl hx₀⟩ ⟨((x₀, μ₀), c), Or.inl hx₀⟩) ≤
      1 + a - 2 * (Fintype.card ι - 1 : ℕ) := by
  have hdiag : ∀ (M : Matrix (BondOn S κ) (BondOn S κ) ℂ) (i : BondOn S κ),
      RCLike.re (M i i) =
        RCLike.re (star (Pi.single i 1 : BondOn S κ → ℂ) ⬝ᵥ (M *ᵥ Pi.single i 1)) :=
    fun M i ↦ by
    have hs : star (Pi.single i 1 : BondOn S κ → ℂ) = Pi.single i 1 := by
      funext j
      by_cases h : j = i
      · subst h
        simp
      · simp [Pi.single_eq_of_ne h]
    rw [hs, single_one_dotProduct, mulVec_single_one, col_apply]
  have h1 := re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec S L k Ω
    (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜))
    QbS a (torusHessianMatrix b τᵣ W) (Pi.single ⟨((x₀, μ₀), c), Or.inl hx₀⟩ 1)
  rw [extend_val_single_bondOn] at h1
  dsimp only at h1
  have hR := sum_norm_multiscaleLandauProjection_mulVec_single_le_one S L k Ω (fun l ↦ 𝒜 (W l))
    (cellKernelMatrix L k Ω (fun c z ↦ gaugeAverageKernel L N K contourFamily k Ω W c z 𝒜)) a c
    hx₀ hx₁
  have hQ := sum_levelBondWeight_mul_norm_mulVec_single_eq b hkK S W hQbS a c hlev hfar
  have hcoord : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr ((Pi.single (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b c) :
        LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) ⟨r.1.1, r.1.2⟩) r.2 :
          ℝ) : ℂ)) = Pi.single ((x₀, μ₀), c) 1 := by
    funext r
    obtain ⟨⟨x, μ⟩, c'⟩ := r
    by_cases hl : (⟨x, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = ⟨x₀, μ₀⟩
    · obtain ⟨rfl, rfl⟩ : x = x₀ ∧ μ = μ₀ := by simpa using hl
      by_cases hc : c' = c
      · subst hc
        simp
      · simp [hc]
    · have hne : ((x, μ), c') ≠ ((x₀, μ₀), c) := fun h ↦ hl (by
        simp only [Prod.mk.injEq] at h
        rw [h.1.1, h.1.2])
      simp [Pi.single_eq_of_ne hl, Pi.single_eq_of_ne hne]
  have hH := star_dotProduct_torusHessianMatrix_mulVec b τᵣ W
    (Pi.single (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) (b c))
  rw [hcoord, backgroundHessian_single_eq_neg_card_mul τᵣ
    (fun x y ↦ congrArg Complex.re (htr x y)) hW hn _ (b c) hp] at hH
  have hbc : τᵣ ((b c : A) * b c) = 1 := by rw [hb c c, ite_eq_left rfl]
  have hcard := two_mul_card_sub_one_le_card_filter_mem_pathLinks hn x₀ μ₀
  have hcard' : ((2 * (Fintype.card ι - 1) : ℕ) : ℝ) ≤
      ((univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
          pathLinks (Pi.single · 1) p.site (squareWord p)).card : ℝ) := by
    exact_mod_cast hcard
  have hH' : RCLike.re (star (Pi.single ((x₀, μ₀), c) 1 : _ → ℂ) ⬝ᵥ
      (torusHessianMatrix b τᵣ W *ᵥ Pi.single ((x₀, μ₀), c) 1)) =
        -((univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
          (⟨x₀, μ₀⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
            pathLinks (Pi.single · 1) p.site (squareWord p)).card : ℝ) := by
    rw [hH, hbc, mul_one]
    simp
  refine ((hdiag _ _).trans h1).trans_le ?_
  push_cast at hcard'
  linarith [hR, hQ, hH', hcard']

end Diagonal

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_add_sub_half_curl_mulVec

/-- info:
'LatticeGauge.Multiscale.extend_val_single_bondOn'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_val_single_bondOn

/-- info:
'LatticeGauge.Multiscale.sum_norm_multiscaleLandauProjection_mulVec_single_le_one'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_multiscaleLandauProjection_mulVec_single_le_one

/-- info:
'LatticeGauge.Multiscale.trace_expProdDeriv₂_curlIncrements_single_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.trace_expProdDeriv₂_curlIncrements_single_mul

/-- info:
'LatticeGauge.Multiscale.backgroundHessian_single_eq_neg_card_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.backgroundHessian_single_eq_neg_card_mul

/-- info:
'LatticeGauge.Multiscale.two_mul_card_sub_one_le_card_filter_mem_pathLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.two_mul_card_sub_one_le_card_filter_mem_pathLinks

/-- info:
'LatticeGauge.Multiscale.sum_levelBondWeight_mul_norm_mulVec_single_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_levelBondWeight_mul_norm_mulVec_single_eq

/-- info:
'LatticeGauge.Multiscale.re_multiscaleOneFormOperator_add_hessianCurlDefect_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_multiscaleOneFormOperator_add_hessianCurlDefect_apply_le

end LatticeGauge.Multiscale
