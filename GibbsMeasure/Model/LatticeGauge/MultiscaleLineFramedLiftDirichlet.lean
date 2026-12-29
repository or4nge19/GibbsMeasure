/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineFramedLift

/-!
# The framed exact lift on the bonds of a domain

On the torus with a multiscale geometry and a set `S ⊇ Ω₁` of sites, the exact flat column `J_c`
of a bond `c` of the levels that meets `S` lives on the links of `S` (the links with an end point
in `S`): a column of level `0` is its own link, and every other profile it reads touches a
positive layer, inside `Ω₁`. So the framed exact lift `J` maps data on the bonds of `S` to
`1`-forms of `S` (T. Bałaban, CMP 99 (1985), 389, p. 417: the operators of `Ω₀` act on the links
of `Ω₀`).

* `mem_or_add_single_mem_of_liftExactProfile_ne_zero`: the support of `J_c`;
* `framedLiftMatrix_apply_eq_zero_of_not_mem`: the entries of `J` off the links of `S` vanish in
  the columns of the bonds meeting `S`;
* `framedLiftMatrix_mulVec_extend_eq_zero_of_not_mem`: so `J` maps data on the bonds of `S` to
  `1`-forms of `S`;
* `levelLineSumMatrix_submatrix_mul_framedLiftMatrix_submatrix_mulVec`: the line sums of `S` on
  that lift are those of the torus;
* `extend_val_framedLiftMatrix_submatrix_mulVec`: the lift `J_S` of data on the bonds of `S`,
  extended by zero, is the lift of the extended data;
* `sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_on_sub_sq_le`: `J_S` is an approximate right
  inverse of the line sums of `S` with the constant of the torus;
* `sum_norm_curl_add_div_framedLiftMatrix_mulVec_le`: the curl and divergence energies of `J z`;
* `re_star_dotProduct_multiscaleOneFormOperator_le_of_extend`: the energy of the operator of the
  `1`-forms of `S` is at most its curl, divergence and averaging parts on the extension by zero.
* `re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_on_le`: the energy of `J_S z`;
* `exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_on_le`: the rows of `S` close
  to the covariant line sums on the range of `J_S` have a right inverse on the links of `S`, with
  the energy bound of the torus;
  `exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette` the same at a background
  with small plaquettes, the gauges and boxes of the torus chosen.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)} {S : Finset (ι → ZMod n)}

section Energy

variable [DecidableEq ι] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **The energy of the operator of the `1`-forms of `S` is at most its three parts on the
extension by zero**: `Re ⟨v, T_S v⟩ ≤ ½ ‖C v̄‖² + ‖Dᴴ v̄‖² + ∑ W ‖Q v̄‖²`, `v̄` the extension of `v`
by `0`, at every field, every averaging and every matrix of line sums on the bonds of `S` (the
Landau part `‖R_S D_Sᴴ v̄‖² ≤ ‖Dᴴ v̄‖²`). -/
theorem re_star_dotProduct_multiscaleOneFormOperator_le_of_extend (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (v : BondOn S κ → ℂ) :
    RCLike.re (star v ⬝ᵥ (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ v)) ≤
      1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ
          Function.extend (Subtype.val : BondOn S κ → _) v 0) p‖ ^ 2 +
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ
          Function.extend (Subtype.val : BondOn S κ → _) v 0) x‖ ^ 2 +
        ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
          ‖(Q *ᵥ Function.extend (Subtype.val : BondOn S κ → _) v 0) r‖ ^ 2 := by
  have hP := isStarProjection_multiscaleLandauProjection' S U Q' a (L := L) (k := k) (Ω := Ω)
  rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective]
  generalize Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ) v 0 = u
  refine (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
    ((torusDiffMatrix U).submatrix id Subtype.val) (covariantCurlMatrix (Pi.single · 1) U) Q
    (fun r : LevelBond S L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
    hP.isSelfAdjoint hP.isIdempotentElem.eq u)).trans ?_
  have hR := Matrix.sum_norm_sq_mulVec_le_of_isStarProjection hP
    (((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ u)
  have he : ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
      ‖(((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ u) x‖ ^ 2 ≤
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ u) x‖ ^ 2 :=
    calc ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S},
          ‖(((torusDiffMatrix U).submatrix id Subtype.val)ᴴ *ᵥ u) x‖ ^ 2
        = ∑ x : {x : (ι → ZMod n) × κ // x.1 ∈ S}, ‖((torusDiffMatrix U)ᴴ *ᵥ u) x.1‖ ^ 2 := rfl
      _ = ∑ x ∈ univ.filter (fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S),
          ‖((torusDiffMatrix U)ᴴ *ᵥ u) x‖ ^ 2 :=
        (Finset.sum_subtype (univ.filter fun x : (ι → ZMod n) × κ ↦ x.1 ∈ S) (fun x ↦ by simp)
          (fun x ↦ ‖((torusDiffMatrix U)ᴴ *ᵥ u) x‖ ^ 2)).symm
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x ↦ sq_nonneg _
  linarith

end Energy

section Lift

variable [LinearOrder ι]

/-- **The exact column of a bond meeting `S` lives on the links of `S`**, for `S ⊇ Ω₁`: a nonzero
`J_c(x, μ)` has `x ∈ S` or `x + e_μ ∈ S`. -/
theorem mem_or_add_single_mem_of_liftExactProfile_ne_zero (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S) (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    (hc : c.1.1.2 ∈ S ∨ c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n) ∈ S)
    {μ : ι} {x : ι → ZMod n} (h : liftExactProfile c μ x ≠ 0) :
    x ∈ S ∨ x + Pi.single μ 1 ∈ S := by
  rcases liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero c h with hp | ⟨r, hr, -, hp⟩
  · by_cases hc0 : (c.1.1.1 : ℕ) = 0
    · have hμ : μ = c.1.2 := by
        by_contra hne
        exact hp (liftProfile_of_ne c hne x)
      have he := eq_base_of_liftProfile_ne_zero_of_level_zero hgeom c hc0 hp
      rw [hc0, pow_zero, one_smul] at hc
      rw [he, hμ]
      exact hc
    · rcases layer_eq_or_layer_eq_of_liftProfile_ne_zero hgeom c hp with hl | hl
      · exact Or.inl (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
      · exact Or.inr (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
  · rcases layer_eq_or_layer_eq_of_liftProfile_ne_zero hgeom r hp with hl | hl
    · exact Or.inl (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
    · exact Or.inr (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))

/-- **The framed exact lift off the links of `S`**: for `S ⊇ Ω₁`, the entry of `J` at a link with
no end point in `S` vanishes in the column of every bond meeting `S`, at every choice of gauges. -/
theorem framedLiftMatrix_apply_eq_zero_of_not_mem {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (hc : c.1.1.1.2 ∈ S ∨
      c.1.1.1.2 + (L ^ (c.1.1.1.1 : ℕ)) • (Pi.single c.1.1.2 1 : ι → ZMod n) ∈ S)
    {x : ι → ZMod n} {μ : ι} (hx : x ∉ S) (ht : x + Pi.single μ 1 ∉ S) (i : κ) :
    framedLiftMatrix g ((x, μ), i) c = 0 := by
  have h0 : liftExactProfile c.1 μ x = 0 := by
    by_contra h
    rcases mem_or_add_single_mem_of_liftExactProfile_ne_zero hgeom hS c.1 hc h with h' | h'
    · exact hx h'
    · exact ht h'
  have hv : ∀ v : ((ι → ZMod n) × ι) × κ → ℂ, (∀ j, v ((x, μ), j) = 0) →
      euclideanField v (x, μ) = 0 := fun v hv0 ↦ by
    ext j
    simp [euclideanField, hv0]
  simp only [framedLiftMatrix, of_apply, gaugeField]
  rw [hv _ fun j ↦ by simp [h0], map_zero]
  simp

/-- **The framed exact lift of data on the bonds of `S` lives on the links of `S`**: for
`S ⊇ Ω₁` and an inclusion `e` of the bonds of `S` (with their colours) into those of the torus,
`J (e_* z)` vanishes at every link with no end point in `S`, `e_* z` the extension of `z` by `0`. -/
theorem framedLiftMatrix_mulVec_extend_eq_zero_of_not_mem {κ : Type*} [Fintype κ]
    [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he : ∀ q, (e q).1.1 = q.1.1) (z : LevelBond S L k Ω × κ → ℂ)
    {l : ((ι → ZMod n) × ι) × κ} (hl : ¬ (l.1.1 ∈ S ∨ l.1.1 + Pi.single l.1.2 1 ∈ S)) :
    (framedLiftMatrix g *ᵥ Function.extend e z 0) l = 0 := by
  simp only [mulVec, dotProduct]
  refine sum_eq_zero fun q _ ↦ ?_
  by_cases hq : ∃ q', e q' = q
  · obtain ⟨q', rfl⟩ := hq
    have hc : (e q').1.1.1.2 ∈ S ∨
        (e q').1.1.1.2 + (L ^ ((e q').1.1.1.1 : ℕ)) • (Pi.single (e q').1.1.2 1 : ι → ZMod n) ∈
          S := by
      rw [he q']
      exact q'.1.2.2.2.2.2
    have h0 : framedLiftMatrix g l (e q') = 0 :=
      framedLiftMatrix_apply_eq_zero_of_not_mem hgeom hS g (e q') hc (x := l.1.1) (μ := l.1.2)
        (fun h ↦ hl (Or.inl h)) (fun h ↦ hl (Or.inr h)) l.2
    rw [h0, zero_mul]
  · rw [Function.extend_apply' _ _ _ hq, Pi.zero_apply, mul_zero]

/-- **The covariant line sums of `S` on the framed exact lift of data on the bonds of `S`** are
those of the torus on the extension of the data by `0`, read at the bonds of `S`: for `S ⊇ Ω₁` and
an inclusion `e` of the bonds of `S` (with their colours) into those of the torus,
`(Q_S(U) J_S) z = ((Q(U) J) (e_* z)) ∘ e`, `J_S` the columns of `J` at the bonds of `S` and the
rows at the links of `S`. -/
theorem levelLineSumMatrix_submatrix_mul_framedLiftMatrix_submatrix_mulVec {κ : Type*}
    [Fintype κ] [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he₁ : ∀ q, (e q).1.1 = q.1.1) (he₂ : ∀ q, (e q).2 = q.2) (z : LevelBond S L k Ω × κ → ℂ) :
    ((levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) *
        (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e) *ᵥ z =
      fun q ↦ ((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ
        Function.extend e z 0) (e q) := by
  have hinj : Function.Injective e := fun q q' h ↦ Prod.ext (Subtype.ext
    ((he₁ q).symm.trans ((congrArg (fun r ↦ r.1.1) h).trans (he₁ q'))))
    ((he₂ q).symm.trans ((congrArg Prod.snd h).trans (he₂ q')))
  have hY : (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z =
      fun i ↦ (framedLiftMatrix g *ᵥ Function.extend e z 0) i.1 := by
    funext i
    simp only [mulVec, dotProduct, submatrix_apply]
    exact (sum_extend_zero hinj z (fun q w ↦ framedLiftMatrix g i.1 q * w)
      fun _ ↦ mul_zero _).symm
  have key : ∀ f : ((ι → ZMod n) × ι) × κ → ℂ,
      (∀ l, ¬ (l.1.1 ∈ S ∨ l.1.1 + Pi.single l.1.2 1 ∈ S) → f l = 0) →
      ∑ i : BondOn S κ, f i.1 = ∑ l, f l := fun f hf ↦ by
    rw [← Finset.sum_subtype (univ.filter fun l : ((ι → ZMod n) × ι) × κ ↦
        l.1.1 ∈ S ∨ l.1.1 + Pi.single l.1.2 1 ∈ S) (fun l ↦ by simp) f,
      Finset.sum_filter_of_ne fun l _ h ↦ by_contra fun hl ↦ h (hf l hl)]
  rw [← mulVec_mulVec, hY, ← mulVec_mulVec]
  funext q
  refine (key (fun l ↦ levelLineSumMatrix S o L k Ω U q l *
      (framedLiftMatrix g *ᵥ Function.extend e z 0) l) fun l hl ↦ ?_).trans
    (sum_congr rfl fun l _ ↦ ?_)
  · simp only [framedLiftMatrix_mulVec_extend_eq_zero_of_not_mem hgeom hS g e he₁ z hl, mul_zero]
  · have h₁ := he₁ q
    have h₂ := he₂ q
    simp only [levelLineSumMatrix, LinearMap.toMatrix'_apply, LinearMap.coe_mk, AddHom.coe_mk,
      h₁, h₂]

/-- **The framed exact lift of data on the bonds of `S`, read on the links of `S` and extended by
`0`, is the lift of the extended data**: for `S ⊇ Ω₁` and an inclusion `e` of the bonds of `S`
(with their colours), `ext (J_S z) = J (e_* z)`. -/
theorem extend_val_framedLiftMatrix_submatrix_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he : Function.Injective e) (he₁ : ∀ q, (e q).1.1 = q.1.1)
    (z : LevelBond S L k Ω × κ → ℂ) :
    Function.extend (Subtype.val : BondOn S κ → ((ι → ZMod n) × ι) × κ)
        ((framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z) 0 =
      framedLiftMatrix g *ᵥ Function.extend e z 0 := by
  funext l
  by_cases hl : l.1.1 ∈ S ∨ l.1.1 + Pi.single l.1.2 1 ∈ S
  · have h := Subtype.val_injective.extend_apply
      ((framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z) 0
      (⟨l, hl⟩ : BondOn S κ)
    refine h.trans ?_
    simp only [mulVec, dotProduct, submatrix_apply]
    exact (sum_extend_zero he z (fun q w ↦ framedLiftMatrix g l q * w)
      fun _ ↦ mul_zero _).symm
  · rw [Function.extend_apply' _ _ _ fun ⟨i, hi⟩ ↦ hl (hi ▸ i.2),
      framedLiftMatrix_mulVec_extend_eq_zero_of_not_mem hgeom hS g e he₁ z hl, Pi.zero_apply]

/-- **The framed exact lift is an approximate right inverse of the line sums of `S`**: if `J` is
one of the line sums of the torus in the weighted norm `∑ m^{-(d+4)} ‖·‖²` with constant `δ₁`,
then `J_S` (its columns at the bonds of `S`, rows at the links of `S`) is one of the line sums of
`S` with the same constant, for `S ⊇ Ω₁` and an inclusion `e` of the bonds of `S`. -/
theorem sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_on_sub_sq_le {κ : Type*}
    [Fintype κ] [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he₁ : ∀ q, (e q).1.1 = q.1.1) (he₂ : ∀ q, (e q).2 = q.2) {δ₁ : ℝ}
    (hJ : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ z - z) q‖ ^ 2 ≤
      δ₁ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2)
    (z : LevelBond S L k Ω × κ → ℂ) :
    ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
      ‖(((levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) *
          (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e) *ᵥ z - z) q‖ ^ 2 ≤
      δ₁ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hinj : Function.Injective e := fun q q' h ↦ Prod.ext (Subtype.ext
    ((he₁ q).symm.trans ((congrArg (fun r ↦ r.1.1) h).trans (he₁ q'))))
    ((he₂ q).symm.trans ((congrArg Prod.snd h).trans (he₂ q')))
  have hlev : ∀ q, (((L : ℝ) ^ ((e q).1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ =
      (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ := fun q ↦ by rw [he₁ q]
  obtain ⟨X, hX⟩ : ∃ X : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      X = (levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ Function.extend e z 0 -
        Function.extend e z 0 := ⟨_, rfl⟩
  have hterm : ∀ q, ((((levelLineSumMatrix S o L k Ω U).submatrix id
      (Subtype.val : BondOn S κ → _) * (framedLiftMatrix g).submatrix
        (Subtype.val : BondOn S κ → _) e) *ᵥ z - z) q) = X (e q) := fun q ↦ by
    rw [levelLineSumMatrix_submatrix_mul_framedLiftMatrix_submatrix_mulVec hgeom hS o U g e he₁ he₂
      z, hX]
    simp only [Pi.sub_apply, hinj.extend_apply]
  calc ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _) *
          (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e) *ᵥ z - z) q‖ ^ 2
      = ∑ q, (((L : ℝ) ^ ((e q).1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖X (e q)‖ ^ 2 :=
        sum_congr rfl fun q _ ↦ by rw [hterm q, hlev q]
    _ = ∑ q ∈ univ.map ⟨e, hinj⟩,
          (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖X q‖ ^ 2 :=
        (sum_map univ ⟨e, hinj⟩ fun q ↦
          (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖X q‖ ^ 2).symm
    _ ≤ ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖X q‖ ^ 2 :=
        sum_le_univ_sum_of_nonneg fun q ↦ by positivity
    _ ≤ δ₁ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖Function.extend e z 0 q‖ ^ 2 := by rw [hX]; exact hJ _
    _ = _ := by
        rw [sum_mul_norm_sq_extend hinj
          (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
            (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) z]
        exact congrArg (δ₁ ^ 2 * ·) (sum_congr rfl fun q _ ↦ by rw [hlev q])

/-- **The curl and divergence energies of the framed exact lift** (the first two parts of
`re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_mulVec_le`, under its hypotheses):
`½ ‖C J z‖² + ‖Dᴴ J z‖² ≤ (2 + d) · 2 (C_♭ + C_η) ∑_q m_q^{-(d+4)} ‖z_q‖²`. -/
theorem sum_norm_curl_add_div_framedLiftMatrix_mulVec_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (hgeom : IsMultiscaleGeometry L k Ω) (h2n : 2 * L ^ k ≤ n)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} {η₀ : ℝ}
    (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (hclose : ∀ c x μ ν, liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ η c)
    (z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ) :
    1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ (framedLiftMatrix g *ᵥ z)) p‖ ^ 2 +
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ (framedLiftMatrix g *ᵥ z)) x‖ ^ 2 ≤
      (2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
          (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
            (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
          Fintype.card ι * η₀ ^ 2 * (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
            (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) *
          ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ((ι → ZMod n) × ι) × κ → ℂ, A = framedLiftMatrix g *ᵥ z := ⟨_, rfl⟩
  have hGle := sum_norm_transport_framedLiftMatrix_mulVec_sub_sq_le hgeom h2n U g hη₀ hclose z
  rw [← hA] at hGle ⊢
  obtain ⟨F, hF⟩ : ∃ F : (ι → ZMod n) → ι → ι → ℝ, ∀ x μ ν, F x μ ν =
      ‖(U ⟨x, μ⟩ : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (euclideanField A (x + Pi.single μ 1, ν)) - euclideanField A (x, ν)‖ ^ 2 :=
    ⟨_, fun _ _ _ ↦ rfl⟩
  have hC := sum_norm_covariantCurlMatrix_mulVec_sq_le_four_mul U A
  have hD := sum_norm_conjTranspose_torusDiffMatrix_mulVec_sq_le_card_mul U A
  simp only [← hF] at hC hD hGle
  have hdiag : ∑ x : ι → ZMod n, ∑ μ : ι, F x μ μ ≤
      ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν :=
    sum_le_sum fun x _ ↦ sum_le_sum fun μ _ ↦
      single_le_sum (fun ν _ ↦ by rw [hF]; positivity) (mem_univ μ)
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  calc 1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ A) p‖ ^ 2 +
        ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ A) x‖ ^ 2
      ≤ 1 / 2 * (4 * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν) +
          Fintype.card ι * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν :=
        add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num))
          (hD.trans (mul_le_mul_of_nonneg_left hdiag hd0))
    _ = (2 + Fintype.card ι) * ∑ x : ι → ZMod n, ∑ μ : ι, ∑ ν : ι, F x μ ν := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hGle (by positivity)).trans_eq (by ring)

/-- **The energy of the framed exact lift on `S`**: for `S ⊇ Ω₁`, if `J` is an approximate right
inverse of the line sums of the torus with constant `δ₁` and curl and divergence energies at most
`C_E ∑ m^{-(d+4)} ‖z‖²`, and the rows `Q` of `S` are within `δ₂` of `W Q_S(U)` on the range of
`J_S` (`W` preserving the weighted norm), then `Re ⟨J_S z, T_S J_S z⟩ ≤ (C_E + a (1 + δ₁ + δ₂)²)
∑ m^{-(d+4)} ‖z‖²`, `T_S` the operator of the `1`-forms of `S` with the rows `Q`. -/
theorem re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_on_le {κ : Type*}
    [Fintype κ] [DecidableEq κ] (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he₁ : ∀ q, (e q).1.1 = q.1.1) (he₂ : ∀ q, (e q).2 = q.2)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ)
    (hWω : ∀ y : LevelBond S L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {δ₁ δ₂ CE : ℝ} (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (hJ : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((levelLineSumMatrix univ o L k Ω U * framedLiftMatrix g) *ᵥ z - z) q‖ ^ 2 ≤
      δ₁ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2)
    (hE : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      1 / 2 * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1) U *ᵥ (framedLiftMatrix g *ᵥ z)) p‖ ^ 2 +
          ∑ x, ‖((torusDiffMatrix U)ᴴ *ᵥ (framedLiftMatrix g *ᵥ z)) x‖ ^ 2 ≤
        CE * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2)
    (hQ : ∀ z : LevelBond S L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((Q.submatrix id (Subtype.val : BondOn S κ → _) -
            W * (levelLineSumMatrix S o L k Ω U).submatrix id (Subtype.val : BondOn S κ → _)) *
            (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e) *ᵥ z) q‖ ^ 2 ≤
        δ₂ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2)
    (z : LevelBond S L k Ω × κ → ℂ) :
    RCLike.re (star ((framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z) ⬝ᵥ
        (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ
          ((framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z))) ≤
      (CE + a * (1 + δ₁ + δ₂) ^ 2) *
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
  have hinj : Function.Injective e := fun q q' h ↦ Prod.ext (Subtype.ext
    ((he₁ q).symm.trans ((congrArg (fun r ↦ r.1.1) h).trans (he₁ q'))))
    ((he₂ q).symm.trans ((congrArg Prod.snd h).trans (he₂ q')))
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  have hω : ∀ q : LevelBond S L k Ω × κ,
      0 < (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ := fun q ↦ by positivity
  have h1 := re_star_dotProduct_multiscaleOneFormOperator_le_of_extend S U Q' Q a
    ((framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z)
  rw [extend_val_framedLiftMatrix_submatrix_mulVec hgeom hS g e hinj he₁ z] at h1
  have h2 := hE (Function.extend e z 0)
  have hext : ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
      ‖Function.extend e z 0 q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 := by
    rw [sum_mul_norm_sq_extend hinj
      (fun q : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ ↦
        (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹) z]
    exact sum_congr rfl fun q _ ↦ by rw [he₁ q]
  have hQv : Q *ᵥ (framedLiftMatrix g *ᵥ Function.extend e z 0) =
      (Q.submatrix id (Subtype.val : BondOn S κ → _) *
        (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e) *ᵥ z := by
    rw [← mulVec_mulVec, ← extend_val_framedLiftMatrix_submatrix_mulVec hgeom hS g e hinj he₁ z]
    generalize (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e *ᵥ z = w
    funext r
    simp only [mulVec, dotProduct, submatrix_apply, id]
    exact sum_extend_zero Subtype.val_injective w (fun x c ↦ Q r x * c) fun _ ↦ mul_zero _
  have h4 := Matrix.sum_mul_norm_mul_mulVec_sq_le_of_model
    (ω := fun q : LevelBond S L k Ω × κ ↦ (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹)
    hω hWω hδ₁ hδ₂
    (sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_on_sub_sq_le hgeom hS o U g e he₁ he₂ hJ)
    hQ z
  have hterm : ∑ r, levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
      ‖(Q *ᵥ (framedLiftMatrix g *ᵥ Function.extend e z 0)) r‖ ^ 2 =
        a * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
          ‖((Q.submatrix id (Subtype.val : BondOn S κ → _) *
            (framedLiftMatrix g).submatrix (Subtype.val : BondOn S κ → _) e) *ᵥ z) q‖ ^ 2 := by
    rw [hQv, mul_sum]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [levelBondWeight, div_eq_mul_inv, mul_assoc]
  rw [hterm] at h1
  rw [hext] at h2
  refine h1.trans ((add_le_add h2 (mul_le_mul_of_nonneg_left h4 ha)).trans_eq ?_)
  ring

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The exact right inverse of the line sums of `S` at a background, with its energy** (the
form of `exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_le` on a set
`S ⊇ Ω₁`, REDUCTION to the same comparison of the rows with `W Q_S(U)` on the range of `J_S`,
read on the bonds and links of `S`): under the hypotheses of that theorem on the framed exact lift
of the torus, the rows `Q` of `S` have a right inverse `T` on the links of `S` with
`Re ⟨T y, T_S T y⟩ ≤ (C_E + a (1 + δ₁ + δ₂)²) (1 - δ₁ - δ₂)⁻² ∑ m^{-(d+4)} ‖y‖²`, `T_S` the
operator of the `1`-forms of `S` (T. Bałaban, CMP 99 (1985), 389, p. 417: the operators of `Ω₀` act
on its links). -/
theorem exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_on_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (h2n : 2 * L ^ k ≤ n) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he₁ : ∀ q, (e q).1.1 = q.1.1) (he₂ : ∀ q, (e q).2 = q.2)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ι → ZMod n)
    (R : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℕ) (hRn : ∀ c, R c ≤ n)
    {η : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → ℝ} (hη : ∀ c, 0 ≤ η c) {η₀ : ℝ}
    (hη₀0 : 0 ≤ η₀) (hη₀ : ∀ c, (L : ℝ) ^ (c.1.1.1 : ℕ) * η c ≤ η₀)
    (hV : ∀ c (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b c ν).val < R c) →
      (z μ - b c μ).val + 1 < R c →
      ‖((gaugeLink (g c) U ⟨z, μ⟩ : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ η c)
    (hbox : ∀ (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (t : ℕ),
      blockCorner L c'.1.1.1 x = c'.1.1.2 → t < L ^ (c'.1.1.1 : ℕ) →
      (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
        ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
          liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
      ∀ ν, (c'.1.1.2 ν - b c ν).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤ R c)
    (hclose : ∀ c x μ ν, liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤ η c)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ) (hWW : W * Wᴴ = 1)
    (hWω : ∀ y : LevelBond S L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) * η₀ *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) * η₀)))
    (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1)
    (hQ : ∀ z : LevelBond S L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((Q.submatrix id (Subtype.val : BondOn S κ → _) -
            W * (levelLineSumMatrix S o L k Ω U).submatrix id
              (Subtype.val : BondOn S κ → _)) *
            (framedLiftMatrix g).submatrix Subtype.val e) *ᵥ z) q‖ ^ 2 ≤
        δ₂ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2) :
    ∃ T : Matrix (BondOn S κ) (LevelBond S L k Ω × κ) ℂ,
      Q.submatrix id (Subtype.val : BondOn S κ → _) * T = 1 ∧
        ∀ y : LevelBond S L k Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * η₀ ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hδ₁0 : 0 ≤ δ₁ := hδ₁ ▸ Real.sqrt_nonneg _
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 hgeom.one_le
  have hω : ∀ q : LevelBond S L k Ω × κ,
      0 < (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ := fun q ↦ by positivity
  have hJ : ∀ z : LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖((levelLineSumMatrix (κ := κ) univ o L k Ω U * framedLiftMatrix g) *ᵥ z - z) q‖ ^ 2 ≤
      δ₁ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2 :=
    fun z ↦ by
      rw [hδ₁, Real.sq_sqrt (by positivity)]
      exact sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_mulVec_sub_sq_le ho ho' hgeom hϱ
        hϱ₂ hsep U g b R hRn hη hη₀0 hη₀ hV hbox z
  exact Matrix.exists_mul_eq_one_and_re_star_dotProduct_mulVec_le_of_model
    (ω := fun q : LevelBond S L k Ω × κ ↦ (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹)
    (M := multiscaleOneFormOperator S L k Ω U Q' Q a) hω hWW hWω hδ₁0 hδ₂ hδ
    (sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_on_sub_sq_le hgeom hS o U g e he₁ he₂ hJ)
    hQ (by positivity)
    (re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_on_le hgeom hS o U g e he₁ he₂
      Q' Q ha W hWω hδ₁0 hδ₂ hJ
      (sum_norm_curl_add_div_framedLiftMatrix_mulVec_le hgeom h2n U g hη₀ hclose) hQ)

attribute [local instance] instDecidableEqLevelBondRows in
/-- **The exact right inverse of the line sums of `S` at a background with small plaquettes** (the
form of `exists_mul_eq_one_and_re_multiscaleOneFormOperator_le_of_plaquette` on a set `S ⊇ Ω₁`,
REDUCTION to the comparison of the rows of `S` with `W Q_S(U)` on the range of the restricted framed
lift `J_S` of every choice of gauges): the gauges and boxes of the exact columns are those of the
torus, and `exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_on_le` applies; the
right inverse lives on the links of `S` with the energy bound of the torus for the operator of
`S`. -/
theorem exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette {κ : Type*}
    [Fintype κ] [DecidableEq κ] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (e : LevelBond S L k Ω × κ → LevelBond (univ : Finset (ι → ZMod n)) L k Ω × κ)
    (he₁ : ∀ q, (e q).1.1 = q.1.1) (he₂ : ∀ q, (e q).2 = q.2) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ) (hϱ₂ : 4 * Fintype.card ι * L ≤ ϱ)
    (hϱ₃ : 2 * (Fintype.card ι * (6 * (L : ℝ) + 1)) * L ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p :
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    (hn : 12 * L ^ (k + 1) + 2 ≤ n)
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    {a : ℝ} (ha : 0 ≤ a)
    (W : Matrix (LevelBond S L k Ω × κ) (LevelBond S L k Ω × κ) ℂ) (hWW : W * Wᴴ = 1)
    (hWω : ∀ y : LevelBond S L k Ω × κ → ℂ,
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖(W *ᵥ y) q‖ ^ 2 =
        ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2)
    {δ₁ δ₂ : ℝ}
    (hδ₁ : δ₁ = √(((Fintype.card ι + 1) * (L : ℝ) ^ (Fintype.card ι + 2) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) *
          (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι))) *
        ((Fintype.card ι + 1) * L * (1 + L) *
          (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)) *
          (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀))))
    (hδ₂ : 0 ≤ δ₂) (hδ : δ₁ + δ₂ < 1)
    (hQ : ∀ (g : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → (ι → ZMod n) →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) (z : LevelBond S L k Ω × κ → ℂ),
      ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ *
        ‖(((Q.submatrix id (Subtype.val : BondOn S κ → _) -
            W * (levelLineSumMatrix S o L k Ω U).submatrix id
              (Subtype.val : BondOn S κ → _)) *
            (framedLiftMatrix g).submatrix Subtype.val e) *ᵥ z) q‖ ^ 2 ≤
        δ₂ ^ 2 * ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖z q‖ ^ 2) :
    ∃ T : Matrix (BondOn S κ) (LevelBond S L k Ω × κ) ℂ,
      Q.submatrix id (Subtype.val : BondOn S κ → _) * T = 1 ∧
        ∀ y : LevelBond S L k Ω × κ → ℂ,
          RCLike.re (star (T *ᵥ y) ⬝ᵥ
              (multiscaleOneFormOperator S L k Ω U Q' Q a *ᵥ (T *ᵥ y))) ≤
            ((2 + Fintype.card ι) * (2 * (8 * (Fintype.card ι *
                (2 * 73 ^ 2 * 16 ^ (Fintype.card ι - 1) + 1152 * 16 ^ (Fintype.card ι - 2))) *
                  (1 + 2 * 6 ^ Fintype.card ι * 12 ^ Fintype.card ι) +
                Fintype.card ι * (14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀) ^ 2 *
                  (2 * 6 ^ Fintype.card ι * (1 + 2 * 6 ^ Fintype.card ι)) *
                  (12 ^ Fintype.card ι * (1 + 12 ^ Fintype.card ι)))) +
              a * (1 + δ₁ + δ₂) ^ 2) * ((1 - (δ₁ + δ₂))⁻¹) ^ 2 *
            ∑ q, (((L : ℝ) ^ (q.1.1.1.1 : ℕ)) ^ (Fintype.card ι + 4))⁻¹ * ‖y q‖ ^ 2 := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
  have hd0 : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hϱ₁ : 2 * Fintype.card ι * ((L : ℝ) + 2) ≤ ϱ := by linarith
  have hRn : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 ≤ n := fun c ↦ by
    have hck : (c.1.1.1 : ℕ) + 1 ≤ k + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 c.1.1.1.2)
    have := Nat.pow_le_pow_right hL hck
    omega
  have h2n : 2 * L ^ k ≤ n := by
    have := Nat.pow_le_pow_right hL (Nat.le_add_right k 1)
    omega
  -- a site of the layer of the bond in its blocks, and the box at the explicit corner
  choose w hw hwl using fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    (show ∃ w : ι → ZMod n, (w = c.1.1.2 ∨
        w = c.1.1.2 + (L ^ (c.1.1.1 : ℕ)) • (Pi.single c.1.2 1 : ι → ZMod n)) ∧
        layer k Ω w = c.1.1.1 from by
      obtain ⟨-, -, -, hlayc, -⟩ := c.2
      rcases hlayc with h | h
      · exact ⟨_, Or.inl rfl, h⟩
      · exact ⟨_, Or.inr rfl, h⟩)
  have hb := fun c ↦
    box_of_layer_of_reads_liftProfile_ne_zero hgeom hϱ₁ hϱ₂ hϱ₃ hsep c (hRn c) (hw c) (hwl c)
  choose g hg using fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
    exists_gaugeTransform_norm_sub_one_le_of_box hgeom ho ho' hκ₀ hU (hRn c)
      (fun ν ↦ w c ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n)) (hb c).1
  have hη : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      0 ≤ (Fintype.card ι : ℝ) * ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
        ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) := fun c ↦ by positivity
  have hη₀ : ∀ c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω,
      (L : ℝ) ^ (c.1.1.1 : ℕ) * ((Fintype.card ι : ℝ) *
        ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)) ≤
        14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀ := fun c ↦ by
    have hm1 : (1 : ℝ) ≤ (L : ℝ) ^ (c.1.1.1 : ℕ) := one_le_pow₀ hL1
    have hm0 : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) := by positivity
    have hcast : ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) =
        12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2 := by
      push_cast
      rw [pow_succ]
    have hkey : (L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) ≤
        14 * L * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 := by
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hL1) hm0.le) hm0.le,
        mul_nonneg hm0.le (sub_nonneg.2 hm1)]
    have hfrac : (L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
        (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹ ≤ 14 * L := by
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      exact hkey
    rw [hcast]
    calc (L : ℝ) ^ (c.1.1.1 : ℕ) * ((Fintype.card ι : ℝ) *
          (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
            ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2))
        = (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * κ₀ *
          ((L : ℝ) ^ (c.1.1.1 : ℕ) * (12 * ((L : ℝ) ^ (c.1.1.1 : ℕ) * L) + 2) *
            (((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2)⁻¹) := by
          rw [div_eq_mul_inv]
          ring
      _ ≤ (Fintype.card ι : ℝ) * (L : ℝ) ^ 2 * κ₀ * (14 * L) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = 14 * Fintype.card ι * (L : ℝ) ^ 3 * κ₀ := by ring
  -- the closeness at the base sites of the exact columns, from the support conjunct
  have hclose : ∀ (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (x : ι → ZMod n) (μ ν : ι),
      liftExactProfile c ν x ≠ 0 →
      ‖((gaugeLink (g c) U ⟨x, μ⟩ : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        (Fintype.card ι : ℝ) * ((12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2 : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2) := fun c x μ ν hx ↦ by
    have hs := (hb c).2.2 ν x (liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero c hx)
    exact hg c x μ (fun ν' ↦ (Nat.lt_add_of_pos_right (by norm_num)).trans_le (hs ν'))
      ((Nat.add_lt_add_left (by norm_num) _).trans_le (hs μ))
  exact exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_on_le ho ho' hgeom hS
    h2n hϱ hϱ₂ hsep U g e he₁ he₂ (fun c ν ↦ w c ν - ((6 * L ^ ((c.1.1.1 : ℕ) + 1) : ℕ) : ZMod n))
    (fun c ↦ 12 * L ^ ((c.1.1.1 : ℕ) + 1) + 2) hRn hη (by positivity) hη₀ (fun c ↦ hg c)
    (fun c c' ↦ (hb c).2.1 c') hclose Q' Q ha W hWW hWω hδ₁ hδ₂ hδ (hQ g)

end Lift

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_le_of_extend'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_le_of_extend

/-- info:
'LatticeGauge.Multiscale.mem_or_add_single_mem_of_liftExactProfile_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mem_or_add_single_mem_of_liftExactProfile_ne_zero

/-- info:
'LatticeGauge.Multiscale.framedLiftMatrix_apply_eq_zero_of_not_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.framedLiftMatrix_apply_eq_zero_of_not_mem

/-- info:
'LatticeGauge.Multiscale.framedLiftMatrix_mulVec_extend_eq_zero_of_not_mem'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.framedLiftMatrix_mulVec_extend_eq_zero_of_not_mem

/-- info:
'LatticeGauge.Multiscale.levelLineSumMatrix_submatrix_mul_framedLiftMatrix_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.levelLineSumMatrix_submatrix_mul_framedLiftMatrix_submatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.extend_val_framedLiftMatrix_submatrix_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.extend_val_framedLiftMatrix_submatrix_mulVec

/-- info:
'LatticeGauge.Multiscale.sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_on_sub_sq_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_mul_norm_levelLineSumMatrix_mul_framedLiftMatrix_on_sub_sq_le

/-- info:
'LatticeGauge.Multiscale.sum_norm_curl_add_div_framedLiftMatrix_mulVec_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.sum_norm_curl_add_div_framedLiftMatrix_mulVec_le

/-- info:
'LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_on_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.re_star_dotProduct_multiscaleOneFormOperator_framedLiftMatrix_on_le

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_on_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_star_dotProduct_multiscaleOneFormOperator_on_le

/-- info:
'LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_mul_eq_one_and_re_multiscaleOneFormOperator_on_le_of_plaquette
