/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.AxialCoercive

/-!
# Exponential decay of the abelian background field in axial gauge

On the torus `(ℤ/LN)^ι` (`d = #ι`) blocked to `(ℤ/N)^ι`, the minimiser `h_B` of `‖curl A‖²` over
the fields in axial gauge with block average `B` (`axialMinimizer`, `isLeast_blockForm`) has a
kernel decaying exponentially in the distance, with constants depending on `d` and `L` only.

* Entries: the coefficient of a link in a path sum is at most the length of the path and vanishes
  beyond it (`abs_pathSum_single_le`, `torusDist_le_of_pathSum_single_ne_zero`); hence the entries
  of `T = Q ∘ E` are at most `2 d L + 3 L` and vanish beyond `2 d L + 2 L` from the centre of the
  block (`abs_axialBlockAverage_apply_le`, `torusDist_le_of_axialBlockAverage_apply_ne_zero`), those
  of `D = curl ∘ E` at most `4` within distance `1`, and the axial-gauge form `Dᵀ D + Tᵀ T`
  (`axialForm`) has bounded entries and finite range (`abs_axialForm_apply_le`,
  `axialForm_apply_eq_zero`), uniformly in the torus size.
* Counting: the balls of the torus, the plaquettes and the block centres near a site, and the
  exponential sums over the axial links and the coarse links, are bounded uniformly in the torus
  size (`card_filter_torusDist_plaquette_le`, `card_filter_torusDist_center_le`,
  `sum_exp_neg_mul_torusDist_axialLink_le`, `sum_exp_neg_mul_torusDist_center_le`).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Coefficients

variable {M : ℕ} [NeZero M]

omit [NeZero M] in
/-- The coefficient of a link in a path sum is at most the length of the path. -/
theorem abs_pathSum_single_le (ℓ : LatticeLink (ι → ZMod M) ι) (x : ι → ZMod M)
    (w : List (ι × Bool)) :
    |pathSum (Pi.single · 1) (Pi.single ℓ 1) x w| ≤ w.length := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [pathSum_cons, List.length_cons]
    have h1 : |(if s.2 then (Pi.single ℓ 1 : LatticeLink (ι → ZMod M) ι → ℝ) ⟨x, s.1⟩ else
        -(Pi.single ℓ 1 : LatticeLink (ι → ZMod M) ι → ℝ) ⟨x - Pi.single s.1 1, s.1⟩)| ≤ 1 := by
      split_ifs <;> simp only [abs_neg, Pi.single_apply] <;> split_ifs <;> simp
    have h2 := ih (stepTarget (Pi.single · 1) x s)
    push_cast
    linarith [abs_add_le (if s.2 then (Pi.single ℓ 1 : LatticeLink (ι → ZMod M) ι → ℝ) ⟨x, s.1⟩
      else -(Pi.single ℓ 1 : LatticeLink (ι → ZMod M) ι → ℝ) ⟨x - Pi.single s.1 1, s.1⟩)
      (pathSum (Pi.single · 1) (Pi.single ℓ 1) (stepTarget (Pi.single · 1) x s) w)]

/-- A link with a nonzero coefficient in a path sum is within the length of the path from its
start. -/
theorem torusDist_le_of_pathSum_single_ne_zero {ℓ : LatticeLink (ι → ZMod M) ι}
    {x : ι → ZMod M} {w : List (ι × Bool)}
    (h : pathSum (Pi.single · 1) (Pi.single ℓ 1) x w ≠ 0) : torusDist ℓ.site x ≤ w.length := by
  induction w generalizing x with
  | nil => simp at h
  | cons s w ih =>
    rw [pathSum_cons] at h
    rw [List.length_cons]
    push_cast
    by_cases h2 : pathSum (Pi.single · 1) (Pi.single ℓ 1) (stepTarget (Pi.single · 1) x s) w = 0
    · rw [h2, add_zero] at h
      have hw : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
      obtain ⟨μ, _ | _⟩ := s
      · simp only [Bool.false_eq_true, ↓reduceIte, neg_ne_zero, Pi.single_apply, ne_eq,
          ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
        rw [← h]
        have := torusDist_stepTarget_le x (μ, false)
        simp only [stepTarget, Bool.false_eq_true, ↓reduceIte] at this
        linarith
      · simp only [↓reduceIte, Pi.single_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
          imp_false, not_not] at h
        rw [← h, torusDist_self]
        linarith
    · have := ih h2
      have hd := torusDist_stepTarget_le x s
      linarith [torusDist_triangle ℓ.site (stepTarget (Pi.single · 1) x s) x]

end Coefficients

section Entries

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

theorem axialExtend_single (a : AxialLink L N o) :
    axialExtend L N o (Pi.single a 1) = Pi.single a.1 1 := by
  funext l
  simp only [axialExtend, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [Pi.single_apply, ite_eq_right_iff.2]
    rintro rfl
    exact absurd h a.2
  · rw [Pi.single_apply, Pi.single_apply]
    simp only [Subtype.ext_iff]

/-- The entries of the axial block average: the block average of the indicator of the link. -/
theorem axialBlockAverage_apply (c : LatticeLink (ι → ZMod N) ι) (a : AxialLink L N o) :
    axialBlockAverage L N o c a = torusBlockAverage L N (Pi.single a.1 1) c := by
  have := congrFun (axialBlockAverage_mulVec (L := L) (N := N) (o := o) (Pi.single a 1)) c
  rwa [mulVec_single_one, axialExtend_single] at this

/-- The entries of the curl in axial gauge: the curl of the indicator of the link. -/
theorem curlMatrix_mul_axialExtendMatrix_apply (p : LatticePlaquette (ι → ZMod (L * N)) ι)
    (a : AxialLink L N o) :
    (curlMatrix ι (L * N) * axialExtendMatrix L N o) p a =
      curl (Pi.single · 1) (Pi.single a.1 1) p := by
  have := congrFun (mul_axialExtendMatrix_mulVec (L := L) (N := N) (o := o)
    (curlMatrix ι (L * N)) (Pi.single a 1)) p
  rwa [mulVec_single_one, axialExtend_single, curlMatrix_mulVec] at this

omit [NeZero L] [NeZero N] in
/-- The loops of the double-contour average have length at most `2 d L + 2 L`. -/
theorem length_blockLoopWord_le {m : ι → ℤ} (hm : m ∈ blockOffsets L) {Γ Γ' : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) (hΓ' : Γ' ∈ contourFamily m) (μ : ι) :
    (blockLoopWord L μ Γ Γ').length ≤ 2 * Fintype.card ι * L + 2 * L := by
  obtain ⟨o₁, ho₁, -, rfl⟩ := mem_contourFamily.1 hΓ
  obtain ⟨o₂, ho₂, -, rfl⟩ := mem_contourFamily.1 hΓ'
  have h1 := length_axialWord_le ho₁ (natAbs_le_of_mem_box (L := L) (mem_blockOffsets.1 hm))
  have h2 := length_axialWord_le ho₂ (natAbs_le_of_mem_box (L := L) (mem_blockOffsets.1 hm))
  simp only [blockLoopWord, List.length_append, FreeGroup.invRev_length, List.length_replicate]
  linarith

omit [NeZero N] in
/-- **The block average is the straight path up to the loops**: if every double-contour loop at
the centre has path sum at most `K`, the block average differs from the straight path by at most
`K`. -/
theorem abs_torusBlockAverage_sub_pathSum_le (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) {K : ℝ}
    (hK : ∀ m ∈ blockOffsets L, ∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      |pathSum (Pi.single · 1) A (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')| ≤
        K) :
    |torusBlockAverage L N A c -
      pathSum (Pi.single · 1) A (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))|
        ≤ K := by
  rw [torusBlockAverage_apply, blockAverage, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ m ∈ blockOffsets L, |((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
          ∑ Γ' ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
            pathSum (Pi.single · 1) A (torusBlockCenter L N c.site) (blockLoopWord L c.dir Γ Γ')|
      ≤ ∑ m ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ∑ _Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
          ∑ _Γ' ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ * K := by
        refine sum_le_sum fun m hm ↦ ?_
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ hΓ ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Γ' hΓ' ↦ ?_)
        rw [abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact hK m hm Γ hΓ Γ' hΓ'
    _ = K := by
        have hw := sum_blockAverage_weights (ι := ι) (NeZero.pos L)
        calc _ = (∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ((L : ℝ) ^ Fintype.card ι)⁻¹ *
              ∑ _Γ ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ *
                ∑ _Γ' ∈ contourFamily m, ((#(contourFamily m) : ℝ))⁻¹ * (1 : ℝ)) * K := by
              simp only [sum_mul, mul_assoc, one_mul]
          _ = K := by rw [hw, one_mul]

/-- **The entries of the axial block average are bounded**, by `2 d L + 3 L`. -/
theorem abs_axialBlockAverage_apply_le (c : LatticeLink (ι → ZMod N) ι) (a : AxialLink L N o) :
    |axialBlockAverage L N o c a| ≤ 2 * Fintype.card ι * L + 3 * L := by
  rw [axialBlockAverage_apply]
  have h := abs_torusBlockAverage_sub_pathSum_le (Pi.single a.1 1) c
    (K := 2 * Fintype.card ι * L + 2 * L) fun m hm Γ hΓ Γ' hΓ' ↦
      (abs_pathSum_single_le _ _ _).trans (by exact_mod_cast length_blockLoopWord_le hm hΓ hΓ' _)
  have h2 := abs_pathSum_single_le a.1 (torusBlockCenter L N c.site)
    (List.replicate L (c.dir, true))
  rw [List.length_replicate] at h2
  calc |torusBlockAverage L N (Pi.single a.1 1) c| ≤
        |torusBlockAverage L N (Pi.single a.1 1) c - pathSum (Pi.single · 1) (Pi.single a.1 1)
          (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))| +
        |pathSum (Pi.single · 1) (Pi.single a.1 1) (torusBlockCenter L N c.site)
          (List.replicate L (c.dir, true))| := by
          linarith [abs_sub_abs_le_abs_sub (torusBlockAverage L N (Pi.single a.1 1) c)
            (pathSum (Pi.single · 1) (Pi.single a.1 1) (torusBlockCenter L N c.site)
              (List.replicate L (c.dir, true)))]
    _ ≤ _ := by linarith

/-- **The axial block average has finite range**: its entries vanish unless the link is within
`2 d L + 2 L` of the centre of the block. -/
theorem torusDist_le_of_axialBlockAverage_apply_ne_zero {c : LatticeLink (ι → ZMod N) ι}
    {a : AxialLink L N o} (h : axialBlockAverage L N o c a ≠ 0) :
    torusDist a.1.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L := by
  by_contra hfar
  push Not at hfar
  apply h
  rw [axialBlockAverage_apply]
  have hzero : ∀ w : List (ι × Bool), (w.length : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L →
      pathSum (Pi.single · 1) (Pi.single a.1 1) (torusBlockCenter L N c.site) w = 0 :=
    fun w hw ↦ by
      by_contra hne
      have := torusDist_le_of_pathSum_single_ne_zero hne
      linarith
  have h := abs_torusBlockAverage_sub_pathSum_le (Pi.single a.1 1) c (K := 0)
    fun m hm Γ hΓ Γ' hΓ' ↦ by
      rw [hzero _ (by exact_mod_cast length_blockLoopWord_le hm hΓ hΓ' _), abs_zero]
  have hs := hzero (List.replicate L (c.dir, true)) (by
    rw [List.length_replicate]
    have : (0 : ℝ) ≤ 2 * Fintype.card ι * L + L := by positivity
    linarith)
  rw [hs, sub_zero] at h
  exact abs_nonpos_iff.1 h

omit [NeZero L] [NeZero N] in
theorem abs_curl_single_le (ℓ : LatticeLink (ι → ZMod (L * N)) ι)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
    |curl (Pi.single · 1) (Pi.single ℓ 1) p| ≤ 4 := by
  have h01 : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      0 ≤ (Pi.single ℓ 1 : LatticeLink (ι → ZMod (L * N)) ι → ℝ) l ∧
        (Pi.single ℓ 1 : LatticeLink (ι → ZMod (L * N)) ι → ℝ) l ≤ 1 := fun l ↦ by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  rw [curl_apply, abs_le]
  have := h01 ⟨p.site, p.dir1⟩
  have := h01 ⟨p.site + Pi.single p.dir1 1, p.dir2⟩
  have := h01 ⟨p.site + Pi.single p.dir2 1, p.dir1⟩
  have := h01 ⟨p.site, p.dir2⟩
  constructor <;> linarith

omit [NeZero L] [NeZero N] in
theorem torusDist_le_of_curl_single_ne_zero [NeZero (L * N)] {ℓ : LatticeLink (ι → ZMod (L * N)) ι}
    {p : LatticePlaquette (ι → ZMod (L * N)) ι}
    (h : curl (Pi.single · 1) (Pi.single ℓ 1) p ≠ 0) : torusDist ℓ.site p.site ≤ 1 := by
  by_contra hfar
  apply h
  have hne : ∀ l : LatticeLink (ι → ZMod (L * N)) ι, torusDist l.site p.site ≤ 1 →
      (Pi.single ℓ 1 : LatticeLink (ι → ZMod (L * N)) ι → ℝ) l = 0 := fun l hl ↦ by
    rw [Pi.single_apply, ite_eq_right_iff.2]
    rintro rfl
    exact absurd hl hfar
  rw [curl_apply, hne _ (by rw [torusDist_self]; norm_num),
    hne _ (by rw [torusDist_comm]; exact torusDist_add_single_le _ _),
    hne _ (by rw [torusDist_comm]; exact torusDist_add_single_le _ _),
    hne _ (by rw [torusDist_self]; norm_num)]
  ring

end Entries

section Counting

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

omit [Fintype ι] [LinearOrder ι] in
/-- The centres of the blocks are distinct sites. -/
theorem torusBlockCenter_injective : Injective (torusBlockCenter (ι := ι) L N) := fun z z' h ↦ by
  rw [← torusBlockIndex_torusBlockCenter (L := L) z, h, torusBlockIndex_torusBlockCenter]

/-- Sums of nonnegative functions over the block centres are at most the sums over all sites. -/
theorem sum_torusBlockCenter_le (f : (ι → ZMod (L * N)) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ z, f (torusBlockCenter L N z) ≤ ∑ y, f y := by
  rw [← sum_image fun z _ z' _ h ↦ torusBlockCenter_injective h]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ ↦ hf y

omit [LinearOrder ι] in
/-- Sums over the links are sums over the sites and the directions. -/
theorem sum_latticeLink_eq {X R : Type*} [Fintype X] [AddCommMonoid R]
    (f : LatticeLink X ι → R) : ∑ l, f l = ∑ μ, ∑ x, f ⟨x, μ⟩ := by
  rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- **Exponential sums over the axial links**, uniformly in the torus size. -/
theorem sum_exp_neg_mul_torusDist_axialLink_le (x : ι → ZMod (L * N)) {δ : ℝ} (hδ : 0 < δ) :
    ∑ a : AxialLink L N o, Real.exp (-(δ * torusDist x a.1.site)) ≤
      Fintype.card ι * (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι := by
  calc ∑ a : AxialLink L N o, Real.exp (-(δ * torusDist x a.1.site))
      ≤ ∑ l : LatticeLink (ι → ZMod (L * N)) ι, Real.exp (-(δ * torusDist x l.site)) := by
        rw [← sum_subtype (univ.filter fun l ↦ l ∉ treeLinks L N o) (by simp)
          (fun l ↦ Real.exp (-(δ * torusDist x l.site)))]
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ (Real.exp_pos _).le
    _ = ∑ _μ : ι, ∑ y, Real.exp (-(δ * torusDist x y)) := sum_latticeLink_eq _
    _ ≤ ∑ _μ : ι, (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι :=
        sum_le_sum fun _ _ ↦ sum_exp_neg_mul_torusDist_le x hδ
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Exponential sums over the coarse links**, placed at the centres of their blocks. -/
theorem sum_exp_neg_mul_torusDist_center_le (x : ι → ZMod (L * N)) {δ : ℝ} (hδ : 0 < δ) :
    ∑ c : LatticeLink (ι → ZMod N) ι, Real.exp (-(δ * torusDist x (torusBlockCenter L N c.site)))
      ≤ Fintype.card ι * (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι := by
  rw [sum_latticeLink_eq]
  calc ∑ _μ : ι, ∑ z, Real.exp (-(δ * torusDist x (torusBlockCenter L N z)))
      ≤ ∑ _μ : ι, (2 / (1 - Real.exp (-δ))) ^ Fintype.card ι :=
        sum_le_sum fun _ _ ↦ (sum_torusBlockCenter_le (L := L) _ fun _ ↦ (Real.exp_pos _).le).trans
          (sum_exp_neg_mul_torusDist_le x hδ)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- The number of plaquettes with base within `r` of a site. -/
theorem card_filter_torusDist_plaquette_le (x : ι → ZMod (L * N)) (r : ℝ) :
    (#(univ.filter fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦ torusDist p.site x ≤ r) : ℝ) ≤
      (Fintype.card ι : ℝ) ^ 2 * (Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) := by
  have hpairs : (Fintype.card {q : ι × ι // q.1 < q.2} : ℝ) ≤ (Fintype.card ι : ℝ) ^ 2 := by
    have := Fintype.card_subtype_le (fun q : ι × ι ↦ q.1 < q.2)
    rw [Fintype.card_prod] at this
    rw [sq]
    exact_mod_cast this
  have hball : (#(univ.filter fun y : ι → ZMod (L * N) ↦ torusDist y x ≤ r) : ℝ) ≤
      Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι := by
    simpa only [torusDist_comm] using card_filter_torusDist_le x r
  calc (#(univ.filter fun p : LatticePlaquette (ι → ZMod (L * N)) ι ↦ torusDist p.site x ≤ r) : ℝ)
      = ∑ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          if torusDist p.site x ≤ r then (1 : ℝ) else 0 := by rw [sum_boole]
    _ = ∑ _q : {q : ι × ι // q.1 < q.2},
          (#(univ.filter fun y : ι → ZMod (L * N) ↦ torusDist y x ≤ r) : ℝ) := by
        rw [sum_latticePlaquette_eq]
        refine sum_congr rfl fun q _ ↦ ?_
        rw [sum_boole]
    _ ≤ ∑ _q : {q : ι × ι // q.1 < q.2},
          Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι := sum_le_sum fun _ _ ↦ hball
    _ = Fintype.card {q : ι × ι // q.1 < q.2} *
          (Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) := by
        rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        have : (0 : ℝ) < 1 - Real.exp (-1) := by
          have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
          linarith
        gcongr

/-- The number of coarse links whose block centre is within `r` of a site. -/
theorem card_filter_torusDist_center_le (x : ι → ZMod (L * N)) (r : ℝ) :
    (#(univ.filter fun c : LatticeLink (ι → ZMod N) ι ↦
      torusDist x (torusBlockCenter L N c.site) ≤ r) : ℝ) ≤
      Fintype.card ι * (Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι) := by
  rw [Finset.natCast_card_filter, sum_latticeLink_eq]
  calc ∑ _μ : ι, ∑ z, (if torusDist x (torusBlockCenter L N z) ≤ r then (1 : ℝ) else 0)
      ≤ ∑ _μ : ι, ∑ y, (if torusDist x y ≤ r then (1 : ℝ) else 0) :=
        sum_le_sum fun _ _ ↦ sum_torusBlockCenter_le (L := L)
          (fun y ↦ if torusDist x y ≤ r then (1 : ℝ) else 0) fun y ↦ by split_ifs <;> norm_num
    _ ≤ ∑ _μ : ι, Real.exp r * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι :=
        sum_le_sum fun _ _ ↦ by
          rw [← Finset.natCast_card_filter]
          exact card_filter_torusDist_le x r
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end Counting

section Kernel

variable {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}

variable (L N o) in
/-- The axial-gauge form `Dᵀ D + Tᵀ T`, `D = curl ∘ E`, `T = Q ∘ E`, of `axialMinimizer`. -/
noncomputable abbrev axialForm : Matrix (AxialLink L N o) (AxialLink L N o) ℝ :=
  (curlMatrix ι (L * N) * axialExtendMatrix L N o)ᵀ *
      (curlMatrix ι (L * N) * axialExtendMatrix L N o) +
    (axialBlockAverage L N o)ᵀ * axialBlockAverage L N o

theorem axialForm_apply (a b : AxialLink L N o) :
    axialForm L N o a b = (∑ p, curl (Pi.single · 1) (Pi.single a.1 1) p *
        curl (Pi.single · 1) (Pi.single b.1 1) p) +
      ∑ c, torusBlockAverage L N (Pi.single a.1 1) c *
        torusBlockAverage L N (Pi.single b.1 1) c := by
  rw [axialForm, Matrix.add_apply]
  congr 1
  · rw [mul_apply]
    simp only [transpose_apply, curlMatrix_mul_axialExtendMatrix_apply]
  · rw [mul_apply]
    simp only [transpose_apply, axialBlockAverage_apply]

/-- **The entries of the axial-gauge form are bounded**, uniformly in the torus size. -/
theorem abs_axialForm_apply_le (a b : AxialLink L N o) :
    |axialForm L N o a b| ≤
      16 * ((Fintype.card ι : ℝ) ^ 2 * (Real.exp 1 * (2 / (1 - Real.exp (-1))) ^ Fintype.card ι)) +
      (2 * Fintype.card ι * L + 3 * L : ℝ) ^ 2 * (Fintype.card ι *
        (Real.exp (2 * Fintype.card ι * L + 2 * L) *
          (2 / (1 - Real.exp (-1))) ^ Fintype.card ι)) := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  set d := Fintype.card ι
  set RT : ℝ := 2 * d * L + 3 * L
  set ρT : ℝ := 2 * d * L + 2 * L
  rw [axialForm_apply]
  have hRT : 0 ≤ RT := by positivity
  have hD : ∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
      |curl (Pi.single · 1) (Pi.single a.1 1) p * curl (Pi.single · 1) (Pi.single b.1 1) p| ≤
        if torusDist p.site a.1.site ≤ 1 then 16 else 0 := fun p ↦ by
    split_ifs with h
    · rw [abs_mul]
      have h1 := abs_curl_single_le a.1 p
      have h2 := abs_curl_single_le b.1 p
      calc _ ≤ (4 : ℝ) * 4 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ = 16 := by norm_num
    · have : curl (Pi.single · 1) (Pi.single a.1 1) p = 0 := by
        by_contra hne
        have := torusDist_le_of_curl_single_ne_zero hne
        rw [torusDist_comm] at this
        exact h this
      rw [this, zero_mul, abs_zero]
  have hT : ∀ c : LatticeLink (ι → ZMod N) ι,
      |torusBlockAverage L N (Pi.single a.1 1) c * torusBlockAverage L N (Pi.single b.1 1) c| ≤
        if torusDist a.1.site (torusBlockCenter L N c.site) ≤ ρT then RT ^ 2 else 0 := fun c ↦ by
    split_ifs with h
    · rw [abs_mul, sq]
      have h1 := abs_axialBlockAverage_apply_le c a
      have h2 := abs_axialBlockAverage_apply_le c b
      rw [axialBlockAverage_apply] at h1 h2
      exact mul_le_mul h1 h2 (abs_nonneg _) hRT
    · have : torusBlockAverage L N (Pi.single a.1 1) c = 0 := by
        by_contra hne
        rw [← axialBlockAverage_apply] at hne
        exact h (torusDist_le_of_axialBlockAverage_apply_ne_zero hne)
      rw [this, zero_mul, abs_zero]
  have hDs := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun p _ ↦ hD p)
  have hTs := (abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun c _ ↦ hT c)
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hDs
  rw [← sum_filter, sum_const, nsmul_eq_mul] at hTs
  have hP := card_filter_torusDist_plaquette_le (L := L) (N := N) a.1.site 1
  have hC := card_filter_torusDist_center_le (L := L) (N := N) a.1.site ρT
  refine (abs_add_le _ _).trans (add_le_add (hDs.trans ?_) (hTs.trans ?_))
  · rw [mul_comm]; gcongr
  · rw [mul_comm]; gcongr

/-- **The axial-gauge form has finite range** `2 (2 d L + 2 L) + 2`. -/
theorem axialForm_apply_eq_zero {a b : AxialLink L N o}
    (h : 2 * (2 * Fintype.card ι * L + 2 * L : ℝ) + 2 < torusDist a.1.site b.1.site) :
    axialForm L N o a b = 0 := by
  have : NeZero (L * N) := ⟨Nat.mul_ne_zero (NeZero.ne L) (NeZero.ne N)⟩
  rw [axialForm_apply]
  have hρ : (0 : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by positivity
  rw [sum_eq_zero fun p _ ↦ ?_, sum_eq_zero fun c _ ↦ ?_, add_zero]
  · by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    rw [← axialBlockAverage_apply] at h1 h2
    have e1 := torusDist_le_of_axialBlockAverage_apply_ne_zero h1
    have e2 := torusDist_le_of_axialBlockAverage_apply_ne_zero h2
    have := torusDist_triangle a.1.site (torusBlockCenter L N c.site) b.1.site
    rw [torusDist_comm (torusBlockCenter L N c.site) b.1.site] at this
    linarith
  · by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have e1 := torusDist_le_of_curl_single_ne_zero h1
    have e2 := torusDist_le_of_curl_single_ne_zero h2
    have := torusDist_triangle a.1.site p.site b.1.site
    rw [torusDist_comm p.site b.1.site] at this
    linarith

end Kernel

end LatticeGauge.Abelian
