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
* Combes–Thomas: with the coercivity of `LatticeGauge.Abelian.AxialCoercive`, the inverse of the
  axial-gauge form decays exponentially (`exists_abs_inv_axialForm_apply_le`); so does the
  block-averaged propagator `S = T (Dᵀ D + Tᵀ T)⁻¹ Tᵀ` (`exists_abs_axialPropagator_apply_le`,
  composition of kernels), and its inverse (`exists_abs_inv_axialPropagator_apply_le`), bounded
  below by `pow_mul_dotProduct_le_mul_dotProduct_axial`. Hence the minimiser operator
  `H = (Dᵀ D + Tᵀ T)⁻¹ Tᵀ S⁻¹` (`axialMinimizer`) decays (`exists_abs_axialMinimizer_apply_le`).

## Main results

The positions are the sites of the fine links and the centres of the blocks of the coarse links,
at the torus distance `torusDist` of the fine torus; all constants depend on `d` and `L` only.

* `exists_abs_axialBackground_le` (**(T1a)**): `|h_B l| ≤ C ∑_y e^{-δ₀ d(l, y)} |B y|` for
  `h_B = axialExtend (axialMinimizer (curl) B)`.
* `exists_abs_axialBackground_le_mul` (**(T1b)**): `|B y| ≤ b` for all `y` gives `|h_B l| ≤ C b`.

## References

* T. Bałaban, *Propagators and renormalization transformations for lattice gauge theories. I*,
  Comm. Math. Phys. 95 (1984), §A–D (axial gauge, block average, minimiser).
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

/-! ### Exponential decay -/

/-- The pseudometric of the axial links: the torus distance of their sites. -/
@[instance_reducible]
noncomputable def axialLinkPseudoMetricSpace (L N : ℕ) [NeZero L] [NeZero N] (o : List ι) :
    PseudoMetricSpace (AxialLink L N o) :=
  @PseudoMetricSpace.induced _ _ (fun a ↦ a.1.site) (torusPseudoMetricSpace (L * N))

/-- **The inverse of the axial-gauge form decays exponentially, uniformly in the torus size.** -/
theorem exists_abs_inv_axialForm_apply_le (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (L : ℕ) [NeZero L] : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N] (a b : AxialLink L N o),
      |(axialForm L N o)⁻¹ a b| ≤ C * Real.exp (-(ε * torusDist a.1.site b.1.site)) := by
  set d := Fintype.card ι
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set γ : ℝ := (axialCurlConstant L d + 2 * (L : ℝ) ^ d)⁻¹
  have hγ : 0 < γ := by
    have := axialCurlConstant_nonneg (L := L) d
    have : (0 : ℝ) < (L : ℝ) ^ d := by positivity
    positivity
  have he1 : (0 : ℝ) < 1 - Real.exp (-1) := by
    have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
    linarith
  have he4 : (0 : ℝ) < 1 - Real.exp (-(1 / 4)) := by
    have := Real.exp_lt_one_iff.2 (show (-(1 / 4) : ℝ) < 0 by norm_num)
    linarith
  set mM : ℝ := 16 * ((d : ℝ) ^ 2 * (Real.exp 1 * (2 / (1 - Real.exp (-1))) ^ d)) +
    (2 * d * L + 3 * L : ℝ) ^ 2 * (d * (Real.exp (2 * d * L + 2 * L) *
      (2 / (1 - Real.exp (-1))) ^ d))
  have hmM : 0 ≤ mM := by positivity
  set ρM : ℝ := 2 * (2 * d * L + 2 * L : ℝ) + 2
  set cM : ℝ := mM * Real.exp (1 * ρM)
  have hcM : 0 ≤ cM := by positivity
  set κM : ℝ := d * (2 / (1 - Real.exp (-(1 / 4)))) ^ d
  have hκM : 0 ≤ κM := by positivity
  set ε : ℝ := min (1 / 2) (γ / (8 * (cM * κM + 1)))
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  refine ⟨2 * γ⁻¹, ε, by positivity, hε, fun N _ a b ↦ ?_⟩
  let _ := axialLinkPseudoMetricSpace (ι := ι) L N o
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  have hcoer : ∀ v, γ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (axialForm L N o *ᵥ v) :=
    mul_dotProduct_le_dotProduct_axialForm_mulVec ho ho'
  have hA := posSemidef_add_conjTranspose_sub_of_mul_dotProduct_le hcoer
  have hAc : ∀ x y : AxialLink L N o, ‖axialForm L N o x y‖ ≤
      cM * Real.exp (-(1 * dist x y)) := fun x y ↦
    norm_apply_le_exp_of_finiteRange (fun a : AxialLink L N o ↦ a.1.site)
      (fun a : AxialLink L N o ↦ a.1.site) hmM zero_le_one
      (fun i j ↦ by rw [Real.norm_eq_abs]; exact abs_axialForm_apply_le i j)
      (fun i j hij ↦ by
        by_contra hfar
        exact hij (axialForm_apply_eq_zero (lt_of_not_ge hfar))) x y
  have hκ : ∀ x : AxialLink L N o, ∑ y, Real.exp (-(1 / 4 * dist x y)) ≤ κM := fun x ↦
    sum_exp_neg_mul_torusDist_axialLink_le x.1.site (by norm_num)
  have hεγ : 4 * ε * cM * κM / 1 ≤ γ / 2 := by
    have h1 : ε ≤ γ / (8 * (cM * κM + 1)) := min_le_right _ _
    have h2 : 0 ≤ cM * κM := by positivity
    rw [div_one]
    calc 4 * ε * cM * κM = 4 * (cM * κM) * ε := by ring
      _ ≤ 4 * (cM * κM) * (γ / (8 * (cM * κM + 1))) := by gcongr
      _ ≤ γ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith
  have h := norm_inv_add_smul_one_apply_le_of_norm_apply_le (𝕜 := ℝ) hA hγ hcM one_pos hAc hκ
    hε.le (min_le_left _ _) hεγ le_rfl a b
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, Real.norm_eq_abs] at h
  exact h

/-- The pseudometric of the coarse links: the torus distance of the centres of their blocks. -/
@[instance_reducible]
noncomputable def coarseLinkPseudoMetricSpace (L N : ℕ) [NeZero L] [NeZero N] :
    PseudoMetricSpace (LatticeLink (ι → ZMod N) ι) :=
  @PseudoMetricSpace.induced _ _ (fun c ↦ torusBlockCenter L N c.site)
    (torusPseudoMetricSpace (L * N))

theorem abs_axialBlockAverage_apply_le_exp {L N : ℕ} [NeZero L] [NeZero N] {o : List ι}
    {ε : ℝ} (hε : 0 ≤ ε) (c : LatticeLink (ι → ZMod N) ι) (a : AxialLink L N o) :
    |axialBlockAverage L N o c a| ≤ (2 * Fintype.card ι * L + 3 * L) *
      Real.exp (ε * (2 * Fintype.card ι * L + 2 * L)) *
        Real.exp (-(ε * torusDist (torusBlockCenter L N c.site) a.1.site)) := by
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  have h := norm_apply_le_exp_of_finiteRange (𝕜 := ℝ)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun a : AxialLink L N o ↦ a.1.site) (F := axialBlockAverage L N o)
    (a := 2 * Fintype.card ι * L + 3 * L) (ρ := 2 * Fintype.card ι * L + 2 * L) (δ := ε)
    (by positivity) hε
    (fun i j ↦ by rw [Real.norm_eq_abs]; exact abs_axialBlockAverage_apply_le i j)
    (fun i j hij ↦ by
      have := torusDist_le_of_axialBlockAverage_apply_ne_zero hij
      rw [torusDist_comm] at this
      exact this) c a
  rwa [Real.norm_eq_abs] at h

/-- **The block-averaged propagator in axial gauge decays exponentially**, uniformly in the torus
size: `S = T (Dᵀ D + Tᵀ T)⁻¹ Tᵀ`. -/
theorem exists_abs_axialPropagator_apply_le (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (L : ℕ) [NeZero L] : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N]
      (c c' : LatticeLink (ι → ZMod N) ι),
      |(axialBlockAverage L N o * (axialForm L N o)⁻¹ * (axialBlockAverage L N o)ᵀ) c c'| ≤
        C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
          (torusBlockCenter L N c'.site))) := by
  obtain ⟨CM, ε, hCM, hε, hM⟩ := exists_abs_inv_axialForm_apply_le o ho ho' L
  set d := Fintype.card ι
  set aT : ℝ := (2 * d * L + 3 * L) * Real.exp (ε * (2 * d * L + 2 * L))
  have haT : 0 ≤ aT := by positivity
  set κ₁ : ℝ := d * (2 / (1 - Real.exp (-(min ε ε / 2)))) ^ d
  set κ₂ : ℝ := d * (2 / (1 - Real.exp (-(min (min ε ε / 2) ε / 2)))) ^ d
  have hκ₁ : 0 ≤ κ₁ := by
    have : (0 : ℝ) < 1 - Real.exp (-(min ε ε / 2)) := by
      have := Real.exp_lt_one_iff.2 (show -(min ε ε / 2) < 0 by simp [hε])
      linarith
    positivity
  have hκ₂ : 0 ≤ κ₂ := by
    have : (0 : ℝ) < 1 - Real.exp (-(min (min ε ε / 2) ε / 2)) := by
      have := Real.exp_lt_one_iff.2 (show -(min (min ε ε / 2) ε / 2) < 0 by simp [hε])
      linarith
    positivity
  have hε2 : 0 ≤ min ε ε / 2 := div_nonneg (le_min hε.le hε.le) zero_le_two
  refine ⟨aT * CM * κ₁ * aT * κ₂, min (min ε ε / 2) ε / 2, by positivity,
    by simp [hε], fun N _ c c' ↦ ?_⟩
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  have h1 := norm_mul_apply_le_of_exp (𝕜 := ℝ)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun a : AxialLink L N o ↦ a.1.site) (fun a : AxialLink L N o ↦ a.1.site)
    (F := axialBlockAverage L N o) (G := (axialForm L N o)⁻¹) (κ := κ₁) haT hCM hε.le hε.le
    (fun i j ↦ by rw [Real.norm_eq_abs]; exact abs_axialBlockAverage_apply_le_exp hε.le i j)
    (fun j k ↦ by rw [Real.norm_eq_abs]; exact hM N j k)
    (fun i ↦ sum_exp_neg_mul_torusDist_axialLink_le _ (by simp [hε]))
  have h2 := norm_mul_apply_le_of_exp (𝕜 := ℝ)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun a : AxialLink L N o ↦ a.1.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (F := axialBlockAverage L N o * (axialForm L N o)⁻¹) (G := (axialBlockAverage L N o)ᵀ)
    (a := aT * CM * κ₁) (κ := κ₂) (by positivity) haT hε2 hε.le h1
    (fun j k ↦ by
      rw [transpose_apply, Real.norm_eq_abs, dist_comm]
      exact abs_axialBlockAverage_apply_le_exp hε.le k j)
    (fun i ↦ sum_exp_neg_mul_torusDist_axialLink_le _ (by simp [hε])) c c'
  rw [Real.norm_eq_abs] at h2
  exact h2

/-- **The inverse of the block-averaged propagator in axial gauge decays exponentially**,
uniformly in the torus size. -/
theorem exists_abs_inv_axialPropagator_apply_le (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (L : ℕ) [NeZero L] : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ (N : ℕ) [NeZero N]
      (c c' : LatticeLink (ι → ZMod N) ι),
      |(axialBlockAverage L N o * (axialForm L N o)⁻¹ * (axialBlockAverage L N o)ᵀ)⁻¹ c c'| ≤
        C * Real.exp (-(ε * torusDist (torusBlockCenter L N c.site)
          (torusBlockCenter L N c'.site))) := by
  obtain ⟨cS, δ, hcS, hδ, hS⟩ := exists_abs_axialPropagator_apply_le o ho ho' L
  set d := Fintype.card ι
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  set Λ : ℝ := (L : ℝ) ^ 4 + 16 * d * (Real.pi / 2) ^ (2 * d + 4) * L ^ d
  have hΛ : 0 < Λ := by positivity
  set γS : ℝ := (L : ℝ) ^ 4 / Λ
  have hγS : 0 < γS := by positivity
  set κS : ℝ := d * (2 / (1 - Real.exp (-(δ / 4)))) ^ d
  have hκS : 0 ≤ κS := by
    have : (0 : ℝ) < 1 - Real.exp (-(δ / 4)) := by
      have := Real.exp_lt_one_iff.2 (show -(δ / 4) < 0 by linarith)
      linarith
    positivity
  set ε : ℝ := min (δ / 2) (γS * δ / (8 * (cS * κS + 1)))
  have hε : 0 < ε := lt_min (by linarith) (by positivity)
  refine ⟨2 * γS⁻¹, ε, by positivity, hε, fun N _ c c' ↦ ?_⟩
  let _ := coarseLinkPseudoMetricSpace (ι := ι) L N
  set S := axialBlockAverage L N o * (axialForm L N o)⁻¹ * (axialBlockAverage L N o)ᵀ
  have hcoer : ∀ B, γS * (B ⬝ᵥ B) ≤ B ⬝ᵥ (S *ᵥ B) := fun B ↦ by
    have h := pow_mul_dotProduct_le_mul_dotProduct_axial (L := L) (N := N) ho ho' B
    rw [show γS * (B ⬝ᵥ B) = ((L : ℝ) ^ 4 * (B ⬝ᵥ B)) / Λ by simp only [γS]; ring,
      div_le_iff₀ hΛ]
    calc (L : ℝ) ^ 4 * (B ⬝ᵥ B) ≤ Λ * (B ⬝ᵥ (S *ᵥ B)) := h
      _ = (B ⬝ᵥ (S *ᵥ B)) * Λ := mul_comm _ _
  have hA := posSemidef_add_conjTranspose_sub_of_mul_dotProduct_le hcoer
  have hAc : ∀ x y : LatticeLink (ι → ZMod N) ι, ‖S x y‖ ≤ cS * Real.exp (-(δ * dist x y)) :=
    fun x y ↦ by rw [Real.norm_eq_abs]; exact hS N x y
  have hκ : ∀ x : LatticeLink (ι → ZMod N) ι, ∑ y, Real.exp (-(δ / 4 * dist x y)) ≤ κS :=
    fun x ↦ sum_exp_neg_mul_torusDist_center_le (L := L) _ (by linarith)
  have hεγ : 4 * ε * cS * κS / δ ≤ γS / 2 := by
    have h1 : ε ≤ γS * δ / (8 * (cS * κS + 1)) := min_le_right _ _
    have h2 : 0 ≤ cS * κS := by positivity
    rw [div_le_iff₀ hδ]
    calc 4 * ε * cS * κS = 4 * (cS * κS) * ε := by ring
      _ ≤ 4 * (cS * κS) * (γS * δ / (8 * (cS * κS + 1))) := by gcongr
      _ ≤ γS / 2 * δ := by
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith [mul_pos hγS hδ]
  have h := norm_inv_add_smul_one_apply_le_of_norm_apply_le (𝕜 := ℝ) hA hγS hcS hδ hAc hκ
    hε.le (min_le_left _ _) hεγ le_rfl c c'
  simp only [RCLike.ofReal_zero, zero_smul, add_zero, Real.norm_eq_abs] at h
  exact h

/-- **The minimiser operator in axial gauge decays exponentially**, uniformly in the torus size:
`H = (Dᵀ D + Tᵀ T)⁻¹ Tᵀ S⁻¹` (`axialMinimizer`). -/
theorem exists_abs_axialMinimizer_apply_le (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (L : ℕ) [NeZero L] : ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (N : ℕ) [NeZero N] (a : AxialLink L N o)
      (c : LatticeLink (ι → ZMod N) ι),
      |axialMinimizer L N o (curlMatrix ι (L * N)) a c| ≤
        C * Real.exp (-(δ₀ * torusDist a.1.site (torusBlockCenter L N c.site))) := by
  obtain ⟨CM, ε, hCM, hε, hM⟩ := exists_abs_inv_axialForm_apply_le o ho ho' L
  obtain ⟨CS, εS, hCS, hεS, hS⟩ := exists_abs_inv_axialPropagator_apply_le o ho ho' L
  set d := Fintype.card ι
  set aT : ℝ := (2 * d * L + 3 * L) * Real.exp (ε * (2 * d * L + 2 * L))
  have haT : 0 ≤ aT := by positivity
  set α : ℝ := min ε ε / 2
  have hα : 0 < α := by simp [α, hε]
  set κ₃ : ℝ := d * (2 / (1 - Real.exp (-α))) ^ d
  set κ₄ : ℝ := d * (2 / (1 - Real.exp (-(min α εS / 2)))) ^ d
  have hpos : ∀ t : ℝ, 0 < t → (0 : ℝ) ≤ d * (2 / (1 - Real.exp (-t))) ^ d := fun t ht ↦ by
    have : (0 : ℝ) < 1 - Real.exp (-t) := by
      have := Real.exp_lt_one_iff.2 (show -t < 0 by linarith)
      linarith
    positivity
  have hκ₃ : 0 ≤ κ₃ := hpos α hα
  have hκ₄ : 0 ≤ κ₄ := hpos _ (by simp [hα, hεS])
  refine ⟨CM * aT * κ₃ * CS * κ₄, min α εS / 2, by positivity, by simp [hα, hεS],
    fun N _ a c ↦ ?_⟩
  let _ : PseudoMetricSpace (ι → ZMod (L * N)) := torusPseudoMetricSpace (L * N)
  have h3 := norm_mul_apply_le_of_exp (𝕜 := ℝ)
    (fun a : AxialLink L N o ↦ a.1.site) (fun a : AxialLink L N o ↦ a.1.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (F := (axialForm L N o)⁻¹) (G := (axialBlockAverage L N o)ᵀ) (κ := κ₃) hCM haT hε.le hε.le
    (fun j k ↦ by rw [Real.norm_eq_abs]; exact hM N j k)
    (fun j k ↦ by
      rw [transpose_apply, Real.norm_eq_abs, dist_comm]
      exact abs_axialBlockAverage_apply_le_exp hε.le k j)
    (fun i ↦ sum_exp_neg_mul_torusDist_axialLink_le _ hα)
  have h4 := norm_mul_apply_le_of_exp (𝕜 := ℝ)
    (fun a : AxialLink L N o ↦ a.1.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (fun c : LatticeLink (ι → ZMod N) ι ↦ torusBlockCenter L N c.site)
    (F := (axialForm L N o)⁻¹ * (axialBlockAverage L N o)ᵀ)
    (G := (axialBlockAverage L N o * (axialForm L N o)⁻¹ * (axialBlockAverage L N o)ᵀ)⁻¹)
    (a := CM * aT * κ₃) (κ := κ₄) (by positivity) hCS hα.le hεS.le h3
    (fun j k ↦ by rw [Real.norm_eq_abs]; exact hS N j k)
    (fun i ↦ sum_exp_neg_mul_torusDist_center_le (L := L) _ (by simp [hα, hεS])) a c
  rw [Real.norm_eq_abs] at h4
  exact h4

/-- **(T1a) The abelian background field in axial gauge has an exponentially decaying kernel**,
uniformly in the torus size: the minimiser `h_B` of `‖curl A‖²` over the fields in axial gauge
with block average `B` satisfies `|h_B l| ≤ C ∑_y e^{-δ₀ d(l, y)} |B y|`, `d(l, y)` the torus
distance from the site of `l` to the centre of the block of `y`; `C` and `δ₀` depend on `d` and
`L` only. -/
theorem exists_abs_axialBackground_le (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (L : ℕ) [NeZero L] : ∃ C δ₀ : ℝ, 0 ≤ C ∧ 0 < δ₀ ∧ ∀ (N : ℕ) [NeZero N]
      (B : LatticeLink (ι → ZMod N) ι → ℝ) (l : LatticeLink (ι → ZMod (L * N)) ι),
      |axialExtend L N o (axialMinimizer L N o (curlMatrix ι (L * N)) *ᵥ B) l| ≤
        C * ∑ y, Real.exp (-(δ₀ * torusDist l.site (torusBlockCenter L N y.site))) * |B y| := by
  obtain ⟨C, δ₀, hC, hδ₀, hH⟩ := exists_abs_axialMinimizer_apply_le o ho ho' L
  refine ⟨C, δ₀, hC, hδ₀, fun N _ B l ↦ ?_⟩
  have hsum : 0 ≤ ∑ y, Real.exp (-(δ₀ * torusDist l.site (torusBlockCenter L N y.site))) * |B y| :=
    sum_nonneg fun _ _ ↦ by positivity
  by_cases hl : l ∈ treeLinks L N o
  · simp only [axialExtend, LinearMap.coe_mk, AddHom.coe_mk, hl, ↓reduceDIte, abs_zero]
    positivity
  · simp only [axialExtend, LinearMap.coe_mk, AddHom.coe_mk, hl, ↓reduceDIte, mulVec, dotProduct]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun y _ ↦ ?_
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hH N ⟨l, hl⟩ y) (abs_nonneg _)

/-- **(T1b) The abelian background field in axial gauge is bounded in sup norm**, uniformly in the
torus size: `|B y| ≤ b` for all coarse links gives `|h_B l| ≤ C b`, `C` depending on `d` and `L`
only. -/
theorem exists_abs_axialBackground_le_mul (o : List ι) (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (L : ℕ) [NeZero L] : ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N]
      (B : LatticeLink (ι → ZMod N) ι → ℝ) (b : ℝ), (∀ y, |B y| ≤ b) →
        ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
          |axialExtend L N o (axialMinimizer L N o (curlMatrix ι (L * N)) *ᵥ B) l| ≤ C * b := by
  obtain ⟨C, δ₀, hC, hδ₀, hH⟩ := exists_abs_axialBackground_le o ho ho' L
  set κ : ℝ := Fintype.card ι * (2 / (1 - Real.exp (-δ₀))) ^ Fintype.card ι
  have hκ : 0 ≤ κ := by
    have : (0 : ℝ) < 1 - Real.exp (-δ₀) := by
      have := Real.exp_lt_one_iff.2 (show -δ₀ < 0 by linarith)
      linarith
    positivity
  refine ⟨C * κ, by positivity, fun N _ B b hB l ↦ ?_⟩
  refine (hH N B l).trans ?_
  have hb : 0 ≤ b := (abs_nonneg _).trans (hB ⟨0, l.dir⟩)
  have hs := sum_exp_neg_mul_torusDist_center_le (L := L) (N := N) l.site hδ₀
  calc C * ∑ y : LatticeLink (ι → ZMod N) ι,
        Real.exp (-(δ₀ * torusDist l.site (torusBlockCenter L N y.site))) * |B y|
      ≤ C * ∑ y : LatticeLink (ι → ZMod N) ι,
        Real.exp (-(δ₀ * torusDist l.site (torusBlockCenter L N y.site))) * b := by
        gcongr with y
        exact hB y
    _ = C * b * ∑ y : LatticeLink (ι → ZMod N) ι,
        Real.exp (-(δ₀ * torusDist l.site (torusBlockCenter L N y.site))) := by
        rw [← sum_mul]; ring
    _ ≤ C * b * κ := by gcongr
    _ = C * κ * b := by ring

end LatticeGauge.Abelian
