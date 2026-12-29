/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Decay

/-!
# The abelian minimiser under finite torus covers

For `N ∣ P` the reduction `(ℤ/LP)^ι → (ℤ/LN)^ι` of the fine tori, with the reduction
`(ℤ/P)^ι → (ℤ/N)^ι` of the coarse tori, is a cover. The abelian minimiser in axial gauge of the
Maxwell form (`abelianMinimizer`, extended by zero on the axial trees) commutes with the pullback:
`H_P π* b = π* H_N b` (research note RS20 (24.27), §32.3), and a coarse delta has the fibre sum
`H_N([a]_{LN}, c) = ∑_{π c' = c} H_P(a, c')` (RS20 (24.28)).

**Proof.** Not by the deck group of RS20 §32.3 but by the Euler–Lagrange equation and the
pushforward `π_*` (the sum over the fibre), which is the adjoint of the pullback. For a group hom
`φ` matching the unit steps, path sums, curls and block averages commute with the pullback
(`pathSum_comp_map`, `curl_comp_map`, `blockAverage_comp_map`) and with the pushforward
(`pathSum_fiberSum`, `curl_fiberSum`, `blockAverage_fiberSum`). On the tori the reduction keeps the
offsets in the blocks (`torusBlockOffset_torusReduce`), so it maps block centres to block centres,
the fibre of a block centre consists of block centres (`eq_torusBlockCenter_of_torusReduce_eq`),
and it maps the axial trees onto the axial trees (`torusAxialLink_torusReduce`). Hence `π*`
and `π_*` preserve the fields in axial gauge and commute with the block average. A field in
axial gauge with the right block average and orthogonal in curl to the axial kernel of the block
average is the minimiser (`eq_of_forall_curl_dotProduct_eq_zero`, from `axial_nondegenerate`;
the minimiser itself is orthogonal by its Euler–Lagrange equation,
`curl_abelianMinimizer_dotProduct_curl_eq_zero`). For `π* H_N b` the orthogonality is that of
`H_N b` against `π_* w`.

* `axialExtend_abelianMinimizer_mulVec_comp`: (24.27);
* `axialExtend_abelianMinimizer_mulVec_single_torusReduce`: (24.28);
* `abelianBackground_comp`: the abelian background field with values in a C⋆-algebra
  commutes with the pullback.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {X X' ι : Type*}

/-! ### Pullback and pushforward along a group hom -/

section Map

variable [AddCommGroup X] [AddCommGroup X'] {e : ι → X} {e' : ι → X'} {φ : X' →+ X}

theorem map_stepTarget (he : ∀ μ, φ (e' μ) = e μ) (x : X') (s : ι × Bool) :
    φ (stepTarget e' x s) = stepTarget e (φ x) s := by
  unfold stepTarget
  split_ifs <;> simp [he]

/-- **Path sums of a pulled-back field** are the path sums of the field from the image site. -/
theorem pathSum_comp_map (he : ∀ μ, φ (e' μ) = e μ) (A : LatticeLink X ι → ℝ) (x : X')
    (w : List (ι × Bool)) :
    pathSum e' (fun l ↦ A ⟨φ l.site, l.dir⟩) x w = pathSum e A (φ x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathSum_cons, pathSum_cons, ih, map_stepTarget he]
    split_ifs <;> simp [he]

/-- Translating a fibre: the sum over the fibre of `x + φ t'` is the sum over the fibre of `x`
of the translates by `t'`. -/
theorem sum_filter_map_eq_add [Fintype X'] [DecidableEq X] {M : Type*} [AddCommMonoid M]
    (f : X' → M) (x : X) (t' : X') :
    ∑ z' ∈ univ.filter (fun z' ↦ φ z' = x + φ t'), f z' =
      ∑ x' ∈ univ.filter (fun x' ↦ φ x' = x), f (x' + t') :=
  Finset.sum_nbij' (· - t') (· + t') (fun z' hz ↦ by simp_all)
    (fun x' hx ↦ by simp_all) (fun _ _ ↦ sub_add_cancel _ _) (fun _ _ ↦ add_sub_cancel_right _ _)
    (fun _ _ ↦ by rw [sub_add_cancel])

/-- **Path sums of a pushed-forward field**: the path sum of the fibre sum `π_* A` from `x` is
the sum of the path sums of `A` from the points of the fibre of `x`. -/
theorem pathSum_fiberSum [Fintype X'] [DecidableEq X] (he : ∀ μ, φ (e' μ) = e μ)
    (A : LatticeLink X' ι → ℝ) (x : X) (w : List (ι × Bool)) :
    pathSum e (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), A ⟨x', l.dir⟩) x w =
      ∑ x' ∈ univ.filter (fun x' ↦ φ x' = x), pathSum e' A x' w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    obtain ⟨μ, b⟩ := s
    simp only [pathSum_cons, sum_add_distrib, ih]
    have hm := sum_filter_map_eq_add (φ := φ) (fun x' ↦ A ⟨x', μ⟩) x (-e' μ)
    have hs := sum_filter_map_eq_add (φ := φ) (fun z' ↦ pathSum e' A z' w) x (-e' μ)
    have hp := sum_filter_map_eq_add (φ := φ) (fun z' ↦ pathSum e' A z' w) x (e' μ)
    simp only [map_neg, he, ← sub_eq_add_neg] at hm hs hp
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, stepTarget, sum_neg_distrib, hm, hs]
    · simp only [↓reduceIte, stepTarget, hp]

section Curl

variable [LinearOrder ι]

/-- **The curl of a pulled-back field** is the curl of the field on the image plaquette. -/
theorem curl_comp_map (he : ∀ μ, φ (e' μ) = e μ) (A : LatticeLink X ι → ℝ)
    (p : LatticePlaquette X' ι) :
    curl e' (fun l ↦ A ⟨φ l.site, l.dir⟩) p =
      curl e A ⟨φ p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  simp [curl_apply, he]

/-- **The curl of a pushed-forward field** is the sum of the curls over the plaquettes of the
fibre. -/
theorem curl_fiberSum [Fintype X'] [DecidableEq X] (he : ∀ μ, φ (e' μ) = e μ)
    (A : LatticeLink X' ι → ℝ) (p : LatticePlaquette X ι) :
    curl e (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), A ⟨x', l.dir⟩) p =
      ∑ x' ∈ univ.filter (fun x' ↦ φ x' = p.site),
        curl e' A ⟨x', p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  simp only [curl_apply, sum_add_distrib, sum_sub_distrib]
  rw [← he p.dir1, ← he p.dir2, sum_filter_map_eq_add, sum_filter_map_eq_add]

end Curl

section BlockAverage

variable [Fintype ι] [DecidableEq ι]

/-- **The block average of a pulled-back field** is the block average of the field from the image
site. -/
theorem blockAverage_comp_map (he : ∀ μ, φ (e' μ) = e μ) (L : ℕ) (A : LatticeLink X ι → ℝ)
    (x : X') (μ : ι) :
    blockAverage e' L (fun l ↦ A ⟨φ l.site, l.dir⟩) x μ = blockAverage e L A (φ x) μ := by
  simp only [blockAverage, pathSum_comp_map he]

/-- **The block average of a pushed-forward field** is the sum of the block averages from the
points of the fibre. -/
theorem blockAverage_fiberSum [Fintype X'] [DecidableEq X] (he : ∀ μ, φ (e' μ) = e μ) (L : ℕ)
    (A : LatticeLink X' ι → ℝ) (x : X) (μ : ι) :
    blockAverage e L (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), A ⟨x', l.dir⟩) x μ =
      ∑ x' ∈ univ.filter (fun x' ↦ φ x' = x), blockAverage e' L A x' μ := by
  simp only [blockAverage, pathSum_fiberSum he, mul_sum, sum_add_distrib]
  congr 1
  exact (Finset.sum_comm.trans (sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
    (sum_congr rfl fun _ _ ↦ Finset.sum_comm))).symm

end BlockAverage

/-- **Pullback against a field is the field against the pushforward**: a sum over the plaquettes
of `X'` of a pulled-back function against `G` is the sum over the plaquettes of `X` against the
fibre sums of `G`. -/
theorem sum_comp_map_mul_eq_sum_mul_fiberSum [LinearOrder ι] [Fintype ι] [Fintype X]
    [Fintype X'] [DecidableEq X] (F : LatticePlaquette X ι → ℝ) (G : LatticePlaquette X' ι → ℝ) :
    ∑ p', F ⟨φ p'.site, p'.dir1, p'.dir2, p'.dir1_lt_dir2⟩ * G p' =
      ∑ p, F p * ∑ x' ∈ univ.filter (fun x' ↦ φ x' = p.site),
        G ⟨x', p.dir1, p.dir2, p.dir1_lt_dir2⟩ := by
  rw [← sum_fiberwise univ fun p' : LatticePlaquette X' ι ↦
    (⟨φ p'.site, p'.dir1, p'.dir2, p'.dir1_lt_dir2⟩ : LatticePlaquette X ι)]
  refine sum_congr rfl fun p _ ↦ ?_
  rw [mul_sum]
  have hback : ∀ p' : LatticePlaquette X' ι,
      (⟨φ p'.site, p'.dir1, p'.dir2, p'.dir1_lt_dir2⟩ : LatticePlaquette X ι) = p →
      (⟨p'.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ : LatticePlaquette X' ι) = p' := by
    rintro p' rfl
    rfl
  refine sum_nbij' (fun p' ↦ p'.site) (fun x' ↦ ⟨x', p.dir1, p.dir2, p.dir1_lt_dir2⟩)
    (fun p' hp ↦ ?_) (fun x' hx ↦ ?_) (fun p' hp ↦ hback p' (mem_filter.1 hp).2)
    (fun _ _ ↦ rfl) (fun p' hp ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hp ⊢
    rw [← hp]
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact LatticePlaquette.ext hx rfl rfl
  · rw [(mem_filter.1 hp).2, hback p' (mem_filter.1 hp).2]

end Map

/-! ### The reduction of the tori -/

section Torus

variable {m n : ℕ}

variable (ι) in
/-- **The reduction of the torus** `(ℤ/n)^ι → (ℤ/m)^ι` for `m ∣ n`, coordinatewise. -/
noncomputable def torusReduce (h : m ∣ n) : (ι → ZMod n) →+ (ι → ZMod m) :=
  (ZMod.castHom h (ZMod m)).toAddMonoidHom.compLeft ι

theorem torusReduce_apply (h : m ∣ n) (x : ι → ZMod n) (μ : ι) :
    torusReduce ι h x μ = ZMod.castHom h (ZMod m) (x μ) :=
  rfl

/-- The reduction is the coordinatewise covering projection of `ZMod.torusSupDist_castHom_le`. -/
theorem coe_torusReduce (h : m ∣ n) :
    ⇑(torusReduce ι h) = fun x μ ↦ ZMod.castHom h (ZMod m) (x μ) :=
  rfl

theorem val_torusReduce [NeZero m] [NeZero n] (h : m ∣ n) (x : ι → ZMod n) (μ : ι) :
    (torusReduce ι h x μ).val = (x μ).val % m := by
  rw [torusReduce_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

/-- The reduction maps the unit steps to the unit steps. -/
theorem torusReduce_single [DecidableEq ι] (h : m ∣ n) (μ : ι) :
    torusReduce ι h (Pi.single μ 1) = Pi.single μ 1 := by
  ext ν
  rw [torusReduce_apply]
  by_cases hν : ν = μ
  · subst hν
    simp only [Pi.single_eq_same]
    exact map_one _
  · simp only [Pi.single_eq_of_ne hν]
    exact map_zero _

variable {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

/-- **The reduction keeps the offsets in the blocks.** -/
theorem torusBlockOffset_torusReduce (h : N ∣ P) (x : ι → ZMod (L * P)) :
    torusBlockOffset L N (torusReduce ι (mul_dvd_mul_left L h) x) = torusBlockOffset L P x := by
  ext μ
  simp only [torusBlockOffset, val_torusReduce, Nat.mod_mod_of_dvd _ (dvd_mul_right L N)]

omit [NeZero L] [NeZero N] in
/-- **The reduction maps block centres to block centres.** -/
theorem torusReduce_torusBlockCenter (h : N ∣ P) (z : ι → ZMod P) :
    torusReduce ι (mul_dvd_mul_left L h) (torusBlockCenter L P z) =
      torusBlockCenter L N (torusReduce ι h z) := by
  ext μ
  simp only [torusBlockCenter, torusReduce_apply, map_natCast]
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    ZMod.natCast_eq_natCast_iff']
  have h1 := Nat.mod_add_div (z μ).val N
  have key : L * (z μ).val + L / 2 = L * ((z μ).val % N) + L / 2 + L * N * ((z μ).val / N) := by
    conv_lhs => rw [← h1]
    ring
  rw [key, Nat.add_mul_mod_self_left]

/-- **The fibre of a block centre consists of block centres.** -/
theorem eq_torusBlockCenter_of_torusReduce_eq (h : N ∣ P) {x : ι → ZMod (L * P)}
    {z : ι → ZMod N} (hx : torusReduce ι (mul_dvd_mul_left L h) x = torusBlockCenter L N z) :
    x = torusBlockCenter L P (torusBlockIndex L P x) := by
  have h0 : torusBlockOffset L P x = 0 := by
    rw [← torusBlockOffset_torusReduce h, hx, torusBlockOffset_torusBlockCenter]
  calc x = torusBlockCenter L P (torusBlockIndex L P x) +
        (fun μ ↦ (torusBlockOffset L P x μ : ZMod (L * P))) :=
        (torusBlockCenter_torusBlockIndex_add_torusBlockOffset x).symm
    _ = torusBlockCenter L P (torusBlockIndex L P x) := by
        rw [h0]
        ext μ
        simp

variable [Fintype ι] [DecidableEq ι] (o : List ι)

omit [Fintype ι] [DecidableEq ι] in
/-- The reduction keeps the last step of the axial contour of a site. -/
theorem torusAxialLastStep_torusReduce (h : N ∣ P) (x : ι → ZMod (L * P)) :
    torusAxialLastStep o (torusReduce ι (mul_dvd_mul_left L h) x) = torusAxialLastStep o x := by
  unfold torusAxialLastStep
  rw [torusBlockOffset_torusReduce h]

omit [Fintype ι] in
/-- **The reduction maps the axial trees onto the axial trees.** -/
theorem torusAxialLink_torusReduce (h : N ∣ P) (x : ι → ZMod (L * P)) :
    torusAxialLink o (torusReduce ι (mul_dvd_mul_left L h) x) =
      (torusAxialLink o x).map fun l ↦ ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  unfold torusAxialLink
  rw [torusAxialLastStep_torusReduce o h, Option.map_map]
  congr 1
  funext s
  split_ifs with hs <;> simp [hs, map_sub, torusReduce_single]

variable {o}

omit [Fintype ι] in
/-- **A pulled-back field in axial gauge is in axial gauge.** -/
theorem axial_comp_torusReduce (h : N ∣ P) {A : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hA : ∀ x l, torusAxialLink o x = some l → A l = 0) (x : ι → ZMod (L * P))
    (l : LatticeLink (ι → ZMod (L * P)) ι) (hl : torusAxialLink o x = some l) :
    A ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ = 0 :=
  hA _ _ (by rw [torusAxialLink_torusReduce o h x, hl, Option.map_some])

/-- **A pushed-forward field in axial gauge is in axial gauge**: every lift of a link of an axial
tree is a link of an axial tree. -/
theorem axial_fiberSum (h : N ∣ P) {w : LatticeLink (ι → ZMod (L * P)) ι → ℝ}
    (hw : ∀ x l, torusAxialLink o x = some l → w l = 0) (x : ι → ZMod (L * N))
    (l : LatticeLink (ι → ZMod (L * N)) ι) (hl : torusAxialLink o x = some l) :
    ∑ y' ∈ univ.filter (fun y' ↦ torusReduce ι (mul_dvd_mul_left L h) y' = l.site),
      w ⟨y', l.dir⟩ = 0 := by
  refine sum_eq_zero fun y' hy' ↦ ?_
  obtain ⟨⟨μ, b⟩, hs, rfl⟩ := Option.map_eq_some_iff.1 hl
  have hs' : torusAxialLastStep o x = some (μ, b) := hs
  rw [mem_filter] at hy'
  cases b
  · refine hw y' _ ?_
    have : torusAxialLastStep o y' = some (μ, false) := by
      rw [← torusAxialLastStep_torusReduce o h, hy'.2]
      exact hs'
    simp [torusAxialLink, this]
  · refine hw (y' + Pi.single μ 1) _ ?_
    have : torusAxialLastStep o (y' + Pi.single μ 1) = some (μ, true) := by
      rw [← torusAxialLastStep_torusReduce o h, map_add, torusReduce_single, hy'.2]
      simpa using hs'
    simp [torusAxialLink, this]

omit [NeZero L] [NeZero N] in
/-- **The block average commutes with the pullback.** -/
theorem torusBlockAverage_comp_torusReduce (h : N ∣ P) (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusBlockAverage L P (fun l ↦ A ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun c ↦ torusBlockAverage L N A ⟨torusReduce ι h c.site, c.dir⟩ := by
  funext c
  rw [torusBlockAverage_apply, torusBlockAverage_apply,
    blockAverage_comp_map (torusReduce_single _), torusReduce_torusBlockCenter]

/-- **The pushforward of a field with block average `0` has block average `0`**: the fibre of a
block centre consists of block centres. -/
theorem torusBlockAverage_fiberSum_eq_zero (h : N ∣ P) {w : LatticeLink (ι → ZMod (L * P)) ι → ℝ}
    (hw : torusBlockAverage L P w = 0) :
    torusBlockAverage L N (fun l ↦ ∑ x' ∈ univ.filter
      (fun x' ↦ torusReduce ι (mul_dvd_mul_left L h) x' = l.site), w ⟨x', l.dir⟩) = 0 := by
  funext c
  rw [Pi.zero_apply, torusBlockAverage_apply,
    blockAverage_fiberSum (φ := torusReduce ι (mul_dvd_mul_left L h)) (torusReduce_single _)]
  refine sum_eq_zero fun x' hx' ↦ ?_
  have hc := eq_torusBlockCenter_of_torusReduce_eq h (mem_filter.1 hx').2
  have h0 : torusBlockAverage L P w ⟨torusBlockIndex L P x', c.dir⟩ = 0 := by rw [hw]; rfl
  rw [torusBlockAverage_apply] at h0
  rw [hc]
  exact h0

end Torus

end LatticeGauge.Abelian

/-! ### The minimiser under the cover -/

namespace LatticeGauge

open Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {o : List ι}

/-- **The Euler–Lagrange equation of the abelian minimiser, on fields**: the curl of the
minimiser `H b` (extended by zero on the axial trees) is orthogonal to the curl of every field in
axial gauge with block average `0`. -/
theorem curl_abelianMinimizer_dotProduct_curl_eq_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (b : LatticeLink (ι → ZMod N) ι → ℝ) {w : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (hw : ∀ x l, torusAxialLink o x = some l → w l = 0) (hQ : torusBlockAverage L N w = 0) :
    curl (Pi.single · 1) (axialExtend L N o (abelianMinimizer L N o *ᵥ b)) ⬝ᵥ
      curl (Pi.single · 1) w = 0 := by
  set y : AxialLink L N o → ℝ := fun l ↦ w l
  have hy : axialExtend L N o y = w := axialExtend_restrict hw
  have hc : ∀ v, curl (Pi.single · 1) (axialExtend L N o v) = axialCurlMatrix L N o *ᵥ v :=
    fun v ↦ by
      rw [axialCurlMatrix, mul_axialExtendMatrix_mulVec, curlMatrix_mulVec]
      rfl
  have hTy : axialBlockAverage L N o *ᵥ y = 0 := by rw [axialBlockAverage_mulVec, hy, hQ]
  rw [← hy, hc, hc, mulVec_mulVec, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    mulVec_mulVec, transpose_axialCurlMatrix_mul_minimizer_mul ho ho', ← mulVec_mulVec, hTy,
    mulVec_zero, zero_dotProduct]

/-- **Uniqueness of the minimiser**: two fields in axial gauge with the same block average, each
orthogonal in curl to the fields in axial gauge with block average `0`, are equal. -/
theorem eq_of_forall_curl_dotProduct_eq_zero (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {A₁ A₂ : LatticeLink (ι → ZMod (L * N)) ι → ℝ}
    (h₁ : ∀ x l, torusAxialLink o x = some l → A₁ l = 0)
    (h₂ : ∀ x l, torusAxialLink o x = some l → A₂ l = 0)
    (hQ : torusBlockAverage L N A₁ = torusBlockAverage L N A₂)
    (hE₁ : ∀ w : LatticeLink (ι → ZMod (L * N)) ι → ℝ,
      (∀ x l, torusAxialLink o x = some l → w l = 0) → torusBlockAverage L N w = 0 →
        curl (Pi.single · 1) A₁ ⬝ᵥ curl (Pi.single · 1) w = 0)
    (hE₂ : ∀ w : LatticeLink (ι → ZMod (L * N)) ι → ℝ,
      (∀ x l, torusAxialLink o x = some l → w l = 0) → torusBlockAverage L N w = 0 →
        curl (Pi.single · 1) A₂ ⬝ᵥ curl (Pi.single · 1) w = 0) :
    A₁ = A₂ := by
  have hw : ∀ x l, torusAxialLink o x = some l → (A₁ - A₂) l = 0 := fun x l hl ↦ by
    simp [h₁ x l hl, h₂ x l hl]
  have hQw : torusBlockAverage L N (A₁ - A₂) = 0 := by rw [map_sub, hQ, sub_self]
  have hcc : curl (Pi.single · 1) (A₁ - A₂) ⬝ᵥ curl (Pi.single · 1) (A₁ - A₂) = 0 := by
    rw [show curl (Pi.single · 1) (A₁ - A₂) ⬝ᵥ curl (Pi.single · 1) (A₁ - A₂) =
        curl (Pi.single · 1) A₁ ⬝ᵥ curl (Pi.single · 1) (A₁ - A₂) -
          curl (Pi.single · 1) A₂ ⬝ᵥ curl (Pi.single · 1) (A₁ - A₂) by
        rw [← sub_dotProduct, ← map_sub], hE₁ _ hw hQw, hE₂ _ hw hQw, sub_self]
  exact sub_eq_zero.1 (eq_zero_of_curl_eq_zero ho ho' (dotProduct_self_eq_zero.1 hcc) hw hQw)

/-- **The abelian minimiser commutes with the pullback of finite torus covers** (research note
RS20 (24.27)): for `N ∣ P` and coarse data `b` on `(ℤ/N)^ι`, the minimiser on `(ℤ/LP)^ι` of the
pulled-back data is the pullback of the minimiser on `(ℤ/LN)^ι`, both extended by zero on the
axial trees. -/
theorem axialExtend_abelianMinimizer_mulVec_comp (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (h : N ∣ P)
    (b : LatticeLink (ι → ZMod N) ι → ℝ) :
    axialExtend L P o (abelianMinimizer L P o *ᵥ fun c ↦ b ⟨torusReduce ι h c.site, c.dir⟩) =
      fun l ↦ axialExtend L N o (abelianMinimizer L N o *ᵥ b)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  set A := axialExtend L N o (abelianMinimizer L N o *ᵥ b)
  have hA : ∀ x l, torusAxialLink o x = some l → A l = 0 :=
    fun _ _ hl ↦ axialExtend_of_torusAxialLink _ hl
  have hT : ∀ {M : ℕ} [NeZero M] (b' : LatticeLink (ι → ZMod M) ι → ℝ),
      torusBlockAverage L M (axialExtend L M o (abelianMinimizer L M o *ᵥ b')) = b' := by
    intro M _ b'
    rw [← axialBlockAverage_mulVec, mulVec_mulVec, axialBlockAverage_mul_minimizer ho ho',
      one_mulVec]
  refine eq_of_forall_curl_dotProduct_eq_zero ho ho'
    (fun _ _ hl ↦ axialExtend_of_torusAxialLink _ hl) (axial_comp_torusReduce h hA) ?_
    (fun w hw hQ ↦ curl_abelianMinimizer_dotProduct_curl_eq_zero ho ho' _ hw hQ) ?_
  · rw [hT, torusBlockAverage_comp_torusReduce h, hT]
  · intro w hw hQ
    have key := curl_abelianMinimizer_dotProduct_curl_eq_zero ho ho' b (axial_fiberSum h hw)
      (torusBlockAverage_fiberSum_eq_zero h hQ)
    change Abelian.curl (Pi.single · 1) _ ⬝ᵥ Abelian.curl (Pi.single · 1) _ = 0 at key ⊢
    simp only [dotProduct, curl_fiberSum (torusReduce_single _)] at key
    simp only [dotProduct, curl_comp_map (torusReduce_single _)]
    rw [sum_comp_map_mul_eq_sum_mul_fiberSum]
    exact key

/-- **The fibre sum of the kernel** (research note RS20 (24.28)): for `N ∣ P`, the kernel of the
minimiser on `(ℤ/LN)^ι` at the reduction of a fine link `a` and a coarse link `c` is the sum of
the kernel on `(ℤ/LP)^ι` at `a` over the lifts `c'` of `c`, each distinct lift once. -/
theorem axialExtend_abelianMinimizer_mulVec_single_torusReduce (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (h : N ∣ P) (c : LatticeLink (ι → ZMod N) ι)
    (a : LatticeLink (ι → ZMod (L * P)) ι) :
    axialExtend L N o (abelianMinimizer L N o *ᵥ Pi.single c 1)
        ⟨torusReduce ι (mul_dvd_mul_left L h) a.site, a.dir⟩ =
      ∑ c' ∈ univ.filter (fun c' : LatticeLink (ι → ZMod P) ι ↦
          (⟨torusReduce ι h c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) = c),
        axialExtend L P o (abelianMinimizer L P o *ᵥ Pi.single c' 1) a := by
  have key := congrFun (axialExtend_abelianMinimizer_mulVec_comp ho ho' h (Pi.single c 1)) a
  rw [← key]
  have hb : (fun c'' : LatticeLink (ι → ZMod P) ι ↦
      (Pi.single c (1 : ℝ) : LatticeLink (ι → ZMod N) ι → ℝ) ⟨torusReduce ι h c''.site, c''.dir⟩) =
      ∑ c' ∈ univ.filter (fun c' : LatticeLink (ι → ZMod P) ι ↦
        (⟨torusReduce ι h c'.site, c'.dir⟩ : LatticeLink (ι → ZMod N) ι) = c), Pi.single c' 1 := by
    funext c''
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hb, mulVec_sum, map_sum, Finset.sum_apply]

/-- **The abelian background field commutes with the pullback of finite torus covers**: for
`N ∣ P` and coarse data `B` on `(ℤ/N)^ι` with values in a C⋆-algebra, the background field on
`(ℤ/LP)^ι` of the pulled-back data is the pullback of the background field on `(ℤ/LN)^ι`. -/
theorem abelianBackground_comp {A : Type*} [CStarAlgebra A] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (h : N ∣ P) (B : LatticeLink (ι → ZMod N) ι → A) :
    abelianBackground L P o (fun c ↦ B ⟨torusReduce ι h c.site, c.dir⟩) =
      fun l ↦ abelianBackground L N o B ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  funext l
  refine sub_eq_zero.1 (SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_)
  have h1 := congrFun (map_abelianBackground (L := L) (N := P) (o := o) φ
    (fun c ↦ B ⟨torusReduce ι h c.site, c.dir⟩)) l
  have h2 := congrFun (map_abelianBackground (L := L) (N := N) (o := o) φ B)
    ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩
  rw [map_sub, sub_eq_zero, h1, h2]
  exact congrFun (axialExtend_abelianMinimizer_mulVec_comp ho ho' h fun c ↦ φ (B c)) l

end LatticeGauge
