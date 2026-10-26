/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxLayer
public import GibbsMeasure.Model.AbelianGauge.ChamberReduction

/-!
# Cochains of a box of the infinite lattice on the tori

A cochain `f` of `ℤ^{n+1}` supported deep in a box `B` is read on a torus `p : ℤ^{n+1} →+ X`
injective on `B` by summing, at a torus cell, the values at the cells over it based in `B`
(`boxPush`). Deep in the box this is the transport of `f`; off the image of the box it vanishes.
The lattice operators are local and translation invariant, so they commute with this reading:

* `boxPush_apply_of_eq` (the value at the image of a cell near the box), `boxPush_apply_of_forall`
  (the value off the image of the box);
* `coboundary_boxPush` (the curl of `1`-cochains), `codiff_boxPush` (the divergence) and
  `codiff_coboundary_boxPush` (`d* d`), for cochains supported at depth `1` and `2`;
* `sum_boxPush`, `prod_boxPush`: sums and products over the torus cells of a function vanishing at
  `0` are sums and products over the box cells.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), proof of thm:diag-polynomial-reduction (the fixed support boxes of the volume transport).
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {X : Type*} [AddCommGroup X] [DecidableEq X]
  (p : (Fin (n + 1) → ℤ) →+ X)

/-! ### Reading a box cochain on the torus -/

section Push

variable {R : Type*} [AddCommMonoid R] {k : ℕ}

variable (B) in
/-- **A cochain of `ℤ^{n+1}` read on the torus through the box**: the value at a torus cell is the
sum of the values at the cells of `ℤ^{n+1}` over it based in `B`. -/
def boxPush (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R) :
    CubicalCell X (Fin (n + 1)) k → R :=
  fun c ↦ ∑ x ∈ B with p x = c.site, f ⟨x, c.dirs⟩

variable {p}

theorem boxPush_apply_of_mem (hp : Set.InjOn p B)
    (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R) {x : Fin (n + 1) → ℤ} (hx : x ∈ B)
    (c : CubicalCell X (Fin (n + 1)) k) (hc : c.site = p x) :
    boxPush B p f c = f ⟨x, c.dirs⟩ := by
  refine Finset.sum_eq_single_of_mem x (Finset.mem_filter.2 ⟨hx, hc.symm⟩) fun x' hx' hne ↦ ?_
  have h := Finset.mem_filter.1 hx'
  exact absurd (hp h.1 hx (h.2.trans hc)) hne

theorem boxPush_apply_of_forall (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R)
    {c : CubicalCell X (Fin (n + 1)) k} (hc : ∀ x ∈ B, p x ≠ c.site) : boxPush B p f c = 0 :=
  Finset.sum_eq_zero fun x hx ↦ absurd (Finset.mem_filter.1 hx).2 (hc x (Finset.mem_filter.1 hx).1)

/-- **The value at the image of a cell near the box**: for `f` supported at depth `d` and `z`
within `d` of a site `x` of the box, the torus value at the image of `z` is `f` at `z`. -/
theorem boxPush_apply_of_eq (hp : Set.InjOn p B)
    {f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R} {d : ℕ}
    (hf : ∀ c, f c ≠ 0 → IsInnerIn B d c.site) {x z : Fin (n + 1) → ℤ} (hx : x ∈ B)
    (hz : ∀ μ, |z μ - x μ| ≤ d) (c : CubicalCell X (Fin (n + 1)) k) (hc : c.site = p z) :
    boxPush B p f c = f ⟨z, c.dirs⟩ := by
  by_cases hzB : z ∈ B
  · exact boxPush_apply_of_mem hp f hzB c hc
  have hfz : f ⟨z, c.dirs⟩ = 0 := by
    by_contra h
    exact hzB (hf _ h).mem
  rw [hfz]
  refine Finset.sum_eq_zero fun x' hx' ↦ ?_
  obtain ⟨hx'B, hx'c⟩ := Finset.mem_filter.1 hx'
  by_contra h
  have hin := hf _ h
  have hmem : x' + (x - z) ∈ B := hin _ fun μ ↦ by
    rw [Pi.sub_apply, abs_sub_comm]
    exact hz μ
  have hpx : p (x' + (x - z)) = p x := by
    rw [map_add, map_sub, hx'c, hc]
    abel
  have e : x' - z = 0 := by rw [← sub_eq_zero.2 (hp hmem hx hpx)]; abel
  exact hzB (sub_eq_zero.1 e ▸ hx'B)

/-- **The value off the image of the box**: for `f` supported at depth `d` and a torus site `y`
outside the image of `B`, the torus value at `y + p v`, `|v| ≤ d`, vanishes. -/
theorem boxPush_apply_add_of_forall {f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R}
    {d : ℕ} (hf : ∀ c, f c ≠ 0 → IsInnerIn B d c.site) {y : X} (hy : ∀ x ∈ B, p x ≠ y)
    {v : Fin (n + 1) → ℤ} (hv : ∀ μ, |v μ| ≤ d) (c : CubicalCell X (Fin (n + 1)) k)
    (hc : c.site = y + p v) : boxPush B p f c = 0 := by
  refine Finset.sum_eq_zero fun x' hx' ↦ ?_
  obtain ⟨-, hx'c⟩ := Finset.mem_filter.1 hx'
  by_contra h
  have hmem : x' + -v ∈ B := (hf _ h) _ fun μ ↦ by rw [Pi.neg_apply, abs_neg]; exact hv μ
  refine hy _ hmem ?_
  rw [map_add, map_neg, hx'c, hc]
  abel

/-- The coordinates of a unit step, of its negative and of the difference of two unit steps are
at most `1` in absolute value. -/
theorem abs_single_le (ν μ : Fin (n + 1)) : |(Pi.single ν (1 : ℤ) : Fin (n + 1) → ℤ) μ| ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem abs_single_sub_single_le (ν ν' μ : Fin (n + 1)) :
    |(Pi.single ν (1 : ℤ) - Pi.single ν' 1 : Fin (n + 1) → ℤ) μ| ≤ 1 := by
  rw [Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

/-- **Products over the torus cells through the box**: for `G c 0 = 1`, the product of
`G c (f_X c)` over the torus cells, `f_X` the torus reading of `f`, is the product over the cells of
`ℤ^{n+1}` based in `B`. -/
@[to_additive /-- **Sums over the torus cells through the box**: for `G c 0 = 0`, the sum of
`G c (f_X c)` over the torus cells, `f_X` the torus reading of `f`, is the sum over the cells of
`ℤ^{n+1}` based in `B`. -/]
theorem prod_boxPush [Fintype X] (hp : Set.InjOn p B) {M : Type*} [CommMonoid M]
    (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R)
    (G : CubicalCell X (Fin (n + 1)) k → R → M) (hG : ∀ c, G c 0 = 1) :
    ∏ c, G c (boxPush B p f c) = ∏ x ∈ B, ∏ I, G ⟨p x, I⟩ (f ⟨x, I⟩) := by
  classical
  rw [← (equivProd (X := X) (ι := Fin (n + 1)) (k := k)).symm.prod_comp, Fintype.prod_prod_type]
  rw [← Finset.prod_subset (Finset.subset_univ (B.image p)) fun y _ hy ↦
    Finset.prod_eq_one fun I _ ↦ by
      rw [equivProd_symm_apply, boxPush_apply_of_forall f fun x hx h ↦
        hy (Finset.mem_image.2 ⟨x, hx, h⟩), hG]]
  rw [Finset.prod_image fun x hx x' hx' h ↦ hp hx hx' h]
  refine Finset.prod_congr rfl fun x hx ↦ Finset.prod_congr rfl fun I _ ↦ ?_
  rw [equivProd_symm_apply, boxPush_apply_of_mem hp f hx _ rfl]

variable {R : Type*} [CommRing R] {f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R}

/-- The torus values of a box `1`-cochain supported at depth `1` around the image of a box
site. -/
theorem boxPush_linkEquiv_near (hp : Set.InjOn p B) (hf : ∀ c, f c ≠ 0 → IsInnerIn B 1 c.site)
    {x : Fin (n + 1) → ℤ} (hx : x ∈ B) :
    (∀ ν, boxPush B p f (linkEquiv (p x, ν)) = f (linkEquiv (x, ν))) ∧
    (∀ ν ν', boxPush B p f (linkEquiv (p x + p (Pi.single ν 1), ν')) =
      f (linkEquiv (x + Pi.single ν 1, ν'))) ∧
    (∀ ν ν', boxPush B p f (linkEquiv (p x - p (Pi.single ν 1), ν')) =
      f (linkEquiv (x - Pi.single ν 1, ν'))) ∧
    (∀ ν ν', boxPush B p f (linkEquiv (p x + p (Pi.single ν 1) - p (Pi.single ν' 1), ν')) =
      f (linkEquiv (x + Pi.single ν 1 - Pi.single ν' 1, ν'))) := by
  refine ⟨fun ν ↦ boxPush_apply_of_mem hp f hx _ rfl, fun ν ν' ↦ ?_, fun ν ν' ↦ ?_,
    fun ν ν' ↦ ?_⟩
  · refine boxPush_apply_of_eq hp hf hx (fun μ ↦ ?_) _ (map_add p _ _).symm
    simpa using abs_single_le ν μ
  · refine boxPush_apply_of_eq hp hf hx (fun μ ↦ ?_) _ (map_sub p _ _).symm
    simpa using abs_single_le ν μ
  · refine boxPush_apply_of_eq hp hf hx (z := x + Pi.single ν 1 - Pi.single ν' 1) (fun μ ↦ ?_)
      (linkEquiv (p x + p (Pi.single ν 1) - p (Pi.single ν' 1), ν'))
      (by rw [map_sub, map_add]; rfl)
    simpa [add_sub_assoc] using abs_single_sub_single_le ν ν' μ

/-- The torus values of a box `1`-cochain supported at depth `1` around a site off the image of
the box vanish. -/
theorem boxPush_linkEquiv_far (hf : ∀ c, f c ≠ 0 → IsInnerIn B 1 c.site) {y : X}
    (hy : ∀ x ∈ B, p x ≠ y) :
    (∀ ν, boxPush B p f (linkEquiv (y, ν)) = 0) ∧
    (∀ ν ν', boxPush B p f (linkEquiv (y + p (Pi.single ν 1), ν')) = 0) ∧
    (∀ ν ν', boxPush B p f (linkEquiv (y - p (Pi.single ν 1), ν')) = 0) ∧
    (∀ ν ν', boxPush B p f (linkEquiv (y + p (Pi.single ν 1) - p (Pi.single ν' 1), ν')) = 0) := by
  refine ⟨fun ν ↦ boxPush_apply_of_forall f hy, fun ν ν' ↦ ?_, fun ν ν' ↦ ?_, fun ν ν' ↦ ?_⟩
  · exact boxPush_apply_add_of_forall hf hy (abs_single_le ν) _ rfl
  · refine boxPush_apply_add_of_forall hf hy (v := -Pi.single ν 1) (fun μ ↦ ?_) _
      (by rw [map_neg, ← sub_eq_add_neg]; rfl)
    rw [Pi.neg_apply, abs_neg]
    exact abs_single_le ν μ
  · exact boxPush_apply_add_of_forall hf hy (abs_single_sub_single_le ν ν') _
      (by rw [map_sub, add_sub_assoc]; rfl)

/-- **The curl commutes with reading a box cochain on the torus.** -/
theorem coboundary_boxPush (hp : Set.InjOn p B) (hf : ∀ c, f c ≠ 0 → IsInnerIn B 1 c.site)
    (σ : CubicalCell X (Fin (n + 1)) 2) :
    coboundary (fun μ ↦ p (Pi.single μ 1)) 1 (boxPush B p f) σ =
      boxPush B p (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 f)
        σ := by
  obtain ⟨⟨y, ⟨μ, ν⟩, h⟩, rfl⟩ := plaquetteEquiv.surjective σ
  by_cases hy : ∃ x ∈ B, p x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨t0, t1, -, -⟩ := boxPush_linkEquiv_near hp hf hx
    rw [boxPush_apply_of_mem hp _ hx _ rfl,
      show (⟨x, (plaquetteEquiv (p x, ⟨(μ, ν), h⟩)).dirs⟩ : CubicalCell _ (Fin (n + 1)) 2) =
        plaquetteEquiv (x, ⟨(μ, ν), h⟩) from rfl, coboundary_one_apply _ _ h,
      coboundary_one_apply _ _ h, t0, t0, t1, t1]
    rfl
  · push Not at hy
    obtain ⟨s0, s1, -, -⟩ := boxPush_linkEquiv_far hf hy
    rw [boxPush_apply_of_forall _ hy, coboundary_one_apply _ _ h, s0, s0, s1, s1]
    ring

/-- **The divergence commutes with reading a box cochain on the torus.** -/
theorem codiff_boxPush (hp : Set.InjOn p B) (hf : ∀ c, f c ≠ 0 → IsInnerIn B 1 c.site)
    (v : CubicalCell X (Fin (n + 1)) 0) :
    codiff (fun μ ↦ p (Pi.single μ 1)) 0 (boxPush B p f) v =
      boxPush B p (codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 0 f)
        v := by
  obtain ⟨y, rfl⟩ := vertexEquiv.surjective v
  by_cases hy : ∃ x ∈ B, p x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨t0, -, t2, -⟩ := boxPush_linkEquiv_near hp hf hx
    rw [boxPush_apply_of_mem hp _ hx _ rfl,
      show (⟨x, (vertexEquiv (p x) : CubicalCell X (Fin (n + 1)) 0).dirs⟩ :
        CubicalCell _ (Fin (n + 1)) 0) = vertexEquiv x from rfl, codiff_zero_apply,
      codiff_zero_apply]
    simp only [t0, t2]
    rfl
  · push Not at hy
    obtain ⟨s0, -, s2, -⟩ := boxPush_linkEquiv_far hf hy
    rw [boxPush_apply_of_forall _ hy, codiff_zero_apply]
    simp only [s0, s2, sub_self, Finset.sum_const_zero]

/-- **`d* d` commutes with reading a box cochain on the torus.** -/
theorem codiff_coboundary_boxPush (hp : Set.InjOn p B) (hf : ∀ c, f c ≠ 0 → IsInnerIn B 1 c.site)
    (b : CubicalCell X (Fin (n + 1)) 1) :
    codiff (fun μ ↦ p (Pi.single μ 1)) 1 (coboundary (fun μ ↦ p (Pi.single μ 1)) 1
      (boxPush B p f)) b =
      boxPush B p (codiff (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1
        (coboundary (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) 1 f)) b := by
  obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective b
  by_cases hy : ∃ x ∈ B, p x = y
  · obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨t0, t1, t2, t3⟩ := boxPush_linkEquiv_near hp hf hx
    rw [boxPush_apply_of_mem hp _ hx _ rfl,
      show (⟨x, (linkEquiv (p x, μ) : CubicalCell X (Fin (n + 1)) 1).dirs⟩ :
        CubicalCell _ (Fin (n + 1)) 1) = linkEquiv (x, μ) from rfl,
      codiff_coboundary_one_apply, codiff_coboundary_one_apply]
    simp only [t0, t1, t2, t3]
    rfl
  · push Not at hy
    obtain ⟨s0, s1, s2, s3⟩ := boxPush_linkEquiv_far hf hy
    rw [boxPush_apply_of_forall _ hy, codiff_coboundary_one_apply]
    simp only [s0, s1, s2, s3, mul_zero, sub_self, Finset.sum_const_zero]

/-- **Reading a box cochain commutes with a map of the values vanishing at `0`.** -/
theorem boxPush_comp (hp : Set.InjOn p B) {S : Type*} [AddCommMonoid S] {g : R → S}
    (hg : g 0 = 0) (f : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → R)
    (c : CubicalCell X (Fin (n + 1)) 1) :
    boxPush B p (fun b ↦ g (f b)) c = g (boxPush B p f c) := by
  by_cases hc : ∃ x ∈ B, p x = c.site
  · obtain ⟨x, hx, hxc⟩ := hc
    rw [boxPush_apply_of_mem hp _ hx c hxc.symm, boxPush_apply_of_mem hp _ hx c hxc.symm]
  · push Not at hc
    rw [boxPush_apply_of_forall _ hc, boxPush_apply_of_forall _ hc, hg]

theorem boxPush_add (f g : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) k → R) :
    boxPush B p (f + g) = boxPush B p f + boxPush B p g := by
  funext c
  simp only [boxPush, Pi.add_apply, Finset.sum_add_distrib]

end Push

/-! ### Characters of the box links -/

section Character

variable {r : ℝ}

variable (B) in
/-- **The character of the links of a box**: `∏ u_b^{m_b}` over the links `b` of `ℤ^{n+1}` based
in `B`. -/
def boxChar (m : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1) : ℂ :=
  ∏ x ∈ B, ∏ I, ((linkField c ⟨x, I⟩ : Circle) : ℂ) ^ m ⟨x, I⟩

@[simp]
theorem boxChar_zero : boxChar (r := r) B 0 = 1 := by
  funext c
  simp [boxChar]

theorem boxChar_add (m m' : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) :
    boxChar (r := r) B (m + m') = boxChar B m * boxChar B m' := by
  funext c
  simp only [boxChar, Pi.mul_apply, Pi.add_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun I _ ↦
    zpow_add₀ (Circle.coe_ne_zero _) _ _

/-- **The character of a single link** of the box. -/
theorem boxChar_single {b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1} (hb : b.site ∈ B)
    (m : ℤ)
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1) :
    boxChar B (Pi.single b m) c = ((linkField c b : Circle) : ℂ) ^ m := by
  rw [boxChar, Finset.prod_eq_single_of_mem b.site hb fun x _ hx ↦
    Finset.prod_eq_one fun I _ ↦ by
      rw [Pi.single_eq_of_ne fun h ↦ hx (congrArg CubicalCell.site h), zpow_zero]]
  rw [Finset.prod_eq_single_of_mem b.dirs (Finset.mem_univ _) fun I _ hI ↦ by
    rw [Pi.single_eq_of_ne fun h ↦ hI (congrArg CubicalCell.dirs h), zpow_zero]]
  simp

/-- **A box character is a polynomial in the links of its support.** -/
theorem boxChar_mem_linkPolynomialsOn {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    {m : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ} (hm : m ∈ supportedIn Λ) :
    boxChar B m ∈ linkPolynomialsOn (AddMonoidHom.id (Fin (n + 1) → ℤ)) r Λ := by
  have h : boxChar (r := r) B m = ∏ x ∈ B, ∏ I, fun c ↦
      ((linkField c (⟨x, I⟩ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) : Circle) : ℂ) ^
        m ⟨x, I⟩ := by
    funext c
    simp [boxChar, Finset.prod_apply]
  rw [h]
  refine Subalgebra.prod_mem _ fun x _ ↦ Subalgebra.prod_mem _ fun I _ ↦ ?_
  set b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 := ⟨x, I⟩
  by_cases hb : b ∈ Λ
  · obtain ⟨k, hk | hk⟩ := Int.eq_nat_or_neg (m b)
    · have : (fun c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single μ 1)) r 1 ↦ ((linkField c b : Circle) : ℂ) ^ m b) =
          (fun c ↦ ((linkField c b : Circle) : ℂ)) ^ k := by
        funext c
        simp [hk]
      rw [this]
      exact pow_mem (linkField_mem_linkPolynomialsOn _ r hb) k
    · have : (fun c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single μ 1)) r 1 ↦ ((linkField c b : Circle) : ℂ) ^ m b) =
          (fun c ↦ (((linkField c b)⁻¹ : Circle) : ℂ)) ^ k := by
        funext c
        simp [hk, Circle.coe_inv, _root_.zpow_neg, inv_pow]
      rw [this]
      exact pow_mem (linkField_inv_mem_linkPolynomialsOn _ r hb) k
  · have : (fun c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single μ 1)) r 1 ↦ ((linkField c b : Circle) : ℂ) ^ m b) = 1 := by
      funext c
      simp [hm b hb]
    rw [this]
    exact one_mem _

/-- **A polynomial in links of the box is a combination of box characters supported in the same
links.** -/
theorem mem_span_boxChar {Λ : Set (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1)}
    (hΛ : ∀ b ∈ Λ, b.site ∈ B)
    {f : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 → ℂ}
    (hf : f ∈ linkPolynomialsOn (AddMonoidHom.id (Fin (n + 1) → ℤ)) r Λ) :
    f ∈ Submodule.span ℂ (boxChar B '' (supportedIn Λ : Set _)) := by
  classical
  set Mo : Submonoid (Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single μ 1)) r 1 → ℂ) :=
    { carrier := boxChar B '' (supportedIn Λ : Set _)
      one_mem' := ⟨0, zero_mem _, boxChar_zero⟩
      mul_mem' := by
        rintro _ _ ⟨k, hk, rfl⟩ ⟨k', hk', rfl⟩
        exact ⟨k + k', add_mem hk hk', boxChar_add k k'⟩ } with hMo
  set 𝒮 := Algebra.adjoin ℂ (Mo : Set (Configuration (fun μ ↦ (AddMonoidHom.id
    (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 → ℂ))
  have hsupp (b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) (hb : b ∈ Λ) (m : ℤ) :
      (Pi.single b m : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ) ∈ supportedIn Λ :=
    fun b' hb' ↦ by rw [Pi.single_apply, ite_eq_right fun h : b' = b ↦ hb' (h ▸ hb)]
  have hconst (z : ℂ) : (fun _ : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
      (Pi.single μ 1)) r 1 ↦ z) ∈ 𝒮 := by
    have h : (fun _ : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
        (Pi.single μ 1)) r 1 ↦ z) = z • 1 := by
      funext c
      simp
    rw [h]
    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) z
  have hmem : f ∈ 𝒮 := by
    refine Algebra.adjoin_induction (fun g hg ↦ ?_) (fun q ↦ ?_) (fun g g' _ _ hg hg' ↦ ?_)
      (fun g g' _ _ hg hg' ↦ ?_) hf
    · rcases hg with ⟨z, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hconst z
      · refine Algebra.subset_adjoin ⟨Pi.single b 1, hsupp b hb 1, funext fun c ↦ ?_⟩
        rw [boxChar_single (hΛ b hb), zpow_one]
      · refine Algebra.subset_adjoin ⟨Pi.single b (-1), hsupp b hb (-1), funext fun c ↦ ?_⟩
        rw [boxChar_single (hΛ b hb), _root_.zpow_neg_one]
        exact (Circle.coe_inv _).symm
    · have h : algebraMap ℚ (Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ))
          (Pi.single μ 1)) r 1 → ℂ) q = fun _ ↦ (q : ℂ) := by
        funext c
        simp
      rw [h]
      exact hconst _
    · exact add_mem hg hg'
    · exact mul_mem hg hg'
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at hmem
  exact hmem

/-- **A box character read on a torus injective on the box** is the link character of the torus
reading of its exponent. -/
theorem linkChar_boxPush [Fintype X] (hp : Set.InjOn p B)
    (m : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℤ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    linkChar p r (boxPush B p m) c = boxChar B m (torusComap p c) := by
  rw [linkChar, prod_boxPush hp m (fun b a ↦ ((linkField c b : Circle) : ℂ) ^ a)
    fun b ↦ zpow_zero _, boxChar]
  refine Finset.prod_congr rfl fun x _ ↦ Finset.prod_congr rfl fun I _ ↦ ?_
  rw [linkField_comapConfig]

end Character

/-! ### Charges of box monomials -/

section Charge

variable {s : Type*}

variable (B) in
/-- **The charge of a box monomial** at a photon site of `ℤ^{n+1}`: `+1` for each `ψ̄` and `-1`
for each `ψ` over the site. -/
def boxCharge (S : Finset (BoxSpinor B s ×ₗ Fin 2)) (x : Fin (n + 1) → ℤ) : ℤ :=
  ∑ q ∈ S with (ofLex q).1.1.1.1 = x, if (ofLex q).2 = 0 then 1 else -1

omit [AddCommGroup X] [DecidableEq X] in
/-- A box monomial has no charge off the box. -/
theorem boxCharge_eq_zero_of_notMem (S : Finset (BoxSpinor B s ×ₗ Fin 2))
    {x : Fin (n + 1) → ℤ} (hx : x ∉ B) : boxCharge B S x = 0 :=
  Finset.sum_eq_zero fun q hq ↦ absurd ((Finset.mem_filter.1 hq).2 ▸ (ofLex q).1.1.1.2) hx

/-- **The charge of the torus image of a box monomial** at the image of a site of the box is the
box charge. -/
theorem fieldCharge_map_boxGen (hp : Set.InjOn p B) (S : Finset (BoxSpinor B s ×ₗ Fin 2))
    {x : Fin (n + 1) → ℤ} (hx : x ∈ B) :
    fieldCharge (S.map ⟨boxGen p, boxGen_injective p hp⟩) (p x) = boxCharge B S x := by
  rw [fieldCharge, Finset.filter_map, Finset.sum_map, boxCharge]
  refine Finset.sum_congr (Finset.filter_congr fun q _ ↦ ?_) fun q _ ↦ rfl
  exact ⟨fun h ↦ hp (ofLex q).1.1.1.2 hx h, fun h ↦ by
    change p (ofLex q).1.1.1.1 = p x
    rw [h]⟩

end Charge

end AbelianGauge
