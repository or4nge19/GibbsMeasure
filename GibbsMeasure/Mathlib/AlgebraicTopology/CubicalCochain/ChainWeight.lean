/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTrace
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Pullback
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Gaussian weight of the field strength along a chain of slabs

On the variables `(A, z)` of a slab (real values on its `k`-cells, integers on its `(k + 1)`-cells)
the **field strength** is `F = dA + r z` (`slabField`, the variables extended by zero off the slab),
and the **curl** of the integers is `dz` (`slabCurl`). Read on a torus, they are the field
strength and the curl of the torus variables (`slabField_readSlab`, `slabCurl_readSlab`): the
faces of a cell of the slab are cells of the slab, and the periodic extension commutes with `d`.

The **weight of a slab** (`slabWeight`) is `e^{-F²/2}` on the `(k + 1)`-cells of its interior,
`e^{-θ F²}` on those of its lower collar and `e^{-(1/2 - θ) F²}` on those of its upper collar (a
split `θ` of the collar Gaussians, `θ = 1/4` the symmetric one), and the closedness `dz = 0` on
the `(k + 2)`-cells of its interior and of its lower collar. Along a chain of slabs cutting a
torus, each collar is the upper collar of one slab and the lower collar of the next, so **the
product of the weights of the slabs is the Gaussian weight of the torus**
(`prod_slabWeight_readSlab`), for every split:

`∏ⱼ w_j(D_j) = e^{-‖F‖²/2} [dz = 0]`.

The variables of a slab enter continuously through the potentials and discretely through the
integers, so the slab weight and the assembly of the slab from its collars and its interior are
measurable (`measurable_slabWeight`, `measurable_slabAssemble`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-interior-weight`).
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] [LinearOrder ι] [Fintype ι]
  {π : X →+ T} {h : X →+ ℤ} {e : ι → X}

/-! ### Field strength and curl of the variables of a slab -/

section Field

open Classical in
/-- **A function on a finite set of cells, extended by zero.** -/
noncomputable def extendCells {R : Type*} [Zero R] {n : ℕ} (S : Finset (CubicalCell X ι n))
    (u : S → R) : CubicalCell X ι n → R :=
  fun c ↦ if hc : c ∈ S then u ⟨c, hc⟩ else 0

omit [AddCommGroup X] [Fintype ι] in
open Classical in
theorem extendCells_of_mem {R : Type*} [Zero R] {n : ℕ} {S : Finset (CubicalCell X ι n)}
    (u : S → R) {c : CubicalCell X ι n} (hc : c ∈ S) : extendCells S u c = u ⟨c, hc⟩ := by
  simp [extendCells, hc]

variable (e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) {k : ℕ} (r : ℝ)

/-- **The field strength of the variables of a slab**: `dA + r z` at a `(k + 1)`-cell, the
variables extended by zero off the slab. -/
noncomputable def slabField {o H : ℤ} (D : SlabCellVar e hfin δ ℝ ℤ k o H)
    (σ : CubicalCell X ι (k + 1)) : ℝ :=
  coboundary e k (extendCells _ D.1) σ + r * ((extendCells _ D.2 σ : ℤ) : ℝ)

/-- **The curl of the integers of a slab**: `dz` at a `(k + 2)`-cell. -/
noncomputable def slabCurl {o H : ℤ} (D : SlabCellVar e hfin δ ℝ ℤ k o H)
    (Q : CubicalCell X ι (k + 2)) : ℤ :=
  coboundary e (k + 1) (extendCells _ D.2) Q

variable (e' : ι → T)

/-- **The field strength of torus variables**: `dA + r z`. -/
def torusField (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ))
    (σ : CubicalCell T ι (k + 1)) : ℝ :=
  coboundary e' k p.1 σ + r * (p.2 σ : ℝ)

variable {e hfin δ r e'}

/-- **Coboundaries of functions agreeing on the faces of a cell agree there.** -/
theorem coboundary_eq_of_eq_on_faces {R : Type*} [CommRing R] {n : ℕ}
    {u u' : CubicalCell X ι n → R} {σ : CubicalCell X ι (n + 1)}
    (hu : ∀ j b, u (σ.face e j b) = u' (σ.face e j b)) :
    coboundary e n u σ = coboundary e n u' σ := by
  rw [coboundary_eq_sum_faces, coboundary_eq_sum_faces]
  simp only [hu]

/-- **The coboundary of a slab read on a torus** is the coboundary of the torus cochain. -/
theorem coboundary_extendCells_readCells {R : Type*} [CommRing R] {n : ℕ}
    (hπe : ∀ i, π (e i) = e' i) (s : X) {o H : ℤ} (u : CubicalCell T ι n → R)
    {σ : CubicalCell X ι (n + 1)} (hσ : σ ∈ slabWindowCells e hfin δ o H (n + 1)) :
    coboundary e n (extendCells _ (readCells π e hfin δ s o H u)) σ =
      coboundary e' n u (cellProj π (cellTranslate s σ)) := by
  have hface : ∀ j b, extendCells _ (readCells π e hfin δ s o H u) (σ.face e j b) =
      (fun c : CubicalCell X ι n ↦ u ⟨π (c.site + s), c.dirs⟩) (σ.face e j b) := by
    intro j b
    have hw : σ.face e j b ∈ slabWindowCells e hfin δ o H n :=
      (mem_windowCells hfin).2 (face_mem_heightWindow ((mem_windowCells hfin).1 hσ) j b)
    rw [extendCells_of_mem _ hw]
    rfl
  rw [coboundary_eq_of_eq_on_faces (u' := fun c ↦ u ⟨π (c.site + s), c.dirs⟩) hface]
  have hcomp := coboundary_comp (R := R) (e := e) (e' := e') (k := n)
    (φ := fun x ↦ π (x + s)) (fun x i ↦ by simp only [map_add, hπe]; abel) u
  exact congrFun hcomp σ

/-- **The field strength of a slab read on a torus** is the torus field strength. -/
theorem slabField_readSlab (hπe : ∀ i, π (e i) = e' i) (s : X) {o H : ℤ}
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ))
    {σ : CubicalCell X ι (k + 1)} (hσ : σ ∈ slabWindowCells e hfin δ o H (k + 1)) :
    slabField e hfin δ r (readSlab π e hfin δ s o H p) σ =
      torusField r e' p (cellProj π (cellTranslate s σ)) := by
  rw [slabField, torusField, readSlab, coboundary_extendCells_readCells hπe s p.1 hσ,
    extendCells_of_mem _ hσ]
  rfl

/-- **The curl of a slab read on a torus** is the torus curl. -/
theorem slabCurl_readSlab (hπe : ∀ i, π (e i) = e' i) (s : X) {o H : ℤ}
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ))
    {Q : CubicalCell X ι (k + 2)} (hQ : Q ∈ slabWindowCells e hfin δ o H (k + 2)) :
    slabCurl e hfin δ (readSlab π e hfin δ s o H p) Q =
      coboundary e' (k + 1) p.2 (cellProj π (cellTranslate s Q)) :=
  coboundary_extendCells_readCells hπe s p.2 hQ

end Field

/-! ### Products over a torus as products over the blocks of a chain -/

section Blocks

variable {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {m : ℕ} {s : Fin (m + 1) → X}
  {o : Fin (m + 1) → ℤ}

omit [LinearOrder ι] in
/-- **A product over the torus cells is the product over the blocks of a chain**: over the
standard collars (of the offsets `o_j`) and the standard slab interiors, read at `s_j`. -/
theorem prod_torus_eq_prod_blocks [Fintype T] {M : Type*} [CommMonoid M]
    (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ n : ℤ, x = n • (s (Fin.last m) - s 0))
    (hπ : π (s (Fin.last m) - s 0) = 0) (hP : 0 < h (s (Fin.last m) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last m) = o 0)
    (hgap : ∀ j : Fin m, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    {n : ℕ} (f : CubicalCell T ι n → M) :
    ∏ d, f d = (∏ j : Fin m, ∏ c ∈ collarCells e hfin δ (o j.castSucc) n,
        f (cellProj π (cellTranslate (s j.castSucc) c))) *
      ∏ j : Fin m, ∏ c ∈ interiorCells e hfin δ (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ) n,
        f (cellProj π (cellTranslate (s j.castSucc) c)) := by
  rw [← (torusStdEquiv π h e hfin δ s o hsurj hker hπ hP hδ0 hδ ho hgap n).symm.prod_comp,
    Fintype.prod_sigma, Fintype.prod_sum_type]
  simp only [torusStdEquiv_symm_apply, Sum.elim_inl, Sum.elim_inr]
  congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Finset.prod_coe_sort (collarCells e hfin δ (o j.castSucc) n)
      (fun c ↦ f (cellProj π (cellTranslate (s j.castSucc) c)))
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Finset.prod_coe_sort
      (interiorCells e hfin δ (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ) n)
      (fun c ↦ f (cellProj π (cellTranslate (s j.castSucc) c)))

omit [LinearOrder ι] [Fintype ι] in
/-- **The upper collar of a slab is the lower collar of the next slab**, the last read at `s₀`. -/
theorem cellProj_cellTranslate_succ (hπ : π (s (Fin.last m) - s 0) = 0) (j : Fin m) {n : ℕ}
    (c : CubicalCell X ι n) :
    cellProj π (cellTranslate (s j.succ) c) =
      cellProj π (cellTranslate (s (finRotate m j).castSucc) c) := by
  rw [castSucc_finRotate_eq]
  split_ifs with hl
  · refine CubicalCell.ext ?_ rfl
    simp only [cellProj_site, cellTranslate_site, hl]
    apply sub_eq_zero.1
    rw [← map_sub]
    convert hπ using 2
    abel
  · rfl

end Blocks

/-! ### The weight of a slab -/

section Weight

variable (e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) {k : ℕ} (r : ℝ)

open Classical in
/-- **The weight of a slab**, with the split `θ` of the collars: `e^{-F²/2}` on the
`(k + 1)`-cells of its interior, `e^{-θ(c) F²}` on the cells `c` of its lower collar (the standard
collar of the offset `o`) and `e^{-(1/2 - θ(c)) F²}` on the translates by `v` of the cells `c` of
its upper collar (the standard collar of the offset `o'`), and `dz = 0` on the `(k + 2)`-cells of
its interior and of its lower collar. The symmetric split is `θ = 1/4`; an asymmetric split moves
the Gaussian of a collar cell towards the slab whose insertions grow on it. -/
noncomputable def slabWeight (θ : CubicalCell X ι (k + 1) → ℝ) (v : X) (o' : ℤ) {o H : ℤ}
    (D : SlabCellVar e hfin δ ℝ ℤ k o H) : ℝ :=
  (∏ σ ∈ interiorCells e hfin δ o H (k + 1), Real.exp (-slabField e hfin δ r D σ ^ 2 / 2)) *
    (∏ c ∈ collarCells e hfin δ o (k + 1), Real.exp (-(θ c * slabField e hfin δ r D c ^ 2))) *
    (∏ c ∈ collarCells e hfin δ o' (k + 1),
      Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate v c) ^ 2))) *
    ((∏ Q ∈ interiorCells e hfin δ o H (k + 2),
      if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) *
    ∏ Q ∈ collarCells e hfin δ o (k + 2), if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0)

variable {e hfin δ}

omit [LinearOrder ι] in
theorem mem_slabWindowCells_of_mem_interiorCells (hδ0 : 0 ≤ δ) {o H : ℤ} {n : ℕ}
    {c : CubicalCell X ι n} (hc : c ∈ interiorCells e hfin δ o H n) :
    c ∈ slabWindowCells e hfin δ o H n := by
  have := ((mem_interiorCells hfin).1 hc).1
  exact (mem_windowCells hfin).2 (heightWindow_mono (by omega) (by omega) this)

omit [LinearOrder ι] in
theorem mem_slabWindowCells_of_mem_collarCells {o H : ℤ} (hH : o ≤ H) {n : ℕ}
    {c : CubicalCell X ι n} (hc : c ∈ collarCells e hfin δ o n) :
    c ∈ slabWindowCells e hfin δ o H n := by
  have := (mem_collarCells hfin).1 hc
  exact (mem_windowCells hfin).2 (heightWindow_mono (by omega) (by omega) this)

omit [LinearOrder ι] in
theorem cellTranslate_mem_slabWindowCells {v : X} {o o' H : ℤ} (hH : o ≤ H)
    (hv : o' + h v = H) {n : ℕ} {c : CubicalCell X ι n} (hc : c ∈ collarCells e hfin δ o' n) :
    cellTranslate v c ∈ slabWindowCells e hfin δ o H n := by
  have h1 := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := o') (δ := δ) v c).2
    ((mem_collarCells hfin).1 hc)
  rw [hv] at h1
  exact (mem_windowCells hfin).2 (heightWindow_mono (by omega) (by omega) h1)

/-- **The product of the weights of the slabs of a chain is the Gaussian weight of the torus**:
`∏ⱼ w_j(D_j) = e^{-‖F‖²/2} [dz = 0]`, `D_j` the slab `j` read on the torus, cut at the levels
`h(s_j) + o_j`, for every split `θ` of the collars. -/
theorem prod_slabWeight_readSlab [Fintype T] {e' : ι → T} (hπe : ∀ i, π (e i) = e' i)
    (θ : CubicalCell X ι (k + 1) → ℝ) {m : ℕ}
    {s : Fin (m + 1) → X} {o : Fin (m + 1) → ℤ} (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ n : ℤ, x = n • (s (Fin.last m) - s 0))
    (hπ : π (s (Fin.last m) - s 0) = 0) (hP : 0 < h (s (Fin.last m) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last m) = o 0)
    (hgap : ∀ j : Fin m, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (p : (CubicalCell T ι k → ℝ) × (CubicalCell T ι (k + 1) → ℤ)) :
    ∏ j : Fin m, slabWeight e hfin δ r θ (s j.succ - s j.castSucc) (o (finRotate m j).castSucc)
        (readSlab π e hfin δ (s j.castSucc) (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ) p) =
      Real.exp (-(∑ σ, torusField r e' p σ ^ 2) / 2) *
        if coboundary e' (k + 1) p.2 = 0 then 1 else 0 := by
  classical
  have hH : ∀ j : Fin m, o j.castSucc ≤ h (s j.succ - s j.castSucc) + o j.succ := fun j ↦ by
    have := hgap j
    rw [map_sub]
    omega
  have hv : ∀ j : Fin m,
      o (finRotate m j).castSucc + h (s j.succ - s j.castSucc) =
        h (s j.succ - s j.castSucc) + o j.succ := fun j ↦ by
    rw [← apply_succ_eq_apply_castSucc_finRotate ho j, add_comm]
  set g : CubicalCell T ι (k + 1) → ℝ := fun σ ↦ Real.exp (-torusField r e' p σ ^ 2 / 2)
  set qL : CubicalCell X ι (k + 1) → CubicalCell T ι (k + 1) → ℝ := fun c σ ↦
    Real.exp (-(θ c * torusField r e' p σ ^ 2))
  set qU : CubicalCell X ι (k + 1) → CubicalCell T ι (k + 1) → ℝ := fun c σ ↦
    Real.exp (-((1 / 2 - θ c) * torusField r e' p σ ^ 2))
  set χ : CubicalCell T ι (k + 2) → ℝ := fun Q ↦ if coboundary e' (k + 1) p.2 Q = 0 then 1 else 0
  -- each weight in torus terms
  have hw : ∀ j : Fin m, slabWeight e hfin δ r θ (s j.succ - s j.castSucc)
      (o (finRotate m j).castSucc) (readSlab π e hfin δ (s j.castSucc) (o j.castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ) p) =
      (∏ σ ∈ interiorCells e hfin δ (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ)
          (k + 1), g (cellProj π (cellTranslate (s j.castSucc) σ))) *
        (∏ c ∈ collarCells e hfin δ (o j.castSucc) (k + 1),
          qL c (cellProj π (cellTranslate (s j.castSucc) c))) *
        (∏ c ∈ collarCells e hfin δ (o (finRotate m j).castSucc) (k + 1),
          qU c (cellProj π (cellTranslate (s (finRotate m j).castSucc) c))) *
        ((∏ Q ∈ interiorCells e hfin δ (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ)
            (k + 2), χ (cellProj π (cellTranslate (s j.castSucc) Q))) *
          ∏ Q ∈ collarCells e hfin δ (o j.castSucc) (k + 2),
            χ (cellProj π (cellTranslate (s j.castSucc) Q))) := by
    intro j
    rw [slabWeight]
    congr 1
    · congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun σ hσ ↦ ?_
          rw [slabField_readSlab hπe _ p (mem_slabWindowCells_of_mem_interiorCells hδ0 hσ)]
        · refine Finset.prod_congr rfl fun c hc ↦ ?_
          rw [slabField_readSlab hπe _ p (mem_slabWindowCells_of_mem_collarCells (hH j) hc)]
      · refine Finset.prod_congr rfl fun c hc ↦ ?_
        rw [slabField_readSlab hπe _ p (cellTranslate_mem_slabWindowCells (hH j) (hv j) hc),
          cellTranslate_cellTranslate, sub_add_cancel, cellProj_cellTranslate_succ hπ j c]
    · congr 1
      · refine Finset.prod_congr rfl fun Q hQ ↦ ?_
        rw [slabCurl_readSlab hπe _ p (mem_slabWindowCells_of_mem_interiorCells hδ0 hQ)]
      · refine Finset.prod_congr rfl fun Q hQ ↦ ?_
        rw [slabCurl_readSlab hπe _ p (mem_slabWindowCells_of_mem_collarCells (hH j) hQ)]
  simp only [hw, Finset.prod_mul_distrib]
  -- the upper collars are the lower collars of the next slabs
  have hrot : ∏ j : Fin m, ∏ c ∈ collarCells e hfin δ (o (finRotate m j).castSucc) (k + 1),
      qU c (cellProj π (cellTranslate (s (finRotate m j).castSucc) c)) =
      ∏ j : Fin m, ∏ c ∈ collarCells e hfin δ (o j.castSucc) (k + 1),
        qU c (cellProj π (cellTranslate (s j.castSucc) c)) :=
    Fintype.prod_equiv (finRotate m) _ _ fun _ ↦ rfl
  rw [hrot]
  have hqq : ∀ c σ, qL c σ * qU c σ = g σ := fun c σ ↦ by
    simp only [qL, qU, g, ← Real.exp_add]
    congr 1
    ring
  have hcollar : (∏ j : Fin m, ∏ c ∈ collarCells e hfin δ (o j.castSucc) (k + 1),
      qL c (cellProj π (cellTranslate (s j.castSucc) c))) *
      (∏ j : Fin m, ∏ c ∈ collarCells e hfin δ (o j.castSucc) (k + 1),
        qU c (cellProj π (cellTranslate (s j.castSucc) c))) =
      ∏ j : Fin m, ∏ c ∈ collarCells e hfin δ (o j.castSucc) (k + 1),
        g (cellProj π (cellTranslate (s j.castSucc) c)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun c _ ↦ hqq _ _
  -- the torus products
  have hg := prod_torus_eq_prod_blocks hsurj hker hπ hP hδ0 hδ ho hgap (hfin := hfin) g
  have hχ := prod_torus_eq_prod_blocks hsurj hker hπ hP hδ0 hδ ho hgap (hfin := hfin) χ
  have hexp : ∏ σ, g σ = Real.exp (-(∑ σ, torusField r e' p σ ^ 2) / 2) := by
    simp only [g, ← Real.exp_sum]
    congr 1
    rw [← Finset.sum_div, ← Finset.sum_neg_distrib]
  have hind : ∏ Q, χ Q = if coboundary e' (k + 1) p.2 = 0 then 1 else 0 := by
    simp only [χ]
    rw [Finset.prod_boole]
    congr 1
    exact propext ⟨fun h ↦ funext fun Q ↦ h Q (Finset.mem_univ _), fun h Q _ ↦ by rw [h]; rfl⟩
  rw [← hexp, ← hind, hg, hχ, ← hcollar]
  ring

end Weight

/-! ### The collars of an assembled slab -/

section Collar

variable (e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (δ : ℤ) {k : ℕ} (r : ℝ)

/-- **The field strength of the variables of the standard collar of the offset `o`**: `dA + r z`,
extended by zero off the collar. -/
noncomputable def collarField {o : ℤ} (x : CollarCellVar e hfin δ ℝ ℤ k o)
    (σ : CubicalCell X ι (k + 1)) : ℝ :=
  coboundary e k (extendCells _ x.1) σ + r * ((extendCells _ x.2 σ : ℤ) : ℝ)

variable {e hfin δ r}

omit [LinearOrder ι] [Fintype ι] in
/-- **The faces of a translated cell are the translated faces.** -/
theorem face_cellTranslate [DecidableEq ι] (v : X) {n : ℕ} (c : CubicalCell X ι (n + 1))
    (j : (c.dirs : Finset ι)) (b : Bool) :
    (cellTranslate v c).face e j b = cellTranslate v (c.face e j b) := by
  refine CubicalCell.ext ?_ rfl
  cases b
  · simp [cellTranslate, CubicalCell.face]
  · simp only [cellTranslate, CubicalCell.face, ↓reduceIte]
    abel

open Classical in
/-- **The lower collar of an assembled slab carries the lower collar variables.** -/
theorem slabField_slabAssemble_lower {v : X} {o o' H : ℤ} (hH : o ≤ H)
    (x : CollarCellVar e hfin δ ℝ ℤ k o) (w : InteriorCellVar e hfin δ ℝ ℤ k o H)
    (x' : CollarCellVar e hfin δ ℝ ℤ k o') {σ : CubicalCell X ι (k + 1)}
    (hσ : σ ∈ collarCells e hfin δ o (k + 1)) :
    slabField e hfin δ r (slabAssemble e hfin δ v o o' H x w x') σ =
      collarField e hfin δ r x σ := by
  have hface : ∀ j b, extendCells _ (slabAssemble e hfin δ v o o' H x w x').1 (σ.face e j b) =
      extendCells _ x.1 (σ.face e j b) := by
    intro j b
    have hc : σ.face e j b ∈ collarCells e hfin δ o k :=
      (mem_collarCells hfin).2 (face_mem_collar ((mem_collarCells hfin).1 hσ) j b)
    rw [extendCells_of_mem _ (mem_slabWindowCells_of_mem_collarCells hH hc),
      extendCells_of_mem _ hc]
    simp only [slabAssemble, assembleCells, hc, ↓reduceDIte]
  rw [slabField, collarField, coboundary_eq_of_eq_on_faces hface,
    extendCells_of_mem _ (mem_slabWindowCells_of_mem_collarCells hH hσ), extendCells_of_mem _ hσ]
  simp only [slabAssemble, assembleCells, hσ, ↓reduceDIte]

open Classical in
/-- **The upper collar of an assembled slab carries the upper collar variables**, translated. -/
theorem slabField_slabAssemble_upper {v : X} {o o' : ℤ} (hH : o + δ + δ < h v + o')
    (x : CollarCellVar e hfin δ ℝ ℤ k o) (w : InteriorCellVar e hfin δ ℝ ℤ k o (h v + o'))
    (x' : CollarCellVar e hfin δ ℝ ℤ k o') {σ : CubicalCell X ι (k + 1)}
    (hσ : σ ∈ collarCells e hfin δ o' (k + 1)) :
    slabField e hfin δ r (slabAssemble e hfin δ v o o' (h v + o') x w x') (cellTranslate v σ) =
      collarField e hfin δ r x' σ := by
  have hH0 : o ≤ h v + o' := by
    have hc := (mem_collarCells hfin).1 hσ
    have := heightMin_le_heightMax h e σ
    have := hc.1
    have := hc.2
    omega
  -- a translated collar cell is not a collar cell
  have hnot : ∀ {n : ℕ} {c : CubicalCell X ι n}, c ∈ collarCells e hfin δ o' n →
      cellTranslate v c ∉ collarCells e hfin δ o n := by
    intro n c hc hc'
    have h1 := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := o') (δ := δ) v c).2
      ((mem_collarCells hfin).1 hc)
    exact Set.disjoint_left.1 (disjoint_collar_collar (h := h) (e := e) (k := n)
      (a := o) (a' := o' + h v) (δ := δ) (by omega)) ((mem_collarCells hfin).1 hc') h1
  have hassemble : ∀ {n : ℕ} {M : Type} [Zero M] (y : collarCells e hfin δ o n → M)
      (u : interiorCells e hfin δ o (h v + o') n → M) (y' : collarCells e hfin δ o' n → M)
      {c : CubicalCell X ι n} (hc : c ∈ collarCells e hfin δ o' n),
      extendCells _ (assembleCells e hfin δ v o o' (h v + o') y u y') (cellTranslate v c) =
        extendCells _ y' c := by
    intro n M _ y u y' c hc
    rw [extendCells_of_mem _ (cellTranslate_mem_slabWindowCells hH0 (add_comm _ _) hc),
      extendCells_of_mem _ hc]
    simp only [assembleCells, hnot hc, ↓reduceDIte, cellTranslate_neg_cellTranslate, hc]
  have hcomp := coboundary_comp (R := ℝ) (e := e) (e' := e) (k := k) (φ := fun y ↦ y + v)
    (fun y i ↦ by abel) (extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').1)
  have hface : ∀ j b, (fun c : CubicalCell X ι k ↦
      extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').1 ⟨c.site + v, c.dirs⟩)
        (σ.face e j b) = extendCells _ x'.1 (σ.face e j b) := fun j b ↦
    hassemble x.1 w.1 x'.1
      ((mem_collarCells hfin).2 (face_mem_collar ((mem_collarCells hfin).1 hσ) j b))
  have hcob : coboundary e k (extendCells _ (slabAssemble e hfin δ v o o' (h v + o') x w x').1)
      (cellTranslate v σ) = coboundary e k (extendCells _ x'.1) σ := by
    rw [show cellTranslate v σ = ⟨σ.site + v, σ.dirs⟩ from rfl, ← congrFun hcomp σ]
    exact coboundary_eq_of_eq_on_faces hface
  rw [slabField, collarField, hcob]
  congr 2
  exact congrArg (fun z : ℤ ↦ (z : ℝ)) (hassemble x.2 w.2 x'.2 hσ)

end Collar

/-! ### Measurability -/

section Measurable

variable {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {k : ℕ} {r : ℝ}

omit [AddCommGroup X] [Fintype ι] in
open Classical in
theorem continuous_extendCells_apply {n : ℕ} (S : Finset (CubicalCell X ι n))
    (c : CubicalCell X ι n) : Continuous fun A : S → ℝ ↦ extendCells S A c := by
  unfold extendCells
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- The field strength of the variables of a slab depends continuously on the potentials. -/
theorem continuous_slabField {o H : ℤ} (z : slabWindowCells e hfin δ o H (k + 1) → ℤ)
    (σ : CubicalCell X ι (k + 1)) :
    Continuous fun A : slabWindowCells e hfin δ o H k → ℝ ↦ slabField e hfin δ r (A, z) σ := by
  simp only [slabField, coboundary_eq_sum_faces]
  exact (continuous_finsetSum _ fun j _ ↦ continuous_const.mul
    ((continuous_extendCells_apply _ _).sub (continuous_extendCells_apply _ _))).add
      continuous_const

/-- **The slab weight is measurable**: continuous in the potentials, the integers countable. -/
theorem measurable_slabWeight (θ : CubicalCell X ι (k + 1) → ℝ) (v : X) (o' : ℤ) {o H : ℤ} :
    Measurable (slabWeight e hfin δ r θ v o' : SlabCellVar e hfin δ ℝ ℤ k o H → ℝ) := by
  classical
  have hgauss : Measurable fun D : SlabCellVar e hfin δ ℝ ℤ k o H ↦
      (∏ σ ∈ interiorCells e hfin δ o H (k + 1), Real.exp (-slabField e hfin δ r D σ ^ 2 / 2)) *
        (∏ c ∈ collarCells e hfin δ o (k + 1),
          Real.exp (-(θ c * slabField e hfin δ r D c ^ 2))) *
        (∏ c ∈ collarCells e hfin δ o' (k + 1),
          Real.exp (-((1 / 2 - θ c) * slabField e hfin δ r D (cellTranslate v c) ^ 2))) := by
    refine measurable_from_prod_countable_left fun z ↦ Continuous.measurable ?_
    have hF := fun σ ↦ continuous_slabField (r := r) z σ
    exact ((continuous_finsetProd _ fun σ _ ↦ Real.continuous_exp.comp
      (((hF σ).pow 2).neg.div_const 2)).mul (continuous_finsetProd _ fun c _ ↦
        Real.continuous_exp.comp (continuous_const.mul ((hF c).pow 2)).neg)).mul
      (continuous_finsetProd _ fun c _ ↦ Real.continuous_exp.comp
        (continuous_const.mul ((hF _).pow 2)).neg)
  have hind : Measurable fun D : SlabCellVar e hfin δ ℝ ℤ k o H ↦
      (∏ Q ∈ interiorCells e hfin δ o H (k + 2),
        if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0) *
      ∏ Q ∈ collarCells e hfin δ o (k + 2), if slabCurl e hfin δ D Q = 0 then (1 : ℝ) else 0 :=
    (measurable_of_countable fun z : slabWindowCells e hfin δ o H (k + 1) → ℤ ↦
      (∏ Q ∈ interiorCells e hfin δ o H (k + 2),
        if coboundary e (k + 1) (extendCells _ z) Q = 0 then (1 : ℝ) else 0) *
      ∏ Q ∈ collarCells e hfin δ o (k + 2),
        if coboundary e (k + 1) (extendCells _ z) Q = 0 then (1 : ℝ) else 0).comp measurable_snd
  exact hgauss.mul hind

open Classical in
/-- The assembly of a slab on one degree is measurable. -/
theorem measurable_assembleCells {M : Type*} [Zero M] [MeasurableSpace M] (v : X) (o o' H : ℤ)
    (n : ℕ) : Measurable fun t : ((collarCells e hfin δ o n → M) ×
        (interiorCells e hfin δ o H n → M)) × (collarCells e hfin δ o' n → M) ↦
      assembleCells e hfin δ v o o' H t.1.1 t.1.2 t.2 := by
  refine Measurable.of_eval fun c ↦ ?_
  unfold assembleCells
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst.fst
  · exact (measurable_pi_apply _).comp measurable_snd
  · exact (measurable_pi_apply _).comp measurable_fst.snd
  · exact measurable_const

/-- **The assembly of a slab from its collars and its interior is measurable.** -/
theorem measurable_slabAssemble {M₁ M₂ : Type*} [Zero M₁] [Zero M₂] [MeasurableSpace M₁]
    [MeasurableSpace M₂] (v : X) (o o' H : ℤ) :
    Measurable fun t : (CollarCellVar e hfin δ M₁ M₂ k o × InteriorCellVar e hfin δ M₁ M₂ k o H) ×
        CollarCellVar e hfin δ M₁ M₂ k o' ↦ slabAssemble e hfin δ v o o' H t.1.1 t.1.2 t.2 :=
  ((measurable_assembleCells v o o' H k).comp
      ((measurable_fst.fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd.fst)).prodMk
    ((measurable_assembleCells v o o' H (k + 1)).comp
      ((measurable_fst.fst.snd.prodMk measurable_fst.snd.snd).prodMk measurable_snd.snd))

end Measurable

end CubicalCochain
