/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HeightBlocks
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTrace
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Prod

/-!
# The transfer-matrix trace of a torus cut along a chain of levels of its cylinder

On a cylinder `X` with a height `h` with finite fibres, a slab between the levels `o` and `H` is
the window `[o - δ, H + δ]` (`slabWindowCells`): its standard collar at the offset `o`, its standard
slab interior, and its upper collar, the translate by any `v` with `h v + o' = H` of the standard
collar at the offset `o'`. The variables of a
slab are a value in `M₁` on each of its `k`-cells and in `M₂` on each of its `(k + 1)`-cells
(`SlabCellVar`; for the photon, the potentials and the integer fluxes); they are assembled from the
variables of the lower collar, of the interior and of the upper collar (`slabAssemble`,
`CollarCellVar`, `InteriorCellVar`).

A torus `T` with `π : X →+ T` onto, cut at the levels `h(s_j) + o_j` of a chain `s₀, …, s_r` of
points of the cylinder with offsets `o_j` (`o_r = o₀`), `π (s_r - s₀) = 0` and kernel
`ℤ (s_r - s₀)`, reads its slab `j` at `c ↦ u (π (c + s_j))`
(`readSlab`). **The variables of the slab `j` read on the torus are those assembled from the
torus variables of its collars and its interior** (`readSlab_eq_slabAssemble`, with
`v_j = s_{j+1} - s_j`): the upper collar of the last slab is read at `s_r`, which `π` identifies
with `s₀`, so a closing vector `s_r - s₀` with a component along the cross-section (a twisted
closing) is absorbed in the last translation `v_{r-1}`.

Hence, for product measures on the torus variables and matrix-valued slab integrands `G_j`,
**the integral of `tr (G_{r-1}(D_{r-1}) ⋯ G₀(D₀))` over the torus is the trace of the product of
the transfer operators of the slabs** on the variables of the standard collar, for one offset
`o₀` (`integral_trace_readSlab_eq_tsum_inner`, through
`MeasureTheory.tsum_inner_list_prod_eq_integral_trace_transferKernel`): the slab operators depend
only on the cylinder and the slab heights, not on the torus.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 (`eq:slab-trace`).
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] {π : X →+ T} {h : X →+ ℤ} {e : ι → X}

/-! ### The variables of a slab -/

section Slab

variable (e) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) [Fintype ι] (δ : ℤ)

/-- **The cells of a slab between the levels `o` and `H`**: the window `[o - δ, H + δ]`. -/
noncomputable def slabWindowCells (o H : ℤ) (n : ℕ) : Finset (CubicalCell X ι n) :=
  windowCells (e := e) hfin (o - δ) (H + δ) n

variable (M₁ M₂ : Type*) (k : ℕ)

/-- **The variables of a slab between the levels `o` and `H`**: values in `M₁` on its `k`-cells
and in `M₂` on its `(k + 1)`-cells. -/
abbrev SlabCellVar (o H : ℤ) : Type _ :=
  (slabWindowCells e hfin δ o H k → M₁) × (slabWindowCells e hfin δ o H (k + 1) → M₂)

/-- **The variables of the standard collar of the level `o`.** -/
abbrev CollarCellVar (o : ℤ) : Type _ :=
  (collarCells e hfin δ o k → M₁) × (collarCells e hfin δ o (k + 1) → M₂)

/-- **The variables of the standard slab interior between `o` and `H`.** -/
abbrev InteriorCellVar (o H : ℤ) : Type _ :=
  (interiorCells e hfin δ o H k → M₁) × (interiorCells e hfin δ o H (k + 1) → M₂)

variable {M₁ M₂ k}

open Classical in
/-- **The variables of a slab on one degree, assembled** from those of the lower collar `x` (of the
level `o`), of the interior `w` and of the upper collar `x'` (of the level `o'`), the upper collar
read through the translation by `v`. -/
noncomputable def assembleCells {M : Type*} [Zero M] (v : X) (o o' H : ℤ) {n : ℕ}
    (x : collarCells e hfin δ o n → M) (w : interiorCells e hfin δ o H n → M)
    (x' : collarCells e hfin δ o' n → M) : slabWindowCells e hfin δ o H n → M := fun c ↦
  if h0 : c.1 ∈ collarCells e hfin δ o n then x ⟨c.1, h0⟩
  else if h1 : cellTranslate (-v) c.1 ∈ collarCells e hfin δ o' n then x' ⟨_, h1⟩
  else if h2 : c.1 ∈ interiorCells e hfin δ o H n then w ⟨c.1, h2⟩ else 0

/-- **The variables of a slab, assembled** from those of its collars and its interior. -/
noncomputable def slabAssemble [Zero M₁] [Zero M₂] (v : X) (o o' H : ℤ)
    (x : CollarCellVar e hfin δ M₁ M₂ k o) (w : InteriorCellVar e hfin δ M₁ M₂ k o H)
    (x' : CollarCellVar e hfin δ M₁ M₂ k o') : SlabCellVar e hfin δ M₁ M₂ k o H :=
  (assembleCells e hfin δ v o o' H x.1 w.1 x'.1, assembleCells e hfin δ v o o' H x.2 w.2 x'.2)

variable (π)

/-- **The variables of a slab read on a torus** at the position `s`: `c ↦ u (π (c + s))`. -/
def readCells {M : Type*} (s : X) (o H : ℤ) {n : ℕ} (u : CubicalCell T ι n → M) :
    slabWindowCells e hfin δ o H n → M :=
  fun c ↦ u (cellProj π (cellTranslate s c.1))

/-- **The slab at `s` of the torus variables `p`.** -/
def readSlab (s : X) (o H : ℤ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) :
    SlabCellVar e hfin δ M₁ M₂ k o H :=
  (readCells π e hfin δ s o H p.1, readCells π e hfin δ s o H p.2)

end Slab

/-! ### The slabs read on a torus are assembled from its blocks -/

section Read

variable {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} [Fintype ι] {δ : ℤ} {r : ℕ} {s : Fin (r + 1) → X}
  {o : Fin (r + 1) → ℤ}

/-- **The height window `[o, H]` lies in the window of the slab** between `o` and `H`. -/
theorem mem_slabWindowCells_of_mem_heightWindow (hδ0 : 0 ≤ δ) {o H : ℤ} {n : ℕ}
    {c : CubicalCell X ι n} (hc : c ∈ heightWindow h e o H n) :
    c ∈ slabWindowCells e hfin δ o H n :=
  (mem_windowCells hfin).2 (heightWindow_mono (by omega) (by omega) hc)

/-- **A slab cell is a lower collar, upper collar or interior cell** (at half-width `0`, or for
cells of span at most `δ + 1`). -/
theorem slabWindowCells_cases (hδ0 : 0 ≤ δ) (hδ : δ = 0 ∨ ∑ i, |h (e i)| ≤ δ + 1) {v : X}
    {o₀ o₁ H : ℤ} (hH : H = h v + o₁) {n : ℕ} (c : slabWindowCells e hfin δ o₀ H n) :
    c.1 ∈ collarCells e hfin δ o₀ n ∨ cellTranslate (-v) c.1 ∈ collarCells e hfin δ o₁ n ∨
      c.1 ∈ interiorCells e hfin δ o₀ H n := by
  have hc := (mem_windowCells hfin).1 c.2
  rcases mem_collar_or_mem_slabWindow hδ0 hδ hc with h1 | h1 | h1
  · exact Or.inl ((mem_collarCells hfin).2 h1)
  · refine Or.inr (Or.inl ((mem_collarCells hfin).2 ?_))
    have := (cellTranslate_mem_collar_iff (h := h) (e := e) (a := H) (δ := δ) (-v) c.1).2 h1
    rwa [map_neg, show H + -h v = o₁ by omega] at this
  · exact Or.inr (Or.inr ((mem_interiorCells hfin).2 h1))

omit [Fintype ι] in
/-- The slab after `j` in the cyclic order: `j + 1`, and `0` after the last slab. -/
theorem castSucc_finRotate_eq {r : ℕ} (j : Fin r) :
    (finRotate r j).castSucc = if j.succ = Fin.last r then 0 else j.succ := by
  cases r with
  | zero => exact j.elim0
  | succ r =>
    rw [Fin.ext_iff]
    split_ifs with hl
    · rw [Fin.ext_iff, Fin.val_succ, Fin.val_last] at hl
      rw [Fin.val_castSucc, coe_finRotate,
        ite_eq_left (Fin.ext (by simp only [Fin.val_last]; omega))]
      rfl
    · rw [Fin.ext_iff, Fin.val_succ, Fin.val_last] at hl
      rw [Fin.val_castSucc, coe_finRotate, ite_eq_right (fun h ↦ hl (by
        rw [Fin.ext_iff, Fin.val_last] at h; omega))]
      rfl

omit [Fintype ι] in
/-- On a cyclic chain (`f r = f 0`), the value above the slab `j` is the value at the next slab:
the offset of the cut above the slab `j` is the offset of the next slab. -/
theorem apply_succ_eq_apply_castSucc_finRotate {α : Type*} {f : Fin (r + 1) → α}
    (hf : f (Fin.last r) = f 0) (j : Fin r) : f j.succ = f (finRotate r j).castSucc := by
  rw [castSucc_finRotate_eq]
  split_ifs with hl
  · rw [hl, hf]
  · rfl

open Classical in
/-- **The slab `j` read on the torus is assembled from the torus variables of its collars and its
interior**, on one degree. -/
theorem readCells_eq_assembleCells (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    {M : Type*} [MeasurableSpace M] [Zero M] {n : ℕ} (u : CubicalCell T ι n → M) (j : Fin r) :
    readCells π e hfin δ (s j.castSucc) (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ)
        u =
      assembleCells e hfin δ (s j.succ - s j.castSucc) (o j.castSucc) (o (finRotate r j).castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ)
        ((torusSplit π h e hfin δ s o M hsurj hker hπ hP hδ0 hδ ho hgap n u).1 j)
        ((torusSplit π h e hfin δ s o M hsurj hker hπ hP hδ0 hδ ho hgap n u).2 j)
        ((torusSplit π h e hfin δ s o M hsurj hker hπ hP hδ0 hδ ho hgap n u).1
          (finRotate r j)) := by
  funext c
  rw [torusSplit_apply]
  simp only [readCells, assembleCells]
  split_ifs with h0 h1 h2
  · rfl
  · -- the upper collar: read at `s_{j+1}`, or at `s₀` for the last slab
    congr 1
    refine CubicalCell.ext ?_ rfl
    simp only [cellProj_site, cellTranslate_site]
    rw [castSucc_finRotate_eq]
    split_ifs with hl
    · apply sub_eq_zero.1
      rw [← map_sub]
      convert hπ using 2
      have hs : s j.succ = s (Fin.last r) := congrArg s hl
      generalize (c.1 : CubicalCell X ι n).site = y
      rw [hs]
      abel
    · congr 1
      abel
  · rfl
  · exfalso
    rcases slabWindowCells_cases (e := e) (hfin := hfin) (v := s j.succ - s j.castSucc) hδ0
      (Or.inr hδ)
      (o₁ := o (finRotate r j).castSucc)
      (by rw [apply_succ_eq_apply_castSucc_finRotate ho j]) c with h' | h' | h'
    · exact h0 h'
    · exact h1 h'
    · exact h2 h'

end Read

/-! ### The trace formula -/

section Trace

/-- Reversing the slabs turns the cyclic successor into the cyclic predecessor. -/
theorem finRotate_rev_finRotate {r : ℕ} (J : Fin r) :
    finRotate r (Fin.rev (finRotate r J)) = Fin.rev J := by
  cases r with
  | zero => exact J.elim0
  | succ n =>
    apply Fin.ext
    simp only [coe_finRotate, Fin.val_rev, Fin.ext_iff, Fin.val_last]
    split_ifs <;> omega

theorem rev_finRotate_symm {r : ℕ} (J : Fin r) :
    Fin.rev ((finRotate r).symm J) = finRotate r (Fin.rev J) := by
  have := finRotate_rev_finRotate ((finRotate r).symm J)
  rw [Equiv.apply_symm_apply] at this
  exact this.symm

variable [Fintype ι] {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {δ : ℤ} {r : ℕ} {s : Fin (r + 1) → X}
  {o : Fin (r + 1) → ℤ}

variable (π e hfin δ s o) (M₁ M₂ : Type*) [MeasurableSpace M₁] [MeasurableSpace M₂] (k : ℕ)

/-- **The torus variables as the variables of the blocks**: the variables of the standard collar
`j` (of the level `o_j`) and of the standard slab interior `j`, read at `s_j`. -/
noncomputable def torusPairSplit (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ) :
    (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂) ≃ᵐ
      ((j : Fin r) → CollarCellVar e hfin δ M₁ M₂ k (o j.castSucc)) ×
        ((j : Fin r) → InteriorCellVar e hfin δ M₁ M₂ k (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ)) :=
  ((torusSplit π h e hfin δ s o M₁ hsurj hker hπ hP hδ0 hδ ho hgap k).prodCongr
      (torusSplit π h e hfin δ s o M₂ hsurj hker hπ hP hδ0 hδ ho hgap (k + 1))).trans
    (MeasurableEquiv.prodProdProdComm.trans
      ((MeasurableEquiv.piProdEquivProdPi _).symm.prodCongr
        (MeasurableEquiv.piProdEquivProdPi _).symm))

variable {π e hfin δ s o M₁ M₂ k}

theorem torusPairSplit_apply (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) :
    torusPairSplit π e hfin δ s o M₁ M₂ k hsurj hker hπ hP hδ0 hδ ho hgap p =
      (fun j ↦ ((torusSplit π h e hfin δ s o M₁ hsurj hker hπ hP hδ0 hδ ho hgap k p.1).1 j,
          (torusSplit π h e hfin δ s o M₂ hsurj hker hπ hP hδ0 hδ ho hgap (k + 1) p.2).1 j),
        fun j ↦ ((torusSplit π h e hfin δ s o M₁ hsurj hker hπ hP hδ0 hδ ho hgap k p.1).2 j,
          (torusSplit π h e hfin δ s o M₂ hsurj hker hπ hP hδ0 hδ ho hgap (k + 1) p.2).2 j)) :=
  rfl

/-- **The slab `j` read on the torus is assembled from the variables of its blocks.** -/
theorem readSlab_eq_slabAssemble [Zero M₁] [Zero M₂] (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ)
    (p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂)) (j : Fin r) :
    readSlab π e hfin δ (s j.castSucc) (o j.castSucc) (h (s j.succ - s j.castSucc) + o j.succ)
        p =
      slabAssemble e hfin δ (s j.succ - s j.castSucc) (o j.castSucc) (o (finRotate r j).castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ)
        ((torusPairSplit π e hfin δ s o M₁ M₂ k hsurj hker hπ hP hδ0 hδ ho hgap p).1 j)
        ((torusPairSplit π e hfin δ s o M₁ M₂ k hsurj hker hπ hP hδ0 hδ ho hgap p).2 j)
        ((torusPairSplit π e hfin δ s o M₁ M₂ k hsurj hker hπ hP hδ0 hδ ho hgap p).1
          (finRotate r j)) :=
  Prod.ext (readCells_eq_assembleCells hsurj hker hπ hP hδ0 hδ ho hgap p.1 j)
    (readCells_eq_assembleCells hsurj hker hπ hP hδ0 hδ ho hgap p.2 j)

variable (μ₁ : Measure M₁) (μ₂ : Measure M₂) [SigmaFinite μ₁] [SigmaFinite μ₂]

variable (e hfin δ k) in
/-- **The measure on the variables of the standard collar of the level `o`**: the products of
`μ₁` and `μ₂`. -/
noncomputable def collarMeasure (o : ℤ) : Measure (CollarCellVar e hfin δ M₁ M₂ k o) :=
  (Measure.pi fun _ ↦ μ₁).prod (Measure.pi fun _ ↦ μ₂)

variable (e hfin δ k) in
/-- **The measure on the variables of a standard slab interior.** -/
noncomputable def interiorMeasure (o H : ℤ) : Measure (InteriorCellVar e hfin δ M₁ M₂ k o H) :=
  (Measure.pi fun _ ↦ μ₁).prod (Measure.pi fun _ ↦ μ₂)

instance (o : ℤ) : SigmaFinite (collarMeasure e hfin δ k μ₁ μ₂ o) := by
  unfold collarMeasure
  infer_instance

instance (o H : ℤ) : SigmaFinite (interiorMeasure e hfin δ k μ₁ μ₂ o H) := by
  unfold interiorMeasure
  infer_instance

/-- **Product measures on the torus variables are the products over the blocks.** -/
theorem measurePreserving_torusPairSplit [Fintype T] (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • (s (Fin.last r) - s 0))
    (hπ : π (s (Fin.last r) - s 0) = 0) (hP : 0 < h (s (Fin.last r) - s 0)) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ho : o (Fin.last r) = o 0)
    (hgap : ∀ j : Fin r, h (s j.castSucc) + o j.castSucc + 2 * δ < h (s j.succ) + o j.succ) :
    MeasurePreserving (torusPairSplit π e hfin δ s o M₁ M₂ k hsurj hker hπ hP hδ0 hδ ho hgap)
      ((Measure.pi fun _ : CubicalCell T ι k ↦ μ₁).prod
        (Measure.pi fun _ : CubicalCell T ι (k + 1) ↦ μ₂))
      ((Measure.pi fun j : Fin r ↦ collarMeasure e hfin δ k μ₁ μ₂ (o j.castSucc)).prod
        (Measure.pi fun j : Fin r ↦ interiorMeasure e hfin δ k μ₁ μ₂ (o j.castSucc)
          (h (s j.succ - s j.castSucc) + o j.succ))) := by
  have h1 := (measurePreserving_torusSplit π h e hfin δ s o μ₁ hsurj hker hπ hP hδ0 hδ ho hgap
    k).prod (measurePreserving_torusSplit π h e hfin δ s o μ₂ hsurj hker hπ hP hδ0 hδ ho hgap
      (k + 1))
  have h2 := measurePreserving_prodProdProdComm
    (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : collarCells e hfin δ (o j.castSucc) k ↦ μ₁)
    (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : interiorCells e hfin δ (o j.castSucc)
      (h (s j.succ - s j.castSucc) + o j.succ) k ↦ μ₁)
    (Measure.pi fun j : Fin r ↦
      Measure.pi fun _ : collarCells e hfin δ (o j.castSucc) (k + 1) ↦ μ₂)
    (Measure.pi fun j : Fin r ↦ Measure.pi fun _ : interiorCells e hfin δ (o j.castSucc)
      (h (s j.succ - s j.castSucc) + o j.succ) (k + 1) ↦ μ₂)
  have h3 := (measurePreserving_piProdEquivProdPi _
      (fun j : Fin r ↦ Measure.pi fun _ : collarCells e hfin δ (o j.castSucc) k ↦ μ₁)
      (fun j : Fin r ↦
        Measure.pi fun _ : collarCells e hfin δ (o j.castSucc) (k + 1) ↦ μ₂)).symm.prod
    (measurePreserving_piProdEquivProdPi _
      (fun j : Fin r ↦ Measure.pi fun _ : interiorCells e hfin δ (o j.castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ) k ↦ μ₁)
      (fun j : Fin r ↦ Measure.pi fun _ : interiorCells e hfin δ (o j.castSucc)
        (h (s j.succ - s j.castSucc) + o j.succ) (k + 1) ↦ μ₂)).symm
  exact h3.comp (h2.comp h1)

/-- **The transfer-matrix trace of a torus cut along a chain of levels of its cylinder**
([LP1] `eq:slab-trace`, the photon and Grassmann content of the slabs being in the integrands):
for a torus `T` with `π : X →+ T` onto with kernel `ℤ (s_r - s₀)`, cut along the chain
`s₀, …, s_r` (`r = m + 2`) with slab heights larger than `2δ`, product measures `μ₁`, `μ₂` on its
variables, and matrix-valued integrands `G_j` of the variables of the slabs with square-integrable
absolute transfer kernels, in every countable Hilbert basis of the variables of the standard
collar and the modes,

`∫ tr (G_{r-1}(D_{r-1}) ⋯ G₀(D₀)) = Tr (𝔖_{r-1} ⋯ 𝔖₀)`,

`D_j` the variables of the slab `j` read on the torus at `s_j` (`readSlab`) and `𝔖_j` the transfer
operator of `G_j` on the standard collar (`MeasureTheory.transferOp`), the upper collar of the
slab `j` read through the translation by `s_{j+1} - s_j`. The slabs are listed from the top. -/
theorem integral_trace_readSlab_eq_tsum_inner [Fintype T] [Zero M₁] [Zero M₂] {m : ℕ}
    {s : Fin (m + 2 + 1) → X} (o₀ : ℤ) (hsurj : Function.Surjective π)
    (hker : ∀ x, π x = 0 → ∃ n : ℤ, x = n • (s (Fin.last (m + 2)) - s 0))
    (hπ : π (s (Fin.last (m + 2)) - s 0) = 0) (hP : 0 < h (s (Fin.last (m + 2)) - s 0))
    (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1)
    (hgap : ∀ j : Fin (m + 2), h (s j.castSucc) + 2 * δ < h (s j.succ))
    {J : Type*} [Fintype J] [DecidableEq J] [MeasurableSpace J] [MeasurableSingletonClass J]
    (G : (j : Fin (m + 2)) →
      SlabCellVar e hfin δ M₁ M₂ k o₀ (h (s j.succ - s j.castSucc) + o₀) → Matrix J J ℂ)
    (hG : ∀ j I I', Measurable fun q : (CollarCellVar e hfin δ M₁ M₂ k o₀ ×
        InteriorCellVar e hfin δ M₁ M₂ k o₀ (h (s j.succ - s j.castSucc) + o₀)) ×
          CollarCellVar e hfin δ M₁ M₂ k o₀ ↦
      G j (slabAssemble e hfin δ (s j.succ - s j.castSucc) o₀ o₀ _ q.1.1 q.1.2 q.2) I I')
    (h2 : ∀ j, ∫⁻ p, transferAbsKernel (interiorMeasure e hfin δ k μ₁ μ₂ o₀
        (h (s j.succ - s j.castSucc) + o₀))
        (fun x w x' ↦ G j (slabAssemble e hfin δ (s j.succ - s j.castSucc) o₀ o₀ _ x w x')) p ^ 2
      ∂(((collarMeasure e hfin δ k μ₁ μ₂ o₀).prod Measure.count).prod
        ((collarMeasure e hfin δ k μ₁ μ₂ o₀).prod Measure.count)) ≠ ⊤)
    {κ : Type*} [Countable κ]
    (b : HilbertBasis κ ℂ (Lp ℂ 2 ((collarMeasure e hfin δ k μ₁ μ₂ o₀).prod
      (Measure.count : Measure J)))) :
    ∫ p, Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ G l.rev (readSlab π e hfin δ
        (s l.rev.castSucc) o₀ (h (s l.rev.succ - s l.rev.castSucc) + o₀) p)).prod
      ∂((Measure.pi fun _ : CubicalCell T ι k ↦ μ₁).prod
        (Measure.pi fun _ : CubicalCell T ι (k + 1) ↦ μ₂)) =
      ∑' i, ⟪b i, (List.ofFn fun l : Fin (m + 2) ↦ transferOp
        (interiorMeasure e hfin δ k μ₁ μ₂ o₀ (h (s l.rev.succ - s l.rev.castSucc) + o₀))
        (collarMeasure e hfin δ k μ₁ μ₂ o₀)
        (fun x w x' ↦ G l.rev
          (slabAssemble e hfin δ (s l.rev.succ - s l.rev.castSucc) o₀ o₀ _ x w x'))
        ).prod (b i)⟫_ℂ := by
  set S : Fin (m + 2) → Type _ := fun j ↦
    InteriorCellVar e hfin δ M₁ M₂ k o₀ (h (s j.succ - s j.castSucc) + o₀) with hS
  set g : (j : Fin (m + 2)) → CollarCellVar e hfin δ M₁ M₂ k o₀ → S j →
      CollarCellVar e hfin δ M₁ M₂ k o₀ → Matrix J J ℂ := fun j x w x' ↦
    G j (slabAssemble e hfin δ (s j.succ - s j.castSucc) o₀ o₀ _ x w x') with hg
  -- the transfer-matrix trace formula, the slabs listed from the top
  rw [tsum_inner_list_prod_eq_integral_trace_transferKernel
    (ζ := collarMeasure e hfin δ k μ₁ μ₂ o₀) (S := fun l ↦ S l.rev)
    (ν := fun l ↦ interiorMeasure e hfin δ k μ₁ μ₂ o₀ (h (s l.rev.succ - s l.rev.castSucc) + o₀))
    (g := fun l ↦ g l.rev) (fun l ↦ hG l.rev) (fun l ↦ h2 l.rev) _
    (fun l ↦ hasL2Kernel_transferOp (hG l.rev) (h2 l.rev)) b]
  -- the torus variables as the variables of the blocks
  have hgap' : ∀ j : Fin (m + 2), h (s j.castSucc) + o₀ + 2 * δ < h (s j.succ) + o₀ :=
    fun j ↦ by linarith [hgap j]
  have hmp := measurePreserving_torusPairSplit (π := π) (e := e) (hfin := hfin) (δ := δ) (s := s)
    (o := fun _ ↦ o₀) (k := k) μ₁ μ₂ hsurj hker hπ hP hδ0 hδ rfl hgap'
  set F : (Fin (m + 2) → CollarCellVar e hfin δ M₁ M₂ k o₀) × ((j : Fin (m + 2)) → S j) → ℂ :=
    fun q ↦ Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦
      g l.rev (q.1 l.rev) (q.2 l.rev) (q.1 (finRotate (m + 2) l.rev))).prod with hF
  have hLHS : (fun p : (CubicalCell T ι k → M₁) × (CubicalCell T ι (k + 1) → M₂) ↦
      Matrix.trace (List.ofFn fun l : Fin (m + 2) ↦ G l.rev (readSlab π e hfin δ
        (s l.rev.castSucc) o₀ (h (s l.rev.succ - s l.rev.castSucc) + o₀) p)).prod) =
      fun p ↦ F (torusPairSplit π e hfin δ s (fun _ ↦ o₀) M₁ M₂ k hsurj hker hπ hP hδ0 hδ rfl
        hgap' p) := by
    funext p
    simp only [hF, hg]
    refine congrArg (fun L ↦ Matrix.trace (List.prod L)) (List.ofFn_inj.2 (funext fun l ↦ ?_))
    rw [readSlab_eq_slabAssemble (o := fun _ ↦ o₀) hsurj hker hπ hP hδ0 hδ rfl hgap' p l.rev]
  rw [hLHS, hmp.integral_comp (MeasurableEquiv.measurableEmbedding _) F]
  -- the slabs listed from the top
  set R : (Fin (m + 2) → CollarCellVar e hfin δ M₁ M₂ k o₀) × ((j : Fin (m + 2)) → S j) ≃ᵐ
      (Fin (m + 2) → CollarCellVar e hfin δ M₁ M₂ k o₀) × ((l : Fin (m + 2)) → S l.rev) :=
    (MeasurableEquiv.piCongrLeft (fun _ ↦ CollarCellVar e hfin δ M₁ M₂ k o₀)
      Fin.revPerm).symm.prodCongr (MeasurableEquiv.piCongrLeft S Fin.revPerm).symm with hR
  have hRmp : MeasurePreserving R
      ((Measure.pi fun _ : Fin (m + 2) ↦ collarMeasure e hfin δ k μ₁ μ₂ o₀).prod
        (Measure.pi fun j : Fin (m + 2) ↦
          interiorMeasure e hfin δ k μ₁ μ₂ o₀ (h (s j.succ - s j.castSucc) + o₀)))
      ((Measure.pi fun _ : Fin (m + 2) ↦ collarMeasure e hfin δ k μ₁ μ₂ o₀).prod
        (Measure.pi fun l : Fin (m + 2) ↦
          interiorMeasure e hfin δ k μ₁ μ₂ o₀ (h (s l.rev.succ - s l.rev.castSucc) + o₀))) :=
    (measurePreserving_piCongrLeft (fun _ : Fin (m + 2) ↦ collarMeasure e hfin δ k μ₁ μ₂ o₀)
      Fin.revPerm).symm.prod
      (measurePreserving_piCongrLeft (fun j : Fin (m + 2) ↦
        interiorMeasure e hfin δ k μ₁ μ₂ o₀ (h (s j.succ - s j.castSucc) + o₀)) Fin.revPerm).symm
  rw [← hRmp.integral_comp (MeasurableEquiv.measurableEmbedding _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
  simp only [hF, hR]
  refine congrArg (fun L ↦ Matrix.trace (List.prod L)) (List.ofFn_inj.2 (funext fun l ↦ ?_))
  change g l.rev (q.1 l.rev) (q.2 l.rev) (q.1 (finRotate (m + 2) l.rev)) =
    g l.rev (q.1 l.rev) (q.2 l.rev) (q.1 ((finRotate (m + 2)).symm l).rev)
  rw [rev_finRotate_symm]

end Trace

end CubicalCochain
