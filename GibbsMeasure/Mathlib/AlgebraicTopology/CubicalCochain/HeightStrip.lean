/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.HeightWindow
import Mathlib.Tactic.Abel

/-!
# A torus as a strip of its cylinder

Let `π : X →+ T` send the steps `e` of a cylinder `X` to the steps `e'` of a torus `T`, be onto,
with kernel the multiples of a closing vector `g`, and let `h : X →+ ℤ` be a height with
`h g = P > 0` (e.g. `X = ℤⁿ⁺¹ ⧸ Γ_∥`, `T = ℤⁿ⁺¹ ⧸ (Γ_∥ + ℤ g)`, `h` the doubled height along the
normal). The cells of the torus are the images `⟨π x, I⟩` of the cells of the cylinder
(`cellProj`), and the lifts of a torus cell are the translates of one lift by the multiples of
`g`, whose heights differ by multiples of `P`. Hence **every torus cell has exactly one lift whose
least height lies in `[b, b + P)`** (`existsUnique_cellProj_eq_heightMin_mem_Ico`), and the
torus cells are the cells of this height strip of the cylinder (`stripEquiv`).

For a chain of levels `a₀ < ⋯ < a_r = a₀ + P`, the strip `[a₀ - δ, a_r - δ)` is the union of the
collars of `a₀, …, a_{r-1}` and of the slab windows between consecutive levels
(`mem_strip_iff`): the collar of `a_r` is the translate by `g` of the collar of `a₀`. These
**blocks of the chain** (`chainBlock`, indexed by `Fin r ⊕ Fin r`) are pairwise disjoint when the
gaps exceed `2δ` (`eq_of_mem_chainBlock`), so **the torus cells are the cylinder cells of the
blocks** (`torusBlockEquiv`, a torus cell corresponding to its unique block lift,
`cellProj_torusBlockEquiv`). The blocks are cells of the cylinder: they do not depend on the
closing vector, which enters only through the identification of the collar of `a_r` with that of
`a₀`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2: a torus with cross-section `Ξ` and closing vector `g` of minimal positive height `p`,
  cut at levels `c₀ < ⋯ < c_r = c₀ + p`.
-/

@[expose] public section

open Finset

namespace CubicalCochain

open CubicalCell

variable {X T ι : Type*} [AddCommGroup X] [AddCommGroup T] (π : X →+ T) {k : ℕ}

/-- **The torus cell of a cylinder cell**: `x + [0,1]^I ↦ π x + [0,1]^I`. -/
def cellProj (c : CubicalCell X ι k) : CubicalCell T ι k :=
  ⟨π c.site, c.dirs⟩

@[simp]
theorem cellProj_site (c : CubicalCell X ι k) : (cellProj π c).site = π c.site :=
  rfl

@[simp]
theorem cellProj_dirs (c : CubicalCell X ι k) : (cellProj π c).dirs = c.dirs :=
  rfl

variable {π} {h : X →+ ℤ} {e : ι → X} {g : X}

/-- The lifts of a torus cell differ by multiples of the closing vector. -/
theorem exists_eq_translate_of_cellProj_eq (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g)
    {c c' : CubicalCell X ι k} (hcc' : cellProj π c = cellProj π c') :
    ∃ m : ℤ, c' = ⟨c.site + m • g, c.dirs⟩ := by
  have hs : π (c'.site - c.site) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact (congrArg CubicalCell.site hcc').symm
  obtain ⟨m, hm⟩ := hker _ hs
  refine ⟨m, CubicalCell.ext ?_ ?_⟩
  · simp only
    rw [← hm]
    abel
  · exact (congrArg CubicalCell.dirs hcc').symm

/-- **Every torus cell has exactly one lift with least height in `[b, b + P)`.** -/
theorem existsUnique_cellProj_eq_heightMin_mem_Ico (hsurj : Function.Surjective π)
    (hπg : π g = 0) (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (b : ℤ)
    (d : CubicalCell T ι k) :
    ∃! c : CubicalCell X ι k, cellProj π c = d ∧ c.heightMin h e ∈ Set.Ico b (b + h g) := by
  obtain ⟨x, hx⟩ := hsurj d.site
  set c₀ : CubicalCell X ι k := ⟨x, d.dirs⟩
  set m : ℤ := -((c₀.heightMin h e - b) / h g)
  have hproj : ∀ (c : CubicalCell X ι k) (n : ℤ),
      cellProj π (⟨c.site + n • g, c.dirs⟩ : CubicalCell X ι k) = cellProj π c := fun c n ↦ by
    simp only [cellProj, map_add, map_zsmul, hπg, smul_zero, add_zero]
  have hheight : ∀ (c : CubicalCell X ι k) (n : ℤ),
      (⟨c.site + n • g, c.dirs⟩ : CubicalCell X ι k).heightMin h e =
        c.heightMin h e + n * h g := fun c n ↦ by
    rw [heightMin_translate, map_zsmul, smul_eq_mul]
  refine ⟨⟨c₀.site + m • g, c₀.dirs⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [hproj]
    exact CubicalCell.ext hx rfl
  · rw [hheight]
    have h1 := Int.emod_nonneg (c₀.heightMin h e - b) hP.ne'
    have h2 := Int.emod_lt_of_pos (c₀.heightMin h e - b) hP
    have h3 := Int.mul_ediv_add_emod (c₀.heightMin h e - b) (h g)
    refine ⟨?_, ?_⟩ <;> simp only [m] <;> nlinarith
  · rintro c ⟨hc, hcmem⟩
    have hc₀ : cellProj π c₀ = d := CubicalCell.ext hx rfl
    obtain ⟨n, rfl⟩ := exists_eq_translate_of_cellProj_eq hker (hc₀.trans hc.symm)
    rw [hheight] at hcmem
    have h1 := Int.emod_nonneg (c₀.heightMin h e - b) hP.ne'
    have h2 := Int.emod_lt_of_pos (c₀.heightMin h e - b) hP
    have h3 := Int.mul_ediv_add_emod (c₀.heightMin h e - b) (h g)
    have hnm : n = m := by
      have hlo := hcmem.1
      have hhi := hcmem.2
      simp only [m]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : (n + 1) * h g ≤ -((c₀.heightMin h e - b) / h g) * h g :=
          mul_le_mul_of_nonneg_right (by omega) hP.le
        nlinarith
      · have : -((c₀.heightMin h e - b) / h g) * h g + h g ≤ n * h g := by
          have := mul_le_mul_of_nonneg_right (show -((c₀.heightMin h e - b) / h g) + 1 ≤ n by
            omega) hP.le
          linarith
        nlinarith
    rw [hnm]

variable (π h e g)

/-- **The torus cells are the cells of a height strip of the cylinder**: each torus cell is the
image of exactly one cylinder cell with least height in `[b, b + P)`. -/
noncomputable def stripEquiv (hsurj : Function.Surjective π) (hπg : π g = 0)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (b : ℤ) (k : ℕ) :
    CubicalCell T ι k ≃ {c : CubicalCell X ι k // c.heightMin h e ∈ Set.Ico b (b + h g)} where
  toFun d := ⟨(existsUnique_cellProj_eq_heightMin_mem_Ico hsurj hπg hker hP b d).exists.choose,
    (existsUnique_cellProj_eq_heightMin_mem_Ico hsurj hπg hker hP b d).exists.choose_spec.2⟩
  invFun c := cellProj π c.1
  left_inv d := (existsUnique_cellProj_eq_heightMin_mem_Ico hsurj hπg hker hP b d).exists
    |>.choose_spec.1
  right_inv c := by
    refine Subtype.ext ((existsUnique_cellProj_eq_heightMin_mem_Ico hsurj hπg hker hP b
      (cellProj π c.1)).unique ?_ ⟨rfl, c.2⟩)
    exact (existsUnique_cellProj_eq_heightMin_mem_Ico hsurj hπg hker hP b
      (cellProj π c.1)).exists.choose_spec

@[simp]
theorem cellProj_stripEquiv (hsurj : Function.Surjective π) (hπg : π g = 0)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (b : ℤ) (d : CubicalCell T ι k) :
    cellProj π (stripEquiv π h e g hsurj hπg hker hP b k d).1 = d :=
  (stripEquiv π h e g hsurj hπg hker hP b k).left_inv d

@[simp]
theorem stripEquiv_symm_apply (hsurj : Function.Surjective π) (hπg : π g = 0)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (b : ℤ)
    (c : {c : CubicalCell X ι k // c.heightMin h e ∈ Set.Ico b (b + h g)}) :
    (stripEquiv π h e g hsurj hπg hker hP b k).symm c = cellProj π c.1 :=
  rfl

variable {π h e g}

/-- **The strip of a chain of levels is its collars and slab windows.** For levels
`a₀ < ⋯ < a_r = a₀ + P` with gaps larger than `2δ` and cells of span at most `δ + 1`, a cell has
least height in `[a₀ - δ, a_r - δ)` if and only if it lies in the collar of one of `a₀, …, a_{r-1}`
or in a slab window between consecutive levels. -/
theorem mem_strip_iff [Fintype ι] {δ : ℤ} (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1) {r : ℕ}
    {a : Fin (r + 1) → ℤ} (ha : StrictMono a) (hgap : ∀ j : Fin r, a j.castSucc + 2 * δ < a j.succ)
    (c : CubicalCell X ι k) :
    c.heightMin h e ∈ Set.Ico (a 0 - δ) (a (Fin.last r) - δ) ↔
      (∃ j : Fin r, c ∈ collar h e (a j.castSucc) δ k) ∨
        ∃ j : Fin r, c ∈ slabWindow h e δ (a j.castSucc) (a j.succ) k := by
  have hspan := heightMax_sub_heightMin_le h e c
  have hmono : ∀ i j : Fin (r + 1), i ≤ j → a i ≤ a j := fun i j hij ↦ ha.monotone hij
  constructor
  · rintro ⟨h1, h2⟩
    -- the cell is not cut by `a_r`, so it lies below `a_r + δ`
    have hmax : c.heightMax h e ≤ a (Fin.last r) + δ := by
      by_contra hlt
      push Not at hlt
      by_cases hcut : c.heightMin h e < a (Fin.last r)
      · have := (mem_collar_of_lt_of_lt hδ hcut (by omega)).1
        omega
      · omega
    rcases mem_collar_or_mem_slabWindow_chain hδ0 hδ ha (c := c) ⟨h1, hmax⟩ with
      ⟨j, hj⟩ | hj
    · have hjr : (j : ℕ) < r := by
        by_contra hge
        have : j = Fin.last r := Fin.ext (by have := j.2; simp only [Fin.val_last]; omega)
        subst this
        have := hj.1
        omega
      have hjc : (⟨j, hjr⟩ : Fin r).castSucc = j := Fin.ext rfl
      exact Or.inl ⟨⟨j, hjr⟩, by rw [hjc]; exact hj⟩
    · exact Or.inr hj
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · refine ⟨?_, ?_⟩
      · have := hmono 0 j.castSucc (Fin.zero_le _)
        have := hj.1
        omega
      have h1 := hj.2
      have h2 := heightMin_le_heightMax h e c
      have h3 := hmono j.succ (Fin.last r) (Fin.le_last _)
      have h4 := hgap j
      omega
    · refine ⟨?_, ?_⟩
      · have h1 := hj.1.1
        have h2 := hmono 0 j.castSucc (Fin.zero_le _)
        omega
      · -- a slab window cell is not in the collar of `a_{j+1}`
        have h1 := hj.1.2
        have h2 := hmono j.succ (Fin.last r) (Fin.le_last _)
        by_contra hge
        push Not at hge
        refine hj.2 (Or.inr ⟨?_, ?_⟩)
        · have := hmono j.succ (Fin.last r) (Fin.le_last _)
          rcases (Fin.le_last j.succ).lt_or_eq with hlt | heq
          · -- `a_{j+1} < a_r`, so the cell would lie above `a_{j+1}`
            have h5 := ha hlt
            have h6 := heightMin_le_heightMax h e c
            omega
          · rw [← heq] at hge
            exact hge
        · omega

/-! ### The blocks of a chain: collars and slab windows -/

section Blocks

variable (h e) {r : ℕ} (δ : ℤ) (a : Fin (r + 1) → ℤ)

/-- **The blocks of a chain of levels**: `inl j` the collar of `a_j`, `inr j` the slab window
between `a_j` and `a_{j+1}`, `j < r`. -/
def chainBlock (k : ℕ) : Fin r ⊕ Fin r → Set (CubicalCell X ι k)
  | .inl j => collar h e (a j.castSucc) δ k
  | .inr j => slabWindow h e δ (a j.castSucc) (a j.succ) k

variable {h e δ a}

/-- **The blocks of a chain are pairwise disjoint** when the gaps exceed `2δ`. -/
theorem eq_of_mem_chainBlock (hδ0 : 0 ≤ δ) (ha : StrictMono a)
    (hgap : ∀ j : Fin r, a j.castSucc + 2 * δ < a j.succ) {b b' : Fin r ⊕ Fin r}
    {c : CubicalCell X ι k} (hb : c ∈ chainBlock h e δ a k b) (hb' : c ∈ chainBlock h e δ a k b') :
    b = b' := by
  -- levels more than `2δ` apart for distinct indices
  have hsep : ∀ i j : Fin (r + 1), i < j → a i + 2 * δ < a j := by
    intro i j hij
    obtain ⟨i, hi⟩ := i
    obtain ⟨j, hj⟩ := j
    have hij' : i < j := hij
    have hstep : ∀ m (hm : m + 1 < r + 1), a ⟨m, by omega⟩ + 2 * δ < a ⟨m + 1, hm⟩ :=
      fun m hm ↦ hgap ⟨m, by omega⟩
    have hle : a ⟨i + 1, by omega⟩ ≤ a ⟨j, hj⟩ :=
      ha.monotone (show (⟨i + 1, _⟩ : Fin (r + 1)) ≤ ⟨j, hj⟩ from Fin.mk_le_mk.2 hij')
    have := hstep i (by omega)
    omega
  have hmin := heightMin_le_heightMax h e c
  rcases b with i | i <;> rcases b' with j | j <;> simp only [chainBlock] at hb hb'
  · -- two collars
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inl h)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := hsep i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hlt)
      have := hb.2
      have := hb'.1
      omega
    · have := hsep j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hlt)
      have := hb'.2
      have := hb.1
      omega
  · -- a collar and a slab window
    exfalso
    refine Set.disjoint_left.1 (disjoint_slabWindow_collar (h := h) (e := e) (k := k)
      (δ := δ) (a := a j.castSucc) (a' := a j.succ) (b := a i.castSucc) ?_) hb' hb
    · rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
      · exact Or.inl (by
          have := hsep i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.2 hlt)
          omega)
      · exact absurd (Or.inl (by rwa [show i = j from Fin.ext heq] at hb)) hb'.2
      · rcases (Nat.succ_le_of_lt hgt).lt_or_eq with hlt' | heq'
        · exact Or.inr (by
            have := hsep j.succ i.castSucc (by
              rw [Fin.lt_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
            omega)
        · exact absurd (Or.inr (by
            rwa [show i.castSucc = j.succ from Fin.ext (by simp; omega)] at hb)) hb'.2
  · -- a slab window and a collar
    exfalso
    refine Set.disjoint_left.1 (disjoint_slabWindow_collar (h := h) (e := e) (k := k)
      (δ := δ) (a := a i.castSucc) (a' := a i.succ) (b := a j.castSucc) ?_) hb hb'
    · rcases lt_trichotomy (j : ℕ) i with hlt | heq | hgt
      · exact Or.inl (by
          have := hsep j.castSucc i.castSucc (Fin.castSucc_lt_castSucc_iff.2 hlt)
          omega)
      · exact absurd (Or.inl (by rwa [show j = i from Fin.ext heq] at hb')) hb.2
      · rcases (Nat.succ_le_of_lt hgt).lt_or_eq with hlt' | heq'
        · exact Or.inr (by
            have := hsep i.succ j.castSucc (by
              rw [Fin.lt_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)
            omega)
        · exact absurd (Or.inr (by
            rwa [show j.castSucc = i.succ from Fin.ext (by simp; omega)] at hb')) hb.2
  · -- two slab windows
    by_contra hne
    have hij : i ≠ j := fun h ↦ hne (congrArg Sum.inr h)
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Set.disjoint_left.1 (disjoint_slabWindow_slabWindow (h := h) (e := e) (k := k)
        (δ := δ) (a := a i.castSucc) (a' := a i.succ) (b := a j.castSucc) (b' := a j.succ) hδ0
        (ha.monotone (show i.succ ≤ j.castSucc by
          rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
        hb hb'
    · exact Set.disjoint_left.1 (disjoint_slabWindow_slabWindow (h := h) (e := e) (k := k)
        (δ := δ) (a := a j.castSucc) (a' := a j.succ) (b := a i.castSucc) (b' := a i.succ) hδ0
        (ha.monotone (show j.succ ≤ i.castSucc by
          rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]; omega)))
        hb' hb

/-- **A cell lies in a block of a chain iff its least height lies in the strip.** -/
theorem exists_mem_chainBlock_iff [Fintype ι] (hδ0 : 0 ≤ δ) (hδ : ∑ i, |h (e i)| ≤ δ + 1)
    (ha : StrictMono a) (hgap : ∀ j : Fin r, a j.castSucc + 2 * δ < a j.succ)
    (c : CubicalCell X ι k) :
    (∃ b, c ∈ chainBlock h e δ a k b) ↔
      c.heightMin h e ∈ Set.Ico (a 0 - δ) (a (Fin.last r) - δ) := by
  rw [mem_strip_iff hδ0 hδ ha hgap]
  constructor
  · rintro ⟨b | b, hb⟩
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr ⟨b, hb⟩
  · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    · exact ⟨.inl j, hj⟩
    · exact ⟨.inr j, hj⟩

variable (π h e g δ a)

/-- **The torus cells are the blocks of a chain.** For a chain `a₀ < ⋯ < a_r = a₀ + P` of levels
with gaps larger than `2δ`, and cells of span at most `δ + 1`, every torus cell is the image of
exactly one cylinder cell lying in one block: a collar of `a₀, …, a_{r-1}` or a slab window. -/
noncomputable def torusBlockEquiv [Fintype ι] (hsurj : Function.Surjective π) (hπg : π g = 0)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ha : StrictMono a)
    (hgap : ∀ j : Fin r, a j.castSucc + 2 * δ < a j.succ) (haP : a (Fin.last r) = a 0 + h g)
    (k : ℕ) :
    CubicalCell T ι k ≃ Σ b : Fin r ⊕ Fin r, chainBlock h e δ a k b :=
  (stripEquiv π h e g hsurj hπg hker hP (a 0 - δ) k).trans
    { toFun := fun c ↦ ⟨((exists_mem_chainBlock_iff hδ0 hδ ha hgap c.1).2
          (by have := c.2; rwa [haP, show a 0 + h g - δ = a 0 - δ + h g by ring])).choose,
        c.1, ((exists_mem_chainBlock_iff hδ0 hδ ha hgap c.1).2
          (by have := c.2; rwa [haP, show a 0 + h g - δ = a 0 - δ + h g by ring])).choose_spec⟩
      invFun := fun c ↦ ⟨c.2.1, by
        have := (exists_mem_chainBlock_iff hδ0 hδ ha hgap c.2.1).1 ⟨c.1, c.2.2⟩
        rwa [haP, show a 0 + h g - δ = a 0 - δ + h g by ring] at this⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ Sigma.subtype_ext (eq_of_mem_chainBlock hδ0 ha hgap
        ((exists_mem_chainBlock_iff hδ0 hδ ha hgap c.2.1).2 (by
          have := (exists_mem_chainBlock_iff hδ0 hδ ha hgap c.2.1).1 ⟨c.1, c.2.2⟩
          exact this)).choose_spec c.2.2) rfl }

/-- **The block representative of a torus cell projects to it.** -/
@[simp]
theorem torusBlockEquiv_symm_apply [Fintype ι] (hsurj : Function.Surjective π) (hπg : π g = 0)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ha : StrictMono a)
    (hgap : ∀ j : Fin r, a j.castSucc + 2 * δ < a j.succ) (haP : a (Fin.last r) = a 0 + h g)
    (c : Σ b : Fin r ⊕ Fin r, chainBlock h e δ a k b) :
    (torusBlockEquiv π h e g δ a hsurj hπg hker hP hδ0 hδ ha hgap haP k).symm c =
      cellProj π c.2.1 :=
  rfl

theorem cellProj_torusBlockEquiv [Fintype ι] (hsurj : Function.Surjective π) (hπg : π g = 0)
    (hker : ∀ x, π x = 0 → ∃ m : ℤ, x = m • g) (hP : 0 < h g) (hδ0 : 0 ≤ δ)
    (hδ : ∑ i, |h (e i)| ≤ δ + 1) (ha : StrictMono a)
    (hgap : ∀ j : Fin r, a j.castSucc + 2 * δ < a j.succ) (haP : a (Fin.last r) = a 0 + h g)
    (d : CubicalCell T ι k) :
    cellProj π (torusBlockEquiv π h e g δ a hsurj hπg hker hP hδ0 hδ ha hgap haP k d).2.1 = d :=
  (torusBlockEquiv π h e g δ a hsurj hπg hker hP hδ0 hδ ha hgap haP k).symm_apply_apply d

end Blocks

end CubicalCochain
