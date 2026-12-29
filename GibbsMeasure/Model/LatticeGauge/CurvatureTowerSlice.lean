/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerGaugeFixed
public import GibbsMeasure.Model.LatticeGauge.BlockSumBound
public import GibbsMeasure.Model.LatticeGauge.TorusBoxPoincare
public import GibbsMeasure.Model.LatticeGauge.CurlAdjointCurl

/-!
# The local slice on a cube of cells (rs21 §5)

The flat step of rs21 §5 at any background `V` near `1` on a box of the torus, in the coordinates
of a trace-orthonormal basis `b`:

* `dotProduct_equivFun_unitaryConjLinear_sub_le`: conjugation by `W` moves `y` by at most
  `4 γ ‖W - 1‖² |y|²` in square length, `γ = ‖τ‖ ∑_a ‖b_a‖²`;
* `exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_flat`: **the flat step**: on the box
  `a + [0, n)^ι`, `n < M`, if the links of `V` in the box are within `δ` of `1` and
  `γ (δ n)² ≤ 1`, every field `Y` is within
  `d n² ∑_p τ (C_p(Y)²) + 902 d³ γ (δ n)² ∑_l |Y l|²` of a gauge direction `D(V) ψ` on the links of
  the box, with `ψ` of mean zero on the box and `∑ |ψ|² ≤ 57 d² n² (∑ |Y|² + n² ∑ τ (C_p(Y)²))`:
  the Poincaré inequality for one-forms on the box (`exists_sum_norm_sub_sq_le_torusBox`), its
  mean-zero potential (`sum_norm_sub_mean_sq_le_torusBox`) and the comparison of the covariant
  curl `C_p` with the flat curl (`covariantCurlC_sub_covariantExtCurl`);
* `exists_sum_dotProduct_sub_gaugeDirection_le_torusBox`: the local slice on a cube of `3^d` cells
  of level `t` in a frame `u` (reduction of rs21 (5.2)): the flat step at `V = u · U`, the coarse
  Poincaré inequality for the averages `Q'_t(U) ω₀` on the cube, (L2) and a right inverse `J`;
* `exists_sum_dotProduct_towerBlockSumAverage_le_torusBox`: the cube form of the `L²` bound of
  `Q^B_t` (`F = contourFamily`), `|Q^B_t Y|²_{P̄} ≤ C_Q m^{2-d} |Y|²_P`;
* `exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_curvatureBackground`: **rs21 (5.2) at
  `U_s`** (`F = contourFamily`): on every cube `P` of `3^d` cells every `Y` has `ω` with
  `Q'_t(U_s) ω = 0` on the cells of `P` and
  `|Y - D ω|²_P ≤ A₁ (m² ∑_{p ⊂ P} τ (C_p(Y)²) + m^{d-2} |Q^B_t Y|²_{P̄} + (C_ε β)² |Y|²_P)`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

/-! ### Conjugation near `1` and the boxes of the torus -/

section Helpers

variable {A κ : Type*} [CStarAlgebra A] [Fintype κ] [DecidableEq κ]

/-- **Conjugation near `1` in a trace-orthonormal basis**:
`|Ad(W) y - y|² ≤ 4 ‖τ‖ (∑_a ‖b_a‖²) ‖W - 1‖² |y|²` (`norm_unitaryConj_sub_le` between the
operator norm and the coordinate norm). -/
theorem dotProduct_equivFun_unitaryConjLinear_sub_le {τ : A →L[ℝ] ℝ}
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) (W : unitary A)
    (y : selfAdjoint A) :
    b.equivFun (selfAdjoint.unitaryConjLinear W y - y) ⬝ᵥ
        b.equivFun (selfAdjoint.unitaryConjLinear W y - y) ≤
      4 * (‖τ‖ * ∑ a, ‖(b a : A)‖ ^ 2) * ‖(W : A) - 1‖ ^ 2 * (b.equivFun y ⬝ᵥ b.equivFun y) := by
  have h1 := dotProduct_equivFun_le_norm_sq b hb (selfAdjoint.unitaryConjLinear W y - y)
  have h2 : ‖((selfAdjoint.unitaryConjLinear W y - y : selfAdjoint A) : A)‖ ≤
      2 * ‖(W : A) - 1‖ * ‖(y : A)‖ := by
    rw [AddSubgroupClass.coe_sub, selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply]
    exact norm_unitaryConj_sub_le W y
  have h3 := norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b y
  have h0 : 0 ≤ ‖((selfAdjoint.unitaryConjLinear W y - y : selfAdjoint A) : A)‖ := norm_nonneg _
  have hτ0 : 0 ≤ ‖τ‖ := norm_nonneg _
  calc _ ≤ ‖τ‖ * ‖((selfAdjoint.unitaryConjLinear W y - y : selfAdjoint A) : A)‖ ^ 2 := h1
    _ ≤ ‖τ‖ * (2 * ‖(W : A) - 1‖ * ‖(y : A)‖) ^ 2 := by gcongr
    _ = 4 * ‖τ‖ * ‖(W : A) - 1‖ ^ 2 * ‖(y : A)‖ ^ 2 := by ring
    _ ≤ 4 * ‖τ‖ * ‖(W : A) - 1‖ ^ 2 *
          ((∑ a, ‖(b a : A)‖ ^ 2) * (b.equivFun y ⬝ᵥ b.equivFun y)) := by gcongr
    _ = _ := by ring

omit [DecidableEq κ] in
/-- The square length of a coordinate vector in the Euclidean space is its dot product. -/
theorem norm_sq_euclideanSpace_equiv_symm (v : κ → ℝ) :
    ‖(EuclideanSpace.equiv κ ℝ).symm v‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

end Helpers

section Box

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M n : ℕ} [NeZero M]

omit [LinearOrder ι] [NeZero M] in
/-- A sum over a finset is the sum over all of the restriction. -/
theorem sum_ite_mem_univ {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) (f : α → ℝ) :
    ∑ x, (if x ∈ s then f x else 0) = ∑ x ∈ s, f x := by
  rw [sum_ite_mem, univ_inter]

omit [Fintype ι] in
/-- **No wrap inside the box**: if `x - a` has lift below `n - 1 < M - 1` in direction `μ`, the
lift of `x + e_μ - a` is that of `x - a` plus `e_μ`. -/
theorem torusLift_add_single_sub_of_lt (hn : n ≤ M) (a x : ι → ZMod M) (μ : ι)
    (h : ZMod.torusLift (x - a) μ + 1 < n) :
    ZMod.torusLift (x + Pi.single μ 1 - a) = ZMod.torusLift (x - a) + Pi.single μ 1 := by
  rw [show x + Pi.single μ 1 - a = x - a + Pi.single μ 1 by abel]
  exact torusLift_add_single_of_lt _ μ (by omega)

/-- **The target of a link of the box is in the box.** -/
theorem target_mem_torusBox_of_mem_torusBoxLinks (hn : n ≤ M) {a : ι → ZMod M}
    {l : LatticeLink (ι → ZMod M) ι} (hl : l ∈ torusBoxLinks a n) :
    l.site + Pi.single l.dir 1 ∈ torusBox a n := by
  rw [mem_torusBoxLinks] at hl
  rw [mem_torusBox, torusLift_add_single_sub_of_lt hn a l.site l.dir hl.2]
  intro ν
  by_cases hν : ν = l.dir
  · subst hν
    simpa using hl.2
  · simpa [Pi.single_eq_of_ne hν] using hl.1 ν

/-- **A link is in the box iff both its ends are**, for a box of side `n < M`. -/
theorem mem_torusBoxLinks_iff (hn : n < M) {a : ι → ZMod M} {l : LatticeLink (ι → ZMod M) ι} :
    l ∈ torusBoxLinks a n ↔
      l.site ∈ torusBox a n ∧ l.site + Pi.single l.dir 1 ∈ torusBox a n := by
  refine ⟨fun hl ↦ ⟨mem_torusBox.2 (mem_torusBoxLinks.1 hl).1,
    target_mem_torusBox_of_mem_torusBoxLinks hn.le hl⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
  rw [mem_torusBox] at h1 h2
  refine mem_torusBoxLinks.2 ⟨h1, ?_⟩
  by_contra hc
  have hlt := h1 l.dir
  have he : ZMod.torusLift (l.site - a) l.dir + 1 = n := by omega
  have h3 := torusLift_add_single_sub_of_lt (n := n + 1) (by omega) a l.site l.dir (by omega)
  have h4 := h2 l.dir
  rw [h3] at h4
  simp only [Pi.add_apply, Pi.single_eq_same] at h4
  omega

/-- **The links of a plaquette of the box are links of the box.** -/
theorem mem_torusBoxLinks_of_mem_torusBoxPlaquettes (hn : n ≤ M) {a : ι → ZMod M}
    {p : LatticePlaquette (ι → ZMod M) ι} (hp : p ∈ torusBoxPlaquettes a n) :
    (⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod M) ι) ∈ torusBoxLinks a n ∧
      (⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : LatticeLink (ι → ZMod M) ι) ∈
        torusBoxLinks a n ∧
      (⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : LatticeLink (ι → ZMod M) ι) ∈
        torusBoxLinks a n ∧
      (⟨p.site, p.dir2⟩ : LatticeLink (ι → ZMod M) ι) ∈ torusBoxLinks a n := by
  rw [mem_torusBoxPlaquettes] at hp
  obtain ⟨h0, h1, h2⟩ := hp
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  refine ⟨mem_torusBoxLinks.2 ⟨h0, h1⟩, mem_torusBoxLinks.2 ⟨fun ν ↦ ?_, ?_⟩,
    mem_torusBoxLinks.2 ⟨fun ν ↦ ?_, ?_⟩, mem_torusBoxLinks.2 ⟨h0, h2⟩⟩
  · rw [torusLift_add_single_sub_of_lt hn a p.site p.dir1 h1]
    by_cases hν : ν = p.dir1
    · subst hν
      simpa using h1
    · simpa [Pi.single_eq_of_ne hν] using h0 ν
  · rw [torusLift_add_single_sub_of_lt hn a p.site p.dir1 h1]
    simpa [Pi.single_eq_of_ne hne.symm] using h2
  · rw [torusLift_add_single_sub_of_lt hn a p.site p.dir2 h2]
    by_cases hν : ν = p.dir2
    · subst hν
      simpa using h2
    · simpa [Pi.single_eq_of_ne hν] using h0 ν
  · rw [torusLift_add_single_sub_of_lt hn a p.site p.dir2 h2]
    simpa [Pi.single_eq_of_ne hne] using h1

/-- **Each site of the box is the target of at most `d` links of the box**:
`∑_{l ⊂ B} f (l.site + e_l) ≤ d ∑_{x ∈ B} f x` for `f ≥ 0`. -/
theorem sum_torusBoxLinks_target_le (hn : n ≤ M) (a : ι → ZMod M) {f : (ι → ZMod M) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ l ∈ torusBoxLinks a n, f (l.site + Pi.single l.dir 1) ≤
      Fintype.card ι * ∑ x ∈ torusBox a n, f x := by
  classical
  calc ∑ l ∈ torusBoxLinks a n, f (l.site + Pi.single l.dir 1)
      ≤ ∑ l : LatticeLink (ι → ZMod M) ι,
          if l.site + Pi.single l.dir 1 ∈ torusBox a n then f (l.site + Pi.single l.dir 1)
            else 0 := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ hf _
        rw [mem_filter]
        exact ⟨mem_univ _, target_mem_torusBox_of_mem_torusBoxLinks hn hl⟩
    _ = ∑ μ : ι, ∑ x : ι → ZMod M,
          if x + Pi.single μ 1 ∈ torusBox a n then f (x + Pi.single μ 1) else 0 := by
        rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
        rfl
    _ = ∑ _μ : ι, ∑ x ∈ torusBox a n, f x := by
        refine sum_congr rfl fun μ _ ↦ ?_
        exact (Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : ι → ZMod M))
          (fun x ↦ if x ∈ torusBox a n then f x else 0)).trans (sum_ite_mem_univ _ _)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **Each site of the box is the site of at most `d` links of the box**:
`∑_{l ⊂ B} f l.site ≤ d ∑_{x ∈ B} f x` for `f ≥ 0`. -/
theorem sum_torusBoxLinks_site_le (a : ι → ZMod M) {f : (ι → ZMod M) → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ l ∈ torusBoxLinks a n, f l.site ≤ Fintype.card ι * ∑ x ∈ torusBox a n, f x := by
  classical
  calc ∑ l ∈ torusBoxLinks a n, f l.site
      ≤ ∑ l : LatticeLink (ι → ZMod M) ι, if l.site ∈ torusBox a n then f l.site else 0 := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun l hl ↦ ?_) fun _ _ _ ↦ hf _
        rw [mem_filter, mem_torusBox]
        exact ⟨mem_univ _, (mem_torusBoxLinks.1 hl).1⟩
    _ = ∑ _μ : ι, ∑ x ∈ torusBox a n, f x := by
        rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        exact sum_ite_mem_univ _ _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

/-- **A link position of the plaquettes of the box** is a link of the box at most `d²` times:
for a shift `g μ ν` and a direction `k μ ν` such that the link `(p.site + g, k)` of every plaquette
of the box is a link of the box, `∑_{p ⊂ B} f (p.site + g, k) ≤ d² ∑_{l ⊂ B} f l` for `f ≥ 0`. -/
theorem sum_torusBoxPlaquettes_link_le (a : ι → ZMod M) {f : LatticeLink (ι → ZMod M) ι → ℝ}
    (hf : ∀ l, 0 ≤ f l) (g : ι → ι → ι → ZMod M) (k : ι → ι → ι)
    (hg : ∀ p ∈ torusBoxPlaquettes a n,
      (⟨p.site + g p.dir1 p.dir2, k p.dir1 p.dir2⟩ : LatticeLink (ι → ZMod M) ι) ∈
        torusBoxLinks a n) :
    ∑ p ∈ torusBoxPlaquettes a n, f ⟨p.site + g p.dir1 p.dir2, k p.dir1 p.dir2⟩ ≤
      (Fintype.card ι : ℝ) ^ 2 * ∑ l ∈ torusBoxLinks a n, f l := by
  classical
  obtain ⟨F, hF⟩ : ∃ F : LatticeLink (ι → ZMod M) ι → ℝ,
      F = fun l ↦ if l ∈ torusBoxLinks a n then f l else 0 := ⟨_, rfl⟩
  have hF0 (l) : 0 ≤ F l := by
    rw [hF]
    dsimp only
    split_ifs
    · exact hf l
    · exact le_rfl
  have hslice (μ : ι) (s : ι → ZMod M) : ∑ x : ι → ZMod M, F ⟨x + s, μ⟩ ≤ ∑ l, F l := by
    calc ∑ x : ι → ZMod M, F ⟨x + s, μ⟩ = ∑ x : ι → ZMod M, F ⟨x, μ⟩ :=
          Equiv.sum_comp (Equiv.addRight s) (fun x ↦ F ⟨x, μ⟩)
      _ ≤ ∑ l, F l := by
          rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
          exact single_le_sum (f := fun ν ↦ ∑ x : ι → ZMod M, F ⟨x, ν⟩)
            (fun ν _ ↦ sum_nonneg fun x _ ↦ hF0 _) (mem_univ μ)
  have hcard : ((univ : Finset {q : ι × ι // q.1 < q.2}).card : ℝ) ≤
      (Fintype.card ι : ℝ) ^ 2 := by
    have h : (univ : Finset {q : ι × ι // q.1 < q.2}).card ≤ (univ : Finset (ι × ι)).card :=
      card_le_card_of_injOn Subtype.val (fun _ _ ↦ mem_univ _) Subtype.val_injective.injOn
    have h2 : (univ : Finset (ι × ι)).card = Fintype.card ι * Fintype.card ι := by
      rw [card_univ, Fintype.card_prod]
    rw [h2] at h
    rw [sq]
    exact_mod_cast h
  calc ∑ p ∈ torusBoxPlaquettes a n, f ⟨p.site + g p.dir1 p.dir2, k p.dir1 p.dir2⟩
      = ∑ p ∈ torusBoxPlaquettes a n, F ⟨p.site + g p.dir1 p.dir2, k p.dir1 p.dir2⟩ :=
        sum_congr rfl fun p hp ↦ by rw [hF]; simp only [hg p hp, ↓reduceIte]
    _ ≤ ∑ p : LatticePlaquette (ι → ZMod M) ι, F ⟨p.site + g p.dir1 p.dir2, k p.dir1 p.dir2⟩ :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ hF0 _
    _ = ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x : ι → ZMod M,
          F ⟨x + g q.1.1 q.1.2, k q.1.1 q.1.2⟩ := by
        rw [← LatticePlaquette.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
        rfl
    _ ≤ ∑ _q : {q : ι × ι // q.1 < q.2}, ∑ l, F l := sum_le_sum fun q _ ↦ hslice _ _
    _ = ((univ : Finset {q : ι × ι // q.1 < q.2}).card : ℝ) * ∑ l, F l := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.card ι : ℝ) ^ 2 * ∑ l, F l :=
        mul_le_mul_of_nonneg_right hcard (sum_nonneg fun l _ ↦ hF0 l)
    _ = _ := by rw [hF, sum_ite_mem_univ]

end Box


/-! ### The flat step on a box -/

section Flat

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {M n : ℕ} [NeZero M] [NeZero n]

omit [Fintype ι] [Nonempty ι] [NeZero M] in
/-- **The covariant curl near the flat field on a plaquette** (rs21 (3.6), the curl): if the four
links of `p` are within `δ` of `1`, the covariant curl `C_p(h)` is within
`10 δ (‖h l₂‖ + ‖h l₃‖ + ‖h l₄‖)` of the flat curl `h l₁ + h l₂ - h l₃ - h l₄`,
`l₁ = (x, μ)`, `l₂ = (x + e_μ, ν)`, `l₃ = (x + e_ν, μ)`, `l₄ = (x, ν)`
(`covariantCurlC_sub_covariantExtCurl`, `covariantSquareCurl_apply`). -/
theorem norm_curlC_sub_covariantCurlC_le (V : LatticeLink (ι → ZMod M) ι → unitary A)
    (h : LatticeLink (ι → ZMod M) ι → A) (p : LatticePlaquette (ι → ZMod M) ι) {δ : ℝ}
    (h₁ : ‖((V ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ ≤ δ)
    (h₂ : ‖((V ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : unitary A) : A) - 1‖ ≤ δ)
    (h₃ : ‖((V ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : unitary A) : A) - 1‖ ≤ δ)
    (h₄ : ‖((V ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ ≤ δ) :
    ‖(h ⟨p.site, p.dir1⟩ + h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - h ⟨p.site, p.dir2⟩) -
        covariantCurlC (Pi.single · 1) V h p‖ ≤
      10 * δ * (‖h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩‖ +
        ‖h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩‖ + ‖h ⟨p.site, p.dir2⟩‖) := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans h₁
  have hform := covariantCurlC_sub_covariantExtCurl (Pi.single · (1 : ZMod M)) V h p
  rw [covariantExtCurl_apply, covariantSquareCurl_apply] at hform
  set P := plaquetteHolonomy (Pi.single · (1 : ZMod M)) V p with hPdef
  have hP : ‖((P : unitary A) : A) - 1‖ ≤ 4 * δ := by
    rw [hPdef, plaquetteHolonomy_eq_pathHolonomy]
    refine (norm_pathHolonomy_sub_one_le (η := δ) fun l hl ↦ ?_).trans ?_
    · simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget, ↓reduceIte,
        Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · convert h₃ using 5
        abel_nf
      · convert h₄ using 5
        abel_nf
    · rw [show (plaquetteWord p).length = 4 from rfl]
      push_cast
      rfl
  set q : A := -(h ⟨p.site, p.dir2⟩ + unitaryConj (V ⟨p.site, p.dir2⟩)
    (h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)) with hq
  have hc : covariantCurlC (Pi.single · 1) V h p = (h ⟨p.site, p.dir1⟩ +
      unitaryConj (V ⟨p.site, p.dir1⟩) (h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) -
      unitaryConj (V ⟨p.site, p.dir2⟩) (h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) -
      h ⟨p.site, p.dir2⟩) + (unitaryConj P q - q) := by
    rw [← hform]
    abel
  have hq' : ‖q‖ ≤ ‖h ⟨p.site, p.dir2⟩‖ + ‖h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩‖ := by
    rw [hq, norm_neg]
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_unitaryConj_apply]
  rw [hc]
  set h₂' := h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩
  set h₃' := h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩
  have e : h ⟨p.site, p.dir1⟩ + h₂' - h₃' - h ⟨p.site, p.dir2⟩ -
      ((h ⟨p.site, p.dir1⟩ + unitaryConj (V ⟨p.site, p.dir1⟩) h₂' -
        unitaryConj (V ⟨p.site, p.dir2⟩) h₃' - h ⟨p.site, p.dir2⟩) + (unitaryConj P q - q)) =
      -(unitaryConj (V ⟨p.site, p.dir1⟩) h₂' - h₂') +
        (unitaryConj (V ⟨p.site, p.dir2⟩) h₃' - h₃') - (unitaryConj P q - q) := by
    abel
  rw [e]
  have b₁ := norm_unitaryConj_sub_le (V ⟨p.site, p.dir1⟩) h₂'
  have b₂ := norm_unitaryConj_sub_le (V ⟨p.site, p.dir2⟩) h₃'
  have b₃ := norm_unitaryConj_sub_le P q
  have n₁ := mul_le_mul_of_nonneg_right h₁ (norm_nonneg h₂')
  have n₂ := mul_le_mul_of_nonneg_right h₄ (norm_nonneg h₃')
  have n₃ := mul_le_mul hP hq' (norm_nonneg q) (by positivity)
  calc _ ≤ ‖-(unitaryConj (V ⟨p.site, p.dir1⟩) h₂' - h₂')‖ +
          ‖unitaryConj (V ⟨p.site, p.dir2⟩) h₃' - h₃'‖ + ‖unitaryConj P q - q‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 2 * δ * ‖h₂'‖ + 2 * δ * ‖h₃'‖ +
          2 * (4 * δ) * (‖h ⟨p.site, p.dir2⟩‖ + ‖h₃'‖) := by
        rw [norm_neg]
        nlinarith [norm_nonneg h₂', norm_nonneg h₃']
    _ ≤ _ := by nlinarith [norm_nonneg h₂', norm_nonneg h₃', norm_nonneg (h ⟨p.site, p.dir2⟩)]


/-- The arithmetic of the flat step (`exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_flat`):
from the Poincaré bounds `e₀ ≤ n²/8 P`, `Φ ≤ n²/8 S`, `S ≤ 2 Y + 2 e₀`, the curl comparison
`P ≤ 2 C + 1800 d² γ δ² Y`, the frame bound `R ≤ 2 e₀ + 8 γ δ² d Φ` and `X = γ δ² n² ≤ 1`,
`Φ ≤ 57 d² n² (Y + n² C)` and `R ≤ d n² C + 902 d³ X Y`. -/
theorem flat_slice_arith {n Cc Ya e₀ Pc S Φ R X γ δ d : ℝ} (he₀P : e₀ ≤ n ^ 2 / 8 * Pc)
    (hcurl : Pc ≤ 2 * Cc + 1800 * d ^ 2 * γ * δ ^ 2 * Ya) (hΦg : Φ ≤ n ^ 2 / 8 * S)
    (hgrad : S ≤ 2 * Ya + 2 * e₀) (hR : R ≤ 2 * e₀ + 8 * γ * δ ^ 2 * (d * Φ)) (hd1 : 1 ≤ d)
    (hγ0 : 0 ≤ γ) (hX0 : 0 ≤ X) (hXn : γ * δ ^ 2 * n ^ 2 = X) (hδn : X ≤ 1) (hYa0 : 0 ≤ Ya)
    (hCc0 : 0 ≤ Cc) (he₀0 : 0 ≤ e₀) :
    Φ ≤ 57 * d ^ 2 * n ^ 2 * (Ya + n ^ 2 * Cc) ∧ R ≤ d * n ^ 2 * Cc + 902 * d ^ 3 * X * Ya := by
  have hn8 : (0 : ℝ) ≤ n ^ 2 / 8 := by positivity
  have A1 : e₀ ≤ n ^ 2 / 4 * Cc + 225 * d ^ 2 * X * Ya := by
    calc e₀ ≤ n ^ 2 / 8 * Pc := he₀P
      _ ≤ n ^ 2 / 8 * (2 * Cc + 1800 * d ^ 2 * γ * δ ^ 2 * Ya) :=
          mul_le_mul_of_nonneg_left hcurl hn8
      _ = n ^ 2 / 4 * Cc + 225 * d ^ 2 * (γ * δ ^ 2 * n ^ 2) * Ya := by ring
      _ = _ := by rw [hXn]
  have A2 : Φ ≤ n ^ 2 / 4 * (Ya + e₀) := by
    calc Φ ≤ n ^ 2 / 8 * S := hΦg
      _ ≤ n ^ 2 / 8 * (2 * Ya + 2 * e₀) := mul_le_mul_of_nonneg_left hgrad hn8
      _ = _ := by ring
  have hXYa : X * Ya ≤ Ya := by simpa using mul_le_mul_of_nonneg_right hδn hYa0
  have hXY0 : 0 ≤ X * Ya := mul_nonneg hX0 hYa0
  have hd2 : 0 ≤ d ^ 2 - 1 := by
    have : d ^ 2 - 1 = (d - 1) * (d + 1) := by ring
    rw [this]
    exact mul_nonneg (by linarith) (by linarith)
  have hnY : 0 ≤ n ^ 2 * Ya := mul_nonneg (sq_nonneg _) hYa0
  have hnC : 0 ≤ (n ^ 2) ^ 2 * Cc := mul_nonneg (sq_nonneg _) hCc0
  refine ⟨?_, ?_⟩
  · have e1 : 0 ≤ (d ^ 2 - 1) * (n ^ 2 * Ya) := mul_nonneg hd2 hnY
    have e2 : 0 ≤ (d ^ 2 * n ^ 2) * (Ya - X * Ya) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) (by linarith)
    have e3 : 0 ≤ (d ^ 2 - 1) * ((n ^ 2) ^ 2 * Cc) := mul_nonneg hd2 hnC
    have e5 : 0 ≤ d ^ 2 * (n ^ 2 * Ya) := mul_nonneg (sq_nonneg _) hnY
    have e4 : n ^ 2 / 4 * (Ya + e₀) ≤
        n ^ 2 / 4 * (Ya + (n ^ 2 / 4 * Cc + 225 * d ^ 2 * X * Ya)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith [e1, e2, e3, e4, e5]
  · have f0 : 0 ≤ 2 * d * (1 - X) * e₀ :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) he₀0
    have hnCc : 0 ≤ n ^ 2 * Cc := mul_nonneg (sq_nonneg _) hCc0
    have f1 : 0 ≤ (d - 1) * (n ^ 2 * Cc) := mul_nonneg (by linarith) hnCc
    have hd32 : 0 ≤ d ^ 3 - d ^ 2 := by
      have : d ^ 3 - d ^ 2 = d ^ 2 * (d - 1) := by ring
      rw [this]
      exact mul_nonneg (sq_nonneg d) (by linarith)
    have hd31 : 0 ≤ d ^ 3 - d := by
      have : d ^ 3 - d = d * (d - 1) * (d + 1) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    have f2 : 0 ≤ (d ^ 3 - d ^ 2) * (X * Ya) := mul_nonneg hd32 hXY0
    have f3 : 0 ≤ (d ^ 3 - d) * (X * Ya) := mul_nonneg hd31 hXY0
    have f6 : 0 ≤ d * (X * Ya) := mul_nonneg (by linarith) hXY0
    have f4 := mul_le_mul_of_nonneg_left A1 (by linarith : (0 : ℝ) ≤ 2 + 2 * d)
    have h8 : 0 ≤ 8 * γ * δ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hγ0) (sq_nonneg δ)
    have f5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left A2
      (by linarith : 0 ≤ d)) h8
    calc R ≤ 2 * e₀ + 8 * γ * δ ^ 2 * (d * Φ) := hR
      _ ≤ 2 * e₀ + 8 * γ * δ ^ 2 * (d * (n ^ 2 / 4 * (Ya + e₀))) := by linarith
      _ = 2 * e₀ + 2 * d * (γ * δ ^ 2 * n ^ 2) * (Ya + e₀) := by ring
      _ = 2 * e₀ + 2 * d * X * (Ya + e₀) := by rw [hXn]
      _ ≤ (2 + 2 * d) * e₀ + 2 * d * X * Ya := by linarith [f0]
      _ ≤ (2 + 2 * d) * (n ^ 2 / 4 * Cc + 225 * d ^ 2 * X * Ya) + 2 * d * X * Ya := by
          linarith [f4]
      _ ≤ d * n ^ 2 * Cc + 902 * d ^ 3 * X * Ya := by linarith [f1, f2, f3, f6, hnCc]

/-- **The flat step of the local slice on a box** (rs21 §5, the flat local step and the frame
comparison (3.6)): on the box `B = a + [0, n)^ι`, `n < M`, if the links of `V` in the box are
within `δ` of `1` and `γ (δ n)² ≤ 1`, `γ = ‖τ‖ ∑_a ‖b_a‖²`, then for every field `Y` there is a
gauge function `ψ` of mean zero on the box with
`∑_{x ∈ B} |ψ x|² ≤ 57 d² n² (∑_{l ⊂ B} |Y l|² + n² ∑_{p ⊂ B} τ (C_p(Y)²))` and
`∑_{l ⊂ B} |Y l - D(V) ψ (l)|² ≤ d n² ∑_{p ⊂ B} τ (C_p(Y)²) + 902 d³ γ (δ n)² ∑_{l ⊂ B} |Y l|²`,
in the coordinates of a trace-orthonormal basis `b`, `C_p` the covariant curl at `V`. The flat
potential is minus the Poincaré potential of the coordinates of `Y`
(`exists_sum_norm_sub_sq_le_torusBox`, normalised to mean zero,
`sum_norm_sub_mean_sq_le_torusBox`); `D(V)` and `C_p` are flat up to `O(δ)`
(`dotProduct_equivFun_unitaryConjLinear_sub_le`, `norm_curlC_sub_covariantCurlC_le`). -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_flat {τ : A →L[ℝ] ℝ}
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    (V : LatticeLink (ι → ZMod M) ι → unitary A) (a₀ : ι → ZMod M) (hn : n < M) {δ : ℝ}
    (hδ : ∀ l ∈ torusBoxLinks a₀ n, ‖((V l : unitary A) : A) - 1‖ ≤ δ)
    (hδn : ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (δ * n) ^ 2 ≤ 1)
    (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A) :
    ∃ ψ : (ι → ZMod M) → selfAdjoint A, ∑ x ∈ torusBox a₀ n, ψ x = 0 ∧
      ∑ x ∈ torusBox a₀ n, b.equivFun (ψ x) ⬝ᵥ b.equivFun (ψ x) ≤
        57 * (Fintype.card ι : ℝ) ^ 2 * (n : ℝ) ^ 2 *
          (∑ l ∈ torusBoxLinks a₀ n, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) +
            (n : ℝ) ^ 2 * ∑ p ∈ torusBoxPlaquettes a₀ n,
              τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p *
                covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p)) ∧
      ∑ l ∈ torusBoxLinks a₀ n, b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ⬝ᵥ
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ≤
        Fintype.card ι * (n : ℝ) ^ 2 * ∑ p ∈ torusBoxPlaquettes a₀ n,
            τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p *
              covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p) +
          902 * (Fintype.card ι : ℝ) ^ 3 * (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (δ * n) ^ 2) *
            ∑ l ∈ torusBoxLinks a₀ n, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
  classical
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ‖τ‖ * ∑ a, ‖(b a : A)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hγ] at hδn ⊢
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Fintype.card ι := ⟨_, rfl⟩
  rw [← hd]
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  -- coordinates in the Euclidean space
  obtain ⟨toE, htoE_def⟩ : ∃ toE : selfAdjoint A →ₗ[ℝ] EuclideanSpace ℝ κ,
      toE = (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
        b.equivFun.toLinearMap := ⟨_, rfl⟩
  obtain ⟨fromE, hfromE_def⟩ : ∃ fromE : EuclideanSpace ℝ κ →ₗ[ℝ] selfAdjoint A,
      fromE = b.equivFun.symm.toLinearMap ∘ₗ
        (EuclideanSpace.equiv κ ℝ).toLinearEquiv.toLinearMap := ⟨_, rfl⟩
  have htoE (y : selfAdjoint A) : ‖toE y‖ ^ 2 = b.equivFun y ⬝ᵥ b.equivFun y := by
    rw [htoE_def]
    exact norm_sq_euclideanSpace_equiv_symm _
  have hto_from (v : EuclideanSpace ℝ κ) : toE (fromE v) = v := by
    rw [htoE_def, hfromE_def]
    change (EuclideanSpace.equiv κ ℝ).symm (b.equivFun (b.equivFun.symm
      ((EuclideanSpace.equiv κ ℝ) v))) = v
    rw [LinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
  -- the flat Poincaré potential, normalised to mean zero on the box
  obtain ⟨Z, hZ⟩ : ∃ Z : LatticeLink (ι → ZMod M) ι → EuclideanSpace ℝ κ,
      Z = fun l ↦ toE (Y l) := ⟨_, rfl⟩
  have hZl (l : LatticeLink (ι → ZMod M) ι) : Z l = toE (Y l) := by rw [hZ]
  obtain ⟨φ₁, hφ₁⟩ := exists_sum_norm_sub_sq_le_torusBox hn.le a₀ Z
  obtain ⟨φbar, hφbar⟩ : ∃ v : EuclideanSpace ℝ κ,
      v = ((n : ℝ) ^ Fintype.card ι)⁻¹ • ∑ y ∈ torusBox a₀ n, φ₁ y := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (ι → ZMod M) → EuclideanSpace ℝ κ, φ = fun x ↦ φ₁ x - φbar :=
    ⟨_, rfl⟩
  have hφx (x : ι → ZMod M) : φ x = φ₁ x - φbar := by rw [hφ]
  have hdφ (x y : ι → ZMod M) : φ y - φ x = φ₁ y - φ₁ x := by
    rw [hφx, hφx]
    abel
  have hn0 : (0 : ℝ) < (n : ℝ) ^ Fintype.card ι := pow_pos (by exact_mod_cast NeZero.pos n) _
  have hφsum : ∑ x ∈ torusBox a₀ n, φ x = 0 := by
    have hc : ((torusBox a₀ n).card : ℝ) = (n : ℝ) ^ Fintype.card ι := by
      rw [card_torusBox hn.le]
      push_cast
      ring
    simp only [hφx, sum_sub_distrib, sum_const]
    rw [← Nat.cast_smul_eq_nsmul ℝ, hc, hφbar, smul_smul, mul_inv_cancel₀ hn0.ne', one_smul,
      sub_self]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : (ι → ZMod M) → selfAdjoint A, ψ = fun x ↦ fromE (-φ x) := ⟨_, rfl⟩
  have htoEψ (x : ι → ZMod M) : toE (ψ x) = -φ x := by rw [hψ]; exact hto_from _
  have hnbψ (x : ι → ZMod M) : b.equivFun (ψ x) ⬝ᵥ b.equivFun (ψ x) = ‖φ x‖ ^ 2 := by
    rw [← htoE, htoEψ, norm_neg]
  have hψsum : ∑ x ∈ torusBox a₀ n, ψ x = 0 := by
    rw [hψ]
    simp only [← map_sum, sum_neg_distrib, hφsum, neg_zero, map_zero]
  refine ⟨ψ, hψsum, ?_⟩
  -- the sums
  obtain ⟨Ya, hYa⟩ : ∃ Ya, Ya = ∑ l ∈ torusBoxLinks a₀ n, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) :=
    ⟨_, rfl⟩
  obtain ⟨Cc, hCc⟩ : ∃ Cc, Cc = ∑ p ∈ torusBoxPlaquettes a₀ n,
      τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p) := ⟨_, rfl⟩
  rw [← hYa, ← hCc]
  have hYa0 : 0 ≤ Ya := by rw [hYa]; exact sum_nonneg fun l _ ↦ dotProduct_self_nonneg _
  -- the self-adjoint covariant curls and their traces
  have hcsa (p : LatticePlaquette (ι → ZMod M) ι) :
      IsSelfAdjoint (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p) := by
    rw [covariantCurlC_coe]
    exact isSelfAdjoint_pathHolonomyDeriv _ _ _ _ _
  have hτc (p : LatticePlaquette (ι → ZMod M) ι) :
      τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p) =
      b.equivFun ⟨_, hcsa p⟩ ⬝ᵥ b.equivFun ⟨_, hcsa p⟩ := by
    rw [selfAdjoint.trace_mul_eq_sum_repr_mul hb ⟨_, hcsa p⟩ ⟨_, hcsa p⟩]
    simp [dotProduct, Module.Basis.equivFun_apply]
  have hCc0 : 0 ≤ Cc := by
    rw [hCc]
    exact sum_nonneg fun p _ ↦ by rw [hτc]; exact dotProduct_self_nonneg _
  have hδ0 : ∀ l ∈ torusBoxLinks a₀ n, 0 ≤ δ := fun l hl ↦ (norm_nonneg _).trans (hδ l hl)
  have hγb : ∀ y : selfAdjoint A, ‖τ‖ * ‖(y : A)‖ ^ 2 ≤
      γ * (b.equivFun y ⬝ᵥ b.equivFun y) := fun y ↦ by
    rw [hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b y)
      (norm_nonneg _)
  -- the flat Poincaré inequalities
  obtain ⟨Pc, hPc⟩ : ∃ Pc, Pc = ∑ p ∈ torusBoxPlaquettes a₀ n,
      ‖curl (Pi.single · 1) Z p‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = ∑ l ∈ torusBoxLinks a₀ n,
      ‖Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = ∑ x ∈ torusBox a₀ n, ‖φ x‖ ^ 2 := ⟨_, rfl⟩
  have he₀0 : 0 ≤ e₀ := by rw [he₀]; exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; exact sum_nonneg fun _ _ ↦ sq_nonneg _
  have he₀P : e₀ ≤ (n : ℝ) ^ 2 / 8 * Pc := by
    rw [he₀, hPc]
    refine le_trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_)) hφ₁
    rw [hdφ]
  have hgrad : ∑ l ∈ torusBoxLinks a₀ n,
      ‖φ (l.site + Pi.single l.dir 1) - φ l.site‖ ^ 2 ≤ 2 * Ya + 2 * e₀ := by
    rw [hYa, he₀, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun l _ ↦ ?_
    have h := Multiscale.norm_add_sq_le_two_mul (Z l)
      (-(Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)))
    have e : Z l + -(Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)) =
        φ (l.site + Pi.single l.dir 1) - φ l.site := by abel
    rw [norm_neg, e] at h
    have hz : ‖Z l‖ ^ 2 = b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by rw [hZl, htoE]
    rw [hz] at h
    exact h
  have hΦg : Φ ≤ (n : ℝ) ^ 2 / 8 * ∑ l ∈ torusBoxLinks a₀ n,
      ‖φ (l.site + Pi.single l.dir 1) - φ l.site‖ ^ 2 := by
    rw [hΦ]
    refine le_trans (le_of_eq ?_) ((sum_norm_sub_mean_sq_le_torusBox hn.le a₀ φ₁).trans
      (le_of_eq ?_))
    · exact sum_congr rfl fun x _ ↦ by rw [hφx, hφbar]
    · congr 1
      exact sum_congr rfl fun l _ ↦ by rw [hdφ]
  -- the curl in the frame
  have hcurl : Pc ≤ 2 * Cc + 1800 * d ^ 2 * γ * δ ^ 2 * Ya := by
    have hpl (p : LatticePlaquette (ι → ZMod M) ι) (hp : p ∈ torusBoxPlaquettes a₀ n) :
        ‖curl (Pi.single · 1) Z p‖ ^ 2 ≤
          2 * τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p *
            covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p) +
          600 * γ * δ ^ 2 *
            (b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) ⬝ᵥ
                b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) +
              b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) ⬝ᵥ
                b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) +
              b.equivFun (Y ⟨p.site, p.dir2⟩) ⬝ᵥ b.equivFun (Y ⟨p.site, p.dir2⟩)) := by
      obtain ⟨h1, h2, h3, h4⟩ := mem_torusBoxLinks_of_mem_torusBoxPlaquettes hn.le hp
      have hw := norm_curlC_sub_covariantCurlC_le V (fun l ↦ (Y l : A)) p (hδ _ h1) (hδ _ h2)
        (hδ _ h3) (hδ _ h4)
      have hδp := hδ0 _ h1
      obtain ⟨c, hc⟩ : ∃ c : selfAdjoint A, c = ⟨_, hcsa p⟩ := ⟨_, rfl⟩
      obtain ⟨w, hw_def⟩ : ∃ w : selfAdjoint A, w = Y ⟨p.site, p.dir1⟩ +
        Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ - Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
          Y ⟨p.site, p.dir2⟩ := ⟨_, rfl⟩
      have hcZ : curl (Pi.single · 1) Z p = toE w := by
        rw [curl_apply, hw_def]
        simp only [hZl, map_add, map_sub]
      have hwc : ((w - c : selfAdjoint A) : A) =
          ((Y ⟨p.site, p.dir1⟩ : A) + Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
            Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - Y ⟨p.site, p.dir2⟩) -
          covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p := by
        rw [AddSubgroupClass.coe_sub, hw_def, hc]
        push_cast
        rfl
      have hwc' := dotProduct_equivFun_le_norm_sq b hb (w - c)
      rw [hwc] at hwc'
      obtain ⟨A₂, hA₂⟩ : ∃ r, r = ‖(Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ : A)‖ := ⟨_, rfl⟩
      obtain ⟨A₃, hA₃⟩ : ∃ r, r = ‖(Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ : A)‖ := ⟨_, rfl⟩
      obtain ⟨A₄, hA₄⟩ : ∃ r, r = ‖(Y ⟨p.site, p.dir2⟩ : A)‖ := ⟨_, rfl⟩
      rw [← hA₂, ← hA₃, ← hA₄] at hw
      have hsq : (10 * δ * (A₂ + A₃ + A₄)) ^ 2 ≤ 300 * δ ^ 2 * (A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2) := by
        nlinarith [sq_nonneg (A₂ - A₃), sq_nonneg (A₂ - A₄), sq_nonneg (A₃ - A₄), sq_nonneg δ]
      have hnw := pow_le_pow_left₀ (norm_nonneg _) hw 2
      have g2 := hγb (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      have g3 := hγb (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
      have g4 := hγb (Y ⟨p.site, p.dir2⟩)
      rw [← hA₂] at g2
      rw [← hA₃] at g3
      rw [← hA₄] at g4
      have hsplit := add_dotProduct_add_le (b.equivFun c) (b.equivFun (w - c))
      rw [← map_add, add_sub_cancel] at hsplit
      rw [hcZ, htoE, hτc, ← hc]
      have hτ0 : 0 ≤ ‖τ‖ := norm_nonneg _
      have k1 := mul_le_mul_of_nonneg_left (hnw.trans hsq) hτ0
      have k2 : ‖τ‖ * (300 * δ ^ 2 * (A₂ ^ 2 + A₃ ^ 2 + A₄ ^ 2)) =
          300 * δ ^ 2 * (‖τ‖ * A₂ ^ 2 + ‖τ‖ * A₃ ^ 2 + ‖τ‖ * A₄ ^ 2) := by ring
      have k3 : 300 * δ ^ 2 * (‖τ‖ * A₂ ^ 2 + ‖τ‖ * A₃ ^ 2 + ‖τ‖ * A₄ ^ 2) ≤
          300 * δ ^ 2 * (γ * (b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) ⬝ᵥ
              b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)) +
            γ * (b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) ⬝ᵥ
              b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)) +
            γ * (b.equivFun (Y ⟨p.site, p.dir2⟩) ⬝ᵥ b.equivFun (Y ⟨p.site, p.dir2⟩))) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by norm_num) (sq_nonneg δ))
      calc b.equivFun w ⬝ᵥ b.equivFun w
          ≤ 2 * (b.equivFun c ⬝ᵥ b.equivFun c) + 2 * (b.equivFun (w - c) ⬝ᵥ
            b.equivFun (w - c)) := hsplit
        _ ≤ 2 * (b.equivFun c ⬝ᵥ b.equivFun c) + 2 * (300 * δ ^ 2 *
            (γ * (b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) ⬝ᵥ
              b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)) +
            γ * (b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) ⬝ᵥ
              b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)) +
            γ * (b.equivFun (Y ⟨p.site, p.dir2⟩) ⬝ᵥ b.equivFun (Y ⟨p.site, p.dir2⟩)))) := by
          linarith
        _ = _ := by ring
    have hsum3 : ∑ p ∈ torusBoxPlaquettes a₀ n,
        (b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) ⬝ᵥ
            b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) +
          b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) ⬝ᵥ
            b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) +
          b.equivFun (Y ⟨p.site, p.dir2⟩) ⬝ᵥ b.equivFun (Y ⟨p.site, p.dir2⟩)) ≤
        3 * d ^ 2 * Ya := by
      rw [sum_add_distrib, sum_add_distrib]
      have s2 := sum_torusBoxPlaquettes_link_le a₀ (f := fun l ↦ b.equivFun (Y l) ⬝ᵥ
        b.equivFun (Y l)) (fun _ ↦ dotProduct_self_nonneg _) (fun μ _ ↦ Pi.single μ 1)
        (fun _ ν ↦ ν) (fun p hp ↦ (mem_torusBoxLinks_of_mem_torusBoxPlaquettes hn.le hp).2.1)
      have s3 := sum_torusBoxPlaquettes_link_le a₀ (f := fun l ↦ b.equivFun (Y l) ⬝ᵥ
        b.equivFun (Y l)) (fun _ ↦ dotProduct_self_nonneg _) (fun _ ν ↦ Pi.single ν 1)
        (fun μ _ ↦ μ) (fun p hp ↦ (mem_torusBoxLinks_of_mem_torusBoxPlaquettes hn.le hp).2.2.1)
      have s4 := sum_torusBoxPlaquettes_link_le a₀ (f := fun l ↦ b.equivFun (Y l) ⬝ᵥ
        b.equivFun (Y l)) (fun _ ↦ dotProduct_self_nonneg _) (fun _ _ ↦ 0)
        (fun _ ν ↦ ν) (fun p hp ↦ by
          simpa using (mem_torusBoxLinks_of_mem_torusBoxPlaquettes hn.le hp).2.2.2)
      simp only [add_zero] at s4
      rw [← hd, ← hYa] at s2 s3 s4
      linarith
    have h600 : 0 ≤ 600 * γ * δ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hγ0) (sq_nonneg δ)
    calc Pc ≤ ∑ p ∈ torusBoxPlaquettes a₀ n,
          (2 * τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p *
            covariantCurlC (Pi.single · 1) V (fun l ↦ (Y l : A)) p) +
          600 * γ * δ ^ 2 *
            (b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) ⬝ᵥ
                b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) +
              b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) ⬝ᵥ
                b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) +
              b.equivFun (Y ⟨p.site, p.dir2⟩) ⬝ᵥ b.equivFun (Y ⟨p.site, p.dir2⟩))) := by
          rw [hPc]
          exact sum_le_sum hpl
      _ = 2 * Cc + 600 * γ * δ ^ 2 * ∑ p ∈ torusBoxPlaquettes a₀ n,
          (b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) ⬝ᵥ
              b.equivFun (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩) +
            b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) ⬝ᵥ
              b.equivFun (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) +
            b.equivFun (Y ⟨p.site, p.dir2⟩) ⬝ᵥ b.equivFun (Y ⟨p.site, p.dir2⟩)) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hCc]
      _ ≤ 2 * Cc + 600 * γ * δ ^ 2 * (3 * d ^ 2 * Ya) := by
          have := mul_le_mul_of_nonneg_left hsum3 h600
          linarith
      _ = _ := by ring
  -- the gauge directions of the potential
  have hR : ∑ l ∈ torusBoxLinks a₀ n, b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ⬝ᵥ
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ≤
      2 * e₀ + 8 * γ * δ ^ 2 * (d * Φ) := by
    have hl (l : LatticeLink (ι → ZMod M) ι) (hl : l ∈ torusBoxLinks a₀ n) :
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ⬝ᵥ
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ≤
        2 * ‖Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)‖ ^ 2 +
          8 * γ * δ ^ 2 * ‖φ (l.site + Pi.single l.dir 1)‖ ^ 2 := by
      have hD := gaugeDirection_apply_eq_sub (Pi.single · (1 : ZMod M)) V ψ l
      have htgt : l.target (Pi.single · (1 : ZMod M)) = l.site + Pi.single l.dir 1 := rfl
      rw [htgt] at hD
      obtain ⟨u', hu'⟩ : ∃ u', u' = selfAdjoint.unitaryConjLinear (V l)
          (ψ (l.site + Pi.single l.dir 1)) - ψ (l.site + Pi.single l.dir 1) := ⟨_, rfl⟩
      have hE : toE (Y l - gaugeDirection (Pi.single · 1) V ψ l) =
          (Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)) + toE u' := by
        rw [hD, hu']
        simp only [map_sub, htoEψ, hZl]
        abel
      have h1 := Multiscale.norm_add_sq_le_two_mul
        (Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)) (toE u')
      rw [← hE, htoE, htoE] at h1
      have h2 := dotProduct_equivFun_unitaryConjLinear_sub_le hb (V l)
        (ψ (l.site + Pi.single l.dir 1))
      rw [← hu', ← hγ, hnbψ] at h2
      have h3 := pow_le_pow_left₀ (norm_nonneg _) (hδ l hl) 2
      have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
        (mul_nonneg (by norm_num) hγ0 : (0 : ℝ) ≤ 4 * γ))
        (sq_nonneg ‖φ (l.site + Pi.single l.dir 1)‖)
      linarith
    have h8 : 0 ≤ 8 * γ * δ ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hγ0) (sq_nonneg δ)
    calc _ ≤ ∑ l ∈ torusBoxLinks a₀ n,
          (2 * ‖Z l - (φ (l.site + Pi.single l.dir 1) - φ l.site)‖ ^ 2 +
            8 * γ * δ ^ 2 * ‖φ (l.site + Pi.single l.dir 1)‖ ^ 2) := sum_le_sum hl
      _ = 2 * e₀ + 8 * γ * δ ^ 2 * ∑ l ∈ torusBoxLinks a₀ n,
          ‖φ (l.site + Pi.single l.dir 1)‖ ^ 2 := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, he₀]
      _ ≤ 2 * e₀ + 8 * γ * δ ^ 2 * (d * Φ) := by
        have ht : ∑ l ∈ torusBoxLinks a₀ n, ‖φ (l.site + Pi.single l.dir 1)‖ ^ 2 ≤ d * Φ := by
          rw [hd, hΦ]
          exact sum_torusBoxLinks_target_le hn.le a₀ (f := fun x ↦ ‖φ x‖ ^ 2)
            fun _ ↦ sq_nonneg _
        have := mul_le_mul_of_nonneg_left ht h8
        linarith
  -- the arithmetic, in the atoms of the sums
  have hΦψ : ∑ x ∈ torusBox a₀ n, b.equivFun (ψ x) ⬝ᵥ b.equivFun (ψ x) = Φ := by
    rw [hΦ]
    exact sum_congr rfl fun x _ ↦ hnbψ x
  rw [hΦψ]
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ l ∈ torusBoxLinks a₀ n,
      ‖φ (l.site + Pi.single l.dir 1) - φ l.site‖ ^ 2 := ⟨_, rfl⟩
  rw [← hS] at hgrad hΦg
  obtain ⟨R, hRdef⟩ : ∃ R, R = ∑ l ∈ torusBoxLinks a₀ n,
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) ⬝ᵥ
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) V ψ l) := ⟨_, rfl⟩
  rw [← hRdef] at hR ⊢
  obtain ⟨X, hX⟩ : ∃ X, X = γ * (δ * n) ^ 2 := ⟨_, rfl⟩
  rw [← hX] at hδn ⊢
  have hX0 : 0 ≤ X := by rw [hX]; exact mul_nonneg hγ0 (sq_nonneg _)
  have hXn : γ * δ ^ 2 * (n : ℝ) ^ 2 = X := by rw [hX]; ring
  exact flat_slice_arith he₀P hcurl hΦg hgrad hR hd1 hγ0 hX0 hXn hδn hYa0 hCc0 he₀0

end Flat


/-! ### The local slice on a cube of cells -/

section Tower

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- **The fine box of a box of cells**: a site is in the box `x_c + [0, n m)^ι` of the corner
`x_c` of the cell `c`, `m = L^{K-t}`, iff its cell is in the box `c + [0, n)^ι` of level `t`. -/
theorem mem_torusBox_towerCorner_iff {t : ℕ} (ht : t ≤ K) (c₀ : ι → ZMod (towerSize L N t))
    (n : ℕ) (x : ι → ZMod (towerSize L N K)) :
    x ∈ torusBox (towerCorner L N K t c₀) (n * L ^ (K - t)) ↔
      towerIndex L N K t x ∈ torusBox c₀ n := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  simp only [mem_torusBox]
  refine forall_congr' fun ν ↦ ?_
  rw [torusLift_sub_towerCorner ht]
  have hm : (0 : ℤ) < (L : ℤ) ^ (K - t) := pow_pos (by exact_mod_cast NeZero.pos L) _
  have hr : (((x ν).val % L ^ (K - t) : ℕ) : ℤ) < (L : ℤ) ^ (K - t) := by
    exact_mod_cast Nat.mod_lt _ (pow_pos (NeZero.pos L) _)
  have hr0 : (0 : ℤ) ≤ (((x ν).val % L ^ (K - t) : ℕ) : ℤ) := Int.natCast_nonneg _
  have hq0 := ZMod.torusLift_nonneg (towerIndex L N K t x - c₀) ν
  have e : (((n * L ^ (K - t) : ℕ) : ℤ)) = (n : ℤ) * (L : ℤ) ^ (K - t) := by push_cast; ring
  rw [e]
  constructor
  · intro h
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_lt.1 hc) hm.le
    linarith
  · intro h
    have h' : ZMod.torusLift (towerIndex L N K t x - c₀) ν ≤ n - 1 := by omega
    have := mul_le_mul_of_nonneg_right h' hm.le
    linarith

omit [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- **A sum over the cells of a box of cells** is the sum over its fine box. -/
theorem sum_torusBox_sum_towerIndex_eq {E : Type*} [AddCommMonoid E] {t : ℕ} (ht : t ≤ K)
    (c₀ : ι → ZMod (towerSize L N t)) (n : ℕ) (f : (ι → ZMod (towerSize L N K)) → E) :
    ∑ B ∈ torusBox c₀ n, ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B), f x =
      ∑ x ∈ torusBox (towerCorner L N K t c₀) (n * L ^ (K - t)), f x := by
  classical
  rw [← sum_fiberwise_of_maps_to (s := torusBox (towerCorner L N K t c₀) (n * L ^ (K - t)))
    (g := towerIndex L N K t) (fun x hx ↦ (mem_torusBox_towerCorner_iff ht c₀ n x).1 hx)]
  refine sum_congr rfl fun B hB ↦ sum_congr ?_ fun _ _ ↦ rfl
  ext x
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro h
    exact ⟨(mem_torusBox_towerCorner_iff ht c₀ n x).2 (h ▸ hB), h⟩
  · exact fun h ↦ h.2

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] [NeZero L]
  [NeZero N] in
/-- The arithmetic of the local slice (`exists_sum_dotProduct_sub_gaugeDirection_le_torusBox`):
from the flat step `R ≤ 9 d p C + 8118 d³ X Y`, `Φ ≤ 513 d² p (Y + 9 p C)`, the coarse Poincaré
inequality `G ≤ 9 D + 4 Z Φ / m^d`, `D ≤ 2 Q + 2 C_Q (p / m^d) R` and the right inverse
`E ≤ 2 R + 2 J₁ k G`, `p = m²`, `k = m^d / p`, `Z ≤ 1`:
`E ≤ (8118 d³ (2 + 36 J₁ C_Q) + 36940 d² J₁ + 36 J₁) (p C + k Q + (X + Z) Y)`. -/
theorem local_slice_arith {p k md Cc Ya Qa R Φ G Dg E X Z d CQ J₁ : ℝ} (hp : 0 < p)
    (hmd : 0 < md) (hk : k = md / p) (hd1 : 1 ≤ d) (hCQ : 0 ≤ CQ) (hJ₁ : 0 ≤ J₁) (hX0 : 0 ≤ X)
    (hZ0 : 0 ≤ Z) (hZ1 : Z ≤ 1) (hYa0 : 0 ≤ Ya) (hCc0 : 0 ≤ Cc) (hQa0 : 0 ≤ Qa)
    (hR : R ≤ d * (9 * p) * Cc + 902 * d ^ 3 * (9 * X) * Ya)
    (hΦ : Φ ≤ 57 * d ^ 2 * (9 * p) * (Ya + 9 * p * Cc))
    (hG : G ≤ 9 * Dg + 4 * Z * (Φ / md)) (hDg : Dg ≤ 2 * Qa + 2 * CQ * (p / md) * R)
    (hE : E ≤ 2 * R + 2 * J₁ * k * G) :
    E ≤ (8118 * d ^ 3 * (2 + 36 * J₁ * CQ) + 36940 * d ^ 2 * J₁ + 36 * J₁) *
      (p * Cc + k * Qa + (X + Z) * Ya) := by
  have hk0 : 0 ≤ k := by rw [hk]; positivity
  have hkp : k * (p / md) = 1 := by rw [hk]; field_simp
  have hkm : k * (Φ / md) = Φ / p := by rw [hk]; field_simp
  have s1 : k * G ≤ 9 * (k * Dg) + 4 * Z * (Φ / p) := by
    calc k * G ≤ k * (9 * Dg + 4 * Z * (Φ / md)) := mul_le_mul_of_nonneg_left hG hk0
      _ = 9 * (k * Dg) + 4 * Z * (k * (Φ / md)) := by ring
      _ = _ := by rw [hkm]
  have s2 : k * Dg ≤ 2 * (k * Qa) + 2 * CQ * R := by
    calc k * Dg ≤ k * (2 * Qa + 2 * CQ * (p / md) * R) := mul_le_mul_of_nonneg_left hDg hk0
      _ = 2 * (k * Qa) + 2 * CQ * (k * (p / md)) * R := by ring
      _ = _ := by rw [hkp]; ring
  have s3 : Φ / p ≤ 513 * d ^ 2 * Ya + 4617 * d ^ 2 * (p * Cc) := by
    rw [div_le_iff₀ hp]
    calc Φ ≤ _ := hΦ
      _ = _ := by ring
  have hJ2 : 0 ≤ 2 * J₁ := by linarith
  have t1 := mul_le_mul_of_nonneg_left s1 hJ2
  have t2 := mul_le_mul_of_nonneg_left s2 (by linarith : (0 : ℝ) ≤ 18 * J₁)
  have t3 := mul_le_mul_of_nonneg_left s3 (mul_nonneg (by linarith) hZ0 : (0 : ℝ) ≤ 8 * J₁ * Z)
  have hc : 0 ≤ 2 + 36 * J₁ * CQ := by positivity
  have t4 := mul_le_mul_of_nonneg_left hR hc
  have hpC : 0 ≤ p * Cc := mul_nonneg hp.le hCc0
  have hZpC : Z * (p * Cc) ≤ p * Cc := by simpa using mul_le_mul_of_nonneg_right hZ1 hpC
  have t5 := mul_le_mul_of_nonneg_left hZpC (by positivity : (0 : ℝ) ≤ 36936 * J₁ * d ^ 2)
  have hE' : E ≤ (2 + 36 * J₁ * CQ) * (d * (9 * p) * Cc + 902 * d ^ 3 * (9 * X) * Ya) +
      36 * J₁ * (k * Qa) + 4104 * J₁ * d ^ 2 * (Z * Ya) + 36936 * J₁ * d ^ 2 * (p * Cc) := by
    have e1 : 2 * J₁ * k * G = 2 * J₁ * (k * G) := by ring
    linarith [t1, t2, t3, t4, t5]
  have hkQ : 0 ≤ k * Qa := mul_nonneg hk0 hQa0
  have hXY : 0 ≤ X * Ya := mul_nonneg hX0 hYa0
  have hZY : 0 ≤ Z * Ya := mul_nonneg hZ0 hYa0
  have hd3 : d ≤ d ^ 3 := by
    have : d ^ 3 - d = d * (d - 1) * (d + 1) := by ring
    have h0 : 0 ≤ d * (d - 1) * (d + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have u1 : 0 ≤ (8118 * d ^ 3 * (2 + 36 * J₁ * CQ) + 36940 * d ^ 2 * J₁ + 36 * J₁ -
      (9 * d * (2 + 36 * J₁ * CQ) + 36936 * J₁ * d ^ 2)) * (p * Cc) := by
    refine mul_nonneg ?_ hpC
    have h1 := mul_le_mul_of_nonneg_right hd3 hc
    have h2 : 0 ≤ d * (2 + 36 * J₁ * CQ) := mul_nonneg (by linarith) hc
    have h3 : 0 ≤ d ^ 2 * J₁ := mul_nonneg (sq_nonneg d) hJ₁
    linarith
  have u2 : 0 ≤ (8118 * d ^ 3 * (2 + 36 * J₁ * CQ) + 36940 * d ^ 2 * J₁) * (k * Qa) :=
    mul_nonneg (by positivity) hkQ
  have u3 : 0 ≤ (36940 * d ^ 2 * J₁ + 36 * J₁) * (X * Ya) := mul_nonneg (by positivity) hXY
  have u4 : 0 ≤ (8118 * d ^ 3 * (2 + 36 * J₁ * CQ) + 32836 * d ^ 2 * J₁ + 36 * J₁) * (Z * Ya) :=
    mul_nonneg (by positivity) hZY
  linarith [hE', u1, u2, u3, u4]

/-- **The local slice on a cube of `3^d` cells**, frame-abstract (reduction of rs21 (5.2) to the
frame bounds `δ, δ', ε`, (L2), the `L²` bound `C_Q` of `Q^B_t` and a right inverse `J` of `Q'_t`;
the instance at `U_s` is
`exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_curvatureBackground`): for a level
`t ≤ K`, `m = L^{K-t}`, the
cube `P` of the cells `c₀ + [0, 3)^ι` (fine box `x_{c₀} + [0, 3m)^ι`) and a gauge `u`,
`V = u · U`, if the links of `V` in the fine box are within `δ` of `1`, the links of level `t` of
`V` in the cube within `δ'`, the average of gauge functions of `V` at the cells of the cube within
`ε` of the flat block mean, `Q^B_t(U) D(U) = D(Ū^t) Q'_t(U)` (L2), `Q^B_t(U)` is
bounded on the cube, `|Q^B_t(U) Y|²_{P̄} ≤ C_Q m^{2-d} |Y|²_P`, and `J` is a right inverse of
`Q'_t(U)` with `|D(U) J v|² ≤ J₁ m^{d-2} |v|²`, then (with `9 γ (δ m)² ≤ 1`, `γ ε² ≤ 1`,
`36 d γ δ'² ≤ 1`, `γ = ‖τ‖ ∑_a ‖b_a‖²`) every field `Y` has a gauge function `ω` with
`Q'_t(U) ω = 0` on the cells of the cube and
`|Y - D(U) ω|²_P ≤ A₁ (m² ∑_{p ⊂ P} τ (C_p(Y)²) + m^{d-2} |Q^B_t(U) Y|²_{P̄} +
γ ((δ m)² + ε²) |Y|²_P)`,
`A₁ = 8118 d³ (2 + 36 J₁ C_Q) + 36940 d² J₁ + 36 J₁`, in the coordinates of a trace-orthonormal
basis `b`. The flat step in the frame
(`exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_flat`) gives `ω₀`; its averages `g` are
controlled by the coarse Poincaré inequality on the cube (`sum_norm_sub_mean_sq_le_torusBox` at
level `t`), their mean by the flat block mean of `Ad(u) ω₀` (zero) and `ε`, their coarse gradient
by (L2) and `C_Q`; `ω = ω₀ - J g`. -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_torusBox {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {t : ℕ} (ht : t ≤ K)
    (hN : 4 ≤ N) (c₀ : ι → ZMod (towerSize L N t)) (u : (ι → ZMod (towerSize L N K)) → unitary A)
    {δ δ' ε CQ J₁ : ℝ} (hCQ : 0 ≤ CQ) (hJ₁ : 0 ≤ J₁)
    (hδ : ∀ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ δ)
    (hδ' : ∀ l ∈ torusBoxLinks c₀ 3, ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u U) t l : unitary A) : A) - 1‖ ≤ δ')
    (hε : ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A), ∀ B ∈ torusBox c₀ 3,
      ‖(towerGaugeAverage F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          u U) t ω B : A) - towerGaugeAverage F 1 t ω B‖ ≤
        ε * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B), ‖(ω x : A)‖))
    (h5 : ∀ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      towerBlockSumAverage F U t (gaugeDirection (Pi.single · 1) U ω) =
        gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) (towerGaugeAverage F U t ω))
    (hQ : ∀ Y : FineField ι A L N K, ∑ l ∈ torusBoxLinks c₀ 3,
        b.equivFun (towerBlockSumAverage F U t Y l) ⬝ᵥ
          b.equivFun (towerBlockSumAverage F U t Y l) ≤
      CQ * (((L : ℝ) ^ (K - t)) ^ 2 / (L : ℝ) ^ (Fintype.card ι * (K - t))) *
        ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
          b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l))
    (J : ((ι → ZMod (towerSize L N t)) → selfAdjoint A) →ₗ[ℝ]
      ((ι → ZMod (towerSize L N K)) → selfAdjoint A))
    (hJ : towerGaugeAverage F U t ∘ₗ J = LinearMap.id)
    (hDJ : ∀ v, ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ⬝ᵥ
        b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ≤
      J₁ * ((L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2) *
        ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z))
    (hδm : 9 * (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (δ * (L : ℝ) ^ (K - t)) ^ 2) ≤ 1)
    (hε1 : ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * ε ^ 2 ≤ 1)
    (hδ'1 : 36 * Fintype.card ι * (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * δ' ^ 2) ≤ 1)
    (Y : FineField ι A L N K) :
    ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      (∀ B ∈ torusBox c₀ 3, towerGaugeAverage F U t ω B = 0) ∧
      ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ≤
        (8118 * (Fintype.card ι : ℝ) ^ 3 * (2 + 36 * J₁ * CQ) +
            36940 * (Fintype.card ι : ℝ) ^ 2 * J₁ + 36 * J₁) *
          (((L : ℝ) ^ (K - t)) ^ 2 * ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t c₀)
              (3 * L ^ (K - t)), τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
                covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) +
            (L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2 *
              ∑ l ∈ torusBoxLinks c₀ 3, b.equivFun (towerBlockSumAverage F U t Y l) ⬝ᵥ
                b.equivFun (towerBlockSumAverage F U t Y l) +
            (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (δ * (L : ℝ) ^ (K - t)) ^ 2 +
              ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * ε ^ 2) *
              ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
                b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)) := by
  classical
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  have : FiniteDimensional ℝ (selfAdjoint A) := Module.Finite.of_basis b
  have hm0 : 0 < L ^ (K - t) := pow_pos (NeZero.pos L) _
  have : NeZero (3 * L ^ (K - t)) := ⟨by positivity⟩
  have hL1 : 1 ≤ L := NeZero.pos L
  have h3m : 3 * L ^ (K - t) < towerSize L N K := by
    rw [towerSize_eq]
    have h1 : L ^ K = L ^ (K - t) * L ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
    have h2 : 1 ≤ L ^ t := Nat.one_le_pow _ _ hL1
    rw [h1]
    have h3 := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (L ^ (K - t))) h2) hN
    rw [mul_one] at h3
    omega
  have h3t : 3 < towerSize L N t := by
    rw [towerSize_eq]
    have h2 : 1 ≤ L ^ t := Nat.one_le_pow _ _ hL1
    have h3 := Nat.mul_le_mul h2 hN
    omega
  -- the constants
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = ‖τ‖ * ∑ a, ‖(b a : A)‖ ^ 2 := ⟨_, rfl⟩
  rw [← hγ] at hδm hε1 hδ'1 ⊢
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = Fintype.card ι := ⟨_, rfl⟩
  rw [← hd] at hδ'1 ⊢
  have hd1 : 1 ≤ d := by rw [hd]; exact_mod_cast Fintype.card_pos
  have hγb : ∀ y : selfAdjoint A, ‖τ‖ * ‖(y : A)‖ ^ 2 ≤
      γ * (b.equivFun y ⬝ᵥ b.equivFun y) := fun y ↦ by
    rw [hγ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b y)
      (norm_nonneg _)
  have hAd (w : unitary A) (y : selfAdjoint A) :
      b.equivFun (selfAdjoint.unitaryConjLinear w y) ⬝ᵥ
        b.equivFun (selfAdjoint.unitaryConjLinear w y) = b.equivFun y ⬝ᵥ b.equivFun y :=
    dotProduct_equivFun_unitaryConjLinear hτ hb w y
  -- the frame
  obtain ⟨V, hV⟩ : ∃ V, V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      u U := ⟨_, rfl⟩
  rw [← hV] at hδ hδ' hε
  obtain ⟨Y', hY'⟩ : ∃ Y' : FineField ι A L N K,
      Y' = fun l ↦ selfAdjoint.unitaryConjLinear (u l.site) (Y l) := ⟨_, rfl⟩
  have hδ3 : ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (δ * ((3 * L ^ (K - t) : ℕ) : ℝ)) ^ 2 ≤ 1 := by
    rw [← hγ]
    have e : γ * (δ * ((3 * L ^ (K - t) : ℕ) : ℝ)) ^ 2 =
        9 * (γ * (δ * (L : ℝ) ^ (K - t)) ^ 2) := by push_cast; ring
    rw [e]
    exact hδm
  obtain ⟨ψ, hψsum, hΦψ, hRψ⟩ := exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_flat hb V
    (towerCorner L N K t c₀) h3m hδ hδ3 Y'
  rw [← hγ, ← hd] at hRψ
  rw [← hd] at hΦψ
  -- the fields in the frame have the same norms and curls
  have hYa : ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      b.equivFun (Y' l) ⬝ᵥ b.equivFun (Y' l) =
      ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
        b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) :=
    sum_congr rfl fun l _ ↦ by rw [hY', hAd]
  have hτAd (w : unitary A) (c : A) :
      τ (unitaryConj w c * unitaryConj w c) = τ (c * c) := by
    have hw : star (w : A) * w = 1 := Unitary.star_mul_self_of_mem w.2
    rw [unitaryConj_apply]
    have e : (w : A) * c * star (w : A) * ((w : A) * c * star (w : A)) =
        (w : A) * (c * c * star (w : A)) := by
      simp only [mul_assoc, ← mul_assoc (star (w : A)) (w : A), hw, one_mul]
    rw [e, hτ, mul_assoc, hw, mul_one]
  have hCc : ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      τ (covariantCurlC (Pi.single · 1) V (fun l ↦ (Y' l : A)) p *
        covariantCurlC (Pi.single · 1) V (fun l ↦ (Y' l : A)) p) =
      ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t c₀) (3 * L ^ (K - t)),
        τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
          covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) := by
    refine sum_congr rfl fun p _ ↦ ?_
    have hfr : (fun l ↦ (Y' l : A)) = frameConjC u (fun l ↦ (Y l : A)) := by
      funext l
      rw [frameConjC_apply, hY', selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]
    rw [hfr, hV, covariantCurlC_gaugeTransform, hτAd]
  rw [hYa, hCc] at hΦψ hRψ
  -- the potential in the physical fibres
  obtain ⟨ω₀, hω₀⟩ : ∃ ω₀ : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      ω₀ = fun x ↦ selfAdjoint.unitaryConjLinear (u x)⁻¹ (ψ x) := ⟨_, rfl⟩
  have hAdω (x : ι → ZMod (towerSize L N K)) :
      selfAdjoint.unitaryConjLinear (u x) (ω₀ x) = ψ x := by
    rw [hω₀]
    exact unitaryConjLinear_unitaryConjLinear_inv (u x) (ψ x)
  have hψω : ψ = fun x ↦ selfAdjoint.unitaryConjLinear (u x) (ω₀ x) := funext fun x ↦ (hAdω x).symm
  have hDV (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      gaugeDirection (Pi.single · 1) V ψ l =
        selfAdjoint.unitaryConjLinear (u l.site) (gaugeDirection (Pi.single · 1) U ω₀ l) := by
    refine Subtype.ext ?_
    rw [selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply, hV]
    exact coe_gaugeDirection_gaugeTransform (Pi.single · 1) u U (fun x ↦ by
      rw [← hAdω x, selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]) l
  have hRl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      b.equivFun (Y' l - gaugeDirection (Pi.single · 1) V ψ l) ⬝ᵥ
        b.equivFun (Y' l - gaugeDirection (Pi.single · 1) V ψ l) =
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) ⬝ᵥ
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) := by
    rw [hDV, hY', ← map_sub, hAd]
  rw [sum_congr rfl fun l _ ↦ hRl l] at hRψ
  -- the atoms
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (L : ℝ) ^ (K - t) := ⟨_, rfl⟩
  obtain ⟨md, hmd⟩ : ∃ md : ℝ, md = (L : ℝ) ^ (Fintype.card ι * (K - t)) := ⟨_, rfl⟩
  have hm0' : 0 < m := by rw [hm]; positivity
  have hmd0 : 0 < md := by rw [hmd]; positivity
  have h3md : (((3 * L ^ (K - t) : ℕ) : ℝ)) ^ Fintype.card ι = 3 ^ Fintype.card ι * md := by
    rw [hmd]; push_cast; rw [mul_pow, ← pow_mul, mul_comm (K - t)]
  obtain ⟨Ya, hYa⟩ : ∃ Ya, Ya = ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := ⟨_, rfl⟩
  obtain ⟨Cc, hCcd⟩ : ∃ Cc, Cc = ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t c₀)
      (3 * L ^ (K - t)), τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
        covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) := ⟨_, rfl⟩
  obtain ⟨Qa, hQad⟩ : ∃ Qa, Qa = ∑ l ∈ torusBoxLinks c₀ 3,
      b.equivFun (towerBlockSumAverage F U t Y l) ⬝ᵥ
        b.equivFun (towerBlockSumAverage F U t Y l) := ⟨_, rfl⟩
  obtain ⟨R, hRd⟩ : ∃ R, R = ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) ⬝ᵥ
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) := ⟨_, rfl⟩
  obtain ⟨Φψ, hΦd⟩ : ∃ Φψ, Φψ = ∑ x ∈ torusBox (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      b.equivFun (ψ x) ⬝ᵥ b.equivFun (ψ x) := ⟨_, rfl⟩
  rw [← hYa, ← hCcd, ← hRd] at hRψ
  rw [← hYa, ← hCcd, ← hΦd] at hΦψ
  rw [← hm, ← hmd, ← hYa, ← hCcd, ← hQad]
  have hYa0 : 0 ≤ Ya := by rw [hYa]; exact sum_nonneg fun l _ ↦ dotProduct_self_nonneg _
  have hQa0 : 0 ≤ Qa := by rw [hQad]; exact sum_nonneg fun l _ ↦ dotProduct_self_nonneg _
  have hCc0 : 0 ≤ Cc := by
    rw [hCcd]
    refine sum_nonneg fun p _ ↦ ?_
    have hc : IsSelfAdjoint (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) := by
      rw [covariantCurlC_coe]
      exact isSelfAdjoint_pathHolonomyDeriv _ _ _ _ _
    rw [show covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p =
      ((⟨_, hc⟩ : selfAdjoint A) : A) from rfl, selfAdjoint.trace_mul_eq_sum_repr_mul hb]
    exact sum_nonneg fun a _ ↦ mul_self_nonneg _
  have hR' : R ≤ d * (9 * m ^ 2) * Cc + 902 * d ^ 3 * (9 * (γ * (δ * m) ^ 2)) * Ya := by
    refine hRψ.trans (le_of_eq ?_)
    rw [hm]
    push_cast
    ring
  have hΦ' : Φψ ≤ 57 * d ^ 2 * (9 * m ^ 2) * (Ya + 9 * m ^ 2 * Cc) := by
    refine hΦψ.trans (le_of_eq ?_)
    rw [hm]
    push_cast
    ring
  -- the averages, in the frame of level `t`
  obtain ⟨g, hg⟩ : ∃ g, g = towerGaugeAverage F U t ω₀ := ⟨_, rfl⟩
  obtain ⟨ub, hub⟩ : ∃ ub, ub = levelGaugeN A L N K u t := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = towerGaugeAverage F V t ψ := ⟨_, rfl⟩
  have hgV (B : ι → ZMod (towerSize L N t)) :
      q B = selfAdjoint.unitaryConjLinear (ub B) (g B) := by
    rw [hq, hV, hψω, hub, hg]
    exact towerGaugeAverage_gaugeTransform F u U ht ω₀ B
  have hVbar : levelFieldN A L N K V t = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) ub (levelFieldN A L N K U t) := by
    rw [hV, hub]
    exact levelFieldN_gaugeTransform u U ht
  have hDbar (ℓ : LatticeLink (ι → ZMod (towerSize L N t)) ι) :
      gaugeDirection (Pi.single · 1) (levelFieldN A L N K V t) q ℓ =
        selfAdjoint.unitaryConjLinear (ub ℓ.site)
          (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) := by
    refine Subtype.ext ?_
    rw [selfAdjoint.coe_unitaryConjLinear_apply, ← unitaryConj_apply, hVbar]
    exact coe_gaugeDirection_gaugeTransform (Pi.single · 1) ub (levelFieldN A L N K U t)
      (fun B ↦ by rw [hgV B, selfAdjoint.coe_unitaryConjLinear_apply, unitaryConj_apply]) ℓ
  obtain ⟨G, hGd⟩ : ∃ G, G = ∑ B ∈ torusBox c₀ 3, b.equivFun (g B) ⬝ᵥ b.equivFun (g B) :=
    ⟨_, rfl⟩
  obtain ⟨Dg, hDgd⟩ : ∃ Dg, Dg = ∑ ℓ ∈ torusBoxLinks c₀ 3,
      b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) ⬝ᵥ
        b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by rw [hGd]; exact sum_nonneg fun l _ ↦ dotProduct_self_nonneg _
  -- coordinates
  obtain ⟨toE, htoE_def⟩ : ∃ toE : selfAdjoint A →ₗ[ℝ] EuclideanSpace ℝ κ,
      toE = (EuclideanSpace.equiv κ ℝ).symm.toLinearEquiv.toLinearMap ∘ₗ
        b.equivFun.toLinearMap := ⟨_, rfl⟩
  have htoE (y : selfAdjoint A) : ‖toE y‖ ^ 2 = b.equivFun y ⬝ᵥ b.equivFun y := by
    rw [htoE_def]
    exact norm_sq_euclideanSpace_equiv_symm _
  -- the coarse Poincaré inequality on the cube
  have hcP := sum_norm_sub_mean_sq_le_torusBox (M := towerSize L N t) (n := 3) h3t.le c₀
    (fun B ↦ toE (q B))
  obtain ⟨Sf, hSf⟩ : ∃ Sf, Sf = ∑ y ∈ torusBox c₀ 3, toE (q y) := ⟨_, rfl⟩
  rw [← hSf] at hcP
  have hc3 : ((torusBox c₀ 3).card : ℝ) = (3 : ℝ) ^ Fintype.card ι := by
    rw [card_torusBox h3t.le]
    push_cast
    ring
  have h30 : (0 : ℝ) < (3 : ℝ) ^ Fintype.card ι := by positivity
  have hG1 : G ≤ 2 * ∑ B ∈ torusBox c₀ 3,
      ‖toE (q B) - (((3 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ • Sf‖ ^ 2 +
      2 * (((3 : ℝ) ^ Fintype.card ι)⁻¹ * ‖Sf‖ ^ 2) := by
    have e1 : G = ∑ B ∈ torusBox c₀ 3, ‖toE (q B)‖ ^ 2 := by
      rw [hGd]
      exact sum_congr rfl fun B _ ↦ by rw [htoE, hgV, hAd]
    rw [e1]
    have h2 : ∀ B ∈ torusBox c₀ 3, ‖toE (q B)‖ ^ 2 ≤
        2 * ‖toE (q B) - (((3 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ • Sf‖ ^ 2 +
          2 * ‖(((3 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ • Sf‖ ^ 2 := fun B _ ↦ by
      simpa only [sub_add_cancel] using Multiscale.norm_add_sq_le_two_mul
        (toE (q B) - (((3 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ • Sf)
        ((((3 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ • Sf)
    refine (sum_le_sum h2).trans (le_of_eq ?_)
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hc3, norm_smul, mul_pow,
      norm_inv, norm_pow, Real.norm_natCast]
    push_cast
    field_simp
  -- the mean: the flat block means of `ψ` sum to zero on the fine box
  have hSf2 : ‖Sf‖ ^ 2 ≤ γ * ε ^ 2 * ((3 : ℝ) ^ Fintype.card ι * md⁻¹) * Φψ := by
    have hsum1 : ∑ B ∈ torusBox c₀ 3, towerGaugeAverage F 1 t ψ B = 0 := by
      simp only [towerGaugeAverage_one_apply hF ht]
      rw [← smul_sum, sum_torusBox_sum_towerIndex_eq ht c₀ 3 ψ, hψsum, smul_zero]
    obtain ⟨w, hw⟩ : ∃ w, w = ∑ B ∈ torusBox c₀ 3, (q B - towerGaugeAverage F 1 t ψ B) :=
      ⟨_, rfl⟩
    have e : Sf = toE w := by
      rw [hSf, hw, sum_sub_distrib, hsum1, sub_zero, map_sum]
    rw [e, htoE]
    have h1 := dotProduct_equivFun_le_norm_sq b hb w
    obtain ⟨S1, hS1⟩ : ∃ S1, S1 = ∑ x ∈ torusBox (towerCorner L N K t c₀) (3 * L ^ (K - t)),
        ‖(ψ x : A)‖ := ⟨_, rfl⟩
    have h2 : ‖(w : A)‖ ≤ ε * (md⁻¹ * S1) := by
      rw [hw, AddSubmonoidClass.coe_finsetSum]
      refine (norm_sum_le _ _).trans ?_
      calc ∑ B ∈ torusBox c₀ 3, ‖((q B - towerGaugeAverage F 1 t ψ B : selfAdjoint A) : A)‖
          ≤ ∑ B ∈ torusBox c₀ 3, ε * (md⁻¹ * ∑ x ∈ univ.filter
              (fun x ↦ towerIndex L N K t x = B), ‖(ψ x : A)‖) :=
            sum_le_sum fun B hB ↦ by
              rw [AddSubgroupClass.coe_sub, hq, hmd]
              exact hε ψ B hB
        _ = _ := by
          rw [← mul_sum, ← mul_sum, sum_torusBox_sum_towerIndex_eq ht c₀ 3
            (fun x ↦ ‖(ψ x : A)‖), hS1]
    have h3 : S1 ^ 2 ≤ ((3 : ℝ) ^ Fintype.card ι * md) *
        ∑ x ∈ torusBox (towerCorner L N K t c₀) (3 * L ^ (K - t)), ‖(ψ x : A)‖ ^ 2 := by
      rw [hS1]
      have h := sq_sum_le_card_mul_sum_sq (s := torusBox (towerCorner L N K t c₀)
        (3 * L ^ (K - t))) (f := fun x ↦ ‖(ψ x : A)‖)
      rw [card_torusBox h3m.le] at h
      refine h.trans_eq ?_
      congr 1
      rw [← h3md]
      push_cast
      ring
    have h4 : ∑ x ∈ torusBox (towerCorner L N K t c₀) (3 * L ^ (K - t)), ‖(ψ x : A)‖ ^ 2 ≤
        (∑ a, ‖(b a : A)‖ ^ 2) * Φψ := by
      rw [hΦd, mul_sum]
      exact sum_le_sum fun x _ ↦ norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (ψ x)
    have h5 : ‖(w : A)‖ ^ 2 ≤ ε ^ 2 * md⁻¹ ^ 2 * S1 ^ 2 := by
      calc ‖(w : A)‖ ^ 2 ≤ (ε * (md⁻¹ * S1)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = _ := by ring
    have hc0 : 0 ≤ ‖τ‖ * (ε ^ 2 * md⁻¹ ^ 2) := by positivity
    have hb0 : 0 ≤ (3 : ℝ) ^ Fintype.card ι * md := by positivity
    calc b.equivFun w ⬝ᵥ b.equivFun w ≤ ‖τ‖ * ‖(w : A)‖ ^ 2 := h1
      _ ≤ ‖τ‖ * (ε ^ 2 * md⁻¹ ^ 2 * S1 ^ 2) := mul_le_mul_of_nonneg_left h5 (norm_nonneg _)
      _ = ‖τ‖ * (ε ^ 2 * md⁻¹ ^ 2) * S1 ^ 2 := by ring
      _ ≤ ‖τ‖ * (ε ^ 2 * md⁻¹ ^ 2) * (((3 : ℝ) ^ Fintype.card ι * md) *
          ((∑ a, ‖(b a : A)‖ ^ 2) * Φψ)) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hb0)) hc0
      _ = _ := by
        rw [hγ]
        field_simp
  -- the coarse gradient of the averages
  have hlink (ℓ : LatticeLink (ι → ZMod (towerSize L N t)) ι) (hℓ : ℓ ∈ torusBoxLinks c₀ 3) :
      ‖toE (q (ℓ.site + Pi.single ℓ.dir 1)) - toE (q ℓ.site)‖ ^ 2 ≤
        2 * (b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ)) +
        8 * γ * δ' ^ 2 * (b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1)) ⬝ᵥ
          b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1))) := by
    have hD := gaugeDirection_apply_eq_sub (Pi.single · (1 : ZMod (towerSize L N t)))
      (levelFieldN A L N K V t) q ℓ
    have htgt : ℓ.target (Pi.single · (1 : ZMod (towerSize L N t))) =
        ℓ.site + Pi.single ℓ.dir 1 := rfl
    rw [htgt] at hD
    obtain ⟨q', hq'⟩ : ∃ q', q' = q (ℓ.site + Pi.single ℓ.dir 1) := ⟨_, rfl⟩
    rw [← hq'] at hD ⊢
    obtain ⟨z, hz⟩ : ∃ z, z = selfAdjoint.unitaryConjLinear (levelFieldN A L N K V t ℓ) q' - q' :=
      ⟨_, rfl⟩
    have e : toE q' - toE (q ℓ.site) =
        -toE (gaugeDirection (Pi.single · 1) (levelFieldN A L N K V t) q ℓ) + -toE z := by
      rw [hD, hz, map_sub, map_sub]
      abel
    rw [e]
    have h1 := Multiscale.norm_add_sq_le_two_mul
      (-toE (gaugeDirection (Pi.single · 1) (levelFieldN A L N K V t) q ℓ)) (-toE z)
    have hDn : b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K V t) q ℓ) ⬝ᵥ
        b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K V t) q ℓ) =
        b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) := by
      rw [hDbar, hAd]
    rw [norm_neg, norm_neg, htoE, htoE, hDn] at h1
    have h2 := dotProduct_equivFun_unitaryConjLinear_sub_le hb (levelFieldN A L N K V t ℓ) q'
    rw [← hz, ← hγ, hq', hgV, hAd] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hδ' ℓ hℓ) 2
    have h4 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3
      (mul_nonneg (by norm_num) hγ0 : (0 : ℝ) ≤ 4 * γ))
      (dotProduct_self_nonneg (b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1))))
    linarith
  have hlinks : ∑ ℓ ∈ torusBoxLinks c₀ 3,
      ‖toE (q (ℓ.site + Pi.single ℓ.dir 1)) - toE (q ℓ.site)‖ ^ 2 ≤
      2 * Dg + 8 * γ * δ' ^ 2 * (d * G) := by
    have ht3 := sum_torusBoxLinks_target_le (M := towerSize L N t) (n := 3) h3t.le c₀
      (f := fun B ↦ b.equivFun (g B) ⬝ᵥ b.equivFun (g B)) fun _ ↦ dotProduct_self_nonneg _
    rw [← hd, ← hGd] at ht3
    have h8 : 0 ≤ 8 * γ * δ' ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hγ0) (sq_nonneg δ')
    calc _ ≤ ∑ ℓ ∈ torusBoxLinks c₀ 3,
          (2 * (b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ)) +
          8 * γ * δ' ^ 2 * (b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1)) ⬝ᵥ
            b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1)))) := sum_le_sum hlink
      _ = 2 * Dg + 8 * γ * δ' ^ 2 * ∑ ℓ ∈ torusBoxLinks c₀ 3,
          b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1)) ⬝ᵥ
            b.equivFun (g (ℓ.site + Pi.single ℓ.dir 1)) := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum, hDgd]
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left ht3 h8
        linarith
  -- the coarse Poincaré inequality and the absorption of the frame error
  have hG : G ≤ 9 * Dg + 4 * (γ * ε ^ 2) * (Φψ / md) := by
    beta_reduce at hcP
    have hcP' : ∑ B ∈ torusBox c₀ 3, ‖toE (q B) - (((3 : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ • Sf‖ ^ 2 ≤
        9 / 8 * (2 * Dg + 8 * γ * δ' ^ 2 * (d * G)) := by
      refine hcP.trans ?_
      have h98 : ((3 : ℕ) : ℝ) ^ 2 / 8 = 9 / 8 := by norm_num
      rw [h98]
      exact mul_le_mul_of_nonneg_left hlinks (by norm_num)
    have hS3 : 2 * (((3 : ℝ) ^ Fintype.card ι)⁻¹ * ‖Sf‖ ^ 2) ≤ 2 * (γ * ε ^ 2) * (Φψ / md) := by
      have := mul_le_mul_of_nonneg_left hSf2 (inv_nonneg.2 h30.le)
      have e : ((3 : ℝ) ^ Fintype.card ι)⁻¹ * (γ * ε ^ 2 * ((3 : ℝ) ^ Fintype.card ι * md⁻¹) * Φψ) =
          γ * ε ^ 2 * (Φψ / md) := by
        field_simp
      rw [e] at this
      linarith
    have habs := mul_le_mul_of_nonneg_right hδ'1 hG0
    linarith
  -- the coarse gradient is the block-sum average of the gauge direction (L2)
  obtain ⟨r, hr⟩ : ∃ r : FineField ι A L N K,
      r = fun l ↦ Y l - gaugeDirection (Pi.single · 1) U ω₀ l := ⟨_, rfl⟩
  have hDg : Dg ≤ 2 * Qa + 2 * CQ * (m ^ 2 / md) * R := by
    have hDr : gaugeDirection (Pi.single · 1) U ω₀ = Y - r := by
      funext l
      rw [hr]
      simp
    have hQr := hQ r
    rw [← hm, ← hmd] at hQr
    have hRr : ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
        b.equivFun (r l) ⬝ᵥ b.equivFun (r l) = R := by
      rw [hRd, hr]
    rw [hRr] at hQr
    have hl (ℓ : LatticeLink (ι → ZMod (towerSize L N t)) ι) :
        b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) (levelFieldN A L N K U t) g ℓ) ≤
        2 * (b.equivFun (towerBlockSumAverage F U t Y ℓ) ⬝ᵥ
          b.equivFun (towerBlockSumAverage F U t Y ℓ)) +
        2 * (b.equivFun (towerBlockSumAverage F U t r ℓ) ⬝ᵥ
          b.equivFun (towerBlockSumAverage F U t r ℓ)) := by
      rw [hg, ← h5 ω₀, hDr, map_sub, Pi.sub_apply, map_sub]
      exact sub_dotProduct_sub_le _ _
    calc Dg ≤ ∑ ℓ ∈ torusBoxLinks c₀ 3,
          (2 * (b.equivFun (towerBlockSumAverage F U t Y ℓ) ⬝ᵥ
            b.equivFun (towerBlockSumAverage F U t Y ℓ)) +
          2 * (b.equivFun (towerBlockSumAverage F U t r ℓ) ⬝ᵥ
            b.equivFun (towerBlockSumAverage F U t r ℓ))) := by
          rw [hDgd]
          exact sum_le_sum fun ℓ _ ↦ hl ℓ
      _ = 2 * Qa + 2 * ∑ ℓ ∈ torusBoxLinks c₀ 3,
          b.equivFun (towerBlockSumAverage F U t r ℓ) ⬝ᵥ
            b.equivFun (towerBlockSumAverage F U t r ℓ) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hQad]
      _ ≤ _ := by linarith
  -- the correction by the right inverse
  obtain ⟨gt, hgt⟩ : ∃ gt : (ι → ZMod (towerSize L N t)) → selfAdjoint A,
      gt = fun B ↦ if B ∈ torusBox c₀ 3 then g B else 0 := ⟨_, rfl⟩
  have hJg := LinearMap.congr_fun hJ gt
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hJg
  refine ⟨ω₀ - J gt, fun B hB ↦ ?_, ?_⟩
  · rw [map_sub, Pi.sub_apply, ← hg, hJg, hgt]
    simp [hB]
  have hgt2 : ∑ z, b.equivFun (gt z) ⬝ᵥ b.equivFun (gt z) = G := by
    rw [hGd, ← sum_ite_mem_univ (torusBox c₀ 3)]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [hgt]
    by_cases hz : z ∈ torusBox c₀ 3
    · simp only [hz, ↓reduceIte]
    · simp only [hz, ↓reduceIte, map_zero, zero_dotProduct]
  obtain ⟨E, hEd⟩ : ∃ E, E = ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (ω₀ - J gt) l) ⬝ᵥ
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (ω₀ - J gt) l) := ⟨_, rfl⟩
  rw [← hEd]
  have hE : E ≤ 2 * R + 2 * J₁ * (md / m ^ 2) * G := by
    have hl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (ω₀ - J gt) l) ⬝ᵥ
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (ω₀ - J gt) l) ≤
        2 * (b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) ⬝ᵥ
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l)) +
        2 * (b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l)) := by
      have e : Y l - gaugeDirection (Pi.single · 1) U (ω₀ - J gt) l =
          (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) +
            gaugeDirection (Pi.single · 1) U (J gt) l := by
        rw [map_sub, Pi.sub_apply]
        abel
      rw [e, map_add]
      exact add_dotProduct_add_le _ _
    have hDJ' := hDJ gt
    rw [← hm, ← hmd, hgt2] at hDJ'
    have hsub : ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
        b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) ≤
        ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ dotProduct_self_nonneg _
    calc E ≤ ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
          (2 * (b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω₀ l)) +
          2 * (b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l))) := by
          rw [hEd]
          exact sum_le_sum fun l _ ↦ hl l
      _ = 2 * R + 2 * ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
          b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) ⬝ᵥ
            b.equivFun (gaugeDirection (Pi.single · 1) U (J gt) l) := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum, hRd]
      _ ≤ _ := by linarith
  exact local_slice_arith (p := m ^ 2) (pow_pos hm0' 2) hmd0 rfl hd1 hCQ hJ₁
    (mul_nonneg hγ0 (sq_nonneg _)) (mul_nonneg hγ0 (sq_nonneg _)) hε1 hYa0 hCc0 hQa0 hR' hΦ' hG
    hDg hE

end Tower

/-! ### The local slice at `U_s` -/

section Curvature

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- `X β² ≤ 1` from `β (1 + S) ≤ 1`, `0 ≤ X ≤ S`, `0 ≤ β`. -/
theorem mul_sq_le_one_of_mul_one_add_le {X S β : ℝ} (hX : 0 ≤ X) (hXS : X ≤ S) (hβ : 0 ≤ β)
    (h : β * (1 + S) ≤ 1) : X * β ^ 2 ≤ 1 := by
  have h1 : X * β ≤ S * β := mul_le_mul_of_nonneg_right hXS hβ
  have h2 : β ≤ 1 := by nlinarith
  have h3 : X * β ≤ 1 := by nlinarith
  have h4 : X * β * β ≤ 1 * 1 := mul_le_mul h3 h2 hβ zero_le_one
  nlinarith

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- The fine box of a cube of `3^d` cells fits in the torus: `3 L^{K-t} < L^K N` for `N ≥ 4`. -/
theorem three_mul_pow_lt_towerSize {N K t : ℕ} (ht : t ≤ K) (hN : 4 ≤ N) :
    3 * L ^ (K - t) < towerSize L N K := by
  have hL1 : 1 ≤ L := NeZero.pos L
  rw [towerSize_eq]
  have h1 : L ^ K = L ^ (K - t) * L ^ t := by rw [← pow_add, Nat.sub_add_cancel ht]
  have h2 : 1 ≤ L ^ t := Nat.one_le_pow _ _ hL1
  have h0 : 0 < L ^ (K - t) := pow_pos hL1 _
  rw [h1]
  have h3 := Nat.mul_le_mul (Nat.mul_le_mul (le_refl (L ^ (K - t))) h2) hN
  rw [mul_one] at h3
  omega

omit [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ] in
/-- The cube of `3^d` cells fits in the torus of level `t`: `3 < L^t N` for `N ≥ 4`. -/
theorem three_lt_towerSize {N t : ℕ} (hN : 4 ≤ N) : 3 < towerSize L N t := by
  rw [towerSize_eq]
  have h2 : 1 ≤ L ^ t := Nat.one_le_pow _ _ (NeZero.pos L)
  have h3 := Nat.mul_le_mul h2 hN
  omega

omit [Nonempty ι] in
/-- **The block-sum averages on a cube of cells, in `L²`** (the cube form of
`exists_sum_norm_sq_towerBlockSumAverageNormalized_le`, in the coordinates of a trace-orthonormal
basis `b`): there are `C_Q ≥ 0` and `ρ > 0` such that for every background `U` whose plaquettes
are within `α₀ L^{-2K}` of `1`, `0 ≤ α₀ ≤ ρ`, every level `t ≤ K`, `m = L^{K-t}`, and every cube
`c₀ + [0, 3)^ι` of cells, `|Q^B_t(U) Y|²` on the coarse links of the cube is at most
`C_Q m^{2-d}` times `|Y|²` on the fine links of its fine box `x_{c₀} + [0, 3m)^ι`;
`C_Q = ‖τ‖ ∑_a ‖b_a‖² (1 + 2 C₁' ρ)² 4 d²`. -/
theorem exists_sum_dotProduct_towerBlockSumAverage_le_torusBox (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ CQ ρ : ℝ, 0 ≤ CQ ∧ 0 < ρ ∧ ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {α₀ : ℝ}, 0 ≤ α₀ → α₀ ≤ ρ →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        α₀ * (((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ {t : ℕ}, t ≤ K → ∀ (c₀ : ι → ZMod (towerSize L N t)) (Y : FineField ι A L N K),
        ∑ l ∈ torusBoxLinks c₀ 3, b.equivFun (towerBlockSumAverage contourFamily U t Y l) ⬝ᵥ
            b.equivFun (towerBlockSumAverage contourFamily U t Y l) ≤
          CQ * (((L : ℝ) ^ (K - t)) ^ 2 / (L : ℝ) ^ (Fintype.card ι * (K - t))) *
            ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
              b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
  classical
  obtain ⟨C, ρ, hC, hρ, H⟩ := exists_sum_norm_sq_towerBlockSumAverageNormalized_le (ι := ι)
    (A := A) hL
  refine ⟨‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * ((1 + 2 * C * ρ) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2)),
    ρ, by positivity, hρ, fun N K _ hN U α₀ hα₀ hαρ hU t ht c₀ Y ↦ ?_⟩
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  have hN4 : 4 ≤ N := by
    by_contra h
    have h1 : L * N ≤ L * 3 := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have h3m := three_mul_pow_lt_towerSize (L := L) ht hN4
  have h3t := three_lt_towerSize (L := L) (t := t) hN4
  have hRS : ∀ c ∈ torusBoxLinks c₀ 3, ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K t l.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      towerIndex L N K t (l.site + Pi.single l.dir 1) ∈
        ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
      l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)) := by
    intro c hc l h1 h2
    have hcs : c.site ∈ torusBox c₀ 3 := mem_torusBox.2 (mem_torusBoxLinks.1 hc).1
    have hct := target_mem_torusBox_of_mem_torusBoxLinks h3t.le hc
    have hin : ∀ z ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _), z ∈ torusBox c₀ 3 := by
      intro z hz
      rcases Finset.mem_insert.1 hz with h | h
      · exact h ▸ hcs
      · rw [Finset.mem_singleton.1 h]
        exact hct
    rw [mem_torusBoxLinks_iff h3m]
    exact ⟨(mem_torusBox_towerCorner_iff ht c₀ 3 _).2 (hin _ h1),
      (mem_torusBox_towerCorner_iff ht c₀ 3 _).2 (hin _ h2)⟩
  have h := H N K hN U hα₀ hαρ hU t ht Y (torusBoxLinks c₀ 3) _ hRS
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (L : ℝ) ^ (K - t) := ⟨_, rfl⟩
  obtain ⟨md, hmd⟩ : ∃ md : ℝ, md = (L : ℝ) ^ (Fintype.card ι * (K - t)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hmd0 : 0 < md := by rw [hmd]; exact pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  rw [← hmd] at h
  rw [← hm, ← hmd]
  have hP (l : LatticeLink (ι → ZMod (towerSize L N t)) ι) :
      ‖(towerBlockSumAverage contourFamily U t Y l : A)‖ ^ 2 =
        m ^ 2 * ‖(towerBlockSumAverageNormalized contourFamily U t Y l : A)‖ ^ 2 := by
    rw [towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply, Pi.smul_apply,
      selfAdjoint.val_smul, norm_smul, ← hm, Real.norm_of_nonneg (inv_nonneg.2 hm0.le), mul_pow,
      ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hm0.ne', one_pow, one_mul]
  have s1 : ∑ l ∈ torusBoxLinks c₀ 3, b.equivFun (towerBlockSumAverage contourFamily U t Y l) ⬝ᵥ
      b.equivFun (towerBlockSumAverage contourFamily U t Y l) ≤
      ‖τ‖ * m ^ 2 * ∑ l ∈ torusBoxLinks c₀ 3,
        ‖(towerBlockSumAverageNormalized contourFamily U t Y l : A)‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun l _ ↦ (dotProduct_equivFun_le_norm_sq b hb _).trans (le_of_eq ?_)
    rw [hP, mul_assoc]
  have s2 : ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)), ‖(Y l : A)‖ ^ 2 ≤
      (∑ a, ‖(b a : A)‖ ^ 2) * ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
        b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l) := by
    rw [mul_sum]
    exact sum_le_sum fun l _ ↦ norm_sq_le_sum_norm_sq_mul_dotProduct_equivFun b (Y l)
  have s3 : (1 + 2 * C * α₀) ^ 2 ≤ (1 + 2 * C * ρ) ^ 2 := by
    have h1 : 2 * C * α₀ ≤ 2 * C * ρ := mul_le_mul_of_nonneg_left hαρ (by positivity)
    have h2 : 0 ≤ 1 + 2 * C * α₀ := by positivity
    exact pow_le_pow_left₀ h2 (by linarith) 2
  have hτ0 : 0 ≤ ‖τ‖ * m ^ 2 := by positivity
  have hY0 : 0 ≤ ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      ‖(Y l : A)‖ ^ 2 := sum_nonneg fun _ _ ↦ by positivity
  have hc0 : 0 ≤ 4 * (Fintype.card ι : ℝ) ^ 2 * md⁻¹ := by positivity
  calc _ ≤ ‖τ‖ * m ^ 2 * ∑ l ∈ torusBoxLinks c₀ 3,
        ‖(towerBlockSumAverageNormalized contourFamily U t Y l : A)‖ ^ 2 := s1
    _ ≤ ‖τ‖ * m ^ 2 * ((1 + 2 * C * α₀) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 * md⁻¹ *
        ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)), ‖(Y l : A)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left h hτ0
    _ ≤ ‖τ‖ * m ^ 2 * ((1 + 2 * C * ρ) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 * md⁻¹ *
        ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)), ‖(Y l : A)‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s3 (mul_nonneg hc0 hY0)) hτ0
    _ ≤ ‖τ‖ * m ^ 2 * ((1 + 2 * C * ρ) ^ 2 * (4 * (Fintype.card ι : ℝ) ^ 2 * md⁻¹ *
        ((∑ a, ‖(b a : A)‖ ^ 2) * ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀)
          (3 * L ^ (K - t)), b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left s2 hc0)
        (by positivity)) hτ0
    _ = _ := by
      field_simp


/-- **The local slice on a cube of `3^d` cells at a small-field background** (rs21 (5.2) at a
general background, `F = contourFamily`): there are `κ₀ > 0`, `A₁ > 0` and `C_ε` depending on `d`,
`L`, `τ`, `b` only such that for the volumes `2 ((2 d + 3) L + 1) ≤ L N` and every `U` whose
plaquettes of every level `j ≤ K` are within `(L²)^{K-j} B` of `1` with `B L^{2K} ≤ κ₀`, at every
level `t ≤ K`, `m = L^{K-t}`, and on every cube `P = c₀ + [0, 3)^ι` of cells (fine box
`x_{c₀} + [0, 3m)^ι`), every field `Y` has a gauge function `ω` with `Q'_t(U) ω = 0` on the cells
of `P` and `|Y - D(U) ω|²_P ≤ A₁ (m² ∑_{p ⊂ P} τ (C_p(Y)²) + m^{d-2} |Q^B_t(U) Y|²_{P̄} +
(C_ε β)² |Y|²_P)`, `β = B m²`, in the coordinates of a trace-orthonormal basis `b`. The frame is
the axial frame of the box of `3^d` cells (`exists_levelFieldN_gaugeTransform_sub_one_le`,
`n = 3`), the kernel per cell `norm_towerGaugeAverage_sub_one_le_of_geometric`, (L2)
(`exists_towerBlockSumAverage_gaugeDirection`, the loops near `1` by
`towerLoopsNear_of_plaquettes`), the cube `L²` bound
`exists_sum_dotProduct_towerBlockSumAverage_le_torusBox` and the right inverse
`exists_rightInverse_towerGaugeAverage_of_levelPlaquette`, in the reduction
`exists_sum_dotProduct_sub_gaugeDirection_le_torusBox`. -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_of_levelPlaquette (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ A₁ > 0, ∃ Cε : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ t ≤ K, ∀ (c₀ : ι → ZMod (towerSize L N t))
        (Y : FineField ι A L N K), ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        (∀ B ∈ torusBox c₀ 3, towerGaugeAverage contourFamily U t ω B = 0) ∧
        ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
              b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ≤
          A₁ * (((L : ℝ) ^ (K - t)) ^ 2 * ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t c₀)
              (3 * L ^ (K - t)), τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
                covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) +
            (L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2 *
              ∑ l ∈ torusBoxLinks c₀ 3, b.equivFun (towerBlockSumAverage contourFamily U t Y l) ⬝ᵥ
                b.equivFun (towerBlockSumAverage contourFamily U t Y l) +
            (Cε * (B * ((L : ℝ) ^ (K - t)) ^ 2)) ^ 2 *
              ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
                b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)) := by
  classical
  obtain ⟨r, hr, H5⟩ := exists_towerBlockSumAverage_gaugeDirection (ι := ι) (A := A) (L := L)
  obtain ⟨m', hm'⟩ : ∃ m' : ℝ, m' = (((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hm'0 : 0 ≤ m' := by rw [hm']; positivity
  obtain ⟨κl, hκl⟩ : ∃ κl : ℝ, κl = r / (m' + 1) / 2 := ⟨_, rfl⟩
  have hκl0 : 0 < κl := by rw [hκl]; positivity
  obtain ⟨CQ, ρ, hCQ, hρ, HQ⟩ :=
    exists_sum_dotProduct_towerBlockSumAverage_le_torusBox (ι := ι) hL hb
  obtain ⟨κ₂, hκ₂, HJ⟩ := exists_rightInverse_towerGaugeAverage_of_levelPlaquette (ι := ι) hL hb
    (isContourChoice_contourFamily (ι := ι))
  -- the constants
  obtain ⟨γ, hγ⟩ : ∃ γ : ℝ, γ = ‖τ‖ * ∑ a, ‖(b a : A)‖ ^ 2 := ⟨_, rfl⟩
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ, C₃ = Fintype.card ι * ((3 : ℕ) : ℝ) +
      Real.pi / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  obtain ⟨dL, hdL⟩ : ∃ dL : ℝ, dL = ((Fintype.card ι * L : ℕ) : ℝ) := ⟨_, rfl⟩
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁ : ℝ, J₁ = 16 * Fintype.card ι * 16 ^ Fintype.card ι *
      (8 + 2 * Fintype.card ι) ^ 2 * ‖τ‖ * ∑ a, ‖(b a : A)‖ ^ 2 := ⟨_, rfl⟩
  have hγ0 : 0 ≤ γ := by rw [hγ]; positivity
  have hC₃0 : 0 ≤ C₃ := by rw [hC₃]; positivity
  have hdL0 : 0 ≤ dL := by rw [hdL]; positivity
  have hJ₁0 : 0 ≤ J₁ := by rw [hJ₁]; positivity
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℝ, X₁ = 81 * (Fintype.card ι : ℝ) ^ 2 * γ := ⟨_, rfl⟩
  obtain ⟨X₂, hX₂⟩ : ∃ X₂ : ℝ, X₂ = γ * (2 * dL * C₃) ^ 2 := ⟨_, rfl⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : ℝ, X₃ = 36 * (Fintype.card ι : ℝ) * γ * C₃ ^ 2 := ⟨_, rfl⟩
  have hX₁0 : 0 ≤ X₁ := by rw [hX₁]; positivity
  have hX₂0 : 0 ≤ X₂ := by rw [hX₂]; positivity
  have hX₃0 : 0 ≤ X₃ := by rw [hX₃]; positivity
  obtain ⟨E, hE⟩ : ∃ E : ℝ, E = γ * (9 * (Fintype.card ι : ℝ) ^ 2 + (2 * dL * C₃) ^ 2) :=
    ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  refine ⟨min (min κl ρ) (min κ₂ (1 / (3 * (1 + (X₁ + X₂ + X₃))))),
    lt_min (lt_min hκl0 hρ) (lt_min hκ₂ (one_div_pos.2 (by linarith))),
    8118 * (Fintype.card ι : ℝ) ^ 3 * (2 + 36 * J₁ * CQ) +
      36940 * (Fintype.card ι : ℝ) ^ 2 * J₁ + 36 * J₁, by positivity, 3 * Real.sqrt E,
    fun N K _ hN U B hB0 hpl hκ t ht c₀ Y ↦ ?_⟩
  have hκl' := hκ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hρ' := hκ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hκ₂' := hκ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hκs := hκ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := by
    refine le_trans ?_ hN
    have : 2 * (Fintype.card ι + 1) * L ≤ (2 * Fintype.card ι + 3) * L :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have hN4 : 4 ≤ N := by
    by_contra h
    have h1 : L * N ≤ L * 3 := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hN5 : 3 + 2 ≤ N := by
    by_contra h
    have h1 : L * N ≤ L * 4 := Nat.mul_le_mul_left _ (by omega)
    have h2 : 1 ≤ Fintype.card ι := Fintype.card_pos
    nlinarith
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  have h3m := three_mul_pow_lt_towerSize (L := L) ht hN4
  have h3t := three_lt_towerSize (L := L) (t := t) hN4
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have hB0' : 0 ≤ 3 * B := by positivity
  -- the plaquettes of the levels are within `B L^{2K}` of `1`
  have hplK : ∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
        B * ((L : ℝ) ^ K) ^ 2 := fun j hj p ↦ by
    refine (hpl j hj p).trans ?_
    have e : ((L : ℝ) ^ 2) ^ (K - j) = ((L : ℝ) ^ (K - j)) ^ 2 := by
      rw [← pow_mul, ← pow_mul, mul_comm]
    rw [e, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) 2) hB0
  have hloops : TowerLoopsNear A L N K r U := by
    refine towerLoopsNear_of_plaquettes U (by positivity) ?_ hplK
    have h1 : B * ((L : ℝ) ^ K) ^ 2 ≤ r / (m' + 1) / 2 := hκl'.trans_eq hκl
    have h2 : r / (m' + 1) / 2 < r / (m' + 1) := half_lt_self (by positivity)
    rw [← hm']
    linarith
  -- the smallness
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = 3 * B * ((L : ℝ) ^ (K - t)) ^ 2 := ⟨_, rfl⟩
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβS : β * (1 + (X₁ + X₂ + X₃)) ≤ 1 := by
    have hmK : ((L : ℝ) ^ (K - t)) ^ 2 ≤ ((L : ℝ) ^ K) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 (Nat.sub_le K t)) 2
    have hpos : (0 : ℝ) < 1 + (X₁ + X₂ + X₃) := by linarith
    have h1 : B * ((L : ℝ) ^ (K - t)) ^ 2 ≤ 1 / (3 * (1 + (X₁ + X₂ + X₃))) :=
      (mul_le_mul_of_nonneg_left hmK hB0).trans hκs
    rw [le_div_iff₀ (by positivity)] at h1
    rw [hβ]
    linarith
  -- the frame, (L2), the cube bound of `Q^B`, the right inverse
  obtain ⟨u, hEu, hlev⟩ := exists_levelFieldN_gaugeTransform_sub_one_le (A := A) hL hN' U hB0 hpl
    ht c₀ (n := 3) (by norm_num) hN5
  obtain ⟨J, hJ, -, hDJ⟩ := HJ N K hN' U B hB0 hpl hκ₂' t ht
  have h5 := fun ω ↦ (H5 N K _ hloops (isContourChoice_contourFamily (ι := ι)) ht ω).1
  have hplaq : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      B * ((L : ℝ) ^ K) ^ 2 * (((L : ℝ) ^ K)⁻¹) ^ 2 := by
    intro p
    have h := hpl K le_rfl p
    rw [levelFieldN_self, Nat.sub_self, pow_zero, one_mul] at h
    refine h.trans (le_of_eq ?_)
    have : ((L : ℝ) ^ K) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
    field_simp
  have hQ := HQ N K hN U (by positivity) hρ' hplaq ht c₀
  -- the hypotheses of the reduction
  have hδ : ∀ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
        U l : unitary A) : A) - 1‖ ≤
        Fintype.card ι * (((3 : ℕ) : ℝ) * (L : ℝ) ^ (K - t)) * (3 * B) := by
    intro l hl
    refine hEu l fun ν ↦ ?_
    have h1 := (mem_torusBoxLinks.1 hl).1 ν
    have e : l.site - (towerCorner L N K t c₀ - 1) = l.site - towerCorner L N K t c₀ + 1 := by
      abel
    have hM : ((3 * L ^ (K - t) : ℕ) : ℤ) < (towerSize L N K : ℤ) := by exact_mod_cast h3m
    rw [e, torusLift_add_one_apply_of_lt _ ν (by omega)]
    push_cast at h1 ⊢
    omega
  have hδ' : ∀ l ∈ torusBoxLinks c₀ 3, ‖((levelFieldN A L N K (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u U) t l :
        unitary A) : A) - 1‖ ≤
      C₃ * (3 * B) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - t) := by
    intro l hl
    have h1 := (mem_torusBoxLinks.1 hl).1
    have h2 := mem_torusBox.1 (target_mem_torusBox_of_mem_torusBoxLinks h3t.le hl)
    refine (hlev t le_rfl ht l (fun ν ↦ by simpa [towerIndex_self] using h1 ν)
      (fun ν ↦ by simpa [towerIndex_self] using h2 ν)).trans (le_of_eq ?_)
    rw [hC₃]
  have hε : ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A), ∀ Bc ∈ torusBox c₀ 3,
      ‖(towerGaugeAverage contourFamily (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) u U) t ω Bc : A) -
          towerGaugeAverage contourFamily 1 t ω Bc‖ ≤
        2 * dL * C₃ * (3 * B) * ((L : ℝ) ^ (K - t)) ^ 2 *
          (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
            ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = Bc), ‖(ω x : A)‖) := by
    intro ω Bc hBc
    rw [hdL]
    refine norm_towerGaugeAverage_sub_one_le_of_geometric hL
      (isContourChoice_contourFamily (ι := ι)) _ ht Bc hC₃0 hB0'
      (fun i hti hiK l hl hl' ↦ (hlev i hti.le hiK l
        (fun ν ↦ by rw [hl]; exact mem_torusBox.1 hBc ν)
        (fun ν ↦ by rw [hl']; exact mem_torusBox.1 hBc ν)).trans (le_of_eq ?_)) ω
    rw [hC₃]
  have hDJ' : ∀ v, ∑ l, b.equivFun (gaugeDirection (Pi.single · 1)
      U (J v) l) ⬝ᵥ b.equivFun (gaugeDirection
        (Pi.single · 1) U (J v) l) ≤
      J₁ * ((L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2) *
        ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z) := fun v ↦
    (hDJ v).trans (le_of_eq (by rw [hJ₁]; ring))
  -- the smallness conditions of the reduction
  have hδm : 9 * (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) * (Fintype.card ι * (((3 : ℕ) : ℝ) *
      (L : ℝ) ^ (K - t)) * (3 * B) * (L : ℝ) ^ (K - t)) ^ 2) ≤ 1 := by
    have h := mul_sq_le_one_of_mul_one_add_le hX₁0 (by linarith) hβ0 hβS
    refine le_of_eq_of_le ?_ h
    rw [hX₁, hβ, hγ]
    push_cast
    ring
  have hε1 : ‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
      (2 * dL * C₃ * (3 * B) * ((L : ℝ) ^ (K - t)) ^ 2) ^ 2 ≤ 1 := by
    have h := mul_sq_le_one_of_mul_one_add_le hX₂0 (by linarith) hβ0 hβS
    refine le_of_eq_of_le ?_ h
    rw [hX₂, hβ, hγ]
    ring
  have hδ'1 : 36 * Fintype.card ι * (‖τ‖ * (∑ a, ‖(b a : A)‖ ^ 2) *
      (C₃ * (3 * B) * (L : ℝ) ^ (K - t) * (L : ℝ) ^ (K - t)) ^ 2) ≤ 1 := by
    have h := mul_sq_le_one_of_mul_one_add_le hX₃0 (by linarith) hβ0 hβS
    refine le_of_eq_of_le ?_ h
    rw [hX₃, hβ, hγ]
    ring
  obtain ⟨ω, hω0, hω⟩ := exists_sum_dotProduct_sub_gaugeDirection_le_torusBox hτ hb
    (isContourChoice_contourFamily (ι := ι)) U ht hN4 c₀ u
    hCQ hJ₁0 hδ hδ' hε h5 hQ J hJ hDJ' hδm hε1 hδ'1 Y
  refine ⟨ω, hω0, hω.trans (le_of_eq ?_)⟩
  have hsq : (3 * Real.sqrt E * (B * ((L : ℝ) ^ (K - t)) ^ 2)) ^ 2 =
      E * (3 * B * ((L : ℝ) ^ (K - t)) ^ 2) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hE0]
    ring
  rw [hsq, hE, hγ]
  push_cast
  ring

/-- **The local slice on a cube of `3^d` cells at `U_s`** (rs21 (5.2) at the constant curvature
backgrounds, `F = contourFamily`): there are `κ₀ > 0`, `A₁ > 0` and `C_ε` depending on `d`, `L`,
`τ`, `b` only such that for the volumes `2 ((2 d + 3) L + 1) ≤ L N`, fluxes quantized along `t₀`
and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, at every level `t ≤ K`, `m = L^{K-t}`, and on every cube
`P = c₀ + [0, 3)^ι` of cells (fine box `x_{c₀} + [0, 3m)^ι`), every field `Y` has a gauge
function `ω` with `Q'_t(U_s) ω = 0` on the cells of `P` and
`|Y - D(U_s) ω|²_P ≤ A₁ (m² ∑_{p ⊂ P} τ (C_p(Y)²) + m^{d-2} |Q^B_t(U_s) Y|²_{P̄} +
(C_ε β)² |Y|²_P)`, `β = |s| Θ ‖t₀‖ m²`, in the coordinates of a trace-orthonormal basis `b`.
The instance `B = |s| Θ ‖t₀‖` of
`exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_of_levelPlaquette`: the plaquettes of the
levels of `U_s` are within `(L²)^{K-j} |s| Θ ‖t₀‖` of `1`
(`norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le`). -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_curvatureBackground (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ A₁ > 0, ∃ Cε : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ t ≤ K,
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ (c₀ : ι → ZMod (towerSize L N t))
        (Y : FineField ι A L N K), ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        (∀ B ∈ torusBox c₀ 3, towerGaugeAverage contourFamily U t ω B = 0) ∧
        ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
              b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ≤
          A₁ * (((L : ℝ) ^ (K - t)) ^ 2 * ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t c₀)
              (3 * L ^ (K - t)), τ (covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p *
                covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) +
            (L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2 *
              ∑ l ∈ torusBoxLinks c₀ 3, b.equivFun (towerBlockSumAverage contourFamily U t Y l) ⬝ᵥ
                b.equivFun (towerBlockSumAverage contourFamily U t Y l) +
            (Cε * (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ (K - t)) ^ 2)) ^ 2 *
              ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)),
                b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)) := by
  obtain ⟨κ₀, hκ₀, A₁, hA₁, Cε, H⟩ :=
    exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_of_levelPlaquette (ι := ι) hL hτ hb
  refine ⟨min (Real.pi / (2 * (loopFluxConst ι L + 1))) κ₀,
    lt_min (div_pos Real.pi_pos (by linarith [loopFluxConst_nonneg (ι := ι) L])) hκ₀, A₁, hA₁, Cε,
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ t ht U hU c₀ Y ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  subst hU
  exact H N K hN _ (|s| * Θ * ‖t₀‖) (by positivity)
    (fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ
      (hκ.trans (min_le_left _ _)) hj p).trans_eq (by ring)) (hκ.trans (min_le_right _ _)) t ht
    c₀ Y

end Curvature

end LatticeGauge
