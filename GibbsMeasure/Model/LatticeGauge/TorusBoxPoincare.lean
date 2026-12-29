/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.BoxPoincareOneForm
public import GibbsMeasure.Model.LatticeGauge.CornerBox
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Model.LatticeGauge.Abelian.LandauFibre

/-!
# The Poincaré inequality for one-forms on a box of the torus

The box `a + [0, n)^ι` of the torus `(ℤ/M)^ι`, `n ≤ M`, is the set of the sites `x` with
`torusLift (x - a) ν < n` for every `ν`; its links are the links `x → x + e_μ` with both ends in it
and its plaquettes those with their four corners in it. It is the image of the discrete box
`ι → Fin n` under `cornerBoxSite a` (injective, `torusLift_cornerBoxSite_sub`), and the inequality
for `1`-forms on the discrete box (`exists_sum_norm_sub_boxGradient_sq_le`) transfers, each
plaquette of the discrete box counted with both orientations (`Abelian.sum_sum_eq_two_mul_sum_lt`):

* `torusBox`, `torusBoxLinks`, `torusBoxPlaquettes`: the sites, links and plaquettes of the box;
  sums over them are sums over the discrete box (`sum_torusBox_eq_sum_cornerBoxSite`,
  `sum_torusBoxLinks_eq`), and the box has `n^d` sites (`card_torusBox`);
* `sum_norm_sub_mean_sq_le_torusBox`: **the Poincaré inequality on the box**, `f` minus its mean
  over the box is at most `n / √8` times its gradient on the links of the box
  (`sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy`);
* `exists_sum_norm_sub_sq_le_torusBox`: **for every one-form `Y` on the torus with values in a
  finite-dimensional real inner product space there is `φ` with
  `∑_{l ⊂ box} ‖Y l - (φ (l.site + e_l) - φ l.site)‖² ≤ n² / 8 ∑_{p ⊂ box} ‖curl Y p‖²`**, each
  plaquette counted once: the distance of `Y` to the gradients on the box is at most `n / √8` times
  its curl, uniformly in `M` and the corner `a` (rs21 §5, the flat local step).

This is the local estimate of the gauge gluing in the multiscale `1`-form coercivity (T. Bałaban,
CMP 99 (1985) 389, proof of Thm 3.3; CMP 96 (1984) 223, Sect. C), stated for the link fields
`LatticeLink X ι → E` and the lattice `curl` (the complex coordinate fields are the case
`E = EuclideanSpace ℂ κ`).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {M n : ℕ} [NeZero M]

omit [Fintype ι] [LinearOrder ι] [NeZero M] in
/-- The lift of the displacement of a site of the box from its corner is its position. -/
theorem torusLift_cornerBoxSite_sub (hn : n ≤ M) (a : ι → ZMod M) (y : ι → Fin n) (ν : ι) :
    ZMod.torusLift (cornerBoxSite a y - a) ν = (y ν : ℕ) := by
  rw [ZMod.torusLift_apply, Pi.sub_apply, cornerBoxSite, add_sub_cancel_left,
    ZMod.val_natCast_of_lt ((y ν).2.trans_le hn)]

/-- **The box `a + [0, n)^ι` of the torus**: the sites `x` with `torusLift (x - a) ν < n` for every
direction `ν`. -/
def torusBox (a : ι → ZMod M) (n : ℕ) : Finset (ι → ZMod M) :=
  univ.filter fun x ↦ ∀ ν, ZMod.torusLift (x - a) ν < n

/-- **The links of the box `a + [0, n)^ι`**: the links `x → x + e_μ` with both ends in it. -/
def torusBoxLinks (a : ι → ZMod M) (n : ℕ) : Finset (LatticeLink (ι → ZMod M) ι) :=
  univ.filter fun l ↦ (∀ ν, ZMod.torusLift (l.site - a) ν < n) ∧
    ZMod.torusLift (l.site - a) l.dir + 1 < n

/-- **The plaquettes of the box `a + [0, n)^ι`**: the plaquettes with their four corners in it. -/
def torusBoxPlaquettes (a : ι → ZMod M) (n : ℕ) : Finset (LatticePlaquette (ι → ZMod M) ι) :=
  univ.filter fun p ↦ (∀ ν, ZMod.torusLift (p.site - a) ν < n) ∧
    ZMod.torusLift (p.site - a) p.dir1 + 1 < n ∧ ZMod.torusLift (p.site - a) p.dir2 + 1 < n

@[simp]
theorem mem_torusBox {a x : ι → ZMod M} :
    x ∈ torusBox a n ↔ ∀ ν, ZMod.torusLift (x - a) ν < n := by
  simp [torusBox]

@[simp]
theorem mem_torusBoxLinks {a : ι → ZMod M} {l : LatticeLink (ι → ZMod M) ι} :
    l ∈ torusBoxLinks a n ↔
      (∀ ν, ZMod.torusLift (l.site - a) ν < n) ∧ ZMod.torusLift (l.site - a) l.dir + 1 < n := by
  simp [torusBoxLinks]

@[simp]
theorem mem_torusBoxPlaquettes {a : ι → ZMod M} {p : LatticePlaquette (ι → ZMod M) ι} :
    p ∈ torusBoxPlaquettes a n ↔ (∀ ν, ZMod.torusLift (p.site - a) ν < n) ∧
      ZMod.torusLift (p.site - a) p.dir1 + 1 < n ∧ ZMod.torusLift (p.site - a) p.dir2 + 1 < n := by
  simp [torusBoxPlaquettes]

/-- **A sum over the box is a sum over the discrete box** `ι → Fin n`, through the injective
`cornerBoxSite a`. -/
theorem sum_torusBox_eq_sum_cornerBoxSite {E : Type*} [AddCommMonoid E] [NeZero n] (hn : n ≤ M)
    (a : ι → ZMod M) (F : (ι → ZMod M) → E) :
    ∑ x ∈ torusBox a n, F x = ∑ y : ι → Fin n, F (cornerBoxSite a y) := by
  set pos : (ι → ZMod M) → ι → Fin n :=
    fun x ν ↦ ⟨((x - a) ν).val % n, Nat.mod_lt _ (NeZero.pos n)⟩ with hpos_def
  have hlt (x : ι → ZMod M) (hx : x ∈ torusBox a n) (ν : ι) : ((x - a) ν).val < n := by
    have h := mem_torusBox.1 hx ν
    rw [ZMod.torusLift_apply] at h
    exact_mod_cast h
  refine sum_nbij' pos (cornerBoxSite a) (fun _ _ ↦ mem_univ _) (fun y _ ↦ ?_) (fun x hx ↦ ?_)
    (fun y _ ↦ ?_) (fun x hx ↦ ?_)
  · rw [mem_torusBox]
    intro ν
    rw [torusLift_cornerBoxSite_sub hn]
    exact_mod_cast (y ν).2
  · funext ν
    simp only [cornerBoxSite, hpos_def]
    rw [Nat.mod_eq_of_lt (hlt x hx ν), ZMod.natCast_zmod_val, Pi.sub_apply]
    abel
  · funext ν
    ext
    have h := torusLift_cornerBoxSite_sub hn a y ν
    rw [ZMod.torusLift_apply] at h
    have h' : ((cornerBoxSite a y - a) ν).val = (y ν : ℕ) := by exact_mod_cast h
    simp only [hpos_def]
    rw [h', Nat.mod_eq_of_lt (y ν).2]
  · congr 1
    funext ν
    simp only [cornerBoxSite, hpos_def]
    rw [Nat.mod_eq_of_lt (hlt x hx ν), ZMod.natCast_zmod_val, Pi.sub_apply]
    abel

/-- **The box has `n^d` sites** for `n ≤ M`. -/
theorem card_torusBox [NeZero n] (hn : n ≤ M) (a : ι → ZMod M) :
    (torusBox a n).card = n ^ Fintype.card ι := by
  have h := sum_torusBox_eq_sum_cornerBoxSite (E := ℕ) hn a (fun _ ↦ 1)
  simpa using h

/-- **A sum over the links of the box** is a sum over the discrete box, direction by direction,
of the links `y → y + e_μ` of the discrete box. -/
theorem sum_torusBoxLinks_eq {E : Type*} [AddCommMonoid E] [NeZero n] (hn : n ≤ M)
    (a : ι → ZMod M) (G : LatticeLink (ι → ZMod M) ι → E) :
    ∑ l ∈ torusBoxLinks a n, G l =
      ∑ μ, ∑ y : ι → Fin n, if (y μ : ℕ) + 1 < n then G ⟨cornerBoxSite a y, μ⟩ else 0 := by
  have e : ∑ l ∈ torusBoxLinks a n, G l = ∑ μ, ∑ x, if (∀ ν, ZMod.torusLift (x - a) ν < n) ∧
      ZMod.torusLift (x - a) μ + 1 < n then G ⟨x, μ⟩ else 0 := by
    rw [torusBoxLinks, sum_filter, ← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type,
      sum_comm]
    rfl
  rw [e]
  refine sum_congr rfl fun μ _ ↦ ?_
  simp only [ite_and]
  rw [← sum_filter, show univ.filter (fun x : ι → ZMod M ↦ ∀ ν, ZMod.torusLift (x - a) ν < n) =
    torusBox a n from rfl, sum_torusBox_eq_sum_cornerBoxSite hn]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [torusLift_cornerBoxSite_sub hn]
  norm_cast

/-- **The Poincaré inequality on a box of the torus**
(`sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy` on the discrete box `ι → Fin n`): for
`n ≤ M`, every corner `a` and every `f` with values in a real inner product space, with `f̄` the
mean of `f` over the `n^d` sites of `B = a + [0, n)^ι`,
`∑_{x ∈ B} ‖f x - f̄‖² ≤ n² / 8 ∑_{l ⊂ B} ‖f (l.site + e_l) - f l.site‖²`. -/
theorem sum_norm_sub_mean_sq_le_torusBox {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NeZero n] (hn : n ≤ M) (a : ι → ZMod M) (f : (ι → ZMod M) → E) :
    ∑ x ∈ torusBox a n, ‖f x - ((n : ℝ) ^ Fintype.card ι)⁻¹ • ∑ y ∈ torusBox a n, f y‖ ^ 2 ≤
      (n : ℝ) ^ 2 / 8 *
        ∑ l ∈ torusBoxLinks a n, ‖f (l.site + Pi.single l.dir 1) - f l.site‖ ^ 2 := by
  classical
  have h := sum_norm_sub_mean_sq_le_div_eight_mul_boxEnergy (fun y : ι → Fin n ↦
    f (cornerBoxSite a y))
  have hc : ((Fintype.card (ι → Fin n) : ℕ) : ℝ) = (n : ℝ) ^ Fintype.card ι := by
    simp
  rw [hc] at h
  rw [sum_torusBox_eq_sum_cornerBoxSite hn, sum_torusBox_eq_sum_cornerBoxSite hn,
    sum_torusBoxLinks_eq hn]
  refine h.trans_eq ?_
  congr 1
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [boxEnergy]
  refine sum_congr rfl fun y _ ↦ ?_
  split_ifs with hy
  · rw [cornerBoxSite_update a y hy]
  · rfl

/-- **The Poincaré inequality for one-forms on a box of the torus** (rs21 §5, the flat local
step; `exists_sum_norm_sub_boxGradient_sq_le` on the discrete box `ι → Fin n`): for `n ≤ M`, every
corner `a` and every one-form `Y` with values in a finite-dimensional real inner product space
there is `φ` with
`∑_{l ⊂ B} ‖Y l - (φ (l.site + e_l) - φ l.site)‖² ≤ n² / 8 ∑_{p ⊂ B} ‖curl Y p‖²`,
`B = a + [0, n)^ι`, the sums over the links and the plaquettes with all their corners in `B`. -/
theorem exists_sum_norm_sub_sq_le_torusBox {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [NeZero n] (hn : n ≤ M) (a : ι → ZMod M)
    (Y : LatticeLink (ι → ZMod M) ι → E) :
    ∃ φ : (ι → ZMod M) → E,
      ∑ l ∈ torusBoxLinks a n, ‖Y l - (φ (l.site + Pi.single l.dir 1) - φ l.site)‖ ^ 2 ≤
        (n : ℝ) ^ 2 / 8 * ∑ p ∈ torusBoxPlaquettes a n, ‖curl (Pi.single · 1) Y p‖ ^ 2 := by
  classical
  set A' : ι → (ι → Fin n) → E := fun μ y ↦ Y ⟨cornerBoxSite a y, μ⟩ with hA'
  obtain ⟨f, hf⟩ := exists_sum_norm_sub_boxGradient_sq_le A'
  set pos : (ι → ZMod M) → ι → Fin n :=
    fun x ν ↦ ⟨((x - a) ν).val % n, Nat.mod_lt _ (NeZero.pos n)⟩ with hpos_def
  have hlt (x : ι → ZMod M) (hx : ∀ ν, ZMod.torusLift (x - a) ν < n) (ν : ι) :
      ((x - a) ν).val < n := by
    have h := hx ν
    rw [ZMod.torusLift_apply] at h
    exact_mod_cast h
  have hpe (y : ι → Fin n) : pos (cornerBoxSite a y) = y := by
    funext ν
    ext
    have h := torusLift_cornerBoxSite_sub hn a y ν
    rw [ZMod.torusLift_apply] at h
    have h' : ((cornerBoxSite a y - a) ν).val = (y ν : ℕ) := by exact_mod_cast h
    simp only [hpos_def]
    rw [h', Nat.mod_eq_of_lt (y ν).2]
  have hep (x : ι → ZMod M) (hx : ∀ ν, ZMod.torusLift (x - a) ν < n) :
      cornerBoxSite a (pos x) = x := by
    funext ν
    simp only [cornerBoxSite, hpos_def]
    rw [Nat.mod_eq_of_lt (hlt x hx ν), ZMod.natCast_zmod_val, Pi.sub_apply]
    abel
  have hposlt (x : ι → ZMod M) (hx : ∀ ν, ZMod.torusLift (x - a) ν < n) (ν : ι) :
      ((pos x ν : ℕ) : ℤ) = ZMod.torusLift (x - a) ν := by
    rw [ZMod.torusLift_apply]
    simp only [hpos_def, Nat.mod_eq_of_lt (hlt x hx ν)]
  refine ⟨fun x ↦ f (pos x), ?_⟩
  have hemb (y : ι → Fin n) (ν : ι) : ZMod.torusLift (cornerBoxSite a y - a) ν < n := by
    rw [torusLift_cornerBoxSite_sub hn]
    exact_mod_cast (y ν).2
  have hpos (x : ι → ZMod M) (hx : ∀ ν, ZMod.torusLift (x - a) ν < n) (μ : ι)
      (hμ : ZMod.torusLift (x - a) μ + 1 < n) : (pos x μ : ℕ) + 1 < n := by
    have := hposlt x hx μ
    omega
  have hemb1 (y : ι → Fin n) (μ : ι) (hy : (y μ : ℕ) + 1 < n) :
      ZMod.torusLift (cornerBoxSite a y - a) μ + 1 < n := by
    rw [torusLift_cornerBoxSite_sub hn]
    exact_mod_cast hy
  -- the links, direction by direction
  have hl (μ : ι) : ∑ y, ‖boxLinkPart A' μ y - boxGradient f μ y‖ ^ 2 =
      ∑ x, if (∀ ν, ZMod.torusLift (x - a) ν < n) ∧ ZMod.torusLift (x - a) μ + 1 < n then
        ‖Y ⟨x, μ⟩ - (f (pos (x + Pi.single μ 1)) - f (pos x))‖ ^ 2 else 0 := by
    rw [← sum_filter, ← sum_filter_of_ne (p := fun y : ι → Fin n ↦ (y μ : ℕ) + 1 < n)
      fun y _ hy ↦ ?_]
    · refine sum_nbij' (cornerBoxSite a) pos (fun y hy ↦ ?_) (fun x hx ↦ ?_)
        (fun y _ ↦ hpe y) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact ⟨hemb y, hemb1 y μ hy⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact hpos x hx.1 μ hx.2
      · simp only [mem_filter, mem_univ, true_and] at hx
        exact hep x hx.1
      · simp only [mem_filter, mem_univ, true_and] at hy
        rw [boxLinkPart, ite_eq_left hy, boxGradient, dite_eq_left hy,
          ← cornerBoxSite_update a y hy, hpe, hpe]
    · by_contra h
      rw [boxLinkPart_of_not h, boxGradient_of_not h, sub_zero, norm_zero] at hy
      exact hy (by norm_num)
  have hlinks : ∑ l ∈ torusBoxLinks a n,
      ‖Y l - (f (pos (l.site + Pi.single l.dir 1)) - f (pos l.site))‖ ^ 2 =
      ∑ μ, ∑ y, ‖boxLinkPart A' μ y - boxGradient f μ y‖ ^ 2 := by
    have e : ∑ l ∈ torusBoxLinks a n,
        ‖Y l - (f (pos (l.site + Pi.single l.dir 1)) - f (pos l.site))‖ ^ 2 =
        ∑ μ, ∑ x, if (∀ ν, ZMod.torusLift (x - a) ν < n) ∧ ZMod.torusLift (x - a) μ + 1 < n then
          ‖Y ⟨x, μ⟩ - (f (pos (x + Pi.single μ 1)) - f (pos x))‖ ^ 2
          else 0 := by
      rw [torusBoxLinks, sum_filter, ← LatticeLink.equivProd.symm.sum_comp,
        Fintype.sum_prod_type, sum_comm]
      rfl
    rw [e]
    exact (sum_congr rfl fun μ _ ↦ hl μ).symm
  -- the plaquettes, pair by pair
  have hq (q : {q : ι × ι // q.1 < q.2}) : ∑ y, ‖boxCurl A' q.1.1 q.1.2 y‖ ^ 2 =
      ∑ x, if (∀ ν, ZMod.torusLift (x - a) ν < n) ∧ ZMod.torusLift (x - a) q.1.1 + 1 < n ∧
        ZMod.torusLift (x - a) q.1.2 + 1 < n then
        ‖curl (Pi.single · 1) Y ⟨x, q.1.1, q.1.2, q.2⟩‖ ^ 2 else 0 := by
    rw [← sum_filter, ← sum_filter_of_ne (p := fun y : ι → Fin n ↦
      (y q.1.1 : ℕ) + 1 < n ∧ (y q.1.2 : ℕ) + 1 < n) fun y _ hy ↦ ?_]
    · refine sum_nbij' (cornerBoxSite a) pos (fun y hy ↦ ?_) (fun x hx ↦ ?_)
        (fun y _ ↦ hpe y) (fun x hx ↦ ?_) (fun y hy ↦ ?_)
      · simp only [mem_filter, mem_univ, true_and] at hy ⊢
        exact ⟨hemb y, hemb1 y _ hy.1, hemb1 y _ hy.2⟩
      · simp only [mem_filter, mem_univ, true_and] at hx ⊢
        exact ⟨hpos x hx.1 _ hx.2.1, hpos x hx.1 _ hx.2.2⟩
      · simp only [mem_filter, mem_univ, true_and] at hx
        exact hep x hx.1
      · simp only [mem_filter, mem_univ, true_and] at hy
        rw [boxCurl, dite_eq_left hy, curl_apply]
        simp only [hA', cornerBoxSite_update]
        congr 2
        abel
    · by_contra h
      rw [boxCurl, dite_eq_right h, norm_zero] at hy
      exact hy (by norm_num)
  have hcurl : boxCurlEnergy univ A' = 2 * ∑ p ∈ torusBoxPlaquettes a n,
      ‖curl (Pi.single · 1) Y p‖ ^ 2 := by
    rw [boxCurlEnergy, Abelian.sum_sum_eq_two_mul_sum_lt
      (fun μ ν ↦ ∑ y, ‖boxCurl A' μ ν y‖ ^ 2)
      (fun μ ν ↦ sum_congr rfl fun y _ ↦ by rw [boxCurl_swap, norm_neg])
      (fun μ ↦ by simp [boxCurl_self])]
    have e : ∑ p ∈ torusBoxPlaquettes a n,
        ‖curl (Pi.single · 1) Y p‖ ^ 2 = ∑ q : {q : ι × ι // q.1 < q.2}, ∑ x,
          if (∀ ν, ZMod.torusLift (x - a) ν < n) ∧ ZMod.torusLift (x - a) q.1.1 + 1 < n ∧
            ZMod.torusLift (x - a) q.1.2 + 1 < n then
            ‖curl (Pi.single · 1) Y ⟨x, q.1.1, q.1.2, q.2⟩‖ ^ 2 else 0 := by
      rw [torusBoxPlaquettes, sum_filter, ← LatticePlaquette.equivProd.symm.sum_comp,
        Fintype.sum_prod_type, sum_comm]
      rfl
    rw [e]
    exact congrArg _ (sum_congr rfl fun q _ ↦ hq q)
  calc _ = ∑ μ, ∑ y, ‖boxLinkPart A' μ y - boxGradient f μ y‖ ^ 2 := hlinks
    _ ≤ (n : ℝ) ^ 2 / 16 * boxCurlEnergy univ A' := hf
    _ = _ := by
        rw [hcurl]
        ring

end LatticeGauge
