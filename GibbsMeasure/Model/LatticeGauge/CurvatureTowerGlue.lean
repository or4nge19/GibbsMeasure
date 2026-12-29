/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CurvatureTowerSlice
public import GibbsMeasure.Model.LatticeGauge.TowerHat

/-!
# The gluing of the local slices (rs21 §6) and the coercivity at `U_s` (rs21 (9.3))

The local slices of rs21 (5.2) live on the cubes `P_c = c - 1 + [0, 3)^ι` of `3^d` cells of a
level `t` of the tower, `m = L^{K-t}`. They are glued with the hats `χ_c` of the cells
(`towerHat`) into one gauge function `λ̃ = ∑_c χ_c λ_c`, whose averages are then corrected by a
right inverse `J` of the average `Q'_t` of gauge functions.

* `Matrix.sum_smul_dotProduct_sum_smul_le_mul`: `|∑ a_i v_i|² ≤ (∑ |a_i|) ∑ |a_i| |v_i|²`;
* `sub_gaugeDirection_sum_towerHat_smul_apply`: the product rule for `D λ̃` (rs21 (6.2));
* `dotProduct_sub_gaugeDirection_sum_towerHat_smul_le`,
  `sum_dotProduct_sub_gaugeDirection_sum_towerHat_smul_le`: `|Y - D λ̃|²` on one link and on all
  links (rs21 (6.3)), by Jensen for the hats and their variation `2 / m` along a bond;
* `sum_sum_dotProduct_sub_le_of_cubes`: the differences `λ_c - λ_B` on the shared cells, by the
  Poincaré inequality on the cells (rs21 (6.4)); the counting is `sum_sum_ite_mem_torusBox_le`;
* `sum_dotProduct_towerGaugeAverage_sum_towerHat_smul_le`: `m^d |Q'_t λ̃|²` by the same
  differences (site locality and the contraction of `Q'_t`);
* `exists_sum_dotProduct_sub_gaugeDirection_le_of_cubes`: **reduction of rs21 (6.5) to the local
  slices**, the Poincaré inequality on the cells and a right inverse: `ω = λ̃ - J Q'_t λ̃` has
  `Q'_t ω = 0` and `|Y - D ω|² ≤ G ∑_c |Y - D λ_c|²_{P_c}`;
* `exists_sum_dotProduct_sub_gaugeDirection_le_curvatureBackground`: **rs21 (6.5) at `U_s`**
  (`F = contourFamily`): every `Y` has `ω` with `Q'_t(U_s) ω = 0` and
  `|Y - D ω|² ≤ C_d (m² ∑_p τ (C_p(Y)²) + m^{d-2} |Q^B_t Y|² + (C_ε β)² |Y|²)`,
  `β = |s| Θ ‖t₀‖ m²`;
* `exists_dist_curvatureBackground`: the same in the coordinates of `levelBasis b K`, the
  hypothesis `hdist` of `exists_forall_le_gaugeFixed_curvatureBackground_of_dist`;
* `exists_forall_le_gaugeFixed_curvatureBackground`: **the block-sum coercivity at `U_s`**
  (rs21 (9.3), the target (T-Us); CMP 99 (1985), 389, (3.26)–(3.30) at `U_s`):
  `∑_i m⁻² x_i² ≤ K' (xᵀ H x + ∑_g (R Xᵀ x)_g² + m^{d-4} ‖Q^B x‖²)`, `m = L^k`, the weight `1` in
  `d = 4`;
* `towerLogNormaliser_eq_curvatureBackground`: the regulated tower identity at `U_s`
  (`towerLogNormaliser_eq_regulated_curvatureBackground`) with weight `w = m^{d-4}` and the
  coercivity discharged.
-/

@[expose] public section

open Finset Matrix

namespace Matrix

variable {ι : Type*} [Fintype ι]

/-- **Cauchy–Schwarz for a signed combination of vectors**:
`|∑ a_i v_i|² ≤ (∑ |a_i|) ∑ |a_i| |v_i|²` (coordinatewise,
`Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul`). -/
lemma sum_smul_dotProduct_sum_smul_le_mul {α : Type*} (s : Finset α) (a : α → ℝ)
    (v : α → ι → ℝ) :
    (∑ i ∈ s, a i • v i) ⬝ᵥ (∑ i ∈ s, a i • v i) ≤
      (∑ i ∈ s, |a i|) * ∑ i ∈ s, |a i| * (v i ⬝ᵥ v i) := by
  have key (c : ι) : (∑ i ∈ s, a i * v i c) * (∑ i ∈ s, a i * v i c) ≤
      (∑ i ∈ s, |a i|) * ∑ i ∈ s, |a i| * (v i c * v i c) := by
    have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s (f := fun i ↦ |a i|)
      (r := fun i ↦ a i * v i c) (g := fun i ↦ |a i| * (v i c * v i c))
      (fun i _ ↦ abs_nonneg _) (fun i _ ↦ mul_nonneg (abs_nonneg _) (mul_self_nonneg _))
      (fun i _ ↦ le_of_eq (by rw [mul_pow, ← sq_abs (a i)]; ring))
    rwa [sq] at h
  calc _ = ∑ c, (∑ i ∈ s, a i * v i c) * (∑ i ∈ s, a i * v i c) := by
        simp [dotProduct, Finset.sum_apply]
    _ ≤ ∑ c, (∑ i ∈ s, |a i|) * ∑ i ∈ s, |a i| * (v i c * v i c) :=
        sum_le_sum fun c _ ↦ key c
    _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [dotProduct, Finset.mul_sum]

end Matrix

namespace LatticeGauge

/-! ### The product rule for the glued gauge function -/

section Product

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [LinearOrder ι] in
/-- **The product rule for the glued gauge function** `λ̃ = ∑_c χ_c λ_c` (rs21 (6.2)): on the link
`l` from `x` to `y = x + e_μ`, for every `z`,
`Y - D λ̃ = ∑_c χ_c(x) (Y - D λ_c) - ∑_c (χ_c(x) - χ_c(y)) Ad(U_l) (λ_c(y) - z)`; the hats sum to
`1` at `x` and at `y`. -/
theorem sub_gaugeDirection_sum_towerHat_smul_apply [DecidableEq ι] {t : ℕ}
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (lam : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (z : selfAdjoint A) :
    Y l - gaugeDirection (Pi.single · 1) U (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) l =
      ∑ c, towerHat L N K t c l.site • (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) -
        ∑ c, (towerHat L N K t c l.site - towerHat L N K t c (l.site + Pi.single l.dir 1)) •
          selfAdjoint.unitaryConjLinear (U l) (lam c (l.site + Pi.single l.dir 1) - z) := by
  simp only [gaugeDirection_apply_eq_sub, LatticeLink.target, map_sum, map_smul, map_sub,
    smul_sub, sub_smul, sum_sub_distrib, ← sum_smul, sum_towerHat, one_smul]
  abel

end Product

/-! ### One link of the glued gauge function -/

section Link

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype κ] [DecidableEq κ] in
/-- **A link with both ends in cells of a box of cells is a link of its fine box.** -/
theorem mem_torusBoxLinks_towerCorner_of_mem {t : ℕ} (ht : t ≤ K) {n : ℕ}
    (hn : n * L ^ (K - t) < towerSize L N K) {c₀ : ι → ZMod (towerSize L N t)}
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hx : towerIndex L N K t l.site ∈ torusBox c₀ n)
    (hy : towerIndex L N K t (l.site + Pi.single l.dir 1) ∈ torusBox c₀ n) :
    l ∈ torusBoxLinks (towerCorner L N K t c₀) (n * L ^ (K - t)) := by
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  exact (mem_torusBoxLinks_iff hn).2 ⟨(mem_torusBox_towerCorner_iff ht c₀ n _).2 hx,
    (mem_torusBox_towerCorner_iff ht c₀ n _).2 hy⟩

omit [Fintype κ] [DecidableEq κ] in
/-- **The site of a link of the fine box of a box of cells lies in a cell of the box.** -/
theorem towerIndex_site_mem_of_mem_torusBoxLinks {t : ℕ} (ht : t ≤ K) {n : ℕ}
    {c₀ : ι → ZMod (towerSize L N t)} {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l ∈ torusBoxLinks (towerCorner L N K t c₀) (n * L ^ (K - t))) :
    towerIndex L N K t l.site ∈ torusBox c₀ n :=
  have : NeZero (towerSize L N K) := ⟨(towerSize_pos (L := L) (N := N) K).ne'⟩
  (mem_torusBox_towerCorner_iff ht c₀ n _).1 (mem_torusBox.2 (mem_torusBoxLinks.1 hl).1)

omit [LinearOrder ι] [Fintype κ] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- **Every site is the end of exactly `d` links**: `∑_l w(l.site + e_l) = d ∑_x w x`. -/
theorem sum_latticeLink_target [DecidableEq ι] {M : ℕ} [NeZero M] (w : (ι → ZMod M) → ℝ) :
    ∑ l : LatticeLink (ι → ZMod M) ι, w (l.site + Pi.single l.dir 1) =
      Fintype.card ι * ∑ x, w x := by
  rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
  calc _ = ∑ μ : ι, ∑ x : ι → ZMod M, w (x + Pi.single μ 1) := rfl
    _ = ∑ _μ : ι, ∑ x, w x := sum_congr rfl fun μ _ ↦
        Equiv.sum_comp (Equiv.addRight (Pi.single μ 1 : ι → ZMod M)) w
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [Fintype ι] [LinearOrder ι] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- `|u - v|² ≤ 2 |u|² + 2 |v|²` in the coordinates of a basis. -/
theorem dotProduct_equivFun_sub_le (b : Module.Basis κ ℝ (selfAdjoint A)) (u v : selfAdjoint A) :
    b.equivFun (u - v) ⬝ᵥ b.equivFun (u - v) ≤
      2 * (b.equivFun u ⬝ᵥ b.equivFun u) + 2 * (b.equivFun v ⬝ᵥ b.equivFun v) := by
  rw [map_sub]
  exact sub_dotProduct_sub_le _ _

omit [Fintype ι] [LinearOrder ι] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- `|u + v|² ≤ 2 |u|² + 2 |v|²` in the coordinates of a basis. -/
theorem dotProduct_equivFun_add_le (b : Module.Basis κ ℝ (selfAdjoint A)) (u v : selfAdjoint A) :
    b.equivFun (u + v) ⬝ᵥ b.equivFun (u + v) ≤
      2 * (b.equivFun u ⬝ᵥ b.equivFun u) + 2 * (b.equivFun v ⬝ᵥ b.equivFun v) := by
  rw [map_add]
  exact add_dotProduct_add_le _ _

/-- **The glued gauge function on one link** (rs21 (6.3), one link): with `λ̃ = ∑_c χ_c λ_c`,
`y = x + e_μ` the end of `l`, `B(y)` its cell of level `t`, `m = L^{K-t}` and
`P_c = c - 1 + [0, 3)^ι` the cube of `c`,
`|Y - D λ̃|²(l) ≤ 2 ∑_{c, l ⊂ P_c} |Y - D λ_c|²(l) +
8 m⁻² ∑_{c, B(y) ∈ P_c} |λ_c(y) - λ_{B(y)}(y)|²`:
Jensen for the hats, the hats move by at most `2 / m` along `l`, conjugation is an isometry, and
the hats of `c` vanish off the fine box of `P_c`. -/
theorem dotProduct_sub_gaugeDirection_sum_towerHat_smul_le {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {t : ℕ} (ht : t ≤ K)
    (hN : 4 ≤ N) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (lam : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    b.equivFun (Y l - gaugeDirection (Pi.single · 1) U
        (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) l) ⬝ᵥ
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) U
        (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) l) ≤
      2 * ∑ c, (if l ∈ torusBoxLinks (towerCorner L N K t (c - 1)) (3 * L ^ (K - t)) then
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) else 0) +
        8 / ((L : ℝ) ^ (K - t)) ^ 2 * ∑ c,
          (if towerIndex L N K t (l.site + Pi.single l.dir 1) ∈ torusBox (c - 1) 3 then
            b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)) ⬝ᵥ
            b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)) else 0) := by
  classical
  have h3 : 3 ≤ towerSize L N t := (three_lt_towerSize (L := L) hN).le
  have h3m : 3 * L ^ (K - t) < towerSize L N K := three_mul_pow_lt_towerSize ht hN
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (L : ℝ) ^ (K - t) := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  rw [sub_gaugeDirection_sum_towerHat_smul_apply U lam Y l
    (lam (towerIndex L N K t (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)), ← hm]
  refine (dotProduct_equivFun_sub_le b _ _).trans
    (add_le_add (mul_le_mul_of_nonneg_left ?_ (by norm_num)) ?_)
  · -- Jensen for the hats at the start of `l`
    rw [map_sum]
    simp only [map_smul]
    refine (sum_smul_dotProduct_sum_smul_le univ (fun c _ ↦ towerHat_nonneg c l.site)
      (sum_towerHat l.site) _).trans (sum_le_sum fun c _ ↦ ?_)
    split_ifs with hc
    · exact mul_le_of_le_one_left (dotProduct_self_nonneg _) (towerHat_le_one c l.site)
    · have h0 : towerHat L N K t c l.site = 0 := by
        by_contra hne
        exact hc (mem_torusBoxLinks_towerCorner_of_mem ht h3m
          (towerHat_ne_zero_mem_torusBox h3 hne)
          (towerHat_ne_zero_mem_torusBox_add_single ht h3 hne l.dir))
      rw [h0, zero_mul]
  · -- the variation of the hats along `l`
    rw [map_sum]
    simp only [map_smul]
    refine (mul_le_mul_of_nonneg_left (sum_smul_dotProduct_sum_smul_le_mul (ι := κ)
      (univ : Finset (ι → ZMod (towerSize L N t))) _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
    simp only [dotProduct_equivFun_unitaryConjLinear hτ hb]
    have hs : ∑ c, |towerHat L N K t c l.site -
        towerHat L N K t c (l.site + Pi.single l.dir 1)| ≤ 2 / m := by
      have := sum_abs_towerHat_add_single_sub_le (N := N) ht l.site l.dir (t := t)
      rw [← hm] at this
      simpa only [abs_sub_comm] using this
    have hsum : ∑ c, |towerHat L N K t c l.site -
        towerHat L N K t c (l.site + Pi.single l.dir 1)| *
          (b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)) ⬝ᵥ
            b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1))) ≤
        2 / m * ∑ c, (if towerIndex L N K t (l.site + Pi.single l.dir 1) ∈ torusBox (c - 1) 3 then
            b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)) ⬝ᵥ
            b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)) else 0) := by
      rw [mul_sum]
      refine sum_le_sum fun c _ ↦ ?_
      split_ifs with hc
      · exact mul_le_mul_of_nonneg_right ((single_le_sum (fun c _ ↦ abs_nonneg _)
          (mem_univ c)).trans hs) (dotProduct_self_nonneg _)
      · have h0 : towerHat L N K t c l.site -
            towerHat L N K t c (l.site + Pi.single l.dir 1) = 0 := by
          by_contra hne
          apply hc
          by_cases hcx : towerHat L N K t c l.site = 0
          · have hcy : towerHat L N K t c (l.site + Pi.single l.dir 1) ≠ 0 := fun h ↦
              hne (by rw [hcx, h, sub_zero])
            exact towerHat_ne_zero_mem_torusBox h3 hcy
          · exact towerHat_ne_zero_mem_torusBox_add_single ht h3 hcx l.dir
        rw [h0, abs_zero, zero_mul, mul_zero]
    have hS0 : 0 ≤ ∑ c, |towerHat L N K t c l.site -
        towerHat L N K t c (l.site + Pi.single l.dir 1)| := sum_nonneg fun _ _ ↦ abs_nonneg _
    have hT0 : 0 ≤ ∑ c, |towerHat L N K t c l.site -
        towerHat L N K t c (l.site + Pi.single l.dir 1)| *
          (b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1)) ⬝ᵥ
            b.equivFun (lam c (l.site + Pi.single l.dir 1) - lam (towerIndex L N K t
              (l.site + Pi.single l.dir 1)) (l.site + Pi.single l.dir 1))) :=
      sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (dotProduct_self_nonneg _)
    have := mul_le_mul hs hsum hT0 (by positivity)
    have e8 : 2 * (2 / m * (2 / m)) = 8 / m ^ 2 := by field_simp; ring
    calc _ ≤ 2 * (2 / m * (2 / m * _)) := mul_le_mul_of_nonneg_left this (by norm_num)
      _ = _ := by rw [← mul_assoc (2 / m), ← mul_assoc, e8]

end Link

/-! ### The glued gauge function on all links -/

section Sums

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L N K : ℕ} [NeZero L] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] [NeZero L]
  [NeZero N] in
/-- `∑_y ∑_x [y ∈ s x] f x y = ∑_x ∑_{y ∈ s x} f x y`. -/
theorem sum_sum_ite_mem_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (s : α → Finset β) (f : α → β → ℝ) :
    ∑ y, ∑ x, (if y ∈ s x then f x y else 0) = ∑ x, ∑ y ∈ s x, f x y :=
  sum_comm.trans (sum_congr rfl fun _ _ ↦ sum_ite_mem_univ _ _)

omit [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- **A sum over the sites, fibred over their cells.** -/
theorem sum_towerIndex_eq_sum_filter {t : ℕ}
    (f : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → ℝ) :
    ∑ x, f (towerIndex L N K t x) x =
      ∑ B, ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B), f B x := by
  classical
  rw [← sum_fiberwise univ (towerIndex L N K t) (fun x ↦ f (towerIndex L N K t x) x)]
  exact sum_congr rfl fun B _ ↦ sum_congr rfl fun x hx ↦ by rw [(mem_filter.1 hx).2]

omit [CStarAlgebra A] [Fintype κ] [DecidableEq κ] in
/-- **The links inside the cells of a cube lie in its fine box**: for `f ≥ 0`,
`∑_{B ∈ P} ∑_{l ⊂ B} f l ≤ ∑_{l ⊂ P} f l`, `P` a box of `3^d` cells and `l ⊂ B` the links with
both ends in the cell `B`. -/
theorem sum_torusBox_sum_internal_le {t : ℕ} (ht : t ≤ K) (hN : 4 ≤ N)
    (c₀ : ι → ZMod (towerSize L N t)) {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ}
    (hf : ∀ l, 0 ≤ f l) :
    ∑ B ∈ torusBox c₀ 3, ∑ μ, ∑ x,
        (if towerIndex L N K t x = B ∧ towerIndex L N K t (x + Pi.single μ 1) = B then
          f ⟨x, μ⟩ else 0) ≤
      ∑ l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)), f l := by
  have h3m : 3 * L ^ (K - t) < towerSize L N K := three_mul_pow_lt_towerSize ht hN
  calc _ = ∑ μ, ∑ x, ∑ B ∈ torusBox c₀ 3,
        (if towerIndex L N K t x = B ∧ towerIndex L N K t (x + Pi.single μ 1) = B then
          f ⟨x, μ⟩ else 0) := sum_comm.trans (sum_congr rfl fun μ _ ↦ sum_comm)
    _ ≤ ∑ μ, ∑ x, (if (⟨x, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
          torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)) then f ⟨x, μ⟩ else 0) := by
        refine sum_le_sum fun μ _ ↦ sum_le_sum fun x _ ↦ ?_
        by_cases h : towerIndex L N K t x ∈ torusBox c₀ 3 ∧
          towerIndex L N K t (x + Pi.single μ 1) = towerIndex L N K t x
        · have hs : ∑ B ∈ torusBox c₀ 3, (if towerIndex L N K t x = B ∧
                towerIndex L N K t (x + Pi.single μ 1) = B then f ⟨x, μ⟩ else 0) = f ⟨x, μ⟩ := by
            rw [sum_eq_single_of_mem (towerIndex L N K t x) h.1 fun B _ hB ↦
              ite_eq_right_iff.2 fun h' ↦ absurd h'.1.symm hB]
            exact ite_eq_left_iff.2 fun h' ↦ absurd ⟨rfl, h.2⟩ h'
          have hl := mem_torusBoxLinks_towerCorner_of_mem (l := ⟨x, μ⟩) ht h3m h.1 (h.2 ▸ h.1)
          rw [hs, ite_eq_left_iff.2 fun h' ↦ absurd hl h']
        · have hs : ∑ B ∈ torusBox c₀ 3, (if towerIndex L N K t x = B ∧
                towerIndex L N K t (x + Pi.single μ 1) = B then f ⟨x, μ⟩ else 0) = 0 :=
            sum_eq_zero fun B hB ↦ ite_eq_right_iff.2 fun h' ↦
              absurd ⟨h'.1 ▸ hB, h'.2.trans h'.1.symm⟩ h
          rw [hs]
          split_ifs
          · exact hf _
          · exact le_rfl
    _ = ∑ l, (if l ∈ torusBoxLinks (towerCorner L N K t c₀) (3 * L ^ (K - t)) then f l
          else 0) := by
        symm
        rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, sum_comm]
        rfl
    _ = _ := sum_ite_mem_univ _ _

/-- **The glued gauge function on all links** (rs21 (6.3)): with `λ̃ = ∑_c χ_c λ_c`,
`|Y - D λ̃|² ≤ 2 ∑_c |Y - D λ_c|²_{P_c} + 8 d m⁻² ∑_x ∑_{c, B(x) ∈ P_c} |λ_c(x) - λ_{B(x)}(x)|²`
(`dotProduct_sub_gaugeDirection_sum_towerHat_smul_le`; every site ends `d` links). -/
theorem sum_dotProduct_sub_gaugeDirection_sum_towerHat_smul_le {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {t : ℕ} (ht : t ≤ K)
    (hN : 4 ≤ N) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (lam : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ∑ l, b.equivFun (Y l - gaugeDirection (Pi.single · 1) U
        (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) l) ⬝ᵥ
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) U
        (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) l) ≤
      2 * ∑ c, ∑ l ∈ torusBoxLinks (towerCorner L N K t (c - 1)) (3 * L ^ (K - t)),
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) +
        8 * Fintype.card ι / ((L : ℝ) ^ (K - t)) ^ 2 * ∑ x, ∑ c,
          (if towerIndex L N K t x ∈ torusBox (c - 1) 3 then
            b.equivFun (lam c x - lam (towerIndex L N K t x) x) ⬝ᵥ
              b.equivFun (lam c x - lam (towerIndex L N K t x) x) else 0) := by
  classical
  refine (sum_le_sum fun l _ ↦
    dotProduct_sub_gaugeDirection_sum_towerHat_smul_le hτ hb ht hN U lam Y l).trans_eq ?_
  have h2 := sum_latticeLink_target (M := towerSize L N K) (fun x ↦ ∑ c,
    (if towerIndex L N K t x ∈ torusBox (c - 1) 3 then
      b.equivFun (lam c x - lam (towerIndex L N K t x) x) ⬝ᵥ
        b.equivFun (lam c x - lam (towerIndex L N K t x) x) else 0))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, h2, sum_sum_ite_mem_eq]
  ring

omit [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] [NeZero L] [NeZero N] in
/-- **The counting of the gluing** (rs21 (6.4)): every cell lies in `3^d` cubes. If
`D(B, c) ≤ P m² (2 I(B, B) + 2 I(B, c))` for the cells `B` of the cube of `c`, `I ≥ 0` and
`∑_{B ∈ P_c} I(B, c) ≤ E(c)`, then `∑_B ∑_{c, B ∈ P_c} D(B, c) ≤ 2 P m² (1 + 3^d) ∑_c E(c)`. -/
theorem sum_sum_ite_mem_torusBox_le [LinearOrder ι] {M : ℕ} [NeZero M] (h3 : 3 ≤ M) {P m : ℝ}
    (hPm : 0 ≤ P * m ^ 2) {D I : (ι → ZMod M) → (ι → ZMod M) → ℝ} {E : (ι → ZMod M) → ℝ}
    (hI0 : ∀ B c, 0 ≤ I B c)
    (hD : ∀ B c, B ∈ torusBox (c - 1) 3 → D B c ≤ P * m ^ 2 * (2 * I B B + 2 * I B c))
    (hIE : ∀ c, ∑ B ∈ torusBox (c - 1) 3, I B c ≤ E c) :
    ∑ B, ∑ c, (if B ∈ torusBox (c - 1) 3 then D B c else 0) ≤
      2 * P * m ^ 2 * (1 + 3 ^ Fintype.card ι) * ∑ c, E c := by
  classical
  have hself (B : ι → ZMod M) : B ∈ torusBox (B - 1) 3 :=
    mem_torusBox_sub_one_of h3 fun ν ↦ Or.inl (sub_self _)
  have h1 : ∑ B, ∑ c, (if B ∈ torusBox (c - 1) 3 then D B c else 0) ≤
      ∑ B, ∑ c, (P * m ^ 2 * 2 * (if B ∈ torusBox (c - 1) 3 then I B B else 0) +
        P * m ^ 2 * 2 * (if B ∈ torusBox (c - 1) 3 then I B c else 0)) :=
    sum_le_sum fun B _ ↦ sum_le_sum fun c _ ↦ by
      split_ifs with h
      · linarith [hD B c h]
      · simp
  have hT1 : ∑ B, ∑ c, (if B ∈ torusBox (c - 1) 3 then I B B else 0) ≤
      3 ^ Fintype.card ι * ∑ c, E c := by
    rw [mul_sum]
    refine sum_le_sum fun B _ ↦ ?_
    rw [← sum_filter, sum_const, card_filter_mem_torusBox_sub_one h3, nsmul_eq_mul]
    push_cast
    exact mul_le_mul_of_nonneg_left ((single_le_sum (fun B' _ ↦ hI0 B' B) (hself B)).trans
      (hIE B)) (by positivity)
  have hT2 : ∑ B, ∑ c, (if B ∈ torusBox (c - 1) 3 then I B c else 0) ≤ ∑ c, E c := by
    rw [sum_sum_ite_mem_eq (fun c ↦ torusBox (c - 1) 3) (fun c B ↦ I B c)]
    exact sum_le_sum fun c _ ↦ hIE c
  refine h1.trans ?_
  simp only [sum_add_distrib, ← mul_sum]
  have h2 : (0 : ℝ) ≤ P * m ^ 2 * 2 := by linarith
  have := add_le_add (mul_le_mul_of_nonneg_left hT1 h2) (mul_le_mul_of_nonneg_left hT2 h2)
  linarith

omit [DecidableEq κ] in
/-- **The differences of the local gauge functions on the shared cells** (rs21 (6.4)): if every
`λ_c` has `Q'_t(U) λ_c = 0` on the cells of its cube `P_c = c - 1 + [0, 3)^ι` and the Poincaré
inequality `∑_B |ω|² ≤ P m² ∑_{l ⊂ B} |D ω|²` holds on every cell `B` where `Q'_t(U) ω (B) = 0`,
then `∑_x ∑_{c, B(x) ∈ P_c} |λ_c(x) - λ_{B(x)}(x)|² ≤ 2 P m² (1 + 3^d) ∑_c |Y - D λ_c|²_{P_c}`:
`D (λ_c - λ_B) = (Y - D λ_B) - (Y - D λ_c)`, every cell lies in `3^d` cubes, and the links inside
the cells of `P_c` are links of its fine box. -/
theorem sum_sum_dotProduct_sub_le_of_cubes {b : Module.Basis κ ℝ (selfAdjoint A)}
    {F : (ι → ℤ) → Finset (List (ι × Bool))} {t : ℕ} (ht : t ≤ K) (hN : 4 ≤ N)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {P : ℝ} (hP0 : 0 ≤ P)
    (hP : ∀ (B : ι → ZMod (towerSize L N t)) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A),
      towerGaugeAverage F U t ω B = 0 →
      ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B),
          b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) ≤
        P * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
          (if towerIndex L N K t x = B ∧ towerIndex L N K t (x + Pi.single μ 1) = B then
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
              b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0))
    (lam : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (hq : ∀ c, ∀ B ∈ torusBox (c - 1) 3, towerGaugeAverage F U t (lam c) B = 0)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ∑ x, ∑ c, (if towerIndex L N K t x ∈ torusBox (c - 1) 3 then
          b.equivFun (lam c x - lam (towerIndex L N K t x) x) ⬝ᵥ
            b.equivFun (lam c x - lam (towerIndex L N K t x) x) else 0) ≤
      2 * P * ((L : ℝ) ^ (K - t)) ^ 2 * (1 + 3 ^ Fintype.card ι) *
        ∑ c, ∑ l ∈ torusBoxLinks (towerCorner L N K t (c - 1)) (3 * L ^ (K - t)),
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) := by
  classical
  have h3 : 3 ≤ towerSize L N t := (three_lt_towerSize (L := L) hN).le
  have : NeZero (towerSize L N t) := ⟨by omega⟩
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (L : ℝ) ^ (K - t) := ⟨_, rfl⟩
  rw [← hm] at hP ⊢
  have hPm : 0 ≤ P * m ^ 2 := mul_nonneg hP0 (sq_nonneg m)
  have hself (B : ι → ZMod (towerSize L N t)) : B ∈ torusBox (B - 1) 3 :=
    mem_torusBox_sub_one_of h3 fun ν ↦ Or.inl (sub_self _)
  have hW (B : ι → ZMod (towerSize L N t)) :
      ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B), ∑ c,
          (if B ∈ torusBox (c - 1) 3 then
            b.equivFun (lam c x - lam B x) ⬝ᵥ b.equivFun (lam c x - lam B x) else 0) =
        ∑ c, (if B ∈ torusBox (c - 1) 3 then
          ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B),
            b.equivFun (lam c x - lam B x) ⬝ᵥ b.equivFun (lam c x - lam B x) else 0) := by
    rw [sum_comm]
    refine sum_congr rfl fun c _ ↦ ?_
    split_ifs
    · rfl
    · exact sum_const_zero
  rw [sum_towerIndex_eq_sum_filter (fun B x ↦ ∑ c, (if B ∈ torusBox (c - 1) 3 then
    b.equivFun (lam c x - lam B x) ⬝ᵥ b.equivFun (lam c x - lam B x) else 0)),
    sum_congr rfl fun B _ ↦ hW B]
  refine sum_sum_ite_mem_torusBox_le h3 hPm
    (I := fun B c ↦ ∑ μ, ∑ x,
      (if towerIndex L N K t x = B ∧ towerIndex L N K t (x + Pi.single μ 1) = B then
        b.equivFun (Y ⟨x, μ⟩ - gaugeDirection (Pi.single · 1) U (lam c) ⟨x, μ⟩) ⬝ᵥ
          b.equivFun (Y ⟨x, μ⟩ - gaugeDirection (Pi.single · 1) U (lam c) ⟨x, μ⟩) else 0))
    (fun B c ↦ sum_nonneg fun μ _ ↦ sum_nonneg fun x _ ↦ by
      split_ifs
      · exact dotProduct_self_nonneg _
      · exact le_rfl) (fun B c hBc ↦ ?_)
    (fun c ↦ sum_torusBox_sum_internal_le ht hN (c - 1)
      (f := fun l ↦ b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) ⬝ᵥ
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l))
      fun _ ↦ dotProduct_self_nonneg _)
  have hq0 : towerGaugeAverage F U t (lam c - lam B) B = 0 := by
    rw [map_sub, Pi.sub_apply, hq c B hBc, hq B B (hself B), sub_self]
  refine (hP B (lam c - lam B) hq0).trans (mul_le_mul_of_nonneg_left ?_ hPm)
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun μ _ ↦ ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ ↦ ?_
  split_ifs
  · rw [map_sub (gaugeDirection (Pi.single · 1) U) (lam c) (lam B), Pi.sub_apply,
      show gaugeDirection (Pi.single · 1) U (lam c) ⟨x, μ⟩ -
          gaugeDirection (Pi.single · 1) U (lam B) ⟨x, μ⟩ =
        (Y ⟨x, μ⟩ - gaugeDirection (Pi.single · 1) U (lam B) ⟨x, μ⟩) -
          (Y ⟨x, μ⟩ - gaugeDirection (Pi.single · 1) U (lam c) ⟨x, μ⟩) by abel]
    exact dotProduct_equivFun_sub_le b _ _
  · simp

/-- **The averages of the glued gauge function** (rs21 (6.5)): if `Q'_t(U) λ_B (B) = 0` for every
cell `B`, then `m^d ∑_B |Q'_t(U) λ̃ (B)|² ≤ ∑_x ∑_{c, B(x) ∈ P_c} |λ_c(x) - λ_{B(x)}(x)|²`,
`λ̃ = ∑_c χ_c λ_c`: site locality (`towerGaugeAverage_apply_eq_zero_of_cell`) gives
`Q'_t λ̃ (B) = Q'_t (1_B (λ̃ - λ_B)) (B)`, the average contracts
(`sum_dotProduct_equivFun_towerGaugeAverage_le`), and Jensen for the hats bounds
`|λ̃ - λ_B|²` on `B`. -/
theorem sum_dotProduct_towerGaugeAverage_sum_towerHat_smul_le {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {t : ℕ} (ht : t ≤ K)
    (hN : 4 ≤ N) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (lam : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (hq : ∀ B, towerGaugeAverage F U t (lam B) B = 0) :
    ((L : ℝ) ^ Fintype.card ι) ^ (K - t) * ∑ B, b.equivFun (towerGaugeAverage F U t
        (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) B) ⬝ᵥ b.equivFun (towerGaugeAverage F U t
          (fun x ↦ ∑ c, towerHat L N K t c x • lam c x) B) ≤
      ∑ x, ∑ c, (if towerIndex L N K t x ∈ torusBox (c - 1) 3 then
          b.equivFun (lam c x - lam (towerIndex L N K t x) x) ⬝ᵥ
            b.equivFun (lam c x - lam (towerIndex L N K t x) x) else 0) := by
  classical
  have h3 : 3 ≤ towerSize L N t := (three_lt_towerSize (L := L) hN).le
  obtain ⟨lt, hlt⟩ : ∃ lt : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      lt = fun x ↦ ∑ c, towerHat L N K t c x • lam c x := ⟨_, rfl⟩
  rw [← hlt]
  obtain ⟨md, hmd⟩ : ∃ md : ℝ, md = ((L : ℝ) ^ Fintype.card ι) ^ (K - t) := ⟨_, rfl⟩
  rw [← hmd]
  have hmd0 : 0 ≤ md := by rw [hmd]; positivity
  rw [sum_towerIndex_eq_sum_filter (fun B x ↦ ∑ c, (if B ∈ torusBox (c - 1) 3 then
    b.equivFun (lam c x - lam B x) ⬝ᵥ b.equivFun (lam c x - lam B x) else 0)), mul_sum]
  refine sum_le_sum fun B _ ↦ ?_
  -- the difference `λ̃ - λ_B` cut off to the cell `B`
  obtain ⟨ω, hω⟩ : ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      ω = fun x ↦ if towerIndex L N K t x = B then lt x - lam B x else 0 := ⟨_, rfl⟩
  have hloc : towerGaugeAverage F U t lt B = towerGaugeAverage F U t ω B := by
    have h0 := towerGaugeAverage_apply_eq_zero_of_cell hF U ht B (ω := lt - lam B - ω)
      (fun x hx ↦ by simp [hω, hx])
    rw [map_sub, map_sub, Pi.sub_apply, Pi.sub_apply, hq B, sub_zero, sub_eq_zero] at h0
    exact h0
  rw [hloc]
  have hc := sum_dotProduct_equivFun_towerGaugeAverage_le hτ hb hF U ht ω
  rw [← hmd] at hc
  refine (mul_le_mul_of_nonneg_left (single_le_sum (f := fun z ↦
    b.equivFun (towerGaugeAverage F U t ω z) ⬝ᵥ b.equivFun (towerGaugeAverage F U t ω z))
    (fun z _ ↦ dotProduct_self_nonneg _) (mem_univ B)) hmd0).trans (hc.trans ?_)
  rw [← sum_filter_add_sum_filter_not univ (fun x ↦ towerIndex L N K t x = B),
    sum_eq_zero (s := univ.filter (fun x ↦ ¬towerIndex L N K t x = B)) fun x hx ↦ by
      simp [hω, (mem_filter.1 hx).2], add_zero]
  refine sum_le_sum fun x hx ↦ ?_
  have hxB : towerIndex L N K t x = B := (mem_filter.1 hx).2
  have e : ω x = ∑ c, towerHat L N K t c x • (lam c x - lam B x) := by
    rw [hω, hlt]
    simp only [hxB, ↓reduceIte, smul_sub, sum_sub_distrib, ← sum_smul, sum_towerHat, one_smul]
  rw [e, map_sum]
  simp only [map_smul]
  refine (sum_smul_dotProduct_sum_smul_le univ (fun c _ ↦ towerHat_nonneg c x) (sum_towerHat x)
    _).trans (sum_le_sum fun c _ ↦ ?_)
  split_ifs with hc'
  · exact mul_le_of_le_one_left (dotProduct_self_nonneg _) (towerHat_le_one c x)
  · have h0 : towerHat L N K t c x = 0 := by
      by_contra hne
      exact hc' (hxB ▸ towerHat_ne_zero_mem_torusBox h3 hne)
    rw [h0, zero_mul]

omit [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ] [DecidableEq κ] [NeZero L]
  [NeZero N] in
/-- The arithmetic of the gluing (rs21 (6.5)). -/
theorem glue_arith {S₁ S₂ E W G md m d P J₁ c₃ : ℝ} (hm : 0 < m) (hd : 0 ≤ d) (hJ₁ : 0 ≤ J₁)
    (h₁ : S₁ ≤ 2 * E + 8 * d / m ^ 2 * W) (h₂ : W ≤ 2 * P * m ^ 2 * (1 + c₃) * E)
    (h₃ : md * G ≤ W) (h₄ : S₂ ≤ J₁ / m ^ 2 * md * G) :
    2 * S₁ + 2 * S₂ ≤ (4 + 32 * d * P * (1 + c₃) + 4 * P * J₁ * (1 + c₃)) * E := by
  have hm2 : 0 < m ^ 2 := by positivity
  have e₁ : 8 * d / m ^ 2 * W ≤ 16 * d * P * (1 + c₃) * E := by
    have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ 8 * d / m ^ 2)
    refine this.trans_eq ?_
    field_simp
    ring
  have e₂ : S₂ ≤ 2 * P * J₁ * (1 + c₃) * E := by
    have h' : J₁ / m ^ 2 * md * G ≤ J₁ / m ^ 2 * W := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₃ (by positivity)
    have := mul_le_mul_of_nonneg_left h₂ (by positivity : (0 : ℝ) ≤ J₁ / m ^ 2)
    refine h₄.trans (h'.trans (this.trans_eq ?_))
    field_simp
  nlinarith [e₁, e₂, h₁]

/-- **Reduction of rs21 (6.5) to the local slices** (the gluing, rs21 §6): at a background `U`
and a level `t ≤ K`, `m = L^{K-t}`, `N ≥ 4`, given gauge functions `λ_c` with `Q'_t(U) λ_c = 0` on
the cells of the cube `P_c = c - 1 + [0, 3)^ι` of every cell `c` (the local slices, rs21 (5.2)),
the Poincaré inequality `∑_B |ω|² ≤ P m² ∑_{l ⊂ B} |D ω|²` on every cell `B` where
`Q'_t(U) ω (B) = 0` (rs21 (4.2)), and a right inverse `J` of `Q'_t(U)` with
`|D J v|² ≤ J₁ m^{d-2} |v|²` (rs21 (4.7)), every field `Y` has a gauge function `ω` with
`Q'_t(U) ω = 0` and
`|Y - D ω|² ≤ (4 + 32 d P (1 + 3^d) + 4 P J₁ (1 + 3^d)) ∑_c |Y - D λ_c|²_{P_c}`:
`ω = λ̃ - J Q'_t λ̃` with `λ̃ = ∑_c χ_c λ_c`, `χ_c` the hats of the cells (`towerHat`). -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_of_cubes {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {t : ℕ} (ht : t ≤ K)
    (hN : 4 ≤ N) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {P J₁ : ℝ}
    (hP0 : 0 ≤ P) (hJ₁ : 0 ≤ J₁)
    (hP : ∀ (B : ι → ZMod (towerSize L N t)) (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A),
      towerGaugeAverage F U t ω B = 0 →
      ∑ x ∈ univ.filter (fun x ↦ towerIndex L N K t x = B),
          b.equivFun (ω x) ⬝ᵥ b.equivFun (ω x) ≤
        P * ((L : ℝ) ^ (K - t)) ^ 2 * ∑ μ, ∑ x,
          (if towerIndex L N K t x = B ∧ towerIndex L N K t (x + Pi.single μ 1) = B then
            b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) ⬝ᵥ
              b.equivFun (gaugeDirection (Pi.single · 1) U ω ⟨x, μ⟩) else 0))
    (J : ((ι → ZMod (towerSize L N t)) → selfAdjoint A) →ₗ[ℝ]
      ((ι → ZMod (towerSize L N K)) → selfAdjoint A))
    (hJ : towerGaugeAverage F U t ∘ₗ J = LinearMap.id)
    (hDJ : ∀ v, ∑ l, b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ⬝ᵥ
        b.equivFun (gaugeDirection (Pi.single · 1) U (J v) l) ≤
      J₁ / ((L : ℝ) ^ (K - t)) ^ 2 * (L : ℝ) ^ (Fintype.card ι * (K - t)) *
        ∑ z, b.equivFun (v z) ⬝ᵥ b.equivFun (v z))
    (lam : (ι → ZMod (towerSize L N t)) → (ι → ZMod (towerSize L N K)) → selfAdjoint A)
    (hq : ∀ c, ∀ B ∈ torusBox (c - 1) 3, towerGaugeAverage F U t (lam c) B = 0)
    (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A) :
    ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A, towerGaugeAverage F U t ω = 0 ∧
      ∑ l, b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ≤
        (4 + 32 * Fintype.card ι * P * (1 + 3 ^ Fintype.card ι) +
            4 * P * J₁ * (1 + 3 ^ Fintype.card ι)) *
          ∑ c, ∑ l ∈ torusBoxLinks (towerCorner L N K t (c - 1)) (3 * L ^ (K - t)),
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) ⬝ᵥ
              b.equivFun (Y l - gaugeDirection (Pi.single · 1) U (lam c) l) := by
  have h3 : 3 ≤ towerSize L N t := (three_lt_towerSize (L := L) hN).le
  have hself (B : ι → ZMod (towerSize L N t)) : B ∈ torusBox (B - 1) 3 :=
    have : NeZero (towerSize L N t) := ⟨by omega⟩
    mem_torusBox_sub_one_of h3 fun ν ↦ Or.inl (sub_self _)
  have h₁ := sum_dotProduct_sub_gaugeDirection_sum_towerHat_smul_le hτ hb ht hN U lam Y
  have h₂ := sum_sum_dotProduct_sub_le_of_cubes (b := b) ht hN U hP0 hP lam hq Y
  have h₃ := sum_dotProduct_towerGaugeAverage_sum_towerHat_smul_le hτ hb hF ht hN U lam
    fun B ↦ hq B B (hself B)
  obtain ⟨lt, hlt⟩ : ∃ lt : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
      lt = fun x ↦ ∑ c, towerHat L N K t c x • lam c x := ⟨_, rfl⟩
  rw [← hlt] at h₁ h₃
  have h₄ := hDJ (towerGaugeAverage F U t lt)
  rw [pow_mul] at h₄
  refine ⟨lt - J (towerGaugeAverage F U t lt), ?_, ?_⟩
  · rw [map_sub, ← LinearMap.comp_apply (towerGaugeAverage F U t) J, hJ, LinearMap.id_apply,
      sub_self]
  have hpt (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      b.equivFun (Y l - gaugeDirection (Pi.single · 1) U
          (lt - J (towerGaugeAverage F U t lt)) l) ⬝ᵥ
        b.equivFun (Y l - gaugeDirection (Pi.single · 1) U
          (lt - J (towerGaugeAverage F U t lt)) l) ≤
      2 * (b.equivFun (Y l - gaugeDirection (Pi.single · 1) U lt l) ⬝ᵥ
          b.equivFun (Y l - gaugeDirection (Pi.single · 1) U lt l)) +
        2 * (b.equivFun (gaugeDirection (Pi.single · 1) U (J (towerGaugeAverage F U t lt)) l) ⬝ᵥ
          b.equivFun (gaugeDirection (Pi.single · 1) U (J (towerGaugeAverage F U t lt)) l)) := by
    rw [map_sub (gaugeDirection (Pi.single · 1) U), Pi.sub_apply, sub_sub_eq_add_sub,
      add_sub_right_comm]
    exact dotProduct_equivFun_add_le b _ _
  refine (sum_le_sum fun l _ ↦ hpt l).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact glue_arith (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (Nat.cast_nonneg _) hJ₁ h₁ h₂ h₃
    h₄

end Sums

/-! ### Counting the cubes -/

section Count

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

/-- **The fine boxes of the cubes cover every link `3^d` times at most**: for `f ≥ 0`,
`∑_c ∑_{l ⊂ P_c} f l ≤ 3^d ∑_l f l`. -/
theorem sum_sum_torusBoxLinks_towerCorner_le {t : ℕ} (ht : t ≤ K) (hN : 4 ≤ N)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ l, 0 ≤ f l) :
    ∑ c : ι → ZMod (towerSize L N t),
        ∑ l ∈ torusBoxLinks (towerCorner L N K t (c - 1)) (3 * L ^ (K - t)), f l ≤
      3 ^ Fintype.card ι * ∑ l, f l := by
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  rw [← sum_sum_filter_mem_torusBox_sub_one (three_lt_towerSize (L := L) hN).le
    (fun l ↦ towerIndex L N K t l.site) f]
  exact sum_le_sum fun c _ ↦ sum_le_sum_of_subset_of_nonneg (fun l hl ↦ mem_filter.2
    ⟨mem_univ _, towerIndex_site_mem_of_mem_torusBoxLinks (n := 3) ht hl⟩) fun _ _ _ ↦ hf _

/-- **The fine boxes of the cubes cover every plaquette `3^d` times at most**. -/
theorem sum_sum_torusBoxPlaquettes_towerCorner_le {t : ℕ} (ht : t ≤ K) (hN : 4 ≤ N)
    {f : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ p, 0 ≤ f p) :
    ∑ c : ι → ZMod (towerSize L N t),
        ∑ p ∈ torusBoxPlaquettes (towerCorner L N K t (c - 1)) (3 * L ^ (K - t)), f p ≤
      3 ^ Fintype.card ι * ∑ p, f p := by
  have : NeZero (towerSize L N t) := ⟨(towerSize_pos (L := L) (N := N) t).ne'⟩
  rw [← sum_sum_filter_mem_torusBox_sub_one (three_lt_towerSize (L := L) hN).le
    (fun p ↦ towerIndex L N K t p.site) f]
  exact sum_le_sum fun c _ ↦ sum_le_sum_of_subset_of_nonneg (fun p hp ↦ mem_filter.2
    ⟨mem_univ _, (mem_torusBox_towerCorner_iff ht (c - 1) 3 p.site).1
      (mem_torusBox.2 (mem_torusBoxPlaquettes.1 hp).1)⟩) fun _ _ _ ↦ hf _

/-- **The cubes cover every coarse link `3^d` times at most**. -/
theorem sum_sum_torusBoxLinks_sub_one_le {M : ℕ} [NeZero M] (h3 : 3 ≤ M)
    {f : LatticeLink (ι → ZMod M) ι → ℝ} (hf : ∀ l, 0 ≤ f l) :
    ∑ c : ι → ZMod M, ∑ l ∈ torusBoxLinks (c - 1) 3, f l ≤ 3 ^ Fintype.card ι * ∑ l, f l := by
  rw [← sum_sum_filter_mem_torusBox_sub_one h3 (fun l ↦ l.site) f]
  exact sum_le_sum fun c _ ↦ sum_le_sum_of_subset_of_nonneg (fun l hl ↦ mem_filter.2
    ⟨mem_univ _, mem_torusBox.2 (mem_torusBoxLinks.1 hl).1⟩) fun _ _ _ ↦ hf _

end Count

/-! ### Arithmetic of the counting -/

/-- `∑_{c ∈ s} E c ≤ A (x ∑ a + y ∑ b + z ∑ e)` from the same bound for every `c`. -/
theorem sum_le_mul_add_add {α : Type*} (s : Finset α) {E a b e : α → ℝ} {A x y z : ℝ}
    (h : ∀ c ∈ s, E c ≤ A * (x * a c + y * b c + z * e c)) :
    ∑ c ∈ s, E c ≤ A * (x * ∑ c ∈ s, a c + y * ∑ c ∈ s, b c + z * ∑ c ∈ s, e c) := by
  refine (sum_le_sum h).trans_eq ?_
  simp only [mul_add, sum_add_distrib, mul_sum]

/-- The arithmetic of the counting of the cubes. -/
theorem glue_count_arith {G A x y z k a b e a' b' e' E : ℝ} (hG : 0 ≤ G) (hA : 0 ≤ A)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hE : E ≤ A * (x * a + y * b + z * e))
    (ha : a ≤ k * a') (hb : b ≤ k * b') (he : e ≤ k * e') :
    G * E ≤ G * (k * A) * (x * a' + y * b' + z * e') := by
  have h1 : x * a + y * b + z * e ≤ k * (x * a' + y * b' + z * e') := by
    have := add_le_add (add_le_add (mul_le_mul_of_nonneg_left ha hx)
      (mul_le_mul_of_nonneg_left hb hy)) (mul_le_mul_of_nonneg_left he hz)
    linarith
  calc G * E ≤ G * (A * (k * (x * a' + y * b' + z * e'))) :=
        mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left h1 hA)) hG
    _ = _ := by ring

/-! ### rs21 (6.5) at the constant curvature backgrounds -/

section Curvature

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

omit [Fintype ι] [Nonempty ι] [Fintype κ] [NeZero L] in
/-- **`τ (C_p(Y)²) ≥ 0`** for the covariant curl of a self-adjoint field, for `τ` with a
trace-orthonormal basis. -/
theorem trace_covariantCurlC_mul_self_nonneg [Finite κ] {τ : A →L[ℝ] ℝ}
    {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {M : ℕ}
    (W : LatticeLink (ι → ZMod M) ι → unitary A) (Y : LatticeLink (ι → ZMod M) ι → selfAdjoint A)
    (p : LatticePlaquette (ι → ZMod M) ι) :
    0 ≤ τ (covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p *
      covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p) := by
  cases nonempty_fintype κ
  have hc : IsSelfAdjoint (covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p) := by
    rw [covariantCurlC_coe]
    exact isSelfAdjoint_pathHolonomyDeriv _ _ _ _ _
  rw [show covariantCurlC (Pi.single · 1) W (fun l ↦ (Y l : A)) p =
    ((⟨_, hc⟩ : selfAdjoint A) : A) from rfl, selfAdjoint.trace_mul_eq_sum_repr_mul hb]
  exact sum_nonneg fun a _ ↦ mul_self_nonneg _

/-- **rs21 (6.5) at a small-field background** (`F = contourFamily`): there are `κ₀ > 0`,
`C_d > 0` and `C_ε`, depending on `d`, `L`, `τ`, `b` only, such that for the volumes
`2 ((2 d + 3) L + 1) ≤ L N` and every `U` whose plaquettes of every level `j ≤ K` are within
`(L²)^{K-j} B` of `1` with `B L^{2K} ≤ κ₀`, at every level `t ≤ K`, `m = L^{K-t}`, every field `Y`
has a gauge function `ω` with `Q'_t(U) ω = 0` and
`|Y - D(U) ω|² ≤ C_d (m² ∑_p τ (C_p(Y)²) + m^{d-2} |Q^B_t(U) Y|² + (C_ε β)² |Y|²)`, `β = B m²`,
in the coordinates of a trace-orthonormal basis `b`. The local slices on the cubes of `3^d` cells
(rs21 (5.2), `exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_of_levelPlaquette`), the
Poincaré inequality on the cells (rs21 (4.2),
`exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette`, `P = 4 d`) and the
right inverse (rs21 (4.7), `exists_rightInverse_towerGaugeAverage_of_levelPlaquette`) are glued by
`exists_sum_dotProduct_sub_gaugeDirection_le_of_cubes`; every link, plaquette and coarse link lies
in `3^d` cubes. `contourFamily` is the family of contours of the source. -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_of_levelPlaquette (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ Cd > 0, ∃ Cε : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ t ≤ K, ∀ Y : FineField ι A L N K,
        ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        towerGaugeAverage contourFamily U t ω = 0 ∧
        ∑ l, b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ≤
          Cd * (((L : ℝ) ^ (K - t)) ^ 2 * ∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ (Y l : A)) p * covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) +
            (L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2 *
              ∑ l, b.equivFun (towerBlockSumAverage contourFamily U t Y l) ⬝ᵥ
                b.equivFun (towerBlockSumAverage contourFamily U t Y l) +
            (Cε * (B * ((L : ℝ) ^ (K - t)) ^ 2)) ^ 2 *
              ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)) := by
  classical
  obtain ⟨κs, hκs, A₁, hA₁, Cε, HS⟩ :=
    exists_sum_dotProduct_sub_gaugeDirection_le_torusBox_of_levelPlaquette (ι := ι) hL hτ hb
  obtain ⟨κP, hκP, HP⟩ :=
    exists_sum_dotProduct_le_of_towerGaugeAverage_eq_zero_of_levelPlaquette (A := A) hL hτ hb
      (isContourChoice_contourFamily (ι := ι))
  obtain ⟨κ₂, hκ₂, HJ⟩ := exists_rightInverse_towerGaugeAverage_of_levelPlaquette (ι := ι) hL hb
    (isContourChoice_contourFamily (ι := ι))
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁ : ℝ, J₁ = 16 * Fintype.card ι * 16 ^ Fintype.card ι *
      (8 + 2 * Fintype.card ι) ^ 2 * ‖τ‖ * ∑ a, ‖(b a : A)‖ ^ 2 := ⟨_, rfl⟩
  have hJ₁0 : 0 ≤ J₁ := by rw [hJ₁]; positivity
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = 4 + 32 * Fintype.card ι * (4 * Fintype.card ι) *
      (1 + 3 ^ Fintype.card ι) + 4 * (4 * Fintype.card ι) * J₁ * (1 + 3 ^ Fintype.card ι) :=
    ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; positivity
  refine ⟨min κs (min κP κ₂), lt_min hκs (lt_min hκP hκ₂), G * (3 ^ Fintype.card ι * A₁),
    by positivity, Cε, fun N K _ hN U B hB0 hpl hκ t ht Y ↦ ?_⟩
  have hκs' := hκ.trans (min_le_left _ _)
  have hκP' := (hκ.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hκ₂' := (hκ.trans (min_le_right _ _)).trans (min_le_right _ _)
  have hN' : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := le_trans (by nlinarith) hN
  have hN4 : 4 ≤ N := Nat.le_of_mul_le_mul_left (by nlinarith : L * 4 ≤ L * N) (NeZero.pos L)
  have h3 : 3 ≤ towerSize L N t := (three_lt_towerSize (L := L) hN4).le
  have : NeZero (towerSize L N t) := ⟨by omega⟩
  choose lam hlamq hlamE using fun c₀ ↦ HS N K hN U B hB0 hpl hκs' t ht c₀ Y
  obtain ⟨J, hJ, -, hDJ⟩ := HJ N K hN' U B hB0 hpl hκ₂' t ht
  obtain ⟨ω, hω, hle⟩ := exists_sum_dotProduct_sub_gaugeDirection_le_of_cubes hτ hb
    (isContourChoice_contourFamily (ι := ι)) ht hN4 U
    (P := 4 * Fintype.card ι) (J₁ := J₁) (by positivity) hJ₁0
    (HP N K hN' U B hB0 hpl hκP' t ht) J hJ (fun v ↦ (hDJ v).trans_eq (by rw [hJ₁]))
    (fun c' ↦ lam (c' - 1)) (fun c' ↦ hlamq (c' - 1)) Y
  refine ⟨ω, hω, hle.trans ?_⟩
  rw [← hG]
  have hE := sum_le_mul_add_add univ fun c' (_ : c' ∈ univ) ↦ hlamE (c' - 1)
  have hm0 : (0 : ℝ) ≤ (L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2 := by
    positivity
  refine glue_count_arith hG0.le hA₁.le (sq_nonneg _) hm0 (sq_nonneg _) hE
    (sum_sum_torusBoxPlaquettes_towerCorner_le ht hN4
      (f := fun p ↦ τ (covariantCurlC (Pi.single · 1) U
        (fun l ↦ (Y l : A)) p * covariantCurlC (Pi.single · 1)
          U (fun l ↦ (Y l : A)) p))
      fun p ↦ trace_covariantCurlC_mul_self_nonneg hb _ Y p)
    (sum_sum_torusBoxLinks_sub_one_le h3
      (f := fun l ↦ b.equivFun (towerBlockSumAverage contourFamily
        U t Y l) ⬝ᵥ b.equivFun (towerBlockSumAverage
          contourFamily U t Y l))
      fun _ ↦ dotProduct_self_nonneg _)
    (sum_sum_torusBoxLinks_towerCorner_le ht hN4
      (f := fun l ↦ b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)) fun _ ↦ dotProduct_self_nonneg _)

/-- **rs21 (6.5) at the constant curvature backgrounds** (`F = contourFamily`): there are
`κ₀ > 0`, `C_d > 0` and `C_ε`, depending on `d`, `L`, `τ`, `b` only, such that for the volumes
`2 ((2 d + 3) L + 1) ≤ L N`, fluxes quantized along `t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, at every
level `t ≤ K`, `m = L^{K-t}`, every field `Y` has a gauge function `ω` with `Q'_t(U_s) ω = 0` and
`|Y - D(U_s) ω|² ≤ C_d (m² ∑_p τ (C_p(Y)²) + m^{d-2} |Q^B_t(U_s) Y|² + (C_ε β)² |Y|²)`,
`β = |s| Θ ‖t₀‖ m²`, in the coordinates of a trace-orthonormal basis `b`. The instance
`B = |s| Θ ‖t₀‖` of `exists_sum_dotProduct_sub_gaugeDirection_le_of_levelPlaquette`.
`contourFamily` is the family of contours of the source (Bałaban's double-contour average,
rs21 §3). -/
theorem exists_sum_dotProduct_sub_gaugeDirection_le_curvatureBackground (hL : 2 ≤ L)
    {τ : A →L[ℝ] ℝ} (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ Cd > 0, ∃ Cε : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ t ≤ K,
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ Y : FineField ι A L N K,
        ∃ ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A,
        towerGaugeAverage contourFamily U t ω = 0 ∧
        ∑ l, b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ⬝ᵥ
            b.equivFun (Y l - gaugeDirection (Pi.single · 1) U ω l) ≤
          Cd * (((L : ℝ) ^ (K - t)) ^ 2 * ∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ (Y l : A)) p * covariantCurlC (Pi.single · 1) U (fun l ↦ (Y l : A)) p) +
            (L : ℝ) ^ (Fintype.card ι * (K - t)) / ((L : ℝ) ^ (K - t)) ^ 2 *
              ∑ l, b.equivFun (towerBlockSumAverage contourFamily U t Y l) ⬝ᵥ
                b.equivFun (towerBlockSumAverage contourFamily U t Y l) +
            (Cε * (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ (K - t)) ^ 2)) ^ 2 *
              ∑ l, b.equivFun (Y l) ⬝ᵥ b.equivFun (Y l)) := by
  obtain ⟨κ₀, hκ₀, Cd, hCd, Cε, H⟩ :=
    exists_sum_dotProduct_sub_gaugeDirection_le_of_levelPlaquette (ι := ι) hL hτ hb
  refine ⟨min (Real.pi / (2 * (loopFluxConst ι L + 1))) κ₀,
    lt_min (div_pos Real.pi_pos (by linarith [loopFluxConst_nonneg (ι := ι) L])) hκ₀, Cd, hCd, Cε,
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ t ht U hU Y ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  subst hU
  exact H N K hN _ (|s| * Θ * ‖t₀‖) (by positivity)
    (fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ
      (hκ.trans (min_le_left _ _)) hj p).trans_eq (by ring)) (hκ.trans (min_le_right _ _)) t ht Y

/-- **rs21 (6.5) at a small-field background in coordinates** (`F = contourFamily`): the
distance estimate at every `k ≤ K`, `m = L^k`, for the matrix `X` of the gauge directions and the
matrix `Q^B` of the block-sum average of level `K - k`: every `a` is within
`C_d (m² ∑_p τ (C_p(a)²) + m^{d-2} ‖Q^B a‖² + (C_ε B m²)² ‖a‖²)` of a gauge direction `X ν` with
`Q'_{K-k}(U) ν = 0` (`exists_sum_dotProduct_sub_gaugeDirection_le_of_levelPlaquette` in the
coordinates of `levelBasis b K`). -/
theorem exists_dist_of_levelPlaquette (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ Cd > 0, ∃ Cε : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (B : ℝ), 0 ≤ B →
      (∀ j ≤ K, ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) (levelFieldN A L N K U j) p : unitary A) : A) - 1‖ ≤
          ((L : ℝ) ^ 2) ^ (K - j) * B) →
      B * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∀ a : levelCoordIndex ι κ L N K → ℝ, ∃ ν : (ι → ZMod (towerSize L N K)) × κ → ℝ,
        towerGaugeAverage contourFamily U (K - k) (fun y ↦ ∑ a', ν (y, a') • b a') = 0 ∧
        (a - X *ᵥ ν) ⬝ᵥ (a - X *ᵥ ν) ≤ Cd * (((L : ℝ) ^ k) ^ 2 *
          ∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p *
            covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p) +
          ((L : ℝ) ^ Fintype.card ι) ^ k / ((L : ℝ) ^ k) ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a)) +
          (Cε * (B * ((L : ℝ) ^ k) ^ 2)) ^ 2 * (a ⬝ᵥ a)) := by
  obtain ⟨κ₀, hκ₀, Cd, hCd, Cε, H⟩ :=
    exists_sum_dotProduct_sub_gaugeDirection_le_of_levelPlaquette (ι := ι) hL hτ hb
  refine ⟨κ₀, hκ₀, Cd, hCd, Cε, fun N K _ hN U B hB0 hpl hκ k hk X hX QB hQB a ↦ ?_⟩
  obtain ⟨Y, hY⟩ : ∃ Y : FineField ι A L N K, Y = (levelBasis b K).equivFun.symm a := ⟨_, rfl⟩
  have ha : a = (levelBasis b K).equivFun Y := by rw [hY, LinearEquiv.apply_symm_apply]
  obtain ⟨ω, hω, hle⟩ := H N K hN U B hB0 hpl hκ (K - k) (Nat.sub_le K k) Y
  rw [Nat.sub_sub_self hk, pow_mul] at hle
  refine ⟨(levelSiteBasis (L := L) (N := N) b K).equivFun ω, ?_, ?_⟩
  · rw [← levelSiteBasis_equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    exact hω
  · rw [← hY, hX, of_repr_gaugeDirection_mulVec, LinearEquiv.symm_apply_apply, hQB, ha,
      toMatrix_mulVec_eq_equivFun, LinearEquiv.symm_apply_apply, ← map_sub,
      dotProduct_levelBasis_equivFun, dotProduct_levelBasis_equivFun,
      dotProduct_levelBasis_equivFun]
    exact hle

/-- **rs21 (6.5) at `U_s` in coordinates** (`F = contourFamily`): the distance estimate `hdist` of
`exists_forall_le_gaugeFixed_curvatureBackground_of_dist`, at every `k ≤ K`, `m = L^k`, for the
matrix `X` of the gauge directions and the matrix `Q^B` of the block-sum average of level `K - k`:
every `a` is within
`C_d (m² ∑_p τ (C_p(a)²) + m^{d-2} ‖Q^B a‖² + (C_ε |s| Θ ‖t₀‖ m²)² ‖a‖²)` of a gauge direction
`X ν` with `Q'_{K-k}(U_s) ν = 0` (the instance `B = |s| Θ ‖t₀‖` of
`exists_dist_of_levelPlaquette`). -/
theorem exists_dist_curvatureBackground (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ Cd > 0, ∃ Cε : ℝ, ∀ (N K : ℕ) [NeZero N],
      2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ → ∀ k ≤ K,
      ∀ U, U = curvatureBackground L N K t₀ θ c s →
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∀ a : levelCoordIndex ι κ L N K → ℝ, ∃ ν : (ι → ZMod (towerSize L N K)) × κ → ℝ,
        towerGaugeAverage contourFamily U (K - k) (fun y ↦ ∑ a', ν (y, a') • b a') = 0 ∧
        (a - X *ᵥ ν) ⬝ᵥ (a - X *ᵥ ν) ≤ Cd * (((L : ℝ) ^ k) ^ 2 *
          ∑ p, τ (covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p *
            covariantCurlC (Pi.single · 1) U
              (fun l ↦ ((levelBasis b K).equivFun.symm a l : A)) p) +
          ((L : ℝ) ^ Fintype.card ι) ^ k / ((L : ℝ) ^ k) ^ 2 * ((QB *ᵥ a) ⬝ᵥ (QB *ᵥ a)) +
          (Cε * (|s| * Θ * ‖t₀‖ * ((L : ℝ) ^ k) ^ 2)) ^ 2 * (a ⬝ᵥ a)) := by
  obtain ⟨κ₀, hκ₀, Cd, hCd, Cε, H⟩ := exists_dist_of_levelPlaquette (ι := ι) hL hτ hb
  refine ⟨min (Real.pi / (2 * (loopFluxConst ι L + 1))) κ₀,
    lt_min (div_pos Real.pi_pos (by linarith [loopFluxConst_nonneg (ι := ι) L])) hκ₀, Cd, hCd, Cε,
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ k hk U hU X hX QB hQB a ↦ ?_⟩
  have hΘ0 : 0 ≤ Θ := (abs_nonneg _).trans (hΘ (Classical.arbitrary ι) (Classical.arbitrary ι))
  subst hU
  exact H N K hN _ (|s| * Θ * ‖t₀‖) (by positivity)
    (fun j hj p ↦ (norm_plaquetteHolonomy_levelFieldN_curvatureBackground_sub_one_le hq hΘ
      (hκ.trans (min_le_left _ _)) hj p).trans_eq (by ring)) (hκ.trans (min_le_right _ _)) k hk
    X hX QB hQB a

/-- **The block-sum coercivity at the constant curvature backgrounds** (rs21 (9.3) with `a = 1`,
the target (T-Us): T. Bałaban, CMP 99 (1985), 389, (3.26)–(3.30), at `U_s`, as consumed by
`towerLogNormaliser_eq_regulated_curvatureBackground`): for `L ≥ 2`, `F = contourFamily` (the
contours of the source) and a basis `b` orthonormal for a cyclic `τ`, there are `κ₀ > 0` and
`K' > 0`, depending on `d`, `L`, `τ`, `b` only, such that for every tower with
`2 R < L N` (`R = stepFrameRadius ι L`), every background `U = U_s` with fluxes quantized along
`t₀` and `|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, and every `k ≤ K`, `m = L^k`, the orthogonal projection `R`
onto the Laplacians `XᵀX μ` of the gauge functions `μ` with `Q'_{K-k}(U_s) μ = 0` satisfies
`∑_i m⁻² x_i² ≤ K' (xᵀ H x + ∑_g (R Xᵀ x)_g² + m^{d-4} ‖Q^B x‖²)` for every `x`, `H` the
Hessian matrix of the plaquette action, `X` the matrix of the gauge directions and `Q^B` the
matrix of the block-sum average of level `K - k`. In `d = 4` the weight `m^{d-4}` is `1`. The
reduction `exists_forall_le_gaugeFixed_curvatureBackground_of_dist` with the distance estimate
`exists_dist_curvatureBackground` (rs21 (5.2), (6.5)). -/
theorem exists_forall_le_gaugeFixed_curvatureBackground (hL : 2 ≤ L) {τ : A →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) {b : Module.Basis κ ℝ (selfAdjoint A)}
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) :
    ∃ κ₀ > 0, ∃ K' > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ X : Matrix (levelCoordIndex ι κ L N K) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
      X = Matrix.of (fun r g ↦ (levelBasis b K).repr
        (gaugeDirection (Pi.single · 1) U (Pi.single g.1 (b g.2))) r) →
      ∀ QB, QB = LinearMap.toMatrix (levelBasis b K) (levelBasis b (K - k))
        (towerBlockSumAverage contourFamily U (K - k)) →
      ∃ R : Matrix ((ι → ZMod (towerSize L N K)) × κ) ((ι → ZMod (towerSize L N K)) × κ) ℝ,
        (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          R *ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = Xᵀ *ᵥ (X *ᵥ μ)) ∧
        (∀ f, ∃ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 ∧
          Xᵀ *ᵥ (X *ᵥ μ) = R *ᵥ f) ∧
        (∀ v, (∀ μ, towerGaugeAverage contourFamily U (K - k) (fun x ↦ ∑ a, μ (x, a) • b a) = 0 →
          v ⬝ᵥ (Xᵀ *ᵥ (X *ᵥ μ)) = 0) → R *ᵥ v = 0) ∧
        ∀ x, ∑ i, (((L : ℝ) ^ k) ^ 2)⁻¹ * x i ^ 2 ≤
          K' * (x ⬝ᵥ (towerHessianMatrix b τ Finset.univ U k 0 *ᵥ x) +
            ∑ g, (R *ᵥ (Xᵀ *ᵥ x)) g ^ 2 +
            ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) * ((QB *ᵥ x) ⬝ᵥ (QB *ᵥ x))) := by
  obtain ⟨κd, hκd, Cd, hCd, Cε, Hd⟩ := exists_dist_curvatureBackground (ι := ι) hL hτ hb
  obtain ⟨κr, hκr, K', hK', Hr⟩ := exists_forall_le_gaugeFixed_curvatureBackground_of_dist
    (ι := ι) hL hτ hb (isContourChoice_contourFamily (ι := ι)) (Cε := Cε) hCd
  refine ⟨min κd κr, lt_min hκd hκr, K', hK',
    fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk X hX QB hQB ↦ ?_⟩
  have hN₁ : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N := by
    unfold stepFrameRadius at hN
    nlinarith
  have hN₂ : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N := by
    unfold stepFrameRadius at hN
    nlinarith
  obtain ⟨R, hRN, hsol, hkill, hLS⟩ := Hr N K hN₂ t₀ θ c s Θ hq hΘ
    (hκ.trans (min_le_right _ _)) k hk U hU X hX QB hQB _ rfl
    (Hd N K hN₁ t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _)) k hk U hU X hX QB hQB)
  refine ⟨R, hRN, hsol, hkill, fun x ↦ ?_⟩
  have hm0 : ((L : ℝ) ^ k) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  have hw : ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) =
      ((L : ℝ) ^ Fintype.card ι) ^ k / (((L : ℝ) ^ k) ^ 2) ^ 2 := by
    rw [zpow_sub₀ hm0, zpow_natCast, show (4 : ℤ) = ((4 : ℕ) : ℤ) by norm_num, zpow_natCast]
    ring
  have hx : ∑ i, (((L : ℝ) ^ k) ^ 2)⁻¹ * x i ^ 2 = (((L : ℝ) ^ k) ^ 2)⁻¹ * (x ⬝ᵥ x) := by
    simp only [dotProduct, mul_sum, sq]
  have hR : ∑ g, (R *ᵥ (Xᵀ *ᵥ x)) g ^ 2 = (R *ᵥ (Xᵀ *ᵥ x)) ⬝ᵥ (R *ᵥ (Xᵀ *ᵥ x)) := by
    simp only [dotProduct, sq]
  rw [hx, hR, hw]
  exact hLS x

/-- **The regulated tower identity at the constant curvature backgrounds** (CMP-ID, exact form,
weight `w = m^{d-4}`, `m = L^k`; `w = 1` in `d = 4`, the source form), with the block-sum
coercivity discharged: `towerLogNormaliser_eq_regulated_curvatureBackground` with
`F = contourFamily`, `Γ = m⁻²` and the coercivity
`exists_forall_le_gaugeFixed_curvatureBackground`. For `L ≥ 2`, a basis `b` orthonormal for a
cyclic `τ` and every tower with `2 R < L N`, at every `U_s` with fluxes quantized along `t₀` and
`|s| Θ ‖t₀‖ L^{2K} ≤ κ₀`, for every `k ≤ K`,
`∑_{j<k} log Z^{(j)} = (n_0 - n_k)/2 log 2π - ½ log det (A + σ_totᵀ σ_tot + w Q_kᵀ Q_k)
  + ½ log det (w + M(A + σ_totᵀ σ_tot, Q_k))`. -/
theorem towerLogNormaliser_eq_curvatureBackground (hL : 2 ≤ L)
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hb : ∀ a a', τ ((b a : A) * b a') = if a = a' then 1 else 0) {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) :
    ∃ κ₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * stepFrameRadius ι L < L * N →
      ∀ (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (s Θ : ℝ),
      IsFluxQuantizedAlong (towerSize L N K) (s • θ) t₀ →
      (∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ) →
      |s| * Θ * ‖t₀‖ * ((L : ℝ) ^ K) ^ 2 ≤ κ₀ →
      ∀ U, U = curvatureBackground L N K t₀ θ c s → ∀ k ≤ K,
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      Matrix.towerLogNormaliser (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U)
          (fun j ↦ (levelAxialSlice ι κ L N K o k (j + 1))ᵀ * levelAxialSlice ι κ L N K o k (j + 1))
          (towerHessianMatrix b τ Finset.univ U k 0 +
            (levelAxialSlice ι κ L N K o k 0)ᵀ * levelAxialSlice ι κ L N K o k 0) k =
        ((Fintype.card (levelCoordIndex ι κ L N (K - 0)) : ℝ) -
            Fintype.card (levelCoordIndex ι κ L N (K - k))) / 2 * Real.log (2 * Real.pi) -
          Real.log (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S +
            ((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) • (Qᵀ * Q)).det / 2 +
          Real.log (((L : ℝ) ^ k) ^ ((Fintype.card ι : ℤ) - 4) • 1 +
            Matrix.marginalPrecision (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) Q).det /
              2 := by
  obtain ⟨κ₁, hκ₁, Hid⟩ := towerLogNormaliser_eq_regulated_curvatureBackground (ι := ι) L
    (by omega) b τ hτ ho ho' (isContourChoice_contourFamily (ι := ι))
  obtain ⟨κ₂, hκ₂, K', hK', Hc⟩ := exists_forall_le_gaugeFixed_curvatureBackground (ι := ι) hL hτ hb
  refine ⟨min κ₁ κ₂, lt_min hκ₁ hκ₂, fun N K _ hN t₀ θ c s Θ hq hΘ hκ U hU k hk Q hQ S hS ↦ ?_⟩
  obtain ⟨R, hRN, hsol, -, hfix⟩ := Hc N K hN t₀ θ c s Θ hq hΘ (hκ.trans (min_le_right _ _)) U hU
    k hk _ rfl _ rfl
  have hm : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  exact Hid N K hN t₀ θ c s Θ hq hΘ (hκ.trans (min_le_left _ _)) U hU k hk Q hQ S hS _ rfl _ rfl
    (fun _ ↦ ((((L : ℝ) ^ k) ^ 2)⁻¹)) (fun _ ↦ by positivity) hK' _ (zpow_pos hm _) R hRN hsol
    hfix

end Curvature

end LatticeGauge
