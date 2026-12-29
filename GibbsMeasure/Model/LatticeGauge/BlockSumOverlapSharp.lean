/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumConeInduction

/-!
# The count `2 - L⁻¹` of the support majorant, and Bałaban's cone induction at every `L ≥ 2`

The carrier's `torusLineAverage_towerPairMajorant_le` bounds `Q Q_j''` by `2 Q_{j+1}''` on every
torus of the tower (`BlockSumMajorantTower`). The count that T. Bałaban uses in CMP 98 (1985), 17,
(154) is `2 - L⁻¹`: a fine link lies in the supports of at most `2 L - 1` of the `L^d · L` links of
one line average. It holds when the torus of the coarse level has side at least `2`; on that
hypothesis the cone induction (143)–(145) closes at the linear scale of a gauge for every `L ≥ 2`.

* `torusBlockSite_add_single_left`: the site at position `p` of the block `z + e_μ` is the site at
  position `p` of the block `z` moved by `L e_μ`;
* `card_le_two_mul_sub_one_of_mem_torusBlockSite_pair`: on a torus of side at least `2`, a site is
  an end of at most `2 L - 1` of the links at `L z + p + t e_μ`, `t < L`, along `μ`;
* `torusLineAverage_towerPairMajorant_le_two_sub_inv`: `Q Q_j'' ≤ (2 - L⁻¹) Q_{j+1}''` on `f ≥ 0`;
* `norm_towerBlockSumAverageNormalized_le_of_step_of_cone_of_overlap`: the induction on the cone
  of one row of `BlockSumConeInduction` with an arbitrary coefficient `κ` of the first support term
  (a REDUCTION to the count `Q Q_j'' ≤ κ Q_{j+1}''`, premise `hover`, and to the one-step bound);
* `norm_towerBlockSumAverageNormalized_le_of_step_of_cone_two_sub_inv`: its instance `κ = 2 - L⁻¹`
  on a tower whose level `i₀` has side at least `2`;
* `two_sub_inv_mul_add_add_mul_mul_le`: the coefficient step at the linear scale of a gauge,
  `R_t = ρ E L X`, `R_{t+1} = ρ E X`, `e_t = E X`, under `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L`;
  `two_sub_inv_mul_four_add_one_add_le_of_two_le`: that condition at `ρ = 4` for every `L ≥ 2`
  and `d E ≤ 1/4`; `two_sub_inv_mul_three_add_one_add_le_of_three_le`: at `ρ = 3` for `L ≥ 3` and
  `d E ≤ 1` (the hypotheses of `Multiscale.norm_towerBlockSumAverageNormalized_le_of_layer_column`).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-- **The coefficient step at the linear scale, with the overlap count `2 - L⁻¹`**: if `0 < L`,
`0 ≤ E`, `0 ≤ X`, `L X ≤ 1`, `0 ≤ ρ d E` and `(2 - L⁻¹) ρ + 1 + 2 ρ d E L⁻¹ ≤ ρ L`, then
`(2 - L⁻¹) (ρ E X) + E X + 2 d (E X) (ρ E X) ≤ ρ E (L X)`. -/
theorem two_sub_inv_mul_add_add_mul_mul_le {L d E X ρ : ℝ} (hL : 0 < L) (hE : 0 ≤ E)
    (hX : 0 ≤ X) (hLX : L * X ≤ 1) (hρdE : 0 ≤ ρ * (d * E))
    (hρ : (2 - L⁻¹) * ρ + 1 + 2 * ρ * (d * E) * L⁻¹ ≤ ρ * L) :
    (2 - L⁻¹) * (ρ * E * X) + E * X + 2 * d * (E * X) * (ρ * E * X) ≤ ρ * E * (L * X) := by
  have hXu : X ≤ L⁻¹ := by
    have h := mul_le_mul_of_nonneg_left hLX (inv_nonneg.2 hL.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul, mul_one] at h
  have h1 : 2 * (ρ * (d * E)) * X ≤ 2 * (ρ * (d * E)) * L⁻¹ :=
    mul_le_mul_of_nonneg_left hXu (by linarith only [hρdE])
  have key : 0 ≤ ρ * L - (2 - L⁻¹) * ρ - 1 - 2 * (ρ * (d * E)) * X := by
    linarith only [h1, hρ]
  nlinarith [mul_nonneg (mul_nonneg hE hX) key]

/-- **The coefficient `ρ = 4` closes the step at every `L ≥ 2`** (equality at `L = 2`,
`d E = 1/4`): if `2 ≤ L` and `d E ≤ 1/4`, then `(2 - L⁻¹) 4 + 1 + 2 · 4 · d E L⁻¹ ≤ 4 L`. -/
theorem two_sub_inv_mul_four_add_one_add_le_of_two_le {L d E : ℝ} (hL : 2 ≤ L)
    (hdE : d * E ≤ 1 / 4) :
    (2 - L⁻¹) * 4 + 1 + 2 * 4 * (d * E) * L⁻¹ ≤ 4 * L := by
  have hL0 : 0 < L := by linarith only [hL]
  have hu : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  have h1 : 2 * 4 * (d * E) * L⁻¹ ≤ 2 * L⁻¹ := by
    have := mul_le_mul_of_nonneg_right hdE hu
    linarith only [this]
  have h2 : (4 * L - 1) * (L - 2) * L⁻¹ = 4 * L - 9 + 2 * L⁻¹ := by
    field_simp
    ring
  have h3 : 0 ≤ (4 * L - 1) * (L - 2) * L⁻¹ :=
    mul_nonneg (mul_nonneg (by linarith only [hL]) (by linarith only [hL])) hu
  linarith only [h1, h2, h3]

/-- **The coefficient `ρ = 3` closes the step at `L ≥ 3`**: if `3 ≤ L` and `d E ≤ 1`,
then `(2 - L⁻¹) 3 + 1 + 2 · 3 · d E L⁻¹ ≤ 3 L`. -/
theorem two_sub_inv_mul_three_add_one_add_le_of_three_le {L d E : ℝ} (hL : 3 ≤ L)
    (hdE : d * E ≤ 1) :
    (2 - L⁻¹) * 3 + 1 + 2 * 3 * (d * E) * L⁻¹ ≤ 3 * L := by
  have hL0 : 0 < L := by linarith only [hL]
  have hu : 0 ≤ L⁻¹ := inv_nonneg.2 hL0.le
  have hu3 : L⁻¹ * 3 ≤ 1 := (inv_mul_le_iff₀ hL0).2 (by linarith only [hL])
  have h1 : 2 * 3 * (d * E) * L⁻¹ ≤ 6 * L⁻¹ := by
    have := mul_le_mul_of_nonneg_right hdE hu
    linarith only [this]
  linarith only [h1, hu, hu3, hL]

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
/-- **A block step of the block chart**: the site at position `p` of the block `z + e_μ` is the
site at position `p` of the block `z` moved by `L e_μ`. -/
theorem torusBlockSite_add_single_left {L N : ℕ} [NeZero L] [NeZero N] (z : ι → ZMod N)
    (p : ι → Fin L) (μ : ι) :
    torusBlockSite L N (z + Pi.single μ 1) p =
      torusBlockSite L N z p + L • (Pi.single μ 1 : ι → ZMod (L * N)) := by
  have hmod (k : ℕ) : ((L * (k % N) : ℕ) : ZMod (L * N)) = ((L * k : ℕ) : ZMod (L * N)) := by
    conv_rhs => rw [← Nat.mod_add_div k N]
    rw [mul_add, Nat.cast_add, ← mul_assoc, Nat.cast_mul (L * N), ZMod.natCast_self, zero_mul,
      add_zero]
  have key : ((L * (z μ + 1).val + p μ : ℕ) : ZMod (L * N)) =
      ((L * (z μ).val + p μ : ℕ) : ZMod (L * N)) + L := by
    rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod, Nat.cast_add, hmod]
    push_cast
    ring
  ext ν
  by_cases hν : ν = μ
  · subst hν
    simp only [torusBlockSite, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, nsmul_one]
    exact key
  · simp [torusBlockSite, Pi.single_eq_of_ne hν]

/-- **The sharp count of the line positions** (the count behind CMP 98 (154)): on a torus
`(ℤ/n)^ι` with `2 ≤ n`, the pairs `(p, t)`, `t < L`, for which a site `a` of `(ℤ/Ln)^ι` is one of
the two ends of the link of `(ℤ/Ln)^ι` at `L z + p + t e_μ` along `μ` number at most `2 L - 1`. -/
theorem card_le_two_mul_sub_one_of_mem_torusBlockSite_pair {L n : ℕ} [NeZero L] [NeZero n]
    (hn : 2 ≤ n) (z : ι → ZMod n) (μ : ι) (a : ι → ZMod (L * n))
    {F : Finset ((ι → Fin L) × ℕ)}
    (hF : ∀ x ∈ F, x.2 < L ∧ a ∈ ({torusBlockSite L n z x.1 + x.2 • Pi.single μ 1,
      torusBlockSite L n z x.1 + x.2 • Pi.single μ 1 + Pi.single μ 1} : Finset _)) :
    F.card ≤ 2 * L - 1 := by
  have hL0 := NeZero.pos L
  set g : (ι → Fin L) × ℕ → Bool × ℕ :=
    fun x ↦ (decide (torusBlockSite L n z x.1 + x.2 • Pi.single μ 1 = a), x.2) with hg
  have hmaps : ∀ x ∈ F, g x ∈ (univ : Finset Bool) ×ˢ range L := fun x hx ↦
    mem_product.2 ⟨mem_univ _, mem_range.2 (hF x hx).1⟩
  have hinj : Set.InjOn g F := by
    rintro ⟨xp, xt⟩ hx ⟨yp, yt⟩ hy hxy
    have hzx := (hF _ (mem_coe.1 hx)).2
    have hzy := (hF _ (mem_coe.1 hy)).2
    have ht : xt = yt := (Prod.mk.inj hxy).2
    subst ht
    have hiff := decide_eq_decide.1 (Prod.mk.inj hxy).1
    have hsite : torusBlockSite L n z xp + xt • Pi.single μ 1 =
        torusBlockSite L n z yp + xt • Pi.single μ 1 := by
      by_cases hxz : torusBlockSite L n z xp + xt • Pi.single μ 1 = a
      · exact hxz.trans (hiff.1 hxz).symm
      · have hyz : ¬ torusBlockSite L n z yp + xt • Pi.single μ 1 = a := fun h ↦ hxz (hiff.2 h)
        have h1 := mem_singleton.1 ((mem_insert.1 hzx).resolve_left fun h ↦ hxz h.symm)
        have h2 := mem_singleton.1 ((mem_insert.1 hzy).resolve_left fun h ↦ hyz h.symm)
        exact add_right_cancel (h1.symm.trans h2)
    have hp := congrArg (torusBlockPos L n) (add_right_cancel hsite)
    rw [torusBlockPos_torusBlockSite, torusBlockPos_torusBlockSite] at hp
    rw [hp]
  have hex : ∀ x ∈ F, g x = (true, 0) → ∀ y ∈ F, g y ≠ (false, L - 1) := by
    intro x hx hgx y hy hgy
    have hx2 : x.2 = 0 := (Prod.mk.inj hgx).2
    have hxa : torusBlockSite L n z x.1 + x.2 • Pi.single μ 1 = a :=
      of_decide_eq_true (Prod.mk.inj hgx).1
    have hy2 : y.2 = L - 1 := (Prod.mk.inj hgy).2
    have hya : ¬ torusBlockSite L n z y.1 + y.2 • Pi.single μ 1 = a :=
      of_decide_eq_false (Prod.mk.inj hgy).1
    have h1 := mem_singleton.1 ((mem_insert.1 (hF y hy).2).resolve_left fun h ↦ hya h.symm)
    have h2 : torusBlockSite L n z x.1 = torusBlockSite L n (z + Pi.single μ 1) y.1 :=
      calc torusBlockSite L n z x.1 = torusBlockSite L n z x.1 + x.2 • Pi.single μ 1 := by
            rw [hx2, zero_smul, add_zero]
        _ = torusBlockSite L n z y.1 + y.2 • Pi.single μ 1 + Pi.single μ 1 := hxa.trans h1
        _ = torusBlockSite L n z y.1 + L • (Pi.single μ 1 : ι → ZMod (L * n)) := by
            rw [hy2, add_assoc, ← succ_nsmul, Nat.sub_add_cancel hL0]
        _ = torusBlockSite L n (z + Pi.single μ 1) y.1 :=
            (torusBlockSite_add_single_left z y.1 μ).symm
    have h3 := congrArg (torusBlockIndex L n) h2
    rw [torusBlockIndex_torusBlockSite, torusBlockIndex_torusBlockSite] at h3
    have h4 := congrFun (left_eq_add.1 h3) μ
    rw [Pi.single_eq_same, Pi.zero_apply] at h4
    have h5 : n ∣ 1 := (ZMod.natCast_eq_zero_iff 1 n).1 (by rw [Nat.cast_one]; exact h4)
    have h6 := Nat.le_of_dvd one_pos h5
    omega
  by_cases hq : ∃ x ∈ F, g x = (true, 0)
  · obtain ⟨x, hx, hgx⟩ := hq
    refine (card_le_card_of_injOn g (t := ((univ : Finset Bool) ×ˢ range L).erase (false, L - 1))
      (fun y hy ↦ mem_coe.2 (mem_erase.2 ⟨hex x hx hgx y (mem_coe.1 hy),
        hmaps y (mem_coe.1 hy)⟩)) hinj).trans (le_of_eq ?_)
    rw [card_erase_of_mem (mem_product.2 ⟨mem_univ _, mem_range.2 (by omega)⟩), card_product,
      card_univ, Fintype.card_bool, card_range]
  · refine (card_le_card_of_injOn g (t := ((univ : Finset Bool) ×ˢ range L).erase (true, 0))
      (fun y hy ↦ mem_coe.2 (mem_erase.2 ⟨fun h ↦ hq ⟨y, mem_coe.1 hy, h⟩,
        hmaps y (mem_coe.1 hy)⟩)) hinj).trans (le_of_eq ?_)
    rw [card_erase_of_mem (mem_product.2 ⟨mem_univ _, mem_range.2 hL0⟩), card_product,
      card_univ, Fintype.card_bool, card_range]

section Tower

variable {L N K : ℕ} [NeZero L] [NeZero N]

/-- **`Q Q_j'' ≤ (2 - L⁻¹) Q_{j+1}''`** on `f ≥ 0` when the torus of level `i` has side at least
`2` (the count of CMP 98 (154)). -/
theorem torusLineAverage_towerPairMajorant_le_two_sub_inv {i : ℕ} (hi : i < K)
    (hn : 2 ≤ towerSize L N i)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N i)
        (fun c' : LatticeLink (ι → ZMod (L * towerSize L N i)) ι ↦
          ((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (i + 1)) f c') c ≤
      (2 - (L : ℝ)⁻¹) *
        (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) f c) := by
  have hK : Fintype.card ι * (K - i) = Fintype.card ι + Fintype.card ι * (K - (i + 1)) := by
    rw [show K - i = K - (i + 1) + 1 by omega]
    ring
  have hL0 := NeZero.pos L
  rw [Abelian.torusLineAverage_eq_sum]
  calc _ ≤ (L : ℝ)⁻¹ * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
        (((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
          (((2 * L - 1 : ℕ) : ℝ) * blockPairSum (towerIndex L N K i) f c))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
          (by positivity)
        refine (sum_le_sum fun p _ ↦ (mul_sum _ _ _).symm.le).trans
          ((mul_sum _ _ _).symm.le.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
        refine (sum_product' _ _ _).symm.le.trans ?_
        refine sum_blockPairSum_le_mul_blockPairSum _ (towerIndex L N K (i + 1)) _ hf
          (fun x hx b h3 h4 ↦ ?_) fun b ↦ ?_
        · have ht : x.2 < L := mem_range.1 (mem_product.1 hx).2
          have hs := torusBlockIndex_add_nsmul_single_eq_or
            (torusBlockSite L (towerSize L N i) c.site x.1) c.dir ht.le
          have hs' := torusBlockIndex_add_nsmul_single_eq_or
            (torusBlockSite L (towerSize L N i) c.site x.1) c.dir (Nat.succ_le_of_lt ht)
          rw [torusBlockIndex_torusBlockSite] at hs hs'
          rw [succ_nsmul, ← add_assoc] at hs'
          have hm := mem_insert.2 (hs.imp id mem_singleton.2)
          have hm' := mem_insert.2 (hs'.imp id mem_singleton.2)
          exact ⟨towerIndex_mem_pair_of_succ hi hm hm' h3, towerIndex_mem_pair_of_succ hi hm hm' h4⟩
        · exact card_le_two_mul_sub_one_of_mem_torusBlockSite_pair hn c.site c.dir
            (towerIndex L N K (i + 1) b.site) fun x hx ↦
              ⟨mem_range.1 (mem_product.1 (mem_filter.1 hx).1).2, (mem_filter.1 hx).2.1⟩
    _ = _ := by
        have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
        rw [hK, pow_add, mul_inv, Nat.cast_sub (by omega : 1 ≤ 2 * L)]
        push_cast
        field_simp

/-- **Bałaban's induction (143)–(145) on the cone of one row, with an overlap coefficient**: as
`norm_towerBlockSumAverageNormalized_le_of_step_of_cone`, with the count `Q Q_j'' ≤ 2 Q_{j+1}''` of
the first support term replaced by an arbitrary coefficient `κ` for which
`Q Q_j'' ≤ κ Q_{j+1}''` holds at the levels `i₀ ≤ t < K` (premise `hover`), and the coefficient
step `κ R (t + 1) + e t + 2 d e t R (t + 1) ≤ R t`. -/
theorem norm_towerBlockSumAverageNormalized_le_of_step_of_cone_of_overlap
    {A : Type*} [CStarAlgebra A]
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {i₀ : ℕ}
    (c₀ : LatticeLink (ι → ZMod (towerSize L N i₀)) ι) {e R : ℕ → ℝ} {κ : ℝ} (he : ∀ t, 0 ≤ e t)
    (hR : ∀ t, 0 ≤ R t)
    (hover : ∀ t, i₀ ≤ t → t < K →
      ∀ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ, (∀ b, 0 ≤ f b) →
      ∀ c : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N t)
          (fun c' : LatticeLink (ι → ZMod (L * towerSize L N t)) ι ↦
            ((L : ℝ) ^ (Fintype.card ι * (K - (t + 1))))⁻¹ *
              blockPairSum (towerIndex L N K (t + 1)) f c') c ≤
        κ * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ * blockPairSum (towerIndex L N K t) f c))
    (hstep : ∀ t, i₀ ≤ t → t < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      ∀ B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A,
      ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
          (levelFieldN A L N K U (t + 1)) B c : A)‖ ≤
        (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N t) (fun l ↦ ‖B l‖) c +
          e t * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            blockPairSum (torusBlockIndex L (towerSize L N t)) (fun l ↦ ‖B l‖) c))
    (hrec : ∀ t, i₀ ≤ t → t < K →
      κ * R (t + 1) + e t + 2 * Fintype.card ι * e t * R (t + 1) ≤ R t)
    (Y : FineField ι A L N K) {t : ℕ} (htK : t ≤ K) (hit : i₀ ≤ t)
    (c : LatticeLink (ι → ZMod (towerSize L N t)) ι)
    (hc : towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _))
    (hc' : towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
      ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _)) :
    ‖(towerBlockSumAverageNormalized contourFamily U t Y c : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - t)))⁻¹ *
          Multiscale.blockLineSum L (K - t) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
            (towerCorner L N K t c.site) +
        R t * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          blockPairSum (towerIndex L N K t) (fun l ↦ ‖Y l‖) c) := by
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hYn : ∀ l, 0 ≤ ‖Y l‖ := fun l ↦ norm_nonneg _
  induction htK using Nat.decreasingInduction with
  | self =>
    rw [towerLineMajorant_self (fun l ↦ ‖Y l‖) c, towerBlockSumAverageNormalized_eq_smul,
      towerBlockSumAverage_self, Nat.sub_self, pow_zero, inv_one, one_smul, LinearMap.id_apply]
    exact le_add_of_nonneg_right (mul_nonneg (hR K) (mul_nonneg (by positivity)
      (blockPairSum_nonneg _ hYn c)))
  | of_succ t ht ih =>
    set d := Fintype.card ι
    set B := towerBlockSumAverageNormalized contourFamily U (t + 1) Y with hBdef
    have hK1 : K - t = K - (t + 1) + 1 := by omega
    set Z := towerBlockSumAverage contourFamily U (t + 1) Y with hZ
    have hBZ : stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
        (levelFieldN A L N K U (t + 1)) B = ((L : ℝ) ^ (K - (t + 1)))⁻¹ •
          stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
            (levelFieldN A L N K U (t + 1)) Z := by
      rw [hBdef, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply]
      exact map_smul _ _ _
    have hQ : (towerBlockSumAverageNormalized contourFamily U t Y c : A) =
        (L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
          (levelFieldN A L N K U (t + 1)) B c : A) := by
      rw [hBZ, towerBlockSumAverageNormalized_eq_smul, LinearMap.smul_apply,
        towerBlockSumAverage_apply_of_lt _ _ ht, Pi.smul_apply, Pi.smul_apply,
        selfAdjoint.val_smul, selfAdjoint.val_smul, smul_smul, hK1, pow_succ, mul_inv, mul_comm]
    set Fl : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → ℝ := fun l ↦
      ((L : ℝ) ^ ((d + 1) * (K - (t + 1))))⁻¹ *
        Multiscale.blockLineSum L (K - (t + 1)) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) l.dir
          (towerCorner L N K (t + 1) l.site) with hFl
    set Pl : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → ℝ := fun l ↦
      ((L : ℝ) ^ (d * (K - (t + 1))))⁻¹ *
        blockPairSum (towerIndex L N K (t + 1)) (fun l ↦ ‖Y l‖) l with hPl
    have hB : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N t)) ι,
        torusBlockIndex L (towerSize L N t) l.site ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        torusBlockIndex L (towerSize L N t) (l.site + Pi.single l.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) →
        ‖B l‖ ≤ Fl l + R (t + 1) * Pl l := fun l h1 h2 ↦
      ih (by omega) l (towerIndex_mem_pair_of_cone hit hc hc' h1)
        (towerIndex_mem_pair_of_cone hit hc hc' h2)
    have hT : Abelian.torusLineAverage L (towerSize L N t) (fun l ↦ ‖B l‖) c ≤
        Abelian.torusLineAverage L (towerSize L N t) Fl c +
          R (t + 1) * Abelian.torusLineAverage L (towerSize L N t) Pl c := by
      refine (Abelian.torusLineAverage_le_of_le_of_mem_pair c
        (g := Fl + R (t + 1) • Pl) fun l h1 h2 ↦ hB l h1 h2).trans (le_of_eq ?_)
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hD : blockPairSum (torusBlockIndex L (towerSize L N t)) (fun l ↦ ‖B l‖) c ≤
        blockPairSum (torusBlockIndex L (towerSize L N t)) Fl c +
          R (t + 1) * blockPairSum (torusBlockIndex L (towerSize L N t)) Pl c := by
      refine (blockPairSum_le_of_le_of_mem_pair _ c
        (g := Fl + R (t + 1) • Pl) fun l h1 h2 ↦ hB l h1 h2).trans (le_of_eq ?_)
      rw [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hd := torusLineAverage_towerLineMajorant ht (fun l ↦ ‖Y l‖) c
    have hb := hover t hit ht (fun l ↦ ‖Y l‖) hYn c
    have hc2 := blockPairSum_towerLineMajorant_le ht hYn c
    have ha := blockPairSum_towerPairMajorant_le ht hYn c
    set F := ((L : ℝ) ^ ((d + 1) * (K - t)))⁻¹ *
      Multiscale.blockLineSum L (K - t) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir (towerCorner L N K t c.site)
    set P := ((L : ℝ) ^ (d * (K - t)))⁻¹ * blockPairSum (towerIndex L N K t) (fun l ↦ ‖Y l‖) c
    have hP0 : 0 ≤ P := mul_nonneg (by positivity) (blockPairSum_nonneg _ hYn c)
    have hR1 := hR (t + 1)
    have het := he t
    have hLd : 0 ≤ ((L : ℝ) ^ d)⁻¹ := by positivity
    have hLi : 0 ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
    rw [hQ]
    refine (hstep t hit ht c hc hc' B).trans ?_
    have e1 := mul_le_mul_of_nonneg_left hT hLi
    have e2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD hLd) het
    nlinarith [mul_le_mul_of_nonneg_left hb hR1, mul_le_mul_of_nonneg_left hc2 het,
      mul_le_mul_of_nonneg_left ha (mul_nonneg het hR1),
      mul_le_mul_of_nonneg_right (hrec t hit ht) hP0]

/-- **Bałaban's induction (143)–(145) on the cone of one row with the count `2 - L⁻¹`** (CMP 98
(154)): as `norm_towerBlockSumAverageNormalized_le_of_step_of_cone`, on a tower whose torus of level
`i₀` has side at least `2`, with the coefficient step
`(2 - L⁻¹) R (t + 1) + e t + 2 d e t R (t + 1) ≤ R t`. -/
theorem norm_towerBlockSumAverageNormalized_le_of_step_of_cone_two_sub_inv
    {A : Type*} [CStarAlgebra A]
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A} {i₀ : ℕ}
    (hn : 2 ≤ towerSize L N i₀)
    (c₀ : LatticeLink (ι → ZMod (towerSize L N i₀)) ι) {e R : ℕ → ℝ} (he : ∀ t, 0 ≤ e t)
    (hR : ∀ t, 0 ≤ R t)
    (hstep : ∀ t, i₀ ≤ t → t < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N t)) ι,
      towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
        ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
      ∀ B : LatticeLink (ι → ZMod (L * towerSize L N t)) ι → selfAdjoint A,
      ‖(L : ℝ)⁻¹ • (stepBlockSumAverage (L := L) (M := towerSize L N t) contourFamily
          (levelFieldN A L N K U (t + 1)) B c : A)‖ ≤
        (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N t) (fun l ↦ ‖B l‖) c +
          e t * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
            blockPairSum (torusBlockIndex L (towerSize L N t)) (fun l ↦ ‖B l‖) c))
    (hrec : ∀ t, i₀ ≤ t → t < K →
      (2 - (L : ℝ)⁻¹) * R (t + 1) + e t + 2 * Fintype.card ι * e t * R (t + 1) ≤ R t)
    (Y : FineField ι A L N K) {t : ℕ} (htK : t ≤ K) (hit : i₀ ≤ t)
    (c : LatticeLink (ι → ZMod (towerSize L N t)) ι)
    (hc : towerIndex L N t i₀ c.site ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _))
    (hc' : towerIndex L N t i₀ (c.site + Pi.single c.dir 1) ∈
      ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _)) :
    ‖(towerBlockSumAverageNormalized contourFamily U t Y c : A)‖ ≤
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - t)))⁻¹ *
          Multiscale.blockLineSum L (K - t) (fun μ x ↦ ‖Y ⟨x, μ⟩‖) c.dir
            (towerCorner L N K t c.site) +
        R t * (((L : ℝ) ^ (Fintype.card ι * (K - t)))⁻¹ *
          blockPairSum (towerIndex L N K t) (fun l ↦ ‖Y l‖) c) :=
  norm_towerBlockSumAverageNormalized_le_of_step_of_cone_of_overlap c₀ he hR
    (fun t' hit' ht' _ hf c' ↦ torusLineAverage_towerPairMajorant_le_two_sub_inv ht'
      (hn.trans (by
        rw [towerSize_eq, towerSize_eq]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos L) hit'))) hf c')
    hstep hrec Y htK hit c hc hc'

end Tower

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.torusBlockSite_add_single_left' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusBlockSite_add_single_left

/-- info:
'LatticeGauge.card_le_two_mul_sub_one_of_mem_torusBlockSite_pair' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.card_le_two_mul_sub_one_of_mem_torusBlockSite_pair

/-- info:
'LatticeGauge.torusLineAverage_towerPairMajorant_le_two_sub_inv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusLineAverage_towerPairMajorant_le_two_sub_inv

/-- info:
'LatticeGauge.two_sub_inv_mul_add_add_mul_mul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.two_sub_inv_mul_add_add_mul_mul_le

/-- info:
'LatticeGauge.two_sub_inv_mul_four_add_one_add_le_of_two_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.two_sub_inv_mul_four_add_one_add_le_of_two_le

/-- info:
'LatticeGauge.two_sub_inv_mul_three_add_one_add_le_of_three_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.two_sub_inv_mul_three_add_one_add_le_of_three_le

/-- info:
'LatticeGauge.norm_towerBlockSumAverageNormalized_le_of_step_of_cone_of_overlap' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_towerBlockSumAverageNormalized_le_of_step_of_cone_of_overlap

/-- info:
'LatticeGauge.norm_towerBlockSumAverageNormalized_le_of_step_of_cone_two_sub_inv' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_towerBlockSumAverageNormalized_le_of_step_of_cone_two_sub_inv

end LatticeGauge
