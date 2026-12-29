/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondEntry
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.MemberLevelBondRead
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowNear
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedRightInverse
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCone
public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorantTower

/-!
# The field `near` of the rows of the straightened average on the layered class

The row of a level bond `c` of the straightened average (T. Bałaban, CMP 99 (1985), 389,
(3.14)–(3.19), at the averaged contour variables of CMP 109 (1987), 249, (0.10)–(0.12)) is, up to
one unitary, the covariant line sum of its level (CMP 98 (1985), 17, (137)–(147); CMP 99,
(3.78)–(3.81)):

* `norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_sq_le`: the row against the
  line sums, squared, over the ball of radius `(d + 1) L^k` (Cauchy–Schwarz over the double block);
* `exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer`: one row on the layered class, through
  the fold of the field onto the box of side `2 L^j` in its axial gauge;
* `eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer`: the field `near` of
  `IsLevelBondRows` (`N ≥ 4`), every `q > 0` at a threshold `ε₀(q)`.
-/

@[expose] public section

open NormedSpace Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

section Generic

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- **The determining links of a bond lie in the double block**: at most `2 d L^{dk}` of them. -/
theorem card_filter_mem_determiningLinks_le {m k : ℕ}
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    ((univ.filter (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
      (towerIndex L N (m + k) m p.1 = c.site ∨
        towerIndex L N (m + k) m p.1 = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site ∨
        towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site + Pi.single c.dir 1))).card : ℝ) ≤
      2 * Fintype.card ι * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) := by
  obtain ⟨A, hA⟩ : ∃ A : Finset (ι → ZMod (towerSize L N (m + k))),
      A = univ.filter (fun x ↦ towerIndex L N (m + k) m x = c.site) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset (ι → ZMod (towerSize L N (m + k))),
      B = univ.filter (fun x ↦ towerIndex L N (m + k) m x = c.site + Pi.single c.dir 1) :=
    ⟨_, rfl⟩
  have hsub : univ.filter (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
      (towerIndex L N (m + k) m p.1 = c.site ∨
        towerIndex L N (m + k) m p.1 = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site ∨
        towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site + Pi.single c.dir 1)) ⊆
        (A ∪ B) ×ˢ (univ : Finset ι) := by
    intro p hp
    rw [mem_filter] at hp
    rw [mem_product, mem_union, hA, hB, mem_filter, mem_filter]
    exact ⟨hp.2.1.imp (fun h ↦ ⟨mem_univ _, h⟩) (fun h ↦ ⟨mem_univ _, h⟩), mem_univ _⟩
  have hcA : (A.card : ℝ) = (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) := by
    rw [hA, card_filter_towerIndex_eq (L := L) (N := N) (K := m + k) (Nat.le_add_right m k),
      Nat.add_sub_cancel_left, Nat.cast_pow, ← pow_mul, mul_comm]
  have hcB : (B.card : ℝ) = (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) := by
    rw [hB, card_filter_towerIndex_eq (L := L) (N := N) (K := m + k) (Nat.le_add_right m k),
      Nat.add_sub_cancel_left, Nat.cast_pow, ← pow_mul, mul_comm]
  have h1 : (((A ∪ B) ×ˢ (univ : Finset ι)).card : ℝ) ≤
      ((A.card : ℝ) + B.card) * Fintype.card ι := by
    rw [card_product, card_univ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le A B) (Nat.cast_nonneg _)
  calc _ ≤ (((A ∪ B) ×ˢ (univ : Finset ι)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ _ := h1
    _ = _ := by rw [hcA, hcB]; ring

omit [Fintype n] [DecidableEq n] [Nonempty n] in
/-- The determining links of a bond lie in the ball of radius `(d + 1) L^k` about its corner. -/
theorem filter_mem_determiningLinks_subset_ball {m k : ℕ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} {y : ι → ZMod (towerSize L N (m + k))}
    (hyc : towerIndex L N (m + k) m y = c.site) :
    univ.filter (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
      (towerIndex L N (m + k) m p.1 = c.site ∨
        towerIndex L N (m + k) m p.1 = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site ∨
        towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site + Pi.single c.dir 1)) ⊆
      univ.filter (fun x : (ι → ZMod (towerSize L N (m + k))) × ι ↦
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N (m + k))))).dist x.1 y : ℝ) ≤
            (Fintype.card ι + 1) * (L : ℝ) ^ k) := by
  intro p hp
  rw [mem_filter] at hp
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  have hd := dist_le_of_towerIndex_mem_pair (L := L) (N := N) (Nat.le_add_right m k) hp.2.1
    (Or.inl hyc)
  rw [Nat.add_sub_cancel_left] at hd
  exact_mod_cast hd

omit [Fintype ι] [Fintype n] [DecidableEq n] [Nonempty n] in
open Multiscale in
/-- **The line links of a block are determining links**: for a site `x` of the block of `y`
(level `k` above `c`) and `t < L^k`, the link `(x + t e_μ, μ)` has both end points in the blocks of
the end points of `c`. -/
theorem mem_determiningLinks_add_nsmul_single {m k : ℕ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {y x : ι → ZMod (towerSize L N (m + k))} (hy : blockCorner L k y = y)
    (hyc : towerIndex L N (m + k) m y = c.site) (hx : blockCorner L k x = y) {t : ℕ}
    (ht : t < L ^ k) :
    (⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir⟩ :
      LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) ∈ determiningLinks L N m k c := by
  have hxc : towerIndex L N (m + k) m x = c.site := by
    rw [← hyc, towerIndex_eq_iff (Nat.le_add_right m k), Nat.add_sub_cancel_left, hx, hy]
  have hpow : L ^ (m + k - m) = L ^ k := by rw [Nat.add_sub_cancel_left]
  refine mem_determiningLinks.2 ⟨?_, ?_⟩
  · have h := towerIndex_add_nsmul_single_eq_or (L := L) (N := N) (Nat.le_add_right m k) x c.dir
      (t := t) (by rw [hpow]; exact ht.le)
    rwa [hxc] at h
  · have e : x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))) +
        Pi.single c.dir 1 = x + (t + 1) • Pi.single c.dir 1 := by
      rw [succ_nsmul, add_assoc]
    change towerIndex L N (m + k) m (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k)))
        + Pi.single c.dir 1) = c.site ∨ towerIndex L N (m + k) m
        (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))) + Pi.single c.dir 1) =
          c.site + Pi.single c.dir 1
    have h := towerIndex_add_nsmul_single_eq_or (L := L) (N := N) (Nat.le_add_right m k) x c.dir
      (t := t + 1) (by rw [hpow]; exact ht)
    rwa [hxc, ← e] at h

open Multiscale in
/-- **A row of the straightened average against the covariant line sums on the ball of its bond**:
under the hypotheses of `norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_le`,
with `Ξ = C L^{dk} θ C' + (d + 1) L^{2k} C_β η`,
`‖L^{dk} D_U(a_v) - Ad(h(x_c)⋆ h(y)) Q_k(U) v (y, μ)‖² ≤ Ξ² 2 d L^{dk} ∑_x ‖v_x‖²`, the sum over the
links at distance at most `(d + 1) L^k` from `y` (Cauchy–Schwarz over the double block). -/
theorem norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_sq_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {C C' : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ X : tracelessSubmodule n,
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)‖ ≤ C * ‖X‖)
    (hC' : ∀ w : EuclideanSpace ℂ κ, ‖∑ i, w i • tracelessComplexBasis β i‖ ≤ C' * ‖w‖)
    (m k : ℕ) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → unitary (Matrix n n ℂ))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hVU : ∀ l ∈ determiningLinks L N m k c, V l = U l)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    (hdef : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))), ∀ c',
      straightenedIterateDefined L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) a c')
    {θ : ℝ} (hθ : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
        straightenedLinearization L N m k 1).restrictScalars ℝ)) : ℝ) ≤ θ)
    {y : ι → ZMod (towerSize L N (m + k))} (hy : blockCorner L k y = y)
    (hyc : towerIndex L N (m + k) m y = c.site) (hR : 2 * L ^ k ≤ towerSize L N (m + k))
    {η : ℝ} (hη : 0 ≤ η)
    (hbox : ∀ (z : ι → ZMod (towerSize L N (m + k))) (μ : ι),
      (∀ ν, (z ν - y ν).val < 2 * L ^ k) → (z μ - y μ).val + 1 < 2 * L ^ k →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h U ⟨z, μ⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ η)
    (v : ((ι → ZMod (towerSize L N (m + k))) × ι) × κ → ℂ) :
    ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
        fderiv ℂ (fun a ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a c) 0
          (fun l ↦ ∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i))) -
      (Matrix.tracelessAdjointColour β hβ hcβ
          (star (h (levelEmbedN L N (m + k) m c.site)) * h y) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y
          c.dir)‖ ^ 2 ≤
      (C * ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) * θ) * C' +
        (Fintype.card ι + 1) * (L : ℝ) ^ k * ((4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n *
          ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) * η) * (L : ℝ) ^ k) ^ 2 *
      (2 * Fintype.card ι * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι)) *
      ∑ x ∈ univ.filter (fun x : (ι → ZMod (towerSize L N (m + k))) × ι ↦
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N (m + k))))).dist x.1 y : ℝ) ≤
            (Fintype.card ι + 1) * (L : ℝ) ^ k),
        ‖euclideanField v x‖ ^ 2 := by
  -- the links with both end points in the double block
  obtain ⟨S, hS⟩ : ∃ S : Finset ((ι → ZMod (towerSize L N (m + k))) × ι), S = univ.filter
      (fun p ↦ (towerIndex L N (m + k) m p.1 = c.site ∨
        towerIndex L N (m + k) m p.1 = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site ∨
        towerIndex L N (m + k) m (p.1 + Pi.single p.2 1) = c.site + Pi.single c.dir 1)) := ⟨_, rfl⟩
  obtain ⟨v', hv'⟩ : ∃ v' : ((ι → ZMod (towerSize L N (m + k))) × ι) × κ → ℂ,
      v' = fun p ↦ if p.1 ∈ S then v p else 0 := ⟨_, rfl⟩
  have hvS : ∀ p ∈ S, euclideanField v' p = euclideanField v p := fun p hp ↦ by
    ext i
    simp [euclideanField, hv', hp]
  have hv0 : ∀ p ∉ S, euclideanField v' p = 0 := fun p hp ↦ by
    ext i
    simp [euclideanField, hv', hp]
  have hD : fderiv ℂ (fun a ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a c) 0
      (fun l ↦ ∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i) =
      fderiv ℂ (fun a ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a c) 0
      (fun l ↦ ∑ i, v' ((l.site, l.dir), i) • tracelessComplexBasis β i) := by
    refine fderiv_straightenedIterate_apply_congr m k _ c 0 fun l hl ↦ ?_
    have hp : (l.site, l.dir) ∈ S := by
      rw [hS, mem_filter]
      exact ⟨mem_univ _, mem_determiningLinks.1 hl⟩
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [hv', hp, ↓reduceIte]
  have hLL : levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir =
      levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v' y c.dir := by
    unfold levelLineSum
    refine sum_congr rfl fun x hx ↦ sum_congr rfl fun t ht ↦ ?_
    have hp : (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir) ∈ S := by
      rw [hS, mem_filter]
      exact ⟨mem_univ _, mem_determiningLinks.1 (mem_determiningLinks_add_nsmul_single hy hyc
        (mem_filter.1 hx).2 (mem_range.1 ht))⟩
    rw [hvS _ hp]
  have hcore := norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_le β hβ hcβ
    hC0 hC hC' m k ho ho' U V c hVU h hdef hθ hy hyc hR hη hbox v'
  rw [← hD, ← hLL] at hcore
  -- the sums of `v'` are sums over the double block
  have hsum : ∑ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      ‖euclideanField v' (l.site, l.dir)‖ = ∑ p ∈ S, ‖euclideanField v p‖ := by
    rw [← Fintype.sum_equiv LatticeLink.equivProd.symm (fun p ↦ ‖euclideanField v' p‖)
      (fun l ↦ ‖euclideanField v' (l.site, l.dir)‖) fun _ ↦ rfl,
      ← sum_add_sum_compl S, sum_eq_zero (s := Sᶜ) fun p hp ↦ by
        rw [hv0 p (mem_compl.1 hp), norm_zero], add_zero]
    exact sum_congr rfl fun p hp ↦ by rw [hvS p hp]
  have hline : ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = y), ∑ t ∈ range (L ^ k),
      ‖euclideanField v' (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))),
        c.dir)‖ ≤ (L : ℝ) ^ k * ∑ p ∈ S, ‖euclideanField v p‖ := by
    rw [sum_comm, ← hsum]
    have hper : ∀ t : ℕ, ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = y),
        ‖euclideanField v' (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))),
          c.dir)‖ ≤ ∑ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
            ‖euclideanField v' (l.site, l.dir)‖ := by
      intro t
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ norm_nonneg _).trans ?_
      have e1 : ∑ z : ι → ZMod (towerSize L N (m + k)),
          ‖euclideanField v' (z + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))),
            c.dir)‖ = ∑ z : ι → ZMod (towerSize L N (m + k)), ‖euclideanField v' (z, c.dir)‖ :=
        Equiv.sum_comp (Equiv.addRight (t • (Pi.single c.dir 1 :
          ι → ZMod (towerSize L N (m + k))))) (fun z ↦ ‖euclideanField v' (z, c.dir)‖)
      rw [e1]
      rw [← Fintype.sum_equiv LatticeLink.equivProd.symm (fun p ↦ ‖euclideanField v' p‖)
        (fun l ↦ ‖euclideanField v' (l.site, l.dir)‖) fun _ ↦ rfl, Fintype.sum_prod_type]
      exact sum_le_sum fun z _ ↦ single_le_sum (f := fun ν ↦ ‖euclideanField v' (z, ν)‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ c.dir)
    calc ∑ t ∈ range (L ^ k), ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = y),
          ‖euclideanField v' (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))),
            c.dir)‖ ≤ ∑ _t ∈ range (L ^ k), ∑ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
            ‖euclideanField v' (l.site, l.dir)‖ := sum_le_sum fun t _ ↦ hper t
      _ = (L : ℝ) ^ k * ∑ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
            ‖euclideanField v' (l.site, l.dir)‖ := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  -- the bound on the norm
  have hCβ : 0 ≤ 4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ *
      ‖(β j : Matrix n n ℂ)‖ := by positivity
  have hθ0 : 0 ≤ θ := (NNReal.coe_nonneg _).trans hθ
  rw [hsum] at hcore
  have hnorm := hcore.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hline
    (by positivity)))
  have hΞ : C * ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) * θ * (C' * ∑ p ∈ S, ‖euclideanField v p‖)) +
      (Fintype.card ι + 1) * (L : ℝ) ^ k * ((4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n *
        ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) * η) *
          ((L : ℝ) ^ k * ∑ p ∈ S, ‖euclideanField v p‖) =
      (C * ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) * θ) * C' +
        (Fintype.card ι + 1) * (L : ℝ) ^ k * ((4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n *
          ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) * η) * (L : ℝ) ^ k) *
        ∑ p ∈ S, ‖euclideanField v p‖ := by ring
  rw [hΞ] at hnorm
  -- Cauchy–Schwarz over the double block
  have hcs := sq_sum_le_card_mul_sum_sq (s := S) (f := fun p ↦ ‖euclideanField v p‖)
  have hcard : (S.card : ℝ) ≤ 2 * Fintype.card ι * (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) := by
    rw [hS]
    exact card_filter_mem_determiningLinks_le c
  have hsub : ∑ p ∈ S, ‖euclideanField v p‖ ^ 2 ≤ ∑ x ∈ univ.filter
      (fun x : (ι → ZMod (towerSize L N (m + k))) × ι ↦
        ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N (m + k))))).dist x.1 y : ℝ) ≤
            (Fintype.card ι + 1) * (L : ℝ) ^ k), ‖euclideanField v x‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (by rw [hS]; exact filter_mem_determiningLinks_subset_ball hyc)
      fun _ _ _ ↦ sq_nonneg _
  calc _ ≤ ((C * ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) * θ) * C' +
        (Fintype.card ι + 1) * (L : ℝ) ^ k * ((4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n *
          ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) * η) * (L : ℝ) ^ k) *
        ∑ p ∈ S, ‖euclideanField v p‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = _ ^ 2 * (∑ p ∈ S, ‖euclideanField v p‖) ^ 2 := mul_pow _ _ 2
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul hcard hsub
          (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))) (sq_nonneg _)).trans_eq
          (mul_assoc _ _ _).symm

end Generic

open Multiscale in
/-- **A row of the straightened average on the levels against the covariant line sums**: the
estimate `norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_sq_le` for the rows
of `Q` (the field of level `K` read at the height `m + k' = K` through `cast`, the links through
`castLink`), at a special unitary field `U`, a fold `V` and a gauge `g`. -/
theorem norm_levelBondRow_sub_levelLineSum_sq_le_of_cast {n : ℕ} [NeZero n] {L N : ℕ} [NeZero L]
    [NeZero N] {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {C C' : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ X : tracelessSubmodule (Fin n),
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)‖ ≤ C * ‖X‖)
    (hC' : ∀ w : EuclideanSpace ℂ κ, ‖∑ i, w i • tracelessComplexBasis β i‖ ≤ C' * ‖w‖)
    {K m k' j : ℕ} (e : m + k' = K) (hjk : k' = j)
    (hT : (LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4) → (Matrix (Fin n) (Fin n) ℂ)ˣ) =
      (LatticeLink (Fin 4 → ZMod (towerSize L N (m + k'))) (Fin 4) → (Matrix (Fin n) (Fin n) ℂ)ˣ))
    {o : List (Fin 4)} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (U V : LevelField (Fin 4) (Fin n) L N K)
    (g : (Fin 4 → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup (Fin n) ℂ)
    {y : Fin 4 → ZMod (towerSize L N K)} (hy : blockCorner L j y = y) (μ : Fin 4)
    (hVU : ∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      castLink (towerSize L N K) (towerSize L N (m + k')) l ∈
        determiningLinks L N m k' ⟨towerIndex L N K m y, μ⟩ → V l = U l)
    (hdef : ∀ᶠ a in 𝓝 (0 : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N (m + k')))),
      ∀ c', straightenedIterateDefined L N m k' (cast hT (Unitary.toUnits ∘
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V)) a c')
    {θ : ℝ} (hθ : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k' (cast hT (Unitary.toUnits ∘
        (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V)) -
        straightenedLinearization L N m k' 1).restrictScalars ℝ)) : ℝ) ≤ θ)
    (hR : 2 * L ^ j ≤ towerSize L N K) {η : ℝ} (hη : 0 ≤ η)
    (hbox : ∀ (z : Fin 4 → ZMod (towerSize L N K)) (ν : Fin 4),
      (∀ ν', (z ν' - y ν').val < 2 * L ^ j) → (z ν - y ν).val + 1 < 2 * L ^ j →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨z, ν⟩ :
        Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ η)
    (v : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ → ℂ) :
    ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr ((((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4)) •
        fderiv ℂ (fun a ↦ straightenedIterate L N m k' (cast hT (Unitary.toUnits ∘
          (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a
            ⟨towerIndex L N K m y, μ⟩) 0
          (fun l ↦ ∑ i, v (((castLink (towerSize L N (m + k')) (towerSize L N K) l).site, l.dir),
            i) • tracelessComplexBasis β i))) -
      (Matrix.tracelessAdjointColour β hβ hcβ
          (star (Matrix.specialUnitaryGroup.toUnitary (g (castSite (Fin 4)
            (towerSize L N (m + k')) (towerSize L N K)
              (levelEmbedN L N (m + k') m (towerIndex L N K m y))))) *
            Matrix.specialUnitaryGroup.toUnitary (g y)) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L j (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U l))) v y μ)‖ ^ 2 ≤
      (C * ((((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4)) * θ) * C' +
        (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ j * ((4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
          ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖) * η) *
            (L : ℝ) ^ j) ^ 2 *
      (2 * Fintype.card (Fin 4) * (((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4))) *
      ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 y : ℝ) ≤
            (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ j),
        ‖euclideanField v x‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  subst hjk e
  simp only [cast_eq, castLink_self, castSite_self] at hVU hdef hθ ⊢
  have hW : Matrix.specialUnitaryGroup.toUnitary (n := Fin n) ∘
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ g) (Matrix.specialUnitaryGroup.toUnitary ∘ V) :=
    map_gaugeTransform _ _ _ g V
  rw [hW] at hdef hθ
  have hyc : towerIndex L N (m + k') m y = towerIndex L N (m + k') m y := rfl
  have hbox' : ∀ (z : Fin 4 → ZMod (towerSize L N (m + k'))) (ν : Fin 4),
      (∀ ν', (z ν' - y ν').val < 2 * L ^ k') → (z ν - y ν).val + 1 < 2 * L ^ k' →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Matrix.specialUnitaryGroup.toUnitary ∘ g) (Matrix.specialUnitaryGroup.toUnitary ∘ U)
          ⟨z, ν⟩ : unitary (Matrix (Fin n) (Fin n) ℂ)) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ η := by
    intro z ν hz hzν
    rw [← map_gaugeTransform, Function.comp_apply, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact hbox z ν hz hzν
  exact norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_sq_le β hβ hcβ hC0
    hC hC' m k' ho ho' (Matrix.specialUnitaryGroup.toUnitary ∘ U)
    (Matrix.specialUnitaryGroup.toUnitary ∘ V) ⟨towerIndex L N (m + k') m y, μ⟩
    (fun l hl ↦ by rw [Function.comp_apply, Function.comp_apply, hVU l hl])
    (Matrix.specialUnitaryGroup.toUnitary ∘ g) hdef hθ hy hyc hR hη hbox' v

/-- The constant of the near estimate on the layered class: with `s = L^j`, `ε = L² α`,
`C_ε ε ≤ 1` and `ε (3 (2 C C' C_ε + 40 C_β) + 1) ≤ q`, the error of
`exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer` is at most `q² s^{d+2}`. -/
theorem near_constant_le {L j : ℕ} (hL : 0 < L) {C C' Cε Cβ α q : ℝ} (hC : 0 ≤ C)
    (hC' : 0 ≤ C') (hCε : 0 ≤ Cε) (hCβ : 0 ≤ Cβ) (hα : 0 ≤ α)
    (h1 : Cε * ((L : ℝ) ^ 2 * α) ≤ 1)
    (hq : (L : ℝ) ^ 2 * α * (3 * (2 * C * C' * Cε + 40 * Cβ) + 1) ≤ q) :
    (C * ((((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4)) *
          (((L : ℝ) ^ j)⁻¹ ^ 3 * (Real.exp (Cε * ((L : ℝ) ^ 2 * α)) - 1))) * C' +
        (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ j *
          (Cβ * (Fintype.card (Fin 4) * ((2 * L ^ j : ℕ) : ℝ) *
              ((L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * j)))) * (L : ℝ) ^ j) ^ 2 *
      (2 * Fintype.card (Fin 4) * (((L ^ j : ℕ) : ℝ) ^ Fintype.card (Fin 4))) ≤
      q ^ 2 * ((L : ℝ) ^ j) ^ (Fintype.card (Fin 4) + 2) := by
  have hs : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast hL) j
  have he : 0 ≤ (L : ℝ) ^ 2 * α := mul_nonneg (by positivity) hα
  have e1 : ((L ^ j : ℕ) : ℝ) = (L : ℝ) ^ j := by push_cast; ring
  have e2 : ((2 * L ^ j : ℕ) : ℝ) = 2 * (L : ℝ) ^ j := by push_cast; ring
  have e3 : (L : ℝ) ^ (2 * j) = ((L : ℝ) ^ j) ^ 2 := by rw [mul_comm, pow_mul]
  rw [e1, e2, e3, Fintype.card_fin]
  generalize (L : ℝ) ^ j = s at hs ⊢
  generalize (L : ℝ) ^ 2 * α = e at he h1 hq ⊢
  have hCe : 0 ≤ Cε * e := mul_nonneg hCε he
  have hX0 : 0 ≤ Real.exp (Cε * e) - 1 := by
    have := Real.add_one_le_exp (Cε * e)
    linarith
  have hX : Real.exp (Cε * e) - 1 ≤ 2 * (Cε * e) := by
    have h := Real.abs_exp_sub_one_le (x := Cε * e) (by rw [abs_of_nonneg hCe]; exact h1)
    rwa [abs_of_nonneg hX0, abs_of_nonneg hCe] at h
  have hY0 : 0 ≤ C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e :=
    add_nonneg (mul_nonneg (mul_nonneg hC hC') hX0) (mul_nonneg (mul_nonneg (by norm_num) hCβ) he)
  have hY : C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e ≤
      e * (2 * C * C' * Cε + 40 * Cβ) := by
    have := mul_le_mul_of_nonneg_left hX (mul_nonneg hC hC')
    linarith
  have h3 : 3 * (C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e) ≤ q := by linarith
  have h4 : (3 * (C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e)) ^ 2 ≤ q ^ 2 :=
    pow_le_pow_left₀ (by linarith) h3 2
  have hY2 : 8 * (C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e) ^ 2 ≤ q ^ 2 := by
    nlinarith [h4, sq_nonneg (C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e)]
  have hs' : s ≠ 0 := hs.ne'
  calc _ = s ^ 6 * (8 * (C * C' * (Real.exp (Cε * e) - 1) + 40 * Cβ * e) ^ 2) := by
        field_simp
        push_cast
        ring
    _ ≤ s ^ 6 * q ^ 2 := mul_le_mul_of_nonneg_left hY2 (by positivity)
    _ = _ := by
        push_cast
        ring

/-- The coordinates of a basis of `𝔰𝔩(n, ℂ)` in `ℓ²` are bounded. -/
theorem exists_norm_toLp_repr_le {κ : Type*} [Fintype κ] {n : ℕ}
    (b : Module.Basis κ ℂ (tracelessSubmodule (Fin n))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : tracelessSubmodule (Fin n),
      ‖WithLp.toLp 2 ⇑(b.repr X)‖ ≤ C * ‖X‖ := by
  let Φ : tracelessSubmodule (Fin n) →ₗ[ℂ] EuclideanSpace ℂ κ :=
    (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.toLinearMap ∘ₗ b.equivFun.toLinearMap
  exact ⟨‖LinearMap.toContinuousLinearMap Φ‖, ContinuousLinearMap.opNorm_nonneg _, fun X ↦
    (LinearMap.toContinuousLinearMap Φ).le_opNorm X⟩

/-- The combinations of a basis of `𝔰𝔩(n, ℂ)` with `ℓ²` coefficients are bounded. -/
theorem exists_norm_sum_smul_le {κ : Type*} [Fintype κ] {n : ℕ}
    (b : Module.Basis κ ℂ (tracelessSubmodule (Fin n))) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ w : EuclideanSpace ℂ κ, ‖∑ i, w i • b i‖ ≤ C' * ‖w‖ := by
  let Ψ : EuclideanSpace ℂ κ →ₗ[ℂ] tracelessSubmodule (Fin n) :=
    b.equivFun.symm.toLinearMap ∘ₗ (WithLp.linearEquiv 2 ℂ (κ → ℂ)).toLinearMap
  refine ⟨‖LinearMap.toContinuousLinearMap Ψ‖, ContinuousLinearMap.opNorm_nonneg _, fun w ↦ ?_⟩
  have e : ∑ i, w i • b i = LinearMap.toContinuousLinearMap Ψ w :=
    (b.equivFun_symm_apply _).symm
  rw [e]
  exact (LinearMap.toContinuousLinearMap Ψ).le_opNorm w


open Multiscale in
/-- **One row of the straightened average on the layered class against the covariant line sums**:
given the small-field bound `H` of `eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small` at
`(ε₁, C_ε)` (`N ≥ 4`, separation `9 L ≤ ϱ`, plaquettes within `α ℓ(p)⁻²` of `1`, `L² α ≤ ε₁`), the
row of a level bond `c` of level `j` is, up to one unitary, the covariant line sum, with the error
of `norm_levelBondRow_sub_levelLineSum_sq_le_of_cast` at `θ = L^{-3j} (e^{C_ε L² α} - 1)` and
`η = d 2 L^j L² α L^{-2j}`. -/
theorem exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer {n : ℕ} [NeZero n] {L : ℕ}
    [NeZero L] {ε₁ Cε : ℝ}
    (H : ∀ (N K : ℕ) [NeZero N], 2 ≤ N →
      ∀ (W : LevelField (Fin 4) (Fin n) L N K) (j : ℕ), j ≤ K → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ 2 * ε / (L : ℝ) ^ (2 * j)) →
      (∀ l : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((W l : Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
          Fintype.card (Fin 4) * (L : ℝ) ^ j * (2 * ε / (L : ℝ) ^ (2 * j))) →
      (∀ᶠ a in 𝓝 (0 : Form (Fin 4) (Fin n) (Fin 4 → ZMod (towerSize L N (K - j + (K - (K - j)))))),
        ∀ c, straightenedIterateDefined L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) a c) ∧
      (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
        ((straightenedLinearization L N (K - j) (K - (K - j))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K j))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ W)) -
          straightenedLinearization L N (K - j) (K - (K - j)) 1).restrictScalars ℝ)) : ℝ) ≤
        ((L : ℝ) ^ j)⁻¹ ^ 3 * (Real.exp (Cε * ε) - 1))
    {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
    (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {C C' : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ X : tracelessSubmodule (Fin n),
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)‖ ≤ C * ‖X‖)
    (hC' : ∀ w : EuclideanSpace ℂ κ, ‖∑ i, w i • tracelessComplexBasis β i‖ ≤ C' * ‖w‖)
    {N K : ℕ} [NeZero N] (hN : 4 ≤ N) {k : ℕ} {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hgeom : IsMultiscaleGeometry L k Ω) (hkK : k ≤ K) {ϱ : ℝ} (hϱ : 9 * (L : ℝ) ≤ ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
        (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ))
    {o : List (Fin 4)} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U : LevelField (Fin 4) (Fin n) L N K) {α : ℝ} (hα : 0 ≤ α) (hαε : (L : ℝ) ^ 2 * α ≤ ε₁)
    (hU : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2)
    (c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω) :
    ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      ∀ v : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ → ℂ,
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr
          ((((L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) ^ Fintype.card (Fin 4)) •
          fderiv ℂ (fun a ↦ straightenedIterate L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
            (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
              (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a
            ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) 0
          (fun l ↦ ∑ i, v (((castLink (towerSize L N (K - (c.1.1.1 : ℕ) +
            (K - (K - (c.1.1.1 : ℕ))))) (towerSize L N K) l).site, l.dir), i) •
              tracelessComplexBasis β i))) -
        (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
          (levelLineSum o L c.1.1.1 (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
            (Matrix.specialUnitaryGroup.toUnitary (U l))) v c.1.1.2 c.1.2)‖ ^ 2 ≤
      (C * ((((L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) ^ Fintype.card (Fin 4)) *
          (((L : ℝ) ^ (c.1.1.1 : ℕ))⁻¹ ^ 3 * (Real.exp (Cε * ((L : ℝ) ^ 2 * α)) - 1))) * C' +
        (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ) *
          ((4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
            ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖) *
            (Fintype.card (Fin 4) * ((2 * L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) *
              ((L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (c.1.1.1 : ℕ))))) * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ 2 *
      (2 * Fintype.card (Fin 4) * (((L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) ^ Fintype.card (Fin 4))) *
      ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
            (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
        ‖euclideanField v x‖ ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, NeZero.pos n⟩⟩
  obtain ⟨⟨⟨j, y⟩, μ⟩, hlb⟩ := c
  have hjK : (j : ℕ) ≤ K := (Nat.le_of_lt_succ j.2).trans hkK
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hM4 : 4 ≤ towerSize L N (K - j) := by
    rw [towerSize_eq]
    exact hN.trans (Nat.le_mul_of_pos_left N (pow_pos (NeZero.pos L) _))
  have hy : towerCorner L N K (K - j) (towerIndex L N K (K - j) y) = y :=
    towerCorner_towerIndex_of_blockCorner (Nat.sub_le K j)
      (by rw [Nat.sub_sub_self hjK]; exact hlb.1)
  have hT2 : towerSize L N K = L ^ (j : ℕ) * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK]
  have hs0 : 0 < L ^ (j : ℕ) := pow_pos (NeZero.pos L) _
  have hℓ : 2 * (2 * L ^ (j : ℕ) - 1) < towerSize L N K := by
    rw [hT2]
    have := Nat.mul_le_mul_left (L ^ (j : ℕ)) hM4
    omega
  have hpow : (0 : ℝ) < (L : ℝ) ^ (2 * (j : ℕ)) := pow_pos hL0 _
  have hε0 : 0 ≤ (L : ℝ) ^ 2 * α := mul_nonneg (pow_nonneg (Nat.cast_nonneg L) 2) hα
  have hδ : 0 ≤ (L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (j : ℕ)) := div_nonneg hε0 hpow.le
  -- the plaquettes of the box from the layered class (as in the field `entry`)
  have hmapP : ∀ q : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) U q) =
        plaquetteHolonomy (Pi.single · 1) (Matrix.specialUnitaryGroup.toUnitary ∘ U) q :=
    fun q ↦ by simp [plaquetteHolonomy, squareHolonomy]
  have hbox : ∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      p.InCornerBox y (2 * L ^ (j : ℕ)) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (j : ℕ)) := by
    intro p hp
    have hd := torusDist_site_le_of_inCornerBox hp
    have h4 : ((Fintype.card (Fin 4) : ℕ) : ℝ) = 4 := by simp
    have h2 : (((2 * L ^ (j : ℕ) : ℕ)) : ℝ) = 2 * (L : ℝ) ^ (j : ℕ) := by push_cast; ring
    rw [h4, h2] at hd
    have hd' : torusDist p.site y ≤ (8 : ℝ) * (L : ℝ) ^ (j : ℕ) := by
      nlinarith [pow_pos hL0 (j : ℕ)]
    have key := Multiscale.norm_plaquetteHolonomy_sub_one_le_of_isLevelBond
      (A := Matrix (Fin n) (Fin n) ℂ)
      hgeom.nested hsep (NeZero.pos L) (by norm_num : (0 : ℝ) ≤ 8)
      (by linarith) (U := Matrix.specialUnitaryGroup.toUnitary ∘ U) hα
      (fun q ↦ by
        rw [← hmapP, Matrix.specialUnitaryGroup.coe_toUnitary]
        exact hU q) hlb p hd'
    rw [← hmapP, Matrix.specialUnitaryGroup.coe_toUnitary] at key
    rwa [← pow_mul, mul_comm (j : ℕ) 2] at key
  -- the fold of `U` onto the box and its axial gauge
  obtain ⟨V, hV⟩ : ∃ V : LevelField (Fin 4) (Fin n) L N K, V = stepPullback (Pi.single · 1)
      (rectFold y fun _ ↦ 2 * L ^ (j : ℕ) - 1)
      (rectFoldSign y fun _ ↦ 2 * L ^ (j : ℕ) - 1) U := ⟨_, rfl⟩
  obtain ⟨u, hWl, hWp, hVU, -, -⟩ := exists_cornerBoxFold_axialGauge
    (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) hℓ (List.nodup_finRange 4)
    (fun μ ↦ List.mem_finRange μ) y U hδ
    (fun p hp ↦ by rw [Matrix.specialUnitaryGroup.coe_toUnitary]; exact hbox p hp)
  rw [← hV] at hWl hWp hVU
  obtain ⟨g, hg⟩ : ∃ g : (Fin 4 → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup (Fin n) ℂ,
      g = u ∘ rectFold y fun _ ↦ 2 * L ^ (j : ℕ) - 1 := ⟨_, rfl⟩
  rw [← hg] at hWl hWp
  -- the small-field bound at the gauged fold
  obtain ⟨hdefW, hθW⟩ := H N K (by omega)
    (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) j hjK
    ((L : ℝ) ^ 2 * α) hε0 hαε
    (fun p ↦ by
      have := hWp p
      rw [Matrix.specialUnitaryGroup.coe_toUnitary] at this
      exact this.trans (div_le_div_of_nonneg_right (by linarith) hpow.le))
    (fun l ↦ by
      have := hWl l
      rw [Matrix.specialUnitaryGroup.coe_toUnitary] at this
      refine this.trans (le_of_eq ?_)
      push_cast
      ring)
  -- the fold agrees with `U` on the determining links of the row
  have hVU' : ∀ l₀ : LatticeLink (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
      castLink (towerSize L N K) (towerSize L N (K - j + (K - (K - j)))) l₀ ∈
        determiningLinks L N (K - j) (K - (K - j)) ⟨towerIndex L N K (K - j) y, μ⟩ →
      V l₀ = U l₀ := by
    intro l₀ hl
    obtain ⟨h1, h2⟩ := (castLink_mem_determiningLinks_iff (Nat.sub_le K j) _ l₀).1 hl
    have hj1 : ∀ κ, (l₀.site κ - y κ).val ≤ 2 * L ^ (j : ℕ) - 1 := by
      intro κ
      have h3 := val_sub_towerCorner_le_of_towerIndex (Nat.sub_le K j) (by omega)
        (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j)))
          (Fin 4)) h1 κ
      dsimp only at h3
      rw [Nat.sub_sub_self hjK, hy] at h3
      refine h3.trans ?_
      split_ifs <;> omega
    have hj2 : (l₀.site l₀.dir - y l₀.dir).val < 2 * L ^ (j : ℕ) - 1 := by
      have h3 := val_sub_towerCorner_lt_of_towerIndex (Nat.sub_le K j) (by omega)
        (⟨towerIndex L N K (K - j) y, μ⟩ : LatticeLink (Fin 4 → ZMod (towerSize L N (K - j)))
          (Fin 4)) l₀ h1 h2
      dsimp only at h3
      rw [Nat.sub_sub_self hjK, hy] at h3
      refine lt_of_lt_of_le h3 ?_
      split_ifs <;> omega
    have hl₀ : l₀ = ⟨y + fun κ ↦ (((l₀.site κ - y κ).val : ℕ) : ZMod (towerSize L N K)),
        l₀.dir⟩ := by
      refine LatticeLink.ext ?_ rfl
      funext κ
      simp
    rw [hl₀]
    exact hVU _ hj1 _ hj2
  -- the links of `U` in the gauge `g` on the box
  have hboxU : ∀ (z : Fin 4 → ZMod (towerSize L N K)) (ν : Fin 4),
      (∀ ν', (z ν' - y ν').val < 2 * L ^ (j : ℕ)) → (z ν - y ν).val + 1 < 2 * L ^ (j : ℕ) →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨z, ν⟩ :
        Matrix.specialUnitaryGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤
        Fintype.card (Fin 4) * ((2 * L ^ (j : ℕ) : ℕ) : ℝ) *
          ((L : ℝ) ^ 2 * α / (L : ℝ) ^ (2 * (j : ℕ))) := by
    intro z ν hz hzν
    have hz' : z = y + fun κ ↦ (((z κ - y κ).val : ℕ) : ZMod (towerSize L N K)) := by
      funext κ
      simp
    have hUV : U ⟨z, ν⟩ = V ⟨z, ν⟩ := by
      rw [hz']
      exact (hVU _ (fun κ ↦ by have := hz κ; omega) _ (by omega)).symm
    have e : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨z, ν⟩ =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V ⟨z, ν⟩ := by
      simp only [gaugeTransform_apply, hUV]
    rw [e]
    have := hWl ⟨z, ν⟩
    rwa [Matrix.specialUnitaryGroup.coe_toUnitary] at this
  have hR : 2 * L ^ (j : ℕ) ≤ towerSize L N K := by omega
  refine ⟨Matrix.tracelessAdjointColour β hβ hcβ
    (star (Matrix.specialUnitaryGroup.toUnitary (g (castSite (Fin 4)
      (towerSize L N (K - j + (K - (K - j)))) (towerSize L N K)
        (levelEmbedN L N (K - j + (K - (K - j))) (K - j) (towerIndex L N K (K - j) y))))) *
      Matrix.specialUnitaryGroup.toUnitary (g y)), fun v ↦ ?_⟩
  exact norm_levelBondRow_sub_levelLineSum_sq_le_of_cast β hβ hcβ hC0 hC hC'
    (Nat.add_sub_cancel' (Nat.sub_le K j)) (Nat.sub_sub_self hjK)
    (levelFieldUnits_cast_eq L N (Nat.sub_le K j)) ho ho' U V g hlb.1 μ hVU' hdefW hθW hR
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hδ) hboxU v

open Multiscale in
open scoped _root_.Matrix in
/-- **The field `near` of `IsLevelBondRows` for the rows of the straightened average on the
layered plaquette class** (`N ≥ 4`; T. Bałaban, CMP 98 (1985), 17, (137)–(147), CMP 99 (1985),
389, (3.78)–(3.81), at the averaged contour variables of CMP 109 (1987), 249, (0.10)–(0.12)):
far enough along the order of choice, for `L ≥ 2` there is `ε₁ > 0` such that for every
orthogonal basis `β` of the traceless self-adjoint matrices and every `q > 0` there is
`0 < ε₀ ≤ ε₁` such that, for a multiscale geometry separated by `ϱ L^j`, `ϱ ≥ 9 L`, and a special
unitary field whose plaquettes are within `α ℓ(p)⁻²` of `1`, `L² α ≤ ε₀`, the row of every level
bond `c` of the rows `Q = L^{4 j(c)} D` is within `q` of one unitary image of the covariant line
sums: `‖(Q v)_c - W_c (Q_j(U) v)_c‖² ≤ q² L^{6 j} ∑_{dist(x, y) ≤ 5 L^j} ‖v_x‖²`. -/
theorem eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer (n : ℕ) [NeZero n] :
    EventuallyChosenAt fun L _ _ _ ↦ ∀ [NeZero L], 2 ≤ L →
      ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
        (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint (Fin n)))
        (hβ : ∀ a a', ((β a : Matrix (Fin n) (Fin n) ℂ) * β a').trace =
          if a = a' then cβ else 0) (hcβ : cβ ≠ 0) (q : ℝ), 0 < q →
      ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ ε₁ ∧
      ∀ (N K : ℕ) [NeZero N], 4 ≤ N →
      ∀ (k : ℕ) (Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K →
      ∀ ϱ : ℝ, 9 * (L : ℝ) ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
          (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x y : ℝ)) →
      ∀ (o : List (Fin 4)), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (U : LevelField (Fin 4) (Fin n) L N K) (α : ℝ), 0 ≤ α → (L : ℝ) ^ 2 * α ≤ ε₀ →
      (∀ p : LatticePlaquette (Fin 4 → ZMod (towerSize L N K)) (Fin 4),
        ‖((plaquetteHolonomy (Pi.single · 1) U p : Matrix.specialUnitaryGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ) - 1‖ ≤ α / layerScale L k Ω p.site ^ 2) →
      ∀ (Q : Matrix (LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ℂ),
        Q = Matrix.of (fun
          (r : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω × κ)
          (p : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ) ↦
            (L : ℂ) ^ (4 * (r.1.1.1.1 : ℕ)) *
            (tracelessComplexBasis β).repr (fderiv ℂ (fun a ↦
              straightenedIterate L N (K - (r.1.1.1.1 : ℕ)) (K - (K - (r.1.1.1.1 : ℕ)))
                (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (r.1.1.1.1 : ℕ)))
                  (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U))
                  a ⟨towerIndex L N K (K - (r.1.1.1.1 : ℕ)) r.1.1.1.2, r.1.1.2⟩) 0
              (Pi.single (castLink (towerSize L N K)
                (towerSize L N (K - (r.1.1.1.1 : ℕ) + (K - (K - (r.1.1.1.1 : ℕ)))))
                  ⟨p.1.1, p.1.2⟩) (tracelessComplexBasis β p.2))) r.2) →
      ∀ c : LevelBond (univ : Finset (Fin 4 → ZMod (towerSize L N K))) L k Ω,
        ∃ Wc : unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
          ∀ v : ((Fin 4 → ZMod (towerSize L N K)) × Fin 4) × κ → ℂ,
          ‖WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) -
              (Wc : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
                (WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
                  Matrix.tracelessAdjointColour β hβ hcβ
                    (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ v) (c, i)))‖ ^ 2 ≤
            q ^ 2 * ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card (Fin 4) + 2) *
              ∑ x ∈ univ.filter (fun x : (Fin 4 → ZMod (towerSize L N K)) × Fin 4 ↦
                ((SimpleGraph.addCayley (Set.range fun μ : Fin 4 ↦
                  (Pi.single μ 1 : Fin 4 → ZMod (towerSize L N K)))).dist x.1 c.1.1.2 : ℝ) ≤
                    (Fintype.card (Fin 4) + 1) * (L : ℝ) ^ (c.1.1.1 : ℕ)),
                ‖euclideanField v x‖ ^ 2 := by
  refine (eventuallyChosenAt_exists_rowDerivative_sub_flat_of_small n).mono
    fun L 𝔭 εᵥ _ h ↦ ?_
  intro hinst hL
  obtain ⟨ε₁, Cε, hε₁, hCε, H⟩ := @h hinst hL
  refine ⟨ε₁, hε₁, fun {κ} _ _ cβ β hβ hcβ q hq ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := exists_norm_toLp_repr_le (tracelessComplexBasis β)
  obtain ⟨C', hC'0, hC'⟩ := exists_norm_sum_smul_le (tracelessComplexBasis β)
  have hCβ : 0 ≤ 4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
      ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖ := by positivity
  have hA : 0 ≤ 3 * (2 * C * C' * Cε + 40 * (4 * ∑ i, ∑ i', ‖cβ‖⁻¹ * Fintype.card (Fin n) *
      ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ * ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖)) :=
    mul_nonneg (by norm_num) (add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0)
      hC'0) hCε) (mul_nonneg (by norm_num) hCβ))
  have hA1 : (0 : ℝ) < 3 * (2 * C * C' * Cε + 40 * (4 * ∑ i, ∑ i', ‖cβ‖⁻¹ *
      Fintype.card (Fin n) * ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖)) + 1 := by linarith
  have hCε1 : (0 : ℝ) < Cε + 1 := by linarith
  refine ⟨min ε₁ (min (1 / (Cε + 1)) (q / (3 * (2 * C * C' * Cε + 40 * (4 * ∑ i, ∑ i',
      ‖cβ‖⁻¹ * Fintype.card (Fin n) * ‖(β i : Matrix (Fin n) (Fin n) ℂ)‖ *
        ‖(β i' : Matrix (Fin n) (Fin n) ℂ)‖)) + 1))), lt_min hε₁ (lt_min (one_div_pos.2 hCε1)
      (div_pos hq hA1)), min_le_left _ _, ?_⟩
  intro N K _ hN k Ω hgeom hkK ϱ hϱ hsep o ho ho' U α hα hαε hU Q hQ c
  have hε' : (L : ℝ) ^ 2 * α ≤ ε₁ := hαε.trans (min_le_left _ _)
  obtain ⟨Wc, hW⟩ := exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer H β hβ hcβ
    hC0 hC hC' hN hgeom hkK hϱ hsep ho ho' U hα hε' hU c
  refine ⟨Wc, fun v ↦ ?_⟩
  have e1 : WithLp.toLp 2 (fun i ↦ (Q *ᵥ v) (c, i)) = WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr
      ((((L ^ (c.1.1.1 : ℕ) : ℕ) : ℝ) ^ Fintype.card (Fin 4)) •
        fderiv ℂ (fun a ↦ straightenedIterate L N (K - (c.1.1.1 : ℕ)) (K - (K - (c.1.1.1 : ℕ)))
          (cast (levelFieldUnits_cast_eq L N (Nat.sub_le K (c.1.1.1 : ℕ)))
            (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)) a
          ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) 0
        (fun l ↦ ∑ i, v (((castLink (towerSize L N (K - (c.1.1.1 : ℕ) +
          (K - (K - (c.1.1.1 : ℕ))))) (towerSize L N K) l).site, l.dir), i) •
            tracelessComplexBasis β i))) := by
    congr 1
    funext i
    rw [levelBond_mulVec_apply_eq_fderiv_straightenedIterate (tracelessComplexBasis β)
      (Unitary.toUnits ∘ (Matrix.specialUnitaryGroup.toUnitary (n := Fin n)) ∘ U)
      (fun r ↦ (L : ℂ) ^ (4 * (r.1.1.1 : ℕ))) Q hQ v c i, LinearMapClass.map_smul_of_tower,
      Finsupp.smul_apply, Complex.real_smul, Fintype.card_fin]
    push_cast
    ring
  have e2 : WithLp.toLp 2 (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
      Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ
        v) (c, i)) = levelLineSum o L c.1.1.1 (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ
          (Matrix.specialUnitaryGroup.toUnitary (U l))) v c.1.1.2 c.1.2 := by
    have h : (fun i ↦ (levelLineSumMatrix univ o L k Ω (fun l ↦
        Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l))) *ᵥ
          v) (c, i)) = fun i ↦ levelLineSum o L c.1.1.1 (fun l ↦
            Matrix.tracelessAdjointColour β hβ hcβ (Matrix.specialUnitaryGroup.toUnitary (U l)))
              v c.1.1.2 c.1.2 i :=
      funext fun i ↦ levelLineSumMatrix_mulVec _ _ _ _ _ _ v (c, i)
    rw [h]
  rw [e1, e2]
  refine (hW v).trans (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ ↦ sq_nonneg _))
  exact near_constant_le (NeZero.pos L) hC0 hC'0 hCε hCβ hα
    ((mul_le_mul_of_nonneg_left (hαε.trans ((min_le_right _ _).trans (min_le_left _ _))) hCε).trans
      (by rw [mul_one_div]; exact div_le_one_of_le₀ (by linarith) hCε1.le))
    ((mul_le_mul_of_nonneg_right (hαε.trans ((min_le_right _ _).trans (min_le_right _ _)))
      hA1.le).trans (le_of_eq (div_mul_cancel₀ q hA1.ne')))

end LatticeGauge

/-- info:
'LatticeGauge.card_filter_mem_determiningLinks_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.card_filter_mem_determiningLinks_le

/-- info:
'LatticeGauge.filter_mem_determiningLinks_subset_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.filter_mem_determiningLinks_subset_ball

/-- info:
'LatticeGauge.mem_determiningLinks_add_nsmul_single' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.mem_determiningLinks_add_nsmul_single

/-- info:
'LatticeGauge.norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_sq_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_sq_le

/-- info:
'LatticeGauge.norm_levelBondRow_sub_levelLineSum_sq_le_of_cast' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_levelBondRow_sub_levelLineSum_sq_le_of_cast

/-- info:
'LatticeGauge.near_constant_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.near_constant_le

/-- info:
'LatticeGauge.exists_norm_toLp_repr_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_toLp_repr_le

/-- info:
'LatticeGauge.exists_norm_sum_smul_le' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_sum_smul_le

/-- info:
'LatticeGauge.exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_levelBondRow_sub_levelLineSum_sq_le_of_layer

/-- info:
'LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eventuallyChosenAt_norm_levelBondRow_sub_levelLineSum_le_of_layer
