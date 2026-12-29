/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumMajorant

/-!
# Bałaban's inequalities (142) along the tower

On the tower of tori, a link `c` of level `i ≤ K` carries, for a function `f ≥ 0` on the links of
the finest torus, Bałaban's two majorants of `j = K - i` blockings (T. Bałaban, CMP 98 (1985), 17,
(139)–(146)):

* the flat average `Q_j f (c) = L^{-(d+1) j} ∑_{x ∈ B^j(c₋)} ∑_{t < L^j} f(x + t e_μ, μ)`
  (`Multiscale.blockLineSum` at the corner `towerCorner c.site`, CMP 95 (1.11) iterated);
* the support majorant `Q_j'' f (c) = L^{-d j} ∑_{b ∈ B^j(c₋) ∪ B^j(c₊)} f(b)` (141), with the
  inverse block volume as weight (`blockPairSum (towerIndex L N K i)`).

One step from level `i + 1` to level `i` acts by `Q = L⁻¹ torusLineAverage` and
`Q'' = L^{-d} blockPairSum (torusBlockIndex …)` (140). With these weights the carrier proves, on
functions `f ≥ 0` in the place of the print's `|A|`, the inequalities that the print uses for
(143)–(146) (extract D.md:271–311); each line gives the printed sentence, then the statement:

* (142), D.md:281, `Q''Q_j''|A| ≤ 2dQ_{j+1}''|A|`: `blockPairSum_towerPairMajorant_le`,
  `Q'' Q_j'' ≤ 2 d Q_{j+1}''` (the first inequality of (142) is the triangle inequality);
* D.md:295, `QQ_j''|A| ≤ 2Q_{j+1}''|A|`: `torusLineAverage_towerPairMajorant_le`,
  `Q Q_j'' ≤ 2 Q_{j+1}''`;
* D.md:295, `Q''Q_j|A| ≤ Q_{j+1}''|A|`: `blockPairSum_towerLineMajorant_le`, `Q'' Q_j ≤ Q_{j+1}''`;
* D.md:271, "A composition of `k` operators `Q` is the operator `Q_k`":
  `torusLineAverage_towerLineMajorant`, `Q Q_j = Q_{j+1}` (the flat composition);
* no printed sentence (the base of the induction): `towerLineMajorant_self`, `Q_0 f = f`;
* (146), D.md:311, its second inequality `Q_k|A| + 2C₁'α₀Q_k''|A| ≤ (1 + 2C₁'α₀)Q_k''|A|`:
  `towerLineMajorant_le_towerPairMajorant`, `Q_j ≤ Q_j''`;
* no printed sentence (a form of the carrier): `sum_sq_towerPairMajorant_le`, `Q_j''` in `L²`,
  `∑_c (Q_j'' f)² ≤ 4 d² L^{-d j} ∑_b f²` (Schur).
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L] [NeZero N]

section Tower

/-! ### Counting the fibres and the nesting of the supports -/

/-- **Counting the fibres**: `∑_{a ∈ S} f (g a) ≤ C ∑_{Q} f` for `f ≥ 0`, if `g` maps `S` into `Q`
with fibres of at most `C` elements. -/
theorem sum_comp_le_mul_sum_filter {α β : Type*} [Fintype β] [DecidableEq β] {S : Finset α}
    {g : α → β} {Q : β → Prop} [DecidablePred Q] {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) {C : ℕ}
    (hQ : ∀ a ∈ S, Q (g a)) (hC : ∀ b, (S.filter (g · = b)).card ≤ C) :
    ∑ a ∈ S, f (g a) ≤ C * ∑ b ∈ univ.filter Q, f b := by
  rw [← sum_fiberwise_of_maps_to (t := univ.filter Q) (g := g)
    (fun a ha ↦ mem_filter.2 ⟨mem_univ _, hQ a ha⟩), mul_sum]
  refine sum_le_sum fun b _ ↦ ?_
  calc ∑ a ∈ S with g a = b, f (g a) = ∑ a ∈ S with g a = b, f b :=
        sum_congr rfl fun a ha ↦ by rw [(mem_filter.1 ha).2]
    _ = (S.filter (g · = b)).card * f b := by rw [sum_const, nsmul_eq_mul]
    _ ≤ C * f b := mul_le_mul_of_nonneg_right (by exact_mod_cast hC b) (hf b)

/-- **Counting the fibres into a support sum**: `∑_{a ∈ S} f (g a) ≤ C · blockPairSum π f c` for
`f ≥ 0`, if every `g a` has both ends in the blocks of the ends of `c` and the fibres of `g` on `S`
have at most `C` elements. -/
theorem sum_comp_le_mul_blockPairSum {m n : ℕ} [NeZero m] (π : (ι → ZMod m) → ι → ZMod n)
    {α : Type*} {S : Finset α} {g : α → LatticeLink (ι → ZMod m) ι}
    {f : LatticeLink (ι → ZMod m) ι → ℝ} (hf : ∀ b, 0 ≤ f b) {c : LatticeLink (ι → ZMod n) ι}
    {C : ℕ}
    (hS : ∀ a ∈ S, π (g a).site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
      π ((g a).site + Pi.single (g a).dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    (hC : ∀ b, (S.filter (g · = b)).card ≤ C) :
    ∑ a ∈ S, f (g a) ≤ C * blockPairSum π f c := by
  rw [blockPairSum_apply]
  exact sum_comp_le_mul_sum_filter hf hS hC

/-- **A sum of support sums under a support sum**: `∑_{a ∈ S} blockPairSum π' f (h a) ≤
C · blockPairSum π f c` for `f ≥ 0`, if every link in the support of some `h a` lies in the
support of `c` and every link lies in the supports of at most `C` of the `h a`. -/
theorem sum_blockPairSum_le_mul_blockPairSum {m n n' : ℕ} [NeZero m]
    (π : (ι → ZMod m) → ι → ZMod n) (π' : (ι → ZMod m) → ι → ZMod n') {α : Type*}
    {S : Finset α} (h : α → LatticeLink (ι → ZMod n') ι) {f : LatticeLink (ι → ZMod m) ι → ℝ}
    (hf : ∀ b, 0 ≤ f b) {c : LatticeLink (ι → ZMod n) ι} {C : ℕ}
    (hS : ∀ a ∈ S, ∀ b : LatticeLink (ι → ZMod m) ι,
      π' b.site ∈ ({(h a).site, (h a).site + Pi.single (h a).dir 1} : Finset _) →
      π' (b.site + Pi.single b.dir 1) ∈
        ({(h a).site, (h a).site + Pi.single (h a).dir 1} : Finset _) →
      π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _))
    (hC : ∀ b : LatticeLink (ι → ZMod m) ι, (S.filter fun a ↦
      π' b.site ∈ ({(h a).site, (h a).site + Pi.single (h a).dir 1} : Finset _) ∧
        π' (b.site + Pi.single b.dir 1) ∈
          ({(h a).site, (h a).site + Pi.single (h a).dir 1} : Finset _)).card ≤ C) :
    ∑ a ∈ S, blockPairSum π' f (h a) ≤ C * blockPairSum π f c := by
  simp only [blockPairSum_apply π']
  rw [sum_sigma']
  refine sum_comp_le_mul_blockPairSum π hf (fun x hx ↦ ?_) fun b ↦ ?_
  · obtain ⟨hx1, hx2⟩ := mem_sigma.1 hx
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hx2
    exact hS x.1 hx1 x.2 h1 h2
  · refine (card_le_card_of_injOn Sigma.fst (fun x hx ↦ ?_) fun x hx y hy hxy ↦ ?_).trans (hC b)
    · obtain ⟨hxS, hxb⟩ := mem_filter.1 (mem_coe.1 hx)
      subst hxb
      obtain ⟨hx1, hx2⟩ := mem_sigma.1 hxS
      exact mem_coe.2 (mem_filter.2 ⟨hx1, (mem_filter.1 hx2).2⟩)
    · exact Sigma.ext hxy (heq_of_eq ((mem_filter.1 (mem_coe.1 hx)).2.trans
        (mem_filter.1 (mem_coe.1 hy)).2.symm))

omit [Fintype ι] in
/-- **A straight line of at most `L^{k-i}` steps** from a fine site stays in its block of level `i`
or in the next one along `μ`. -/
theorem towerIndex_add_nsmul_single_eq_or {k i : ℕ} (hik : i ≤ k)
    (x : ι → ZMod (towerSize L N k)) (μ : ι) {t : ℕ} (ht : t ≤ L ^ (k - i)) :
    towerIndex L N k i (x + t • Pi.single μ 1) = towerIndex L N k i x ∨
      towerIndex L N k i (x + t • Pi.single μ 1) = towerIndex L N k i x + Pi.single μ 1 := by
  have hT : towerSize L N k = L ^ (k - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hik]
  refine eq_or_eq_add_single_of_add_mod_div (pow_pos (NeZero.pos L) _) (v := (x μ).val) ht ?_
    rfl fun ν hν ↦ ?_
  · rw [← hT]
    simp only [towerIndex, Pi.add_apply, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply,
      Pi.single_eq_same, mul_one]
    rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]
  · simp only [towerIndex, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hν, smul_zero,
      add_zero]

omit [Fintype ι] in
/-- **A step of the finest torus moves the site of level `m` by at most one step.** -/
theorem towerIndex_add_single_eq_or {k m : ℕ} (hm : m ≤ k) (x : ι → ZMod (towerSize L N k))
    (μ : ι) :
    towerIndex L N k m (x + Pi.single μ 1) = towerIndex L N k m x ∨
      towerIndex L N k m (x + Pi.single μ 1) = towerIndex L N k m x + Pi.single μ 1 := by
  have h := towerIndex_add_nsmul_single_eq_or hm x μ (t := 1) (pow_pos (NeZero.pos L) _)
  rwa [one_smul] at h

omit [NeZero L] [NeZero N] [Fintype ι] in
/-- **Whether a step along `μ` leaves the block of level `m` depends on the `μ`-coordinate
only**: a step along `ν ≠ μ` before it does not change it. -/
theorem towerIndex_add_single_add_single_eq_iff {k : ℕ} (m : ℕ) (x : ι → ZMod (towerSize L N k))
    {μ ν : ι} (h : ν ≠ μ) :
    towerIndex L N k m (x + Pi.single ν 1 + Pi.single μ 1) =
        towerIndex L N k m (x + Pi.single ν 1) ↔
      towerIndex L N k m (x + Pi.single μ 1) = towerIndex L N k m x := by
  simp only [funext_iff, towerIndex, Pi.add_apply]
  refine forall_congr' fun μ' ↦ ?_
  by_cases h1 : μ' = μ
  · subst h1
    simp [Pi.single_eq_of_ne h.symm]
  · simp [Pi.single_eq_of_ne h1]

/-- **The supports are nested**: if the ends `s`, `s + e_μ` of a link of level `i + 1` lie in the
blocks of the ends of the link `c` of level `i`, every fine site whose site of level `i + 1` is `s`
or `s + e_μ` has its site of level `i` at an end of `c`. -/
theorem towerIndex_mem_pair_of_succ {i : ℕ} (hi : i < K)
    {c : LatticeLink (ι → ZMod (towerSize L N i)) ι} {s : ι → ZMod (towerSize L N (i + 1))}
    {μ : ι}
    (hs : torusBlockIndex L (towerSize L N i) s ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))))
    (hs' : torusBlockIndex L (towerSize L N i) (s + Pi.single μ 1) ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))))
    {y : ι → ZMod (towerSize L N K)}
    (hy : towerIndex L N K (i + 1) y ∈
      ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L N (i + 1))))) :
    towerIndex L N K i y ∈
      ({c.site, c.site + Pi.single c.dir 1} : Finset (ι → ZMod (towerSize L N i))) := by
  rw [← torusBlockIndex_towerIndex_succ (Nat.succ_le_of_lt hi) y]
  rcases mem_insert.1 hy with h | h
  · rw [h]
    exact hs
  · rw [mem_singleton.1 h]
    exact hs'

/-- **A sum of line sums under a support sum**: for `f ≥ 0` and links `c'` of level `k ≤ K`,
`∑_{c' ∈ S} blockLineSum_{K-k} f (c') ≤ L^{K-k} · blockPairSum π f c`, if every link in the
support of some `c' ∈ S` lies in the support of `c`: each fine link lies on at most `L^{K-k}`
of the lines. -/
theorem sum_blockLineSum_le_mul_blockPairSum {n : ℕ}
    (π : (ι → ZMod (towerSize L N K)) → ι → ZMod n) {k : ℕ} (hk : k ≤ K)
    {S : Finset (LatticeLink (ι → ZMod (towerSize L N k)) ι)}
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    {c : LatticeLink (ι → ZMod n) ι}
    (hS : ∀ c' ∈ S, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      towerIndex L N K k b.site ∈ ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      towerIndex L N K k (b.site + Pi.single b.dir 1) ∈
        ({c'.site, c'.site + Pi.single c'.dir 1} : Finset _) →
      π b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        π (b.site + Pi.single b.dir 1) ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _)) :
    ∑ c' ∈ S, Multiscale.blockLineSum L (K - k) (fun μ x ↦ f ⟨x, μ⟩) c'.dir
        (towerCorner L N K k c'.site) ≤
      ((L ^ (K - k) : ℕ) : ℝ) * blockPairSum π f c := by
  simp only [Multiscale.blockLineSum]
  rw [sum_sigma', ← sum_product']
  refine sum_comp_le_mul_blockPairSum π hf (fun x hx ↦ ?_) fun b ↦ ?_
  · obtain ⟨hx1, hx2⟩ := mem_product.1 hx
    obtain ⟨hc', hxc⟩ := mem_sigma.1 hx1
    have ht := mem_range.1 hx2
    have hidx : towerIndex L N K k x.1.2 = x.1.1.site := towerCorner_injective hk
      ((blockCorner_eq_towerCorner_towerIndex hk _).symm.trans (mem_filter.1 hxc).2)
    have h3 := towerIndex_add_nsmul_single_eq_or hk x.1.2 x.1.1.dir ht.le
    have h4 := towerIndex_add_nsmul_single_eq_or hk x.1.2 x.1.1.dir (Nat.succ_le_of_lt ht)
    rw [hidx] at h3 h4
    rw [succ_nsmul, ← add_assoc] at h4
    exact hS x.1.1 hc' _ (mem_insert.2 (h3.imp id mem_singleton.2))
      (mem_insert.2 (h4.imp id mem_singleton.2))
  · refine (card_le_card_of_injOn (fun x ↦ x.2) (t := range (L ^ (K - k)))
      (fun x hx ↦ ?_) ?_).trans (card_range _).le
    · exact mem_coe.2 (mem_product.1 (mem_filter.1 (mem_coe.1 hx)).1).2
    · rintro ⟨⟨⟨xs, xd⟩, xx⟩, xt⟩ hx ⟨⟨⟨ys, yd⟩, yx⟩, yt⟩ hy hxy
      obtain ⟨hxS, hxb⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨hyS, hyb⟩ := mem_filter.1 (mem_coe.1 hy)
      have ht : xt = yt := hxy
      subst ht
      have hd : xd = yd := (LatticeLink.mk.inj (hxb.trans hyb.symm)).2
      subst hd
      have hxx : xx = yx := add_right_cancel (LatticeLink.mk.inj (hxb.trans hyb.symm)).1
      subst hxx
      have hcx := (mem_filter.1 (mem_sigma.1 (mem_product.1 hxS).1).2).2
      have hcy := (mem_filter.1 (mem_sigma.1 (mem_product.1 hyS).1).2).2
      have hs : xs = ys := towerCorner_injective hk (hcx.symm.trans hcy)
      subst hs
      rfl

/-! ### Bałaban's inequalities -/

/-- **`Q_0 f = f`**: no blocking. -/
theorem towerLineMajorant_self (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
    (c : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - K)))⁻¹ *
      Multiscale.blockLineSum L (K - K) (fun μ x ↦ f ⟨x, μ⟩) c.dir
        (towerCorner L N K K c.site) = f c := by
  have h0 : ∀ x : ι → ZMod (towerSize L N K), Multiscale.blockCorner L 0 x = x := fun x ↦
    funext fun μ ↦ by simp [Multiscale.blockCorner]
  rw [Nat.sub_self, mul_zero, pow_zero, inv_one, one_mul, towerCorner_self, Multiscale.blockLineSum]
  simp only [h0, pow_zero, range_one, sum_singleton, zero_smul, add_zero, filter_eq', mem_univ,
    ite_true]

/-- **The flat composition** `Q Q_j = Q_{j+1}` (CMP 95 (1.11) iterated): one line average of
the level `i + 1` averages of `f` is the level `i` average. -/
theorem torusLineAverage_towerLineMajorant {i : ℕ} (hi : i < K)
    (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N i)
        (fun c' : LatticeLink (ι → ZMod (L * towerSize L N i)) ι ↦
          ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - (i + 1))))⁻¹ *
            Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ f ⟨x, μ⟩) c'.dir
              (towerCorner L N K (i + 1) c'.site)) c =
      ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
        Multiscale.blockLineSum L (K - i) (fun μ x ↦ f ⟨x, μ⟩) c.dir
          (towerCorner L N K i c.site) := by
  have hterm (p : ι → Fin L) (t : ℕ) :
      Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ f ⟨x, μ⟩) c.dir
          (towerCorner L N K (i + 1) (torusBlockSite L (towerSize L N i) c.site p) +
            (t * L ^ (K - (i + 1))) • Pi.single c.dir 1) =
        Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ f ⟨x, μ⟩) c.dir
          (towerCorner L N K (i + 1)
            (torusBlockSite L (towerSize L N i) c.site p + t • Pi.single c.dir 1)) :=
    congrArg (Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ f ⟨x, μ⟩) c.dir)
      (towerCorner_add_nsmul_single (L := L) (N := N) (K := K) (Nat.succ_le_of_lt hi)
        (torusBlockSite L (towerSize L N i) c.site p) c.dir t).symm
  have hdvd : L ^ (K - (i + 1) + 1) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (by omega)) N
  rw [Abelian.torusLineAverage_eq_sum, show K - i = K - (i + 1) + 1 by omega,
    Multiscale.blockLineSum_succ_eq (NeZero.pos L) hdvd]
  simp only [sum_filter_blockCorner_succ_eq_sum_torusBlockSite hi, Finset.mul_sum, hterm]
  conv_rhs => rw [Finset.sum_comm]
  have hw (X : ℝ) : (L : ℝ)⁻¹ * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
      (((L : ℝ) ^ ((Fintype.card ι + 1) * (K - (i + 1))))⁻¹ * X)) =
        ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - (i + 1) + 1)))⁻¹ * X := by
    ring
  exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun t _ ↦ hw _

/-- **(142), first inequality**: `Q'' Q_j'' ≤ 2 d Q_{j+1}''` on `f ≥ 0`. -/
theorem blockPairSum_towerPairMajorant_le {i : ℕ} (hi : i < K)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L (towerSize L N i))
        (fun c' : LatticeLink (ι → ZMod (L * towerSize L N i)) ι ↦
          ((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (i + 1)) f c') c ≤
      2 * Fintype.card ι * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        blockPairSum (towerIndex L N K i) f c) := by
  have hK : Fintype.card ι * (K - i) = Fintype.card ι + Fintype.card ι * (K - (i + 1)) := by
    rw [show K - i = K - (i + 1) + 1 by omega]
    ring
  rw [blockPairSum_apply (torusBlockIndex L (towerSize L N i))]
  calc _ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ * (((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
        (((2 * Fintype.card ι : ℕ) : ℝ) * blockPairSum (towerIndex L N K i) f c)) := by
        refine mul_le_mul_of_nonneg_left ((mul_sum _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
        refine sum_blockPairSum_le_mul_blockPairSum _ (towerIndex L N K (i + 1))
          (fun c' : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι ↦ c') hf
          (fun c' hc' b h3 h4 ↦ ?_) fun b ↦ ?_
        · obtain ⟨-, h1, h2⟩ := mem_filter.1 hc'
          exact ⟨towerIndex_mem_pair_of_succ hi h1 h2 h3, towerIndex_mem_pair_of_succ hi h1 h2 h4⟩
        · refine (card_le_card_of_injOn
            (fun c' : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι ↦
              (c'.dir, decide (c'.site = towerIndex L N K (i + 1) b.site)))
            (t := (univ : Finset (ι × Bool))) (fun _ _ ↦ mem_coe.2 (mem_univ _)) ?_).trans ?_
          · rintro ⟨xs, xd⟩ hx ⟨ys, yd⟩ hy hxy
            have hzx := (mem_filter.1 (mem_coe.1 hx)).2.1
            have hzy := (mem_filter.1 (mem_coe.1 hy)).2.1
            have hd : xd = yd := (Prod.mk.inj hxy).1
            subst hd
            have hiff := decide_eq_decide.1 (Prod.mk.inj hxy).2
            refine LatticeLink.ext ?_ rfl
            by_cases hxz : xs = towerIndex L N K (i + 1) b.site
            · exact hxz.trans (hiff.1 hxz).symm
            · have hyz : ¬ ys = towerIndex L N K (i + 1) b.site := fun h ↦ hxz (hiff.2 h)
              have h1 := mem_singleton.1 ((mem_insert.1 hzx).resolve_left fun h ↦ hxz h.symm)
              have h2 := mem_singleton.1 ((mem_insert.1 hzy).resolve_left fun h ↦ hyz h.symm)
              exact add_right_cancel (h1.symm.trans h2)
          · rw [card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]
    _ = _ := by
        rw [hK, pow_add, mul_inv]
        push_cast
        ring

/-- **`Q Q_j'' ≤ 2 Q_{j+1}''`** on `f ≥ 0` (CMP 98, after (144)). -/
theorem torusLineAverage_towerPairMajorant_le {i : ℕ} (hi : i < K)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (L : ℝ)⁻¹ * Abelian.torusLineAverage L (towerSize L N i)
        (fun c' : LatticeLink (ι → ZMod (L * towerSize L N i)) ι ↦
          ((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
            blockPairSum (towerIndex L N K (i + 1)) f c') c ≤
      2 * (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) f c) := by
  have hK : Fintype.card ι * (K - i) = Fintype.card ι + Fintype.card ι * (K - (i + 1)) := by
    rw [show K - i = K - (i + 1) + 1 by omega]
    ring
  rw [Abelian.torusLineAverage_eq_sum]
  calc _ ≤ (L : ℝ)⁻¹ * (((L : ℝ) ^ Fintype.card ι)⁻¹ *
        (((L : ℝ) ^ (Fintype.card ι * (K - (i + 1))))⁻¹ *
          (((2 * L : ℕ) : ℝ) * blockPairSum (towerIndex L N K i) f c))) := by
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
        · refine (card_le_card_of_injOn
            (fun x : (ι → Fin L) × ℕ ↦ (decide (torusBlockSite L (towerSize L N i) c.site x.1 +
              x.2 • Pi.single c.dir 1 = towerIndex L N K (i + 1) b.site), x.2))
            (t := (univ : Finset Bool) ×ˢ range L) (fun x hx ↦ ?_) ?_).trans ?_
          · exact mem_coe.2 (mem_product.2
              ⟨mem_univ _, (mem_product.1 (mem_filter.1 (mem_coe.1 hx)).1).2⟩)
          · rintro ⟨xp, xt⟩ hx ⟨yp, yt⟩ hy hxy
            have hzx := (mem_filter.1 (mem_coe.1 hx)).2.1
            have hzy := (mem_filter.1 (mem_coe.1 hy)).2.1
            have ht : xt = yt := (Prod.mk.inj hxy).2
            subst ht
            have hiff := decide_eq_decide.1 (Prod.mk.inj hxy).1
            have hsite : torusBlockSite L (towerSize L N i) c.site xp + xt • Pi.single c.dir 1 =
                torusBlockSite L (towerSize L N i) c.site yp + xt • Pi.single c.dir 1 := by
              by_cases hxz : torusBlockSite L (towerSize L N i) c.site xp +
                  xt • Pi.single c.dir 1 = towerIndex L N K (i + 1) b.site
              · exact hxz.trans (hiff.1 hxz).symm
              · have hyz : ¬ torusBlockSite L (towerSize L N i) c.site yp +
                    xt • Pi.single c.dir 1 = towerIndex L N K (i + 1) b.site :=
                  fun h ↦ hxz (hiff.2 h)
                have h1 := mem_singleton.1 ((mem_insert.1 hzx).resolve_left fun h ↦ hxz h.symm)
                have h2 := mem_singleton.1 ((mem_insert.1 hzy).resolve_left fun h ↦ hyz h.symm)
                exact add_right_cancel (G := ι → ZMod (towerSize L N (i + 1))) (h1.symm.trans h2)
            have hp := congrArg (torusBlockPos L (towerSize L N i)) (add_right_cancel hsite)
            rw [torusBlockPos_torusBlockSite, torusBlockPos_torusBlockSite] at hp
            rw [hp]
          · rw [card_product, card_univ, Fintype.card_bool, card_range]
    _ = _ := by
        have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
        rw [hK, pow_add, mul_inv]
        push_cast
        field_simp

/-- **`Q'' Q_j ≤ Q_{j+1}''`** on `f ≥ 0` (CMP 98, after (144)). -/
theorem blockPairSum_towerLineMajorant_le {i : ℕ} (hi : i < K)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ Fintype.card ι)⁻¹ * blockPairSum (torusBlockIndex L (towerSize L N i))
        (fun c' : LatticeLink (ι → ZMod (L * towerSize L N i)) ι ↦
          ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - (i + 1))))⁻¹ *
            Multiscale.blockLineSum L (K - (i + 1)) (fun μ x ↦ f ⟨x, μ⟩) c'.dir
              (towerCorner L N K (i + 1) c'.site)) c ≤
      ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) f c := by
  have hK : Fintype.card ι * (K - i) = Fintype.card ι + Fintype.card ι * (K - (i + 1)) := by
    rw [show K - i = K - (i + 1) + 1 by omega]
    ring
  rw [blockPairSum_apply (torusBlockIndex L (towerSize L N i))]
  calc _ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        (((L : ℝ) ^ ((Fintype.card ι + 1) * (K - (i + 1))))⁻¹ *
          (((L ^ (K - (i + 1)) : ℕ) : ℝ) * blockPairSum (towerIndex L N K i) f c)) := by
        refine mul_le_mul_of_nonneg_left ((mul_sum _ _ _).symm.le.trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))) (by positivity)
        refine sum_blockLineSum_le_mul_blockPairSum _ (Nat.succ_le_of_lt hi) hf
          fun c' hc' b h3 h4 ↦ ?_
        obtain ⟨-, h1, h2⟩ := mem_filter.1 hc'
        exact ⟨towerIndex_mem_pair_of_succ hi h1 h2 h3, towerIndex_mem_pair_of_succ hi h1 h2 h4⟩
    _ = _ := by
        have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
        rw [hK, pow_add, mul_inv]
        push_cast
        field_simp
        ring

/-- **`Q_j ≤ Q_j''`** on `f ≥ 0` (CMP 98, (146)): each fine link of the two blocks lies on at most
`L^j` of the lines of the block, `j = K - i`. -/
theorem towerLineMajorant_le_towerPairMajorant {i : ℕ} (hi : i ≤ K)
    {f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ} (hf : ∀ b, 0 ≤ f b)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    ((L : ℝ) ^ ((Fintype.card ι + 1) * (K - i)))⁻¹ *
        Multiscale.blockLineSum L (K - i) (fun μ x ↦ f ⟨x, μ⟩) c.dir
          (towerCorner L N K i c.site) ≤
      ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) f c := by
  have h := sum_blockLineSum_le_mul_blockPairSum (towerIndex L N K i) hi hf (S := {c}) (c := c)
    fun c' hc' b h3 h4 ↦ by
      rw [mem_singleton.1 hc'] at h3 h4
      exact ⟨h3, h4⟩
  rw [sum_singleton] at h
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_of_eq ?_)
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [show (Fintype.card ι + 1) * (K - i) = Fintype.card ι * (K - i) + (K - i) by ring, pow_add,
    mul_inv]
  push_cast
  field_simp

/-- **The support majorant in `L²`** (CMP 98 (141), the Schur test): for every `f`,
`∑_c (Q_j'' f (c))² ≤ 4 d² L^{-d j} ∑_b f(b)²`, `Q_j'' f = L^{-d j} blockPairSum f`, `j = K - i`.
The two blocks of `c` carry at most `2 d L^{d j}` links and every fine link lies in the two blocks
of at most `2 d` links `c`. -/
theorem sum_sq_towerPairMajorant_le {i : ℕ} (hi : i ≤ K)
    (f : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ) :
    ∑ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) f c) ^ 2 ≤
      4 * (Fintype.card ι : ℝ) ^ 2 * ((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
        ∑ b, f b ^ 2 := by
  classical
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hm0 : 0 < (L : ℝ) ^ (Fintype.card ι * (K - i)) := by positivity
  -- the row counts
  have hrow (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      ((univ.filter (fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
        towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _))).card : ℝ) ≤
        2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * (K - i)) := by
    rw [natCast_card_filter]
    have hpt (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        (if towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _) then (1 : ℝ) else 0) ≤
        (if towerIndex L N K i (b.site + 0) = c.site then 1 else 0) +
          (if towerIndex L N K i (b.site + 0) = c.site + Pi.single c.dir 1 then 1 else 0) := by
      rw [add_zero]
      by_cases h : towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
          towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
            ({c.site, c.site + Pi.single c.dir 1} : Finset _)
      · rw [ite_eq_left h]
        rcases mem_insert.1 h.1 with h1 | h1
        · rw [ite_eq_left h1]
          split_ifs <;> norm_num
        · rw [mem_singleton] at h1
          rw [ite_eq_left h1]
          split_ifs <;> norm_num
      · rw [ite_eq_right h]
        split_ifs <;> norm_num
    refine (sum_le_sum fun b _ ↦ hpt b).trans (le_of_eq ?_)
    have e (z : ι → ZMod (towerSize L N i)) : ∑ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (if towerIndex L N K i (b.site + 0) = z then (1 : ℝ) else 0) =
          Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * (K - i)) := by
      rw [Fintype.sum_equiv LatticeLink.equivProd
        (fun b : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦
          if towerIndex L N K i (b.site + 0) = z then (1 : ℝ) else 0)
        (fun p ↦ if towerIndex L N K i (p.1 + 0) = z then (1 : ℝ) else 0) fun l ↦ rfl,
        Fintype.sum_prod_type, sum_comm]
      simp only [sum_ite_towerIndex_add_eq hi, sum_const, card_univ, nsmul_eq_mul, mul_one]
    rw [sum_add_distrib, e, e]
    ring
  -- the column counts
  have hcol (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ((univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦
        towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _))).card : ℝ) ≤ 2 * Fintype.card ι := by
    have hsub : univ.filter (fun c : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦
        towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _)) ⊆
        (univ : Finset (ι × Bool)).image (fun p ↦ (⟨towerIndex L N K i b.site -
          (if p.2 then Pi.single p.1 1 else 0), p.1⟩ : LatticeLink _ ι)) := by
      intro c hc
      obtain ⟨cs, cd⟩ := c
      rw [mem_filter] at hc
      rw [mem_image]
      rcases mem_insert.1 hc.2.1 with h | h
      · exact ⟨(cd, false), mem_univ _, by simp [h]⟩
      · rw [mem_singleton] at h
        exact ⟨(cd, true), mem_univ _, by simp [h]⟩
    have := card_le_card hsub
    have h2 := card_image_le (s := (univ : Finset (ι × Bool))) (f := fun p ↦
      (⟨towerIndex L N K i b.site - (if p.2 then Pi.single p.1 1 else 0), p.1⟩ : LatticeLink _ ι))
    rw [card_univ, Fintype.card_prod, Fintype.card_bool] at h2
    have h3 := this.trans h2
    exact_mod_cast (show _ ≤ 2 * Fintype.card ι by omega)
  -- Cauchy–Schwarz on each row
  have hcs (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      blockPairSum (towerIndex L N K i) f c ^ 2 ≤
        2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * (K - i)) *
          ∑ b, (if towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
            towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
              ({c.site, c.site + Pi.single c.dir 1} : Finset _) then f b ^ 2 else 0) := by
    rw [blockPairSum_apply, ← sum_filter]
    exact sq_sum_le_card_mul_sum_sq.trans
      (mul_le_mul_of_nonneg_right (hrow c) (sum_nonneg fun b _ ↦ sq_nonneg _))
  -- the swap
  have hswap : ∑ c : LatticeLink (ι → ZMod (towerSize L N i)) ι, ∑ b,
      (if towerIndex L N K i b.site ∈ ({c.site, c.site + Pi.single c.dir 1} : Finset _) ∧
        towerIndex L N K i (b.site + Pi.single b.dir 1) ∈
          ({c.site, c.site + Pi.single c.dir 1} : Finset _) then f b ^ 2 else 0) ≤
      2 * Fintype.card ι * ∑ b, f b ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun b _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hcol b) (sq_nonneg _)
  calc ∑ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ * blockPairSum (towerIndex L N K i) f c) ^ 2
      = (((L : ℝ) ^ (Fintype.card ι * (K - i))) ^ 2)⁻¹ *
          ∑ c, blockPairSum (towerIndex L N K i) f c ^ 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun c _ ↦ by rw [mul_pow, inv_pow]
    _ ≤ (((L : ℝ) ^ (Fintype.card ι * (K - i))) ^ 2)⁻¹ *
          (2 * Fintype.card ι * (L : ℝ) ^ (Fintype.card ι * (K - i)) *
            (2 * Fintype.card ι * ∑ b, f b ^ 2)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (sum_le_sum fun c _ ↦ hcs c).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hswap (by positivity)
    _ = _ := by
        field_simp
        ring

end Tower

end LatticeGauge
