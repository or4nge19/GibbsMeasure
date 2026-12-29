/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ChamberChain
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ExtendByZero
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.SigmaGaussian
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Substitution
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.ChainTrace

/-!
# The fermion Gaussian of a torus cut along a chain of its cylinder

A torus `T` (with `π : X →+ T` onto with kernel `ℤ (s_{N+1} - s₀)`) is cut along a chain
`s₀, …, s_{N+1}` of points of its cylinder `X`, at the levels `a_j = h(s_j) + o_j` with offsets
`o_j` (`o_{N+1} = o₀`, the levels increasing). Its chamber sites with spins are the chamber sites
with spins of the standard blocks `2 o_j < key < 2 (H_j + o_{j+1})`, `H_j = h(s_{j+1} - s_j)`
(`chainBlockSite`, `chainSiteEquiv`, from `torusChamberEquiv`). A matrix `D` on the torus chamber
sites with spins whose entries vanish unless the sites are read from chamber sites whose keys
differ by at most `2` (`IsChainLocal`; the chamber Dirac matrix, whose bonds move the key by at
most `2`) is, after the relabeling, **block-diagonal plus crossing entries at the cuts**
(`reindex_chainSiteEquiv`): the blocks are the entries between sites of one block with keys at
most `2` apart (`chainBlockMatrix`), and the crossing entries at the cut `c` (the level `a_{c+1}`)
join the sites of key `2 o - 1` and `2 o + 1` around the level, `o` its offset, read in the block
`c` (`chainLow`) and in the next block (`chainHigh`). This needs levels at least `3` apart, so
that the crossing pairs (keys `2 a_{c+1} - 1` and `2 a_c + 1` relative to the blocks) are not pairs
of one block. The crossing modes of a cut (`chainMode`) depend on its offset: for a coordinate
direction, the site walls (offset `0`) and the link walls (an odd offset) alternate. When the
height has finite fibres, the chamber sites of a key and of a block are finitely many
(`finite_keySite`, `finite_chainBlockSite`).

Hence **the Gaussian Berezin integral of the torus, with insertions `X_j` of any parity in the
blocks, is a
transfer-matrix sum over the blocks** (`berezin_exp_gaussianForm_chain`): the subsets `I_c` of the
crossing modes at the cuts, the crossing coefficients, the closing parity, and the Berezin
integrals of the blocks, with their insertions, between the crossing generators of the modes of the
cuts below and above them ([LP1] `eq:slab-trace` for the fermion part, through
`ExteriorAlgebra.berezin_exp_add_mul_sigmaCycle`). The insertion of the block `j` is placed on the
torus by extension by zero along its sites (`chainProj`;
`ExteriorAlgebra.berezin_exp_gaussianForm_mul_list_prod_extendByZero`).
-/

@[expose] public section

open Finset Matrix

namespace AffineSignedPerm

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} {Sp : Type*}

/-! ### The sites of the blocks and of the cuts -/

section Sites

variable (h m Sp) in
/-- **The chamber sites with spins of the standard block between the levels `o` and `H`.** -/
abbrev chainBlockSite (o H : ℤ) : Type _ :=
  {z : (X × SignedPerm (Fin (n + 1))) × Sp // z.1 ∈ stdChamberBlock h m o H}

variable (h m Sp) in
/-- **The chamber sites with spins of key `k`** (`k = 2 o - 1` below the level `o`, `k = 2 o + 1`
above it). -/
abbrev keySite (k : ℤ) : Type _ :=
  {z : (X × SignedPerm (Fin (n + 1))) × Sp // chamberKey h m z.1 = k}

variable (h m Sp) in
/-- **The crossing modes at the level `o`**: a chamber site with spin of key `2 o - 1` below it
and one of key `2 o + 1` above it. -/
abbrev chainMode (o : ℤ) : Type _ :=
  keySite h m Sp (2 * o - 1) ×ₗ keySite h m Sp (2 * o + 1)

variable (π : X →+ T) {N : ℕ} (s : Fin (N + 1 + 1) → X) (o : Fin (N + 1 + 1) → ℤ)

/-- The heights of the slabs of the chain. -/
abbrev chainHeight (j : Fin (N + 1)) : ℤ := h (s j.succ - s j.castSucc)

omit [AddCommGroup T] in
/-- The levels of a chain increase: the block `j` has a positive height between its levels. -/
theorem lt_chainHeight_add {s : Fin (N + 1 + 1) → X} {o : Fin (N + 1 + 1) → ℤ}
    (hmono : StrictMono fun j ↦ h (s j) + o j) (c : Fin (N + 1)) :
    o c.castSucc < chainHeight (h := h) s c + o c.succ := by
  have := hmono (Fin.castSucc_lt_succ (i := c))
  simp only [chainHeight, map_sub] at this ⊢
  omega

variable (hm : m ⬝ᵥ m ∣ 2) (hsurj : Function.Surjective π)
  (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (N + 1)) - s 0))
  (hπ : π (s (Fin.last (N + 1)) - s 0) = 0) (hP : 0 < h (s (Fin.last (N + 1)) - s 0))
  (ho : o (Fin.last (N + 1)) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)

/-- **The torus chamber sites with spins as the chamber sites with spins of the blocks.** -/
noncomputable def chainSiteEquiv :
    (T × SignedPerm (Fin (n + 1))) × Sp ≃
      Σ j : Fin (N + 1), chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)
    :=
  ((torusChamberEquiv π s o hm hsurj hker hπ hP ho hmono).prodCongr (Equiv.refl Sp)).trans
    ((Equiv.sigmaProdDistrib _ Sp).trans
      (Equiv.sigmaCongrRight fun _ ↦ Equiv.prodSubtypeFstEquivSubtypeProd.symm))

theorem chainSiteEquiv_symm_apply (q : Σ j : Fin (N + 1),
    chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) :
    (chainSiteEquiv π s o hm hsurj hker hπ hP ho hmono).symm q =
      (chamberProj π (s q.1.castSucc) q.2.1.1, q.2.1.2) :=
  rfl

include hm hsurj hker hπ hP ho hmono in
/-- **The torus projection is injective on each block of a chain**: `chainSiteEquiv` is a
bijection (the witness for the injectivity of the placements of the block insertions). -/
theorem injOn_chamberProj_stdChamberBlock (j : Fin (N + 1)) :
    Set.InjOn (chamberProj π (s j.castSucc))
      (stdChamberBlock h m (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) := by
  intro x hx y hy hxy
  have h1 := (chainSiteEquiv (Sp := Unit) π s o hm hsurj hker hπ hP ho hmono).symm.injective
    (a₁ := ⟨j, ⟨(x, ()), hx⟩⟩) (a₂ := ⟨j, ⟨(y, ()), hy⟩⟩) (by
      rw [chainSiteEquiv_symm_apply, chainSiteEquiv_symm_apply]
      exact congrArg (·, ()) hxy)
  exact congrArg (fun z ↦ z.1.1) (eq_of_heq (Sigma.mk.inj h1).2)

omit [AddCommGroup T] in
/-- The cuts are read at the same torus points from below and from above. -/
theorem π_s_castSucc_finRotate {T : Type*} [AddCommGroup T] {π : X →+ T}
    (hπ : π (s (Fin.last (N + 1)) - s 0) = 0) (c : Fin (N + 1)) :
    π (s (finRotate (N + 1) c).castSucc) = π (s c.succ) := by
  rw [CubicalCochain.castSucc_finRotate_eq]
  split_ifs with hc
  · rw [hc]
    rw [map_sub] at hπ
    exact (sub_eq_zero.1 hπ).symm
  · rfl

end Sites

/-! ### The chamber sites of a key and of a block are finitely many -/

section Finiteness

variable [Finite Sp]

/-- **The chamber sites with spins of a key are finitely many** when the height has finite fibres
(witness for the `Fintype (keySite …)` data of the chain bridge). -/
theorem finite_keySite (hm : m ⬝ᵥ m ∣ 2) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (k : ℤ) :
    Finite (keySite h m Sp k) := by
  have hA : (h ⁻¹' {(k - 1) / 2} ∪ h ⁻¹' {(k + 1) / 2}).Finite := (hfin _).union (hfin _)
  suffices hf : {z : (X × SignedPerm (Fin (n + 1))) × Sp | chamberKey h m z.1 = k}.Finite from
    hf.to_subtype
  refine (((hA.prod
    (Set.finite_univ (α := SignedPerm (Fin (n + 1))))).prod (Set.finite_univ (α := Sp))).subset
    fun z hz ↦ ?_)
  change chamberKey h m z.1 = k at hz
  rcases leadSign_inv_smul_eq_one_or hm z.1.2 with hs | hs <;>
  · simp only [chamberKey, hs] at hz
    refine ⟨⟨?_, Set.mem_univ _⟩, Set.mem_univ _⟩
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff]
    omega

/-- **The chamber sites with spins of a block are finitely many** when the height has finite
fibres (witness for the `Fintype (chainBlockSite …)` data of the chain bridge). -/
theorem finite_chainBlockSite (hm : m ⬝ᵥ m ∣ 2) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite)
    (o H : ℤ) : Finite (chainBlockSite h m Sp o H) := by
  have hA : (⋃ t ∈ Set.Icc o H, h ⁻¹' {t}).Finite :=
    (Set.finite_Icc o H).biUnion fun t _ ↦ hfin t
  suffices hf : {z : (X × SignedPerm (Fin (n + 1))) × Sp | z.1 ∈ stdChamberBlock h m o H}.Finite from
    hf.to_subtype
  refine (((hA.prod
    (Set.finite_univ (α := SignedPerm (Fin (n + 1))))).prod (Set.finite_univ (α := Sp))).subset
    fun z hz ↦ ?_)
  obtain ⟨h1, h2⟩ := hz
  refine ⟨⟨Set.mem_biUnion (x := h z.1.1) ?_ (Set.mem_singleton _), Set.mem_univ _⟩,
    Set.mem_univ _⟩
  rcases leadSign_inv_smul_eq_one_or hm z.1.2 with hs | hs <;>
  · simp only [chamberKey, hs] at h1 h2
    exact ⟨by omega, by omega⟩

end Finiteness

/-! ### Block-diagonal plus crossing -/

section Matrix

variable {R : Type*} [CommRing R]

variable (h m π) in
/-- **Locality along the chain** of a matrix on the torus chamber sites with spins: its entries
vanish unless the sites are read from chamber sites whose keys differ by at most `2`. -/
def IsChainLocal (π : X →+ T) (D : Matrix ((T × SignedPerm (Fin (n + 1))) × Sp)
    ((T × SignedPerm (Fin (n + 1))) × Sp) R) : Prop :=
  ∀ (v : X) (x : X × SignedPerm (Fin (n + 1))) (σ : Sp) (d' : T × SignedPerm (Fin (n + 1)))
    (τ : Sp), D (chamberProj π v x, σ) (d', τ) ≠ 0 →
      ∃ y, chamberProj π v y = d' ∧ |chamberKey h m y - chamberKey h m x| ≤ 2

variable (π : X →+ T) {N : ℕ} (s : Fin (N + 1 + 1) → X) (o : Fin (N + 1 + 1) → ℤ)

/-- **The torus chamber site with spin of a chamber site with spin of the block `j`.** -/
def chainProj (j : Fin (N + 1))
    (a : chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) :
    (T × SignedPerm (Fin (n + 1))) × Sp :=
  (chamberProj π (s j.castSucc) a.1.1, a.1.2)

/-- **The block matrix of the block `j`**: the entries between sites of the block with keys at
most `2` apart. -/
def chainBlockMatrix (D : Matrix ((T × SignedPerm (Fin (n + 1))) × Sp)
    ((T × SignedPerm (Fin (n + 1))) × Sp) R) (j : Fin (N + 1)) :
    Matrix (chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ))
      (chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) R :=
  Matrix.of fun a b ↦ if |chamberKey h m b.1.1 - chamberKey h m a.1.1| ≤ 2 then
    D (chainProj π s o j a) (chainProj π s o j b) else 0

variable {s o}

/-- **The site of key `2 o' - 1` below the upper level of a slab, read in the slab**: a slab from
the level `o` to the level `H = h v + o'`, the site translated by `v`. -/
def slabLow {o o' H : ℤ} (v : X) (hH : H = h v + o') (hgap : o < H)
    (z : keySite h m Sp (2 * o' - 1)) : chainBlockSite h m Sp o H :=
  ⟨((z.1.1.1 + v, z.1.1.2), z.1.2), by
    have hk := chamberKey_translate (h := h) (m := m) z.1.1 v
    have hz := z.2
    refine ⟨?_, ?_⟩ <;> rw [hk] <;> omega⟩

/-- **The site of key `2 o + 1` above the lower level `o` of a slab.** -/
def slabHigh {o H : ℤ} (hgap : o < H) (z : keySite h m Sp (2 * o + 1)) :
    chainBlockSite h m Sp o H :=
  ⟨z.1, by
    have hz := z.2
    exact ⟨by omega, by omega⟩⟩

/-- **The site of key `2 o - 1` below the cut `c`, read in the block `c`**: `o` the offset of the
level `a_{c+1}`, written as the offset of the lower level of the next block. -/
def chainLow (ho : o (Fin.last (N + 1)) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)
    (c : Fin (N + 1)) (z : keySite h m Sp (2 * o (finRotate (N + 1) c).castSucc - 1)) :
    chainBlockSite h m Sp (o c.castSucc) (chainHeight (h := h) s c + o c.succ) :=
  slabLow (s c.succ - s c.castSucc)
    (by rw [CubicalCochain.apply_succ_eq_apply_castSucc_finRotate ho c])
    (lt_chainHeight_add hmono c)
    z

/-- **The site of key `2 o + 1` above a cut, read in the block `k` above it**: `o` the offset of
the lower level of `k`. -/
def chainHigh (hmono : StrictMono fun j ↦ h (s j) + o j) (k : Fin (N + 1))
    (z : keySite h m Sp (2 * o k.castSucc + 1)) :
    chainBlockSite h m Sp (o k.castSucc) (chainHeight (h := h) s k + o k.succ) :=
  slabHigh (lt_chainHeight_add hmono k) z

/-- **A sum over an injective family of indicator terms** is the value at the target if it is
hit, `0` otherwise. -/
theorem _root_.Finset.sum_ite_eq_of_injective {P α M : Type*} [Fintype P] [DecidableEq α]
    [AddCommMonoid M] {φ : P → α} (hφ : Function.Injective φ) (G : α → M) (t : α) :
    ∑ p, (if φ p = t then G (φ p) else 0) = if t ∈ Set.range φ then G t else 0 := by
  classical
  by_cases ht : t ∈ Set.range φ
  · obtain ⟨p₀, rfl⟩ := ht
    rw [ite_eq_left (Set.mem_range_self p₀), Finset.sum_eq_single p₀]
    · rw [ite_eq_left rfl]
    · intro p _ hp
      rw [ite_eq_right fun h ↦ hp (hφ h)]
    · simp
  · rw [ite_eq_right ht]
    exact Finset.sum_eq_zero fun p _ ↦ ite_eq_right fun h ↦ ht ⟨p, h⟩

variable (hm : m ⬝ᵥ m ∣ 2) (hsurj : Function.Surjective π)
  (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (N + 1)) - s 0))
  (hπ : π (s (Fin.last (N + 1)) - s 0) = 0) (hP : 0 < h (s (Fin.last (N + 1)) - s 0))
  (ho : o (Fin.last (N + 1)) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)

/-- **The crossing pair of the mode `μ` at the cut `c`**: the site of key `2 o - 1` below the cut
in the block `c` and the site of key `2 o + 1` above it in the next block. -/
def chainUp (c : Fin (N + 1)) (μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc)) :
    (Σₗ j, chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) ×
      (Σₗ j, chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) :=
  (toLex ⟨c, chainLow ho hmono c (ofLex μ).1⟩,
    toLex ⟨finRotate (N + 1) c, chainHigh hmono (finRotate (N + 1) c) (ofLex μ).2⟩)

theorem chainUp_injective :
    Function.Injective fun p : Σ c : Fin (N + 1),
        chainMode h m Sp (o (finRotate (N + 1) c).castSucc) ↦ chainUp ho hmono p.1 p.2 := by
  rintro ⟨c, μ⟩ ⟨c', μ'⟩ hcμ
  simp only [chainUp, Prod.mk.injEq] at hcμ
  obtain ⟨h1, h2⟩ := hcμ
  obtain ⟨rfl, h1'⟩ := Sigma.mk.inj_iff.1 (toLex.injective h1)
  have hl := congrArg Subtype.val (eq_of_heq h1')
  have hu := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 (toLex.injective h2)).2)
  simp only [chainLow, slabLow, Prod.mk.injEq, add_left_inj] at hl
  simp only [chainHigh, slabHigh] at hu
  have hz : (ofLex μ).1 = (ofLex μ').1 :=
    Subtype.ext (Prod.ext (Prod.ext hl.1.1 hl.1.2) hl.2)
  have hw : (ofLex μ).2 = (ofLex μ').2 := Subtype.ext hu
  exact Sigma.ext rfl (heq_of_eq (ofLex.injective (Prod.ext hz hw)))

omit [AddCommGroup T] in
theorem chamberKey_sub (x : X × SignedPerm (Fin (n + 1))) (v : X) :
    chamberKey h m (x.1 - v, x.2) = chamberKey h m x - 2 * h v := by
  have := chamberKey_translate (h := h) (m := m) x (-v)
  rw [← sub_eq_add_neg, map_neg] at this
  rw [this]
  ring

include hm hsurj hker hπ hP in
/-- **The classification of the nonzero entries along the chain**: an entry of a local matrix
between two block sites is an entry of one block with keys at most `2` apart, or a crossing pair
of a cut, upwards or downwards. -/
theorem chain_classify {D : Matrix ((T × SignedPerm (Fin (n + 1))) × Sp)
      ((T × SignedPerm (Fin (n + 1))) × Sp) R} (hloc : IsChainLocal h m π D)
    (A B : Σₗ j, chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ))
    (hG : D (chainProj π s o (ofLex A).1 (ofLex A).2)
      (chainProj π s o (ofLex B).1 (ofLex B).2) ≠ 0) :
    ((ofLex A).1 = (ofLex B).1 ∧
        |chamberKey h m (ofLex B).2.1.1 - chamberKey h m (ofLex A).2.1.1| ≤ 2) ∨
      (A, B) ∈ Set.range (fun p : Σ c : Fin (N + 1),
        chainMode h m Sp (o (finRotate (N + 1) c).castSucc) ↦ chainUp ho hmono p.1 p.2) ∨
      (B, A) ∈ Set.range (fun p : Σ c : Fin (N + 1),
        chainMode h m Sp (o (finRotate (N + 1) c).castSucc) ↦ chainUp ho hmono p.1 p.2) := by
  obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective A
  obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective B
  simp only [ofLex_toLex] at hG ⊢
  obtain ⟨y, hy, hky⟩ := hloc (s j.castSucc) a.1.1 a.1.2 _ b.1.2 hG
  have ha := a.2
  have hb := b.2
  have hodd := chamberKey_ne_two_mul (h := h) hm y
  have hj := lt_chainHeight_add hmono j
  simp only [stdChamberBlock, Set.mem_ofPred_eq, chainHeight] at ha hb hj
  -- every candidate representative of the torus site of `b` is `b`
  have huniq : ∀ (j' : Fin (N + 1)) (y' : X × SignedPerm (Fin (n + 1))),
      y' ∈ stdChamberBlock h m (o j'.castSucc) (h (s j'.succ - s j'.castSucc) + o j'.succ) →
      chamberProj π (s j'.castSucc) y' = chamberProj π (s k.castSucc) b.1.1 →
      j' = k ∧ y' = b.1.1 := by
    intro j' y' hy'1 hy'2
    have hu := existsUnique_chamberProj (h := h) (m := m) π s o hm hsurj hker hπ hP
      ho hmono (chamberProj π (s k.castSucc) b.1.1)
    have h1 := hu.unique (y₁ := ⟨j', y'⟩) (y₂ := ⟨k, b.1.1⟩) ⟨hy'1, hy'2⟩ ⟨b.2, rfl⟩
    exact ⟨(Sigma.mk.inj_iff.1 h1).1, eq_of_heq (Sigma.mk.inj_iff.1 h1).2⟩
  rcases lt_or_ge (2 * o j.castSucc) (chamberKey h m y) with hy0 | hy0
  · rcases lt_or_ge (chamberKey h m y) (2 * (h (s j.succ - s j.castSucc) + o j.succ))
      with hy1 | hy1
    · -- the same block
      obtain ⟨rfl, rfl⟩ := huniq j y ⟨hy0, hy1⟩ hy
      exact Or.inl ⟨rfl, hky⟩
    · -- upwards across the cut `j`
      have hky' := abs_le.1 hky
      have hyk : chamberKey h m y = 2 * (h (s j.succ - s j.castSucc) + o j.succ) + 1 := by
        have := hodd (h (s j.succ - s j.castSucc) + o j.succ)
        omega
      have hak : chamberKey h m a.1.1 = 2 * (h (s j.succ - s j.castSucc) + o j.succ) - 1 := by
        have := chamberKey_ne_two_mul (h := h) hm a.1.1 (h (s j.succ - s j.castSucc) + o j.succ)
        omega
      have hoj := CubicalCochain.apply_succ_eq_apply_castSucc_finRotate ho j
      set v := s j.succ - s j.castSucc
      obtain ⟨rfl, hb1⟩ := huniq (finRotate (N + 1) j) (y.1 - v, y.2)
        (by
          have := chamberKey_sub (h := h) (m := m) y v
          have h1 := lt_chainHeight_add hmono (finRotate (N + 1) j)
          simp only [chainHeight] at h1
          exact ⟨by omega, by omega⟩)
        (by
          rw [← hy]
          simp only [chamberProj, map_add, map_sub, Prod.mk.injEq, and_true,
            π_s_castSucc_finRotate s hπ j, v]
          abel)
      refine Or.inr (Or.inl ⟨⟨j, toLex (⟨((a.1.1.1 - v, a.1.1.2), a.1.2), by
        rw [chamberKey_sub]; omega⟩, ⟨((y.1 - v, y.2), b.1.2), by
        rw [chamberKey_sub]; omega⟩)⟩, ?_⟩)
      simp only [chainUp, ofLex_toLex, Prod.mk.injEq]
      refine ⟨congrArg toLex (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))),
        congrArg toLex (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_)))⟩
      · simp only [chainLow, slabLow, sub_add_cancel, v]
      · simp only [chainHigh, slabHigh]
        rw [hb1]
  · -- downwards across the cut below `j`
    have hky' := abs_le.1 hky
    have hyk : chamberKey h m y = 2 * o j.castSucc - 1 := by
      have := hodd (o j.castSucc)
      have := hodd (o j.castSucc - 1)
      omega
    have hak : chamberKey h m a.1.1 = 2 * o j.castSucc + 1 := by omega
    set c := (finRotate (N + 1)).symm j
    have hcj : finRotate (N + 1) c = j := Equiv.apply_symm_apply _ _
    have hoc := CubicalCochain.apply_succ_eq_apply_castSucc_finRotate ho c
    rw [hcj] at hoc
    set v := s c.succ - s c.castSucc
    obtain ⟨rfl, hb1⟩ := huniq c (y.1 + v, y.2)
      (by
        have := chamberKey_translate (h := h) (m := m) y v
        have h1 := lt_chainHeight_add hmono c
        have hv : h v = h (s c.succ - s c.castSucc) := rfl
        simp only [chainHeight] at h1
        exact ⟨by omega, by omega⟩)
      (by
        rw [← hy]
        have h2 := π_s_castSucc_finRotate s hπ c
        rw [hcj] at h2
        simp only [chamberProj, map_add, map_sub, Prod.mk.injEq, and_true, v]
        rw [h2]
        abel)
    refine Or.inr (Or.inr ⟨⟨c, toLex (⟨(y, b.1.2), by rw [hcj]; exact hyk⟩,
      ⟨a.1, by rw [hcj]; exact hak⟩)⟩, ?_⟩)
    simp only [chainUp, ofLex_toLex, Prod.mk.injEq]
    refine ⟨congrArg toLex (Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))), ?_⟩
    · simp only [chainLow, slabLow]
      change ((y.1 + v, y.2), _) = _
      rw [hb1]
    · have key : ∀ (k' : Fin (N + 1)) (hk : k' = j)
          (hak' : chamberKey h m a.1.1 = 2 * o k'.castSucc + 1),
          (toLex ⟨k', chainHigh hmono k' ⟨a.1, hak'⟩⟩ : Σₗ j, chainBlockSite h m Sp
            (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) = toLex ⟨j, a⟩ := by
        rintro k' rfl _
        rfl
      exact key _ hcj _

omit [AddCommGroup T] in
/-- The keys of a crossing pair: `2 a_{c+1} - 1` below the cut, in the block `c`, and `2 o + 1`
above it, `o` the lower offset of the next block. -/
theorem chainUp_keys (c : Fin (N + 1)) (μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc)) :
    chamberKey h m (ofLex (chainUp ho hmono c μ).1).2.1.1 =
        2 * (chainHeight (h := h) s (ofLex (chainUp ho hmono c μ).1).1 +
          o (ofLex (chainUp ho hmono c μ).1).1.succ) - 1 ∧
      chamberKey h m (ofLex (chainUp ho hmono c μ).2).2.1.1 =
        2 * o (ofLex (chainUp ho hmono c μ).2).1.castSucc + 1 := by
  refine ⟨?_, (ofLex μ).2.2⟩
  have := chamberKey_translate (h := h) (m := m) (ofLex μ).1.1.1 (s c.succ - s c.castSucc)
  have hz := (ofLex μ).1.2
  have hoc := CubicalCochain.apply_succ_eq_apply_castSucc_finRotate ho c
  simp only [chainUp, chainLow, slabLow, ofLex_toLex, chainHeight] at this ⊢
  rw [this, hz, ← hoc]
  ring

variable (s o) in
/-- **The entry of a matrix between two block sites.** -/
def chainEntry (D : Matrix ((T × SignedPerm (Fin (n + 1))) × Sp)
    ((T × SignedPerm (Fin (n + 1))) × Sp) R)
    (A B : Σₗ j, chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) :
    R :=
  D (chainProj π s o (ofLex A).1 (ofLex A).2) (chainProj π s o (ofLex B).1 (ofLex B).2)

include hm hsurj hker hπ hP in
/-- **A local matrix along the chain is block-diagonal plus crossing entries at the cuts**: after
the relabeling of the torus chamber sites with spins as the sites of the blocks, it is the
block-diagonal matrix of the blocks (`chainBlockMatrix`) plus, at each cut `c` and for each
crossing pair `μ` (a site of key `2 o - 1` below the cut, one of key `2 o + 1` above it, `o` the
offset of the cut), the entries between the two sites of the pair (`chainUp`), for levels at least
`3` apart. -/
theorem reindex_chainSiteEquiv [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
    [∀ k, Fintype (keySite h m Sp k)]
    {D : Matrix ((T × SignedPerm (Fin (n + 1))) × Sp)
      ((T × SignedPerm (Fin (n + 1))) × Sp) R} (hloc : IsChainLocal h m π D)
    (hH3 : ∀ c, 3 ≤ chainHeight (h := h) s c + o c.succ - o c.castSucc) :
    Matrix.reindex ((chainSiteEquiv π s o hm hsurj hker hπ hP ho hmono).trans toLex)
        ((chainSiteEquiv π s o hm hsurj hker hπ hP ho hmono).trans toLex) D =
      (Matrix.of fun A B : Σₗ j, chainBlockSite h m Sp (o j.castSucc)
          (chainHeight (h := h) s j + o j.succ) ↦
          Matrix.blockDiagonal' (chainBlockMatrix π s o D) (ofLex A) (ofLex B)) +
        ∑ c, ∑ μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc),
          (chainEntry π s o D (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2 •
              Matrix.single (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2 (1 : R) +
            chainEntry π s o D (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1 •
              Matrix.single (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1 (1 : R)) := by
  classical
  ext A B
  set up := fun p : Σ c : Fin (N + 1), chainMode h m Sp (o (finRotate (N + 1) c).castSucc) ↦
    chainUp ho hmono p.1 p.2 with hup
  have hinj : Function.Injective up := chainUp_injective ho hmono
  have hinj' : Function.Injective (Prod.swap ∘ up) := Prod.swap_injective.comp hinj
  set G := fun t : (Σₗ j, chainBlockSite h m Sp (o j.castSucc)
      (chainHeight (h := h) s j + o j.succ)) ×
    (Σₗ j, chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ)) ↦
      chainEntry π s o D t.1 t.2
  -- the crossing sums
  have hcross : (∑ c, ∑ μ : chainMode h m Sp (o (finRotate (N + 1) c).castSucc),
      (chainEntry π s o D (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2 •
          Matrix.single (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2 (1 : R) +
        chainEntry π s o D (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1 •
          Matrix.single (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1 (1 : R))) A B =
      (if (A, B) ∈ Set.range up then G (A, B) else 0) +
        (if (A, B) ∈ Set.range (Prod.swap ∘ up) then G (A, B) else 0) := by
    simp only [Matrix.sum_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [← Fintype.sum_sigma' (fun c μ ↦ (if (chainUp ho hmono c μ).1 = A ∧
        (chainUp ho hmono c μ).2 = B then chainEntry π s o D (chainUp ho hmono c μ).1
          (chainUp ho hmono c μ).2 else 0) + (if (chainUp ho hmono c μ).2 = A ∧
        (chainUp ho hmono c μ).1 = B then chainEntry π s o D (chainUp ho hmono c μ).2
          (chainUp ho hmono c μ).1 else 0)), Finset.sum_add_distrib,
      ← Finset.sum_ite_eq_of_injective hinj G (A, B),
      ← Finset.sum_ite_eq_of_injective hinj' G (A, B)]
    congr 1
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [up, G, Prod.ext_iff]
    · refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp only [up, G, Function.comp_apply, Prod.swap, Prod.ext_iff]
  -- the block term
  have hblock : Matrix.blockDiagonal' (chainBlockMatrix π s o D) (ofLex A) (ofLex B) =
      if (ofLex A).1 = (ofLex B).1 ∧
        |chamberKey h m (ofLex B).2.1.1 - chamberKey h m (ofLex A).2.1.1| ≤ 2 then G (A, B)
      else 0 := by
    obtain ⟨⟨j, a⟩, rfl⟩ := toLex.surjective A
    obtain ⟨⟨k, b⟩, rfl⟩ := toLex.surjective B
    simp only [ofLex_toLex]
    rw [Matrix.blockDiagonal'_apply']
    by_cases hjk : j = k
    · subst hjk
      simp only [dite_true, cast_eq, chainBlockMatrix, Matrix.of_apply, true_and, G, chainEntry,
        ofLex_toLex]
    · simp only [hjk, dite_false, false_and, ite_false]
  change G (A, B) = _
  rw [Matrix.add_apply, Matrix.of_apply, hblock]
  have hsum := congrArg (fun z : R ↦
    (if (ofLex A).1 = (ofLex B).1 ∧
        |chamberKey h m (ofLex B).2.1.1 - chamberKey h m (ofLex A).2.1.1| ≤ 2 then G (A, B)
      else 0) + z) hcross.symm
  refine Eq.trans ?_ (by
    convert hsum using 1
    all_goals congr! 8 <;> first | rfl | exact Subsingleton.elim _ _)
  -- the three cases are exclusive, and exhaust the nonzero entries
  by_cases hG : G (A, B) = 0
  · simp [hG]
  have hcl := chain_classify π hm hsurj hker hπ hP ho hmono hloc A B hG
  have hUp : ∀ {A B}, (A, B) ∈ Set.range up →
      chamberKey h m (ofLex A).2.1.1 =
          2 * (chainHeight (h := h) s (ofLex A).1 + o (ofLex A).1.succ) - 1 ∧
        chamberKey h m (ofLex B).2.1.1 = 2 * o (ofLex B).1.castSucc + 1 := by
    rintro A B ⟨⟨c, μ⟩, hcμ⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hcμ
    exact chainUp_keys ho hmono c μ
  have hswap : (A, B) ∈ Set.range (Prod.swap ∘ up) ↔ (B, A) ∈ Set.range up := by
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, by rw [← Prod.swap_swap (up p), show Prod.swap (up p) = (A, B) from hp]; rfl⟩
    · rintro ⟨p, hp⟩
      exact ⟨p, by simp only [Function.comp_apply, hp, Prod.swap_prod_mk]⟩
  simp only [hswap]
  rcases hcl with hb | hu | hd
  · have hnu : (A, B) ∉ Set.range up := fun hu ↦ by
      obtain ⟨h1, h2⟩ := hUp hu
      have := hH3 (ofLex A).1
      have := hb.2
      rw [h1, h2, ← hb.1, abs_le] at this
      omega
    have hnd : (B, A) ∉ Set.range up := fun hd ↦ by
      obtain ⟨h1, h2⟩ := hUp hd
      have := hH3 (ofLex B).1
      have := hb.2
      rw [h1, h2, hb.1, abs_le] at this
      omega
    rw [ite_eq_left hb, ite_eq_right hnu, ite_eq_right hnd]
    ring
  · have hnb : ¬((ofLex A).1 = (ofLex B).1 ∧
        |chamberKey h m (ofLex B).2.1.1 - chamberKey h m (ofLex A).2.1.1| ≤ 2) := fun hb ↦ by
      obtain ⟨h1, h2⟩ := hUp hu
      have := hH3 (ofLex A).1
      have := hb.2
      rw [h1, h2, ← hb.1, abs_le] at this
      omega
    have hnd : (B, A) ∉ Set.range up := fun hd ↦ by
      have h1 := (hUp hu).1
      have h2 := (hUp hd).2
      have := hH3 (ofLex A).1
      omega
    rw [ite_eq_right hnb, ite_eq_left hu, ite_eq_right hnd]
    ring
  · have hnb : ¬((ofLex A).1 = (ofLex B).1 ∧
        |chamberKey h m (ofLex B).2.1.1 - chamberKey h m (ofLex A).2.1.1| ≤ 2) := fun hb ↦ by
      obtain ⟨h1, h2⟩ := hUp hd
      have := hH3 (ofLex B).1
      have := hb.2
      rw [h1, h2, hb.1, abs_le] at this
      omega
    have hnu : (A, B) ∉ Set.range up := fun hu ↦ by
      have h1 := (hUp hu).1
      have h2 := (hUp hd).2
      have := hH3 (ofLex A).1
      omega
    rw [ite_eq_right hnb, ite_eq_right hnu, ite_eq_left hd]
    ring

end Matrix

/-! ### The Gaussian Berezin integral along the chain -/

section Berezin

variable {R : Type*} [CommRing R] [Algebra ℚ R] (π : X →+ T) {N : ℕ} {s : Fin (N + 1 + 1) → X}
  {o : Fin (N + 1 + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) (hsurj : Function.Surjective π)
  (hker : ∀ x, π x = 0 → ∃ k : ℤ, x = k • (s (Fin.last (N + 1)) - s 0))
  (hπ : π (s (Fin.last (N + 1)) - s 0) = 0) (hP : 0 < h (s (Fin.last (N + 1)) - s 0))
  (ho : o (Fin.last (N + 1)) = o 0) (hmono : StrictMono fun j ↦ h (s j) + o j)

open ExteriorAlgebra

omit [Algebra ℚ R] in
/-- **A block of generators placed along a block decomposition**: if `e` decomposes the indices
`K` into blocks and `g` places the block `j` back (`e (g a) = (j, a)`), extending by zero along
`g` and relabeling block by block is the embedding of the block `j`. -/
theorem _root_.ExteriorAlgebra.sigmaPairMap_comp_relabel_comp_extendByZero {N : ℕ}
    {κ : Fin (N + 1) → Type*} [∀ j, Fintype (κ j)] [∀ j, LinearOrder (κ j)] {K : Type*}
    [LinearOrder K] (e : K ≃ Σ j, κ j) (j : Fin (N + 1)) {g : κ j → K}
    (hg : ∀ a, e (g a) = ⟨j, a⟩) :
    sigmaPairMap R κ ∘ₗ ((relabel (R := R) (e.trans toLex)).toLinearMap ∘ₗ
      Function.ExtendByZero.linearMap R R (lexMap g)) = sigmaEmb (G := fun j ↦ κ j ×ₗ Fin 2) j := by
  have hinj : Function.Injective g := fun a b hab ↦ by
    have := congrArg e hab
    rw [hg, hg] at this
    exact eq_of_heq (Sigma.mk.inj this).2
  refine (Pi.basisFun R _).ext fun q ↦ ?_
  obtain ⟨⟨a, ε⟩, rfl⟩ := toLex.surjective q
  simp only [LinearMap.comp_apply, Pi.basisFun_apply, LinearEquiv.coe_coe]
  rw [extendByZero_single (lexMap_injective hinj), relabel_single]
  simp only [lexMap, ofLex_toLex, Equiv.trans_apply, hg]
  convert sigmaPairMap_single_mk' (R := R) j a ε

/-- **Gaussian Berezin integrals with insertions placed along a block decomposition**: if `e`
decomposes the indices `K` into blocks and `g j` places the block `j` back, the Berezin integral of
`exp (-ψ̄ D ψ)` times the insertions `X_j` of the blocks, extended by zero along `g j`, is that of
the Gaussian of the relabeled matrix times the insertions embedded block by block (the left side
of `berezin_exp_add_mul_sigmaCycle`). -/
theorem _root_.ExteriorAlgebra.berezin_exp_gaussianForm_mul_list_prod_extendByZero {N : ℕ}
    {κ : Fin (N + 1) → Type*} [∀ j, Fintype (κ j)] [∀ j, LinearOrder (κ j)] {K : Type*}
    [Fintype K] [LinearOrder K] (e : K ≃ Σ j, κ j) (g : (j : Fin (N + 1)) → κ j → K)
    (hg : ∀ j a, e (g j a) = ⟨j, a⟩) (D : Matrix K K R)
    (X : (j : Fin (N + 1)) → ExteriorAlgebra R (κ j ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (K ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) *
        (List.ofFn fun j ↦ map (Function.ExtendByZero.linearMap R R (lexMap (g j))) (X j)).prod) =
      berezin (Pi.basisFun R (Σₗ j, (κ j ×ₗ Fin 2)))
        (IsNilpotent.exp (map (sigmaPairMap R κ)
          (gaussianForm (Matrix.reindex (e.trans toLex) (e.trans toLex) D))) *
          (List.ofFn fun j ↦ map (sigmaEmb (G := fun j ↦ κ j ×ₗ Fin 2) j) (X j)).prod) := by
  have hnil₁ : IsNilpotent (gaussianForm D) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower D)
  have hnil₂ : IsNilpotent (gaussianForm (Matrix.reindex (e.trans toLex) (e.trans toLex) D)) :=
    isNilpotent_of_mem_exteriorPower (Pi.basisFun R _) two_ne_zero
      (gaussianForm_mem_exteriorPower _)
  have hins : map (sigmaPairMap R κ) (map (relabel (R := R) (e.trans toLex)).toLinearMap
      (List.ofFn fun j ↦ map (Function.ExtendByZero.linearMap R R (lexMap (g j))) (X j)).prod) =
      (List.ofFn fun j ↦ map (sigmaEmb (G := fun j ↦ κ j ×ₗ Fin 2) j) (X j)).prod := by
    simp only [map_list_prod, List.map_ofFn]
    congr 1
    refine List.ofFn_inj.2 (funext fun j ↦ ?_)
    simp only [Function.comp_apply, ← AlgHom.comp_apply, map_comp_map]
    exact congrArg (fun f ↦ ExteriorAlgebra.map f (X j))
      (sigmaPairMap_comp_relabel_comp_extendByZero e j (hg j))
  rw [← berezin_map_relabel (e.trans toLex), map_mul,
    IsNilpotent.map_exp hnil₁ (map (relabel (R := R) (e.trans toLex)).toLinearMap),
    map_relabel_gaussianForm, ← berezin_map_sigmaPairMap, map_mul,
    IsNilpotent.map_exp hnil₂ (map (sigmaPairMap R κ)), hins]

/-- The Berezin integral of a cyclic block matrix with an insertion in each block.
The labels of the crossings may depend on the cut. -/
theorem _root_.ExteriorAlgebra.berezin_gaussianForm_blockCycle {N : ℕ}
    {κ M : Fin (N + 1) → Type*} [∀ j, Fintype (κ j)] [∀ j, LinearOrder (κ j)]
    [∀ j, Fintype (M j)] [∀ j, LinearOrder (M j)]
    {K : Type*} [Fintype K] [LinearOrder K]
    (dec : ∀ j, DecidableEq (κ j))
    (e : K ≃ Σ j, κ j) (g : (j : Fin (N + 1)) → κ j → K)
    (hg : ∀ j a, e (g j a) = ⟨j, a⟩) (D : Matrix K K R)
    (Dj : (j : Fin (N + 1)) → Matrix (κ j) (κ j) R)
    (L : (c : Fin (N + 1)) → M c → κ c)
    (U : (c : Fin (N + 1)) → M c → κ (finRotate (N + 1) c))
    (x y : (c : Fin (N + 1)) → M c → R)
    (hd : Matrix.reindex (e.trans toLex) (e.trans toLex) D =
      (Matrix.of fun A B : Σₗ j, κ j ↦ Matrix.blockDiagonal' Dj (ofLex A) (ofLex B)) +
      ∑ c, ∑ μ, (x c μ • Matrix.single (toLex (⟨c, L c μ⟩ : Σ j, κ j))
          (toLex (⟨finRotate (N + 1) c, U c μ⟩ : Σ j, κ j)) (1 : R) +
        y c μ • Matrix.single (toLex (⟨finRotate (N + 1) c, U c μ⟩ :
          Σ j, κ j)) (toLex (⟨c, L c μ⟩ : Σ j, κ j)) (1 : R)))
    (X : (j : Fin (N + 1)) → ExteriorAlgebra R (κ j ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (K ×ₗ Fin 2)) (IsNilpotent.exp (gaussianForm D) *
        (List.ofFn fun j ↦ map (Function.ExtendByZero.linearMap R R (lexMap (g j))) (X j)).prod) =
      ∑ I : (c : Fin (N + 1)) → Finset (M c ×ₗ Fin 2),
        (∏ c, ∏ q ∈ I c, crossCoeff (x c) (y c) q) * (-1) ^ (I (Fin.last N)).card *
        ∏ c, berezin (Pi.basisFun R (κ (finRotate (N + 1) c) ×ₗ Fin 2))
          (((I c).sort.map fun q ↦ ι R
              (@crossUpper R _ _ _ (dec (finRotate (N + 1) c)) (U c) q)).prod *
            (IsNilpotent.exp (gaussianForm (Dj (finRotate (N + 1) c))) * X (finRotate (N + 1) c)) *
            CliffordAlgebra.reverse (((I (finRotate (N + 1) c)).sort.map fun q ↦
              ι R (@crossLower R _ _ _
                (dec (finRotate (N + 1) c)) (L (finRotate (N + 1) c)) q)).prod)) := by
  have hdec : dec = (fun j ↦ @LinearOrder.toDecidableEq (κ j) inferInstance) :=
    Subsingleton.elim _ _
  subst dec
  rw [berezin_exp_gaussianForm_mul_list_prod_extendByZero e g hg, hd,
    map_sigmaPairMap_gaussianForm_cycle Dj L U x y]
  exact berezin_exp_add_mul_sigmaCycle (R := R) (G := fun j ↦ κ j ×ₗ Fin 2)
    (K := fun c ↦ M c ×ₗ Fin 2) (fun j ↦ gaussianForm (Dj j))
    (fun j ↦ gaussianForm_mem_exteriorPower _) (fun _ ↦ by simp [Fintype.card_lex]) X
    (fun c ↦ crossCoeff (x c) (y c)) (fun c ↦ crossLower (R := R) (L c))
    (fun c ↦ crossUpper (R := R) (U c))

include hm hsurj hker hπ hP in
/-- **The Gaussian Berezin integral of a torus cut along a chain of its cylinder, with
insertions of any parity in the blocks** ([LP1] `eq:slab-trace`, the fermion part, for integrands
`G_0 ⋯ G_N` with `G_j` supported in the open slab `j`): for a matrix `D` local along the chain,
levels at least `3` apart, and elements `X_j` of the Grassmann algebras of the blocks, placed
on the torus along the sites of their blocks (`chainProj`, extension by zero),

`∫ exp (-ψ̄ D ψ) X_0 ⋯ X_N =`
`  ∑_I (∏_c ∏_{q ∈ I_c} κ_c(q)) (-1)^{|I_last|}`
`    ∏_c ∫ β_{c+1, I_c} exp(-ψ̄ D_{c+1} ψ) X_{c+1} ᵗα_{c+1, I_{c+1}}`,

`D_j` the block matrices (`chainBlockMatrix`), `I_c` subsets of the crossing modes `(μ, ε)` of the
cut `c` (`μ` a site of key `2 o - 1` and one of key `2 o + 1`, `chainMode`, `o` the offset of the
cut), `κ_c` the crossing coefficients (`crossCoeff` of the crossing entries of `D`), and `β`, `α`
the crossing generators in the block `c + 1` of the modes of its lower cut `c` (`crossUpper` of
`chainHigh`) and of its upper cut `c + 1` (`crossLower` of `chainLow`). The Gaussian integral is
the case `X = 1`. -/
theorem berezin_exp_gaussianForm_chain [Fintype ((T × SignedPerm (Fin (n + 1))) × Sp)]
    [LinearOrder ((T × SignedPerm (Fin (n + 1))) × Sp)]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)]
    [∀ j, Fintype (chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ))]
    [∀ k, Fintype (keySite h m Sp k)]
    {D : Matrix ((T × SignedPerm (Fin (n + 1))) × Sp) ((T × SignedPerm (Fin (n + 1))) × Sp) R}
    (hloc : IsChainLocal h m π D)
    (hH3 : ∀ c, 3 ≤ chainHeight (h := h) s c + o c.succ - o c.castSucc)
    (X : (j : Fin (N + 1)) → ExteriorAlgebra R
      (chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ) ×ₗ Fin 2 → R)) :
    berezin (Pi.basisFun R (((T × SignedPerm (Fin (n + 1))) × Sp) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm D) * (List.ofFn fun j ↦
          map (Function.ExtendByZero.linearMap R R (lexMap (chainProj π s o j))) (X j)).prod) =
      ∑ I : (c : Fin (N + 1)) →
          Finset (chainMode h m Sp (o (finRotate (N + 1) c).castSucc) ×ₗ Fin 2),
        (∏ c, ∏ q ∈ I c, crossCoeff
          (fun μ ↦ chainEntry π s o D (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2)
          (fun μ ↦ chainEntry π s o D (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1) q) *
          (-1) ^ (I (Fin.last N)).card *
        ∏ c, berezin
          (Pi.basisFun R (chainBlockSite h m Sp (o (finRotate (N + 1) c).castSucc)
            (chainHeight (h := h) s (finRotate (N + 1) c) + o (finRotate (N + 1) c).succ) ×ₗ
              Fin 2))
          (((I c).sort.map fun q ↦ ι R (crossUpper (R := R)
              (fun μ ↦ chainHigh hmono (finRotate (N + 1) c) (ofLex μ).2) q)).prod *
            (IsNilpotent.exp (gaussianForm (chainBlockMatrix π s o D (finRotate (N + 1) c))) *
              X (finRotate (N + 1) c)) *
            CliffordAlgebra.reverse (((I (finRotate (N + 1) c)).sort.map fun q ↦
              ι R (crossLower (R := R)
                (fun μ ↦ chainLow ho hmono (finRotate (N + 1) c) (ofLex μ).1) q)).prod)) := by
  refine berezin_gaussianForm_blockCycle (R := R)
    (M := fun c ↦ chainMode h m Sp (o (finRotate (N + 1) c).castSucc))
    (κ := fun j ↦ chainBlockSite h m Sp (o j.castSucc) (chainHeight (h := h) s j + o j.succ))
    (fun _ ↦ inferInstance) (chainSiteEquiv π s o hm hsurj hker hπ hP ho hmono) (chainProj π s o)
    (fun j a ↦ (chainSiteEquiv π s o hm hsurj hker hπ hP ho hmono).apply_symm_apply ⟨j, a⟩)
    D (chainBlockMatrix π s o D)
    (fun c μ ↦ chainLow ho hmono c (ofLex μ).1)
    (fun c μ ↦ chainHigh hmono (finRotate (N + 1) c) (ofLex μ).2)
    (fun c μ ↦ chainEntry π s o D (chainUp ho hmono c μ).1 (chainUp ho hmono c μ).2)
    (fun c μ ↦ chainEntry π s o D (chainUp ho hmono c μ).2 (chainUp ho hmono c μ).1)
    ?_ X
  have hd := reindex_chainSiteEquiv π hm hsurj hker hπ hP ho hmono hloc hH3
  simp only [chainUp] at hd ⊢
  exact hd

end Berezin

end AffineSignedPerm

/-- info: 'ExteriorAlgebra.berezin_gaussianForm_blockCycle' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ExteriorAlgebra.berezin_gaussianForm_blockCycle
