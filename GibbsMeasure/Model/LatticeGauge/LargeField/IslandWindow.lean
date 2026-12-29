/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HullForest

/-!
# The island window at level `t`, the number of children (Codex rs44 (6.4)) and the envelope gauge

Codex rs44 §6.3, before (6.4): "If the parent component fits in 100 parent cells and the
parent/child cell-side ratio is the integer `ℓ ≤ L`, its lift contains at most `(100ℓ)^d` child
cells. Assign one cell to every nonempty child hull; separation makes this assignment injective.
Hence `n ≤ n_* = (100L)^d`." On the physical tower (`physicalCell`, the cells of level `t` of
side `a_t = M R_t L^t`), with `a_i = a_t ℓ`:

* **lift**: the fine sites of a region of coarse cells fitting in `s` cells per axis fit in
  `s ℓ` (`FitsIn.preimage_cubeIndex`); the cells of level `t` of the points of a region of
  level `i` fitting in `s` cells fit in `s ℓ` (`FitsIn.image_preimage_physicalCell`, through
  `physicalCell_apply_eq_cubeIndex`);
* **one island window at level `t`**: the one-cell enlargements of all the sets of cells of
  level `t` whose points lie in that region lie in one window of `s ℓ + 2` cells
  (`FitsIn.exists_cubeNbhd_one_physicalCell`); for a component `C` acting at level `j` (`s = 100`,
  `hC.2.1`) this is the window of every component of `Z_t` inside `C`;
* **count**: a region fitting in `s` cells per axis has at most `s^d` cells (`FitsIn.ncard_le`);
  the components of a set of cells of level `t` whose points lie in such a region of level `i`
  are at most `(s ℓ)^d`, each being the component of one of its cells
  (`FitsIn.ncard_regionComponent_le_physicalCell`);
* **(6.4)**: for `C` acting at level `j` and `j - 𝖭_j ≤ t < j`, the children of a component `D′`
  of `Z_{t+1}` inside `C` (the components of `Z_t` whose points lie in `D′`, the parent relation
  of `hullForest`) are at most `(100 ℓ_t)^d`, `L R_{t+1} = ℓ_t R_t`
  (`AcceptsAction.ncard_regionComponent_le`), so at most `(100 L)^d` under (R3)
  (`AcceptsAction.ncard_regionComponent_le_of_eq_or_eq_mul`). The ratio is the actual one of the
  consecutive levels `t`, `t + 1`.
* **the envelope gauge of the hull forest** (rs44 (6.6)–(6.7)): for `C` acting at level `j`,
  `j - 𝖭_j < t < j` and `a_j = a_t ℓ`, the components of `Z_t` inside `C` meeting `E₅(Ω_tᶜ)` are
  the envelopes, their hulls the holes, in the one island window of `m ≥ 100 ℓ + 2` cells; one
  rooted tree on the window box off the lift of `Z_t″` has root paths of length `≤ (d + 1)(m - 1)`
  with `≤ (d + 1)(2 d (100 ℓ)^d + 1) + d + 2` straight pieces (Codex rs66; stronger than (6.7)),
  a frame of root words of length `≤ (d + 1)(m - 1)` after which its links carry `1` (rs44 §7),
  and fixes the gauge for every enlargement `Z_t″(D) ⊆ H'(D) ⊆ E₁(D)` by chain-connected boxes
  (`AcceptsAction.exists_integral_eq_integral_envelopeGauge_hullForest`). This is a single-scale
  reduction on the level-`t` cell labels with a CHANGED preparation (the box hulls of `Z_t″`,
  Codex rs78), NOT the source statement (Codex RV4 §5.4).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

section Host

variable {ι : Type*}

/-- **A part of a small region is small.** -/
theorem FitsIn.subset {N s : ℕ} {S T : Set (ι → ZMod N)} (hT : FitsIn s T) (hST : S ⊆ T) :
    FitsIn s S :=
  hT.imp fun _ hy c hc ↦ hy c (hST hc)

/-- **A small region has few cells**: a region of `(ℤ/N)^ι` fitting in `s` cells per axis has at
most `s^{|ι|}` cells (every cell is `y + k`, `0 ≤ k_ν < s`). -/
theorem FitsIn.ncard_le [Fintype ι] {N s : ℕ} [NeZero N] {S : Set (ι → ZMod N)}
    (hS : FitsIn s S) : S.ncard ≤ s ^ Fintype.card ι := by
  obtain ⟨y, hy⟩ := hS
  have hsub : S ⊆ (fun k : ι → Fin s ↦ y + fun ν ↦ ((k ν : ℕ) : ZMod N)) '' univ := by
    intro c hc
    refine ⟨fun ν ↦ ⟨(c ν - y ν).val, hy c hc ν⟩, mem_univ _, funext fun ν ↦ ?_⟩
    simp only [Pi.add_apply, ZMod.natCast_zmod_val, add_sub_cancel]
  calc S.ncard ≤ ((fun k : ι → Fin s ↦ y + fun ν ↦ ((k ν : ℕ) : ZMod N)) '' univ).ncard :=
        ncard_le_ncard hsub (toFinite _)
    _ ≤ (univ : Set (ι → Fin s)).ncard := ncard_image_le (toFinite _)
    _ = s ^ Fintype.card ι := by
        rw [ncard_univ, Nat.card_fun]
        simp

/-- **The fine sites of a small region of coarse cells** (the lift of Codex rs44 (6.4)): if the
coarse cells of side `ℓ` tile the fine torus (`m = ℓ N`) and `S` fits in `s` coarse cells per
axis from `y`, the sites of `S` fit in `s ℓ` sites per axis from the corner `ℓ ȳ` of `y`. -/
theorem FitsIn.preimage_cubeIndex {m ℓ N s : ℕ} [NeZero m] (hm : m = ℓ * N)
    {S : Set (ι → ZMod N)} (hS : FitsIn s S) :
    FitsIn (s * ℓ) (cubeIndex (n := m) ℓ N ⁻¹' S) := by
  have hN : 0 < N := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (by rw [hm, h0, mul_zero])
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne m (by rw [hm, h0, zero_mul])
  have : NeZero N := ⟨hN.ne'⟩
  obtain ⟨y, hy⟩ := hS
  refine ⟨fun ν ↦ ((ℓ * (y ν).val : ℕ) : ZMod m), fun u hu ν ↦ ?_⟩
  have hk := hy _ hu ν
  have ha : (u ν).val < ℓ * N := hm ▸ ZMod.val_lt (u ν)
  have hb : (y ν).val < N := ZMod.val_lt (y ν)
  have hb' : ℓ * (y ν).val ≤ ℓ * N := Nat.mul_le_mul_left ℓ hb.le
  have hle : (y ν).val ≤ (u ν).val / ℓ + N := hb.le.trans (Nat.le_add_left _ _)
  have hle' : ℓ * (y ν).val ≤ (u ν).val + m := by omega
  have hcoarse : cubeIndex ℓ N u ν - y ν = (((u ν).val / ℓ + N - (y ν).val : ℕ) : ZMod N) := by
    change (((u ν).val / ℓ : ℕ) : ZMod N) - y ν = _
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val]
  have hfine : u ν - ((ℓ * (y ν).val : ℕ) : ZMod m) =
      (((u ν).val + m - ℓ * (y ν).val : ℕ) : ZMod m) := by
    rw [Nat.cast_sub hle', Nat.cast_add, ZMod.natCast_self, add_zero,
      ZMod.natCast_zmod_val]
  rw [hcoarse, ZMod.val_natCast] at hk
  rw [hfine, ZMod.val_natCast]
  generalize (u ν).val = a at ha hk hle hle' ⊢
  generalize (y ν).val = b at hb hb' hk hle hle' ⊢
  generalize hX : a / ℓ + N - b = X at hk
  have hdm := Nat.div_add_mod a ℓ
  have hXN := Nat.mod_add_div X N
  have hr := Nat.mod_lt a hℓ
  have hkN := Nat.mod_lt X hN
  have key : a + m - ℓ * b = (ℓ * (X % N) + a % ℓ) + ℓ * N * (X / N) := by
    zify [hle, hle'] at hX hdm hXN ⊢
    rw [hm]
    push_cast
    linear_combination (-(ℓ : ℤ)) * hXN + (ℓ : ℤ) * hX - hdm
  have hlt : ℓ * (X % N) + a % ℓ < ℓ * (X % N + 1) := by
    rw [mul_add, mul_one]
    omega
  rw [key, hm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hlt.trans_le (Nat.mul_le_mul_left ℓ (Nat.succ_le_of_lt hkN)))]
  exact hlt.trans_le
    ((Nat.mul_le_mul_left ℓ (Nat.succ_le_of_lt hk)).trans_eq (Nat.mul_comm ℓ s))

/-- **A physical cell read at a coarser level** (`physicalCell_succ_apply` for any two levels): if
the cells of level `i` tile the torus and `a_j = a_i ℓ`, `a_j = M R_j L^j`, the cell of level `j`
of a site is the floor quotient by `ℓ` of its cell of level `i`. -/
theorem physicalCell_apply_eq_cubeIndex {n M L ℓ i j : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hi : M * R i * L ^ i ∣ n) (hℓ : M * R j * L ^ j = M * R i * L ^ i * ℓ) (x : ι → ZMod n) :
    physicalCell n M L R j x =
      cubeIndex ℓ (cubeCount n (M * R j) L j) (physicalCell n M L R i x) := by
  unfold physicalCell
  rw [cubeIndex_cubeIndex (m' := cubeCount n (M * R i) L i) (Nat.mul_div_cancel' hi).symm.le,
    ← hℓ]

/-- **The cells of level `t` of a small region of level `i`** (Codex rs44 (6.4), "its lift
contains at most `(100ℓ)^d` child cells"): if the cells of level `i` tile the torus,
`a_i = a_t ℓ`, and `S` fits in `s` cells of level `i` per axis, the cells of level `t` of the
points of `S` fit in `s ℓ` cells per axis. -/
theorem FitsIn.image_preimage_physicalCell {n M L ℓ i t s : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hi : M * R i * L ^ i ∣ n) (hℓ : M * R i * L ^ i = M * R t * L ^ t * ℓ)
    {S : Set (ι → ZMod (cubeCount n (M * R i) L i))} (hS : FitsIn s S) :
    FitsIn (s * ℓ) (physicalCell n M L R t '' (physicalCell n M L R i ⁻¹' S)) := by
  have ht : M * R t * L ^ t ∣ n := (Dvd.intro ℓ hℓ.symm).trans hi
  have : NeZero (cubeCount n (M * R t) L t) := ⟨by have := one_le_cubeCount ht; omega⟩
  obtain ⟨q, hq⟩ := id hi
  have hpos : 0 < M * R i * L ^ i :=
    Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne n (by rw [hq, h0, zero_mul])
  have hpos' : 0 < M * R t * L ^ t :=
    Nat.pos_of_ne_zero fun h0 ↦ hpos.ne' (by rw [hℓ, h0, zero_mul])
  have hm : cubeCount n (M * R t) L t = ℓ * cubeCount n (M * R i) L i := by
    have hi' : n / (M * R i * L ^ i) = q := by rw [hq]; exact Nat.mul_div_cancel_left q hpos
    change n / (M * R t * L ^ t) = ℓ * (n / (M * R i * L ^ i))
    rw [hi']
    exact Nat.div_eq_of_eq_mul_left hpos' (by rw [hq, hℓ]; ring)
  refine (hS.preimage_cubeIndex hm).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_preimage, ← physicalCell_apply_eq_cubeIndex ht hℓ x]
  exact hx

/-- **One island window at level `t`** (the window of the envelope gauge of all the components of
`Z_t` inside one region): if the cells of level `i` tile the torus, `a_i = a_t ℓ`, `S` fits in
`s` cells of level `i` per axis and `s ℓ + 2 ≤ N_t`, then for every set `D` of cells of level `t`
whose points lie in `S` the cells of `N₁(D)` have offsets `< s ℓ + 2` from one cell `w`. -/
theorem FitsIn.exists_cubeNbhd_one_physicalCell {n M L ℓ i t s : ℕ} {R : ℕ → ℕ} [NeZero n]
    (hi : M * R i * L ^ i ∣ n) (hℓ : M * R i * L ^ i = M * R t * L ^ t * ℓ)
    {S : Set (ι → ZMod (cubeCount n (M * R i) L i))} (hS : FitsIn s S)
    (hN : s * ℓ + 2 ≤ cubeCount n (M * R t) L t) :
    ∃ w : ι → ZMod (cubeCount n (M * R t) L t),
      ∀ D : Set (ι → ZMod (cubeCount n (M * R t) L t)),
        physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R i ⁻¹' S →
          ∀ c ∈ cubeNbhd 1 D, ∀ μ, (c μ - w μ).val < s * ℓ + 2 := by
  have ht : M * R t * L ^ t ∣ n := (Dvd.intro ℓ hℓ.symm).trans hi
  obtain ⟨w, hw⟩ := (hS.image_preimage_physicalCell hi hℓ).exists_cubeNbhd_one hN
  refine ⟨w, fun D hD c hc ↦ hw c (cubeNbhd_mono 1 (fun d hd ↦ ?_) hc)⟩
  obtain ⟨x, rfl⟩ := cubeIndex_surjective (ι := ι) (Nat.mul_div_cancel' ht).symm d
  exact ⟨x, hD hd, rfl⟩

/-- **The components inside a small region of a coarser level are few** (Codex rs44 (6.4), the
injective assignment of a cell to every child): if the cells of level `i` tile the torus,
`a_i = a_t ℓ` and `S` fits in `s` cells of level `i` per axis, then for every set `X` of cells of
level `t` the components of `X` whose points lie in `S` are at most `(s ℓ)^{|ι|}`: each is the
component of one of its cells, a cell of level `t` of a point of `S`. -/
theorem FitsIn.ncard_regionComponent_le_physicalCell [Fintype ι] {n M L ℓ i t s : ℕ}
    {R : ℕ → ℕ} [NeZero n] (hi : M * R i * L ^ i ∣ n)
    (hℓ : M * R i * L ^ i = M * R t * L ^ t * ℓ)
    {S : Set (ι → ZMod (cubeCount n (M * R i) L i))} (hS : FitsIn s S)
    (X : Set (ι → ZMod (cubeCount n (M * R t) L t))) :
    {D | ∃ y ∈ X, D = regionComponent X y ∧
        physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R i ⁻¹' S}.ncard ≤
      (s * ℓ) ^ Fintype.card ι := by
  have ht : M * R t * L ^ t ∣ n := (Dvd.intro ℓ hℓ.symm).trans hi
  have : NeZero (cubeCount n (M * R t) L t) := ⟨by have := one_le_cubeCount ht; omega⟩
  have hsub : {D | ∃ y ∈ X, D = regionComponent X y ∧
      physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R i ⁻¹' S} ⊆
        regionComponent X '' (physicalCell n M L R t '' (physicalCell n M L R i ⁻¹' S)) := by
    rintro D ⟨y, hy, rfl, hD⟩
    obtain ⟨x, rfl⟩ := cubeIndex_surjective (ι := ι) (Nat.mul_div_cancel' ht).symm y
    exact ⟨_, ⟨x, hD (mem_regionComponent_self hy), rfl⟩, rfl⟩
  exact (ncard_le_ncard hsub (toFinite _)).trans ((ncard_image_le (toFinite _)).trans
    (hS.image_preimage_physicalCell hi hℓ).ncard_le)

end Host

section History

variable {ι : Type*} {n M L : ℕ} {R : ℕ → ℕ}
  {h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))}

/-- **The children of a component inside a component acting are few** (Codex rs44 (6.4), with the
actual ratio): for `C` acting at level `j` on the physical tower, `j - 𝖭_j ≤ t < j`, the cells of
level `t + 1` tiling the torus and `L R_{t+1} = ℓ R_t`, the components of `Z_t` whose points lie
in a component `D′` of `Z_{t+1}` whose points lie in `C` (the children of `D′` in `hullForest`)
are at most `(100 ℓ)^{|ι|}`. `D′` fits in `100` cells: by the tail of condition (ii) of CMP 122
p. 178 for `t + 1 < j`, inside `C` (condition (i)) for `t + 1 = j`. -/
theorem AcceptsAction.ncard_regionComponent_le [Fintype ι] [NeZero n] {ℓ : ℕ}
    {Nwait : ℕ → ℕ} {j t : ℕ} {C : Set (ι → ZMod (cubeCount n (M * R j) L j))}
    (hC : AcceptsAction (physicalCell n M L R) h Nwait j C) (ht : j - Nwait j ≤ t) (htj : t < j)
    (hdvd : M * R (t + 1) * L ^ (t + 1) ∣ n) (hℓ : L * R (t + 1) = ℓ * R t)
    {x : ι → ZMod (cubeCount n (M * R (t + 1)) L (t + 1))}
    (hx : x ∈ largeFieldRegion (physicalCell n M L R) h (t + 1))
    (hxC : physicalCell n M L R (t + 1) ⁻¹'
        regionComponent (largeFieldRegion (physicalCell n M L R) h (t + 1)) x ⊆
      physicalCell n M L R j ⁻¹' C) :
    {D | ∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
        D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y ∧
        physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R (t + 1) ⁻¹'
          regionComponent (largeFieldRegion (physicalCell n M L R) h (t + 1)) x}.ncard ≤
      (100 * ℓ) ^ Fintype.card ι := by
  have hfit : FitsIn 100
      (regionComponent (largeFieldRegion (physicalCell n M L R) h (t + 1)) x) := by
    rcases (show t + 1 < j ∨ t + 1 = j by omega) with htj' | rfl
    · exact hC.2.2.2.2 (t + 1) (by omega) htj' x hx hxC
    · refine hC.2.1.subset fun c hc ↦ ?_
      obtain ⟨z, rfl⟩ := cubeIndex_surjective (ι := ι) (Nat.mul_div_cancel' hdvd).symm c
      exact hxC hc
  exact hfit.ncard_regionComponent_le_physicalCell hdvd (mul_mul_pow_succ_eq hℓ) _

/-- **Codex rs44 (6.4)**, `n ≤ (100 L)^d`: under (R3) at level `t` (`R_t ∈ {R_{t+1}, L R_{t+1}}`,
so the ratio of the consecutive cell sides is `L` or `1`), for `C` acting at level `j`,
`j - 𝖭_j ≤ t < j` and the cells of level `t + 1` tiling the torus, the children in `Z_t` of a
component `D′` of `Z_{t+1}` whose points lie in `C` are at most `(100 L)^{|ι|}`. -/
theorem AcceptsAction.ncard_regionComponent_le_of_eq_or_eq_mul [Fintype ι] [NeZero n]
    {Nwait : ℕ → ℕ} {j t : ℕ} {C : Set (ι → ZMod (cubeCount n (M * R j) L j))}
    (hC : AcceptsAction (physicalCell n M L R) h Nwait j C) (ht : j - Nwait j ≤ t) (htj : t < j)
    (hdvd : M * R (t + 1) * L ^ (t + 1) ∣ n) (hR : R t = R (t + 1) ∨ R t = L * R (t + 1))
    {x : ι → ZMod (cubeCount n (M * R (t + 1)) L (t + 1))}
    (hx : x ∈ largeFieldRegion (physicalCell n M L R) h (t + 1))
    (hxC : physicalCell n M L R (t + 1) ⁻¹'
        regionComponent (largeFieldRegion (physicalCell n M L R) h (t + 1)) x ⊆
      physicalCell n M L R j ⁻¹' C) :
    {D | ∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
        D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y ∧
        physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R (t + 1) ⁻¹'
          regionComponent (largeFieldRegion (physicalCell n M L R) h (t + 1)) x}.ncard ≤
      (100 * L) ^ Fintype.card ι := by
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 ↦ by
    obtain ⟨q, hq⟩ := hdvd
    exact NeZero.ne n (by rw [hq, h0, zero_pow (Nat.succ_ne_zero t), mul_zero, zero_mul])
  rcases hR with hR | hR
  · exact hC.ncard_regionComponent_le ht htj hdvd (by rw [hR]) hx hxC
  · exact (hC.ncard_regionComponent_le (ℓ := 1) ht htj hdvd (by rw [hR, one_mul]) hx
      hxC).trans (Nat.pow_le_pow_left (by omega) _)

end History

section Gauge

open MeasureTheory SimpleGraph

variable {ι : Type*} {n M L : ℕ} {R : ℕ → ℕ}
  {h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))}
  {G E : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  (ν : Measure G) [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsMulRightInvariant]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

open scoped Classical in
/-- **The envelope gauge of the hull forest** (Codex rs44 (6.6)–(6.7) at the components of `Z_t`
inside a component acting; the instance of `exists_integral_eq_integral_envelopeGauge_of_window`
at the components of `Z_t` and their hulls, Divergences m16-par, ruling 3). Let `C` act at level
`j` on the physical tower, `j - 𝖭_j < t < j`, the cells of level `j` tile the torus,
`a_j = a_t ℓ` and `100 ℓ + 2 ≤ m < N_t`. The envelopes are the components `D` of `Z_t` whose
points lie in `C` and which meet `E₅(Ω_tᶜ)`, at most `(100 ℓ)^d` of them
(`FitsIn.ncard_regionComponent_le_physicalCell`);
the holes are their hulls `Z_t″(D)`, whose union is the hull forest `Z_t″` (the hull of a component
missing `E₅(Ω_tᶜ)` is empty). There is a cell `w` from which the cells of `N₁(D)` of every
component `D` of `Z_t` inside `C` have offsets `< m`, and one rooted tree (root `w̄`,
`w̄ = ZMod.torusLift w`) on `P ∖ π⁻¹ Z_t″`, `P = [w̄, w̄ + m - 1]`, whose root paths have length
at most `(d + 1) (m - 1)` and at most `(d + 1) (2 d (100 ℓ)^d + 1) + d + 2` straight pieces (the
canonical corridor of Codex rs66 §3–§4 with `n ≤ (100 ℓ)^d` envelopes and `D = m - 1`; stronger
than (6.7)), with its frame (rs44 §7, `exists_pathFrame_rootWord_torusCast`: the root words `Γ`,
of length `≤ K = (d + 1)(m - 1)`, give for every field `U` the frame
`pathFrame w Γ U`, `1` at `w` and off the tree, after which every tree link carries `1`; with
`norm_pathHolonomy_sub_one_le` the frame is within `K δ` of `1` along links within `δ` of `1`,
the first inequality of rs44 (7.1)), such that for every family of
chain-connected boxes `Z_t″(D) ⊆ H'(D) ⊆ E₁(D)` (6.6) and every strongly measurable `F` invariant
under the gauge transformations equal to `1` at `w` and at every cell outside the window or in
some `H'(D)`, integrating `F` against the product prior equals integrating it with the torus
links of the tree on `P ∖ π⁻¹ ⋃ H'(D)` set to `1`.

Single-scale reduction, NOT the source statement (Codex RV4 §5.4): the field lives on the level-`t`
CELL LABELS `ι → ZMod (cubeCount n (M R_t) L t)` and the tree on a window minus hulls; the
mixed-scale `B₀`, `T₀`, the anchors, the boundary bonds and the cutoff of CMP 122 (1989) 175,
pp. 195–196, (1.81)–(1.82) are not identified. It is a reconstruction with a CHANGED preparation
(the box hull of `Z″`, Codex rs78): on a diagonal-merge history the hull moves original last-annulus
cells into its terminal core, so no identification with the source `T₀`/`B₀` holds in general.
For non-box (e.g. solid-torus) components the printed local argument has a gap (Codex rs79; see
Divergences RS44-FILLING). -/
theorem AcceptsAction.exists_integral_eq_integral_envelopeGauge_hullForest [Fintype ι]
    [DecidableEq ι] [Nontrivial ι] [NeZero n] {Nwait : ℕ → ℕ} {j t ℓ m : ℕ}
    [NeZero (cubeCount n (M * R t) L t)] {C : Set (ι → ZMod (cubeCount n (M * R j) L j))}
    (hC : AcceptsAction (physicalCell n M L R) h Nwait j C) (ht : j - Nwait j < t) (htj : t < j)
    (hj : M * R j * L ^ j ∣ n) (hℓ : M * R j * L ^ j = M * R t * L ^ t * ℓ)
    (hm : 100 * ℓ + 2 ≤ m) (hmN : m < cubeCount n (M * R t) L t) :
    ∃ (w : ι → ZMod (cubeCount n (M * R t) L t)) (parent : (ι → ℤ) → ι → ℤ)
      (rank : (ι → ℤ) → ℕ),
      (∀ y ∈ largeFieldRegion (physicalCell n M L R) h t, physicalCell n M L R t ⁻¹'
          regionComponent (largeFieldRegion (physicalCell n M L R) h t) y ⊆
            physicalCell n M L R j ⁻¹' C →
        ∀ c ∈ cubeNbhd 1 (regionComponent (largeFieldRegion (physicalCell n M L R) h t) y),
          ∀ μ, (c μ - w μ).val < m) ∧
      (∀ x ∈ Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
            hullForest (physicalCell n M L R) h j C t, x ≠ ZMod.torusLift w →
        parent x ∈ Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
            hullForest (physicalCell n M L R) h j C t ∧
          (hasse (ι → ℤ)).Adj x (parent x) ∧ rank (parent x) < rank x) ∧
      (∀ x ∈ Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
          ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
            hullForest (physicalCell n M L R) h j C t,
        ∃ p : (hasse (ι → ℤ)).Walk x (ZMod.torusLift w), p.IsPath ∧
          (∀ i, p.getVert i = parent^[i] x) ∧
          (∀ v ∈ p.support, v ∈ Icc (ZMod.torusLift w)
            (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
              ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
                hullForest (physicalCell n M L R) h j C t) ∧
          p.length ≤ (Fintype.card ι + 1) * (m - 1) ∧
          ((p.darts.map fun e ↦ e.snd - e.fst).destutter (· ≠ ·)).length ≤
            (Fintype.card ι + 1) * (2 * Fintype.card ι * (100 * ℓ) ^ Fintype.card ι + 1) +
              Fintype.card ι + 2) ∧
      (∃ Γ : (ι → ZMod (cubeCount n (M * R t) L t)) → List (ι × Bool),
        (∀ x ∈ Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
            ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
              hullForest (physicalCell n M L R) h j C t,
          Γ (ZMod.torusCast (cubeCount n (M * R t) L t) x) =
            rootWord (ZMod.torusLift w) parent x) ∧
        (∀ c ∉ ZMod.torusCast (cubeCount n (M * R t) L t) ''
            (Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
              ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
                hullForest (physicalCell n M L R) h j C t), Γ c = []) ∧
        (∀ c, (Γ c).length ≤ (Fintype.card ι + 1) * (m - 1)) ∧
        ∀ U : LatticeLink (ι → ZMod (cubeCount n (M * R t) L t)) ι → G,
          pathFrame (Pi.single · 1) w Γ U w = 1 ∧
          (∀ c ∉ ZMod.torusCast (cubeCount n (M * R t) L t) ''
              (Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
                ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
                  hullForest (physicalCell n M L R) h j C t),
            pathFrame (Pi.single · 1) w Γ U c = 1) ∧
          ∀ x ∈ Icc (ZMod.torusLift w) (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
              ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
                hullForest (physicalCell n M L R) h j C t, x ≠ ZMod.torusLift w →
            ∀ s, stepTarget (Pi.single · 1) x s = parent x →
              gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
                (pathFrame (Pi.single · 1) w Γ U) U
                (stepLink (Pi.single · 1) (ZMod.torusCast (cubeCount n (M * R t) L t) x) s) =
                  1) ∧
      ∀ H' : Set (ι → ZMod (cubeCount n (M * R t) L t)) →
          Set (ι → ZMod (cubeCount n (M * R t) L t)),
        (∀ D, (∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
            D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y) →
          physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R j ⁻¹' C →
          (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩ D).Nonempty →
          H' D = regionBox (H' D) ∧ (∀ c ∈ H' D, ∀ c' ∈ H' D, ChainIn (H' D) c c') ∧
            componentHull (physicalCell n M L R) h t D ⊆ H' D ∧ H' D ⊆ cubeInterior 1 D) →
        ∀ {F : (LatticeLink (ι → ZMod (cubeCount n (M * R t) L t)) ι → G) → E},
        StronglyMeasurable F →
        (∀ u : (ι → ZMod (cubeCount n (M * R t) L t)) → G, u w = 1 →
          (∀ c, ((∀ μ, (c μ - w μ).val < m) →
              c ∈ ⋃ D ∈ {D | (∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
                  D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y) ∧
                physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R j ⁻¹' C ∧
                (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩
                  D).Nonempty}, H' D) →
            u c = 1) →
          ∀ U, F (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
            F U) →
        ∫ U, F U ∂(Measure.pi fun _ ↦ ν) =
          ∫ U, F (fun l ↦ if ∃ x ∈ Icc (ZMod.torusLift w)
              (ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) \
                ZMod.torusCast (cubeCount n (M * R t) L t) ⁻¹'
                  ⋃ D ∈ {D | (∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
                      D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y) ∧
                    physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R j ⁻¹' C ∧
                    (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩
                      D).Nonempty}, H' D,
              x ≠ ZMod.torusLift w ∧ ∃ s, stepTarget (Pi.single · 1) x s = parent x ∧
                l = stepLink (Pi.single · 1) (ZMod.torusCast _ x) s then 1 else U l)
            ∂(Measure.pi fun _ ↦ ν) := by
  obtain ⟨w, hw⟩ := hC.2.1.exists_cubeNbhd_one_physicalCell hj hℓ (by omega)
  have hw' : ∀ y ∈ largeFieldRegion (physicalCell n M L R) h t, physicalCell n M L R t ⁻¹'
      regionComponent (largeFieldRegion (physicalCell n M L R) h t) y ⊆
        physicalCell n M L R j ⁻¹' C →
      ∀ c ∈ cubeNbhd 1 (regionComponent (largeFieldRegion (physicalCell n M L R) h t) y),
        ∀ μ, (c μ - w μ).val < m := fun _ _ hyC c hc μ ↦ (hw _ hyC c hc μ).trans_le hm
  -- the envelopes: the components of `Z_t` inside `C` meeting `E₅(Ω_tᶜ)`
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Set (Set (ι → ZMod (cubeCount n (M * R t) L t))),
      𝒦 = {D | (∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
          D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y) ∧
        physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R j ⁻¹' C ∧
        (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩ D).Nonempty} :=
    ⟨_, rfl⟩
  have hmem : ∀ D ∈ 𝒦, (∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
        D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y) ∧
      physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R j ⁻¹' C ∧
      (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩ D).Nonempty :=
    fun D hD ↦ by rw [h𝒦] at hD; exact hD
  have : Fintype ↥𝒦 := Fintype.ofFinite _
  have hcard : Fintype.card ↥𝒦 ≤ (100 * ℓ) ^ Fintype.card ι := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    refine (ncard_le_ncard ?_ (toFinite _)).trans
      (hC.2.1.ncard_regionComponent_le_physicalCell hj hℓ
        (largeFieldRegion (physicalCell n M L R) h t))
    rw [h𝒦]
    rintro D ⟨⟨y, hy, hD⟩, hpre, -⟩
    exact ⟨y, hy, hD, hpre⟩
  have hK : ∀ i : ↥𝒦, ∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
      (i : Set _) = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y ∧
      physicalCell n M L R t ⁻¹' regionComponent (largeFieldRegion (physicalCell n M L R) h t) y ⊆
        physicalCell n M L R j ⁻¹' C ∧
      (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩
        regionComponent (largeFieldRegion (physicalCell n M L R) h t) y).Nonempty := fun i ↦ by
    obtain ⟨⟨y, hy, hD⟩, hpre, hne⟩ := hmem _ i.2
    exact ⟨y, hy, hD, hD ▸ hpre, hD ▸ hne⟩
  -- the hull of an envelope is a nonempty chain-connected box in `E₁` of it
  have hH : ∀ i : ↥𝒦, componentHull (physicalCell n M L R) h t i =
        regionBox (componentHull (physicalCell n M L R) h t i) ∧
      (∀ c ∈ componentHull (physicalCell n M L R) h t i,
        ∀ c' ∈ componentHull (physicalCell n M L R) h t i,
          ChainIn (componentHull (physicalCell n M L R) h t i) c c') ∧
      (componentHull (physicalCell n M L R) h t i).Nonempty ∧
      componentHull (physicalCell n M L R) h t i ⊆ cubeInterior 1 (i : Set _) := fun i ↦ by
    obtain ⟨y, hy, hD, hpre, hne⟩ := hK i
    rw [hD]
    have hbox := hC.regionComponent_eq_regionBox_of_subset ht htj hy hpre
    obtain ⟨-, -, -, -, -, -, hR, -⟩ := exists_componentHull_eq_image_Icc
      (cell := physicalCell n M L R) (h := h) hmN hbox
      (fun c hc c' hc' ↦ chainIn_regionComponent hc hc')
      (fun c hc ↦ hw' y hy hpre c (subset_cubeNbhd 1 _ hc)) hne
    exact ⟨hR.1, hR.2.1, hne.mono (inter_subset_componentHull (physicalCell n M L R) h t _),
      (subset_cubeNbhd 0 _).trans (cubeNbhd_componentHull_subset_cubeInterior_one
        (cell := physicalCell n M L R) (h := h) (s := 0) (by omega) hmN hbox (hw' y hy hpre))⟩
  obtain ⟨parent, rank, htree, hx, hcons⟩ :=
    exists_integral_eq_integral_envelopeGauge_of_window (E := E) ν hmN w
      (B := fun i : ↥𝒦 ↦ (i : Set _)) (H := fun i ↦ componentHull (physicalCell n M L R) h t i)
      (fun i ↦ by obtain ⟨y, hy, hD, hpre, -⟩ := hK i; rw [hD]
                  exact hC.regionComponent_eq_regionBox_of_subset ht htj hy hpre)
      (fun i ↦ by obtain ⟨y, -, hD, -, -⟩ := hK i; rw [hD]
                  exact fun c hc c' hc' ↦ chainIn_regionComponent hc hc')
      (fun i ↦ by obtain ⟨y, hy, hD, hpre, -⟩ := hK i; rw [hD]; exact hw' y hy hpre)
      (fun i l hil c hc c' hc' ↦ by
        obtain ⟨y, -, hD, -, -⟩ := hK i
        obtain ⟨y', -, hD', -, -⟩ := hK l
        rw [hD] at hc
        rw [hD'] at hc'
        exact not_cellsTouch_of_regionComponent_ne
          (fun he ↦ hil (Subtype.ext (hD.trans (he.trans hD'.symm)))) hc hc')
      (fun i ↦ (hH i).1) (fun i ↦ (hH i).2.1) (fun i ↦ (hH i).2.2.1) (fun i ↦ (hH i).2.2.2)
  -- the union of the hulls of the envelopes is the hull forest
  have hU : (⋃ i : ↥𝒦, componentHull (physicalCell n M L R) h t i) =
      hullForest (physicalCell n M L R) h j C t := by
    refine Subset.antisymm (iUnion_subset fun i c hc ↦ ?_) fun c hc ↦ ?_
    · obtain ⟨y, hy, hD, hpre, -⟩ := hK i
      rw [hD] at hc
      exact mem_biUnion (x := y) ⟨hy, hpre⟩ hc
    · obtain ⟨y, ⟨hy, hpre⟩, hc⟩ := mem_iUnion₂.1 hc
      by_cases hne : (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩
          regionComponent (largeFieldRegion (physicalCell n M L R) h t) y).Nonempty
      · refine mem_iUnion.2
          ⟨⟨regionComponent (largeFieldRegion (physicalCell n M L R) h t) y, ?_⟩, hc⟩
        rw [h𝒦]
        exact ⟨⟨y, hy, rfl⟩, hpre, hne⟩
      · rw [componentHull_eq_empty (cell := physicalCell n M L R) (h := h)
          (not_nonempty_iff_eq_empty.1 hne)] at hc
        exact hc.elim
  rw [hU] at htree hx
  have hb : (Fintype.card ι + 1) * (2 * Fintype.card ι * Fintype.card ↥𝒦 + 1) +
      Fintype.card ι + 2 ≤ (Fintype.card ι + 1) *
        (2 * Fintype.card ι * (100 * ℓ) ^ Fintype.card ι + 1) + Fintype.card ι + 2 := by
    gcongr
  -- the frame of the tree (rs44 §7)
  obtain ⟨Γ, hΓ, hΓ', hΓl, hfr⟩ := exists_pathFrame_rootWord_torusCast (G := G)
    ((ZMod.injOn_torusCast_Icc (N := cubeCount n (M * R t) L t) (a := ZMod.torusLift w)
      (b := ZMod.torusLift w + fun _ ↦ (m : ℤ) - 1) fun ν ↦ by
        simp only [Pi.add_apply, add_sub_cancel_left]
        omega).mono sdiff_subset) (fun x hx' hxr ↦ (htree x hx' hxr).1)
    (K := (Fintype.card ι + 1) * (m - 1))
    fun x hx' ↦ (hx x hx').imp fun _ ⟨hp, hpv, hps, hlen, _⟩ ↦ ⟨hp, hpv, hps, hlen⟩
  rw [ZMod.torusCast_torusLift] at hfr
  refine ⟨w, parent, rank, hw', htree, fun x hx' ↦ (hx x hx').imp
    fun _ ⟨hp, hpv, hps, hlen, hpc⟩ ↦
      ⟨hp, hpv, hps, hlen, hpc.trans hb⟩,
    ⟨Γ, hΓ, hΓ', hΓl, hfr⟩, fun H' hH' {F} hF hFu ↦ ?_⟩
  · have hU' : (⋃ i : ↥𝒦, H' i) = ⋃ D ∈ {D | (∃ y ∈ largeFieldRegion (physicalCell n M L R) h t,
          D = regionComponent (largeFieldRegion (physicalCell n M L R) h t) y) ∧
        physicalCell n M L R t ⁻¹' D ⊆ physicalCell n M L R j ⁻¹' C ∧
        (cubeInterior 5 (smallFieldComplement (physicalCell n M L R) h t) ∩ D).Nonempty},
          H' D := by
      rw [← h𝒦]
      exact (biUnion_eq_iUnion 𝒦 fun D _ ↦ H' D).symm
    have hK' : ∀ i : ↥𝒦, H' i = regionBox (H' i) ∧ (∀ c ∈ H' i, ∀ c' ∈ H' i, ChainIn (H' i) c c') ∧
        componentHull (physicalCell n M L R) h t i ⊆ H' i ∧ H' i ⊆ cubeInterior 1 (i : Set _) :=
      fun i ↦ by
        have hi := hmem _ i.2
        exact hH' i hi.1 hi.2.1 hi.2.2
    have key := hcons (fun i ↦ H' i) (fun i ↦ (hK' i).1) (fun i ↦ (hK' i).2.1)
      (fun i ↦ (hK' i).2.2.1) (fun i ↦ (hK' i).2.2.2) hF
      (fun u hu₀ hu U ↦ hFu u hu₀ (fun c hc ↦ hu c fun hcw ↦ by rw [hU']; exact hc hcw) U)
    rwa [hU'] at key

end Gauge

end LatticeGauge.LargeField
