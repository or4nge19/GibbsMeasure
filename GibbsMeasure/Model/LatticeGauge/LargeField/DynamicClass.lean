/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Islands

/-!
# The dynamic class of YM4_500: single boxes, quiet windows, quarantine

`YM4_sketch_500.tex` (Yang--Mills-LLM-experiment `5d883a6`; cited `500:L…`), (2a), "Where it
acts", 500:L17575: with the depth `k_♭ = k - 𝖭_k ≥ 1`, a component `X` of `Z_k` belongs to the
dynamic class, on which the operation `𝐑` of level `k` acts, when (single boxes, size) for
`k_♭ ≤ i ≤ k` the set `X ∩ Z_i` is a single component of `Z_i` and is small; (quiet) for
`k_♭ < i ≤ k`, step `i` creates nothing in it and `X ∩ Z_i = Φ_i(X ∩ Z_{i-1})`, the free evolution
`Φ_t(Y) = bx(Ŷ^{∼10})` of 500:L17328; (quarantine) no operation of a level in `[k_♭, k)` has
acted on it. The class is mandatory, 500:L18564–18565: "the dynamic class includes the component.
It cannot be withheld."

* `IsDynamicClass`: the class, on the host history data (`HistoryStep`, `largeFieldRegion`,
  `creationRegion`); `X ∩ Z_i` is the set of points of the torus in both, `Ŷ` the cells of level
  `i` of its points. Both `O(1)` of 500:L17317 (the boxing `bx`) and 500:L17575 ("small") are read
  as the host's `100` (`HistoryStep.regionOf`, `FitsIn 100`).
* `IsDynamicHistory`: an admissible history (`IsAdmissibleHistory`) whose operations act at every
  level exactly on the class (500:L17575, L18564–18565).
* Witnesses: `isDynamicClass_of_wait_eq_zero`; `not_isDynamicClass_of_le_wait` (500:L17583, "as
  long as `k ≤ 𝖭_k` the class is empty"); `isDynamicHistory_of_quiet`.
* **The host class contains it**: `IsDynamicClass.acceptsAction` (the class (i)–(ii) of CMP 122
  p. 178, onto cells). The two classes are not claimed equal: `AcceptsAction` has neither the
  single trace, nor the quarantine, nor the free-evolution equation (Codex rs92 §9).
* **The traces are boxes** (Codex rs92 §2.1): `IsDynamicClass.eq_regionBox`,
  `IsDynamicClass.exists_trace_eq_regionBox`.
* **The quiet traces are ten-cell enlargements of their hulls** (500:L17579, `Z_i ∩ X = H_i^{[10]}`
  for `k_♭ < i ≤ k`; rs92 (2.1)): `IsDynamicClass.preimage_inter_eq_of_hull_eq` (a box hull),
  and at the physical cells, where the hull of a box is a box
  (`IsDynamicClass.exists_hull_eq_image_integerBox`),
  `IsDynamicClass.exists_preimage_inter_eq_cubeNbhd_ten`. Boxing fixes a box
  (`boxing_image_integerBox`).
* **The small-field complement inside the class** (500:L17578, `Ω_iᶜ ∩ X = H_i^{[8]}`):
  `IsDynamicClass.preimage_inter_smallFieldComplement_eq` (admissible history, onto cells; the
  trace at every window level, `IsDynamicClass.exists_trace`). The prepared last annulus
  `E = Z″_{h+1}(X)`, `H = ((Ω″_{h+1})^{∼2})ᶜ ∩ X` of rs92 (2.2) is a box shell on the `V_h`
  lattice: `IsDynamicClass.exists_preparedAnnulus_eq_box` (`LargeField.PreparedAnnulus`).

**Scope.** YM4_500 boxed class; NOT CMP 122's original histories.
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

variable {ι X : Type*} {Nc : ℕ → ℕ} (cell : (j : ℕ) → X → (ι → ZMod (Nc j)))
  (h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j)))

/-- **The dynamic class of level `k`** (500:L17575, with the free evolution of 500:L17328): `C`
(the source's `X`) is a component of `Z_k`, the depth `k_♭ = k - 𝖭_k` is at least `1`, `C` fits
in `100` cells (size); for `k_♭ ≤ i < k` the points of `C ∩ Z_i` are those of one component of
`Z_i` fitting in `100` cells of level `i` (single boxes; at `i = k` the trace is `C`); for
`k_♭ < i ≤ k` the creation set `𝒲^∧_i` misses `C` and `C ∩ Z_i = bx((C ∩ Z_{i-1})^∧∼10)` (quiet:
no creation, no joining); and no component acted upon at a level of `[k_♭, k)` meets the points
of `C` (quarantine). -/
def IsDynamicClass (Nwait : ℕ → ℕ) (k : ℕ) (C : Set (ι → ZMod (Nc k))) : Prop :=
  (∃ x ∈ largeFieldRegion cell h k, C = regionComponent (largeFieldRegion cell h k) x) ∧
    Nwait k < k ∧ FitsIn 100 C ∧
    (∀ i, k - Nwait k ≤ i → i < k → ∃ y ∈ largeFieldRegion cell h i,
      cell k ⁻¹' C ∩ cell i ⁻¹' largeFieldRegion cell h i =
          cell i ⁻¹' regionComponent (largeFieldRegion cell h i) y ∧
        FitsIn 100 (regionComponent (largeFieldRegion cell h i) y)) ∧
    (∀ i, k - Nwait k < i → i ≤ k →
      Disjoint (cell k ⁻¹' C) (cell i ⁻¹' creationRegion h i) ∧
        cell k ⁻¹' C ∩ cell i ⁻¹' largeFieldRegion cell h i =
          cell i ⁻¹' boxing 100 (cubeNbhd 10 (cell i ''
            (cell k ⁻¹' C ∩ cell (i - 1) ⁻¹' largeFieldRegion cell h (i - 1))))) ∧
    ∀ s, k - Nwait k ≤ s → s < k → ∀ D ∈ (h s).acted, Disjoint (cell s ⁻¹' D) (cell k ⁻¹' C)

/-- **A history of the dynamic class up to level `k`** (500:L17575, L18564–18565): an admissible
history whose operation of every level `1 ≤ j ≤ k` acts exactly on the components of the
dynamic class of level `j` (none is withheld, none is added). -/
def IsDynamicHistory (Nwait : ℕ → ℕ) (k : ℕ) : Prop :=
  IsAdmissibleHistory cell h Nwait k ∧
    ∀ j, 1 ≤ j → j ≤ k → ∀ C, C ∈ (h j).acted ↔ IsDynamicClass cell h Nwait j C

/-- **Witness**: with no waiting (`𝖭_k = 0`, `k ≥ 1`) every component of `Z_k` fitting in `100`
cells per axis is in the dynamic class; the windows are empty. -/
theorem isDynamicClass_of_wait_eq_zero {Nwait : ℕ → ℕ} {k : ℕ} (hN : Nwait k = 0) (hk : 1 ≤ k)
    {x : ι → ZMod (Nc k)} (hx : x ∈ largeFieldRegion cell h k)
    (hfit : FitsIn 100 (regionComponent (largeFieldRegion cell h k) x)) :
    IsDynamicClass cell h Nwait k (regionComponent (largeFieldRegion cell h k) x) :=
  ⟨⟨x, hx, rfl⟩, by omega, hfit, fun i hi hik ↦ by omega, fun i hi hik ↦ by omega,
    fun s hs hsk ↦ by omega⟩

/-- **The class is empty at the first levels** (500:L17583, "as long as `k ≤ 𝖭_k` the class is
empty"): the depth condition fails. -/
theorem not_isDynamicClass_of_le_wait {Nwait : ℕ → ℕ} {k : ℕ} (hk : k ≤ Nwait k)
    (C : Set (ι → ZMod (Nc k))) : ¬ IsDynamicClass cell h Nwait k C := fun hC ↦ by
  have := hC.2.1
  omega

/-- **Witness**: a history whose steps find no cubes, stop at stage `0` and act on nothing, with
waiting depths `𝖭_j ≥ j`, is a history of the dynamic class (the class is empty at every
level). -/
theorem isDynamicHistory_of_quiet (Nwait : ℕ → ℕ) (k : ℕ)
    (hq : ∀ j, (h j).stop = 0 ∧ (h j).tested 0 = ∅ ∧ (h j).acted = ∅) (hN : ∀ j, j ≤ Nwait j) :
    IsDynamicHistory cell h Nwait k := by
  refine ⟨isAdmissibleHistory_of_quiet cell h Nwait k hq, fun j _ _ C ↦ ?_⟩
  rw [(hq j).2.2]
  exact ⟨fun hC ↦ hC.elim, fun hC ↦ (not_isDynamicClass_of_le_wait cell h (hN j) C hC).elim⟩

variable {cell h}

/-- **The entrance is mandatory** (500:L18564–18565, "the dynamic class includes the component.
It cannot be withheld"): along a history of the dynamic class a component of the class of level
`j` is acted upon at level `j`. -/
theorem IsDynamicHistory.mem_acted {Nwait : ℕ → ℕ} {k j : ℕ}
    (hh : IsDynamicHistory cell h Nwait k) (hj : 1 ≤ j) (hjk : j ≤ k)
    {C : Set (ι → ZMod (Nc j))} (hC : IsDynamicClass cell h Nwait j C) : C ∈ (h j).acted :=
  ((hh.2 j hj hjk C).2 hC)

/-- **Nothing is acted upon at the first levels** (500:L17583, "so `𝐑` does nothing at the first
levels"). -/
theorem IsDynamicHistory.acted_eq_empty_of_le_wait {Nwait : ℕ → ℕ} {k j : ℕ}
    (hh : IsDynamicHistory cell h Nwait k) (hj : 1 ≤ j) (hjk : j ≤ k) (hjN : j ≤ Nwait j) :
    (h j).acted = ∅ :=
  eq_empty_of_forall_notMem fun C hC ↦
    not_isDynamicClass_of_le_wait cell h hjN C ((hh.2 j hj hjk C).1 hC)

/-- **The dynamic class lies in the host class** (the class (i)–(ii) of CMP 122 p. 178,
`AcceptsAction`): size is (i), quiet gives the no-creation clause, and single boxes give the tail
of (ii) when the cells of the window levels are onto (each component of `Z_t` inside `C` then
has a point, hence is the single trace). The converse is not claimed (Codex rs92 §9). -/
theorem IsDynamicClass.acceptsAction {Nwait : ℕ → ℕ} {k : ℕ} {C : Set (ι → ZMod (Nc k))}
    (hC : IsDynamicClass cell h Nwait k C)
    (hsurj : ∀ t, k - Nwait k < t → t < k → Function.Surjective (cell t)) :
    AcceptsAction cell h Nwait k C := by
  obtain ⟨hcomp, hdepth, hfit, hsingle, hquiet, -⟩ := hC
  refine ⟨hcomp, hfit, hdepth.le, fun t ht htk ↦ (hquiet t ht htk).1,
    fun t ht htk y hy hyC ↦ ?_⟩
  obtain ⟨y₀, -, hy₀, hfit₀⟩ := hsingle t ht.le htk
  obtain ⟨p, hp⟩ := hsurj t ht htk y
  have hpy : p ∈ cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y := by
    rw [mem_preimage, hp]
    exact mem_regionComponent_self hy
  have hp₀ : p ∈ cell t ⁻¹' regionComponent (largeFieldRegion cell h t) y₀ := by
    rw [← hy₀]
    exact ⟨hyC hpy, by rw [mem_preimage, hp]; exact hy⟩
  rw [mem_preimage, hp] at hp₀
  rwa [regionComponent_eq_of_mem hp₀]

/-- **A component of the dynamic class is a box** (500:L17575 size, with the boxed fixed point
of 500:L17317; CMP 119 p. 255 after (2.3)). -/
theorem IsDynamicClass.eq_regionBox [Finite ι] {Nwait : ℕ → ℕ} {k : ℕ} [NeZero (Nc k)]
    {C : Set (ι → ZMod (Nc k))} (hC : IsDynamicClass cell h Nwait k C) : C = regionBox C := by
  obtain ⟨⟨x, hx, rfl⟩, -, hfit, -⟩ := hC
  exact regionComponent_largeFieldRegion_eq_regionBox cell h hx hfit

/-- **The traces of a component of the dynamic class are boxes** (Codex rs92 §2.1: "all these
traces are boxes"): for `k_♭ ≤ i < k` the points of `C ∩ Z_i` are those of a component of `Z_i`
that is its own box (a small component of the boxed region `Z_i`). -/
theorem IsDynamicClass.exists_trace_eq_regionBox [Finite ι] {Nwait : ℕ → ℕ} {k i : ℕ}
    [NeZero (Nc i)] {C : Set (ι → ZMod (Nc k))} (hC : IsDynamicClass cell h Nwait k C)
    (hi : k - Nwait k ≤ i) (hik : i < k) :
    ∃ y ∈ largeFieldRegion cell h i,
      cell k ⁻¹' C ∩ cell i ⁻¹' largeFieldRegion cell h i =
          cell i ⁻¹' regionComponent (largeFieldRegion cell h i) y ∧
        regionComponent (largeFieldRegion cell h i) y =
          regionBox (regionComponent (largeFieldRegion cell h i) y) := by
  obtain ⟨y, hy, htr, hfit⟩ := hC.2.2.2.1 i hi hik
  exact ⟨y, hy, htr, regionComponent_largeFieldRegion_eq_regionBox cell h hy hfit⟩

/-! ### The quiet traces are concentric boxes (500:L17577–17583) -/

/-- **The box of the image of an integer box adds nothing**: every cell whose coordinates are
coordinates of cells of the image of `integerBox a b` lies in that image. -/
theorem regionBox_image_integerBox_subset {N : ℕ} (a b : ι → ℤ) :
    regionBox (ZMod.torusCast N '' integerBox a b) ⊆ ZMod.torusCast N '' integerBox a b := by
  intro x hx
  rw [mem_image_torusCast_integerBox]
  intro ν
  obtain ⟨c, hc, hcx⟩ := hx ν
  obtain ⟨p, hpa, hpb, hp⟩ := mem_image_torusCast_integerBox.1 hc ν
  exact ⟨p, hpa, hpb, hp.trans hcx⟩

/-- **Boxing does not change a box** (the image of an integer box), at every size `s`. -/
theorem boxing_image_integerBox (s : ℕ) {N : ℕ} (a b : ι → ℤ) :
    boxing s (ZMod.torusCast N '' integerBox a b) = ZMod.torusCast N '' integerBox a b :=
  boxing_eq_self_of_regionBox_subset (regionBox_image_integerBox_subset a b)

/-- **The quiet trace is the ten-cell enlargement of the hull** (500:L17579, `Z_i ∩ X = H_i^{[10]}`
for `k_♭ < i ≤ k`): if the hull `H_i`, the cells of level `i` of the points of `C ∩ Z_{i-1}`, is
the box `[a, b]`, the points of `C ∩ Z_i` are those of the box `[a - 10, b + 10]` (the free
evolution boxes nothing further). -/
theorem IsDynamicClass.preimage_inter_eq_of_hull_eq {Nwait : ℕ → ℕ} {k i : ℕ}
    {C : Set (ι → ZMod (Nc k))} (hC : IsDynamicClass cell h Nwait k C) (hi : k - Nwait k < i)
    (hik : i ≤ k) {a b : ι → ℤ} (hab : a ≤ b)
    (hH : cell i '' (cell k ⁻¹' C ∩ cell (i - 1) ⁻¹' largeFieldRegion cell h (i - 1)) =
      ZMod.torusCast (Nc i) '' integerBox a b) :
    cell k ⁻¹' C ∩ cell i ⁻¹' largeFieldRegion cell h i =
      cell i ⁻¹' (ZMod.torusCast (Nc i) '' integerBox (fun ν ↦ a ν - 10) (fun ν ↦ b ν + 10)) := by
  rw [(hC.2.2.2.2.1 i hi hik).2, hH, cubeNbhd_image_integerBox 10 hab, boxing_image_integerBox]
  simp only [Nat.cast_ofNat]

/-- **At the physical cells the hull of a quiet trace is a box** (Codex rs92 §2.1, "`H_j` is the
coordinatewise cell hull of the preceding box; it is again a box"): for `k_♭ < i ≤ k`, the cells
of level `i` of the points of `C ∩ Z_{i-1}` form the image of a nonempty integer box, when the
level `i - 1` has more than `100` cells per axis and the cells of the levels `i - 1`, `i` tile the
torus. -/
theorem IsDynamicClass.exists_hull_eq_image_integerBox [Finite ι] [LinearOrder ι]
    {n M L : ℕ} {R : ℕ → ℕ} [NeZero n]
    {h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))} {Nwait : ℕ → ℕ} {k i : ℕ}
    {C : Set (ι → ZMod (cubeCount n (M * R k) L k))}
    (hC : IsDynamicClass (physicalCell n M L R) h Nwait k C) (hi : k - Nwait k < i) (hik : i ≤ k)
    (hN : 100 < cubeCount n (M * R (i - 1)) L (i - 1)) (hdi : M * R i * L ^ i ∣ n)
    (hdi' : M * R (i - 1) * L ^ (i - 1) ∣ n) :
    ∃ a b : ι → ℤ, a ≤ b ∧ physicalCell n M L R i '' (physicalCell n M L R k ⁻¹' C ∩
        physicalCell n M L R (i - 1) ⁻¹' largeFieldRegion (physicalCell n M L R) h (i - 1)) =
      ZMod.torusCast _ '' integerBox a b := by
  have : NeZero (cubeCount n (M * R (i - 1)) L (i - 1)) := ⟨by omega⟩
  obtain ⟨y, hy, htr, hfit⟩ := hC.2.2.2.1 (i - 1) (by omega) (by omega)
  obtain ⟨a, b, hab, -, hbox⟩ := exists_regionBox_eq_image_integerBox hN hy hfit
  have hD := (regionComponent_largeFieldRegion_eq_regionBox _ h hy hfit).trans hbox
  rw [htr, hD, physicalCell_image_preimage_image_integerBox hdi hdi' hab]
  refine ⟨_, _, fun ν ↦ ?_, rfl⟩
  have hc : 0 < M * R (i - 1) * L ^ (i - 1) := Nat.pos_of_dvd_of_pos hdi' (NeZero.pos n)
  have hd : 0 < M * R i * L ^ i := Nat.pos_of_dvd_of_pos hdi (NeZero.pos n)
  have hc' : (1 : ℤ) ≤ (M * R (i - 1) * L ^ (i - 1) : ℕ) := by exact_mod_cast hc
  have hab' := hab ν
  refine Int.ediv_le_ediv (by exact_mod_cast hd) ?_
  nlinarith

/-- **The quiet traces at the physical cells** (500:L17579, `Z_i ∩ X = H_i^{[10]}`,
`k_♭ < i ≤ k`; Codex rs92 (2.1)): the hull `H_i` of the points of `C ∩ Z_{i-1}` is a nonempty
box `[a, b]` of cells of level `i`, and the points of `C ∩ Z_i` are those of `[a - 10, b + 10]`. -/
theorem IsDynamicClass.exists_preimage_inter_eq_cubeNbhd_ten [Finite ι] [LinearOrder ι]
    {n M L : ℕ} {R : ℕ → ℕ} [NeZero n]
    {h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount n (M * R j) L j))} {Nwait : ℕ → ℕ} {k i : ℕ}
    {C : Set (ι → ZMod (cubeCount n (M * R k) L k))}
    (hC : IsDynamicClass (physicalCell n M L R) h Nwait k C) (hi : k - Nwait k < i) (hik : i ≤ k)
    (hN : 100 < cubeCount n (M * R (i - 1)) L (i - 1)) (hdi : M * R i * L ^ i ∣ n)
    (hdi' : M * R (i - 1) * L ^ (i - 1) ∣ n) :
    ∃ a b : ι → ℤ, a ≤ b ∧ physicalCell n M L R i '' (physicalCell n M L R k ⁻¹' C ∩
        physicalCell n M L R (i - 1) ⁻¹' largeFieldRegion (physicalCell n M L R) h (i - 1)) =
          ZMod.torusCast _ '' integerBox a b ∧
      physicalCell n M L R k ⁻¹' C ∩
          physicalCell n M L R i ⁻¹' largeFieldRegion (physicalCell n M L R) h i =
        physicalCell n M L R i ⁻¹'
          (ZMod.torusCast _ '' integerBox (fun ν ↦ a ν - 10) (fun ν ↦ b ν + 10)) := by
  obtain ⟨a, b, hab, hH⟩ := hC.exists_hull_eq_image_integerBox hi hik hN hdi hdi'
  exact ⟨a, b, hab, hH, hC.preimage_inter_eq_of_hull_eq hi hik hab hH⟩

/-- **The trace at every level of the window** (500:L17575, single boxes; at `i = k` the trace
is `C` itself): for `k_♭ ≤ i ≤ k` the points of `C ∩ Z_i` are those of one component of `Z_i`. -/
theorem IsDynamicClass.exists_trace {Nwait : ℕ → ℕ} {k i : ℕ} {C : Set (ι → ZMod (Nc k))}
    (hC : IsDynamicClass cell h Nwait k C) (hi : k - Nwait k ≤ i) (hik : i ≤ k) :
    ∃ y ∈ largeFieldRegion cell h i, cell k ⁻¹' C ∩ cell i ⁻¹' largeFieldRegion cell h i =
      cell i ⁻¹' regionComponent (largeFieldRegion cell h i) y := by
  rcases hik.lt_or_eq with hlt | rfl
  · obtain ⟨y, hy, htr, -⟩ := hC.2.2.2.1 i hi hlt
    exact ⟨y, hy, htr⟩
  · obtain ⟨⟨x, hx, rfl⟩, -⟩ := hC
    exact ⟨x, hx, inter_eq_left.2 (preimage_mono (regionComponent_subset _ x))⟩

/-- **The small-field complement inside a component of the dynamic class** (500:L17578,
`Ω_iᶜ ∩ X = H_i^{[8]}` for `k_♭ < i ≤ k`; Codex rs92 (2.1)): along an admissible history with
onto cells of level `i`, the points of `C` in `Ω_iᶜ` are those of the eight-cell enlargement of the
hull `H_i` of the points of `C ∩ Z_{i-1}`. Quiet excludes the pokes of `P′̃⁴` and `Q′̃²` (their
seeds would be creations in the trace); the single trace makes every cell of `Ŷ_i` within eight
cells of a cell of `C` a cell of `H_i`; quarantine keeps `H_i` inside `Ŷ_i`. -/
theorem IsDynamicClass.preimage_inter_smallFieldComplement_eq {Nwait : ℕ → ℕ} {k i : ℕ}
    {C : Set (ι → ZMod (Nc k))} (hh : IsAdmissibleHistory cell h Nwait k)
    (hC : IsDynamicClass cell h Nwait k C) (hi : k - Nwait k < i) (hik : i ≤ k)
    (hsurj : Function.Surjective (cell i)) :
    cell k ⁻¹' C ∩ cell i ⁻¹' smallFieldComplement cell h i = cell i ⁻¹' cubeNbhd 8
      (cell i '' (cell k ⁻¹' C ∩ cell (i - 1) ⁻¹' largeFieldRegion cell h (i - 1))) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  have hquiet := hC.2.2.2.2.1 (j + 1) hi hik
  rw [Nat.add_sub_cancel] at hquiet ⊢
  have hj1 : 1 ≤ j := by have := hC.2.1; omega
  obtain ⟨y, -, htr⟩ := hC.exists_trace (i := j + 1) hi.le hik
  have hΩZ : smallFieldComplement cell h (j + 1) ⊆ largeFieldRegion cell h (j + 1) :=
    fun c hc ↦ cubeNbhd_two_subset_largeFieldRegion cell h _ (subset_cubeNbhd 2 _ hc)
  have hmem : ∀ p, p ∈ cell k ⁻¹' C → cell (j + 1) p ∈ largeFieldRegion cell h (j + 1) →
      cell (j + 1) p ∈ regionComponent (largeFieldRegion cell h (j + 1)) y := fun p hp hpZ ↦ by
    have : p ∈ cell k ⁻¹' C ∩ cell (j + 1) ⁻¹' largeFieldRegion cell h (j + 1) := ⟨hp, hpZ⟩
    rw [htr] at this
    exact this
  have hback : ∀ c ∈ regionComponent (largeFieldRegion cell h (j + 1)) y, ∀ q,
      cell (j + 1) q = c → q ∈ cell k ⁻¹' C := fun c hc q hq ↦ by
    have : q ∈ cell (j + 1) ⁻¹' regionComponent (largeFieldRegion cell h (j + 1)) y := by
      rw [mem_preimage, hq]
      exact hc
    rw [← htr] at this
    exact this.1
  have hchain : ∀ {c w}, c ∈ regionComponent (largeFieldRegion cell h (j + 1)) y →
      ChainIn (largeFieldRegion cell h (j + 1)) c w →
        w ∈ regionComponent (largeFieldRegion cell h (j + 1)) y :=
    fun hc hcw ↦ ⟨hcw.mem hc.1, hc.2.trans hcw⟩
  have hpoke : ∀ p, cell (j + 1) p ∈ regionComponent (largeFieldRegion cell h (j + 1)) y →
      ∀ (S : Set (ι → ZMod (Nc (j + 1)))), S ⊆ creationRegion h (j + 1) → ∀ w ∈ S,
        ChainIn (largeFieldRegion cell h (j + 1)) (cell (j + 1) p) w → False := by
    intro p hc S hS w hw hcw
    obtain ⟨q, rfl⟩ := hsurj w
    exact Set.disjoint_left.1 hquiet.1 (hback _ (hchain hc hcw) q rfl) (hS hw)
  ext p
  constructor
  · rintro ⟨hpC, hpΩ⟩
    have hc := hmem p hpC (hΩZ hpΩ)
    rcases hpΩ with (hQ | hP) | hY
    · obtain ⟨w, hw, hcw⟩ := exists_chainIn_cubeNbhd 2 _ _ hQ
      exact (hpoke p hc _ (fun _ hx ↦ by
        rw [creationRegion_eq]
        exact mem_union_left _ (mem_union_left _ (mem_union_right _ hx))) w hw
        (hcw.mono fun _ hx ↦ hΩZ (mem_union_left _ (mem_union_left _ hx)))).elim
    · obtain ⟨w, hw, hcw⟩ := exists_chainIn_cubeNbhd 4 _ _ hP
      exact (hpoke p hc _ (fun _ hx ↦ by
        rw [creationRegion_eq]
        exact mem_union_left _ (mem_union_left _ (mem_union_left _ hx))) w hw
        (hcw.mono fun _ hx ↦ hΩZ (mem_union_left _ (mem_union_right _ hx)))).elim
    · obtain ⟨t, ht, hct⟩ := hY
      have h1 := chainIn_add_of_forall_mem (X := cubeNbhd 8 (incomingHull cell h (j + 1)))
        (y := cell (j + 1) p + fun ν ↦ (t ν : ZMod (Nc (j + 1)))) (t := -t) (r := 8)
        (fun ν ↦ by simpa using ht ν) fun s hs ↦ ⟨-s, fun ν ↦ by simpa using hs ν, by
          have e : (((cell (j + 1) p + fun ν ↦ (t ν : ZMod (Nc (j + 1)))) +
              fun ν ↦ (s ν : ZMod (Nc (j + 1)))) + fun ν ↦ ((-s) ν : ZMod (Nc (j + 1)))) =
                cell (j + 1) p + fun ν ↦ (t ν : ZMod (Nc (j + 1))) := funext fun ν ↦ by simp
          rw [e]
          exact hct⟩
      have e : ((cell (j + 1) p + fun ν ↦ (t ν : ZMod (Nc (j + 1)))) +
          fun ν ↦ ((-t) ν : ZMod (Nc (j + 1)))) = cell (j + 1) p := funext fun ν ↦ by simp
      rw [e] at h1
      have hwD := hchain hc (h1.symm.mono fun _ hx ↦ hΩZ (mem_union_right _ hx))
      obtain ⟨q, hq, hqw⟩ := hct
      exact ⟨t, ht, q, ⟨hback _ hwD q hqw, hh.postRegion_subset_largeFieldRegion hj1 (by omega)
        hq⟩, hqw⟩
  · intro hp
    have hHY : cell (j + 1) '' (cell k ⁻¹' C ∩ cell j ⁻¹' largeFieldRegion cell h j) ⊆
        incomingHull cell h (j + 1) := by
      rintro _ ⟨q, ⟨hqC, hqZ⟩, rfl⟩
      exact ⟨q, diff_sUnion_acted_subset_postRegion cell h hj1 ⟨hqZ, fun ⟨D, hD, hqD⟩ ↦
        Set.disjoint_left.1 (hC.2.2.2.2.2 j (by omega) (by omega) D hD) hqD hqC⟩, rfl⟩
    refine ⟨?_, mem_union_right _ (cubeNbhd_mono 8 hHY hp)⟩
    have h10 : p ∈ cell (j + 1) ⁻¹' boxing 100 (cubeNbhd 10
        (cell (j + 1) '' (cell k ⁻¹' C ∩ cell j ⁻¹' largeFieldRegion cell h j))) := by
      obtain ⟨t, ht, hpt⟩ := hp
      exact subset_boxing _ _ ⟨t, fun ν ↦ (ht ν).trans (by norm_num), hpt⟩
    rw [← hquiet.2] at h10
    exact h10.1

end LatticeGauge.LargeField
