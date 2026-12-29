/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DynamicClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparedDomains

/-!
# The prepared last annulus of YM4_500's dynamic class is a box shell on the `V_h` lattice

`YM4_sketch_500.tex` (Yang--Mills-LLM-experiment `5d883a6`; cited `500:L…`), 500:L17415: in a
component `X` of its class the operation of level `k` prepares a nest `Z″_l(X)`, `k_♭ < l ≤ k`,
of increasing boxes in `Ω_lᶜ ∩ X`; the preparation is CMP 122 (1989) 175, (1.11)–(1.12),
pp. 179–180 (`preparedDomains`, `Z″_j = (Ω_j^{∼5})ᶜ ∩ Z` below the top transition), and the
gauge of the last shell is fixed on `Z″_{h+1} ∖ (Ω″_{h+1}^{∼2})ᶜ`, the last two members of the
nest of rectangular parallelepipeds before (1.81), pp. 195–196 (Codex rs92 (2.2):
`E = Z″_{h+1}(X)`, `H = ((Ω″_{h+1})^{∼2})ᶜ ∩ X`, `h = k_♭`). Locators `A:n` are lines of the
extraction `reference_docs/1104178393/sections/1. The Basic Step of the Operation ℝ.md` (no scan):
(1.10) A:76, (1.11) A:82, (1.12) A:88, "all components of the domains `Z″_j` are also rectangular
parallelepipeds" A:96, `Ω″^{-2}_{h+1} = Ω^{-7}_{h+1}` A:650, the nest A:658. The extraction
prints the enlargements `∼5`, `∼2` as `-5`, `-2` (they compose additively, A:650); this file
reads them as enlargements, as `PreparedDomains` does.

* Host lemmas: `sub_lt_of_fitsIn_image_integerBox` (a fitting box does not wrap);
  `inter_compl_preimage_cubeNbhd_eq` (the `r`-layer erosion of a box of cubes inside a region is
  the box `[α + r, β - r]`); `physicalCell_preimage_image_integerBox_eq_cubeIndex` (a box of
  cells of side `M R_j L^j` is a box of `M`-cubes);
  `cubeIndex_preimage_image_integerBox_eq_towerIndex` (the `V_j` chart: a box of `M`-cubes of
  level `j + 1` is a box of the lattice of level `j`, `towerIndex`, with `L M` sites per cube
  side).
* `IsDynamicClass.exists_trace_fitsIn`: the trace at every level of the window is small.
* **`IsDynamicClass.exists_preparedAnnulus_eq_box`**: at a quiet level `j + 1` the prepared region
  `E = X ∖ Ω″_{j+1}` and `H = X ∖ (Ω″_{j+1})^{∼2}` are the sites of boxes `[a_E, b_E] ⊃ [a_H, b_H]`
  of the `V_j` lattice, `H` strictly inside `E` and nonempty, with `b_E - a_E ≤ 100 L M R_{j+1}`
  `V_j` bonds (rs92 (2.4), `C_b = 100`). From the two (2.1) theorems of `LargeField.DynamicClass`
  (`Ω_{j+1}ᶜ ∩ X = H^{[8]}`, `Z_{j+1} ∩ X = H^{[10]}`): `E` is the five-cube erosion of the box
  `H^{[8]}`, `H` its seven-cube erosion. At `j = k_♭` this is the source's last internal annulus.

**Scope.** YM4_500 boxed class; NOT CMP 122's original histories (those need not have rectangular
prepared domains: Divergences CMP122-PERIOD). The prepared domains are the carrier's uniform
(1.11) at `r = 5`; CMP 122a's top transition (1.10) is not used (the `N_0` top levels; the last
annulus is the bottom of the nest). Which boundary bonds of `E ∖ H` the source reads
(A:656, bonds meeting `∂Λ` in, bonds meeting `∂Ω″^{∼2}_{h+1}` out; A:664–A:686, the tree built of
bonds contained in `P₁ ∖ P₂`, bonds across `∂P₁` of the larger scale unless `P₁ = Λ`) is a
reading recorded in Divergences RS44-FILLING (W118 r88: the bonds with both ends in the site
shell when `Z″_{h+1} ≠ Λ`), not formalized here. That `Z″_{h+1} ≠ Λ^pr`, so that the last tree
carries no extra bond (A:686), is `sdiff_preparedDomains_ssubset_cubeGrow` (a reduction on a
domain sequence and a cube region `Z ≠ univ`), from `eq_univ_of_cubeGrow_one_eq`; at the boxed
class, with `Z` the sites over the class (`Z ≠ univ` from `FitsIn.ne_univ`),
`IsDynamicClass.sdiff_preparedDomains_ssubset_cubeGrow` (the run's `Ω` still a hypothesis).
-/

@[expose] public section

open Set

namespace LatticeGauge.LargeField

/-! ### Boxes of cubes: fitting, erosion, and the change of unit -/

section Boxes

variable {ι : Type*}

/-- **A box that fits has short sides**: if the image in `(ℤ/N)^ι` of the integer box `[a, b]`
(`a ν ≤ b ν`) fits in `s < N` cells per axis, then `b ν - a ν < s` (the box does not wrap). -/
theorem sub_lt_of_fitsIn_image_integerBox {N : ℕ} [NeZero N] {s : ℕ} (hsN : s < N)
    {a b : ι → ℤ} (hab : ∀ ν, a ν ≤ b ν) (hfit : FitsIn s (ZMod.torusCast N '' integerBox a b))
    (ν : ι) : b ν - a ν < s := by
  classical
  obtain ⟨y, hy⟩ := hfit
  have hval : ∀ j : ℕ, (j : ℤ) ≤ b ν - a ν →
      ((((a ν : ℤ) : ZMod N) - y ν) + (j : ZMod N)).val < s := by
    intro j hj
    have h := hy _ ⟨Function.update a ν (a ν + j), fun μ ↦ ?_, rfl⟩ ν
    · rw [ZMod.torusCast_apply, Function.update_self] at h
      push_cast at h
      convert h using 2
      ring
    · rcases eq_or_ne μ ν with rfl | hμ
      · rw [Function.update_self]
        constructor <;> omega
      · rw [Function.update_of_ne hμ]
        exact ⟨le_rfl, hab μ⟩
  refine lt_of_not_ge fun hlt ↦ ?_
  have hv0 : ((((a ν : ℤ) : ZMod N) - y ν)).val < s := by
    simpa using hval 0 (by have := hab ν; omega)
  have h1 := hval (s - ((((a ν : ℤ) : ZMod N) - y ν)).val) (by omega)
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (show s - _ < N by omega),
    Nat.add_sub_cancel' hv0.le, Nat.mod_eq_of_lt hsN] at h1
  exact lt_irrefl _ h1

/-- **The erosion of a box inside a region** (the `r`-layer interior at cube side `s`): if the
sites of `Y` outside `W` are those of the box of cubes `[α, β]`, the box `[α - 1, β + 1]` lies in
`Y`, and the box does not wrap (`β ν - α ν + 1 < N_c`), then the sites of `Y` whose cube is not
within `r` layers of a cube meeting `W` are those of the box `[α + r, β - r]`. `W` need not be a
union of cubes. -/
theorem inter_compl_preimage_cubeNbhd_eq {n s Nc : ℕ} [NeZero n] (hn : n = s * Nc)
    {Y W : Set (ι → ZMod n)} {α β : ι → ℤ} (hwrap : ∀ ν, β ν - α ν + 1 < Nc)
    (hYW : Y ∩ Wᶜ = cubeIndex s Nc ⁻¹' (ZMod.torusCast Nc '' integerBox α β))
    (hY : cubeIndex s Nc ⁻¹' (ZMod.torusCast Nc '' integerBox (fun ν ↦ α ν - 1)
      (fun ν ↦ β ν + 1)) ⊆ Y) (r : ℕ) :
    Y ∩ (cubeIndex s Nc ⁻¹' cubeNbhd r (cubeIndex s Nc '' W))ᶜ =
      cubeIndex s Nc ⁻¹' (ZMod.torusCast Nc '' integerBox (fun ν ↦ α ν + r)
        (fun ν ↦ β ν - r)) := by
  classical
  have hsurj := cubeIndex_surjective (ι := ι) hn
  ext x
  constructor
  · rintro ⟨hxY, hxN⟩
    have hxW : x ∉ W := fun hxW ↦ hxN (subset_cubeNbhd r _ ⟨x, hxW, rfl⟩)
    have hx : x ∈ Y ∩ Wᶜ := ⟨hxY, hxW⟩
    rw [hYW] at hx
    obtain ⟨p, hp, hpx⟩ := hx
    have key : ∀ ν (q : ℤ), q < α ν ∨ β ν < q → α ν - 1 ≤ q → q ≤ β ν + 1 →
        |q - p ν| ≤ r → False := by
      intro ν q hq hq1 hq2 hqr
      obtain ⟨y, hy⟩ := hsurj (ZMod.torusCast Nc (Function.update p ν q))
      have hyY : y ∈ Y := hY (by
        rw [mem_preimage, hy]
        refine ⟨_, fun μ ↦ ?_, rfl⟩
        rcases eq_or_ne μ ν with rfl | hμ
        · rw [Function.update_self]
          exact ⟨hq1, hq2⟩
        · rw [Function.update_of_ne hμ]
          have := hp μ
          dsimp only
          constructor <;> omega)
      have hyW : y ∈ W := by
        by_contra hyW
        have hy' : y ∈ Y ∩ Wᶜ := ⟨hyY, hyW⟩
        rw [hYW, mem_preimage, hy] at hy'
        obtain ⟨q', hq', hq'e⟩ := hy'
        have hν := congrFun hq'e ν
        rw [ZMod.torusCast_apply, ZMod.torusCast_apply, Function.update_self] at hν
        have hd : (Nc : ℤ) ∣ q - q' ν := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hν
        have h1 := hq' ν
        have h2 := hwrap ν
        have h0 := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
        omega
      refine hxN ⟨Function.update p ν q - p, fun μ ↦ ?_, y, hyW, ?_⟩
      · rcases eq_or_ne μ ν with rfl | hμ
        · rwa [Pi.sub_apply, Function.update_self]
        · rw [Pi.sub_apply, Function.update_of_ne hμ, sub_self, abs_zero]
          exact Nat.cast_nonneg r
      · rw [hy, ← hpx]
        funext μ
        simp only [ZMod.torusCast_apply, Pi.add_apply, Pi.sub_apply, Int.cast_sub]
        ring
    refine ⟨p, fun ν ↦ ⟨?_, ?_⟩, hpx⟩
    · dsimp only
      by_contra hlt
      have := hp ν
      exact key ν (α ν - 1) (Or.inl (by omega)) le_rfl (by omega)
        (by rw [abs_le]; constructor <;> omega)
    · dsimp only
      by_contra hlt
      have := hp ν
      exact key ν (β ν + 1) (Or.inr (by omega)) (by omega) le_rfl
        (by rw [abs_le]; constructor <;> omega)
  · rintro ⟨p, hp, hpx⟩
    have hx : x ∈ cubeIndex s Nc ⁻¹' (ZMod.torusCast Nc '' integerBox α β) :=
      ⟨p, fun ν ↦ by have := hp ν; dsimp only at this; constructor <;> omega, hpx⟩
    rw [← hYW] at hx
    refine ⟨hx.1, ?_⟩
    rintro ⟨t, ht, w, hwW, hw⟩
    have hw' : w ∈ Y ∩ Wᶜ := by
      rw [hYW, mem_preimage, hw, ← hpx]
      refine ⟨p + t, fun ν ↦ ?_, ?_⟩
      · have := hp ν
        have := abs_le.1 (ht ν)
        dsimp only at *
        rw [Pi.add_apply]
        constructor <;> omega
      · funext ν
        simp
    exact hw'.2 hwW

/-- **A box of physical cells is a box of `M`-cubes** (cells of side `M R_j L^j`, cubes of side
`M L^j`): the sites of the cell box `[a, b]` are those of the cube box `[R_j a, R_j b + R_j - 1]`,
when the cells tile the torus. -/
theorem physicalCell_preimage_image_integerBox_eq_cubeIndex {n M L j : ℕ} {R : ℕ → ℕ}
    [NeZero n] (hdvd : M * R j * L ^ j ∣ n) (a b : ι → ℤ) :
    physicalCell n M L R j ⁻¹' (ZMod.torusCast _ '' integerBox a b) =
      cubeIndex (M * L ^ j) (cubeCount n M L j) ⁻¹' (ZMod.torusCast _ '' integerBox
        (fun ν ↦ (R j : ℤ) * a ν) (fun ν ↦ (R j : ℤ) * b ν + R j - 1)) := by
  have hdvd' : M * L ^ j ∣ n := Dvd.dvd.trans ⟨R j, by ring⟩ hdvd
  rw [physicalCell_preimage_image_integerBox hdvd,
    cubeIndex_preimage_image_integerBox (N := cubeCount n M L j) (Nat.mul_div_cancel' hdvd').symm]
  refine congrArg _ (congrArg₂ _ (funext fun ν ↦ ?_) (funext fun ν ↦ ?_)) <;> push_cast <;> ring

/-- **The `V_j` chart of a box of `M`-cubes of level `j + 1`** (Codex rs92 (2.4): "a level-`h+1`
cell has `L M R_{h+1}` `V_h` bonds along a side"): in the tower `(ℤ/L^K N)^ι`, the sites of the
box `[p, q]` of cubes of side `M L^{j+1}` are those whose site of level `j` (`towerIndex`, the
lattice of spacing `L^j` carrying `V_j`) lies in the box `[L M p, L M q + L M - 1]`. -/
theorem cubeIndex_preimage_image_integerBox_eq_towerIndex {L N K M j : ℕ} [NeZero L] [NeZero N]
    (hjK : j ≤ K) (hdvd : M * L ^ (j + 1) ∣ towerSize L N K) (p q : ι → ℤ) :
    cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ⁻¹'
        (ZMod.torusCast _ '' integerBox p q) =
      towerIndex L N K (K - j) ⁻¹' (ZMod.torusCast _ '' integerBox
        (fun ν ↦ ((L * M : ℕ) : ℤ) * p ν)
        (fun ν ↦ ((L * M : ℕ) : ℤ) * q ν + (L * M : ℕ) - 1)) := by
  have e : K - (K - j) = j := Nat.sub_sub_self hjK
  have hT : towerSize L N K = L ^ j * towerSize L N (K - j) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjK]
  have htow : towerIndex (ι := ι) L N K (K - j) = cubeIndex (L ^ j) (towerSize L N (K - j)) := by
    funext x μ
    simp only [towerIndex, cubeIndex, e]
  rw [htow, cubeIndex_preimage_image_integerBox (N := cubeCount (towerSize L N K) M L (j + 1))
      (Nat.mul_div_cancel' hdvd).symm, cubeIndex_preimage_image_integerBox hT]
  refine congrArg _ (congrArg₂ _ (funext fun ν ↦ ?_) (funext fun ν ↦ ?_)) <;> push_cast <;> ring

end Boxes

/-! ### The prepared annulus of a quiet level of the dynamic class -/

section Annulus

variable {ι X : Type*}

/-- **The trace at every level of the window is a small component** (500:L17575, single boxes,
and at `i = k` size): for `k_♭ ≤ i ≤ k` the points of `C ∩ Z_i` are those of one component of
`Z_i` fitting in `100` cells of level `i`. -/
theorem IsDynamicClass.exists_trace_fitsIn {Nc : ℕ → ℕ} {cell : (j : ℕ) → X → (ι → ZMod (Nc j))}
    {h : (j : ℕ) → HistoryStep (ι → ZMod (Nc j))} {Nwait : ℕ → ℕ} {k i : ℕ}
    {C : Set (ι → ZMod (Nc k))} (hC : IsDynamicClass cell h Nwait k C) (hi : k - Nwait k ≤ i)
    (hik : i ≤ k) :
    ∃ y ∈ largeFieldRegion cell h i, cell k ⁻¹' C ∩ cell i ⁻¹' largeFieldRegion cell h i =
      cell i ⁻¹' regionComponent (largeFieldRegion cell h i) y ∧
        FitsIn 100 (regionComponent (largeFieldRegion cell h i) y) := by
  rcases hik.lt_or_eq with hlt | rfl
  · exact hC.2.2.2.1 i hi hlt
  · obtain ⟨⟨x, hx, rfl⟩, -, hfit, -⟩ := hC
    exact ⟨x, hx, inter_eq_left.2 (preimage_mono (regionComponent_subset _ x)), hfit⟩

/-- **The prepared annulus of a quiet level is a box shell on the `V_j` lattice** (Codex rs92
§2.1, (2.2), (2.4); CMP 122 (1989) 175, (1.11)–(1.12), pp. 179–180, and the nest
`Λ ⊃ Z″_k ⊃ ⋯ ⊃ Z″_{h+1} ⊃ (Ω″_{h+1}^{∼2})ᶜ` of rectangular parallelepipeds before (1.81),
pp. 195–196; 500:L17415, L17577–17581). YM4_500 boxed class; NOT CMP 122's original histories.
For a component `X` (`Z`, its sites) of the dynamic class of level `k`, a quiet level `j + 1`
(`k_♭ ≤ j < k`) and the carrier's prepared domains `Ω″` (`preparedDomains`, any lower index
`h ≤ j`, `r = 5`), on the physical tower `(ℤ/L^K N)^ι` with cells of side `M R_j L^j` tiling
it and more than `100` cells per axis at the levels `j`, `j + 1` (the admissible torus,
500:L17583): the prepared region `E = Z″_{j+1}(X) = X ∖ Ω″_{j+1}` and
`H = X ∖ (Ω″_{j+1})^{∼2}` (the enlargement by two layers of cubes of side `M L^{j+1}`) are the
sites of two boxes `[a_E, b_E] ⊃ [a_H, b_H]` of the lattice of level `j` (`towerIndex`, the
lattice carrying `V_j`), `H` strictly inside `E` along every axis, nonempty, and of diameter
`b_E - a_E ≤ 100 L M R_{j+1}` in `V_j` bonds. The source's last internal annulus is
`j = k_♭ = h` (rs92 (2.2)), where `D ≤ C_b L M Ř_{h+1}` with `C_b = 100` (rs92 (2.4)). -/
theorem IsDynamicClass.exists_preparedAnnulus_eq_box [Fintype ι] [LinearOrder ι]
    {L N K M : ℕ} [NeZero L] [NeZero N] {R : ℕ → ℕ}
    {h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount (towerSize L N K) (M * R j) L j))}
    {Nwait : ℕ → ℕ} {k j : ℕ}
    {C : Set (ι → ZMod (cubeCount (towerSize L N K) (M * R k) L k))}
    (hh : IsAdmissibleHistory (physicalCell (towerSize L N K) M L R) h Nwait k)
    (hC : IsDynamicClass (physicalCell (towerSize L N K) M L R) h Nwait k C)
    (hj : k - Nwait k ≤ j) (hjk : j < k) (hjK : j ≤ K)
    (hN : 100 < cubeCount (towerSize L N K) (M * R j) L j)
    (hN' : 100 < cubeCount (towerSize L N K) (M * R (j + 1)) L (j + 1))
    (hd : M * R (j + 1) * L ^ (j + 1) ∣ towerSize L N K)
    (hd' : M * R j * L ^ j ∣ towerSize L N K) {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : ∀ x, x ∈ Ω (j + 1) ↔ physicalCell (towerSize L N K) M L R (j + 1) x ∉
      smallFieldComplement (physicalCell (towerSize L N K) M L R) h (j + 1))
    {Z : Finset (ι → ZMod (towerSize L N K))}
    (hZ : ∀ x, x ∈ Z ↔ physicalCell (towerSize L N K) M L R k x ∈ C) {hp : ℕ} (hpj : hp ≤ j) :
    ∃ aE bE aH bH : ι → ℤ, (∀ ν, aE ν < aH ν) ∧ (∀ ν, aH ν ≤ bH ν) ∧ (∀ ν, bH ν < bE ν) ∧
      (∀ ν, bE ν - aE ν ≤ ((100 * (L * M * R (j + 1)) : ℕ) : ℤ)) ∧
      ((Z \ preparedDomains L N K M hp 5 Ω Z (j + 1) : Finset _) :
          Set (ι → ZMod (towerSize L N K))) =
        towerIndex L N K (K - j) ⁻¹' (ZMod.torusCast _ '' integerBox aE bE) ∧
      ((Z \ cubeGrow (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) 2
          (preparedDomains L N K M hp 5 Ω Z (j + 1)) : Finset _) :
          Set (ι → ZMod (towerSize L N K))) =
        towerIndex L N K (K - j) ⁻¹' (ZMod.torusCast _ '' integerBox aH bH) := by
  obtain ⟨a, b, hab, hH, hZ10⟩ :=
    hC.exists_preimage_inter_eq_cubeNbhd_ten (i := j + 1) (by omega) (by omega) hN hd hd'
  have hsurj : Function.Surjective (physicalCell (towerSize L N K) M L R (j + 1)) :=
    cubeIndex_surjective (ι := ι) (s := M * R (j + 1) * L ^ (j + 1))
      (Nc := cubeCount (towerSize L N K) (M * R (j + 1)) L (j + 1)) (Nat.mul_div_cancel' hd).symm
  have h8 := hC.preimage_inter_smallFieldComplement_eq hh (i := j + 1) (by omega) (by omega)
    hsurj
  rw [hH, cubeNbhd_image_integerBox 8 hab] at h8
  simp only [Nat.cast_ofNat] at h8
  obtain ⟨y, -, htr, hfit⟩ := hC.exists_trace_fitsIn (i := j + 1) (by omega) (by omega)
  rw [(Set.preimage_injective.2 hsurj) (htr.symm.trans hZ10)] at hfit
  have : NeZero (cubeCount (towerSize L N K) (M * R (j + 1)) L (j + 1)) := ⟨by omega⟩
  have hfit' := sub_lt_of_fitsIn_image_integerBox (a := fun ν ↦ a ν - 10)
    (b := fun ν ↦ b ν + 10) hN' (fun ν ↦ by linarith [hab ν]) hfit
  have hpos : 0 < M * R (j + 1) * L ^ (j + 1) := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  have hM : 0 < M := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  have hR : 0 < R (j + 1) := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hpos
  have hdm : M * L ^ (j + 1) ∣ towerSize L N K := Dvd.dvd.trans ⟨R (j + 1), by ring⟩ hd
  have hcount : cubeCount (towerSize L N K) M L (j + 1) =
      R (j + 1) * cubeCount (towerSize L N K) (M * R (j + 1)) L (j + 1) := by
    obtain ⟨q, hq⟩ := hd
    have hpos' : 0 < M * L ^ (j + 1) := Nat.pos_of_dvd_of_pos hdm (NeZero.pos _)
    unfold cubeCount
    rw [hq, Nat.mul_div_cancel_left q hpos, show M * R (j + 1) * L ^ (j + 1) * q =
      M * L ^ (j + 1) * (R (j + 1) * q) by ring, Nat.mul_div_cancel_left _ hpos']
  have hρ : (1 : ℤ) ≤ R (j + 1) := by exact_mod_cast hR
  have hY : ((Z : Set (ι → ZMod (towerSize L N K)))) =
      physicalCell (towerSize L N K) M L R k ⁻¹' C := Set.ext fun x ↦ hZ x
  have hΩc : ((Ω (j + 1) : Set (ι → ZMod (towerSize L N K))))ᶜ =
      physicalCell (towerSize L N K) M L R (j + 1) ⁻¹'
        smallFieldComplement (physicalCell (towerSize L N K) M L R) h (j + 1) :=
    Set.ext fun x ↦ by simp [hΩ x]
  have hYW : (Z : Set (ι → ZMod (towerSize L N K))) ∩ (Ω (j + 1) : Set _)ᶜ =
      cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ⁻¹'
        (ZMod.torusCast _ '' integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 8))
          (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1)) := by
    rw [hY, hΩc, h8, physicalCell_preimage_image_integerBox_eq_cubeIndex hd]
  have hsub := hZ10
  rw [physicalCell_preimage_image_integerBox_eq_cubeIndex hd] at hsub
  have hY10 : cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ⁻¹'
      (ZMod.torusCast _ '' integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 8) - 1)
        (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1 + 1)) ⊆
      (Z : Set (ι → ZMod (towerSize L N K))) := by
    have hbox : integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 8) - 1)
        (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1 + 1) ⊆
        integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 10))
          (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 10) + R (j + 1) - 1) := fun x hx ν ↦ by
      have := hx ν
      dsimp only at this ⊢
      constructor <;> nlinarith
    exact (preimage_mono (image_mono hbox)).trans
      (hsub.symm.subset.trans (inter_subset_left.trans hY.symm.subset))
  have hn : towerSize L N K = M * L ^ (j + 1) * cubeCount (towerSize L N K) M L (j + 1) :=
    (Nat.mul_div_cancel' hdm).symm
  have hwrap : ∀ ν, (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1 -
      (R (j + 1) : ℤ) * (a ν - 8) + 1 < (cubeCount (towerSize L N K) M L (j + 1) : ℤ) := by
    intro ν
    have h1 := hfit' ν
    have h2 : (100 : ℤ) < cubeCount (towerSize L N K) (M * R (j + 1)) L (j + 1) := by
      exact_mod_cast hN'
    have h3 := mul_pos (by linarith : (0 : ℤ) < R (j + 1))
      (by push_cast at h1; linarith : (0 : ℤ) <
        cubeCount (towerSize L N K) (M * R (j + 1)) L (j + 1) - (b ν - a ν + 17))
    rw [hcount]
    push_cast
    nlinarith
  have hEset : ((Z \ preparedDomains L N K M hp 5 Ω Z (j + 1) : Finset _) :
      Set (ι → ZMod (towerSize L N K))) = (Z : Set _) ∩
        (cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ⁻¹'
          cubeNbhd 5 (cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ''
            (Ω (j + 1) : Set (ι → ZMod (towerSize L N K)))))ᶜ := by
    rw [sdiff_preparedDomains_of_lt (by omega : hp < j + 1)]
    ext x
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_cubeGrow, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage]
  rw [inter_compl_preimage_cubeNbhd_eq hn hwrap hYW hY10 5] at hEset
  have hYW' := hEset
  rw [Finset.coe_sdiff, Set.sdiff_eq] at hYW'
  have hY5 : cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ⁻¹'
      (ZMod.torusCast _ '' integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 8) + (5 : ℕ) - 1)
        (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1 - (5 : ℕ) + 1)) ⊆
      (Z : Set (ι → ZMod (towerSize L N K))) := by
    have hbox : integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 8) + (5 : ℕ) - 1)
        (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1 - (5 : ℕ) + 1) ⊆
        integerBox (fun ν ↦ (R (j + 1) : ℤ) * (a ν - 8) - 1)
          (fun ν ↦ (R (j + 1) : ℤ) * (b ν + 8) + R (j + 1) - 1 + 1) := fun x hx ν ↦ by
      have := hx ν
      dsimp only at this ⊢
      constructor <;> omega
    exact (preimage_mono (image_mono hbox)).trans hY10
  have hHset : ((Z \ cubeGrow (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) 2
      (preparedDomains L N K M hp 5 Ω Z (j + 1)) : Finset _) :
        Set (ι → ZMod (towerSize L N K))) = (Z : Set _) ∩
        (cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ⁻¹'
          cubeNbhd 2 (cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N K) M L (j + 1)) ''
            (preparedDomains L N K M hp 5 Ω Z (j + 1) :
              Set (ι → ZMod (towerSize L N K)))))ᶜ := by
    ext x
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, mem_cubeGrow, Set.mem_inter_iff,
      Set.mem_compl_iff, Set.mem_preimage]
  rw [inter_compl_preimage_cubeNbhd_eq hn (fun ν ↦ by have := hwrap ν; omega) hYW' hY5 2]
    at hHset
  rw [cubeIndex_preimage_image_integerBox_eq_towerIndex hjK hdm] at hEset hHset
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have hc := mul_pos hL hM'
  refine ⟨_, _, _, _, fun ν ↦ ?_, fun ν ↦ ?_, fun ν ↦ ?_, fun ν ↦ ?_, hEset, hHset⟩
  · push_cast
    nlinarith
  · have := hab ν
    push_cast
    nlinarith [mul_nonneg (mul_nonneg hc.le (by linarith : (0 : ℤ) ≤ R (j + 1)))
      (sub_nonneg.2 this), mul_le_mul_of_nonneg_left hρ hc.le]
  · push_cast
    nlinarith
  · have h1 : b ν - a ν + 17 ≤ 100 := by have := hfit' ν; omega
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hc.le (by linarith :
      (0 : ℤ) ≤ R (j + 1)))]

end Annulus

/-! ### The last annulus is not the island box -/

section LastAnnulus

/-- **A nonempty set equal to its enlargement by one layer of cubes is the whole torus**: the set
of its cubes is then closed under every unit step, hence all cubes. -/
theorem eq_univ_of_cubeGrow_one_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {m s Nc : ℕ}
    [NeZero m] (hm : m = s * Nc) {A : Finset (ι → ZMod m)} (hA : A.Nonempty)
    (h : cubeGrow s Nc 1 A = A) : A = Finset.univ := by
  have : NeZero Nc := ⟨fun h0 ↦ NeZero.ne m (by rw [hm, h0, mul_zero])⟩
  set S := cubeIndex s Nc '' (A : Set (ι → ZMod m)) with hS
  have hsurj := cubeIndex_surjective (ι := ι) hm
  have hstep : ∀ c ∈ S, ∀ ν : ι, c + Pi.single ν 1 ∈ S := by
    intro c hc ν
    obtain ⟨x, hx⟩ := hsurj (c + Pi.single ν 1)
    have hxA : x ∈ A := by
      rw [← h, mem_cubeGrow, hx]
      refine ⟨-Pi.single ν 1, fun i ↦ ?_, ?_⟩
      · by_cases hi : i = ν
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
      · convert hc using 1
        funext i
        by_cases hi : i = ν
        · subst hi
          simp
        · simp [Pi.single_eq_of_ne hi]
    exact hx ▸ ⟨x, hxA, rfl⟩
  have hiter : ∀ (ν : ι) (t : ℕ), ∀ c ∈ S, c + t • Pi.single ν 1 ∈ S := by
    intro ν t
    induction t with
    | zero => simp
    | succ t ih =>
      intro c hc
      rw [succ_nsmul, ← add_assoc]
      exact hstep _ (ih c hc) ν
  have hsum : ∀ (f : ι → ℕ) (T : Finset ι), ∀ c ∈ S,
      c + ∑ ν ∈ T, f ν • (Pi.single ν 1 : ι → ZMod Nc) ∈ S := by
    intro f T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T haT ih =>
      intro c hc
      rw [Finset.sum_insert haT, ← add_assoc]
      exact ih _ (hiter a (f a) c hc)
  obtain ⟨x₀, hx₀⟩ := hA
  have hall : ∀ d, d ∈ S := by
    intro d
    have hd : d = cubeIndex s Nc x₀ + ∑ ν, ((d - cubeIndex s Nc x₀) ν).val •
        (Pi.single ν 1 : ι → ZMod Nc) := by
      funext i
      rw [Pi.add_apply, Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, nsmul_one, ZMod.natCast_zmod_val, Pi.sub_apply,
        add_sub_cancel]
    rw [hd]
    exact hsum _ _ _ ⟨x₀, hx₀, rfl⟩
  refine Finset.eq_univ_of_forall fun x ↦ ?_
  rw [← h, mem_cubeGrow]
  exact subset_cubeNbhd 1 _ (hall _)

/-- **The last annulus is strictly inside the island box** (CMP 122 (1989) 175, A:680 and
A:686 of `reference_docs/1104178393/sections/1. The Basic Step of the Operation ℝ.md`: the extra
bond `[(y₁ - 1, y₂, …), y]` is added only for `P₁ = Λ`; 500:L17585, `Λ^pr` is `Z″_k(X)` enlarged
by one more layer of `M`-cubes). Reduction, NOT the source statement: for a domain sequence `Ω`
with separation `ϱ ≥ d (5 + 1) M L` (`isDomainSequence_preparedDomains`), a region `Z ≠ univ`
made of cubes of the finest scale, `h + 1 ≤ k ≤ K` and a nonempty last prepared region
`Z″_{h+1} = Z ∖ Ω″_{h+1}`, the region `Z″_{h+1}` is a proper subset of `Λ^pr`, the enlargement of
`Z″_k = Z ∖ Ω″_k` by one layer of cubes of side `M L^k`. Hence `P₁ = Z″_{h+1} ≠ Λ` for the last
annulus, and its tree carries no extra bond. The identification of the run's `Ω`, `Z` with these
data is the source run (YM4-NONEMPTY-CLASS (b)). -/
theorem sdiff_preparedDomains_ssubset_cubeGrow {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N K M : ℕ}
    [NeZero L] [NeZero N] {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {Z : Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hdvd : M ∣ N)
    (hZ : ∀ x y : ι → ZMod (towerSize L N K),
      (∀ μ, (x μ).val / (M * L ^ K) = (y μ).val / (M * L ^ K)) → x ∈ Z → y ∈ Z)
    (hϱ : Fintype.card ι * ((5 : ℕ) + 1) * M * L ≤ ϱ) {h k : ℕ} (hhk : h + 1 ≤ k)
    (hkK : k ≤ K) (hne : (Z \ preparedDomains L N K M h 5 Ω Z (h + 1)).Nonempty)
    (hZu : Z ≠ Finset.univ) :
    Z \ preparedDomains L N K M h 5 Ω Z (h + 1) ⊂
      cubeGrow (M * L ^ k) (cubeCount (towerSize L N K) M L k) 1
        (Z \ preparedDomains L N K M h 5 Ω Z k) := by
  have hP := (isDomainSequence_preparedDomains (h := h) (r := 5) hΩ hdvd hZ hϱ).antitone_le
    hhk hkK
  have hsub : Z \ preparedDomains L N K M h 5 Ω Z (h + 1) ⊆
      Z \ preparedDomains L N K M h 5 Ω Z k :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl Z) hP
  refine Finset.ssubset_iff_subset_ne.2 ⟨hsub.trans (subset_cubeGrow 1 _), fun heq ↦ hZu ?_⟩
  have hfix : cubeGrow (M * L ^ k) (cubeCount (towerSize L N K) M L k) 1
      (Z \ preparedDomains L N K M h 5 Ω Z k) = Z \ preparedDomains L N K M h 5 Ω Z k :=
    Finset.Subset.antisymm (heq ▸ hsub) (subset_cubeGrow 1 _)
  have huniv := eq_univ_of_cubeGrow_one_eq (towerSize_eq_mul_cubeCount hdvd hkK)
    (hne.mono hsub) hfix
  exact Finset.eq_univ_of_forall fun x ↦
    Finset.sdiff_subset (huniv ▸ Finset.mem_univ x)

/-- **A set fitting in `s < N` cells per axis is not the whole torus** (in a nonempty set of
directions). -/
theorem FitsIn.ne_univ {ι : Type*} [Nonempty ι] {N s : ℕ} (hs : s < N) {C : Set (ι → ZMod N)}
    (h : FitsIn s C) : C ≠ Set.univ := by
  classical
  rintro rfl
  obtain ⟨y, hy⟩ := h
  obtain ⟨ν⟩ := ‹Nonempty ι›
  have h₁ := hy (y + Pi.single ν (s : ZMod N)) (Set.mem_univ _) ν
  rw [Pi.add_apply, Pi.single_eq_same, add_sub_cancel_left, ZMod.val_natCast,
    Nat.mod_eq_of_lt hs] at h₁
  exact lt_irrefl s h₁

/-- **Cells of constant bare side are unions of the cubes of the last scale** (the witness of the
cell hypothesis of `IsDynamicClass.sdiff_preparedDomains_ssubset_cubeGrow`): at `R_k = L^{K-k}`
the cells of level `k` have side `M L^K`. -/
theorem dvd_physicalCell_side_of_eq_pow {M L K k : ℕ} {R : ℕ → ℕ} (hk : k ≤ K)
    (hR : R k = L ^ (K - k)) : M * L ^ K ∣ M * R k * L ^ k := by
  rw [hR, mul_assoc, ← pow_add, Nat.sub_add_cancel hk]

/-- **The last annulus of a boxed class is strictly inside its island box** (CMP 122 (1989) 175,
A:680 and A:686, at the YM4_500 boxed class 500:L17575): for a dynamic class `C` of level `k` of
the physical cells, on a torus with more than `100` cells per axis (so that `C`, fitting in `100`
cells, is not the torus), whose cells are unions of the cubes of side `M L^K` (witness
`dvd_physicalCell_side_of_eq_pow`), and the region `Z`
of the sites over `C`, the last prepared region `Z″_{h+1}` is a proper subset of `Λ^pr`, the
enlargement of `Z″_{k'}` by one layer of cubes of side `M L^{k'}`: the last tree carries no extra
bond. Reduction, NOT the source statement: the domain sequence `Ω` (separation
`ϱ ≥ d (5 + 1) M L`) is a hypothesis; the run's is owed (Divergences YM4-NONEMPTY-CLASS (b)). -/
theorem IsDynamicClass.sdiff_preparedDomains_ssubset_cubeGrow {ι : Type*} [Fintype ι]
    [LinearOrder ι] [Nonempty ι] {L N K M : ℕ} [NeZero L] [NeZero N] {R : ℕ → ℕ}
    {h : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount (towerSize L N K) (M * R j) L j))}
    {Nwait : ℕ → ℕ} {k : ℕ}
    {C : Set (ι → ZMod (cubeCount (towerSize L N K) (M * R k) L k))}
    (hC : IsDynamicClass (physicalCell (towerSize L N K) M L R) h Nwait k C)
    (hN : 100 < cubeCount (towerSize L N K) (M * R k) L k)
    (hd : M * R k * L ^ k ∣ towerSize L N K) (hcell : M * L ^ K ∣ M * R k * L ^ k)
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K M ϱ Ω)
    (hdvd : M ∣ N) (hϱ : Fintype.card ι * ((5 : ℕ) + 1) * M * L ≤ ϱ)
    {Z : Finset (ι → ZMod (towerSize L N K))}
    (hZ : ∀ x, x ∈ Z ↔ physicalCell (towerSize L N K) M L R k x ∈ C) {hp k' : ℕ}
    (hhk : hp + 1 ≤ k') (hkK : k' ≤ K)
    (hne : (Z \ preparedDomains L N K M hp 5 Ω Z (hp + 1)).Nonempty) :
    Z \ preparedDomains L N K M hp 5 Ω Z (hp + 1) ⊂
      cubeGrow (M * L ^ k') (cubeCount (towerSize L N K) M L k') 1
        (Z \ preparedDomains L N K M hp 5 Ω Z k') := by
  refine LargeField.sdiff_preparedDomains_ssubset_cubeGrow hΩ hdvd (fun x y hxy hx ↦ ?_) hϱ hhk
    hkK hne ?_
  · rw [hZ] at hx ⊢
    convert hx using 1
    funext μ
    obtain ⟨q, hq⟩ := hcell
    simp only [physicalCell, cubeIndex]
    rw [hq, ← Nat.div_div_eq_div_mul (y μ).val (M * L ^ K) q,
      ← Nat.div_div_eq_div_mul (x μ).val (M * L ^ K) q, hxy μ]
  · intro hZu
    have hsurj : Function.Surjective (physicalCell (towerSize L N K) M L R k) :=
      cubeIndex_surjective (ι := ι) (s := M * R k * L ^ k)
        (Nc := cubeCount (towerSize L N K) (M * R k) L k) (Nat.mul_div_cancel' hd).symm
    refine hC.2.2.1.ne_univ hN (Set.eq_univ_of_forall fun c ↦ ?_)
    obtain ⟨x, rfl⟩ := hsurj c
    exact (hZ x).1 (hZu ▸ Finset.mem_univ x)

end LastAnnulus

end LatticeGauge.LargeField
