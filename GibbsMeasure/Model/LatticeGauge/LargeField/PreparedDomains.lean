/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocal
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower

/-!
# The prepared domain sequence of the large-field operation

T. Bałaban, *Large field renormalization. I. The basic step of the `ℝ` operation*, CMP 122 (1989)
175, (1.10)–(1.12), pp. 179–180, in the reading of [CA] I:53737–53805 (Definition
`4.18:def-prepared-sequence`). Before the operation `ℝ` acts on a union `Z` of components of the
large-field region, the integrations of the levels `h + 1, …, k` near `∂Z` replace the domains
`Ω_j` by the **prepared domains** (`preparedDomains`, (1.12))
`Ω″_j = (Z″_jᶜ ∩ Z) ∪ (Ω_j ∖ Z)`, `Z″_j = (Ω_j^{∼r})ᶜ ∩ Z` ((1.11)), for `j > h`, and
`Ω″_j = Ω_j` for `j ≤ h`, where `Ω_j^{∼r}` is `Ω_j` enlarged by `r` layers of its cubes of side
`M L^j` (`cubeGrow`; `r = 5` in (1.11)). The prepared large-field region `Z″_j` is thus an
erosion of `Ω_jᶜ` inside `Z`: [CA] I:53737–53744 defines `S^{∼ℓ}` as the enlargement, and with it
`Λ = (Ω^{∼4}_{k₀+1})ᶜ ∩ Z` is one layer larger than `Z″_k` ((1.73)). The OCR of CMP 122a prints
the superscripts as `-5`, `-4`. Bałaban asserts that `{Ω″_j}` "is an admissible sequence" without
proof.

**What is true** (on the carrier's domain sequences, `IsDomainSequence`, cubes of side `M L^j`
and separation `ϱ L^j`, on a torus tiled by the cubes, `M ∣ N`, with `Z` a union of cubes of
level `k`):

* `subset_preparedDomains`, `preparedDomains_subset_union`, `preparedDomains_sdiff`:
  `Ω_j ⊆ Ω″_j ⊆ Ω_j ∪ Z`, with equality outside `Z`; hence `Z″_j ⊆ Ω_jᶜ ∩ Z`
  (`sdiff_preparedDomains_subset`). For `j > h`, `Z″_j = Z ∖ Ω_j^{∼r}`
  (`sdiff_preparedDomains_of_lt`), the erosion `Z ∩ E_r (Ω_jᶜ)` of the large-field region in the
  cubes of side `M L^j` (`coe_sdiff_preparedDomains_eq`, from `compl_cubeNbhd`).
* `isDomainSequence_preparedDomains`: if `d (r + 1) M L ≤ ϱ` (`d = |ι|`), the prepared domains
  are a domain sequence with the separation `ϱ - d (r + 1) M L`: a site added by the enlargement
  is within `d (M L^j (r + 1) - 1)` of `Ω_j` (`exists_mem_of_mem_preparedDomains`), and for
  `j + 1` this costs `d (r + 1) M L` in the units `L^j` of the level `j`. The same holds for the
  domains after `n` integrations (`isDomainSequence_intermediateDomains`).
* **Margins are spent, not gained** (rs26 (5.4), `cubeNbhd_subset_cubeInterior_iff`): for
  `j > h`, if the `(r + b)`-layer neighbourhood of the cubes meeting a set `A` misses the cubes of
  `Ω_j`, the sites of `Z` within `b` layers of `A` lie in `Z″_j`
  (`inter_preimage_cubeNbhd_subset_sdiff_preparedDomains`; `b = 0`:
  `inter_subset_sdiff_preparedDomains`). This is the corrected form of [CA]'s `Z″_{h+1} ⊇ Z_h`
  (I:53795, (P1) at I:55640–55642) and of its five-layer margin (I:55763–55776): with `r = 5`
  they need a margin of `5` and `10` layers of `Z_h` in `Ω_{h+1}ᶜ`; an `8`-layer margin gives `3`.
* **At the objects of a history** whose cells of level `j + 1` are the floor quotients by the cell
  parameter `R` of these cubes, (4.15.a)'s eight cells are `8 R` cubes
  (`inter_preimage_cubeNbhd_postRegion_subset_sdiff_preparedDomains`, `r + b ≤ 8 R`); for
  `R ≥ 2` ((R1) of [CA] I:53633ff) this is [CA]'s five-cell margin `5 a_{h+1}` of I:55776
  (`inter_preimage_cubeNbhd_five_mul_postRegion_subset_sdiff_preparedDomains`), at the physical
  cells of side `M R_j L^j`
  (`inter_preimage_cubeNbhd_five_mul_postRegion_physicalCell_subset_sdiff_preparedDomains`, the
  cells tiling the torus, `mul_pow_mul_pow_dvd_towerSize`). [CA]'s printed
  margin `Ω_tᶜ ⊃ (Z_{t-1})^{+5 L a_t}` (I:53823ff) is false
  (`not_forall_mem_preimage_smallFieldComplement_physicalCell`) and is not used.

**What is false.**

* The separation `ϱ L^j` itself is not kept (`exists_not_separated_preparedDomains`): at the
  first prepared level, `Ω″_h = Ω_h` is not enlarged while `Ω″_{h+1}` is enlarged inside `Z`, by
  a layer of cubes of side `M L^{h+1}`; the example has `k = h + 2`, `Z = Ω_kᶜ` and
  `d (r + 1) M L = ϱ`.
* The inclusion `(Ω^{∼5})ᶜ ∩ Y ⊇ Ωᶜ ∩ Y` of [CA] I:55690–55694 (used again at I:55763–55776
  for a five-layer margin) reverses `subset_cubeGrow`: `not_forall_inter_subset_compl_cubeGrow`.
  The true inclusion is `compl_cubeGrow_subset`. At the prepared domains of a domain sequence
  ("`Z″_{h+1}` contains `Ωᶜ_{h+1} ∩ Z` together with … five layers", I:55765–55772):
  `exists_not_sdiff_subset_sdiff_preparedDomains`; the true inclusion is
  `sdiff_preparedDomains_subset`.

The graph distance and the sup displacement are compared by `mem_cubeNbhd_of_dist_le` (a walk of
length `ℓ` is a sum of `ℓ` unit steps) and `dist_le_of_add_eq` (through the `ℓ¹` distance).
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge.LargeField

/-! ### Cube enlargements of sets of sites -/

section Grow

variable {ι : Type*} {m s Nc : ℕ}

theorem cubeIndex_eq_iff [NeZero m] (hm : m = s * Nc) {x y : ι → ZMod m} :
    cubeIndex s Nc x = cubeIndex s Nc y ↔ ∀ μ, (x μ).val / s = (y μ).val / s := by
  have : NeZero Nc := ⟨fun h ↦ NeZero.ne m (by rw [hm, h, mul_zero])⟩
  rw [funext_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [← (ZMod.val_injective _).eq_iff, val_cubeIndex hm.le, val_cubeIndex hm.le]

open Classical in
/-- **The `r`-layer enlargement `A^{∼r}` of a set of sites at cube side `s`** (T. Bałaban,
CMP 122 (1989) 175, p. 179, `Ω_j^{∼n}`; [CA] I:53737–53744, "the enlargement of `S` by `ℓ`
layers"): the sites whose cube is within `r` layers of a cube meeting `A` (`cubeNbhd`). -/
noncomputable def cubeGrow [Fintype ι] [NeZero m] (s Nc r : ℕ) (A : Finset (ι → ZMod m)) :
    Finset (ι → ZMod m) :=
  univ.filter fun x ↦ cubeIndex s Nc x ∈ cubeNbhd r (cubeIndex s Nc '' (A : Set (ι → ZMod m)))

theorem mem_cubeGrow [Fintype ι] [NeZero m] {r : ℕ} {A : Finset (ι → ZMod m)}
    {x : ι → ZMod m} :
    x ∈ cubeGrow s Nc r A ↔
      cubeIndex s Nc x ∈ cubeNbhd r (cubeIndex s Nc '' (A : Set (ι → ZMod m))) := by
  simp only [cubeGrow, mem_filter, mem_univ, true_and]

theorem subset_cubeGrow [Fintype ι] [NeZero m] (r : ℕ) (A : Finset (ι → ZMod m)) :
    A ⊆ cubeGrow s Nc r A :=
  fun x hx ↦ mem_cubeGrow.2 (subset_cubeNbhd r _ ⟨x, hx, rfl⟩)

/-- **The complement of an enlargement lies in the complement**: `(A^{∼r})ᶜ ⊆ Aᶜ`. -/
theorem compl_cubeGrow_subset [Fintype ι] [DecidableEq ι] [NeZero m] (r : ℕ)
    (A : Finset (ι → ZMod m)) :
    (cubeGrow s Nc r A)ᶜ ⊆ Aᶜ :=
  compl_subset_compl.2 (subset_cubeGrow r A)

/-- **The complement of a cube neighbourhood is the cube interior of the complement**:
`(N_k X)ᶜ = E_k (Xᶜ)` (`cubeNbhd`, `cubeInterior`). -/
theorem compl_cubeNbhd (k : ℕ) (X : Set (ι → ZMod m)) :
    (cubeNbhd k X)ᶜ = cubeInterior k Xᶜ := by
  ext c
  simp only [Set.mem_compl_iff, cubeNbhd, cubeInterior, Set.mem_ofPred_eq, not_exists, not_and]

/-- **An eroded margin** (Codex rs26 (5.4)): the `b`-layer neighbourhood of `A` lies in the
`r`-layer interior of `X` iff the `(r + b)`-layer neighbourhood of `A` lies in `X`. An erosion by
`r` layers spends `r` layers of a margin; it does not add them. -/
theorem cubeNbhd_subset_cubeInterior_iff (r b : ℕ) {A X : Set (ι → ZMod m)} :
    cubeNbhd b A ⊆ cubeInterior r X ↔ cubeNbhd (r + b) A ⊆ X := by
  rw [← cubeNbhd_subset_iff, cubeNbhd_cubeNbhd]

/-- **A site of the enlargement is near `A`**: within sup displacement `s (r + 1) - 1` of a site
of `A`. -/
theorem exists_mem_of_mem_cubeGrow [Fintype ι] [NeZero m] (hm : m = s * Nc) {r : ℕ}
    {A : Finset (ι → ZMod m)} {x : ι → ZMod m} (hx : x ∈ cubeGrow s Nc r A) :
    ∃ x' ∈ A, ∃ t : ι → ℤ, (∀ μ, |t μ| ≤ ((s * (r + 1) - 1 : ℕ) : ℤ)) ∧
      x + (fun μ ↦ (t μ : ZMod m)) = x' := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  obtain ⟨t, ht, hxt⟩ := cubeIndex_preimage_cubeNbhd_subset hs hm r (A : Set (ι → ZMod m))
    (mem_cubeGrow.1 hx)
  exact ⟨_, Finset.mem_coe.1 hxt, t, ht, rfl⟩

end Grow

/-! ### Graph distance and sup displacement on the torus -/

section Displacement

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype ι] in
/-- **A short walk is a small sup displacement**: graph distance at most `R` gives a sup
displacement at most `R`. -/
theorem mem_cubeNbhd_of_dist_le [Finite ι] {w y : ι → ZMod m} {R : ℕ} (h : (𝕋 m).dist w y ≤ R) :
    w ∈ cubeNbhd R ({y} : Set (ι → ZMod m)) := by
  have := Fintype.ofFinite ι
  obtain ⟨p, hp⟩ := (Multiscale.torus_connected (ι := ι) (n := m)).exists_walk_length_eq_dist w y
  obtain ⟨c, hc, hy⟩ := Walk.exists_eq_add_sum_zsmul (ι := ι) p
  refine ⟨c, fun μ ↦ ?_, ?_⟩
  · have hμ : (c μ).natAbs ≤ R :=
      ((single_le_sum (fun ν _ ↦ Nat.zero_le _) (mem_univ μ)).trans hc).trans (hp.trans_le h)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hμ
  · rw [Set.mem_singleton_iff, hy]
    congr 1
    funext ν
    simp [Finset.sum_apply, Pi.single_apply]

/-- **A small sup displacement is a short walk**: sup displacement at most `R` gives graph
distance at most `d R`. -/
theorem dist_le_of_add_eq [NeZero m] {x x' : ι → ZMod m} {t : ι → ℤ} {R : ℕ}
    (ht : ∀ μ, |t μ| ≤ R) (h : x + (fun μ ↦ (t μ : ZMod m)) = x') :
    (𝕋 m).dist x x' ≤ Fintype.card ι * R := by
  refine (Multiscale.dist_le_torusNatDist x x').trans ?_
  calc Multiscale.torusNatDist x x' ≤ ∑ _ν : ι, R := sum_le_sum fun ν _ ↦ by
        have hc : (((-t ν : ℤ)) : ZMod m) = x ν - x' ν := by
          rw [← h]
          simp
        refine (natAbs_valMinAbs_le_of_intCast_eq hc).trans ?_
        have := ht ν
        rw [Int.abs_eq_natAbs] at this
        rw [Int.natAbs_neg]
        exact_mod_cast this
    _ = Fintype.card ι * R := by rw [sum_const, card_univ, smul_eq_mul]

end Displacement

/-! ### Deep sites of domain sequences -/

section Deep

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **Separation from a deep site**: if `x ∉ Ω_j` and every site within graph distance `t` of `y`
is in `Ω_{j+1}`, then `x` is farther than `ϱ L^j + t` from `y` (a geodesic leaves `Ω_{j+1}ᶜ` at a
site of `Ω_{j+1}`, at least `t` from `y`). -/
theorem _root_.LatticeGauge.IsDomainSequence.add_lt_dist [Finite ι]
    (hΩ : IsDomainSequence L N k M ϱ Ω) {j : ℕ} (hj : j < k)
    {x y : ι → ZMod (towerSize L N k)} (hx : x ∉ Ω j) {t : ℕ}
    (hy : ∀ w, (𝕋 (towerSize L N k)).dist w y ≤ t → w ∈ Ω (j + 1)) :
    ϱ * L ^ j + t < (𝕋 (towerSize L N k)).dist x y := by
  classical
  have hconn := Multiscale.torus_connected (ι := ι) (n := towerSize L N k)
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
  have hxS : x ∈ ((Ω (j + 1) : Set (ι → ZMod (towerSize L N k)))ᶜ) :=
    fun h ↦ hx (hΩ.antitone j hj h)
  have hyS : y ∉ ((Ω (j + 1) : Set (ι → ZMod (towerSize L N k)))ᶜ) :=
    fun h ↦ h (hy y (by simp))
  obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart _ hxS hyS
  have hu : d.snd ∈ Ω (j + 1) := by simpa using hd2
  have hf : d.fst ∉ Ω (j + 1) := by simpa using hd1
  have hsupp := p.dart_snd_mem_support_of_mem_darts hd
  have hsplit := congrArg Walk.length (p.take_spec hsupp)
  rw [Walk.length_append] at hsplit
  have h1 := dist_le (p.takeUntil _ hsupp)
  have h2 := dist_le (p.dropUntil _ hsupp)
  have h3 := hΩ.separated j hj x hx _ hu
  have h4 : t ≤ (𝕋 (towerSize L N k)).dist d.snd y := by
    by_contra hlt
    refine hf (hy _ ?_)
    have := hconn.dist_triangle (u := d.fst) (v := d.snd) (w := y)
    rw [(dist_eq_one_iff_adj).2 d.adj] at this
    omega
  have h5 : (𝕋 (towerSize L N k)).dist x d.snd + (𝕋 (towerSize L N k)).dist d.snd y ≤
      (𝕋 (towerSize L N k)).dist x y := by omega
  have h6 : (t : ℝ) ≤ (𝕋 (towerSize L N k)).dist d.snd y := by exact_mod_cast h4
  have h7 : ((𝕋 (towerSize L N k)).dist x d.snd : ℝ) + (𝕋 (towerSize L N k)).dist d.snd y ≤
      (𝕋 (towerSize L N k)).dist x y := by exact_mod_cast h5
  linarith

end Deep

/-! ### The prepared domains -/

section Prepared

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} {Z : Finset (ι → ZMod (towerSize L N k))}
  {h r : ℕ}

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- The cubes of side `M L^j` tile the finest torus of the tower when `M ∣ N`, `j ≤ k`. -/
theorem towerSize_eq_mul_cubeCount (hdvd : M ∣ N) {j : ℕ} (hj : j ≤ k) :
    towerSize L N k = M * L ^ j * cubeCount (towerSize L N k) M L j := by
  refine (Nat.mul_div_cancel' ?_).symm
  rw [towerSize_eq, mul_comm M]
  exact Nat.mul_dvd_mul (pow_dvd_pow L hj) hdvd

variable (L N k M h r) in
/-- **The prepared domains** `Ω″_j` (CMP 122 (1989) 175, (1.11)–(1.12); [CA] I:53780–53805) of a
domain sequence `Ω` at a region `Z`: for `j > h`, the enlargement `Ω_j^{∼r}` inside `Z` and `Ω_j`
outside (`r = 5` in (1.11)), so that the prepared large-field region inside `Z` is
`Z″_j = (Ω_j^{∼r})ᶜ ∩ Z`; for `j ≤ h`, `Ω_j`. -/
noncomputable def preparedDomains (Ω : ℕ → Finset (ι → ZMod (towerSize L N k)))
    (Z : Finset (ι → ZMod (towerSize L N k))) (j : ℕ) : Finset (ι → ZMod (towerSize L N k)) :=
  if j ≤ h then Ω j else
    Ω j \ Z ∪ cubeGrow (M * L ^ j) (cubeCount (towerSize L N k) M L j) r (Ω j) ∩ Z

omit [LinearOrder ι] in
theorem preparedDomains_of_le {j : ℕ} (hj : j ≤ h) : preparedDomains L N k M h r Ω Z j = Ω j :=
  ite_eq_left hj

omit [LinearOrder ι] in
/-- **The prepared domains contain the old ones.** -/
theorem subset_preparedDomains (j : ℕ) : Ω j ⊆ preparedDomains L N k M h r Ω Z j := by
  unfold preparedDomains
  split_ifs
  · exact le_rfl
  · intro x hx
    by_cases hxZ : x ∈ Z
    · exact mem_union_right _ (mem_inter.2 ⟨subset_cubeGrow _ _ hx, hxZ⟩)
    · exact mem_union_left _ (mem_sdiff.2 ⟨hx, hxZ⟩)

omit [LinearOrder ι] in
/-- **The prepared domains only grow inside `Z`.** -/
theorem preparedDomains_subset_union (j : ℕ) : preparedDomains L N k M h r Ω Z j ⊆ Ω j ∪ Z := by
  unfold preparedDomains
  split_ifs
  · exact subset_union_left
  · exact union_subset (sdiff_subset.trans subset_union_left)
      (inter_subset_right.trans subset_union_right)

omit [LinearOrder ι] in
/-- **The prepared large-field region lies in the old one**: `Z″_j = Z ∖ Ω″_j ⊆ Z ∖ Ω_j`. -/
theorem sdiff_preparedDomains_subset (j : ℕ) :
    Z \ preparedDomains L N k M h r Ω Z j ⊆ Z \ Ω j :=
  sdiff_subset_sdiff le_rfl (subset_preparedDomains j)

omit [LinearOrder ι] in
/-- **The prepared large-field region, as printed** (CMP 122 (1989) 175, (1.11); [CA] I:53780):
for `j > h`, `Z″_j = Z ∖ Ω″_j = Z ∖ Ω_j^{∼r}`. -/
theorem sdiff_preparedDomains_of_lt {j : ℕ} (hjh : h < j) :
    Z \ preparedDomains L N k M h r Ω Z j =
      Z \ cubeGrow (M * L ^ j) (cubeCount (towerSize L N k) M L j) r (Ω j) := by
  unfold preparedDomains
  rw [ite_eq_right (show ¬ j ≤ h by omega)]
  ext x
  simp only [mem_sdiff, mem_union, mem_inter]
  tauto

/-- **The prepared large-field region is an erosion of the large-field region** (rs26 (5.2)): for
`h < j ≤ k`, `Z″_j = Z ∩ E_r (Ω_jᶜ)` in the cubes of side `M L^j`, `E_r` the `r`-layer interior
`cubeInterior` (`Ω_j` is a union of these cubes). -/
theorem coe_sdiff_preparedDomains_eq (hΩ : IsDomainSequence L N k M ϱ Ω) (hdvd : M ∣ N)
    {j : ℕ} (hjk : j ≤ k) (hjh : h < j) :
    ((Z \ preparedDomains L N k M h r Ω Z j : Finset _) : Set (ι → ZMod (towerSize L N k))) =
      (Z : Set _) ∩ cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ⁻¹'
        cubeInterior r (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ''
          ((Ω j : Set (ι → ZMod (towerSize L N k)))ᶜ)) := by
  have hm := towerSize_eq_mul_cubeCount (L := L) (k := k) hdvd hjk
  have himg : (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ''
      (Ω j : Set (ι → ZMod (towerSize L N k))))ᶜ =
      cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ''
        ((Ω j : Set (ι → ZMod (towerSize L N k)))ᶜ) := by
    ext c
    obtain ⟨y, rfl⟩ := cubeIndex_surjective (ι := ι) hm c
    constructor
    · exact fun hc ↦ ⟨y, fun hy ↦ hc ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨y', hy', hq⟩ ⟨y'', hy'', hq'⟩
      exact hy' (hΩ.cubes j hjk y'' y' ((cubeIndex_eq_iff hm).1 (hq'.trans hq.symm)) hy'')
  rw [sdiff_preparedDomains_of_lt hjh, coe_sdiff, ← himg, ← compl_cubeNbhd]
  ext x
  simp only [Set.mem_sdiff, Finset.mem_coe, mem_cubeGrow, Set.mem_inter_iff, Set.mem_preimage,
    Set.mem_compl_iff]

omit [LinearOrder ι] in
/-- **The prepared large-field region keeps a set with a margin, minus `r` layers** (rs26
(5.4) at the prepared member): for `h < j`, if the `(r + b)`-layer neighbourhood of the cubes of
side `M L^j` meeting `A` misses the cubes of `Ω_j`, then the sites of `Z` within `b` layers of
those cubes lie in `Z″_j = Z ∖ Ω″_j`. With `A = Z_h`, `j = h + 1` and `r = 5` this is the
corrected form of [CA] I:55763–55776 (`Z_h ∩ Z ⊆ Z″_{h+1}` with a margin of `b` layers), which
spends a margin of `5 + b` layers of `Z_h` in `Ω_{h+1}ᶜ`; the printed derivation adds the five
layers instead (`not_forall_inter_subset_compl_cubeGrow`,
`exists_not_sdiff_subset_sdiff_preparedDomains`). -/
theorem inter_preimage_cubeNbhd_subset_sdiff_preparedDomains {j : ℕ} (hjh : h < j)
    {A : Set (ι → ZMod (towerSize L N k))} {b : ℕ}
    (hA : Disjoint
      (cubeNbhd (r + b) (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) '' A))
      (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ''
        (Ω j : Set (ι → ZMod (towerSize L N k))))) :
    (Z : Set (ι → ZMod (towerSize L N k))) ∩
        cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ⁻¹'
          cubeNbhd b (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) '' A) ⊆
      ((Z \ preparedDomains L N k M h r Ω Z j : Finset _) : Set _) := by
  rintro x ⟨hxZ, hxb⟩
  rw [sdiff_preparedDomains_of_lt hjh, coe_sdiff]
  refine ⟨hxZ, fun hg ↦ ?_⟩
  obtain ⟨t, ht, hxt⟩ := mem_cubeGrow.1 (Finset.mem_coe.1 hg)
  refine Set.disjoint_left.1 hA ?_ hxt
  rw [← cubeNbhd_cubeNbhd]
  refine ⟨-t, fun μ ↦ by simpa using ht μ, ?_⟩
  have e : ∀ c : ι → ZMod (cubeCount (towerSize L N k) M L j),
      ((c + fun i ↦ (t i : ZMod _)) + fun i ↦ ((-t) i : ZMod _)) = c :=
    fun c ↦ funext fun μ ↦ by simp
  rw [e]
  exact hxb

omit [LinearOrder ι] in
/-- **The prepared large-field region contains a set with an `r`-layer margin** (the corrected
inclusion `Z″_{h+1} ⊇ Z_h ∩ Z` of [CA] I:53795 and of (P1) at I:55640–55642): for `h < j`, if the
`r`-layer neighbourhood of the cubes meeting `A` misses the cubes of `Ω_j`, then
`Z ∩ A ⊆ Z″_j`. -/
theorem inter_subset_sdiff_preparedDomains {j : ℕ} (hjh : h < j)
    {A : Set (ι → ZMod (towerSize L N k))}
    (hA : Disjoint
      (cubeNbhd r (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) '' A))
      (cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) ''
        (Ω j : Set (ι → ZMod (towerSize L N k))))) :
    (Z : Set (ι → ZMod (towerSize L N k))) ∩ A ⊆
      ((Z \ preparedDomains L N k M h r Ω Z j : Finset _) : Set _) :=
  fun x hx ↦ inter_preimage_cubeNbhd_subset_sdiff_preparedDomains (b := 0) hjh hA
    ⟨hx.1, subset_cubeNbhd 0 _ ⟨x, hx.2, rfl⟩⟩

omit [LinearOrder ι] in
/-- **The prepared large-field region keeps `Z_j^post` with a margin** (the corrected
[CA] I:55763–55776 at the objects of a history): let the cells of level `j + 1` of a history be
the floor quotient by the cell parameter `R` of the cubes of side `M L^{j+1}`, let no site of
`Ω_{j+1}` have its cell in the small-field complement `Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸` of the history ((4.15.a);
`Ω_{j+1} = ∅` is a witness), `h ≤ j` and `r + b ≤ 8 R`. Then the sites of `Z` within `b` layers
of cubes of the sites of `Z_j^post` lie in `Z″_{j+1}`. The eight cells of
`cubeNbhd_image_postRegion_subset_preimage_smallFieldComplement` are spent on the `r` layers of
the erosion; [CA]'s printed `5 L a_{j+1}` margin (I:53823ff) is false
(`not_forall_mem_preimage_smallFieldComplement_physicalCell`) and is not used. -/
theorem inter_preimage_cubeNbhd_postRegion_subset_sdiff_preparedDomains {Nc : ℕ → ℕ}
    (cell : (j : ℕ) → (ι → ZMod (towerSize L N k)) → ι → ZMod (Nc j))
    (hist : (j : ℕ) → HistoryStep (ι → ZMod (Nc j))) {j R b : ℕ} [NeZero (Nc (j + 1))]
    (hjh : h ≤ j) (hR : 0 < R)
    (hcount : cubeCount (towerSize L N k) M L (j + 1) = R * Nc (j + 1))
    (hcell : cell (j + 1) = cubeIndex R (Nc (j + 1)) ∘
      cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N k) M L (j + 1)))
    (hΩ : ∀ x ∈ Ω (j + 1), cell (j + 1) x ∉ smallFieldComplement cell hist (j + 1))
    (hrb : r + b ≤ 8 * R) :
    (Z : Set (ι → ZMod (towerSize L N k))) ∩
        cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N k) M L (j + 1)) ⁻¹'
          cubeNbhd b (cubeIndex (M * L ^ (j + 1)) (cubeCount (towerSize L N k) M L (j + 1)) ''
            (cell j ⁻¹' postRegion cell hist j)) ⊆
      ((Z \ preparedDomains L N k M h r Ω Z (j + 1) : Finset _) : Set _) := by
  refine inter_preimage_cubeNbhd_subset_sdiff_preparedDomains (by omega) ?_
  rw [Set.disjoint_left]
  rintro c hc ⟨x, hx, rfl⟩
  have hc' := cubeNbhd_image_postRegion_subset_preimage_smallFieldComplement cell hist hR hcount
    _ hcell (cubeNbhd_mono_left hrb _ hc)
  exact hΩ x hx (by rw [hcell]; exact hc')

omit [LinearOrder ι] in
/-- **[CA]'s five-cell margin of the prepared region** ((4.18:eq-graded-count-b), third line,
I:55776: `dist_∞(Z_h ∩ Z, Z ∖ Z″_{h+1}) ≥ 5 a_{h+1}`) at the objects of a history, for `r = 5`
and a cell parameter `R ≥ 2` ((R1): `R ≥ L`): the sites of `Z` within `5 R` layers of the cubes of
side `M L^{h+1}` (five cells) of the sites of `Z_h^post` lie in `Z″_{h+1}`, since
`5 + 5 R ≤ 8 R`. With cells equal to the cubes (`R = 1`) the eight cells give three. -/
theorem inter_preimage_cubeNbhd_five_mul_postRegion_subset_sdiff_preparedDomains {Nc : ℕ → ℕ}
    (cell : (j : ℕ) → (ι → ZMod (towerSize L N k)) → ι → ZMod (Nc j))
    (hist : (j : ℕ) → HistoryStep (ι → ZMod (Nc j))) {R : ℕ} [NeZero (Nc (h + 1))]
    (hR : 2 ≤ R) (hcount : cubeCount (towerSize L N k) M L (h + 1) = R * Nc (h + 1))
    (hcell : cell (h + 1) = cubeIndex R (Nc (h + 1)) ∘
      cubeIndex (M * L ^ (h + 1)) (cubeCount (towerSize L N k) M L (h + 1)))
    (hΩ : ∀ x ∈ Ω (h + 1), cell (h + 1) x ∉ smallFieldComplement cell hist (h + 1)) :
    (Z : Set (ι → ZMod (towerSize L N k))) ∩
        cubeIndex (M * L ^ (h + 1)) (cubeCount (towerSize L N k) M L (h + 1)) ⁻¹'
          cubeNbhd (5 * R)
            (cubeIndex (M * L ^ (h + 1)) (cubeCount (towerSize L N k) M L (h + 1)) ''
              (cell h ⁻¹' postRegion cell hist h)) ⊆
      ((Z \ preparedDomains L N k M h 5 Ω Z (h + 1) : Finset _) : Set _) :=
  inter_preimage_cubeNbhd_postRegion_subset_sdiff_preparedDomains cell hist le_rfl (by omega)
    hcount hcell hΩ (by omega)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The cells of a level tile the finest torus** when `M ∣ N` and the cell parameter is a power
`L^e` with `e + j ≤ k` ((R1) of [CA] I:53633ff): `M L^e L^j ∣ L^k N`; the witness of the tiling
hypothesis of
`inter_preimage_cubeNbhd_five_mul_postRegion_physicalCell_subset_sdiff_preparedDomains`. -/
theorem mul_pow_mul_pow_dvd_towerSize (hdvd : M ∣ N) {e j : ℕ} (hej : e + j ≤ k) :
    M * L ^ e * L ^ j ∣ towerSize L N k := by
  rw [mul_assoc, ← pow_add, towerSize_eq, mul_comm M]
  exact Nat.mul_dvd_mul (pow_dvd_pow L hej) hdvd

omit [LinearOrder ι] in
/-- **[CA]'s five-cell margin of the prepared region at the physical cells**
((4.18:eq-graded-count-b), third line, I:55776: `dist_∞(Z_h ∩ Z, Z ∖ Z″_{h+1}) ≥ 5 a_{h+1}`), for
`r = 5`, the cells `physicalCell` of side `a_j = M R_j L^j` and a cell parameter `R_{h+1} ≥ 2`
((R1): `R_{h+1} ≥ L ≥ 2`): if the cells of level `h + 1` tile the torus (witness
`mul_pow_mul_pow_dvd_towerSize`) and no site of `Ω_{h+1}` has its cell in the small-field
complement `Q′̃² ∪ P′̃⁴ ∪ Ŷ̃⁸` of the history ((4.15.a); `Ω_{h+1} = ∅` is a witness), the sites
of `Z` within `5 R_{h+1}` layers of `M`-cubes of side `M L^{h+1}` (five cells) of the sites of
`Z_h^post` lie in `Z″_{h+1}`. -/
theorem inter_preimage_cubeNbhd_five_mul_postRegion_physicalCell_subset_sdiff_preparedDomains
    {R : ℕ → ℕ}
    (hist : (j : ℕ) → HistoryStep (ι → ZMod (cubeCount (towerSize L N k) (M * R j) L j)))
    (hR : 2 ≤ R (h + 1)) (hdvd : M * R (h + 1) * L ^ (h + 1) ∣ towerSize L N k)
    (hΩ : ∀ x ∈ Ω (h + 1), physicalCell (towerSize L N k) M L R (h + 1) x ∉
      smallFieldComplement (physicalCell (towerSize L N k) M L R) hist (h + 1)) :
    (Z : Set (ι → ZMod (towerSize L N k))) ∩
        cubeIndex (M * L ^ (h + 1)) (cubeCount (towerSize L N k) M L (h + 1)) ⁻¹'
          cubeNbhd (5 * R (h + 1))
            (cubeIndex (M * L ^ (h + 1)) (cubeCount (towerSize L N k) M L (h + 1)) ''
              (physicalCell (towerSize L N k) M L R h ⁻¹'
                postRegion (physicalCell (towerSize L N k) M L R) hist h)) ⊆
      ((Z \ preparedDomains L N k M h 5 Ω Z (h + 1) : Finset _) : Set _) := by
  have hpos := one_le_cubeCount hdvd
  have : NeZero (cubeCount (towerSize L N k) (M * R (h + 1)) L (h + 1)) := ⟨by omega⟩
  exact inter_preimage_cubeNbhd_five_mul_postRegion_subset_sdiff_preparedDomains _ hist hR
    (cubeCount_eq_mul_cubeCount_mul hdvd)
    (physicalCell_eq_comp ((Dvd.intro (R (h + 1)) (by ring)).trans hdvd)) hΩ

omit [LinearOrder ι] in
/-- **Outside `Z` the prepared domains are the old ones.** -/
theorem preparedDomains_sdiff (j : ℕ) : preparedDomains L N k M h r Ω Z j \ Z = Ω j \ Z := by
  unfold preparedDomains
  split_ifs
  · rfl
  · ext x
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto

/-- **A site of a prepared domain is near the old domain**: within graph distance
`d (M L^j (r + 1) - 1)` of a site of `Ω_j`. -/
theorem exists_mem_of_mem_preparedDomains (hdvd : M ∣ N) {j : ℕ} (hj : j ≤ k)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ preparedDomains L N k M h r Ω Z j) :
    ∃ x' ∈ Ω j, (𝕋 (towerSize L N k)).dist x x' ≤
      Fintype.card ι * (M * L ^ j * (r + 1) - 1) := by
  unfold preparedDomains at hx
  split_ifs at hx with hjh
  · exact ⟨x, hx, by simp⟩
  · rcases mem_union.1 hx with hx | hx
    · exact ⟨x, (mem_sdiff.1 hx).1, by simp⟩
    · obtain ⟨x', hx', t, ht, hxt⟩ :=
        exists_mem_of_mem_cubeGrow (towerSize_eq_mul_cubeCount hdvd hj) (mem_inter.1 hx).1
      exact ⟨x', hx', dist_le_of_add_eq ht hxt⟩

omit [NeZero L] [NeZero N] in
/-- A level-`j` cube lies in one level-`k` cube, `j ≤ k`. -/
theorem div_cubeSide_eq_of_le {j : ℕ} (hj : j ≤ k) {a b : ℕ}
    (hab : a / (M * L ^ j) = b / (M * L ^ j)) : a / (M * L ^ k) = b / (M * L ^ k) := by
  have : M * L ^ k = M * L ^ j * L ^ (k - j) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  rw [this, ← Nat.div_div_eq_div_mul a, ← Nat.div_div_eq_div_mul b, hab]

omit [NeZero L] [NeZero N] in
/-- **Separation up to a near enlargement**: if `Ω_j ⊆ P_j` and every site of `P_{j+1}` is within
graph distance `d (M L^{j+1} (r + 1) - 1)` of a site of `Ω_{j+1}`, then the sites outside `P_j`
are farther than `(ϱ - d (r + 1) M L) L^j` from those of `P_{j+1}`. -/
theorem _root_.LatticeGauge.IsDomainSequence.sub_lt_dist_of_near
    (hΩ : IsDomainSequence L N k M ϱ Ω) {P : ℕ → Finset (ι → ZMod (towerSize L N k))} {j : ℕ}
    (hj : j < k) (hP : Ω j ⊆ P j)
    (hnear : ∀ y ∈ P (j + 1), ∃ y' ∈ Ω (j + 1), (𝕋 (towerSize L N k)).dist y y' ≤
      Fintype.card ι * (M * L ^ (j + 1) * (r + 1) - 1))
    {x y : ι → ZMod (towerSize L N k)} (hx : x ∉ P j) (hy : y ∈ P (j + 1)) :
    (ϱ - Fintype.card ι * (r + 1) * M * L) * L ^ j < (𝕋 (towerSize L N k)).dist x y := by
  obtain ⟨y', hy', hd⟩ := hnear y hy
  have hsep := hΩ.separated j hj x (fun h ↦ hx (hP h)) y' hy'
  have htri := (Multiscale.torus_connected (ι := ι) (n := towerSize L N k)).dist_triangle
    (u := x) (v := y) (w := y')
  have hd' : ((𝕋 (towerSize L N k)).dist y y' : ℝ) ≤
      Fintype.card ι * (r + 1) * M * L * L ^ j := by
    have : (𝕋 (towerSize L N k)).dist y y' ≤ Fintype.card ι * (M * L ^ (j + 1) * (r + 1)) :=
      hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc ((𝕋 (towerSize L N k)).dist y y' : ℝ)
        ≤ ((Fintype.card ι * (M * L ^ (j + 1) * (r + 1)) : ℕ) : ℝ) := by exact_mod_cast this
      _ = Fintype.card ι * (r + 1) * M * L * L ^ j := by push_cast; ring
  have htri' : ((𝕋 (towerSize L N k)).dist x y' : ℝ) ≤
      (𝕋 (towerSize L N k)).dist x y + (𝕋 (towerSize L N k)).dist y y' := by
    exact_mod_cast htri
  linarith

/-- **The prepared domains form a domain sequence with separation `ϱ - d (r + 1) M L`** (CMP 122
(1989) 175, (1.12), with the separation repaired; see the module docstring), when
`d (r + 1) M L ≤ ϱ` (then the enlargement of `Ω_{j+1}` stays in `Ω_j`). -/
theorem isDomainSequence_preparedDomains (hΩ : IsDomainSequence L N k M ϱ Ω) (hdvd : M ∣ N)
    (hZ : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ k) = (y μ).val / (M * L ^ k)) → x ∈ Z → y ∈ Z)
    (hϱ : Fintype.card ι * (r + 1) * M * L ≤ ϱ) :
    IsDomainSequence L N k M (ϱ - Fintype.card ι * (r + 1) * M * L)
      (preparedDomains L N k M h r Ω Z) where
  antitone j hj := by
    intro y hy
    refine subset_preparedDomains j ?_
    by_contra hyΩ
    obtain ⟨y', hy', hd⟩ := exists_mem_of_mem_preparedDomains hdvd (show j + 1 ≤ k by omega) hy
    have hsep := hΩ.separated j hj y hyΩ y' hy'
    have hd' : ((𝕋 (towerSize L N k)).dist y y' : ℝ) ≤
        Fintype.card ι * (r + 1) * M * L * L ^ j := by
      have : (𝕋 (towerSize L N k)).dist y y' ≤ Fintype.card ι * (M * L ^ (j + 1) * (r + 1)) :=
        hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      calc ((𝕋 (towerSize L N k)).dist y y' : ℝ)
          ≤ ((Fintype.card ι * (M * L ^ (j + 1) * (r + 1)) : ℕ) : ℝ) := by exact_mod_cast this
        _ = Fintype.card ι * (r + 1) * M * L * L ^ j := by push_cast; ring
    have : (Fintype.card ι * (r + 1) * M * L * L ^ j : ℝ) ≤ ϱ * L ^ j :=
      mul_le_mul_of_nonneg_right hϱ (by positivity)
    linarith
  cubes j hj x y hxy hx := by
    unfold preparedDomains at hx ⊢
    split_ifs at hx ⊢ with hjh
    · exact hΩ.cubes j hj x y hxy hx
    have hZxy : x ∈ Z ↔ y ∈ Z :=
      ⟨hZ x y fun μ ↦ div_cubeSide_eq_of_le hj (hxy μ),
        hZ y x fun μ ↦ div_cubeSide_eq_of_le hj (hxy μ).symm⟩
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (mem_sdiff.2 ⟨hΩ.cubes j hj x y hxy (mem_sdiff.1 hx).1,
        fun h ↦ (mem_sdiff.1 hx).2 (hZxy.2 h)⟩)
    · obtain ⟨hxD, hxZ⟩ := mem_inter.1 hx
      have hq : cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) x =
          cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) y := by
        funext μ
        simp only [cubeIndex, hxy μ]
      rw [mem_cubeGrow, hq] at hxD
      exact mem_union_right _ (mem_inter.2 ⟨mem_cubeGrow.2 hxD, hZxy.1 hxZ⟩)
  separated j hj x hx y hy :=
    hΩ.sub_lt_dist_of_near hj (subset_preparedDomains j)
      (fun _ hy ↦ exists_mem_of_mem_preparedDomains hdvd hj hy) hx hy

end Prepared

/-! ### Adjoining the region, and the intermediate domains -/

section Intermediate

variable {ι : Type*} [Fintype ι] [LinearOrder ι]
variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))} {Z : Finset (ι → ZMod (towerSize L N k))}
  {h r : ℕ}

local notation "𝕋 " n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [NeZero L] [NeZero N] in
/-- **Adjoining a union of components of the large-field region** keeps a domain sequence: the
domains `Ω_j ∪ Z` (the region `Z` taken at every level, as in the determining set `𝔅_k(Z)` of
CMP 122 (1989) 175, (1.19)–(1.20), and in the healed domain `Ω′_k = Ω_k ∪ Z`) are a domain
sequence with the same separation, when `Z` is a union of cubes of level `k` and every site
outside `Z` adjacent to `Z` is in `Ω_k`: a geodesic entering `Z` leaves `Ω_{j+1}` first. -/
theorem isDomainSequence_union (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hZ : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ k) = (y μ).val / (M * L ^ k)) → x ∈ Z → y ∈ Z)
    (hexit : ∀ z ∈ Z, ∀ w ∉ Z, (𝕋 (towerSize L N k)).Adj z w → w ∈ Ω k) :
    IsDomainSequence L N k M ϱ (fun j ↦ Ω j ∪ Z) where
  antitone j hj := union_subset_union (hΩ.antitone j hj) le_rfl
  cubes j hj x y hxy hx := by
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (hΩ.cubes j hj x y hxy hx)
    · exact mem_union_right _ (hZ x y (fun μ ↦ div_cubeSide_eq_of_le hj (hxy μ)) hx)
  separated j hj x hx y hy := by
    classical
    have hxΩ : x ∉ Ω j := fun h ↦ hx (mem_union_left _ h)
    have hxZ : x ∉ Z := fun h ↦ hx (mem_union_right _ h)
    rcases mem_union.1 hy with hy | hyZ
    · exact hΩ.separated j hj x hxΩ y hy
    have hconn := Multiscale.torus_connected (ι := ι) (n := towerSize L N k)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart
      ((Z : Set (ι → ZMod (towerSize L N k)))ᶜ) (by simpa using hxZ) (by simpa using hyZ)
    have hw : d.fst ∈ Ω (j + 1) :=
      hΩ.antitone_le (by omega) le_rfl
        (hexit _ (by simpa using hd2) _ (by simpa using hd1) d.adj.symm)
    have hsupp := p.dart_fst_mem_support_of_mem_darts hd
    have hle : (𝕋 (towerSize L N k)).dist x d.fst ≤ (𝕋 (towerSize L N k)).dist x y :=
      (dist_le _).trans ((p.length_takeUntil_le_length hsupp).trans hp.le)
    have := hΩ.separated j hj x hxΩ _ hw
    have hle' : ((𝕋 (towerSize L N k)).dist x d.fst : ℝ) ≤ (𝕋 (towerSize L N k)).dist x y := by
      exact_mod_cast hle
    linarith

variable (L N k M h r) in
/-- **The domains after `n` integrations** (CMP 122 (1989) 175, (1.14)–(1.17)): the prepared
domains at the levels `j ≤ h + n`, the old domains above. Their retained bonds are the
determining sets `𝔅_k^{(n)}`: `𝔅_k^{(0)} = 𝔅_k` (`retainedBonds_intermediateDomains_zero`) and
`𝔅_k^{(k - h)} = 𝔅″_k` (`retainedBonds_intermediateDomains_sub`, (1.17)). -/
noncomputable def intermediateDomains (n : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N k)))
    (Z : Finset (ι → ZMod (towerSize L N k))) (j : ℕ) : Finset (ι → ZMod (towerSize L N k)) :=
  if j ≤ h + n then preparedDomains L N k M h r Ω Z j else Ω j

omit [LinearOrder ι] in
theorem intermediateDomains_zero : intermediateDomains L N k M h r 0 Ω Z = Ω := by
  funext j
  unfold intermediateDomains
  split_ifs with hj
  · exact preparedDomains_of_le hj
  · rfl

omit [LinearOrder ι] in
theorem subset_intermediateDomains (n j : ℕ) : Ω j ⊆ intermediateDomains L N k M h r n Ω Z j := by
  unfold intermediateDomains
  split_ifs
  · exact subset_preparedDomains j
  · exact le_rfl

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The layers only read the domains of the levels `j ≤ k`.** -/
theorem layer_congr {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : ∀ j ≤ k, Ω j = Ω' j) (x : ι → ZMod (towerSize L N k)) :
    Multiscale.layer k Ω x = Multiscale.layer k Ω' x := by
  unfold Multiscale.layer
  suffices key : ∀ n ≤ k, Nat.findGreatest (fun j ↦ x ∈ Ω j) n =
      Nat.findGreatest (fun j ↦ x ∈ Ω' j) n from key k le_rfl
  intro n hn
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.findGreatest_succ, hΩ (n + 1) hn, ih (by omega)]

/-- **The retained bonds only read the domains of the levels `j ≤ k`.** -/
theorem retainedBonds_congr {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : ∀ j ≤ k, Ω j = Ω' j) : retainedBonds L N k Ω = retainedBonds L N k Ω' := by
  have hs : ∀ i, levelSites L N k Ω i = levelSites L N k Ω' i := fun i ↦ by
    simp only [levelSites, hΩ 0 (Nat.zero_le _), layer_congr hΩ]
  have hs' : ∀ i, levelInnerSites L N k Ω i = levelInnerSites L N k Ω' i := fun i ↦ by
    simp only [levelInnerSites, hΩ 0 (Nat.zero_le _), layer_congr hΩ]
  funext i
  simp only [retainedBonds, hs, hs']

theorem retainedBonds_intermediateDomains_zero :
    retainedBonds L N k (intermediateDomains L N k M h r 0 Ω Z) = retainedBonds L N k Ω := by
  rw [intermediateDomains_zero]

/-- **The last determining set is that of the prepared domains** (CMP 122 (1989) 175, (1.17):
`𝔅_k^{(k - h)} = 𝔅″_k`). -/
theorem retainedBonds_intermediateDomains_sub :
    retainedBonds L N k (intermediateDomains L N k M h r (k - h) Ω Z) =
      retainedBonds L N k (preparedDomains L N k M h r Ω Z) :=
  retainedBonds_congr fun j hj ↦ by
    unfold intermediateDomains
    split_ifs with hjh
    · rfl
    · rw [preparedDomains_of_le (by omega)]

/-- **The intermediate domains are a domain sequence with separation `ϱ - d (r + 1) M L`**
(CMP 122 (1989) 175, (1.14)–(1.16)), when `d (r + 1) M L ≤ ϱ`. -/
theorem isDomainSequence_intermediateDomains (hΩ : IsDomainSequence L N k M ϱ Ω) (hdvd : M ∣ N)
    (hZ : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ k) = (y μ).val / (M * L ^ k)) → x ∈ Z → y ∈ Z)
    (hϱ : Fintype.card ι * (r + 1) * M * L ≤ ϱ) (n : ℕ) :
    IsDomainSequence L N k M (ϱ - Fintype.card ι * (r + 1) * M * L)
      (intermediateDomains L N k M h r n Ω Z) where
  antitone j hj := by
    have hP := isDomainSequence_preparedDomains (h := h) hΩ hdvd hZ hϱ
    unfold intermediateDomains
    by_cases hj1 : j + 1 ≤ h + n
    · rw [ite_eq_left hj1, ite_eq_left (by omega : j ≤ h + n)]
      exact hP.antitone j hj
    rw [ite_eq_right hj1]
    by_cases hj0 : j ≤ h + n
    · rw [ite_eq_left hj0]
      exact (hΩ.antitone j hj).trans (subset_preparedDomains j)
    · rw [ite_eq_right hj0]
      exact hΩ.antitone j hj
  cubes j hj x y hxy hx := by
    have hP := isDomainSequence_preparedDomains (h := h) hΩ hdvd hZ hϱ
    unfold intermediateDomains at hx ⊢
    split_ifs at hx ⊢
    · exact hP.cubes j hj x y hxy hx
    · exact hΩ.cubes j hj x y hxy hx
  separated j hj x hx y hy :=
    hΩ.sub_lt_dist_of_near hj (subset_intermediateDomains n j) (fun y hy ↦ by
      unfold intermediateDomains at hy
      split_ifs at hy
      · exact exists_mem_of_mem_preparedDomains hdvd hj hy
      · exact ⟨y, hy, by simp⟩) hx hy

end Intermediate

/-! ### The separation is not kept -/

section Counterexample

local notation "𝕋 " n => addCayley (Set.range fun μ : Fin 1 ↦ (Pi.single μ 1 : Fin 1 → ZMod n))

/-- **The separation `ϱ L^j` fails for the prepared domains** (CMP 122 (1989) 175, (1.12),
"`{Ω″_j}` is an admissible sequence"): on the circle `ℤ/32` (`L = 2`, `N = 8`, `k = 2`, `M = 1`,
`ϱ = 4`, `h = 0`, `r = 1`), the domains `Ω_0 = [0, 28)`, `Ω_1 = [4, 24)`, `Ω_2 = [12, 16)` and the
large-field region `Z = Ω_2ᶜ` satisfy every hypothesis of `isDomainSequence_preparedDomains`, with
`d (r + 1) M L = ϱ`, and the exit sites of `Z` lie in `Ω_2`; at `j = h = 0` the sites
`28 ∉ Ω″_0 = Ω_0` and `25 ∈ Ω″_1` are at distance `3 ≤ ϱ`: inside `Z` the enlargement of
`Ω_{h+1}` by a layer of its cubes approaches `Ω_hᶜ`, which is not enlarged. -/
theorem exists_not_separated_preparedDomains :
    ∃ (Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 2 8 2)))
      (Z : Finset (Fin 1 → ZMod (towerSize 2 8 2))),
      IsDomainSequence 2 8 2 1 4 Ω ∧
      (∀ x y : Fin 1 → ZMod (towerSize 2 8 2),
        (∀ μ, (x μ).val / (1 * 2 ^ 2) = (y μ).val / (1 * 2 ^ 2)) → x ∈ Z → y ∈ Z) ∧
      (∀ z ∈ Z, ∀ w ∉ Z, (𝕋 (towerSize 2 8 2)).Adj z w → w ∈ Ω 2) ∧
      (Fintype.card (Fin 1) * (1 + 1) * 1 * 2 : ℝ) ≤ 4 ∧
      ∃ x ∉ preparedDomains 2 8 2 1 0 1 Ω Z 0, ∃ y ∈ preparedDomains 2 8 2 1 0 1 Ω Z 1,
        ¬ (4 : ℝ) * (2 : ℕ) ^ 0 < (𝕋 (towerSize 2 8 2)).dist x y := by
  have h32 : ((towerSize 2 8 2 : ℕ) : ℤ) = 32 := rfl
  have hlt : ∀ a : ZMod (towerSize 2 8 2), a.val < 32 := fun a ↦ (ZMod.val_lt a).trans_eq rfl
  have hstep (R : ℕ) (x y : Fin 1 → ZMod (towerSize 2 8 2))
      (hd : (𝕋 (towerSize 2 8 2)).dist x y ≤ R) :
      ∃ t : ℤ, |t| ≤ R ∧ ((y 0).val : ℤ) = (((x 0).val : ℤ) + t) % 32 := by
    obtain ⟨t, ht, hxt⟩ := mem_cubeNbhd_of_dist_le hd
    refine ⟨t 0, ht 0, ?_⟩
    have hy0 : y 0 = ((((x 0).val : ℤ) + t 0 : ℤ) : ZMod (towerSize 2 8 2)) := by
      rw [Set.mem_singleton_iff] at hxt
      rw [← hxt]
      push_cast
      simp
    have hv := ZMod.val_intCast (n := towerSize 2 8 2) (((x 0).val : ℤ) + t 0)
    rw [← hy0, h32] at hv
    exact hv
  have hd3 : (𝕋 (towerSize 2 8 2)).dist (fun _ ↦ (28 : ZMod (towerSize 2 8 2))) (fun _ ↦ 25)
      ≤ 3 := by
    simpa using dist_le_of_add_eq (ι := Fin 1) (m := towerSize 2 8 2) (R := 3)
      (x := fun _ ↦ 28) (x' := fun _ ↦ 25) (t := fun _ ↦ -3) (fun _ ↦ by norm_num)
      (by funext μ; fin_cases μ; decide)
  refine ⟨fun j ↦ univ.filter fun x ↦ (j = 0 → (x 0).val < 28) ∧
      (j = 1 → 4 ≤ (x 0).val ∧ (x 0).val < 24) ∧ (2 ≤ j → 12 ≤ (x 0).val ∧ (x 0).val < 16),
    univ.filter fun x ↦ (x 0).val < 12 ∨ 16 ≤ (x 0).val, ⟨?_, ?_, ?_⟩, ?_, ?_, by norm_num,
    fun _ ↦ 28, ?_, fun _ ↦ 25, ?_, not_lt.2 ?_⟩
  · intro j hj x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  · intro j hj x y hxy hx
    have h := hxy 0
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    interval_cases j <;> norm_num at h <;> omega
  · intro j hj x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    have hx0 := hlt (x 0)
    have hy0 := hlt (y 0)
    interval_cases j
    · by_contra hle
      have hd : (𝕋 (towerSize 2 8 2)).dist x y ≤ 4 := by
        have : ((𝕋 (towerSize 2 8 2)).dist x y : ℝ) ≤ 4 := by simpa using hle
        exact_mod_cast this
      obtain ⟨t, ht, hv⟩ := hstep 4 x y hd
      have ht' := abs_le.1 ht
      push_cast at ht'
      omega
    · by_contra hle
      have hd : (𝕋 (towerSize 2 8 2)).dist x y ≤ 8 := by
        have := not_lt.1 hle
        norm_num at this
        exact this
      obtain ⟨t, ht, hv⟩ := hstep 8 x y hd
      have ht' := abs_le.1 ht
      push_cast at ht'
      omega
  · intro x y hxy hx
    have h := hxy 0
    norm_num at h
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  · intro z _ w hw _
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    omega
  · rw [preparedDomains_of_le le_rfl]
    have h28 : (28 : ZMod (towerSize 2 8 2)).val = 28 := rfl
    simp [h28]
  · have h22 : (22 : ZMod (towerSize 2 8 2)).val = 22 := rfl
    have h25 : (25 : ZMod (towerSize 2 8 2)).val = 25 := rfl
    simp only [preparedDomains, show ¬ (1 ≤ 0) by norm_num, ite_false, mem_union, mem_sdiff,
      mem_inter]
    right
    refine ⟨?_, by simp [h25]⟩
    rw [mem_cubeGrow]
    refine ⟨fun _ ↦ -1, fun _ ↦ by norm_num, fun _ ↦ 22, by simp [h22], ?_⟩
    funext μ
    fin_cases μ
    simp only [cubeIndex, Pi.add_apply, h22, h25]
    decide
  · have : ((𝕋 (towerSize 2 8 2)).dist (fun _ ↦ (28 : ZMod (towerSize 2 8 2))) (fun _ ↦ 25) : ℝ)
        ≤ 3 := by exact_mod_cast hd3
    norm_num
    linarith

/-- **The prepared large-field region does not contain the old one** ([CA] I:55765–55772:
"`Z″_{h+1}` … contains `Ωᶜ_{h+1} ∩ Z` together with the points of `Z` in the five layers …",
false for [CA]'s own `Z″ = (Ω^{∼5})ᶜ ∩ Z`; the true inclusion is `sdiff_preparedDomains_subset`,
the corrected margin statement `inter_preimage_cubeNbhd_subset_sdiff_preparedDomains`): on the
circle `ℤ/4` (`L = 2`, `N = 2`, `k = 1`, `M = 1`, `ϱ = 4`, `h = 0`, `r = 1`) the domains
`Ω_0 = ℤ/4`, `Ω_1 = {0, 1}` and `Z = ℤ/4` satisfy every hypothesis of
`isDomainSequence_preparedDomains`, and the site `2 ∈ Z ∖ Ω_1` lies in `Ω″_1`. -/
theorem exists_not_sdiff_subset_sdiff_preparedDomains :
    ∃ (Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 2 2 1)))
      (Z : Finset (Fin 1 → ZMod (towerSize 2 2 1))),
      IsDomainSequence 2 2 1 1 4 Ω ∧
      (∀ x y : Fin 1 → ZMod (towerSize 2 2 1),
        (∀ μ, (x μ).val / (1 * 2 ^ 1) = (y μ).val / (1 * 2 ^ 1)) → x ∈ Z → y ∈ Z) ∧
      (Fintype.card (Fin 1) * (1 + 1) * 1 * 2 : ℝ) ≤ 4 ∧
      ¬ Z \ Ω 1 ⊆ Z \ preparedDomains 2 2 1 1 0 1 Ω Z 1 := by
  have h0 : (0 : ZMod (towerSize 2 2 1)).val = 0 := rfl
  have h2 : (2 : ZMod (towerSize 2 2 1)).val = 2 := rfl
  refine ⟨fun j ↦ univ.filter fun x ↦ j = 0 ∨ (x 0).val < 2, univ, ⟨?_, ?_, ?_⟩,
    fun _ _ _ _ ↦ mem_univ _, by norm_num, fun hsub ↦ ?_⟩
  · intro j hj x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  · intro j hj x y hxy hx
    have h := hxy 0
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    interval_cases j <;> norm_num at h <;> omega
  · intro j hj x hx
    simp only [mem_filter, mem_univ, true_and, not_or] at hx
    omega
  have hx := hsub (x := fun _ ↦ 2) (mem_sdiff.2 ⟨mem_univ _, by simp [h2]⟩)
  refine (mem_sdiff.1 hx).2 ?_
  simp only [preparedDomains, show ¬ (1 ≤ 0) by norm_num, ite_false, mem_union, mem_sdiff,
    mem_inter]
  right
  refine ⟨?_, mem_univ _⟩
  rw [mem_cubeGrow]
  refine ⟨fun _ ↦ -1, fun _ ↦ by norm_num, fun _ ↦ 0, by simp [h0], ?_⟩
  funext μ
  fin_cases μ
  simp only [cubeIndex, Pi.add_apply, h0, h2]
  decide

/-- **The complement of an enlargement does not contain the complement** ([CA] I:55690–55694,
`(Ω^{∼5})ᶜ ∩ Y ⊇ Ωᶜ ∩ Y`, false; the true inclusion is `compl_cubeGrow_subset`): on the circle
`ℤ/4` with unit cubes, the site `1 ∉ {0}` lies in the enlargement of `{0}` by five layers. -/
theorem not_forall_inter_subset_compl_cubeGrow :
    ¬ ∀ A Y : Finset (Fin 1 → ZMod 4), Aᶜ ∩ Y ⊆ (cubeGrow 1 4 5 A)ᶜ ∩ Y := by
  intro hA
  have h1 := hA {fun _ ↦ 0} univ (x := fun _ ↦ 1) (by decide)
  refine (mem_compl.1 (mem_inter.1 h1).1) (mem_cubeGrow.2 ?_)
  refine ⟨fun _ ↦ -1, fun _ ↦ by norm_num, fun _ ↦ 0, by simp, ?_⟩
  funext μ
  fin_cases μ
  decide

end Counterexample

end LatticeGauge.LargeField
