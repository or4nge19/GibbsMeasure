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
175, (1.10)–(1.12), pp. 179–180. Before the operation `ℝ` acts on a union `Z` of components of the
large-field region, the integrations of the levels `h + 1, …, k` near `∂Z` replace the domains
`Ω_j` by the **prepared domains** (`preparedDomains`, (1.12))
`Ω″_j = (Ω_j^{-r} ∩ Z) ∪ (Ω_j ∖ Z)` for `j > h` and `Ω″_j = Ω_j` for `j ≤ h`, where `Ω_j^{-r}` is
`Ω_j` with `r` layers of its cubes of side `M L^j` removed (`cubeShrink`; `r = 5` in (1.11)).
Bałaban asserts that `{Ω″_j}` "is an admissible sequence" without proof.

**What is true** (on the carrier's domain sequences, `IsDomainSequence`, cubes of side `M L^j`
and separation `ϱ L^j`, on a torus tiled by the cubes, `M ∣ N`, with `Z` a union of cubes of
level `k`):

* `isDomainSequence_preparedDomains`: if `r + 1 ≤ r L`, the prepared domains are a domain
  sequence with the separation `ϱ - d (r + 1) M` (`d = |ι|`): a site removed by the shrinking is
  within `d (M L^j (r + 1) - 1)` of `Ω_jᶜ` (`exists_notMem_of_notMem_cubeShrink`).
* `preparedDomains_separated`: if moreover every site outside `Z` adjacent to `Z` is in `Ω_k`
  (`Z` is a union of components of the large-field region), `d (r + 1) ≤ r L` and
  `d (r + 1) M ≤ ϱ L`, the separation `ϱ L^j` itself holds at every level `j ≤ k - 2`. Inside `Z`
  the shrinking of the next level absorbs the loss (`IsDomainSequence.add_lt_dist`); across `∂Z`
  the exit site lies in `Ω_k ⊆ Ω_{j+2}`, two layers coarser, which absorbs it.

**What is false.** At the top level `j = k - 1` the separation `ϱ L^{k-1}` fails in general: a
site `x ∈ Z` removed by the shrinking of `Ω_{k-1}` near `∂Z` may lie at distance
`ϱ L^{k-1} - O(M L^{k-1})` from a site of `Ω_k ∖ Z = Ω″_k ∖ Z` when the original separation is
tight. In Bałaban's running
regime the top `N₀ ≥ 2` levels of the prepared sequence are rebuilt on `M`-cubes with a one-layer
separation ((1.10)), so the top transition he needs is of the degraded kind, and the transition
`k₀ → k₀ + 1` is of the kind of `preparedDomains_separated` (`k₀ + 2 ≤ k`).

The graph distance and the sup displacement are compared by `mem_cubeNbhd_of_dist_le` (a walk of
length `ℓ` is a sum of `ℓ` unit steps) and `dist_le_of_add_eq` (through the `ℓ¹` distance).
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge.LargeField

/-! ### Cube interiors of sets of sites -/

section Shrink

variable {ι : Type*} {m s Nc : ℕ}

theorem cubeIndex_eq_iff [NeZero m] (hm : m = s * Nc) {x y : ι → ZMod m} :
    cubeIndex s Nc x = cubeIndex s Nc y ↔ ∀ μ, (x μ).val / s = (y μ).val / s := by
  have : NeZero Nc := ⟨fun h ↦ NeZero.ne m (by rw [hm, h, mul_zero])⟩
  rw [funext_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [← (ZMod.val_injective _).eq_iff, val_cubeIndex hm.le, val_cubeIndex hm.le]

/-- **Every cube of a tiling has a site**: the floor quotient is onto. -/
theorem cubeIndex_surjective [NeZero m] (hm : m = s * Nc) :
    Function.Surjective (cubeIndex (ι := ι) (n := m) s Nc) := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  have : NeZero Nc := ⟨fun h ↦ NeZero.ne m (by rw [hm, h, mul_zero])⟩
  intro c
  refine ⟨fun μ ↦ (((c μ).val * s : ℤ) : ZMod m), funext fun μ ↦ ?_⟩
  rw [cubeIndex_apply_eq_intCast hm _ μ rfl, Int.mul_ediv_cancel _ (by exact_mod_cast hs.ne'),
    Int.cast_natCast, ZMod.natCast_zmod_val]

open Classical in
/-- **The `r`-layer interior `A^{-r}` of a set of sites at cube side `s`** (CMP 122 (1989) 175,
p. 179, `Ω_j^{-n}`): the sites of `A` whose cube lies `r` layers of cubes deep inside the cubes
meeting `A` (`cubeInterior`). -/
noncomputable def cubeShrink (s Nc r : ℕ) (A : Finset (ι → ZMod m)) : Finset (ι → ZMod m) :=
  A.filter fun x ↦ cubeIndex s Nc x ∈ cubeInterior r (cubeIndex s Nc '' (A : Set (ι → ZMod m)))

theorem mem_cubeShrink {r : ℕ} {A : Finset (ι → ZMod m)} {x : ι → ZMod m} :
    x ∈ cubeShrink s Nc r A ↔
      x ∈ A ∧ cubeIndex s Nc x ∈ cubeInterior r (cubeIndex s Nc '' (A : Set (ι → ZMod m))) := by
  simp only [cubeShrink, mem_filter]

theorem cubeShrink_subset (r : ℕ) (A : Finset (ι → ZMod m)) : cubeShrink s Nc r A ⊆ A :=
  fun _ hx ↦ (mem_cubeShrink.1 hx).1

/-- **A site removed by the shrinking is near the complement**: within sup displacement
`s (r + 1) - 1` of a site outside `A`. -/
theorem exists_notMem_of_notMem_cubeShrink [NeZero m] (hm : m = s * Nc) {r : ℕ}
    {A : Finset (ι → ZMod m)} {x : ι → ZMod m} (hx : x ∉ cubeShrink s Nc r A) :
    ∃ x' ∉ A, ∃ t : ι → ℤ, (∀ μ, |t μ| ≤ ((s * (r + 1) - 1 : ℕ) : ℤ)) ∧
      x + (fun μ ↦ (t μ : ZMod m)) = x' := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  by_cases hxA : x ∈ A
  · have hc : ¬ cubeIndex s Nc x ∈ cubeInterior r (cubeIndex s Nc '' (A : Set (ι → ZMod m))) :=
      fun h ↦ hx (mem_cubeShrink.2 ⟨hxA, h⟩)
    simp only [cubeInterior, Set.mem_ofPred_eq] at hc
    push Not at hc
    obtain ⟨t, ht, hnot⟩ := hc
    obtain ⟨y, hy⟩ := cubeIndex_surjective (ι := ι) hm
      (cubeIndex s Nc x + fun i ↦ (t i : ZMod Nc))
    have hyA : y ∉ A := fun h ↦ hnot ⟨y, h, hy⟩
    have hmem : x ∈ cubeIndex s Nc ⁻¹' cubeNbhd r (cubeIndex s Nc '' ({y} : Set _)) :=
      ⟨t, ht, y, rfl, hy⟩
    obtain ⟨t', ht', hxy⟩ := cubeIndex_preimage_cubeNbhd_subset hs hm r {y} hmem
    exact ⟨y, hyA, t', ht', hxy⟩
  · exact ⟨x, hxA, 0, fun μ ↦ by simp, by funext μ; simp⟩

/-- **The shrinking keeps a sup ball inside**: if `A` is a union of cubes, every site within sup
displacement `r s` of a site of `A^{-r}` is in `A`. -/
theorem mem_of_mem_cubeShrink [NeZero m] (hm : m = s * Nc) {r : ℕ} {A : Finset (ι → ZMod m)}
    (hA : ∀ x y, cubeIndex s Nc x = cubeIndex s Nc y → x ∈ A → y ∈ A) {y w : ι → ZMod m}
    (hy : y ∈ cubeShrink s Nc r A) (hw : w ∈ cubeNbhd (r * s) ({y} : Set (ι → ZMod m))) :
    w ∈ A := by
  have hs : 0 < s := Nat.pos_of_ne_zero fun h ↦ NeZero.ne m (by rw [hm, h, zero_mul])
  have hr : (r * s + s - 1) / s = r := by
    refine Nat.div_eq_of_lt_le (by omega) ?_
    rw [Nat.succ_mul]
    omega
  have h1 := cubeIndex_image_cubeNbhd_subset hs hm (r * s) {y} ⟨w, hw, rfl⟩
  rw [hr] at h1
  obtain ⟨t, ht, y', rfl, hq⟩ := h1
  obtain ⟨-, hyI⟩ := mem_cubeShrink.1 hy
  obtain ⟨a, haA, ha⟩ := hyI (-t) fun i ↦ by simpa using ht i
  refine hA a w ?_ haA
  rw [ha, hq]
  funext i
  simp

end Shrink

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
/-- **The prepared domains** `Ω″_j` (CMP 122 (1989) 175, (1.11)–(1.12)) of a domain sequence `Ω`
at a region `Z`: for `j > h`, `Ω_j^{-r}` inside `Z` and `Ω_j` outside (`r = 5` in (1.11)); for
`j ≤ h`, `Ω_j`. -/
noncomputable def preparedDomains (Ω : ℕ → Finset (ι → ZMod (towerSize L N k)))
    (Z : Finset (ι → ZMod (towerSize L N k))) (j : ℕ) : Finset (ι → ZMod (towerSize L N k)) :=
  if j ≤ h then Ω j else
    Ω j \ Z ∪ cubeShrink (M * L ^ j) (cubeCount (towerSize L N k) M L j) r (Ω j) ∩ Z

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem preparedDomains_of_le {j : ℕ} (hj : j ≤ h) : preparedDomains L N k M h r Ω Z j = Ω j :=
  ite_eq_left hj

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem preparedDomains_subset (j : ℕ) : preparedDomains L N k M h r Ω Z j ⊆ Ω j := by
  unfold preparedDomains
  split_ifs
  · exact le_rfl
  · exact union_subset sdiff_subset (inter_subset_left.trans (cubeShrink_subset _ _))

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **Outside `Z` the prepared domains are the old ones.** -/
theorem preparedDomains_sdiff (j : ℕ) : preparedDomains L N k M h r Ω Z j \ Z = Ω j \ Z := by
  unfold preparedDomains
  split_ifs
  · rfl
  · ext x
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto

/-- **A site outside a prepared domain is near the old complement**: within graph distance
`d (M L^j (r + 1) - 1)` of a site outside `Ω_j`. -/
theorem exists_notMem_of_notMem_preparedDomains (hdvd : M ∣ N) {j : ℕ} (hj : j ≤ k)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∉ preparedDomains L N k M h r Ω Z j) :
    ∃ x' ∉ Ω j, (𝕋 (towerSize L N k)).dist x x' ≤
      Fintype.card ι * (M * L ^ j * (r + 1) - 1) := by
  unfold preparedDomains at hx
  split_ifs at hx with hjh
  · exact ⟨x, hx, by simp⟩
  · by_cases hxZ : x ∈ Z
    · have hxD : x ∉ cubeShrink (M * L ^ j) (cubeCount (towerSize L N k) M L j) r (Ω j) :=
        fun h ↦ hx (mem_union_right _ (mem_inter.2 ⟨h, hxZ⟩))
      obtain ⟨x', hx', t, ht, hxt⟩ :=
        exists_notMem_of_notMem_cubeShrink (towerSize_eq_mul_cubeCount hdvd hj) hxD
      exact ⟨x', hx', dist_le_of_add_eq ht hxt⟩
    · have : x ∉ Ω j := fun h ↦ hx (mem_union_left _ (mem_sdiff.2 ⟨h, hxZ⟩))
      exact ⟨x, this, by simp⟩

omit [NeZero L] [NeZero N] in
/-- A level-`j` cube lies in one level-`k` cube, `j ≤ k`. -/
theorem div_cubeSide_eq_of_le {j : ℕ} (hj : j ≤ k) {a b : ℕ}
    (hab : a / (M * L ^ j) = b / (M * L ^ j)) : a / (M * L ^ k) = b / (M * L ^ k) := by
  have : M * L ^ k = M * L ^ j * L ^ (k - j) := by
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hj]
  rw [this, ← Nat.div_div_eq_div_mul a, ← Nat.div_div_eq_div_mul b, hab]

omit [NeZero L] [NeZero N] in
/-- **Separation up to a near replacement**: if every site outside `P_j` is within graph distance
`d (M L^j (r + 1) - 1)` of a site outside `Ω_j`, and `P_{j+1} ⊆ Ω_{j+1}`, then the sites outside
`P_j` are farther than `(ϱ - d (r + 1) M) L^j` from those of `P_{j+1}`. -/
theorem _root_.LatticeGauge.IsDomainSequence.sub_lt_dist_of_near
    (hΩ : IsDomainSequence L N k M ϱ Ω) {P : ℕ → Finset (ι → ZMod (towerSize L N k))} {j : ℕ}
    (hj : j < k) (hP : P (j + 1) ⊆ Ω (j + 1))
    (hnear : ∀ x ∉ P j, ∃ x' ∉ Ω j, (𝕋 (towerSize L N k)).dist x x' ≤
      Fintype.card ι * (M * L ^ j * (r + 1) - 1))
    {x y : ι → ZMod (towerSize L N k)} (hx : x ∉ P j) (hy : y ∈ P (j + 1)) :
    (ϱ - Fintype.card ι * (r + 1) * M) * L ^ j < (𝕋 (towerSize L N k)).dist x y := by
  obtain ⟨x', hx', hd⟩ := hnear x hx
  have hsep := hΩ.separated j hj x' hx' y (hP hy)
  have htri := (Multiscale.torus_connected (ι := ι) (n := towerSize L N k)).dist_triangle
    (u := x') (v := x) (w := y)
  rw [dist_comm (u := x') (v := x)] at htri
  have hd' : ((𝕋 (towerSize L N k)).dist x x' : ℝ) ≤
      Fintype.card ι * (r + 1) * M * L ^ j := by
    have : (𝕋 (towerSize L N k)).dist x x' ≤ Fintype.card ι * (M * L ^ j * (r + 1)) :=
      hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc ((𝕋 (towerSize L N k)).dist x x' : ℝ)
        ≤ ((Fintype.card ι * (M * L ^ j * (r + 1)) : ℕ) : ℝ) := by exact_mod_cast this
      _ = Fintype.card ι * (r + 1) * M * L ^ j := by push_cast; ring
  have htri' : ((𝕋 (towerSize L N k)).dist x' y : ℝ) ≤
      (𝕋 (towerSize L N k)).dist x x' + (𝕋 (towerSize L N k)).dist x y := by
    exact_mod_cast htri
  linarith

/-- **The prepared domains form a domain sequence with separation `ϱ - d (r + 1) M`** (CMP 122
(1989) 175, (1.12), with the separation repaired; see the module docstring). -/
theorem isDomainSequence_preparedDomains (hΩ : IsDomainSequence L N k M ϱ Ω) (hdvd : M ∣ N)
    (hZ : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ k) = (y μ).val / (M * L ^ k)) → x ∈ Z → y ∈ Z)
    (hL : r + 1 ≤ r * L) :
    IsDomainSequence L N k M (ϱ - Fintype.card ι * (r + 1) * M)
      (preparedDomains L N k M h r Ω Z) where
  antitone j hj := by
    intro y hy
    by_cases hjh : j + 1 ≤ h
    · rw [preparedDomains_of_le hjh] at hy
      rw [preparedDomains_of_le (by omega)]
      exact hΩ.antitone j hj hy
    have hy' := preparedDomains_subset (j + 1) hy
    by_cases hjh' : j ≤ h
    · rw [preparedDomains_of_le hjh']
      exact hΩ.antitone j hj hy'
    unfold preparedDomains at hy ⊢
    rw [ite_eq_right hjh] at hy
    rw [ite_eq_right hjh']
    rcases mem_union.1 hy with hy | hy
    · exact mem_union_left _ (mem_sdiff.2 ⟨hΩ.antitone j hj (mem_sdiff.1 hy).1,
        (mem_sdiff.1 hy).2⟩)
    refine mem_union_right _ (mem_inter.2 ⟨?_, (mem_inter.1 hy).2⟩)
    by_contra hyD
    obtain ⟨x', hx', t, ht, hyt⟩ :=
      exists_notMem_of_notMem_cubeShrink (towerSize_eq_mul_cubeCount hdvd hj.le) hyD
    refine hx' (hΩ.antitone j hj (mem_of_mem_cubeShrink
      (towerSize_eq_mul_cubeCount hdvd (show j + 1 ≤ k by omega))
      (fun a b hab ha ↦ hΩ.cubes (j + 1) (by omega) a b
        ((cubeIndex_eq_iff (towerSize_eq_mul_cubeCount hdvd (by omega))).1 hab) ha)
      (mem_inter.1 hy).1 ⟨-t, fun μ ↦ ?_, ?_⟩))
    · have h2 : M * L ^ j * (r + 1) - 1 ≤ r * (M * L ^ (j + 1)) :=
        (Nat.sub_le _ _).trans ((Nat.mul_le_mul_left _ hL).trans_eq (by ring))
      simp only [Pi.neg_apply, abs_neg]
      exact (ht μ).trans (by exact_mod_cast h2)
    · rw [Set.mem_singleton_iff, ← hyt]
      funext μ
      simp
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
      obtain ⟨hxΩ, hxI⟩ := mem_cubeShrink.1 hxD
      have hq : cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) x =
          cubeIndex (M * L ^ j) (cubeCount (towerSize L N k) M L j) y := by
        funext μ
        simp only [cubeIndex, hxy μ]
      rw [hq] at hxI
      exact mem_union_right _ (mem_inter.2 ⟨mem_cubeShrink.2 ⟨hΩ.cubes j hj x y hxy hxΩ,
        hxI⟩, hZxy.1 hxZ⟩)
  separated j hj x hx y hy :=
    hΩ.sub_lt_dist_of_near hj (preparedDomains_subset (j + 1))
      (fun _ hx ↦ exists_notMem_of_notMem_preparedDomains hdvd hj.le hx) hx hy

/-- **Below the top level the prepared domains keep the separation `ϱ L^j`** (CMP 122 (1989) 175,
(1.12)), when `Z` is a union of components of the large-field region (every site outside `Z`
adjacent to `Z` is in `Ω_k`), `d (r + 1) ≤ r L` and `d (r + 1) M ≤ ϱ L`. -/
theorem preparedDomains_separated (hΩ : IsDomainSequence L N k M ϱ Ω) (hdvd : M ∣ N)
    (hexit : ∀ z ∈ Z, ∀ w ∉ Z, (𝕋 (towerSize L N k)).Adj z w → w ∈ Ω k)
    (hr : Fintype.card ι * (r + 1) ≤ r * L) (hϱ : Fintype.card ι * (r + 1) * M ≤ ϱ * L)
    {j : ℕ} (hj : j + 2 ≤ k) {x y : ι → ZMod (towerSize L N k)}
    (hx : x ∉ preparedDomains L N k M h r Ω Z j)
    (hy : y ∈ preparedDomains L N k M h r Ω Z (j + 1)) :
    ϱ * L ^ j < (𝕋 (towerSize L N k)).dist x y := by
  have hconn := Multiscale.torus_connected (ι := ι) (n := towerSize L N k)
  have hyΩ := preparedDomains_subset (j + 1) hy
  by_cases hxΩ : x ∉ Ω j
  · exact hΩ.separated j (by omega) x hxΩ y hyΩ
  push Not at hxΩ
  obtain ⟨x', hx', hd⟩ := exists_notMem_of_notMem_preparedDomains hdvd (by omega) hx
  have hjh : ¬ j ≤ h := fun hjh ↦ hx (by rw [preparedDomains_of_le hjh]; exact hxΩ)
  have hxZ : x ∈ Z := by
    by_contra hxZ
    refine hx ?_
    unfold preparedDomains
    rw [ite_eq_right hjh]
    exact mem_union_left _ (mem_sdiff.2 ⟨hxΩ, hxZ⟩)
  -- the distance from `x` to `x'`, in the units of the level
  have ha : ((𝕋 (towerSize L N k)).dist x x' : ℝ) ≤ Fintype.card ι * (r + 1) * M * L ^ j := by
    have : (𝕋 (towerSize L N k)).dist x x' ≤ Fintype.card ι * (M * L ^ j * (r + 1)) :=
      hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    calc ((𝕋 (towerSize L N k)).dist x x' : ℝ)
        ≤ ((Fintype.card ι * (M * L ^ j * (r + 1)) : ℕ) : ℝ) := by exact_mod_cast this
      _ = Fintype.card ι * (r + 1) * M * L ^ j := by push_cast; ring
  have htri : ∀ u, ((𝕋 (towerSize L N k)).dist x' u : ℝ) ≤
      (𝕋 (towerSize L N k)).dist x x' + (𝕋 (towerSize L N k)).dist x u := fun u ↦ by
    have := hconn.dist_triangle (u := x') (v := x) (w := u)
    rw [dist_comm (u := x') (v := x)] at this
    exact_mod_cast this
  by_cases hyZ : y ∈ Z
  · -- inside `Z`: `y` is deep in `Ω_{j+1}`
    have hyD : y ∈ cubeShrink (M * L ^ (j + 1)) (cubeCount (towerSize L N k) M L (j + 1)) r
        (Ω (j + 1)) := by
      unfold preparedDomains at hy
      rw [ite_eq_right (by omega)] at hy
      rcases mem_union.1 hy with hy | hy
      · exact absurd hyZ (mem_sdiff.1 hy).2
      · exact (mem_inter.1 hy).1
    have hball : ∀ w, (𝕋 (towerSize L N k)).dist w y ≤ r * (M * L ^ (j + 1)) →
        w ∈ Ω (j + 1) := fun w hw ↦
      mem_of_mem_cubeShrink (towerSize_eq_mul_cubeCount hdvd (show j + 1 ≤ k by omega))
        (fun a b hab ha ↦ hΩ.cubes (j + 1) (by omega) a b
          ((cubeIndex_eq_iff (towerSize_eq_mul_cubeCount hdvd (by omega))).1 hab) ha)
        hyD (mem_cubeNbhd_of_dist_le hw)
    have h1 := hΩ.add_lt_dist (by omega) hx' hball
    have h2 : (Fintype.card ι * (r + 1) * M * L ^ j : ℝ) ≤ ((r * (M * L ^ (j + 1)) : ℕ) : ℝ) := by
      have : ((Fintype.card ι * (r + 1) : ℕ) : ℝ) ≤ ((r * L : ℕ) : ℝ) := by exact_mod_cast hr
      push_cast at this ⊢
      rw [pow_succ]
      have hML : (0 : ℝ) ≤ M * L ^ j := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hML]
    linarith [htri y]
  · -- across `∂Z`: the exit site is in `Ω_k ⊆ Ω_{j+2}`
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x y
    obtain ⟨d, hd, hd1, hd2⟩ := p.exists_boundary_dart (Z : Set (ι → ZMod (towerSize L N k)))
      (by simpa using hxZ) (by simpa using hyZ)
    have hu : d.snd ∈ Ω (j + 2) :=
      hΩ.antitone_le hj le_rfl (hexit _ (by simpa using hd1) _ (by simpa using hd2) d.adj)
    have hsupp := p.dart_snd_mem_support_of_mem_darts hd
    have hxu : (𝕋 (towerSize L N k)).dist x d.snd ≤ (𝕋 (towerSize L N k)).dist x y :=
      (dist_le _).trans ((p.length_takeUntil_le_length hsupp).trans hp.le)
    have hϱ0 : 0 ≤ ϱ * L ^ (j + 1) := by
      have : (0 : ℝ) ≤ ϱ * L := le_trans (by positivity) hϱ
      rw [pow_succ, mul_comm ((L : ℝ) ^ j), ← mul_assoc]
      exact mul_nonneg this (by positivity)
    have hball : ∀ w, (𝕋 (towerSize L N k)).dist w d.snd ≤ ⌊ϱ * L ^ (j + 1)⌋₊ →
        w ∈ Ω (j + 1) := fun w hw ↦ by
      by_contra hwΩ
      have := hΩ.separated (j + 1) (by omega) w hwΩ _ hu
      have := (Nat.cast_le (α := ℝ)).2 hw
      linarith [Nat.floor_le hϱ0]
    have h1 := hΩ.add_lt_dist (by omega) hx' hball
    have h2 : (Fintype.card ι * (r + 1) * M * L ^ j : ℝ) ≤ ⌊ϱ * L ^ (j + 1)⌋₊ := by
      have hle : (Fintype.card ι * (r + 1) * M * L ^ j : ℝ) ≤ ϱ * L ^ (j + 1) := by
        rw [pow_succ, mul_comm ((L : ℝ) ^ j), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hϱ (by positivity)
      have hnat : Fintype.card ι * (r + 1) * M * L ^ j ≤ ⌊ϱ * L ^ (j + 1)⌋₊ :=
        Nat.le_floor (by push_cast; exact hle)
      exact_mod_cast hnat
    have h3 : ((𝕋 (towerSize L N k)).dist x d.snd : ℝ) ≤ (𝕋 (towerSize L N k)).dist x y := by
      exact_mod_cast hxu
    linarith [htri d.snd]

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

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem intermediateDomains_zero : intermediateDomains L N k M h r 0 Ω Z = Ω := by
  funext j
  unfold intermediateDomains
  split_ifs with hj
  · exact preparedDomains_of_le hj
  · rfl

omit [LinearOrder ι] [NeZero L] [NeZero N] in
theorem intermediateDomains_subset (n j : ℕ) : intermediateDomains L N k M h r n Ω Z j ⊆ Ω j := by
  unfold intermediateDomains
  split_ifs
  · exact preparedDomains_subset j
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
  funext i
  simp only [retainedBonds, hs]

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

/-- **The intermediate domains are a domain sequence with separation `ϱ - d (r + 1) M`**
(CMP 122 (1989) 175, (1.14)–(1.16)), if moreover `d (r + 1) M ≤ ϱ` (then the old domain
`Ω_{h+n+1}` lies `r` layers deep in `Ω_{h+n}`). -/
theorem isDomainSequence_intermediateDomains (hΩ : IsDomainSequence L N k M ϱ Ω) (hdvd : M ∣ N)
    (hZ : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ k) = (y μ).val / (M * L ^ k)) → x ∈ Z → y ∈ Z)
    (hL : r + 1 ≤ r * L) (hϱ : Fintype.card ι * (r + 1) * M ≤ ϱ) (n : ℕ) :
    IsDomainSequence L N k M (ϱ - Fintype.card ι * (r + 1) * M)
      (intermediateDomains L N k M h r n Ω Z) where
  antitone j hj := by
    have hP := isDomainSequence_preparedDomains (h := h) hΩ hdvd hZ hL
    unfold intermediateDomains
    by_cases hj1 : j + 1 ≤ h + n
    · rw [ite_eq_left hj1, ite_eq_left (by omega : j ≤ h + n)]
      exact hP.antitone j hj
    rw [ite_eq_right hj1]
    by_cases hj0 : j ≤ h + n
    swap
    · rw [ite_eq_right hj0]
      exact hΩ.antitone j hj
    rw [ite_eq_left hj0]
    intro y hy
    by_cases hjh : j ≤ h
    · rw [preparedDomains_of_le hjh]
      exact hΩ.antitone j hj hy
    unfold preparedDomains
    rw [ite_eq_right hjh]
    by_cases hyZ : y ∈ Z
    swap
    · exact mem_union_left _ (mem_sdiff.2 ⟨hΩ.antitone j hj hy, hyZ⟩)
    refine mem_union_right _ (mem_inter.2 ⟨?_, hyZ⟩)
    by_contra hyD
    obtain ⟨x', hx', t, ht, hyt⟩ :=
      exists_notMem_of_notMem_cubeShrink (towerSize_eq_mul_cubeCount hdvd hj.le) hyD
    have hd := dist_le_of_add_eq ht hyt
    have hsep := hΩ.separated j hj x' hx' y hy
    rw [dist_comm] at hsep
    have hb : ((𝕋 (towerSize L N k)).dist y x' : ℝ) ≤ Fintype.card ι * (r + 1) * M * L ^ j := by
      have : (𝕋 (towerSize L N k)).dist y x' ≤ Fintype.card ι * (M * L ^ j * (r + 1)) :=
        hd.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      calc ((𝕋 (towerSize L N k)).dist y x' : ℝ)
          ≤ ((Fintype.card ι * (M * L ^ j * (r + 1)) : ℕ) : ℝ) := by exact_mod_cast this
        _ = Fintype.card ι * (r + 1) * M * L ^ j := by push_cast; ring
    have : (Fintype.card ι * (r + 1) * M * L ^ j : ℝ) ≤ ϱ * L ^ j :=
      mul_le_mul_of_nonneg_right hϱ (by positivity)
    linarith
  cubes j hj x y hxy hx := by
    have hP := isDomainSequence_preparedDomains (h := h) hΩ hdvd hZ hL
    unfold intermediateDomains at hx ⊢
    split_ifs at hx ⊢
    · exact hP.cubes j hj x y hxy hx
    · exact hΩ.cubes j hj x y hxy hx
  separated j hj x hx y hy :=
    hΩ.sub_lt_dist_of_near hj (intermediateDomains_subset n (j + 1)) (fun x hx ↦ by
      unfold intermediateDomains at hx
      split_ifs at hx
      · exact exists_notMem_of_notMem_preparedDomains hdvd hj.le hx
      · exact ⟨x, hx, by simp⟩) hx hy

end Intermediate

/-! ### The top transition -/

section Top

local notation "𝕋 " n => addCayley (Set.range fun μ : Fin 1 ↦ (Pi.single μ 1 : Fin 1 → ZMod n))

/-- **The separation `ϱ L^{k-1}` fails at the top transition** (CMP 122 (1989) 175, (1.12)): on
the circle `ℤ/32` (`L = 2`, `N = 8`, `k = 2`, `M = 1`, `ϱ = 1`, `h = 0`, `r = 1`), the domains
`Ω_0 = ℤ/32`, `Ω_1 = [2, 32)`, `Ω_2 = [4, 28)` and the region `Z = [28, 32) ∪ [0, 4)` satisfy every
hypothesis of `preparedDomains_separated` but `j + 2 ≤ k` (`d (r + 1) = r L`,
`d (r + 1) M = ϱ L`), and the sites `3 ∉ Ω″_1`, `4 ∈ Ω″_2` are adjacent. -/
theorem exists_not_separated_preparedDomains_top :
    ∃ (Ω : ℕ → Finset (Fin 1 → ZMod (towerSize 2 8 2)))
      (Z : Finset (Fin 1 → ZMod (towerSize 2 8 2))),
      IsDomainSequence 2 8 2 1 1 Ω ∧
      (∀ x y : Fin 1 → ZMod (towerSize 2 8 2),
        (∀ μ, (x μ).val / (1 * 2 ^ 2) = (y μ).val / (1 * 2 ^ 2)) → x ∈ Z → y ∈ Z) ∧
      (∀ z ∈ Z, ∀ w ∉ Z, (𝕋 (towerSize 2 8 2)).Adj z w → w ∈ Ω 2) ∧
      Fintype.card (Fin 1) * (1 + 1) ≤ 1 * 2 ∧
      (Fintype.card (Fin 1) * (1 + 1) * 1 : ℝ) ≤ 1 * 2 ∧
      ∃ x ∉ preparedDomains 2 8 2 1 0 1 Ω Z 1, ∃ y ∈ preparedDomains 2 8 2 1 0 1 Ω Z 2,
        ¬ (1 : ℝ) * (2 : ℕ) ^ 1 < (𝕋 (towerSize 2 8 2)).dist x y := by
  have h32 : ((towerSize 2 8 2 : ℕ) : ℤ) = 32 := rfl
  have hlt : ∀ a : ZMod (towerSize 2 8 2), a.val < 32 := fun a ↦ (ZMod.val_lt a).trans_eq rfl
  refine ⟨fun j ↦ univ.filter fun x ↦ (j = 1 → 2 ≤ (x 0).val) ∧
      (2 ≤ j → 4 ≤ (x 0).val ∧ (x 0).val < 28),
    univ.filter fun x ↦ (x 0).val < 4 ∨ 28 ≤ (x 0).val, ⟨?_, ?_, ?_⟩, ?_, ?_, by simp,
    by norm_num, fun _ ↦ 3, ?_, fun _ ↦ 4, ?_, ?_⟩
  · intro j hj x hx
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  · intro j hj x y hxy hx
    have h := hxy 0
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    interval_cases j <;> norm_num at h <;> omega
  · intro j hj x hx y hy
    simp only [mem_filter, mem_univ, true_and] at hx hy
    interval_cases j
    · simp at hx
    by_contra hle
    push Not at hle
    have hd : (𝕋 (towerSize 2 8 2)).dist x y ≤ 2 := by
      have : ((𝕋 (towerSize 2 8 2)).dist x y : ℝ) ≤ 2 := by simpa using hle
      exact_mod_cast this
    obtain ⟨t, ht, hxt⟩ := mem_cubeNbhd_of_dist_le hd
    have hy0 : y 0 = ((((x 0).val : ℤ) + t 0 : ℤ) : ZMod (towerSize 2 8 2)) := by
      rw [Set.mem_singleton_iff] at hxt
      rw [← hxt]
      push_cast
      simp
    have hv := ZMod.val_intCast (n := towerSize 2 8 2) (((x 0).val : ℤ) + t 0)
    rw [← hy0, h32] at hv
    have ht0 := abs_le.1 (ht 0)
    push_cast at ht0
    omega
  · intro x y hxy hx
    have h := hxy 0
    norm_num at h
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    omega
  · intro z _ w hw _
    simp only [mem_filter, mem_univ, true_and] at hw ⊢
    omega
  · intro hx
    unfold preparedDomains at hx
    rw [ite_eq_right (by norm_num)] at hx
    rcases mem_union.1 hx with hx | hx
    · exact (mem_sdiff.1 hx).2 (by simp only [mem_filter, mem_univ, true_and]; decide)
    · obtain ⟨-, hI⟩ := mem_cubeShrink.1 (mem_inter.1 hx).1
      obtain ⟨w, hw, hwq⟩ := hI (fun _ ↦ -1) fun _ ↦ by norm_num
      have hw2 : 2 ≤ (w 0).val := by simpa using hw
      have hq := congrFun hwq 0
      have hr : ((cubeIndex (1 * 2 ^ 1) (cubeCount (towerSize 2 8 2) 1 2 1)
          fun _ : Fin 1 ↦ (3 : ZMod (towerSize 2 8 2))) +
            fun _ ↦ ((-1 : ℤ) : ZMod (cubeCount (towerSize 2 8 2) 1 2 1)) :
              Fin 1 → ZMod (cubeCount (towerSize 2 8 2) 1 2 1)) 0 = 0 := by
        decide
      rw [hr] at hq
      have hv := congrArg ZMod.val hq
      rw [val_cubeIndex (by decide), ZMod.val_zero] at hv
      norm_num at hv
      omega
  · unfold preparedDomains
    rw [ite_eq_right (by norm_num)]
    exact mem_union_left _ (mem_sdiff.2 ⟨by simp only [mem_filter, mem_univ, true_and]; decide,
      by simp only [mem_filter, mem_univ, true_and]; decide⟩)
  · have hadj : (𝕋 (towerSize 2 8 2)).Adj (fun _ ↦ 3) (fun _ ↦ 4) := by
      refine (addCayley_adj' _ _ _).2 ⟨fun h ↦ absurd (congrFun h 0) (by decide),
        Pi.single 0 1, ⟨0, rfl⟩, Or.inl ?_⟩
      funext μ
      fin_cases μ
      decide
    rw [(dist_eq_one_iff_adj).2 hadj]
    norm_num

end Top

end LatticeGauge.LargeField
