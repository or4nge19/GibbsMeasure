/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalCubeTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.DomainCubePartition

/-!
# The cube of an observation in CMP 102b §F

T. Bałaban, CMP 102 (1985) 277, §F, F.md:3–9. For a site of layer `j` a top layer
`q ∈ {j, j + 1}` and a centre are chosen so that the stencil lies in `□_q` and `□̃` meets only
the layers `q - 1` and `q` (a cube close to `Ω_{j+1}` is taken at the next layer,
`IsDomainSequence.cube_or_next_index`).

* `IsDomainSequence.exists_cubeTowerOuterBox_select`: the choice of `q` and of the centre;
* `IsDomainSequence.exists_localCubeTower`: the local cube tower, with big blocks of side `1`, and
  its torus-rooted form; witness `exists_localCubeTower_univ`.
-/

@[expose] public section

open Finset

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

theorem torusSupDist_le_of_mem_torusBox {n : ℕ} [NeZero n] {c y : ι → ZMod n} {r : ℕ}
    (hy : y ∈ torusBox (c - fun _ ↦ (r : ZMod n)) (2 * r)) : ZMod.torusSupDist y c ≤ r :=
  ZMod.torusSupDist_le_iff.2 fun μ ↦ (circleDist_sub_le_of_mem_torusBox hy μ).1

/-- **A box of side `s` with `|ι| s ≤ ϱ L^j` and a site in `Ω_{j+1}` lies in `Ω_j`.** -/
theorem IsDomainSequence.mem_of_mem_torusBox (hΩ : IsDomainSequence L N k M ϱ Ω) {j : ℕ}
    (hjk : j < k) {a z x : ι → ZMod (towerSize L N k)} {s : ℕ} (hz : z ∈ torusBox a s)
    (hz' : z ∈ Ω (j + 1)) (hs : (Fintype.card ι * s : ℝ) ≤ ϱ * L ^ j)
    (hx : x ∈ torusBox a s) : x ∈ Ω j := by
  by_contra hxj
  have h1 := hΩ.separated j hjk x hxj z hz'
  have h2 : ((SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N k))).dist x z : ℝ) ≤
      Fintype.card ι * s := by
    exact_mod_cast dist_le_of_mem_torusBox hx hz
  linarith

omit [NeZero L] in
theorem pow_succ_add_le_add_mul_pow_succ {P A s : ℕ} (hL : 2 ≤ L) (hP : s + 3 ≤ P) (j : ℕ) :
    L ^ (j + 1) + (s + L ^ j + (P + 2 * A) * L ^ j) ≤ (P + A) * L ^ (j + 1) := by
  have hX : 1 ≤ L ^ j := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  generalize L ^ j = X at hX ⊢
  have hX' : (1 : ℤ) ≤ X := by exact_mod_cast hX
  have e1 : (0 : ℤ) ≤ ((P : ℤ) + A - 1) * X * ((L : ℤ) - 2) :=
    mul_nonneg (mul_nonneg (by omega) (Nat.cast_nonneg X)) (by omega)
  have e2 : (0 : ℤ) ≤ ((P : ℤ) - s - 3) * X := mul_nonneg (by omega) (Nat.cast_nonneg X)
  have e3 : (s : ℤ) ≤ s * X := le_mul_of_one_le_right (Nat.cast_nonneg s) hX'
  zify
  nlinarith [e1, e2, e3]

omit [LinearOrder ι] [NeZero L] in
theorem card_mul_two_mul_cubeTowerOuterRadius_zero_le {P A : ℕ}
    (hϱ : 2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L ≤ ϱ) (j : ℕ) :
    (Fintype.card ι : ℝ) * ((2 * cubeTowerOuterRadius L P A (j + 1) 0 : ℕ) : ℝ) ≤
      ϱ * L ^ j := by
  rw [cubeTowerOuterRadius_zero]
  push_cast
  have h := mul_le_mul_of_nonneg_right hϱ (pow_nonneg (Nat.cast_nonneg L : (0 : ℝ) ≤ L) j)
  calc (Fintype.card ι : ℝ) * (2 * ((P : ℝ) * (L : ℝ) ^ (j + 1) + 2 * A * (L : ℝ) ^ (j + 1))) =
        2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L * (L : ℝ) ^ j := by ring
    _ ≤ ϱ * (L : ℝ) ^ j := h

/-- **The cube of an observation** (CMP 102b §F, F.md:3–9, with the cube of the next index of
`IsDomainSequence.cube_or_next_index`): for `x ∈ Ω_j` outside `Ω_{j+1}` (if `j + 1 ≤ k`), `L ≥ 2`,
a stencil of sup radius `s` with `s + 3 ≤ P` and `2 |ι| (P + 2A) L ≤ ϱ`, there are a top layer
`q ∈ {j, j + 1}`, `q ≤ k`, and a centre on the grid of side `L^q` such that the stencil lies in
the cube `□_q` and the larger cube `□̃` lies in `Ω_{q-1}` (if `q ≥ 1`) and misses `Ω_{q+1}`
(if `q + 1 ≤ k`). -/
theorem IsDomainSequence.exists_cubeTowerOuterBox_select (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 2 ≤ L) {A P s j : ℕ} (hP : s + 3 ≤ P)
    (hϱ : 2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L ≤ ϱ) (hjk : j ≤ k)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω j) (hx' : j + 1 ≤ k → x ∉ Ω (j + 1)) :
    ∃ (q : ℕ) (c : ι → ZMod (towerSize L N k)), (q = j ∨ q = j + 1) ∧ q ≤ k ∧
      (∀ μ, L ^ q ∣ (c μ).val) ∧
      (∀ y, ZMod.torusSupDist y x ≤ s → y ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q q)) ∧
      (1 ≤ q → torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q 0) ⊆ Ω (q - 1)) ∧
      (q + 1 ≤ k → ∀ z ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q 0), z ∉ Ω (q + 1)) := by
  have hL1 : 0 < L := by omega
  have hϱ0 : 0 ≤ ϱ := le_trans (by positivity) hϱ
  have hX (i : ℕ) : 1 ≤ L ^ i := Nat.one_le_pow _ _ hL1
  have hr0 (i : ℕ) : cubeTowerOuterRadius L P A i 0 = (P + 2 * A) * L ^ i := by
    rw [cubeTowerOuterRadius_zero]
    ring
  obtain ⟨c, hc, hcx⟩ := exists_aligned_torusBox_of_margin x (pow_pos hL1 j)
  by_cases hcase : j + 1 ≤ k → ∀ z ∈ torusBox
      (c - fun _ ↦ (cubeTowerOuterRadius L P A j 0 : ZMod (towerSize L N k)))
      (2 * cubeTowerOuterRadius L P A j 0), z ∉ Ω (j + 1)
  · refine ⟨j, c, Or.inl rfl, hjk, hc, fun y hy ↦ hcx _ s ?_ y hy, fun hj ↦ ?_, hcase⟩
    · have h1 := mul_pow_le_cubeTowerOuterRadius_self L P A j
      have h2 : s * 1 ≤ s * L ^ j := Nat.mul_le_mul_left s (hX j)
      have h3 : (s + 1) * L ^ j ≤ (P + A) * L ^ j := Nat.mul_le_mul_right _ (by omega)
      have h4 : (s + 1) * L ^ j = s * L ^ j + L ^ j := by ring
      omega
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hxb : x ∈ torusBox
          (c - fun _ ↦ (cubeTowerOuterRadius L P A (i + 1) 0 : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A (i + 1) 0) := by
        refine hcx _ 0 ?_ x (ZMod.torusSupDist_self x).le
        have h5 : L ^ (i + 1) ≤ (P + 2 * A) * L ^ (i + 1) := by
          calc L ^ (i + 1) = 1 * L ^ (i + 1) := (one_mul _).symm
            _ ≤ (P + 2 * A) * L ^ (i + 1) := Nat.mul_le_mul_right _ (by omega)
        rw [hr0]
        omega
      rw [Nat.add_sub_cancel]
      exact fun z hz ↦ hΩ.mem_of_mem_torusBox (by omega) hxb hx
        (card_mul_two_mul_cubeTowerOuterRadius_zero_le hϱ i) hz
  · simp only [not_imp, not_forall, not_not] at hcase
    obtain ⟨hjk1, y₁, hy₁, hy₁Ω⟩ := hcase
    obtain ⟨c', hc', hcy⟩ := exists_aligned_torusBox_of_margin y₁ (pow_pos hL1 (j + 1))
    have hxc : ZMod.torusSupDist x c ≤ L ^ j :=
      torusSupDist_le_of_mem_torusBox (hcx (L ^ j) 0 (by omega) x (ZMod.torusSupDist_self x).le)
    have hyc : ZMod.torusSupDist y₁ c ≤ cubeTowerOuterRadius L P A j 0 :=
      torusSupDist_le_of_mem_torusBox hy₁
    have hxy : ZMod.torusSupDist x y₁ ≤ L ^ j + cubeTowerOuterRadius L P A j 0 :=
      (ZMod.torusSupDist_triangle x c y₁).trans
        (add_le_add hxc ((ZMod.torusSupDist_comm c y₁).trans_le hyc))
    have hmar := pow_succ_add_le_add_mul_pow_succ (A := A) hL hP j
    have hmar0 := pow_succ_add_le_add_mul_pow_succ (P := P) (A := A) (s := 0) hL (by omega) j
    have hrq := mul_pow_le_cubeTowerOuterRadius_self L P A (j + 1)
    have hPA : (P + A) * L ^ (j + 1) ≤ (P + 2 * A) * L ^ (j + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hrj := hr0 j
    have hrj1 := hr0 (j + 1)
    have hxb : x ∈ torusBox
        (c' - fun _ ↦ (cubeTowerOuterRadius L P A (j + 1) 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A (j + 1) 0) :=
      hcy _ (L ^ j + cubeTowerOuterRadius L P A j 0) (by omega) x hxy
    have hyb : y₁ ∈ torusBox
        (c' - fun _ ↦ (cubeTowerOuterRadius L P A (j + 1) 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A (j + 1) 0) :=
      hcy _ 0 (by omega) y₁ (ZMod.torusSupDist_self y₁).le
    refine ⟨j + 1, c', Or.inr rfl, hjk1, hc', fun y hy ↦ hcy _
      (s + (L ^ j + cubeTowerOuterRadius L P A j 0)) (by omega) y
      ((ZMod.torusSupDist_triangle y x y₁).trans (add_le_add hy hxy)), fun _ ↦ ?_,
      fun hk2 z hz ↦ ?_⟩
    · rw [Nat.add_sub_cancel]
      exact fun z hz ↦ hΩ.mem_of_mem_torusBox (by omega) hyb hy₁Ω
        (card_mul_two_mul_cubeTowerOuterRadius_zero_le hϱ j) hz
    · have hLr : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
      have hs := (card_mul_two_mul_cubeTowerOuterRadius_zero_le hϱ j).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLr (by omega : j ≤ j + 1)) hϱ0)
      exact hΩ.notMem_of_mem_torusBox (by omega) hxb (hx' hjk1) hs hz

/-- Select the cube with its centre within one top block of the observation. On promotion
align again at `x`. The promoted box still contains the site that forced the promotion. -/
theorem IsDomainSequence.exists_cubeTowerOuterBox_select_and_torusSupDist_le
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hL : 2 ≤ L) {A P s j : ℕ} (hP : s + 3 ≤ P)
    (hϱ : 2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L ≤ ϱ) (hjk : j ≤ k)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω j) (hx' : j + 1 ≤ k → x ∉ Ω (j + 1)) :
    ∃ (q : ℕ) (c : ι → ZMod (towerSize L N k)), (q = j ∨ q = j + 1) ∧ q ≤ k ∧
      (∀ μ, L ^ q ∣ (c μ).val) ∧ ZMod.torusSupDist x c ≤ L ^ q ∧
      (∀ y, ZMod.torusSupDist y x ≤ s → y ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q q)) ∧
      (Ω q).Nonempty ∧
      (∀ R d, L ^ q + d ≤ R → ∀ y, ZMod.torusSupDist y x ≤ d →
        y ∈ torusBox (c - fun _ ↦ (R : ZMod (towerSize L N k))) (2 * R)) ∧
      (1 ≤ q → torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q 0) ⊆ Ω (q - 1)) ∧
      (q + 1 ≤ k → ∀ z ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q 0), z ∉ Ω (q + 1)) := by
  choose c hc hbox using fun i : ℕ ↦
    exists_aligned_torusBox_of_margin x (pow_pos (NeZero.pos L) i)
  let B (i : ℕ) := torusBox
    (c i - fun _ ↦ (cubeTowerOuterRadius L P A i 0 : ZMod (towerSize L N k)))
    (2 * cubeTowerOuterRadius L P A i 0)
  have hxc (i : ℕ) : ZMod.torusSupDist x (c i) ≤ L ^ i :=
    torusSupDist_le_of_mem_torusBox
      (hbox i _ 0 (by omega) x (ZMod.torusSupDist_self x).le)
  have hst (i : ℕ) : L ^ i + s ≤ cubeTowerOuterRadius L P A i i := by
    refine le_trans ?_ (mul_pow_le_cubeTowerOuterRadius_self L P A i)
    have h := Nat.mul_le_mul_right (L ^ i) (show 1 + s ≤ P + A by omega)
    rw [add_mul, one_mul] at h
    exact le_trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right s (pow_pos (NeZero.pos L) i)) _) h
  have hxB (i : ℕ) : x ∈ B i :=
    hbox i _ s ((hst i).trans (cubeTowerOuterRadius_le_of_le hL P A i (Nat.zero_le i)))
      x (by simp)
  have hsub {i : ℕ} (hi : i ≤ k) (hm : ∃ z ∈ B i, z ∈ Ω i) :
      1 ≤ i → B i ⊆ Ω (i - 1) := by
    intro hi₁
    obtain ⟨t, rfl⟩ : ∃ t, i = t + 1 := ⟨i - 1, by omega⟩
    obtain ⟨z, hz, hzΩ⟩ := hm
    rw [Nat.add_sub_cancel]
    exact fun y hy ↦ hΩ.mem_of_mem_torusBox (by omega) hz hzΩ
      (card_mul_two_mul_cubeTowerOuterRadius_zero_le hϱ t) hy
  by_cases hm : j + 1 ≤ k → ∀ z ∈ B j, z ∉ Ω (j + 1)
  · exact ⟨j, c j, Or.inl rfl, hjk, hc j, hxc j, hbox j _ s (hst j),
      ⟨x, hx⟩, hbox j, hsub hjk ⟨x, hxB j, hx⟩, hm⟩
  simp only [not_imp, not_forall, not_not] at hm
  obtain ⟨hj, z, hz, hzΩ⟩ := hm
  have hzx : ZMod.torusSupDist z x ≤ L ^ j + cubeTowerOuterRadius L P A j 0 := by
    rw [ZMod.torusSupDist_comm]
    exact (ZMod.torusSupDist_triangle x (c j) z).trans (add_le_add (hxc j)
      ((ZMod.torusSupDist_comm _ _).trans_le (torusSupDist_le_of_mem_torusBox hz)))
  have hz' : z ∈ B (j + 1) := by
    refine hbox (j + 1) _ _ ?_ z hzx
    have hr := pow_succ_add_le_add_mul_pow_succ (A := A) hL hP j
    rw [cubeTowerOuterRadius_zero, cubeTowerOuterRadius_zero]
    rw [add_mul, add_mul] at hr
    rw [mul_assoc 2 A (L ^ (j + 1))]
    omega
  refine ⟨j + 1, c (j + 1), Or.inr rfl, hj, hc _, hxc _, hbox _ _ s (hst _),
    ⟨z, hzΩ⟩, hbox _, hsub hj ⟨z, hz', hzΩ⟩, fun hk y hy ↦ ?_⟩
  have hϱ₀ : 0 ≤ ϱ := le_trans (by positivity) hϱ
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hs := (card_mul_two_mul_cubeTowerOuterRadius_zero_le hϱ j).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL₁ (Nat.le_succ j)) hϱ₀)
  exact hΩ.notMem_of_mem_torusBox (by omega) (hxB (j + 1)) (hx' hj) hs hy

/-- **The local cube tower of an observation** (CMP 102b §F, (144), (148), (150), with big blocks
of side `1`): under the hypotheses of `IsDomainSequence.exists_cubeTowerOuterBox_select` and the
margin `2 r̃ ≤ L^k N` at the layer `j + 1`, there are `q ∈ {j, j + 1}`, `q ≤ k` and a centre `c`
such that `C_n = Ω_n ∩ □′_n` and its torus-rooted form `Ĉ` (`Ĉ_0` the torus) are domain
sequences with separation `min ϱ A`; the sites within sup distance `s` of `x` lie in `□_q` and
have the same layer for `C`, `Ĉ` and `Ω`; `C_n = □′_n` below `q`, `C_n = ∅` above `q`; and `□̃`
lies in `Ω_{q-1}` (if `q ≥ 1`) and misses `Ω_{q+1}` (if `q + 1 ≤ k`). -/
theorem IsDomainSequence.exists_localCubeTower [Nonempty ι] (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 2 ≤ L) {A P s j : ℕ} (hP : s + 3 ≤ P)
    (hϱ : 2 * (Fintype.card ι : ℝ) * (P + 2 * A) * L ≤ ϱ) (hjk : j ≤ k)
    (hT : 2 * cubeTowerOuterRadius L P A (j + 1) 0 ≤ towerSize L N k)
    {x : ι → ZMod (towerSize L N k)} (hx : x ∈ Ω j) (hx' : j + 1 ≤ k → x ∉ Ω (j + 1)) :
    ∃ (q : ℕ) (c : ι → ZMod (towerSize L N k)), (q = j ∨ q = j + 1) ∧ q ≤ k ∧
      IsDomainSequence L N k 1 (min ϱ (A : ℝ)) (fun n ↦ Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n)) ∧
      IsDomainSequence L N k 1 (min ϱ (A : ℝ)) (fun n ↦ if n = 0 then univ else Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n)) ∧
      (∀ y, ZMod.torusSupDist y x ≤ s → y ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q q : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q q) ∧
        Multiscale.layer k (fun n ↦ Ω n ∩ torusBox
          (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
            (2 * cubeTowerOuterRadius L P A q n)) y = Multiscale.layer k Ω y ∧
        Multiscale.layer k (fun n ↦ if n = 0 then univ else Ω n ∩ torusBox
          (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
            (2 * cubeTowerOuterRadius L P A q n)) y = Multiscale.layer k Ω y) ∧
      (∀ n < q, Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n) = torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n)) ∧
      (∀ n, q < n → Ω n ∩ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q n : ZMod (towerSize L N k)))
          (2 * cubeTowerOuterRadius L P A q n) = ∅) ∧
      (1 ≤ q → torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q 0) ⊆ Ω (q - 1)) ∧
      (q + 1 ≤ k → ∀ z ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius L P A q 0 : ZMod (towerSize L N k)))
        (2 * cubeTowerOuterRadius L P A q 0), z ∉ Ω (q + 1)) := by
  obtain ⟨q, c, hq, hqk, hc, hst, hsub, hmiss⟩ :=
    hΩ.exists_cubeTowerOuterBox_select hL hP hϱ hjk hx hx'
  have h0 : 2 * cubeTowerOuterRadius L P A q 0 ≤ towerSize L N k := by
    have hle : cubeTowerOuterRadius L P A q 0 ≤ cubeTowerOuterRadius L P A (j + 1) 0 := by
      rw [cubeTowerOuterRadius_zero, cubeTowerOuterRadius_zero]
      have hp : L ^ q ≤ L ^ (j + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have h1 := Nat.mul_le_mul_left P hp
      have h2 := Nat.mul_le_mul_left (2 * A) hp
      omega
    omega
  have hc1 : ∀ ν, 1 * L ^ q ∣ (c ν).val := fun ν ↦ by
    rw [one_mul]
    exact hc ν
  have hD := (hΩ.of_dvd (one_dvd M)).inter_cubeTowerOuterBox hL (one_dvd N) (one_dvd A)
    (one_dvd P) hc1 h0
  refine ⟨q, c, hq, hqk, hD, hD.ite_zero_univ, fun y hy ↦ ?_, fun n hn ↦ ?_,
    fun n hn ↦ inter_cubeTowerOuterBox_eq_empty c hn, hsub, hmiss⟩
  · have hyq := hst y hy
    have hy' : q + 1 ≤ k → y ∉ Ω (q + 1) := fun hk ↦ hmiss hk y
      (torusBox_sub_subset (cubeTowerOuterRadius_le_of_le hL P A q (Nat.zero_le q)) h0 c hyq)
    exact ⟨hyq, layer_inter_cubeTowerOuterBox_eq hΩ hL h0 hyq hy'⟩
  · exact inter_cubeTowerOuterBox_eq_of_subset hΩ hL hqk h0 (hsub (by omega)) hn

/-- **Joint witness of `IsDomainSequence.exists_localCubeTower`**: all its premises hold together
on the whole-torus tower (every domain the torus, a domain sequence at every separation) at
`L = 2`, `N = 28`, every depth `k`, `j = k`, `P = 5`, `A = 1`, `s = 2`, `ϱ = 28 |ι|`, at every
site; the selected layer is `k` and the sites within sup distance `2` lie in `□_k`.
Exercises: (i) PREMISE SATISFIABILITY only. -/
theorem exists_localCubeTower_univ [Nonempty ι] (k : ℕ) (x : ι → ZMod (towerSize 2 28 k)) :
    ∃ (q : ℕ) (c : ι → ZMod (towerSize 2 28 k)), q = k ∧
      ∀ y, ZMod.torusSupDist y x ≤ 2 → y ∈ torusBox
        (c - fun _ ↦ (cubeTowerOuterRadius 2 5 1 q q : ZMod (towerSize 2 28 k)))
          (2 * cubeTowerOuterRadius 2 5 1 q q) := by
  have hΩ : IsDomainSequence 2 28 k 1 (28 * Fintype.card ι : ℝ)
      (fun _ ↦ (univ : Finset (ι → ZMod (towerSize 2 28 k)))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hT : 2 * cubeTowerOuterRadius 2 5 1 (k + 1) 0 ≤ towerSize 2 28 k := by
    rw [cubeTowerOuterRadius_zero, towerSize_eq, pow_succ]
    omega
  obtain ⟨q, c, hq, hqk, -, -, hst, -⟩ := hΩ.exists_localCubeTower (A := 1) (P := 5) (s := 2)
    le_rfl (by norm_num) (le_of_eq (by push_cast; ring)) le_rfl hT (mem_univ x)
    (fun h ↦ absurd h (by omega))
  exact ⟨q, c, by omega, fun y hy ↦ (hst y hy).1⟩

end LatticeGauge
