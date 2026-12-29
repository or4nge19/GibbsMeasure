/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchCurl

/-!
# The flat line sums in the local gauge of a patch against the covariant line sums

The covariant model of the averages, weaker than T. Bałaban, CMP 99 (1985), 389 in the object (the
print's `Q_j(U)`, `Q'_j(U)` are those of the chain of averaging operations); the slice `hP` at `U`
is not yet proved. The local field of an admissible patch is the flat one of the one-form `g v`
read in a gauge `g` whose links on the cube of the patch are within `η` of `1`; its error is
bounded by the FLAT line sums of `g v` on the bonds of the levels `j` and `j - 1` near the patch
(`levelBondWeight_mul_norm_sq_le_lineBound`, `levelBondWeight_mul_patchFineLine_le`: the additivity
of the line sums from level `j - 1` to `j` is used flat, in the gauge `g`). This file compares each
such flat line sum with the covariant line sum `Q_i(U) v` of the same bond:

* `norm_blockTransport_mul_lineTransport_sub_one_le_of_box`: the transport `T_i(x) P_t(x)` of the
  line sums is within `(d + 1) L^i η` of `1` when its links lie in a box whose links are within
  `η` of `1`;
* `norm_blockLineSum_sub_levelLineSum_le`: at one gauge field, the flat line sum differs from the
  covariant one by at most `ε ∑ ‖v‖` along the lines, `ε` a bound of `‖T_i P_t - 1‖`;
* `levelBondWeight_mul_norm_blockLineSum_gaugeField_sq_le`: in the gauge `g`, with
  `Q_i(U^g)(g v) = g(y) Q_i(U) v` (`levelLineSum_gaugeLink`),
  `W_i ‖flat line sum of g v‖² ≤ 2 W_i ‖Q_i(U) v‖² + 2 ε² (L^i)⁻³ ∑_{lines} ‖v‖²`
  (Cauchy–Schwarz over the `L^{i(d + 1)}` terms).

No covariant additivity of the line sums between the levels and no transport defect between the
levels enters. Every constant depends on `d` only. The hypothesis on the background of the
consumers has the compiled non-flat instance
`exists_norm_plaquetteHolonomy_sub_one_le_div_layerScale_and_ne_one` (a central `U(1)` background).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L k : ℕ}
  {Ω : ℕ → Finset (ι → ZMod n)}

/-! ### The transports of the line sums in a box -/

/-- **The transport of the line sums is close to `1` in a box with links close to `1`**: if every
link of the box `b + [0, R)^d` (`R ≤ n`) is within `η` of `1`, and the block of side `L^i` of `x`
lies at offsets with `offset + 2 L^i ≤ R` from `b`, then for `t < L^i` the transport
`T_i(x) P_t(x)` of the line sums (`blockTransport`, `lineTransport`) is within `(d + 1) L^i η` of
`1`: its words have at most `d L^i` and `L^i` links, all in the box. -/
theorem norm_blockTransport_mul_lineTransport_sub_one_le_of_box {A : Type*} [CStarAlgebra A]
    {i : ℕ} (hL : 0 < L) {o : List ι} (ho : o.Nodup)
    {V : LatticeLink (ι → ZMod n) ι → unitary A} {η : ℝ} (hη : 0 ≤ η) {b : ι → ZMod n} {R : ℕ}
    (hRn : R ≤ n)
    (hV : ∀ (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b ν).val < R) → (z μ - b μ).val + 1 < R →
      ‖((V ⟨z, μ⟩ : unitary A) : A) - 1‖ ≤ η)
    {x : ι → ZMod n} (hx : ∀ ν, (blockCorner L i x ν - b ν).val + 2 * L ^ i ≤ R) (μ : ι)
    {t : ℕ} (ht : t < L ^ i) :
    ‖((blockTransport o L i V x * lineTransport V x μ t : unitary A) : A) - 1‖ ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ i * η := by
  set y := blockCorner L i x with hy
  set m : ι → ℕ := fun ν ↦ (x ν - y ν).val with hm
  have hmlt : ∀ ν, m ν < L ^ i := fun ν ↦ val_sub_blockCorner_lt hL i x ν
  have hcoord : ∀ (ν : ι) (s : ℕ), s < 2 * L ^ i →
      (y ν - b ν + (s : ZMod n)).val = (y ν - b ν).val + s := by
    intro ν s hs
    have hsn : s < n := by have := hx ν; omega
    have htn : (s : ZMod n).val = s := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt hsn]
    rw [ZMod.val_add_of_lt (by rw [htn]; have := hx ν; omega), htn]
  have hxm : ∀ ν, x ν = y ν + ((m ν : ℕ) : ZMod n) := fun ν ↦ by
    simp only [hm, ZMod.natCast_zmod_val]
    ring
  -- the block transport
  have hT : blockTransport o L i V x =
      pathHolonomy (Pi.single · 1) V y (axialWord o fun ν ↦ (m ν : ℤ)) := rfl
  have hB : ‖((blockTransport o L i V x : unitary A) : A) - 1‖ ≤
      Fintype.card ι * (L : ℝ) ^ i * η := by
    rw [hT]
    refine (norm_pathHolonomy_sub_one_le (η := η) fun l hl ↦ ?_).trans ?_
    · rcases l with ⟨z, ν⟩
      obtain ⟨q, hq, hqd, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord ho (p := 0)
        (fun κ ↦ by simp) (fun _ _ ↦ rfl) (by simpa using hl)
      dsimp only at hsite hqd
      have hq0 : ∀ κ, 0 ≤ q κ ∧ q κ ≤ m κ := fun κ ↦ by
        have := hq κ
        simpa [min_eq_left (Nat.cast_nonneg (m κ)), max_eq_right (Nat.cast_nonneg (m κ))]
          using this
      have hz : ∀ κ, z κ - b κ = y κ - b κ + (((q κ).toNat : ℕ) : ZMod n) := fun κ ↦ by
        have e1 : z κ = y κ + (q κ : ZMod n) := by
          rw [hsite]
          simp [Finset.sum_apply, Pi.single_apply]
        have e2 : (((q κ).toNat : ℕ) : ZMod n) = (q κ : ZMod n) := by
          have h := Int.toNat_of_nonneg (hq0 κ).1
          exact_mod_cast congrArg (fun t : ℤ ↦ (t : ZMod n)) h
        rw [e1, e2]
        ring
      have htle : ∀ κ, (q κ).toNat ≤ m κ := fun κ ↦ by
        have := (hq0 κ).2
        omega
      refine hV z ν (fun κ ↦ ?_) ?_
      · have h1 := htle κ
        have h2 := hmlt κ
        have h3 := hx κ
        rw [hz κ, hcoord κ _ (by omega)]
        omega
      · have hqd' : (q ν).toNat + 1 ≤ m ν := by
          have h1 : q ν + 1 ≤ max 0 (m ν : ℤ) := hqd
          rw [max_eq_right (Nat.cast_nonneg (m ν))] at h1
          have := (hq0 ν).1
          omega
        have h2 := hmlt ν
        have h3 := hx ν
        rw [hz ν, hcoord ν _ (by omega)]
        omega
    · have hlen : ((axialWord o fun ν ↦ (m ν : ℤ)).length : ℝ) ≤
          Fintype.card ι * (L : ℝ) ^ i := by
        have h1 : (axialWord o fun ν ↦ (m ν : ℤ)).length = (o.map m).sum := by
          rw [length_axialWord]
          simp
        have h2 : (o.map m).sum ≤ o.length * L ^ i := by
          have := List.sum_le_length_nsmul (o.map m) (L ^ i) fun a ha ↦ by
            obtain ⟨ν, -, rfl⟩ := List.mem_map.1 ha
            exact (hmlt ν).le
          simpa using this
        have h3 : o.length ≤ Fintype.card ι := ho.length_le_card
        rw [h1]
        calc (((o.map m).sum : ℕ) : ℝ) ≤ ((o.length * L ^ i : ℕ) : ℝ) := by exact_mod_cast h2
          _ ≤ ((Fintype.card ι * L ^ i : ℕ) : ℝ) := by
              exact_mod_cast Nat.mul_le_mul_right _ h3
          _ = _ := by push_cast; ring
      exact mul_le_mul_of_nonneg_right hlen hη
  -- the straight transport
  have hP : ‖((lineTransport V x μ t : unitary A) : A) - 1‖ ≤ (L : ℝ) ^ i * η := by
    have e : lineTransport V x μ t =
        pathHolonomy (Pi.single · 1) V x (List.replicate t (μ, true)) := rfl
    rw [e]
    refine (norm_pathHolonomy_sub_one_le (η := η) fun l hl ↦ ?_).trans ?_
    · obtain ⟨s, hs, rfl⟩ := mem_pathLinks_replicate_true.1 hl
      have hzκ : ∀ κ, (x + s • (Pi.single μ 1 : ι → ZMod n)) κ - b κ =
          y κ - b κ + ((m κ + if κ = μ then s else 0 : ℕ) : ZMod n) := fun κ ↦ by
        rw [Pi.add_apply, hxm κ, Pi.smul_apply, Pi.single_apply]
        split_ifs
        · simp only [nsmul_eq_mul, mul_one]
          push_cast
          ring
        · simp only [smul_zero]
          push_cast
          ring
      refine hV _ μ (fun κ ↦ ?_) ?_
      · have h2 := hmlt κ
        have h3 := hx κ
        have h4 : (m κ + if κ = μ then s else 0) < 2 * L ^ i := by
          split_ifs <;> omega
        rw [hzκ κ, hcoord κ _ h4]
        omega
      · have h2 := hmlt μ
        have h3 := hx μ
        have h4 : (m μ + if μ = μ then s else 0) < 2 * L ^ i := by
          rw [ite_eq_left rfl]
          omega
        rw [hzκ μ, hcoord μ _ h4, ite_eq_left rfl]
        omega
    · rw [List.length_replicate]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ht.le) hη
  have h2 := CStarRing.norm_coe_unitary_mul_mul_sub_one_le (blockTransport o L i V x)
    (lineTransport V x μ t) 1
  simp only [mul_one, OneMemClass.coe_one, sub_self, norm_zero, add_zero] at h2
  calc _ ≤ _ := h2
    _ ≤ Fintype.card ι * (L : ℝ) ^ i * η + (L : ℝ) ^ i * η := add_le_add hB hP
    _ = _ := by ring

/-! ### The line-counting twins for abstract bond terms -/

/-- **The descent terms of the near blocks of level `i + 1`, for every nonnegative bond term**
(the twin of the descent count in `sum_patch_ite_nearLine_le`, with the term of a bond an
arbitrary `G ≥ 0`): `∑_{corners c₀ of level i + 1} ∑_μ L^{-3} ∑_{s < L} ∑_{sub-blocks y'}
G(y' + s L^i e_μ, μ) ≤ ∑_{y, μ} G(y, μ)`. -/
theorem sum_corner_sum_inv_pow_three_sum_sum_subCorner_le (hL : 1 ≤ L) (i : ℕ)
    (G : (ι → ZMod n) → ι → ℝ) (hG : ∀ y μ, 0 ≤ G y μ) :
    ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
      ∑ μ, ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
        blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
          G (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ ≤ ∑ y, ∑ μ, G y μ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hc0 : (0 : ℝ) ≤ ((L : ℝ) ^ 3)⁻¹ := by positivity
  have key : ∀ μ, ∀ s ∈ range L,
      ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
          G (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ ≤ ∑ y, G y μ := fun μ s _ ↦
    (sum_sum_subCorner_le i (fun y ↦ G (y + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ)
      fun y ↦ hG _ _).trans
      (le_of_eq (sum_comp_add_right ((s * L ^ i) • (Pi.single μ 1 : ι → ZMod n))
        (fun y ↦ G y μ)))
  have h0 : 0 ≤ ∑ y, ∑ μ, G y μ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ hG _ _
  calc _ = ∑ μ, ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L, ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
          blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
          G (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ := sum_comm
    _ = ∑ μ, ((L : ℝ) ^ 3)⁻¹ * ∑ s ∈ range L,
        ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
          ∑ y' ∈ univ.filter (fun y' : ι → ZMod n ↦
            blockCorner L i y' = y' ∧ blockCorner L (i + 1) y' = c₀),
            G (y' + (s * L ^ i) • (Pi.single μ 1 : ι → ZMod n)) μ := by
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [← mul_sum, sum_comm]
    _ ≤ ∑ μ, ((L : ℝ) ^ 3)⁻¹ * ∑ _s ∈ range L, ∑ y, G y μ :=
        sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_left (sum_le_sum fun s hs ↦ key μ s hs) hc0
    _ = ((L : ℝ) ^ 3)⁻¹ * L * ∑ y, ∑ μ, G y μ := by
        simp only [sum_const, card_range, nsmul_eq_mul]
        rw [← mul_sum, ← mul_sum, sum_comm]
        ring
    _ ≤ ∑ y, ∑ μ, G y μ := by
        have h1 : ((L : ℝ) ^ 3)⁻¹ * L ≤ 1 := by
          rw [← div_eq_inv_mul, div_le_one (by positivity)]
          calc (L : ℝ) = (L : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (L : ℝ) ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
        nlinarith

/-- **The fine terms of the near blocks of level `i + 1`, for every nonnegative bond term** (the
twin of the count in `sum_patch_ite_patchFine_le`): `∑_{corners c₀ of level i + 1} ∑_μ
∑_{sub-blocks c'} G(c', μ) ≤ ∑_{y, μ} G(y, μ)`. -/
theorem sum_corner_sum_sum_subCorner_le (i : ℕ) (G : (ι → ZMod n) → ι → ℝ)
    (hG : ∀ y μ, 0 ≤ G y μ) :
    ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
      ∑ μ, ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
        blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), G c' μ ≤
      ∑ y, ∑ μ, G y μ := by
  calc _ = ∑ c₀ ∈ univ.filter (fun c₀ : ι → ZMod n ↦ blockCorner L (i + 1) c₀ = c₀),
        ∑ c' ∈ univ.filter (fun c' : ι → ZMod n ↦
          blockCorner L i c' = c' ∧ blockCorner L (i + 1) c' = c₀), ∑ μ, G c' μ :=
        sum_congr rfl fun _ _ ↦ sum_comm
    _ ≤ _ := sum_sum_subCorner_le i _ fun y ↦ sum_nonneg fun _ _ ↦ hG _ _

/-- **The lines of the bonds of a level sweep each site at most `L^i` times, through blocks of
layer at most `i`**: `∑_{bonds (y, μ) of level i} ∑_{x ∈ B_i(y)} ∑_{t < L^i} f(x + t e_μ) ≤
L^i ∑_{z, j(z) ≤ i} f(z)` (the end `x + t e_μ` lies in the block of `y` or of `y + L^i e_μ`, both of
layer at most `i`). -/
theorem sum_ite_isLevelBond_sum_sum_le {i : ℕ} (hL : 0 < L) (hLn : L ^ i ∣ n)
    (S : Finset (ι → ZMod n)) (μ : ι) (f : (ι → ZMod n) → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ y, (if IsLevelBond S L k Ω i y μ then
      ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
        f (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0) ≤
      (L : ℝ) ^ i * ∑ z, (if layer k Ω z ≤ i then f z else 0) := by
  classical
  have hlay : ∀ x, IsLevelBond S L k Ω i (blockCorner L i x) μ → ∀ t ∈ range (L ^ i),
      layer k Ω (x + t • (Pi.single μ 1 : ι → ZMod n)) ≤ i := by
    intro x hb t ht
    rcases blockCorner_add_nsmul_single hL hLn x μ (le_of_lt (mem_range.1 ht)) with h | h
    · exact hb.2.1 _ h
    · exact hb.2.2.1 _ h
  calc ∑ y, (if IsLevelBond S L k Ω i y μ then
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
          f (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0)
      = ∑ y, ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y),
          (if IsLevelBond S L k Ω i (blockCorner L i x) μ then ∑ t ∈ range (L ^ i),
            f (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0) := by
        refine sum_congr rfl fun y _ ↦ ?_
        split_ifs with hy
        · refine sum_congr rfl fun x hx ↦ ?_
          rw [(mem_filter.1 hx).2, ite_eq_left hy]
        · symm
          refine sum_eq_zero fun x hx ↦ ?_
          rw [(mem_filter.1 hx).2, ite_eq_right hy]
    _ = ∑ x, (if IsLevelBond S L k Ω i (blockCorner L i x) μ then ∑ t ∈ range (L ^ i),
          f (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0) :=
        sum_fiberwise univ (blockCorner L i) (fun x ↦
          if IsLevelBond S L k Ω i (blockCorner L i x) μ then ∑ t ∈ range (L ^ i),
            f (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0)
    _ ≤ ∑ x, ∑ t ∈ range (L ^ i),
          (if layer k Ω (x + t • (Pi.single μ 1 : ι → ZMod n)) ≤ i then
            f (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0) := by
        refine sum_le_sum fun x _ ↦ ?_
        split_ifs with hb
        · exact sum_le_sum fun t ht ↦ by rw [ite_eq_left (hlay x hb t ht)]
        · exact sum_nonneg fun t _ ↦ by
            split_ifs
            · exact hf _
            · exact le_rfl
    _ = ∑ t ∈ range (L ^ i), ∑ z, (if layer k Ω z ≤ i then f z else 0) := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ ↦ ?_
        exact Equiv.sum_comp (Equiv.addRight (t • (Pi.single μ 1 : ι → ZMod n)))
          (fun z ↦ if layer k Ω z ≤ i then f z else 0)
    _ = _ := by
        rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_pow]

/-- **A geometric sum over the levels above a layer**: for `L ≥ 2`,
`∑_{i ≤ j ≤ k} (L^j)^{-2} ≤ 2 (L^i)^{-2}`. -/
theorem sum_range_ite_inv_pow_two_le {L : ℕ} (hL : 2 ≤ L) (i k : ℕ) :
    ∑ j ∈ range (k + 1), (if i ≤ j then (((L : ℝ) ^ j) ^ 2)⁻¹ else 0) ≤
      2 * (((L : ℝ) ^ i) ^ 2)⁻¹ := by
  set r : ℝ := ((L : ℝ) ^ 2)⁻¹ with hr
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL4 : (4 : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 4⁻¹ := inv_anti₀ (by norm_num) hL4
  have hpow : ∀ j, (((L : ℝ) ^ j) ^ 2)⁻¹ = r ^ j := fun j ↦ by
    rw [hr, inv_pow, pow_right_comm]
  simp only [hpow]
  rw [← sum_filter]
  have hfil : (range (k + 1)).filter (fun j ↦ i ≤ j) = Ico i (k + 1) := by
    ext j
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hfil]
  refine (geom_sum_Ico_le_of_lt_one hr0 (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have := pow_nonneg hr0 i
  nlinarith [mul_nonneg this (show (0 : ℝ) ≤ 1 - 2 * r by linarith)]

/-- **The transport defects of the line sums of all the bonds of the levels, summed**: for
`L ≥ 2` and `f ≥ 0`, `∑_{i ≤ k} ∑_{bonds (y, μ) of level i} (L^i)^{-3} ∑_{x ∈ B_i(y)}
∑_{t < L^i} f_μ(x + t e_μ) ≤ 2 ∑_{μ, z} ℓ(z)^{-2} f_μ(z)`. -/
theorem sum_sum_sum_ite_isLevelBond_inv_pow_three_le (hgeom : IsMultiscaleGeometry L k Ω)
    (hL2 : 2 ≤ L) (S : Finset (ι → ZMod n)) (f : ι → (ι → ZMod n) → ℝ)
    (hf : ∀ μ z, 0 ≤ f μ z) :
    ∑ i ∈ range (k + 1), ∑ y, ∑ μ, (if IsLevelBond S L k Ω i y μ then
      (((L : ℝ) ^ i) ^ 3)⁻¹ * ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y),
        ∑ t ∈ range (L ^ i), f μ (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0) ≤
      2 * ∑ μ, ∑ z, (layerScale L k Ω z ^ 2)⁻¹ * f μ z := by
  have hL : 0 < L := by omega
  have hP : ∀ i, (0 : ℝ) < (L : ℝ) ^ i := fun i ↦ pow_pos (by exact_mod_cast hL) i
  have hinv : ∀ i, (((L : ℝ) ^ i) ^ 3)⁻¹ * (L : ℝ) ^ i = (((L : ℝ) ^ i) ^ 2)⁻¹ := fun i ↦ by
    rw [pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (hP i).ne', mul_one]
  calc _ = ∑ i ∈ range (k + 1), ∑ μ, (((L : ℝ) ^ i) ^ 3)⁻¹ *
        ∑ y, (if IsLevelBond S L k Ω i y μ then
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            f μ (x + t • (Pi.single μ 1 : ι → ZMod n)) else 0) := by
        refine sum_congr rfl fun i _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> simp
    _ ≤ ∑ i ∈ range (k + 1), ∑ μ, (((L : ℝ) ^ i) ^ 3)⁻¹ *
        ((L : ℝ) ^ i * ∑ z, (if layer k Ω z ≤ i then f μ z else 0)) := by
        refine sum_le_sum fun i hi ↦ sum_le_sum fun μ _ ↦ mul_le_mul_of_nonneg_left ?_
          (by positivity)
        have hik : i ≤ k := Nat.le_of_lt_succ (mem_range.1 hi)
        exact sum_ite_isLevelBond_sum_sum_le hL ((pow_dvd_pow L hik).trans hgeom.pow_dvd) S μ
          (f μ) (hf μ)
    _ = ∑ i ∈ range (k + 1), ∑ μ, ∑ z,
        (if layer k Ω z ≤ i then (((L : ℝ) ^ i) ^ 2)⁻¹ else 0) * f μ z := by
        refine sum_congr rfl fun i _ ↦ sum_congr rfl fun μ _ ↦ ?_
        rw [← mul_assoc, hinv, mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        split_ifs <;> simp
    _ = ∑ μ, ∑ z, (∑ i ∈ range (k + 1),
        (if layer k Ω z ≤ i then (((L : ℝ) ^ i) ^ 2)⁻¹ else 0)) * f μ z := by
        rw [sum_comm]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [sum_comm]
        refine sum_congr rfl fun z _ ↦ ?_
        rw [sum_mul]
    _ ≤ ∑ μ, ∑ z, (2 * (((L : ℝ) ^ layer k Ω z) ^ 2)⁻¹) * f μ z :=
        sum_le_sum fun μ _ ↦ sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_right
          (sum_range_ite_inv_pow_two_le hL2 (layer k Ω z) k) (hf μ z)
    _ = _ := by
        rw [mul_sum]
        refine sum_congr rfl fun μ _ ↦ ?_
        rw [mul_sum]
        refine sum_congr rfl fun z _ ↦ ?_
        simp only [layerScale]
        ring

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-! ### The flat and the covariant line sums of a bond -/

/-- **The flat line sum of a bond against the covariant one** at one gauge field: if the
transports `T_i(x) P_t(x)` of the block of `y` are within `ε` of `1`, then
`‖∑_{B_i(y)} ∑_{t < L^i} v(x + t e_μ) - Q_i(V) v (y, μ)‖ ≤ ε ∑_{B_i(y)} ∑_{t < L^i} ‖v(x + t e_μ)‖`.
-/
theorem norm_blockLineSum_sub_levelLineSum_le {o : List ι} {i : ℕ}
    {V : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {ε : ℝ}
    (A : ((ι → ZMod n) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι)
    (hε : ∀ x, blockCorner L i x = y → ∀ t < L ^ i,
      ‖((blockTransport o L i V x * lineTransport V x μ t : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ε) :
    ‖blockLineSum L i (fun μ x ↦ euclideanField A (x, μ)) μ y - levelLineSum o L i V A y μ‖ ≤
      ε * ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
        ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ := by
  simp only [blockLineSum, levelLineSum]
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x hx ↦ ?_)
  rw [← sum_sub_distrib, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun t ht ↦ ?_)
  set T : 𝔼 →L[ℂ] 𝔼 := ((blockTransport o L i V x * lineTransport V x μ t :
    unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) with hTdef
  set a := euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ) with ha
  have e : a - T a = -((T - 1) a) := by simp
  rw [e, norm_neg]
  exact ((T - 1).le_opNorm a).trans (mul_le_mul_of_nonneg_right
    (hε x (mem_filter.1 hx).2 t (mem_range.1 ht)) (norm_nonneg _))

/-- **The flat line sum of a bond in a local gauge against the covariant one**: if the transports
`T_i(x) P_t(x)` of the block of the corner `y` at `U^g` are within `ε` of `1`, then
`W_i ‖∑_{B_i(y)} ∑_{t < L^i} (g v)(x + t e_μ)‖² ≤ 2 W_i ‖Q_i(U) v (y, μ)‖² +
2 ε² (L^i)⁻³ ∑_{B_i(y)} ∑_{t < L^i} ‖v(x + t e_μ)‖²`, `W_i = (L^i)^{-d-4}` (the weight of a bond
of level `i` at `a = 1`): `Q_i(U^g)(g v) = g(y) Q_i(U) v` (`levelLineSum_gaugeLink`) and
Cauchy–Schwarz over the `L^{i(d + 1)}` terms. -/
theorem levelBondWeight_mul_norm_blockLineSum_gaugeField_sq_le {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {i : ℕ} (hL : 0 < L) (hLn : L ^ i ∣ n)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)} {ε : ℝ} (A : ((ι → ZMod n) × ι) × κ → ℂ)
    {y : ι → ZMod n} (hy : blockCorner L i y = y) (μ : ι)
    (hε : ∀ x, blockCorner L i x = y → ∀ t < L ^ i,
      ‖((blockTransport o L i (gaugeLink g U) x * lineTransport (gaugeLink g U) x μ t :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ ε) :
    levelBondWeight (Fintype.card ι) L i 1 * ‖blockLineSum L i (fun μ x ↦
        ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x, μ))) μ y‖ ^ 2 ≤
      2 * (levelBondWeight (Fintype.card ι) L i 1 * ‖levelLineSum o L i U A y μ‖ ^ 2) +
        2 * ε ^ 2 * (((L : ℝ) ^ i) ^ 3)⁻¹ *
          ∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
            ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 := by
  set A' := gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) A with hA'
  have hform : (fun μ x ↦ ((g x : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (euclideanField A (x, μ))) =
      fun μ x ↦ euclideanField A' (x, μ) := by
    funext μ x
    rw [hA', euclideanField_gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1)]
  have hnorm : ∀ z, ‖euclideanField A' (z, μ)‖ = ‖euclideanField A (z, μ)‖ := fun z ↦ by
    rw [hA', euclideanField_gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1), Unitary.norm_map]
  have hQ : ‖levelLineSum o L i (gaugeLink g U) A' y μ‖ = ‖levelLineSum o L i U A y μ‖ := by
    rw [hA', levelLineSum_gaugeLink ho ho', Unitary.norm_map]
  have h1 := norm_blockLineSum_sub_levelLineSum_le (o := o) A' y μ hε
  simp only [hnorm] at h1
  rw [hform]
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = ∑ x ∈ univ.filter (fun x : ι → ZMod n ↦ blockCorner L i x = y),
      ∑ t ∈ range (L ^ i), ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ :=
    ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = ∑ x ∈ univ.filter (fun x : ι → ZMod n ↦ blockCorner L i x = y),
      ∑ t ∈ range (L ^ i), ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖ ^ 2 :=
    ⟨_, rfl⟩
  rw [← hX]
  have h1' : ‖blockLineSum L i (fun μ x ↦ euclideanField A' (x, μ)) μ y -
      levelLineSum o L i (gaugeLink g U) A' y μ‖ ≤ ε * S := by
    rw [hS]
    exact h1
  have hFQ : ‖blockLineSum L i (fun μ x ↦ euclideanField A' (x, μ)) μ y‖ ≤
      ‖levelLineSum o L i U A y μ‖ + ε * S := by
    have := norm_le_insert' (blockLineSum L i (fun μ x ↦ euclideanField A' (x, μ)) μ y)
      (levelLineSum o L i (gaugeLink g U) A' y μ)
    rw [hQ] at this
    linarith
  have hsq : ‖blockLineSum L i (fun μ x ↦ euclideanField A' (x, μ)) μ y‖ ^ 2 ≤
      2 * ‖levelLineSum o L i U A y μ‖ ^ 2 + 2 * ε ^ 2 * S ^ 2 := by
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hFQ 2
    nlinarith [sq_nonneg (‖levelLineSum o L i U A y μ‖ - ε * S)]
  have hcard : (#(univ.filter (fun x : ι → ZMod n ↦ blockCorner L i x = y)) : ℝ) =
      ((L : ℝ) ^ i) ^ Fintype.card ι := by
    have h := card_filter_blockCorner_eq (L := L) (j := i) hL hLn y
    rw [hy] at h
    exact_mod_cast h
  have hCS : S ^ 2 ≤ ((L : ℝ) ^ i) ^ Fintype.card ι * ((L : ℝ) ^ i * X) := by
    rw [hS, hX]
    refine (sq_sum_le_card_mul_sum_sq (s := univ.filter (fun x : ι → ZMod n ↦
      blockCorner L i x = y)) (f := fun x ↦ ∑ t ∈ range (L ^ i),
        ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖)).trans ?_
    rw [hcard]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun x _ ↦ ?_
    have := sq_sum_le_card_mul_sum_sq (s := range (L ^ i)) (f := fun t ↦
      ‖euclideanField A (x + t • (Pi.single μ 1 : ι → ZMod n), μ)‖)
    rw [card_range] at this
    push_cast at this
    exact this
  have hP0 : ((L : ℝ) ^ i) ≠ 0 := (pow_pos (by exact_mod_cast hL) i).ne'
  have hW : levelBondWeight (Fintype.card ι) L i 1 * (((L : ℝ) ^ i) ^ Fintype.card ι *
      (L : ℝ) ^ i) = (((L : ℝ) ^ i) ^ 3)⁻¹ := by
    simp only [levelBondWeight]
    field_simp
    ring
  have hW0 : 0 ≤ levelBondWeight (Fintype.card ι) L i 1 := by
    unfold levelBondWeight; positivity
  calc levelBondWeight (Fintype.card ι) L i 1 *
        ‖blockLineSum L i (fun μ x ↦ euclideanField A' (x, μ)) μ y‖ ^ 2
      ≤ levelBondWeight (Fintype.card ι) L i 1 *
          (2 * ‖levelLineSum o L i U A y μ‖ ^ 2 + 2 * ε ^ 2 * S ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hW0
    _ ≤ levelBondWeight (Fintype.card ι) L i 1 * (2 * ‖levelLineSum o L i U A y μ‖ ^ 2 +
          2 * ε ^ 2 * (((L : ℝ) ^ i) ^ Fintype.card ι * ((L : ℝ) ^ i * X))) := by
        gcongr
    _ = _ := by
        rw [← hW]
        ring

end LatticeGauge.Multiscale
