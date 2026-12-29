/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineAverage
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry

/-!
# The squares of a coarse plaquette and the curvature kernel

YM3/YM3_main.tex @5d883a6, subsec:averaging-single-step (L5990–6066), on the torus `(ℤ/LN)^ι`
blocked to `(ℤ/N)^ι` (the source's `d = 3`), for a coarse plaquette `p' = p_{μν}(y₁)` and the
sites `x = c(y₁) + m` of the block `B(y₁)` (`c(y₁)` its centre, `m ∈ blockOffsets L`):

* `squarePlaquette L p' x i j`: the fine plaquette `p_{μν}(x + i e_μ + j e_ν)`, `0 ≤ i, j < L`, of
  the square `S_x(p')` (L6000–6003);
* `squareKernel L p' p`: the kernel `𝖶(p', p) = L^{-d} #{x ∈ B(y₁) : p ∈ S_x(p')}` of (I-10-95);
* Lemma I-10-96 (L6013–6066): `sum_squareKernel_mul`
  (`(𝖶f)(p') = L^{-d} ∑_{x ∈ B(y₁)} ∑_{p ∈ S_x(p')} f(p)`, the `L²` plaquettes of a square being
  distinct, `squarePlaquette_injOn`), the row sum `sum_squareKernel` (`∑_p 𝖶(p', p) = L²`) and
  `sum_squareKernel_mul_le` (`𝖶f ≤ L² sup f` for `f ≥ 0`, (I-10-98)); the corners of every
  plaquette of `S_x(p')` lie in the union `𝖸` of the four blocks of the corners of `p'`
  (`corners_squarePlaquette_subset`);
* **the square identity** (L6206–6222) for fields with values in any additive commutative group:
  `a(∂S_x) = ∑_{p ∈ S_x} a(∂p)` (`sum_curl_squarePlaquette`), `a(∂p)` the lattice curl, and the
  signed combination of the linear terms around `p'` (L6183–6213): the contour terms cancel at
  every corner and the straight sums leave `L^{-d} ∑_{x ∈ B(y₁)} a(∂S_x)`
  (`sum_linearTerms_plaquette_eq_sum_curl`).

The column sum `∑_{p'} 𝖶(p', p) = L^{-1}` and its consequence
`∑_{p'} (𝖶f)(p')² ≤ L ∑_p f(p)²` (L6047–6065) are not proved here (lgt Divergences row
YM3-HIST-GEOMETRY); the one-step estimate (I-10-99) uses the row sum only.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (L : ℕ) {N : ℕ}

/-- **The plaquette `p_{μν}(x + i e_μ + j e_ν)` of the square `S_x(p')`** (YM3 L6000–6003), in the
two directions `μ < ν` of the coarse plaquette `p'`. -/
def squarePlaquette (p' : LatticePlaquette (ι → ZMod N) ι) (x : ι → ZMod (L * N)) (i j : ℕ) :
    LatticePlaquette (ι → ZMod (L * N)) ι :=
  ⟨x + i • Pi.single p'.dir1 1 + j • Pi.single p'.dir2 1, p'.dir1, p'.dir2, p'.dir1_lt_dir2⟩

/-- **The square `S_x(p')`** (YM3 L6000–6003): its `L²` plaquettes `p_{μν}(x + i e_μ + j e_ν)`,
`0 ≤ i, j < L`. -/
def squarePlaquettes (p' : LatticePlaquette (ι → ZMod N) ι) (x : ι → ZMod (L * N)) :
    Finset (LatticePlaquette (ι → ZMod (L * N)) ι) :=
  (range L ×ˢ range L).image fun ij ↦ squarePlaquette L p' x ij.1 ij.2

/-- **The kernel `𝖶(p', p)`** (YM3 (I-10-95), L5999–6011): `L^{-d}` times the number of sites `x`
of the block `B(y₁)` of the base corner `y₁` of `p'` with `p ∈ S_x(p')`, the sites
`x = c(y₁) + m` counted by their offsets `m ∈ blockOffsets L` from the centre `c(y₁)`. -/
noncomputable def squareKernel (p' : LatticePlaquette (ι → ZMod N) ι)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) : ℝ :=
  ((L : ℝ) ^ Fintype.card ι)⁻¹ * #{m ∈ (blockOffsets L : Finset (ι → ℤ)) |
    p ∈ squarePlaquettes L p' (torusBlockCenter L N p'.site +
      ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)))}

theorem squareKernel_nonneg (p' : LatticePlaquette (ι → ZMod N) ι)
    (p : LatticePlaquette (ι → ZMod (L * N)) ι) : 0 ≤ squareKernel L p' p := by
  unfold squareKernel
  positivity

omit [Fintype ι] in
/-- **The `L²` plaquettes of a square are distinct** (YM3 L6036–6038): the fine torus has at
least `L` sites in each direction. -/
theorem squarePlaquette_injOn [NeZero N] (p' : LatticePlaquette (ι → ZMod N) ι)
    (x : ι → ZMod (L * N)) :
    Set.InjOn (fun ij : ℕ × ℕ ↦ squarePlaquette L p' x ij.1 ij.2)
      ((range L ×ˢ range L : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  rintro ⟨i, j⟩ hij ⟨i', j'⟩ hij' h
  simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hij hij'
  have hs := congrArg LatticePlaquette.site h
  simp only [squarePlaquette] at hs
  have hne : p'.dir2 ≠ p'.dir1 := p'.dir1_lt_dir2.ne'
  have h1 := congrFun hs p'.dir1
  have h2 := congrFun hs p'.dir2
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne,
    Pi.single_eq_of_ne hne.symm, smul_zero, add_zero, add_right_inj] at h1 h2
  simp only [nsmul_eq_mul, mul_one] at h1 h2
  have hLN : L ≤ L * N := Nat.le_mul_of_pos_right L (NeZero.pos N)
  have hcast {k k' : ℕ} (hk : k < L) (hk' : k' < L) (h : (k : ZMod (L * N)) = k') : k = k' := by
    have := (ZMod.natCast_eq_natCast_iff' k k' (L * N)).1 h
    rwa [Nat.mod_eq_of_lt (hk.trans_le hLN), Nat.mod_eq_of_lt (hk'.trans_le hLN)] at this
  exact Prod.ext (hcast hij.1 hij'.1 h1) (hcast hij.2 hij'.2 h2)

/-- **Lemma I-10-96, the kernel as a sum over the squares** (YM3 L6018–6019, L6043–6045):
`(𝖶f)(p') = L^{-d} ∑_{x ∈ B(y₁)} ∑_{p ∈ S_x(p')} f(p)`. -/
theorem sum_squareKernel_mul [NeZero L] [NeZero N] (p' : LatticePlaquette (ι → ZMod N) ι)
    (f : LatticePlaquette (ι → ZMod (L * N)) ι → ℝ) :
    ∑ p, squareKernel L p' p * f p = ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ i ∈ range L, ∑ j ∈ range L,
        f (squarePlaquette L p' (torusBlockCenter L N p'.site +
          ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) := by
  set x : (ι → ℤ) → ι → ZMod (L * N) := fun m ↦
    torusBlockCenter L N p'.site + ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) with hx
  simp only [squareKernel, mul_assoc, ← mul_sum]
  congr 1
  have hcount (p : LatticePlaquette (ι → ZMod (L * N)) ι) :
      (#{m ∈ (blockOffsets L : Finset (ι → ℤ)) | p ∈ squarePlaquettes L p' (x m)} : ℝ) * f p =
        ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
          if p ∈ squarePlaquettes L p' (x m) then f p else 0 := by
    rw [card_filter, Nat.cast_sum, sum_mul]
    exact sum_congr rfl fun m _ ↦ by split_ifs <;> simp
  rw [sum_congr rfl fun p _ ↦ hcount p, sum_comm]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_ite_mem, univ_inter, squarePlaquettes, sum_image (squarePlaquette_injOn L p' (x m)),
    sum_product]

/-- **The row sum of the kernel** (YM3 Lemma I-10-96, L6021, L6045): `∑_p 𝖶(p', p) = L²`. -/
theorem sum_squareKernel [NeZero L] [NeZero N] (p' : LatticePlaquette (ι → ZMod N) ι) :
    ∑ p, squareKernel L p' p = (L : ℝ) ^ 2 := by
  have h := sum_squareKernel_mul L p' fun _ ↦ 1
  simp only [mul_one, sum_const, card_range, card_blockOffsets, nsmul_eq_mul, Nat.cast_pow] at h
  rw [h]
  have hL : ((L : ℝ) ^ Fintype.card ι) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne L))
  field_simp

/-- **`𝖶f ≤ L² sup f`** (YM3 Lemma I-10-96, L6026–6027, and (I-10-98)): if `f ≤ ϖ` on the
plaquettes of the squares of `p'`, then `(𝖶f)(p') ≤ L² ϖ`. -/
theorem sum_squareKernel_mul_le [NeZero L] [NeZero N] (p' : LatticePlaquette (ι → ZMod N) ι)
    {f : LatticePlaquette (ι → ZMod (L * N)) ι → ℝ} {ϖ : ℝ}
    (hf : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ i < L, ∀ j < L,
      f (squarePlaquette L p' (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) ≤ ϖ) :
    ∑ p, squareKernel L p' p * f p ≤ (L : ℝ) ^ 2 * ϖ := by
  rw [sum_squareKernel_mul]
  have hL : (0 : ℝ) < (L : ℝ) ^ Fintype.card ι := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  have hle : ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ i ∈ range L, ∑ j ∈ range L,
      f (squarePlaquette L p' (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) ≤
      ∑ _m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ _i ∈ range L, ∑ _j ∈ range L, ϖ :=
    sum_le_sum fun m hm ↦ sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
      hf m hm i (mem_range.1 hi) j (mem_range.1 hj)
  simp only [sum_const, card_range, card_blockOffsets, nsmul_eq_mul, Nat.cast_pow] at hle
  calc ((L : ℝ) ^ Fintype.card ι)⁻¹ * _ ≤ ((L : ℝ) ^ Fintype.card ι)⁻¹ *
        ((L : ℝ) ^ Fintype.card ι * ((L : ℝ) * ((L : ℝ) * ϖ))) :=
      mul_le_mul_of_nonneg_left hle (inv_nonneg.2 hL.le)
    _ = (L : ℝ) ^ 2 * ϖ := by
      field_simp

/-- **The kernel reads only the plaquettes of the squares**: two functions equal on the plaquettes
of the squares `S_x(p')` have the same `𝖶`-average at `p'`. -/
theorem sum_squareKernel_mul_congr [NeZero L] [NeZero N] (p' : LatticePlaquette (ι → ZMod N) ι)
    {f g : LatticePlaquette (ι → ZMod (L * N)) ι → ℝ}
    (h : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∀ i < L, ∀ j < L,
      f (squarePlaquette L p' (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) =
      g (squarePlaquette L p' (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j)) :
    ∑ p, squareKernel L p' p * f p = ∑ p, squareKernel L p' p * g p := by
  rw [sum_squareKernel_mul, sum_squareKernel_mul]
  exact congrArg (((L : ℝ) ^ Fintype.card ι)⁻¹ * ·) (sum_congr rfl fun m hm ↦
    sum_congr rfl fun i hi ↦ sum_congr rfl fun j hj ↦ h m hm i (mem_range.1 hi) j (mem_range.1 hj))

/-! ### The corners of the squares -/

omit [Fintype ι] [LinearOrder ι] in
/-- Moving the block by `k` steps along `μ` moves its centre by `k L` steps. -/
theorem torusBlockCenter_add_nsmul_single [DecidableEq ι] [NeZero L] [NeZero N]
    (z : ι → ZMod N) (μ : ι) (k : ℕ) :
    torusBlockCenter L N (z + k • Pi.single μ 1) =
      torusBlockCenter L N z + (k * L) • (Pi.single μ 1 : ι → ZMod (L * N)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [succ_nsmul, ← add_assoc, torusBlockCenter_add_single, ih, add_assoc, ← add_nsmul,
      Nat.succ_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- A coordinate of an offset moved by at most `L` steps lies in the block or in the next one. -/
theorem exists_le_one_blockOffset_sub {a : ℤ} (h₀ : -((L / 2 : ℕ) : ℤ) ≤ a)
    (h₁ : a < 2 * L - (L / 2 : ℕ)) :
    ∃ ε : ℕ, ε ≤ 1 ∧ -((L / 2 : ℕ) : ℤ) ≤ a - ε * L ∧ a - ε * L < L - (L / 2 : ℕ) := by
  by_cases h : a < L - (L / 2 : ℕ)
  · exact ⟨0, zero_le_one, by simpa using h₀, by simpa using h⟩
  · exact ⟨1, le_rfl, by push_cast; omega, by push_cast; omega⟩

/-- **The sites of the squares lie in the four blocks of the corners of `p'`** (YM3 Lemma I-10-96,
L6014–6015, L6039–6043): `c(y₁) + m + i e_μ + j e_ν`, `m ∈ blockOffsets L`, `0 ≤ i, j ≤ L`, lies
in the block of a corner of `p'`. -/
theorem torusBlockIndex_add_nsmul_mem_corners [NeZero L] [NeZero N]
    (p' : LatticePlaquette (ι → ZMod N) ι) {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset _))
    {i j : ℕ} (hi : i ≤ L) (hj : j ≤ L) :
    torusBlockIndex L N (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) + i • Pi.single p'.dir1 1 +
          j • Pi.single p'.dir2 1) ∈ p'.corners (Pi.single · 1) := by
  set μ := p'.dir1
  set ν := p'.dir2
  have hμν : μ ≠ ν := p'.dir1_lt_dir2.ne
  have hm' := mem_blockOffsets.1 hm
  obtain ⟨εμ, hεμ, hμ₀, hμ₁⟩ := exists_le_one_blockOffset_sub L (a := m μ + i)
    (by linarith [(hm' μ).1]) (by have := (hm' μ).2; push_cast; omega)
  obtain ⟨εν, hεν, hν₀, hν₁⟩ := exists_le_one_blockOffset_sub L (a := m ν + j)
    (by linarith [(hm' ν).1]) (by have := (hm' ν).2; push_cast; omega)
  set m' : ι → ℤ := fun κ ↦ m κ + (if κ = μ then (i : ℤ) - εμ * L else 0) +
    (if κ = ν then (j : ℤ) - εν * L else 0) with hm'def
  have hm'mem : m' ∈ (blockOffsets L : Finset (ι → ℤ)) := by
    refine mem_blockOffsets.2 fun κ ↦ ?_
    by_cases hκμ : κ = μ
    · subst hκμ
      simp only [hm'def, ite_true, ite_eq_right_iff.2 fun h ↦ absurd h hμν]
      constructor <;> linarith
    · by_cases hκν : κ = ν
      · subst hκν
        simp only [hm'def, ite_true, ite_eq_right_iff.2 fun h ↦ absurd h hκμ]
        constructor <;> linarith
      · simp only [hm'def, ite_eq_right_iff.2 fun h ↦ absurd h hκμ,
          ite_eq_right_iff.2 fun h ↦ absurd h hκν, add_zero]
        exact hm' κ
  have hsite : torusBlockCenter L N p'.site + ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) +
      i • Pi.single μ 1 + j • Pi.single ν 1 =
      torusBlockCenter L N (p'.site + εμ • Pi.single μ 1 + εν • Pi.single ν 1) +
        ∑ κ, m' κ • (Pi.single κ 1 : ι → ZMod (L * N)) := by
    rw [torusBlockCenter_add_nsmul_single, torusBlockCenter_add_nsmul_single,
      sum_zsmul_single_one, sum_zsmul_single_one]
    funext κ
    by_cases hκμ : κ = μ
    · subst hκμ
      simp [hm'def, hμν]
      ring
    · by_cases hκν : κ = ν
      · subst hκν
        simp [hm'def, hκμ]
        ring
      · simp [hm'def, hκμ, hκν]
  rw [hsite, torusBlockIndex_torusBlockCenter_add_sum _ hm'mem, corners_eq]
  interval_cases εμ <;> interval_cases εν <;> simp [μ, ν, add_assoc]

/-- **The corners of the plaquettes of a square lie in `𝖸`** (YM3 Lemma I-10-96, L6014–6015):
every corner of a plaquette of `S_x(p')`, `x ∈ B(y₁)`, lies in the union of the four blocks of
the corners of `p'`. -/
theorem corners_squarePlaquette_subset [NeZero L] [NeZero N]
    (p' : LatticePlaquette (ι → ZMod N) ι) {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset _))
    {i j : ℕ} (hi : i < L) (hj : j < L) :
    (squarePlaquette L p' (torusBlockCenter L N p'.site +
        ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j).corners (Pi.single · 1) ⊆
      {x | torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)} := by
  intro z hz
  change torusBlockIndex L N z ∈ p'.corners (Pi.single · 1)
  rw [corners_eq] at hz
  simp only [squarePlaquette, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  have h := fun (i' j' : ℕ) (hi' : i' ≤ L) (hj' : j' ≤ L) ↦
    torusBlockIndex_add_nsmul_mem_corners L p' hm hi' hj'
  rcases hz with rfl | rfl | rfl | rfl
  · exact h i j hi.le hj.le
  · convert h (i + 1) j hi hj.le using 2
    simp only [succ_nsmul]
    abel
  · convert h i (j + 1) hi.le hj using 2
    simp only [succ_nsmul]
    abel
  · convert h (i + 1) (j + 1) hi hj using 2
    simp only [succ_nsmul]
    abel

/-! ### The square identity -/

omit [Fintype ι] in
/-- **The square identity** (YM3 L6206–6222): the sum of the curls `a(∂p)` over the plaquettes of
the square `S_x(p')` is the oriented sum of `a` around its boundary,
`a([x, x⁽²⁾]) + a([x⁽²⁾, x⁽³⁾]) - a([x⁽⁴⁾, x⁽³⁾]) - a([x, x⁽⁴⁾])`, the four sides being the
straight paths of `L` steps; `a` takes values in any additive commutative group (YM3: the
complexified Lie algebra). -/
theorem sum_curl_squarePlaquette {M : Type*} [AddCommGroup M]
    (p' : LatticePlaquette (ι → ZMod N) ι) (x : ι → ZMod (L * N))
    (a : LatticeLink (ι → ZMod (L * N)) ι → M) :
    ∑ i ∈ range L, ∑ j ∈ range L, curl (Pi.single · 1) a (squarePlaquette L p' x i j) =
      Abelian.pathSum (Pi.single · 1) a x (List.replicate L (p'.dir1, true)) +
        Abelian.pathSum (Pi.single · 1) a (x + L • Pi.single p'.dir1 1)
          (List.replicate L (p'.dir2, true)) -
        Abelian.pathSum (Pi.single · 1) a (x + L • Pi.single p'.dir2 1)
          (List.replicate L (p'.dir1, true)) -
        Abelian.pathSum (Pi.single · 1) a x (List.replicate L (p'.dir2, true)) := by
  have h := Abelian.sum_range_sum_range_curl (fun z ↦ a ⟨z, p'.dir1⟩) (fun z ↦ a ⟨z, p'.dir2⟩)
    x (Pi.single p'.dir1 1) (Pi.single p'.dir2 1) L L
  simp only [curl_apply, squarePlaquette]
  rw [h]
  simp only [Abelian.pathSum_replicate, sum_sub_distrib]
  have e₁ (s : ℕ) : x + s • (Pi.single p'.dir1 1 : ι → ZMod (L * N)) +
      L • Pi.single p'.dir2 1 = x + L • Pi.single p'.dir2 1 + s • Pi.single p'.dir1 1 :=
    add_right_comm _ _ _
  simp only [e₁]
  abel

/-- **The linear terms around a coarse plaquette** (YM3 L6183–6213): for any contour terms
`ā(z, m)` (the source's contour averages), the signed combination
`𝐐(c⁽¹⁾) + 𝐐(c⁽²⁾) - 𝐐(c⁽³⁾) - 𝐐(c⁽⁴⁾)` of the four coarse links of `p'` of the sums
`𝐐(c) = ∑_{x ∈ B(c₋)} [ā(c(c₋), m) + a([x, x']) - ā(c(c₋) + L e_μ, m)]` (the linear term (I-10-100)
without its factor `L^{-d}`) is `∑_{x ∈ B(y₁)} a(∂S_x) = ∑_{x ∈ B(y₁)} ∑_{p ∈ S_x} a(∂p)`: at
every corner the same contour term occurs once with each sign. -/
theorem sum_linearTerms_plaquette_eq_sum_curl [NeZero L] [NeZero N] {M : Type*} [AddCommGroup M]
    (p' : LatticePlaquette (ι → ZMod N) ι) (a : LatticeLink (ι → ZMod (L * N)) ι → M)
    (abar : (ι → ZMod (L * N)) → (ι → ℤ) → M) :
    let Q : LatticeLink (ι → ZMod N) ι → M := fun c ↦ ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      (abar (torusBlockCenter L N c.site) m +
        Abelian.pathSum (Pi.single · 1) a (torusBlockCenter L N c.site +
          ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) -
        abar (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m)
    Q ⟨p'.site, p'.dir1⟩ + Q ⟨p'.site + Pi.single p'.dir1 1, p'.dir2⟩ -
        Q ⟨p'.site + Pi.single p'.dir2 1, p'.dir1⟩ - Q ⟨p'.site, p'.dir2⟩ =
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), ∑ i ∈ range L, ∑ j ∈ range L,
        curl (Pi.single · 1) a (squarePlaquette L p' (torusBlockCenter L N p'.site +
          ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N))) i j) := by
  intro Q
  simp only [Q, torusBlockCenter_add_single, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_curl_squarePlaquette]
  have e₁ : torusBlockCenter L N p'.site + L • (Pi.single p'.dir2 1 : ι → ZMod (L * N)) +
      L • Pi.single p'.dir1 1 = torusBlockCenter L N p'.site + L • Pi.single p'.dir1 1 +
        L • Pi.single p'.dir2 1 := add_right_comm _ _ _
  have e₂ (y : ι → ZMod (L * N)) : y + L • (Pi.single p'.dir1 1 : ι → ZMod (L * N)) +
      ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) =
      y + ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) + L • Pi.single p'.dir1 1 :=
    add_right_comm _ _ _
  have e₃ (y : ι → ZMod (L * N)) : y + L • (Pi.single p'.dir2 1 : ι → ZMod (L * N)) +
      ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) =
      y + ∑ κ, m κ • (Pi.single κ 1 : ι → ZMod (L * N)) + L • Pi.single p'.dir2 1 :=
    add_right_comm _ _ _
  rw [e₁, e₂, e₃]
  abel

end LatticeGauge.LargeField
