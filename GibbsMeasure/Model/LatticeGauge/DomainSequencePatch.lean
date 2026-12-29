/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.TorusBoxPoincare
public import GibbsMeasure.Model.LatticeGauge.CochainBridge.Distance
public import GibbsMeasure.Mathlib.Topology.Algebra.InfiniteSum.Ring
public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist

/-!
# Domain sequences at a patch, and four printed sentences of CMP 99b §C

T. Bałaban, *Propagators for lattice gauge theories in a background field*, CMP 99 (1985), 389,
Sect. C, pp. 408–412: the localised propagators of the generalized random walk expansions. Three
printed sentences are false and are negated here, and the printed inference (3.96) has a scalar
countermodel; each sits beside the corrected statement at the strength the argument supplies
where it is proved (research notes rs54 §8, rs57 §2, rs62 §2).

**(3.96).** With `Q′G′²Q′*C₀ = I − R` ((3.95)) and `‖R‖ < 1` the source prints
`(Q′G′Q′*)⁻¹ = C₀(I − R)⁻¹`; the square of `G′` is lost: the inference has the scalar
countermodel `Q′ = 1`, `G′ = 2`, `C₀ = 1/4`, `R = 0`
(`not_forall_inv_mul_mul_star_eq_of_mul_sq_mul_star_mul_eq_one_sub`; the source propagator and
averaging operators are not instantiated). The corrected `(Q′G′²Q′*)⁻¹ = C₀(I − R)⁻¹ = ∑ₙ C₀Rⁿ`
holds in every Dedekind-finite ring (a finite square space) where the powers of `R` are summable
(`Summable.ringInverse_eq_mul_tsum_pow`, `Summable.ringInverse_one_sub`,
`Summable.hasSum_mul_pow_ringInverse`).

**The exponential after (3.96).** The printed `e^{−x} ≥ 3! x^{−3}` (`x = δ₀M/4`, p. 411) is false at
every `x > 0` (`not_factorial_three_mul_inv_pow_le_exp_neg`); the proof needs, and has, the reverse
`e^{−x} < 3! x^{−3}` (`exp_neg_lt_factorial_three_mul_inv_pow`), so that
`e^{−δ₀M/4} ≤ 384 (δ₀M)^{−3} ≤ (8δ₀⁻¹M⁻¹)³` and the printed factor `8δ₀⁻¹M⁻¹` survives
(`exp_neg_div_four_le`).

**The patch dichotomy (p. 408).** For a cube `□ ∈ 𝒟_j` (centre on the grid of big blocks of side
`ML^j`, a union of `2^d` big blocks, one of them in `B^j(Λ_j)`) the source asserts that
`□̃³` (same centre, side `8ML^j`) lies in `B^j(Λ_j)` or meets `B^{j+1}(Λ_{j+1})`. A cube on the
lower boundary of `Ω_j` does neither (`not_forall_torusBox_subset_or_inter_nonempty`, rs57 §2.1,
at the carrier's domain sequences `IsDomainSequence`, sets `levelSites` and boxes `torusBox`).
The corrected statement (rs57 §2.3): a set of graph diameter at most `ϱL^j` containing a site of
layer `j + 1` meets at most two consecutive layers, `{j, j+1}` or `{j+1, j+2}`
(`IsDomainSequence.layer_mem_of_dist_le`, `IsDomainSequence.layer_mem_of_mem_torusBox`).

**The inserted cube (p. 412).** When `□̃` of a root `□ ∈ 𝒟_j` meets a cube of `𝒟_{j+1}`, the source
inserts `□₀ = □̃₁²` around a cube `□₁ ∈ 𝒟_{j+1}` closest to the centre of `□` (`ℓ¹` set distance,
CMP 96 p. 223) and asserts that the inserted cutoff `h'_{□₀}` equals one on `□̃` (before (3.97)).
With `d = 4` and `L = 2` (permitted, CMP 98 p. 17) no function supported in `□₀` does, for any
closest parent (`not_forall_exists_support_subset_eq_one_on_torusBox`, rs62 §2, at the two-block
domains `isDomainSequence_parentCounterexample`). Corrected (rs62 (3.13)–(3.14)): for `L = 2`,
`d ≤ 4` and root radius `m = ML^j ≥ 5` every closest parent has `|c − p|∞ ≤ 5m`, so
`c + [−r, r)^d ⊆ p + [−(r + 5m), r + 5m)^d ⊆ □₀` for `r ≤ m`
(`torusSupDist_le_and_torusBox_subset_of_closest`, from the torus estimate
`torusSupDist_le_of_forall_torusNatDist_le`; its hypotheses are met,
`not_forall_false_of_closest_parent`); `m ≥ 5` absorbs the one-site asymmetry of the half-open
cubes in the `ℓ¹` set distance. For every scale `L` and `d = |ι| < m`, every closest parent has
`|c − p|∞ ≤ (L + d)m` (rs62 (3.1), `torusSupDist_le_add_card_mul_and_torusBox_subset_of_closest`,
from the torus estimate `torusSupDist_le_add_card_mul_of_forall_torusNatDist_le`); with (3.13)
the root's cube `c + [−m, m)^d` lies in `□₀ = p + [−3mL, 3mL)^d` for EVERY `L ≥ 2`, `d ≤ 4`,
`m ≥ 5` (rs62 (3.14), `torusBox_subset_of_closest`). The root-aware partition of rs62 §3.3 is
reduced to its pointwise cover condition (`one_half_le_sq_add_sum_sq_of_cover`:
`1/2 ≤ Ŵ ≤ 1 + ∑ b_β²`; `sq_div_sqrt_add_sum_sq_div_sqrt_eq_one`,
`div_sqrt_sq_add_sum_sq_eq_one_of_eq_one`). That cover condition at the bumps of the cover `𝒟`
(CMP 96 (2.36), corrected as `coverCutoff`) is proved in `DomainCubePartition`
(`one_le_sum_coverSurvivors_or`, `one_le_sum_coverSurvivors_or_of_disjoint`).

**The corrected localisation (rs57 §2.4–2.5).** Instead of the pure-box local tower of p. 408, the
local domains are the global ones cut by nested boxes, `Ω_n^loc = Ω_n ∩ B_n`: a domain sequence
with the smaller block size and separation `min(ϱ, ϱ_B)` (`IsDomainSequence.inter`,
`IsDomainSequence.of_dvd`, `isDomainSequence_torusBox`), which for the radii of rs57 (2.7) is
`min(ϱ, 2A, M)` (`isDomainSequence_inter_patchBox`); on the common box the local and global
memberships and layers agree (`mem_inter_patchBox_iff`, `layer_inter_patchBox_eq`), hence so do
the retained bonds whose end-point blocks lie there (`mem_retainedBonds_inter_patchBox_iff`, from
`mem_retainedBonds_congr`): the actual averages `towerBlockSumAverage` do not depend on the
domains, so the retained rows of the two towers coincide on such bonds. Not done here: the
geometric condition (2.13) that the end-point blocks of the bonds read near the patch lie in the
common box, the explicit cell formula (2.14), and the comparison of the local and global
inverses (analytic).
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge

/-! ### The inverse (3.96) and the exponential bound after it -/

/-- **A countermodel to the inference behind CMP 99b (3.96)** (rs54 §8 (a)): from
`Q′G′²Q′*C₀ = I − R` ((3.95)) and `‖R‖ < 1` the source passes to `(Q′G′Q′*)⁻¹ = C₀(I − R)⁻¹`;
this inference fails for the real scalars `Q′ = 1`, `G′ = 2`, `C₀ = 1/4`, `R = 0`, where
`(Q′G′Q′*)⁻¹ = 1/2 ≠ 1/4`. The source operators are not instantiated (RV4 F6). Corrected:
`Summable.ringInverse_eq_mul_tsum_pow`, `Summable.hasSum_mul_pow_ringInverse`. -/
theorem not_forall_inv_mul_mul_star_eq_of_mul_sq_mul_star_mul_eq_one_sub :
    ¬ ∀ Q G C R : ℝ, 0 < G → 0 < C → Q * G ^ 2 * star Q * C = 1 - R → ‖R‖ < 1 →
      (Q * G * star Q)⁻¹ = C * (1 - R)⁻¹ := by
  intro h
  have h' := h 1 2 (1 / 4) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h'

/-- **The exponential bound after CMP 99b (3.96)**, corrected (rs54 §8 (b)):
`e^{−x} < 3! x^{−3}` for `x > 0`, from `x³/3! < eˣ`. -/
theorem exp_neg_lt_factorial_three_mul_inv_pow {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) < (Nat.factorial 3 : ℝ) * x⁻¹ ^ 3 := by
  have h := Real.sum_le_exp_of_nonneg hx.le 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Nat.factorial] at h
  have hx3 : 0 < x ^ 3 := by positivity
  have hlt : x ^ 3 < 6 * Real.exp x := by nlinarith [sq_nonneg x]
  have he : Real.exp (-x) = 6 / (6 * Real.exp x) := by
    rw [Real.exp_neg]
    field_simp
  rw [he, inv_pow, ← div_eq_mul_inv]
  norm_num [Nat.factorial]
  exact div_lt_div_of_pos_left (by norm_num) hx3 hlt

/-- **The exponential inequality after CMP 99b (3.96) as printed is false** at every `x > 0`
(rs54 §8 (b)): the printed `e^{−x} ≥ 3! x^{−3}` (`x = δ₀M/4`, p. 411) is reversed; at `x = 1` it
reads `e^{−1} ≥ 6`. -/
theorem not_factorial_three_mul_inv_pow_le_exp_neg {x : ℝ} (hx : 0 < x) :
    ¬ (Nat.factorial 3 : ℝ) * x⁻¹ ^ 3 ≤ Real.exp (-x) :=
  (exp_neg_lt_factorial_three_mul_inv_pow hx).not_ge

/-- **The three small factors of CMP 99b p. 411**, with the corrected sign: for `δ₀, M > 0`,
`e^{−δ₀M/4} ≤ 3!(δ₀M/4)^{−3} = 384 (δ₀M)^{−3} ≤ (8δ₀⁻¹M⁻¹)³`: the printed factor `8δ₀⁻¹M⁻¹`
attached to each of the three operators. -/
theorem exp_neg_div_four_le {δ₀ M : ℝ} (hδ₀ : 0 < δ₀) (hM : 0 < M) :
    Real.exp (-(δ₀ * M / 4)) ≤ 384 * (δ₀ * M)⁻¹ ^ 3 ∧
      384 * (δ₀ * M)⁻¹ ^ 3 ≤ (8 * δ₀⁻¹ * M⁻¹) ^ 3 := by
  have hx : 0 < δ₀ * M / 4 := by positivity
  have h0 : 0 ≤ (δ₀ * M)⁻¹ ^ 3 := by positivity
  refine ⟨(exp_neg_lt_factorial_three_mul_inv_pow hx).le.trans_eq ?_, ?_⟩
  · norm_num [Nat.factorial]
    ring
  · have h8 : (8 * δ₀⁻¹ * M⁻¹) ^ 3 = 512 * (δ₀ * M)⁻¹ ^ 3 := by
      rw [mul_inv]
      ring
    rw [h8]
    linarith

/-! ### Boxes of the torus -/

section TorusBox

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-- **Translation by a corner on the grid of blocks of side `P`** (`P ∣ n`, `P ∣ a`) acts on the
block indices: `⌊(x - a)/P⌋ = (⌊x/P⌋ + (n - a)/P) mod (n/P)`. -/
theorem val_sub_div_eq_mod {P : ℕ} (hP : P ∣ n) {a : ZMod n} (ha : P ∣ a.val) (x : ZMod n) :
    (x - a).val / P = (x.val / P + (n - a.val) / P) % (n / P) := by
  have hn : n ≠ 0 := NeZero.ne n
  obtain ⟨m, rfl⟩ := hP
  have hP0 : 0 < P := Nat.pos_of_ne_zero fun h ↦ hn (by rw [h, zero_mul])
  have hval : (x - a).val = (x.val + (P * m - a.val)) % (P * m) := by
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', Nat.add_mod_mod]
  rw [hval, Nat.mod_mul_right_div_self,
    Nat.add_div_of_dvd_left (Nat.dvd_sub (dvd_mul_right P m) ha), Nat.mul_div_cancel_left m hP0]

theorem mem_torusBox_iff_val {a x : ι → ZMod n} {s : ℕ} :
    x ∈ torusBox a s ↔ ∀ ν, (x ν - a ν).val < s := by
  simp only [mem_torusBox, ZMod.torusLift_apply, Pi.sub_apply, Nat.cast_lt]

/-- **A box with corner and side on the grid of blocks of side `P` is a union of blocks**
(`P ∣ n`). -/
theorem mem_torusBox_of_val_div_eq {P s : ℕ} (hP : P ∣ n) {a : ι → ZMod n}
    (ha : ∀ ν, P ∣ (a ν).val) (hs : P ∣ s) {x y : ι → ZMod n} (hx : x ∈ torusBox a s)
    (hxy : ∀ ν, (x ν).val / P = (y ν).val / P) : y ∈ torusBox a s := by
  rw [mem_torusBox_iff_val] at hx ⊢
  intro ν
  refine Nat.lt_of_div_lt_div (c := P) ?_
  rw [val_sub_div_eq_mod hP (ha ν), ← hxy ν, ← val_sub_div_eq_mod hP (ha ν)]
  exact Nat.div_lt_div_of_lt_of_dvd hs (hx ν)

/-- **Centred boxes are nested**: `c + [-r', r')^ι ⊆ c + [-r, r)^ι` for `r' ≤ r`, `2r ≤ n`. -/
theorem torusBox_sub_subset {r r' : ℕ} (hr : r' ≤ r) (hn : 2 * r ≤ n) (c : ι → ZMod n) :
    torusBox (c - fun _ ↦ (r' : ZMod n)) (2 * r') ⊆
      torusBox (c - fun _ ↦ (r : ZMod n)) (2 * r) := by
  have hn0 : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  intro x hx
  rw [mem_torusBox_iff_val] at hx ⊢
  intro ν
  have hx' := hx ν
  simp only [Pi.sub_apply] at hx' ⊢
  have hrr : ((r - r' : ℕ) : ZMod n).val = r - r' := ZMod.val_natCast_of_lt (by omega)
  have heq : x ν - (c ν - (r : ZMod n)) =
      x ν - (c ν - (r' : ZMod n)) + ((r - r' : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hr]
    ring
  rw [heq, ZMod.val_add_of_lt (by rw [hrr]; omega), hrr]
  omega

/-- **Separation of centred boxes**: a site outside `c + [-r, r)^ι` is farther than `r - r'` from
every site of `c + [-r', r')^ι` in the nearest-neighbour distance (`r' ≤ r`). -/
theorem sub_lt_dist_of_notMem_torusBox {r r' : ℕ} (hr : r' ≤ r)
    {c x y : ι → ZMod n} (hx : x ∉ torusBox (c - fun _ ↦ (r : ZMod n)) (2 * r))
    (hy : y ∈ torusBox (c - fun _ ↦ (r' : ZMod n)) (2 * r')) :
    r - r' < (cubeWallGraph ι (ZMod n)).dist x y := by
  rw [mem_torusBox_iff_val] at hx hy
  push Not at hx
  obtain ⟨ν, hν⟩ := hx
  have hy' := hy ν
  simp only [Pi.sub_apply] at hν hy'
  have hXlt : (x ν - (c ν - (r : ZMod n))).val < n := ZMod.val_lt _
  have hD : x ν - y ν = (((x ν - (c ν - (r : ZMod n))).val -
      (y ν - (c ν - (r' : ZMod n))).val - (r - r') : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub hr,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  have hcoord : r - r' + 1 ≤ (x ν - y ν).valMinAbs.natAbs := by
    rw [hD, ZMod.valMinAbs_natAbs_eq_min, ZMod.val_natCast_of_lt (by omega)]
    exact le_min (by omega) (by omega)
  rw [← Multiscale.torusNatDist_eq_dist]
  calc r - r' < r - r' + 1 := Nat.lt_succ_self _
    _ ≤ (x ν - y ν).valMinAbs.natAbs := hcoord
    _ ≤ ∑ μ, (x μ - y μ).valMinAbs.natAbs :=
      Finset.single_le_sum (f := fun μ ↦ (x μ - y μ).valMinAbs.natAbs)
        (fun _ _ ↦ Nat.zero_le _) (mem_univ ν)

/-- **The diameter of a box**: two sites of `a + [0, s)^ι` are within `|ι| s` in the
nearest-neighbour distance. -/
theorem dist_le_of_mem_torusBox {a x y : ι → ZMod n} {s : ℕ} (hx : x ∈ torusBox a s)
    (hy : y ∈ torusBox a s) : (cubeWallGraph ι (ZMod n)).dist x y ≤ Fintype.card ι * s := by
  rw [mem_torusBox_iff_val] at hx hy
  rw [← Multiscale.torusNatDist_eq_dist]
  calc Multiscale.torusNatDist x y = ∑ ν, (x ν - y ν).valMinAbs.natAbs := rfl
    _ ≤ ∑ _ν : ι, s := Finset.sum_le_sum fun ν _ ↦ ?_
    _ = Fintype.card ι * s := by simp
  have h : ((((x ν - a ν).val : ℤ) - (y ν - a ν).val : ℤ) : ZMod n) = x ν - y ν := by
    push_cast [ZMod.natCast_zmod_val]
    ring
  refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq h).trans ?_
  have h1 := hx ν
  have h2 := hy ν
  omega

/-- **A site `t` blocks of side `P` after the block of `u₀`** (`n = P m`, block indices
`⌊u/P⌋ = ⌊u₀/P⌋ + t` in `ℤ/m`) lies in `(a - R) + [0, s + R + (t + 1) P)` when `u₀` lies in
`a + [0, s)` and `P ≤ R`. -/
theorem val_sub_sub_lt_of_natCast_div_eq {P m R s t : ℕ} (hn : n = P * m) (hPR : P ≤ R)
    {a u u₀ : ZMod n} (hu₀ : (u₀ - a).val < s)
    (hu : ((u.val / P : ℕ) : ZMod m) = ((u₀.val / P : ℕ) : ZMod m) + (t : ZMod m)) :
    (u - (a - (R : ZMod n))).val < s + R + (t + 1) * P := by
  have hP : 0 < P := Nat.pos_of_ne_zero fun h ↦ NeZero.ne n (by rw [hn, h, zero_mul])
  have hr₀ : u₀.val % P < P := Nat.mod_lt _ hP
  have hr : u.val % P < P := Nat.mod_lt _ hP
  have hmod : ((P * (u.val / P) : ℕ) : ZMod n) = ((P * (u₀.val / P + t) : ℕ) : ZMod n) := by
    have h : u.val / P ≡ u₀.val / P + t [MOD m] := by
      rw [← ZMod.natCast_eq_natCast_iff, hu, Nat.cast_add]
    have h' := Nat.ModEq.mul_left' P h
    rw [← hn] at h'
    exact (ZMod.natCast_eq_natCast_iff _ _ _).2 h'
  have hu' : u = ((P * (u.val / P) + u.val % P : ℕ) : ZMod n) := by
    rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
  have hu₀' : u₀ = ((P * (u₀.val / P) + u₀.val % P : ℕ) : ZMod n) := by
    rw [Nat.div_add_mod, ZMod.natCast_zmod_val]
  rw [Nat.cast_add (P * (u.val / P)), hmod] at hu'
  have heq : u - (a - (R : ZMod n)) =
      (((u₀ - a).val + (R - u₀.val % P) + t * P + u.val % P : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega),
      ZMod.natCast_zmod_val]
    push_cast at hu' hu₀' ⊢
    linear_combination hu' - hu₀'
  rw [heq, ZMod.val_natCast]
  refine (Nat.mod_le _ _).trans_lt ?_
  rw [add_mul, one_mul]
  omega


/-- **The value of a difference of small integer casts**: for `x = X`, `a = A` in `ZMod n` with
`s - n ≤ X - A < n`, `(x - a).val < s` iff `0 ≤ X - A < s`. -/
theorem val_sub_lt_iff_of_eq_intCast {x a : ZMod n} {X A : ℤ} (hx : x = X) (ha : a = A) {s : ℕ}
    (h1 : X - A < n) (h2 : (s : ℤ) - n ≤ X - A) :
    (x - a).val < s ↔ 0 ≤ X - A ∧ X - A < s := by
  have hv := ZMod.val_intCast (n := n) (X - A)
  rw [Int.cast_sub, ← hx, ← ha] at hv
  rcases le_or_gt 0 (X - A) with h0 | h0
  · rw [Int.emod_eq_of_lt h0 h1] at hv
    omega
  · rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at hv
    omega

/-- **A site of a box with an integer corner has an integer coordinate** `A + t`, `t < s`. -/
theorem exists_intCast_eq_of_mem_torusBox {a x : ι → ZMod n} {s : ℕ} (h : x ∈ torusBox a s)
    (ν : ι) {A : ℤ} (ha : a ν = A) : ∃ t : ℕ, t < s ∧ x ν = ((A + t : ℤ) : ZMod n) :=
  ⟨(x ν - a ν).val, mem_torusBox_iff_val.1 h ν, by
    rw [Int.cast_add, ← ha, Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel]⟩

/-- **The torus absolute value of a small integer cast**: `|X|` for `x = X`, `-n < 2X ≤ n`. -/
theorem natAbs_valMinAbs_eq_of_eq_intCast {x : ZMod n} {X : ℤ} (hx : x = X)
    (h1 : -(n : ℤ) < X * 2) (h2 : X * 2 ≤ n) : x.valMinAbs.natAbs = X.natAbs := by
  rw [(ZMod.valMinAbs_spec x X).2 ⟨hx, h1, h2⟩]

/-- **One coordinate of the nearest-parent estimate** (rs62 (3.13)): for integers with `m ∣ C`,
`a ≡ b ≡ C (mod 2m)` and `|a| < 4m`, some `t ∈ [0, 4m)` has `|a + 2m - t| ≤ m + 1`, and
`|a + 2m - t| + 6m ≤ |b| + 1` once `|b| > 5m` (then `|b| ≥ 6m`, and `|b| ≥ 7m` if `C/m` is odd,
where the excess of `a` can be `m + 1`). -/
theorem exists_natAbs_add_sub_le_of_dvd_sub {m : ℕ} {a b C : ℤ} (hm : 0 < m)
    (hC : (m : ℤ) ∣ C) (ha : 2 * (m : ℤ) ∣ C - a) (hb : 2 * (m : ℤ) ∣ C - b)
    (ha4 : a.natAbs < 4 * m) :
    ∃ t : ℕ, t < 4 * m ∧ (a + 2 * m - t).natAbs ≤ m + 1 ∧
      (5 * m < b.natAbs → (a + 2 * m - t).natAbs + 6 * m ≤ b.natAbs + 1) := by
  obtain ⟨γ, rfl⟩ := hC
  obtain ⟨k, hk⟩ := ha
  obtain ⟨k', hk'⟩ := hb
  obtain rfl : a = m * (γ - 2 * k) := by linear_combination -hk
  obtain rfl : b = m * ((γ - 2 * k) + 2 * (k - k')) := by linear_combination -hk'
  clear hk hk'
  generalize γ - 2 * k = α at *
  generalize k - k' = i at *
  rw [Int.natAbs_mul, Int.natAbs_natCast] at ha4 ⊢
  have hα : α.natAbs < 4 := by
    by_contra h
    have := Nat.mul_le_mul_left m (not_lt.1 h)
    omega
  have h5 : 5 * m < m * (α + 2 * i).natAbs → 5 < (α + 2 * i).natAbs := fun h ↦ by
    by_contra h'
    have := Nat.mul_le_mul_left m (not_lt.1 h')
    omega
  have key (K : ℕ) (hK : K ≤ (α + 2 * i).natAbs) : m * K ≤ m * (α + 2 * i).natAbs :=
    Nat.mul_le_mul_left m hK
  have h1 : -3 ≤ α := by omega
  have h2 : α ≤ 3 := by omega
  interval_cases α
  · exact ⟨0, by omega, by omega, fun h ↦ by have := key 7 (by have := h5 h; omega); omega⟩
  · exact ⟨0, by omega, by omega, fun h ↦ by have := key 6 (by have := h5 h; omega); omega⟩
  · exact ⟨m, by omega, by omega, fun h ↦ by have := key 7 (by have := h5 h; omega); omega⟩
  · exact ⟨2 * m, by omega, by omega, fun h ↦ by have := key 6 (by have := h5 h; omega); omega⟩
  · exact ⟨3 * m, by omega, by omega, fun h ↦ by have := key 7 (by have := h5 h; omega); omega⟩
  · exact ⟨4 * m - 1, by omega, by omega, fun h ↦ by
      have := key 6 (by have := h5 h; omega); omega⟩
  · exact ⟨4 * m - 1, by omega, by omega, fun h ↦ by
      have := key 7 (by have := h5 h; omega); omega⟩

/-- **A difference with a point of a coarser grid keeps the residue**: for `D ∣ n` and `D ∣ y`,
`x ≡ (x - y).valMinAbs (mod D)`. -/
theorem dvd_val_sub_valMinAbs_sub {D : ℕ} (hD : D ∣ n) {x y : ZMod n} (hy : D ∣ y.val) :
    (D : ℤ) ∣ (x.val : ℤ) - (x - y).valMinAbs := by
  have h := congrArg (ZMod.castHom hD (ZMod D)) (ZMod.coe_valMinAbs (x - y))
  rw [map_intCast, map_sub, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.cast_eq_val, (ZMod.natCast_eq_zero_iff _ _).2 hy, sub_zero, ← Int.cast_natCast] at h
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ D).1 h

/-- **The nearest-parent estimate of rs62 (3.13)** on `(ℤ/n)^ι`, `|ι| ≤ 4`: let `c` lie on the
grid of side `m ≥ 5` and `q`, `p` on the grid of side `2m` (`2m ∣ n`, `8m ≤ n`). If
`c + [-2m, 2m)^ι` meets `q + [-2m, 2m)^ι` and a site `x` of `p + [-2m, 2m)^ι` is at `ℓ¹` torus
distance from `c` at most that of every site of `q + [-2m, 2m)^ι`, then `|c - p|∞ ≤ 5m`. -/
theorem torusSupDist_le_of_forall_torusNatDist_le {m : ℕ} (hι : Fintype.card ι ≤ 4)
    (hm : 5 ≤ m) (hmn : 2 * m ∣ n) (hn : 8 * m ≤ n) {c q p x : ι → ZMod n}
    (hc : ∀ ν, m ∣ (c ν).val) (hq : ∀ ν, m * 2 ∣ (q ν).val) (hp : ∀ ν, m * 2 ∣ (p ν).val)
    (hcq : (torusBox (c - fun _ ↦ ((2 * m : ℕ) : ZMod n)) (4 * m) ∩
      torusBox (q - fun _ ↦ ((m * 2 : ℕ) : ZMod n)) (2 * (m * 2))).Nonempty)
    (hx : x ∈ torusBox (p - fun _ ↦ ((m * 2 : ℕ) : ZMod n)) (2 * (m * 2)))
    (hxq : ∀ y ∈ torusBox (q - fun _ ↦ ((m * 2 : ℕ) : ZMod n)) (2 * (m * 2)),
      Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) :
    ZMod.torusSupDist c p ≤ 5 * m := by
  classical
  have hm0 : 0 < m := by omega
  obtain ⟨w, hw⟩ := hcq
  rw [mem_inter, mem_torusBox_iff_val, mem_torusBox_iff_val] at hw
  have hcoord (ν : ι) : ∃ t : ℕ, t < 4 * m ∧
      ((c ν - q ν).valMinAbs + 2 * m - t).natAbs ≤ m + 1 ∧
      (5 * m < (c ν - p ν).valMinAbs.natAbs →
        ((c ν - q ν).valMinAbs + 2 * m - t).natAbs + 6 * m ≤
          (c ν - p ν).valMinAbs.natAbs + 1) := by
    have hs := hw.1 ν
    have ht := hw.2 ν
    simp only [Pi.sub_apply] at hs ht
    have hcq' : c ν - q ν = (((w ν - (q ν - ((m * 2 : ℕ) : ZMod n))).val : ℤ) -
        (w ν - (c ν - ((2 * m : ℕ) : ZMod n))).val : ℤ) := by
      push_cast [ZMod.natCast_zmod_val]
      ring
    have ha : (c ν - q ν).valMinAbs = ((w ν - (q ν - ((m * 2 : ℕ) : ZMod n))).val : ℤ) -
        (w ν - (c ν - ((2 * m : ℕ) : ZMod n))).val :=
      (ZMod.valMinAbs_spec _ _).2 ⟨hcq', by omega, by omega⟩
    refine exists_natAbs_add_sub_le_of_dvd_sub (a := (c ν - q ν).valMinAbs)
      (b := (c ν - p ν).valMinAbs) hm0 (Int.natCast_dvd_natCast.2 (hc ν))
      (by exact_mod_cast dvd_val_sub_valMinAbs_sub hmn (by rw [mul_comm]; exact hq ν))
      (by exact_mod_cast dvd_val_sub_valMinAbs_sub hmn (by rw [mul_comm]; exact hp ν)) ?_
    rw [ha]
    omega
  choose t ht hf hfb using hcoord
  obtain ⟨y, hydef⟩ : ∃ y : ι → ZMod n,
      y = fun ν ↦ q ν - ((m * 2 : ℕ) : ZMod n) + (t ν : ZMod n) := ⟨_, rfl⟩
  have hy : y ∈ torusBox (q - fun _ ↦ ((m * 2 : ℕ) : ZMod n)) (2 * (m * 2)) := by
    refine mem_torusBox_iff_val.2 fun ν ↦ ?_
    simp only [hydef, Pi.sub_apply, add_sub_cancel_left]
    rw [ZMod.val_natCast_of_lt (by have := ht ν; omega)]
    have := ht ν
    omega
  have hyc (ν : ι) : (c ν - y ν).valMinAbs.natAbs ≤
      ((c ν - q ν).valMinAbs + 2 * m - t ν).natAbs := by
    refine ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq ?_
    push_cast [ZMod.coe_valMinAbs, hydef]
    ring
  rw [mem_torusBox_iff_val] at hx
  have hxp (ν : ι) : (c ν - p ν).valMinAbs.natAbs ≤ (c ν - x ν).valMinAbs.natAbs + 2 * m := by
    have hs := hx ν
    simp only [Pi.sub_apply] at hs
    have h := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (a := c ν - p ν)
      (k := (c ν - x ν).valMinAbs + (((x ν - (p ν - ((m * 2 : ℕ) : ZMod n))).val : ℤ) - 2 * m))
      (by push_cast [ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]; ring)
    omega
  have hsum := hxq y hy
  refine ZMod.torusSupDist_le_iff.2 fun ν₀ ↦ ?_
  by_contra h0
  have h0' := hfb ν₀ (not_le.1 h0)
  have he : (c ν₀ - x ν₀).valMinAbs.natAbs ≤ Multiscale.torusNatDist c x :=
    single_le_sum (f := fun ν ↦ (c ν - x ν).valMinAbs.natAbs) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ ν₀)
  have hfs : Multiscale.torusNatDist c y ≤
      ((c ν₀ - q ν₀).valMinAbs + 2 * m - t ν₀).natAbs + 3 * (m + 1) := by
    have hsplit : Multiscale.torusNatDist c y = (c ν₀ - y ν₀).valMinAbs.natAbs +
        ∑ ν ∈ univ.erase ν₀, (c ν - y ν).valMinAbs.natAbs :=
      (add_sum_erase univ (fun ν ↦ (c ν - y ν).valMinAbs.natAbs) (mem_univ ν₀)).symm
    have hcard : (univ.erase ν₀).card ≤ 3 := by
      rw [card_erase_of_mem (mem_univ ν₀), card_univ]
      omega
    have hrest := sum_le_card_nsmul (univ.erase ν₀) (fun ν ↦ (c ν - y ν).valMinAbs.natAbs)
      (m + 1) fun ν _ ↦ (hyc ν).trans (hf ν)
    rw [smul_eq_mul] at hrest
    have := Nat.mul_le_mul_right (m + 1) hcard
    have := hyc ν₀
    omega
  have := hxp ν₀
  omega

/-- **A box near a centre lies in a box around a nearby centre** (rs62 (3.2)): if
`|c - p|∞ ≤ D`, `r + D ≤ R` and `2R ≤ n`, then `c + [-r, r)^ι ⊆ p + [-R, R)^ι`. -/
theorem torusBox_sub_subset_of_torusSupDist_le {c p : ι → ZMod n} {r R D : ℕ}
    (hD : ZMod.torusSupDist c p ≤ D) (hR : r + D ≤ R) (hn : 2 * R ≤ n) :
    torusBox (c - fun _ ↦ (r : ZMod n)) (2 * r) ⊆
      torusBox (p - fun _ ↦ (R : ZMod n)) (2 * R) := by
  intro x hx
  rw [mem_torusBox_iff_val] at hx ⊢
  intro ν
  have hs := hx ν
  have hb := ZMod.torusSupDist_le_iff.1 hD ν
  simp only [Pi.sub_apply] at hs ⊢
  have heq : x ν - (p ν - (R : ZMod n)) = ((((x ν - (c ν - (r : ZMod n))).val : ℤ) - r +
      (c ν - p ν).valMinAbs + R : ℤ) : ZMod n) := by
    push_cast [ZMod.natCast_zmod_val, ZMod.coe_valMinAbs]
    ring
  have h0 : 0 ≤ ((x ν - (c ν - (r : ZMod n))).val : ℤ) - r + (c ν - p ν).valMinAbs + R := by
    omega
  have hv := ZMod.val_intCast (n := n)
    (((x ν - (c ν - (r : ZMod n))).val : ℤ) - r + (c ν - p ν).valMinAbs + R)
  rw [Int.emod_eq_of_lt h0 (by omega), ← heq] at hv
  omega

/-- **One coordinate of the nearest-set estimate** (rs62 (3.1)): a multiple `B` of `m > 0` with
`-2m < B < 2mL + 2m` lies within `m + 1` of some `t ∈ [0, 2mL)`. -/
theorem exists_natAbs_sub_le_of_dvd {m L : ℕ} {B : ℤ} (hm : 0 < m) (hL : 0 < L)
    (hB : (m : ℤ) ∣ B) (h0 : -(2 * m : ℤ) < B) (h1 : B < 2 * ((m * L : ℕ) : ℤ) + 2 * m) :
    ∃ t : ℕ, t < 2 * (m * L) ∧ (B - t).natAbs ≤ m + 1 := by
  obtain ⟨K, rfl⟩ := hB
  have hmL : 0 < m * L := Nat.mul_pos hm hL
  have hK0 : -2 < K := by
    by_contra h
    have := Int.mul_le_mul_of_nonneg_left (not_lt.1 h) (Int.natCast_nonneg m)
    omega
  have hK1 : K ≤ 2 * L + 1 := by
    by_contra h
    have := Int.mul_le_mul_of_nonneg_left (show 2 * (L : ℤ) + 2 ≤ K by omega)
      (Int.natCast_nonneg m)
    have e : (m : ℤ) * (2 * L + 2) = 2 * ((m * L : ℕ) : ℤ) + 2 * m := by push_cast; ring
    omega
  have e1 : (m : ℤ) * (2 * L + 1) = 2 * ((m * L : ℕ) : ℤ) + m := by push_cast; ring
  have hle := Int.mul_le_mul_of_nonneg_left hK1 (Int.natCast_nonneg m)
  rcases lt_or_ge K 0 with hK | hK
  · obtain rfl : K = -1 := by omega
    exact ⟨0, hmL.trans_le (by omega), by omega⟩
  · have hpos := Int.mul_nonneg (Int.natCast_nonneg m) hK
    rcases lt_or_ge ((m : ℤ) * K) (2 * ((m * L : ℕ) : ℤ)) with h2 | h2
    · exact ⟨((m : ℤ) * K).toNat, by omega, by omega⟩
    · exact ⟨2 * (m * L) - 1, by omega, by omega⟩

/-- **A difference of two points of a grid of side `m ∣ n`** lifts to a multiple of `m`. -/
theorem intCast_dvd_of_sub_eq {m : ℕ} (hmn : m ∣ n) {x y : ZMod n} {X : ℤ} (hX : x - y = X)
    (hx : m ∣ x.val) (hy : m ∣ y.val) : (m : ℤ) ∣ X := by
  have h := congrArg (ZMod.castHom hmn (ZMod m)) hX
  rw [map_sub, map_intCast, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val,
    ZMod.cast_eq_val, (ZMod.natCast_eq_zero_iff _ _).2 hx, (ZMod.natCast_eq_zero_iff _ _).2 hy,
    sub_zero] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd X m).1 h.symm

/-- **The nearest-set parent estimate of rs62 (3.1)** on `(ℤ/n)^ι`, every `L ≥ 1` and every
`d = |ι|`: let `c`, `q`, `p` lie on the grid of side `m > d` (`m ∣ n`). If `c + [-2m, 2m)^ι`
meets `q + [-mL, mL)^ι` and a site `x` of `p + [-mL, mL)^ι` is at `ℓ¹` torus distance from `c`
at most that of every site of `q + [-mL, mL)^ι`, then `|c - p|∞ ≤ (L + d) m`. (The meeting
candidate's excess over `mL` is at most `m + 1` per coordinate, so `|c - p|∞ ≤ (L + d) m + d`;
the residue `c ≡ p (mod m)` and `d < m` remove the `+ d` of half-open cubes.) -/
theorem torusSupDist_le_add_card_mul_of_forall_torusNatDist_le {L m : ℕ} (hL : 0 < L)
    (hm : Fintype.card ι < m) (hmn : m ∣ n) {c q p x : ι → ZMod n}
    (hc : ∀ ν, m ∣ (c ν).val) (hq : ∀ ν, m ∣ (q ν).val) (hp : ∀ ν, m ∣ (p ν).val)
    (hcq : (torusBox (c - fun _ ↦ ((2 * m : ℕ) : ZMod n)) (4 * m) ∩
      torusBox (q - fun _ ↦ ((m * L : ℕ) : ZMod n)) (2 * (m * L))).Nonempty)
    (hx : x ∈ torusBox (p - fun _ ↦ ((m * L : ℕ) : ZMod n)) (2 * (m * L)))
    (hxq : ∀ y ∈ torusBox (q - fun _ ↦ ((m * L : ℕ) : ZMod n)) (2 * (m * L)),
      Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) :
    ZMod.torusSupDist c p ≤ (L + Fintype.card ι) * m := by
  classical
  have hm0 : 0 < m := by omega
  obtain ⟨w, hw⟩ := hcq
  rw [mem_inter, mem_torusBox_iff_val, mem_torusBox_iff_val] at hw
  have hcoord (ν : ι) : ∃ t : ℕ, t < 2 * (m * L) ∧
      (c ν - (q ν - ((m * L : ℕ) : ZMod n) + (t : ZMod n))).valMinAbs.natAbs ≤ m + 1 := by
    have hs := hw.1 ν
    have ht := hw.2 ν
    simp only [Pi.sub_apply] at hs ht
    have hB : c ν - q ν = ((((w ν - (q ν - ((m * L : ℕ) : ZMod n))).val : ℤ) -
        (w ν - (c ν - ((2 * m : ℕ) : ZMod n))).val + 2 * m - ((m * L : ℕ) : ℤ) : ℤ) :
          ZMod n) := by
      push_cast [ZMod.natCast_zmod_val]
      ring
    have hdvd := dvd_add (intCast_dvd_of_sub_eq hmn hB (hc ν) (hq ν))
      (show (m : ℤ) ∣ ((m * L : ℕ) : ℤ) from ⟨L, by push_cast; ring⟩)
    rw [sub_add_cancel] at hdvd
    obtain ⟨t, htl, hte⟩ := exists_natAbs_sub_le_of_dvd hm0 hL hdvd (by omega) (by omega)
    refine ⟨t, htl, (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq ?_).trans hte⟩
    push_cast [ZMod.natCast_zmod_val]
    ring
  choose t ht hf using hcoord
  have hy : (fun ν ↦ q ν - ((m * L : ℕ) : ZMod n) + (t ν : ZMod n)) ∈
      torusBox (q - fun _ ↦ ((m * L : ℕ) : ZMod n)) (2 * (m * L)) := by
    refine mem_torusBox_iff_val.2 fun ν ↦ ?_
    simp only [Pi.sub_apply, add_sub_cancel_left, ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans_lt (ht ν)
  rw [mem_torusBox_iff_val] at hx
  have hxp (ν : ι) : (c ν - p ν).valMinAbs.natAbs ≤
      (c ν - x ν).valMinAbs.natAbs + m * L := by
    have hs := hx ν
    simp only [Pi.sub_apply] at hs
    have h := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (a := c ν - p ν)
      (k := (c ν - x ν).valMinAbs +
        (((x ν - (p ν - ((m * L : ℕ) : ZMod n))).val : ℤ) - ((m * L : ℕ) : ℤ)))
      (by push_cast [ZMod.coe_valMinAbs, ZMod.natCast_zmod_val]; ring)
    omega
  have hsum : Multiscale.torusNatDist c x ≤ Fintype.card ι * (m + 1) := by
    refine (hxq _ hy).trans ?_
    have h := sum_le_card_nsmul univ
      (fun ν ↦ (c ν - (q ν - ((m * L : ℕ) : ZMod n) + (t ν : ZMod n))).valMinAbs.natAbs)
      (m + 1) fun ν _ ↦ hf ν
    rwa [smul_eq_mul, card_univ] at h
  refine ZMod.torusSupDist_le_iff.2 fun ν ↦ ?_
  have he : (c ν - x ν).valMinAbs.natAbs ≤ Multiscale.torusNatDist c x :=
    single_le_sum (f := fun ν ↦ (c ν - x ν).valMinAbs.natAbs) (fun _ _ ↦ Nat.zero_le _)
      (mem_univ ν)
  obtain ⟨K, hK⟩ := Int.natCast_dvd.1
    (intCast_dvd_of_sub_eq hmn (ZMod.coe_valMinAbs (c ν - p ν)).symm (hc ν) (hp ν))
  have hlt : m * K < m * (L + Fintype.card ι + 1) := by
    have e1 : m * (L + Fintype.card ι + 1) = m * L + Fintype.card ι * m + m := by ring
    have e2 : Fintype.card ι * (m + 1) = Fintype.card ι * m + Fintype.card ι := by ring
    have := hxp ν
    omega
  have hK' := Nat.lt_of_mul_lt_mul_left hlt
  rw [hK, mul_comm]
  exact Nat.mul_le_mul_right m (by omega)

end TorusBox

/-! ### The patch dichotomy of p. 408 and its correction -/

section Dichotomy

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

/-- **The flat boundary patch of rs57 (2.1)**: `Ω₀` the torus, `Ω₁ = [0, ML)^ι` one big block,
`Ω_n = ∅` for `n ≥ 2`; a domain sequence for every separation `ϱ` (all separations are vacuous). -/
theorem isDomainSequence_patchCounterexample :
    IsDomainSequence L N k M ϱ (fun j ↦ if j = 0 then univ else if j = 1 then
      torusBox (0 : ι → ZMod (towerSize L N k)) (M * L) else ∅) where
  antitone j hj := by
    rcases j with _ | _ | j <;> simp
  cubes j hj x y hxy hx := by
    rcases j with _ | _ | j
    · simp
    · have hx' : x ∈ torusBox (0 : ι → ZMod (towerSize L N k)) (M * L) := hx
      change y ∈ torusBox (0 : ι → ZMod (towerSize L N k)) (M * L)
      rw [mem_torusBox_iff_val] at hx' ⊢
      simp only [Pi.zero_apply, sub_zero] at hx' ⊢
      intro ν
      have h := hxy ν
      rw [zero_add, pow_one, Nat.div_eq_of_lt (hx' ν), eq_comm, Nat.div_eq_zero_iff] at h
      rcases h with h | h
      · have := hx' ν
        rw [h] at this
        exact absurd this (Nat.not_lt_zero _)
      · exact h
    · simp at hx
  separated j hj x hx y hy := by
    rcases j with _ | j
    · simp at hx
    · simp at hy

/-- **The patch dichotomy of CMP 99b p. 408 as printed is false** (rs57 §2.1). For a cube
`□ ∈ 𝒟_j` — centre `c` on the grid of big blocks of side `ML^j`, union of the `2^d` big blocks
`c + ε + [0, ML^j)^ι`, `ε_ν ∈ {0, −ML^j}`, one of them in `B^j(Λ_j)` — the source asserts that
`□̃³ = c + [−4ML^j, 4ML^j)^ι` lies in `B^j(Λ_j)` or meets `B^{j+1}(Λ_{j+1})`, where `B^j(Λ_j)` is
the set of fine sites whose site of level `k − j` lies in `Λ_j` (`levelSites`). On every torus of
a tower of depth `k ≥ 2` with `2ML ≤ L^k N`, for every separation `ϱ`, the domain sequence
`isDomainSequence_patchCounterexample` and the cube centred at `0`, `j = 1`, do neither: `□̃³`
contains `−ML·𝟙`, of layer `0`, and no site has layer `2`. -/
theorem not_forall_torusBox_subset_or_inter_nonempty [Nonempty ι] (hk : 2 ≤ k) (hM : 0 < M)
    (hn : 2 * (M * L) ≤ towerSize L N k) :
    ¬ ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N k)), IsDomainSequence L N k M ϱ Ω →
      ∀ j < k, ∀ c : ι → ZMod (towerSize L N k), (∀ ν, M * L ^ j ∣ (c ν).val) →
      (∃ ε : ι → ZMod (towerSize L N k),
          (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (c + ε) (M * L ^ j) ⊆
            univ.filter fun x ↦ towerIndex L N k (k - j) x ∈ levelSites L N k Ω (k - j)) →
      torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k))) (8 * (M * L ^ j)) ⊆
          univ.filter (fun x ↦ towerIndex L N k (k - j) x ∈ levelSites L N k Ω (k - j)) ∨
        (torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
            (8 * (M * L ^ j)) ∩
          univ.filter fun x ↦ towerIndex L N k (k - (j + 1)) x ∈
            levelSites L N k Ω (k - (j + 1))).Nonempty := by
  intro h
  have hML : 0 < M * L := Nat.mul_pos hM (NeZero.pos L)
  have hn0 : M * L < towerSize L N k := by omega
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N k)), Ω = fun j ↦
      if j = 0 then univ else if j = 1 then torusBox 0 (M * L) else ∅ := ⟨_, rfl⟩
  have hΩ : IsDomainSequence L N k M ϱ Ω := hΩdef ▸ isDomainSequence_patchCounterexample
  have hΩ0 : Ω 0 = univ := by rw [hΩdef]; simp
  have hΩ1 : Ω 1 = torusBox 0 (M * L) := by rw [hΩdef]; simp
  have hΩ2 : Ω 2 = ∅ := by rw [hΩdef]; simp
  have hnot2 (x : ι → ZMod (towerSize L N k)) : ¬ 2 ≤ Multiscale.layer k Ω x := fun h2 ↦ by
    have := (hΩ.mem_iff_le_layer hk (hΩ0 ▸ mem_univ x)).2 h2
    rw [hΩ2] at this
    exact notMem_empty x this
  have hlay1 (x : ι → ZMod (towerSize L N k)) :
      towerIndex L N k (k - 1) x ∈ levelSites L N k Ω (k - 1) ↔ x ∈ torusBox 0 (M * L) := by
    have hx0 : x ∈ Ω 0 := hΩ0 ▸ mem_univ x
    rw [mem_levelSites_towerIndex_iff hΩ (Nat.sub_le k 1), ← hΩ1,
      hΩ.mem_iff_le_layer (j := 1) (by omega) hx0]
    have := hnot2 x
    constructor
    · rintro ⟨-, h⟩
      omega
    · intro h
      exact ⟨hx0, by omega⟩
  have hlay2 (x : ι → ZMod (towerSize L N k)) :
      towerIndex L N k (k - (1 + 1)) x ∉ levelSites L N k Ω (k - (1 + 1)) := fun hx ↦ by
    obtain ⟨-, hl⟩ := (mem_levelSites_towerIndex_iff hΩ (Nat.sub_le k (1 + 1)) x).1 hx
    exact hnot2 x (by omega)
  have hblock : torusBox ((0 : ι → ZMod (towerSize L N k)) + 0) (M * L ^ 1) ⊆
      univ.filter fun x ↦ towerIndex L N k (k - 1) x ∈ levelSites L N k Ω (k - 1) := by
    intro x hx
    rw [mem_filter, hlay1]
    simpa using hx
  rcases h Ω hΩ 1 (by omega) 0 (fun _ ↦ by simp) ⟨0, fun _ ↦ Or.inl rfl, hblock⟩ with h1 | h1
  · have hmem : (fun _ ↦ -((M * L : ℕ) : ZMod (towerSize L N k))) ∈ torusBox
        ((0 : ι → ZMod (towerSize L N k)) - fun _ ↦ ((4 * (M * L ^ 1) : ℕ) : ZMod _))
        (8 * (M * L ^ 1)) := by
      rw [mem_torusBox_iff_val]
      intro ν
      have he : -((M * L : ℕ) : ZMod (towerSize L N k)) -
          (0 - ((4 * (M * L) : ℕ) : ZMod (towerSize L N k))) =
          ((3 * (M * L) : ℕ) : ZMod (towerSize L N k)) := by
        push_cast
        ring
      simp only [Pi.sub_apply, Pi.zero_apply, pow_one, he, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (by omega)
    have hx := h1 hmem
    rw [mem_filter, hlay1, mem_torusBox_iff_val] at hx
    obtain ⟨ν⟩ := ‹Nonempty ι›
    have hv : ((M * L : ℕ) : ZMod (towerSize L N k)).val = M * L := ZMod.val_natCast_of_lt hn0
    have hne : ((M * L : ℕ) : ZMod (towerSize L N k)) ≠ 0 := fun h0 ↦ by
      rw [h0, ZMod.val_zero] at hv
      omega
    have := hx.2 ν
    simp only [Pi.zero_apply, sub_zero, ZMod.neg_val, hne, ↓reduceIte, hv] at this
    omega
  · obtain ⟨x, hx⟩ := h1
    exact hlay2 x (mem_filter.1 (mem_inter.1 hx).2).2

/-- **The corrected patch statement** (rs57 §2.3): for a domain sequence with `L ≥ 1`, a set `W`
of nearest-neighbour diameter at most `ϱ L^j` containing a site of layer `j + 1` (`j + 1 < k`) lies
in `Ω₀` and meets at most two consecutive layers, `{j, j + 1}` or `{j + 1, j + 2}`: the lower one
may be `j`. -/
theorem IsDomainSequence.layer_mem_of_dist_le (hΩ : IsDomainSequence L N k M ϱ Ω) (hL : 1 ≤ L)
    {j : ℕ} (hjk : j + 1 < k) {W : Finset (ι → ZMod (towerSize L N k))}
    {z : ι → ZMod (towerSize L N k)} (hzW : z ∈ W) (hz : z ∈ Ω (j + 1)) (hz' : z ∉ Ω (j + 2))
    {D : ℝ} (hW : ∀ x ∈ W, ∀ y ∈ W, ((cubeWallGraph ι (ZMod (towerSize L N k))).dist x y : ℝ) ≤ D)
    (hD : D ≤ ϱ * L ^ j) :
    (∀ x ∈ W, x ∈ Ω 0 ∧ (Multiscale.layer k Ω x = j ∨ Multiscale.layer k Ω x = j + 1)) ∨
      ∀ x ∈ W, x ∈ Ω 0 ∧ (Multiscale.layer k Ω x = j + 1 ∨ Multiscale.layer k Ω x = j + 2) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by linarith) j
  have hϱ : 0 ≤ ϱ := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hLj
    have := hW z hzW z hzW
    linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ ((cubeWallGraph ι (ZMod (towerSize L N k))).dist z z))]
  have hpow (i : ℕ) (hi : j ≤ i) : ϱ * (L : ℝ) ^ j ≤ ϱ * (L : ℝ) ^ i :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 hi) hϱ
  have hlow (x) (hx : x ∈ W) : x ∈ Ω j := by
    by_contra hxj
    have h1 := hΩ.separated j (by omega) x hxj z hz
    have h2 := hW x hx z hzW
    linarith
  have hx0 (x) (hx : x ∈ W) : x ∈ Ω 0 := hΩ.antitone_le (Nat.zero_le j) (by omega) (hlow x hx)
  have hge (x) (hx : x ∈ W) : j ≤ Multiscale.layer k Ω x :=
    (hΩ.mem_iff_le_layer (by omega) (hx0 x hx)).1 (hlow x hx)
  have hhigh (x) (hx : x ∈ W) : Multiscale.layer k Ω x ≤ j + 2 := by
    by_cases hk3 : j + 2 + 1 ≤ k
    · by_contra hlt
      have hx3 := (hΩ.mem_iff_le_layer hk3 (hx0 x hx)).2 (by omega)
      have h1 := hΩ.separated (j + 2) (by omega) z hz' x hx3
      have h2 := hW z hzW x hx
      have h3 := hpow (j + 2) (by omega)
      linarith
    · exact (Multiscale.layer_le k Ω x).trans (by omega)
  by_cases hall : ∀ x ∈ W, x ∈ Ω (j + 1)
  · right
    intro x hx
    have h1 := (hΩ.mem_iff_le_layer (by omega) (hx0 x hx)).1 (hall x hx)
    have h2 := hhigh x hx
    exact ⟨hx0 x hx, by omega⟩
  · left
    push Not at hall
    obtain ⟨x₁, hx₁W, hx₁⟩ := hall
    intro x hx
    have hnot : ¬ j + 2 ≤ Multiscale.layer k Ω x := fun h2 ↦ by
      have hx2 := (hΩ.mem_iff_le_layer (by omega) (hx0 x hx)).2 h2
      have h1 := hΩ.separated (j + 1) (by omega) x₁ hx₁ x hx2
      have h2 := hW x₁ hx₁W x hx
      have h3 := hpow (j + 1) (by omega)
      linarith
    have := hge x hx
    exact ⟨hx0 x hx, by omega⟩

/-- **The corrected patch statement at a box** (rs57 §2.3 at the cubes `□̃ⁿ` of p. 408): a box
`a + [0, s)^ι` with `|ι| s ≤ ϱ L^j` containing a site of layer `j + 1` meets at most the two
consecutive layers `{j, j + 1}` or `{j + 1, j + 2}`. For `□̃ⁿ`, of side `(2 + 2n) M L^{j+1}`, this
asks `(2 + 2n)|ι| M L ≤ ϱ`. -/
theorem IsDomainSequence.layer_mem_of_mem_torusBox (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hL : 1 ≤ L) {j : ℕ} (hjk : j + 1 < k) {a z : ι → ZMod (towerSize L N k)} {s : ℕ}
    (hzW : z ∈ torusBox a s) (hz : z ∈ Ω (j + 1)) (hz' : z ∉ Ω (j + 2))
    (hs : (Fintype.card ι * s : ℝ) ≤ ϱ * L ^ j) :
    (∀ x ∈ torusBox a s, x ∈ Ω 0 ∧
        (Multiscale.layer k Ω x = j ∨ Multiscale.layer k Ω x = j + 1)) ∨
      ∀ x ∈ torusBox a s, x ∈ Ω 0 ∧
        (Multiscale.layer k Ω x = j + 1 ∨ Multiscale.layer k Ω x = j + 2) :=
  hΩ.layer_mem_of_dist_le hL hjk hzW hz hz'
    (fun x hx y hy ↦ by exact_mod_cast dist_le_of_mem_torusBox hx hy) hs

end Dichotomy

/-! ### The corrected localisation `Ω_n ∩ B_n` -/

section Localisation

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **A domain sequence for big blocks of side `M` is one for every divisor `M' ∣ M`.** -/
theorem IsDomainSequence.of_dvd {M' : ℕ} (hΩ : IsDomainSequence L N k M ϱ Ω) (h : M' ∣ M) :
    IsDomainSequence L N k M' ϱ Ω where
  antitone := hΩ.antitone
  cubes j hj x y hxy hx := hΩ.cubes j hj x y (fun μ ↦ by
    obtain ⟨q, rfl⟩ := h
    rw [show M' * q * L ^ j = M' * L ^ j * q by ring, ← Nat.div_div_eq_div_mul (x μ).val,
      ← Nat.div_div_eq_div_mul (y μ).val, hxy μ]) hx
  separated := hΩ.separated

omit [NeZero L] [NeZero N] in
/-- **Cutting a domain sequence by a domain sequence** (rs57 (2.8)–(2.9)): `Ω_n ∩ B_n` is a domain
sequence for the separation `min ϱ ϱ'`. -/
theorem IsDomainSequence.inter {ϱ' : ℝ} {B : ℕ → Finset (ι → ZMod (towerSize L N k))}
    (hΩ : IsDomainSequence L N k M ϱ Ω) (hB : IsDomainSequence L N k M ϱ' B) :
    IsDomainSequence L N k M (min ϱ ϱ') fun n ↦ Ω n ∩ B n where
  antitone j hj := inter_subset_inter (hΩ.antitone j hj) (hB.antitone j hj)
  cubes j hj x y hxy hx := mem_inter.2 ⟨hΩ.cubes j hj x y hxy (mem_inter.1 hx).1,
    hB.cubes j hj x y hxy (mem_inter.1 hx).2⟩
  separated j hj x hx y hy := by
    have hLj : (0 : ℝ) ≤ (L : ℝ) ^ j := by positivity
    rcases not_and_or.1 (fun h ↦ hx (mem_inter.2 h)) with hx | hx
    · exact (mul_le_mul_of_nonneg_right (min_le_left ϱ ϱ') hLj).trans_lt
        (hΩ.separated j hj x hx y (mem_inter.1 hy).1)
    · exact (mul_le_mul_of_nonneg_right (min_le_right ϱ ϱ') hLj).trans_lt
        (hB.separated j hj x hx y (mem_inter.1 hy).2)

theorem dvd_val_sub_of_dvd {n P : ℕ} [NeZero n] (hP : P ∣ n) {a b : ZMod n} (ha : P ∣ a.val)
    (hb : P ∣ b.val) : P ∣ (a - b).val := by
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.neg_val', Nat.add_mod_mod]
  exact (Nat.dvd_mod_iff hP).2 (dvd_add ha (Nat.dvd_sub hP hb))

/-- **Nested centred boxes form a domain sequence** (rs57 (2.7), checks 1–3): radii `r_n`, the
blocks of side `M L^n` dividing the torus side and, where `r_n > 0`, the centre and `r_n`;
`r_{n+1} ≤ r_n`, `2 r₀` at most the torus side, and the gaps `ϱ L^n ≤ r_n − r_{n+1}` wherever
`r_{n+1} > 0`. -/
theorem isDomainSequence_torusBox {c : ι → ZMod (towerSize L N k)} {r : ℕ → ℕ}
    (hside : ∀ j ≤ k, M * L ^ j ∣ towerSize L N k)
    (hc : ∀ j ≤ k, 0 < r j → ∀ ν, M * L ^ j ∣ (c ν).val)
    (hr : ∀ j ≤ k, M * L ^ j ∣ r j) (hmono : ∀ j < k, r (j + 1) ≤ r j)
    (h0 : 2 * r 0 ≤ towerSize L N k)
    (hgap : ∀ j < k, 0 < r (j + 1) → ϱ * L ^ j ≤ (r j - r (j + 1) : ℕ)) :
    IsDomainSequence L N k M ϱ fun j ↦
      torusBox (c - fun _ ↦ (r j : ZMod (towerSize L N k))) (2 * r j) := by
  have hle (j : ℕ) (hj : j ≤ k) : r j ≤ r 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hmono j (by omega)).trans (ih (by omega))
  refine ⟨fun j hj ↦ torusBox_sub_subset (hmono j hj) (by have := hle j hj.le; omega) c,
    fun j hj x y hxy hx ↦ ?_, fun j hj x hx y hy ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos (r j) with h | h
    · rw [mem_torusBox_iff_val] at hx ⊢
      intro ν
      exact absurd (hx ν) (by rw [h]; exact Nat.not_lt_zero _)
    · refine mem_torusBox_of_val_div_eq (hside j hj) (fun ν ↦ ?_)
        (dvd_mul_of_dvd_right (hr j hj) 2) hx hxy
      rw [Pi.sub_apply]
      refine dvd_val_sub_of_dvd (hside j hj) (hc j hj h ν) ?_
      rw [ZMod.val_natCast]
      exact (Nat.dvd_mod_iff (hside j hj)).2 (hr j hj)
  · rcases Nat.eq_zero_or_pos (r (j + 1)) with h | h
    · rw [mem_torusBox_iff_val] at hx hy
      push Not at hx
      obtain ⟨ν, -⟩ := hx
      exact absurd (hy ν) (by rw [h]; exact Nat.not_lt_zero _)
    · have hsep := sub_lt_dist_of_notMem_torusBox (hmono j hj) hx hy
      exact (hgap j hj h).trans_lt (by exact_mod_cast hsep)

/-- **The radii of the local boxes** (rs57 (2.7)): `r_n = 5ML^j + 2A ∑_{n ≤ i < j} L^i` for
`n ≤ j`, `r_{j+1} = 4ML^j`, `r_n = 0` for `n ≥ j + 2` (`A = R₀M₀`). -/
def patchRadius (L M A j n : ℕ) : ℕ :=
  if n ≤ j then 5 * (M * L ^ j) + 2 * (A * ∑ i ∈ Ico n j, L ^ i)
  else if n = j + 1 then 4 * (M * L ^ j) else 0

theorem patchRadius_succ_le (L M A j n : ℕ) :
    patchRadius L M A j (n + 1) ≤ patchRadius L M A j n := by
  have hmul : A * ∑ i ∈ Ico (n + 1) j, L ^ i ≤ A * ∑ i ∈ Ico n j, L ^ i :=
    Nat.mul_le_mul_left A (sum_le_sum_of_subset (Ico_subset_Ico_left (Nat.le_succ n)))
  unfold patchRadius
  split_ifs <;> omega

theorem patchRadius_le_of_le (L M A j : ℕ) {m n : ℕ} (h : m ≤ n) :
    patchRadius L M A j n ≤ patchRadius L M A j m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (patchRadius_succ_le L M A j n).trans ih

/-- **The boxes of rs57 (2.7) form a domain sequence** for big blocks of side `M₀` and separation
`min(2A, M)`: `M₀ ∣ N`, `M₀ L ∣ M`, `M₀ ∣ A`, the centre on the grid of side `M L^j`, and the
nonwrapping margin `2 r₀ ≤ L^k N`. -/
theorem isDomainSequence_patchBox {M₀ A j : ℕ} (hM₀N : M₀ ∣ N) (hM₀M : M₀ * L ∣ M)
    (hM₀A : M₀ ∣ A) {c : ι → ZMod (towerSize L N k)} (hc : ∀ ν, M * L ^ j ∣ (c ν).val)
    (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k) :
    IsDomainSequence L N k M₀ (min (2 * A) M) fun n ↦ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
        (2 * patchRadius L M A j n) := by
  have hM₀ : M₀ ∣ M := dvd_trans (dvd_mul_right M₀ L) hM₀M
  have hgrid (n : ℕ) (hn : n ≤ j + 1) : M₀ * L ^ n ∣ M * L ^ j := by
    rcases Nat.lt_or_ge n (j + 1) with h | h
    · exact mul_dvd_mul hM₀ (pow_dvd_pow L (by omega))
    · obtain rfl : n = j + 1 := by omega
      rw [pow_succ, mul_comm (L ^ j) L, ← mul_assoc]
      exact mul_dvd_mul_right hM₀M _
  refine isDomainSequence_torusBox (r := fun n ↦ patchRadius L M A j n) (fun n hn ↦ ?_)
    (fun n _ hpos ν ↦ ?_) (fun n hn ↦ ?_)
    (fun n _ ↦ patchRadius_succ_le L M A j n) h0 (fun n _ hpos ↦ ?_)
  · rw [towerSize_eq, mul_comm M₀]
    exact mul_dvd_mul (pow_dvd_pow L hn) hM₀N
  · have hn : n ≤ j + 1 := by
      by_contra h
      simp only [patchRadius, show ¬ n ≤ j by omega, show ¬ n = j + 1 by omega,
        ↓reduceIte, lt_self_iff_false] at hpos
    exact dvd_trans (hgrid n hn) (hc ν)
  · unfold patchRadius
    split_ifs with h1 h2
    · refine dvd_add (dvd_mul_of_dvd_right (hgrid n (by omega)) 5)
        (dvd_mul_of_dvd_right (mul_dvd_mul hM₀A (dvd_sum fun i hi ↦ ?_)) 2)
      exact pow_dvd_pow L (mem_Ico.1 hi).1
    · exact dvd_mul_of_dvd_right (hgrid n (by omega)) 4
    · exact dvd_zero _
  · have hn : n ≤ j := by
      by_contra h
      simp only [patchRadius, show ¬ n + 1 ≤ j by omega, show ¬ n + 1 = j + 1 by omega,
        ↓reduceIte, lt_self_iff_false] at hpos
    have hnat : min (2 * A) M * L ^ n ≤ patchRadius L M A j n - patchRadius L M A j (n + 1) := by
      rcases Nat.lt_or_ge n j with h | h
      · have hm : min (2 * A) M * L ^ n ≤ 2 * (A * L ^ n) :=
          (Nat.mul_le_mul_right _ (min_le_left _ _)).trans_eq (by ring)
        simp only [patchRadius, show n ≤ j from hn, show n + 1 ≤ j by omega, ↓reduceIte]
        rw [sum_eq_sum_Ico_succ_bot h, mul_add]
        omega
      · obtain rfl : n = j := by omega
        have hm : min (2 * A) M * L ^ n ≤ M * L ^ n := Nat.mul_le_mul_right _ (min_le_right _ _)
        simp only [patchRadius, le_refl, show ¬ n + 1 ≤ n by omega, ↓reduceIte, Ico_self,
          sum_empty, mul_zero, add_zero]
        omega
    exact_mod_cast hnat

/-- **The corrected localisation of CMP 99b p. 408** (rs57 (2.7)–(2.10)): for a domain sequence
`Ω` (big blocks of side `M`), a centre on the grid of side `M L^j`, `M₀ ∣ N`, `M₀ L ∣ M`,
`M₀ ∣ A` (`A = R₀M₀`) and the margin `2 r₀ ≤ L^k N`, the local domains `Ω_n ∩ B_n`
(`B_n = c + [−r_n, r_n)^ι`, `patchRadius`) form a domain sequence for big blocks of side `M₀`
with separation `min(ϱ, 2A, M)`; at `n = 0` this is the outer Dirichlet separation (2.10). -/
theorem isDomainSequence_inter_patchBox (hΩ : IsDomainSequence L N k M ϱ Ω) {M₀ A j : ℕ}
    (hM₀N : M₀ ∣ N) (hM₀M : M₀ * L ∣ M) (hM₀A : M₀ ∣ A) {c : ι → ZMod (towerSize L N k)}
    (hc : ∀ ν, M * L ^ j ∣ (c ν).val) (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k) :
    IsDomainSequence L N k M₀ (min ϱ (min (2 * A) M)) fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n) :=
  (hΩ.of_dvd (dvd_trans (dvd_mul_right M₀ L) hM₀M)).inter
    (isDomainSequence_patchBox hM₀N hM₀M hM₀A hc h0)

/-- **The layer reads only the memberships up to the depth.** -/
theorem Multiscale.layer_congr {V : Type*} [DecidableEq V] {k : ℕ} {Ω Ω' : ℕ → Finset V} {x : V}
    (h : ∀ n ≤ k, x ∈ Ω n ↔ x ∈ Ω' n) : Multiscale.layer k Ω x = Multiscale.layer k Ω' x := by
  induction k with
  | zero => simp [Multiscale.layer]
  | succ k ih =>
    unfold Multiscale.layer at ih ⊢
    rw [Nat.findGreatest_succ, Nat.findGreatest_succ, ih fun n hn ↦ h n (by omega)]
    simp only [h (k + 1) le_rfl]

/-- **Local and global memberships agree on the common box** (rs57 (2.12)): a site of
`W = c + [−4ML^j, 4ML^j)^ι` outside `Ω_{j+2}` (when `j + 2 ≤ k`) lies in `Ω_n ∩ B_n` iff it lies
in `Ω_n`, for every `n ≤ k` (`2 r₀` at most the torus side). -/
theorem mem_inter_patchBox_iff (hΩ : IsDomainSequence L N k M ϱ Ω) {A j : ℕ}
    {c x : ι → ZMod (towerSize L N k)} (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    (hx : x ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j)))) (hx' : j + 2 ≤ k → x ∉ Ω (j + 2)) {n : ℕ} (hn : n ≤ k) :
    x ∈ Ω n ∩ torusBox (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k)))
      (2 * patchRadius L M A j n) ↔ x ∈ Ω n := by
  by_cases hnj : n ≤ j + 1
  · have hr1 : patchRadius L M A j (j + 1) = 4 * (M * L ^ j) := by simp [patchRadius]
    have hle := patchRadius_le_of_le L M A j hnj
    have h0n := patchRadius_le_of_le L M A j (Nat.zero_le n)
    rw [hr1] at hle
    have hB := torusBox_sub_subset hle (by omega) c hx
    simp only [mem_inter, hB, and_true]
  · have hxn : x ∉ Ω n := fun h ↦ hx' (by omega) (hΩ.antitone_le (by omega) hn h)
    simp only [mem_inter, hxn, false_and]

/-- **Local and global layers agree on the common box** (rs57 (2.12)): a site of
`W = c + [−4ML^j, 4ML^j)^ι` outside `Ω_{j+2}` (when `j + 2 ≤ k`) has the same memberships
(`mem_inter_patchBox_iff`), hence the same layer, for `Ω` and for `Ω_n ∩ B_n` (`2 r₀` at most the
torus side). If `W` contains a site outside `Ω_{j+1}` and `8|ι|ML^j ≤ ϱL^{j+1}`, the condition
`x ∉ Ω_{j+2}` holds on all of `W` (`IsDomainSequence.notMem_of_mem_torusBox`). -/
theorem layer_inter_patchBox_eq (hΩ : IsDomainSequence L N k M ϱ Ω) {A j : ℕ}
    {c x : ι → ZMod (towerSize L N k)} (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    (hx : x ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j)))) (hx' : j + 2 ≤ k → x ∉ Ω (j + 2)) :
    Multiscale.layer k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
        x = Multiscale.layer k Ω x :=
  Multiscale.layer_congr fun _ hn ↦ mem_inter_patchBox_iff hΩ h0 hx hx' hn

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The sets `Λ_{k-i}` read only the block**: if every fine site of the block of `y` has the
same membership in `Ω 0`, `Ω' 0` and the same layer, then `y ∈ Λ_{k-i}` for `Ω` iff for `Ω'`. -/
theorem mem_levelSites_congr {Ω' : ℕ → Finset (ι → ZMod (towerSize L N k))} {i : ℕ}
    {y : ι → ZMod (towerSize L N i)}
    (h : ∀ x, towerIndex L N k i x = y →
      (x ∈ Ω 0 ↔ x ∈ Ω' 0) ∧ Multiscale.layer k Ω x = Multiscale.layer k Ω' x) :
    y ∈ levelSites L N k Ω i ↔ y ∈ levelSites L N k Ω' i := by
  simp only [levelSites, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx0, hxl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h x rfl
    exact ⟨x, ⟨h1.1 hx0, h2.symm.trans hxl⟩, rfl⟩
  · rintro ⟨x, ⟨hx0, hxl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h x rfl
    exact ⟨x, ⟨h1.2 hx0, h2.trans hxl⟩, rfl⟩

omit [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The inner sites of level `i` read only the block** (as `mem_levelSites_congr`). -/
theorem mem_levelInnerSites_congr {Ω' : ℕ → Finset (ι → ZMod (towerSize L N k))} {i : ℕ}
    {y : ι → ZMod (towerSize L N i)}
    (h : ∀ x, towerIndex L N k i x = y →
      (x ∈ Ω 0 ↔ x ∈ Ω' 0) ∧ Multiscale.layer k Ω x = Multiscale.layer k Ω' x) :
    y ∈ levelInnerSites L N k Ω i ↔ y ∈ levelInnerSites L N k Ω' i := by
  simp only [levelInnerSites, mem_image, mem_filter]
  constructor
  · rintro ⟨x, ⟨hx0, hxl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h x rfl
    exact ⟨x, ⟨h1.1 hx0, by rw [← h2]; exact hxl⟩, rfl⟩
  · rintro ⟨x, ⟨hx0, hxl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := h x rfl
    exact ⟨x, ⟨h1.2 hx0, by rw [h2]; exact hxl⟩, rfl⟩

/-- **Retained bonds read only the blocks of their end points**: if every fine site of the blocks
of the two end points of `b` has the same membership in `Ω 0`, `Ω' 0` and the same layer, then
`b` is retained for `Ω` iff for `Ω'`. -/
theorem mem_retainedBonds_congr {Ω' : ℕ → Finset (ι → ZMod (towerSize L N k))}
    {i : Fin (k + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (h : ∀ x, (towerIndex L N k i x = b.site ∨
        towerIndex L N k i x = b.target (Pi.single · 1)) →
      (x ∈ Ω 0 ↔ x ∈ Ω' 0) ∧ Multiscale.layer k Ω x = Multiscale.layer k Ω' x) :
    b ∈ retainedBonds L N k Ω i ↔ b ∈ retainedBonds L N k Ω' i := by
  rw [mem_retainedBonds, mem_retainedBonds,
    mem_levelSites_congr (y := b.site) fun x hx ↦ h x (Or.inl hx),
    mem_levelSites_congr (y := b.target (Pi.single · 1)) fun x hx ↦ h x (Or.inr hx),
    mem_levelInnerSites_congr (y := b.site) fun x hx ↦ h x (Or.inl hx),
    mem_levelInnerSites_congr (y := b.target (Pi.single · 1)) fun x hx ↦ h x (Or.inr hx)]

/-- **Local and global retained bonds agree on the common box** (rs57 (2.12), the retained rows):
a bond of level `i` the blocks of whose end points lie in `W = c + [−4ML^j, 4ML^j)^ι` outside
`Ω_{j+2}` (when `j + 2 ≤ k`) is retained for `Ω_n ∩ B_n` iff it is retained for `Ω`. -/
theorem mem_retainedBonds_inter_patchBox_iff (hΩ : IsDomainSequence L N k M ϱ Ω) {A j : ℕ}
    {c : ι → ZMod (towerSize L N k)} (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    {i : Fin (k + 1)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hb : ∀ x, (towerIndex L N k i x = b.site ∨
        towerIndex L N k i x = b.target (Pi.single · 1)) →
      x ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
        (2 * (4 * (M * L ^ j))) ∧ (j + 2 ≤ k → x ∉ Ω (j + 2))) :
    b ∈ retainedBonds L N k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
        i ↔ b ∈ retainedBonds L N k Ω i :=
  mem_retainedBonds_congr fun x hx ↦
    ⟨mem_inter_patchBox_iff hΩ h0 (hb x hx).1 (hb x hx).2 (Nat.zero_le k),
      layer_inter_patchBox_eq hΩ h0 (hb x hx).1 (hb x hx).2⟩

/-- **The end-point blocks of a bond stay in the larger box** (rs57 (2.13)): if the block of side
`L^{k-i}` of the site of a bond `b` of level `i` meets `c + [−3R, 3R)^ι` and `2 L^{k-i} ≤ R`, the
blocks of both end points of `b` lie in `c + [−4R, 4R)^ι`. -/
theorem mem_torusBox_of_towerIndex_eq {i : ℕ} (hik : i ≤ k) {R : ℕ} (hR : 2 * L ^ (k - i) ≤ R)
    {c x₀ x : ι → ZMod (towerSize L N k)} {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hx₀ : x₀ ∈ torusBox (c - fun _ ↦ ((3 * R : ℕ) : ZMod (towerSize L N k))) (2 * (3 * R)))
    (hx₀b : towerIndex L N k i x₀ = b.site)
    (hx : towerIndex L N k i x = b.site ∨ towerIndex L N k i x = b.target (Pi.single · 1)) :
    x ∈ torusBox (c - fun _ ↦ ((4 * R : ℕ) : ZMod (towerSize L N k))) (2 * (4 * R)) := by
  have hT : towerSize L N k = L ^ (k - i) * towerSize L N i := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hik]
  rw [mem_torusBox_iff_val] at hx₀ ⊢
  simp only [Pi.sub_apply] at hx₀ ⊢
  intro ν
  have hc : c ν - ((4 * R : ℕ) : ZMod (towerSize L N k)) =
      c ν - ((3 * R : ℕ) : ZMod (towerSize L N k)) - (R : ZMod (towerSize L N k)) := by
    push_cast
    ring
  have key (t : ℕ) (ht : t ≤ 1)
      (h : towerIndex L N k i x ν = towerIndex L N k i x₀ ν + (t : ZMod (towerSize L N i))) :
      (x ν - (c ν - ((4 * R : ℕ) : ZMod (towerSize L N k)))).val < 2 * (4 * R) := by
    rw [hc]
    have h1 := val_sub_sub_lt_of_natCast_div_eq (u := x ν) (u₀ := x₀ ν) (R := R) hT
      (by omega) (hx₀ ν) h
    have h2 : (t + 1) * L ^ (k - i) ≤ 2 * L ^ (k - i) :=
      Nat.mul_le_mul_right (L ^ (k - i)) (by omega)
    omega
  rcases hx with hx | hx
  · exact key 0 (Nat.zero_le 1) (by rw [hx, hx₀b, Nat.cast_zero, add_zero])
  · by_cases hν : ν = b.dir
    · subst hν
      exact key 1 le_rfl (by rw [hx, hx₀b, Nat.cast_one]; simp [LatticeLink.target])
    · exact key 0 (Nat.zero_le 1) (by
        rw [hx, hx₀b, Nat.cast_zero, add_zero]
        simp [LatticeLink.target, Pi.single_eq_of_ne hν])

/-- **A box with a site outside `Ω_{j+1}` misses `Ω_{j+2}`** (rs57 §2.5, separation at level
`j + 1`): if `a + [0, s)^ι` contains a site outside `Ω_{j+1}` and `|ι| s ≤ ϱ L^{j+1}`, none of its
sites lies in `Ω_{j+2}` (`j + 2 ≤ k`). -/
theorem IsDomainSequence.notMem_of_mem_torusBox (hΩ : IsDomainSequence L N k M ϱ Ω) {j : ℕ}
    (hjk : j + 2 ≤ k) {a z x : ι → ZMod (towerSize L N k)} {s : ℕ} (hz : z ∈ torusBox a s)
    (hz' : z ∉ Ω (j + 1)) (hs : (Fintype.card ι * s : ℝ) ≤ ϱ * L ^ (j + 1))
    (hx : x ∈ torusBox a s) : x ∉ Ω (j + 2) := fun hx2 ↦ by
  have h1 := hΩ.separated (j + 1) (by omega) z hz' x hx2
  have h2 : ((cubeWallGraph ι (ZMod (towerSize L N k))).dist z x : ℝ) ≤ Fintype.card ι * s := by
    exact_mod_cast dist_le_of_mem_torusBox hz hx
  linarith

/-- **The retained rows on the inner box** (rs57 (2.12)–(2.13)): for `2L ≤ M`, a bond of level
`i ≥ k − j − 1` the block of whose site meets `V = c + [−3ML^j, 3ML^j)^ι` is retained for
`Ω_n ∩ B_n` iff it is retained for `Ω`, when `W = c + [−4ML^j, 4ML^j)^ι` contains a site outside
`Ω_{j+1}` and `8|ι|M ≤ ϱL` (`2 r₀` at most the torus side). -/
theorem mem_retainedBonds_inter_patchBox_iff_of_mem (hΩ : IsDomainSequence L N k M ϱ Ω)
    {A j : ℕ} {c z : ι → ZMod (towerSize L N k)} (h0 : 2 * patchRadius L M A j 0 ≤ towerSize L N k)
    (hz : z ∈ torusBox (c - fun _ ↦ ((4 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (4 * (M * L ^ j)))) (hz' : z ∉ Ω (j + 1))
    (hϱ : (8 * Fintype.card ι * M : ℝ) ≤ ϱ * L) (hM : 2 * L ≤ M) {i : Fin (k + 1)}
    (hi : k - i ≤ j + 1) {b : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    {x₀ : ι → ZMod (towerSize L N k)}
    (hx₀ : x₀ ∈ torusBox (c - fun _ ↦ ((3 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
      (2 * (3 * (M * L ^ j)))) (hx₀b : towerIndex L N k i x₀ = b.site) :
    b ∈ retainedBonds L N k (fun n ↦ Ω n ∩ torusBox
      (c - fun _ ↦ (patchRadius L M A j n : ZMod (towerSize L N k))) (2 * patchRadius L M A j n))
        i ↔ b ∈ retainedBonds L N k Ω i := by
  have hR : 2 * L ^ (k - i) ≤ M * L ^ j :=
    calc 2 * L ^ (k - i) ≤ 2 * L ^ (j + 1) :=
          Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (NeZero.pos L) hi)
      _ = 2 * L * L ^ j := by ring
      _ ≤ M * L ^ j := Nat.mul_le_mul_right _ hM
  have hs : (Fintype.card ι * ((2 * (4 * (M * L ^ j)) : ℕ) : ℝ)) ≤ ϱ * L ^ (j + 1) :=
    calc (Fintype.card ι * ((2 * (4 * (M * L ^ j)) : ℕ) : ℝ))
        = (8 * Fintype.card ι * M) * (L : ℝ) ^ j := by push_cast; ring
      _ ≤ (ϱ * L) * (L : ℝ) ^ j := mul_le_mul_of_nonneg_right hϱ (by positivity)
      _ = ϱ * L ^ (j + 1) := by ring
  refine mem_retainedBonds_inter_patchBox_iff hΩ h0 fun x hx ↦ ?_
  have hxW := mem_torusBox_of_towerIndex_eq (Nat.lt_succ_iff.1 i.2) hR hx₀ hx₀b hx
  exact ⟨hxW, fun hjk ↦ hΩ.notMem_of_mem_torusBox hjk hz hz' hs hxW⟩

end Localisation

/-! ### The inserted cube of p. 412 -/

section Parent

variable {N M : ℕ} [NeZero N] {ϱ : ℝ}

/-- **The flat two-block domain sequence of rs62 (2.1)**: on the torus `(ℤ/2N)⁴` of a tower of
depth one with `L = 2`, `Ω₀` the torus and `Ω₁ = A ∪ B`, `A = [2M, 4M)⁴`,
`B = [4M, 6M) × [0, 2M)³`, two big blocks of side `ML = 2M` (`M ∣ N`, `4M ≤ N`); a domain
sequence for every separation `ϱ` (the only separation condition has `Ω₀ᶜ = ∅`). -/
theorem isDomainSequence_parentCounterexample (hMN : M ∣ N) (hN : 4 * M ≤ N) :
    IsDomainSequence 2 N 1 M ϱ (fun j ↦ if j = 0 then univ else if j = 1 then
      torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
        torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
          (2 * M) else ∅) where
  antitone j hj := by
    obtain rfl : j = 0 := by omega
    simp
  cubes j hj x y hxy hx := by
    have hn : towerSize 2 N 1 = 2 * N := rfl
    have hN0 := NeZero.pos N
    have hP : M * 2 ^ 1 ∣ towerSize 2 N 1 := by
      rw [hn, pow_one, mul_comm M]
      exact Nat.mul_dvd_mul_left 2 hMN
    have hs : M * 2 ^ 1 ∣ 2 * M := ⟨1, by ring⟩
    have hval (X : ℤ) (h0 : 0 ≤ X) (h1 : X < 2 * N) (hX : ((M * 2 ^ 1 : ℕ) : ℤ) ∣ X) :
        M * 2 ^ 1 ∣ (X : ZMod (towerSize 2 N 1)).val := by
      have hv := ZMod.val_intCast (n := towerSize 2 N 1) X
      rw [Int.emod_eq_of_lt h0 (by rw [hn]; push_cast; exact h1)] at hv
      exact Int.natCast_dvd_natCast.1 (by rw [hv]; exact hX)
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hj with rfl | rfl
    · simp
    · simp only [one_ne_zero, ↓reduceIte, mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (mem_torusBox_of_val_div_eq hP
          (fun _ ↦ hval _ (by omega) (by omega) ⟨1, by push_cast; ring⟩) hs hx hxy)
      · refine Or.inr (mem_torusBox_of_val_div_eq hP (fun ν ↦ ?_) hs hx hxy)
        split_ifs
        · exact hval _ (by omega) (by omega) ⟨2, by push_cast; ring⟩
        · exact hval 0 le_rfl (by omega) (dvd_zero _)
  separated j hj x hx := by
    obtain rfl : j = 0 := by omega
    simp at hx

/-- **A parent whose inserted cube reaches `z` is far from the root** (rs62 §2.2–2.3, the step of
`not_forall_exists_support_subset_eq_one_on_torusBox`): on `(ℤ/n)⁴` with `32M ≤ n`, if the block
corner `p + ε` (`ε_ν ∈ {0, −2M}`) of a cube centred at `p` lies in `A ∪ B` (the domains of
`isDomainSequence_parentCounterexample`) and `p + [−6M, 6M)⁴` contains
`z = (−2M − 1, −M, −M, −M)`, then every site of the cube `p + [−2M, 2M)⁴` is at `ℓ¹` torus
distance at least `4M` from `c = (−M)⁴`: the corner lies in `A`. -/
theorem le_torusNatDist_parentCounterexample {n : ℕ} [NeZero n] (hn : 32 * M ≤ n)
    {p ε x : Fin 4 → ZMod n}
    (hq : p + ε ∈ torusBox (fun _ ↦ ((2 * M : ℤ) : ZMod n)) (2 * M) ∪
      torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod n)) (2 * M))
    (hε : ∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 : ℕ) : ZMod n))
    (hz : (fun ν : Fin 4 ↦ ((if ν = 0 then -(2 * M) - 1 else -M : ℤ) : ZMod n)) ∈
      torusBox (p - fun _ ↦ ((3 * (M * 2) : ℕ) : ZMod n)) (6 * (M * 2)))
    (hx : x ∈ torusBox (p - fun _ ↦ ((M * 2 : ℕ) : ZMod n)) (2 * (M * 2))) :
    4 * M ≤ Multiscale.torusNatDist (fun _ ↦ ((-M : ℤ) : ZMod n)) x := by
  have hp (ν : Fin 4) {Q : ℤ} (hQ : (p + ε) ν = Q) :
      ∃ E : ℤ, (E = 0 ∨ E = 2 * M) ∧ p ν = ((Q + E : ℤ) : ZMod n) := by
    rcases hε ν with h | h
    · refine ⟨0, Or.inl rfl, ?_⟩
      rw [Pi.add_apply, h, add_zero] at hQ
      rw [hQ, add_zero]
    · refine ⟨2 * M, Or.inr rfl, ?_⟩
      rw [Pi.add_apply, h, ← sub_eq_add_neg, sub_eq_iff_eq_add] at hQ
      rw [hQ]
      push_cast
      ring
  rcases mem_union.1 hq with hA | hB
  · have hcoord (ν : Fin 4) : M ≤ (((-M : ℤ) : ZMod n) - x ν).valMinAbs.natAbs := by
      obtain ⟨t, ht, hQ⟩ := exists_intCast_eq_of_mem_torusBox hA ν rfl
      obtain ⟨E, hE, hpν⟩ := hp ν hQ
      obtain ⟨s, hs, hxν⟩ := exists_intCast_eq_of_mem_torusBox hx ν
        (A := 2 * M + t + E - 2 * M) (by simp only [Pi.sub_apply, hpν]; push_cast; ring)
      rw [natAbs_valMinAbs_eq_of_eq_intCast (X := -M - (2 * M + t + E - 2 * M + s))
        (by rw [hxν]; push_cast; ring) (by omega) (by omega)]
      omega
    simp only [Multiscale.torusNatDist, Fin.sum_univ_four]
    have h0 := hcoord 0
    have h1 := hcoord 1
    have h2 := hcoord 2
    have h3 := hcoord 3
    omega
  · exfalso
    obtain ⟨t, ht, hQ⟩ := exists_intCast_eq_of_mem_torusBox hB 0 (A := 4 * M) (by simp)
    obtain ⟨E, hE, hpν⟩ := hp 0 hQ
    have h := (val_sub_lt_iff_of_eq_intCast (X := -(2 * M) - 1)
      (A := 4 * M + t + E - 3 * (M * 2)) (by simp)
      (by simp only [Pi.sub_apply, hpν]; push_cast; ring) (by omega) (by omega)).1
      (mem_torusBox_iff_val.1 hz 0)
    omega

/-- **The inserted cube of CMP 99b p. 412 as printed is false** (rs62 §2). For a root `□ ∈ 𝒟₀`
(centre `c`, `M ∣ c`, union of the blocks `c + ε + [0, M)⁴`, `ε_ν ∈ {0, −M}`, one of them in
`B⁰(Λ₀)`, `levelSites`) whose enlargement `□̃ = c + [−2M, 2M)⁴` meets a cube of `𝒟₁` (centre `q`,
`2M ∣ q`, a block `q + ε + [0, 2M)⁴` in `B¹(Λ₁)`, cube `q + [−2M, 2M)⁴`), the source takes a
cube of `𝒟₁`, centre `p`, closest to `c` in the `ℓ¹` set distance (`torusNatDist`; CMP 96
p. 223), inserts `□₀ = □̃₁² = p + [−6M, 6M)⁴` and asserts that the inserted cutoff `h'_{□₀}`,
supported in `□₀`, equals one on `□̃` (before (3.97)). With `d = 4`, `L = 2`, depth one,
`M ∣ N`, `16M ≤ N` and every separation `ϱ`, this fails: for the domains
`isDomainSequence_parentCounterexample` and `c = (−M)⁴` (`□̃` meets the cube of `(2M)⁴` at `0`),
no function supported in `□₀` equals one on `□̃`, for any closest parent: `□₀` misses
`z = (−2M − 1, −M, −M, −M) ∈ □̃`, since a parent whose `□₀` contains `z` is at distance `≥ 4M`
(`le_torusNatDist_parentCounterexample`) while the parent `(4M, 0, 0, 0)` is at distance `3M`. -/
theorem not_forall_exists_support_subset_eq_one_on_torusBox (hM : 0 < M) (hMN : M ∣ N)
    (hN : 16 * M ≤ N) :
    ¬ ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)), IsDomainSequence 2 N 1 M ϱ Ω →
      ∀ c : Fin 4 → ZMod (towerSize 2 N 1), (∀ ν, M ∣ (c ν).val) →
      (∃ ε : Fin 4 → ZMod (towerSize 2 N 1), (∀ ν, ε ν = 0 ∨ ε ν = -(M : ZMod (towerSize 2 N 1))) ∧
        torusBox (c + ε) M ⊆ univ.filter fun x ↦ towerIndex 2 N 1 1 x ∈ levelSites 2 N 1 Ω 1) →
      (∃ q : Fin 4 → ZMod (towerSize 2 N 1), ((∀ ν, M * 2 ∣ (q ν).val) ∧
        ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (q + ε) (M * 2) ⊆
            univ.filter fun x ↦ towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0) ∧
        (torusBox (c - fun _ ↦ ((2 * M : ℕ) : ZMod (towerSize 2 N 1))) (4 * M) ∩
          torusBox (q - fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) (2 * (M * 2))).Nonempty) →
      ∀ p : Fin 4 → ZMod (towerSize 2 N 1), ((∀ ν, M * 2 ∣ (p ν).val) ∧
        ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (p + ε) (M * 2) ⊆
            univ.filter fun x ↦ towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0) →
      (∃ x ∈ torusBox (p - fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) (2 * (M * 2)),
        ∀ q : Fin 4 → ZMod (towerSize 2 N 1), ((∀ ν, M * 2 ∣ (q ν).val) ∧
        ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (q + ε) (M * 2) ⊆
            univ.filter fun x ↦ towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0) →
          ∀ y ∈ torusBox (q - fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) (2 * (M * 2)),
            Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) →
      ∃ h : (Fin 4 → ZMod (towerSize 2 N 1)) → ℝ,
        Function.support h ⊆
          ↑(torusBox (p - fun _ ↦ ((3 * (M * 2) : ℕ) : ZMod (towerSize 2 N 1))) (6 * (M * 2))) ∧
        ∀ x ∈ torusBox (c - fun _ ↦ ((2 * M : ℕ) : ZMod (towerSize 2 N 1))) (4 * M), h x = 1 := by
  intro h
  have hn : towerSize 2 N 1 = 2 * N := rfl
  have hn32 : 32 * M ≤ towerSize 2 N 1 := by rw [hn]; omega
  obtain ⟨Ω, hΩdef⟩ : ∃ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)),
      Ω = fun j ↦ if j = 0 then univ
      else if j = 1 then torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
        torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
          (2 * M)
      else ∅ := ⟨_, rfl⟩
  have hΩ : IsDomainSequence 2 N 1 M ϱ Ω :=
    hΩdef ▸ isDomainSequence_parentCounterexample hMN (by omega)
  have hΩ0 : Ω 0 = univ := by rw [hΩdef]; simp
  have hΩ1 : Ω 1 = torusBox (fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) (2 * M) ∪
      torusBox (fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1)))
        (2 * M) := by
    rw [hΩdef]; simp
  have hlay0 (x : Fin 4 → ZMod (towerSize 2 N 1)) :
      towerIndex 2 N 1 1 x ∈ levelSites 2 N 1 Ω 1 ↔ x ∉ Ω 1 := by
    rw [mem_levelSites_towerIndex_iff hΩ le_rfl,
      hΩ.mem_iff_le_layer le_rfl (hΩ0 ▸ mem_univ x), hΩ0]
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨mem_univ x, by omega⟩
  have hlay1 (x : Fin 4 → ZMod (towerSize 2 N 1)) :
      towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0 ↔ x ∈ Ω 1 := by
    rw [mem_levelSites_towerIndex_iff hΩ (Nat.zero_le 1),
      hΩ.mem_iff_le_layer le_rfl (hΩ0 ▸ mem_univ x), hΩ0]
    have := Multiscale.layer_le 1 Ω x
    constructor
    · rintro ⟨-, h⟩; omega
    · intro h; exact ⟨mem_univ x, by omega⟩
  have hval (X : ℤ) (h0 : 0 ≤ X) (h1 : X < 32 * M) :
      (((X : ℤ) : ZMod (towerSize 2 N 1)).val : ℤ) = X := by
    rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 (by omega)]
  -- the root `c = (-M)⁴` of `𝒟₀`
  have hcdiv : ∀ ν, M ∣ ((fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) ν).val := fun ν ↦ by
    have hv := ZMod.val_intCast (n := towerSize 2 N 1) (-M)
    rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at hv
    have hd : (M : ℤ) ∣ -M + (towerSize 2 N 1 : ℤ) := by
      rw [hn]
      push_cast
      exact dvd_add (dvd_neg.2 dvd_rfl) (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.2 hMN) 2)
    exact Int.natCast_dvd_natCast.1 (by rw [hv]; exact hd)
  have hcroot : torusBox ((fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) + 0) M ⊆
      univ.filter fun x ↦ towerIndex 2 N 1 1 x ∈ levelSites 2 N 1 Ω 1 := fun x hx ↦ by
    refine mem_filter.2 ⟨mem_univ x, (hlay0 x).2 fun hxΩ ↦ ?_⟩
    rw [hΩ1, mem_union] at hxΩ
    obtain ⟨t, ht, hx0⟩ := exists_intCast_eq_of_mem_torusBox hx 0 (A := -M) (by simp)
    rcases hxΩ with hA | hB
    · have := (val_sub_lt_iff_of_eq_intCast hx0 (A := 2 * M) rfl (by omega) (by omega)).1
        (mem_torusBox_iff_val.1 hA 0)
      omega
    · have := (val_sub_lt_iff_of_eq_intCast hx0 (A := 4 * M) (by simp) (by omega) (by omega)).1
        (mem_torusBox_iff_val.1 hB 0)
      omega
  -- the two parents `a = (2M)⁴` and `b = (4M, 0, 0, 0)` of `𝒟₁`
  have hDa : (∀ ν, M * 2 ∣ ((fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) ν).val) ∧
      torusBox ((fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) + 0) (M * 2) ⊆
        univ.filter fun x ↦ towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0 := by
    refine ⟨fun ν ↦ Int.natCast_dvd_natCast.1 ?_, fun x hx ↦ ?_⟩
    · rw [hval _ (by omega) (by omega)]
      exact ⟨1, by push_cast; ring⟩
    · rw [add_zero, Nat.mul_comm M 2] at hx
      exact mem_filter.2 ⟨mem_univ x, (hlay1 x).2 (hΩ1 ▸ mem_union_left _ hx)⟩
  have hDb : (∀ ν, M * 2 ∣
      ((fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1))) ν).val) ∧
      torusBox ((fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1))) + 0)
        (M * 2) ⊆
        univ.filter fun x ↦ towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0 := by
    refine ⟨fun ν ↦ Int.natCast_dvd_natCast.1 ?_, fun x hx ↦ ?_⟩
    · rw [hval _ (by split_ifs <;> omega) (by split_ifs <;> omega)]
      split_ifs
      · exact ⟨2, by push_cast; ring⟩
      · exact dvd_zero _
    · rw [add_zero, Nat.mul_comm M 2] at hx
      exact mem_filter.2 ⟨mem_univ x, (hlay1 x).2 (hΩ1 ▸ mem_union_right _ hx)⟩
  -- the site `0` is in `□̃` and in the cube of `a`
  have h0c : (0 : Fin 4 → ZMod (towerSize 2 N 1)) ∈
      torusBox ((fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) -
        fun _ ↦ ((2 * M : ℕ) : ZMod (towerSize 2 N 1))) (4 * M) :=
    mem_torusBox_iff_val.2 fun ν ↦ (val_sub_lt_iff_of_eq_intCast (X := 0) (A := -M - 2 * M)
      (by simp) (by simp only [Pi.sub_apply]; push_cast; ring) (by omega) (by omega)).2
        ⟨by omega, by omega⟩
  have h0a : (0 : Fin 4 → ZMod (towerSize 2 N 1)) ∈
      torusBox ((fun _ : Fin 4 ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1))) -
      fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) (2 * (M * 2)) :=
    mem_torusBox_iff_val.2 fun ν ↦ (val_sub_lt_iff_of_eq_intCast (X := 0) (A := 2 * M - M * 2)
      (by simp) (by simp only [Pi.sub_apply]; push_cast; ring) (by omega) (by omega)).2
        ⟨by omega, by omega⟩
  -- the site `x* = (2M, -M, -M, -M)` is in the cube of `b`, at distance `3M` from `c`
  have hxb : (fun ν : Fin 4 ↦ ((if ν = 0 then 2 * M else -M : ℤ) : ZMod (towerSize 2 N 1))) ∈
      torusBox ((fun ν : Fin 4 ↦ ((if ν = 0 then 4 * M else 0 : ℤ) : ZMod (towerSize 2 N 1))) -
        fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) (2 * (M * 2)) := by
    refine mem_torusBox_iff_val.2 fun ν ↦ ?_
    rcases eq_or_ne ν 0 with rfl | hν
    · exact (val_sub_lt_iff_of_eq_intCast (X := 2 * M) (A := 4 * M - M * 2) (by simp)
        (by simp only [Pi.sub_apply]; push_cast; simp) (by omega) (by omega)).2
          ⟨by omega, by omega⟩
    · exact (val_sub_lt_iff_of_eq_intCast (X := -M) (A := 0 - M * 2) (by simp [hν])
        (by simp only [Pi.sub_apply]; push_cast; simp [hν]) (by omega) (by omega)).2
          ⟨by omega, by omega⟩
  have hdb : Multiscale.torusNatDist (fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1)))
      (fun ν : Fin 4 ↦ ((if ν = 0 then 2 * M else -M : ℤ) : ZMod (towerSize 2 N 1))) ≤ 3 * M := by
    have hcoord (ν : Fin 4) : (((-M : ℤ) : ZMod (towerSize 2 N 1)) -
        ((if ν = 0 then 2 * M else -M : ℤ) : ZMod (towerSize 2 N 1))).valMinAbs.natAbs =
          (-M - (if ν = 0 then 2 * M else -M : ℤ)).natAbs :=
      natAbs_valMinAbs_eq_of_eq_intCast (by push_cast; rfl) (by split_ifs <;> omega)
        (by split_ifs <;> omega)
    simp only [Multiscale.torusNatDist, Fin.sum_univ_four, hcoord]
    simp
    omega
  -- a closest parent exists (finite minimisation)
  classical
  obtain ⟨⟨p, x⟩, hpx, hmin⟩ :=
    (univ.filter fun q : (Fin 4 → ZMod (towerSize 2 N 1)) × (Fin 4 → ZMod (towerSize 2 N 1)) ↦
      ((∀ ν, M * 2 ∣ (q.1 ν).val) ∧ ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (q.1 + ε) (M * 2) ⊆
            univ.filter fun x ↦ towerIndex 2 N 1 0 x ∈ levelSites 2 N 1 Ω 0) ∧
        q.2 ∈ torusBox (q.1 - fun _ ↦ ((M * 2 : ℕ) : ZMod (towerSize 2 N 1)))
          (2 * (M * 2))).exists_min_image
      (fun q ↦ Multiscale.torusNatDist (fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) q.2)
      ⟨(fun _ ↦ ((2 * M : ℤ) : ZMod (towerSize 2 N 1)), 0),
        mem_filter.2 ⟨mem_univ _, ⟨hDa.1, 0, fun _ ↦ Or.inl rfl, hDa.2⟩, h0a⟩⟩
  obtain ⟨-, hDp, hxp⟩ := mem_filter.1 hpx
  obtain ⟨g, hg, hg1⟩ := h Ω hΩ _ hcdiv ⟨0, fun _ ↦ Or.inl rfl, hcroot⟩
    ⟨_, ⟨hDa.1, 0, fun _ ↦ Or.inl rfl, hDa.2⟩, 0, mem_inter.2 ⟨h0c, h0a⟩⟩ p hDp
    ⟨x, hxp, fun q hq y hy ↦ hmin (q, y) (mem_filter.2 ⟨mem_univ _, hq, hy⟩)⟩
  -- the site `z = (-2M - 1, -M, -M, -M)` of `□̃` is outside `□₀`
  have hzc : (fun ν : Fin 4 ↦ ((if ν = 0 then -(2 * M) - 1 else -M : ℤ) : ZMod (towerSize 2 N 1))) ∈
      torusBox ((fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) -
        fun _ ↦ ((2 * M : ℕ) : ZMod (towerSize 2 N 1))) (4 * M) := by
    refine mem_torusBox_iff_val.2 fun ν ↦ ?_
    rcases eq_or_ne ν 0 with rfl | hν
    · exact (val_sub_lt_iff_of_eq_intCast (X := -(2 * M) - 1) (A := -M - 2 * M) (by simp)
        (by simp only [Pi.sub_apply]; push_cast; ring) (by omega) (by omega)).2
          ⟨by omega, by omega⟩
    · exact (val_sub_lt_iff_of_eq_intCast (X := -M) (A := -M - 2 * M) (by simp [hν])
        (by simp only [Pi.sub_apply]; push_cast; ring) (by omega) (by omega)).2
          ⟨by omega, by omega⟩
  have hz : (fun ν : Fin 4 ↦ ((if ν = 0 then -(2 * M) - 1 else -M : ℤ) : ZMod (towerSize 2 N 1))) ∈
      torusBox (p - fun _ ↦ ((3 * (M * 2) : ℕ) : ZMod (towerSize 2 N 1))) (6 * (M * 2)) :=
    hg (by rw [Function.mem_support, hg1 _ hzc]; exact one_ne_zero)
  obtain ⟨-, ε, hε, hblock⟩ := hDp
  have hq : p + ε ∈ Ω 1 := (hlay1 _).1 (mem_filter.1 (hblock (mem_torusBox_iff_val.2 fun ν ↦ by
    rw [sub_self, ZMod.val_zero]; omega))).2
  rw [hΩ1] at hq
  have h4 : 4 * M ≤
      Multiscale.torusNatDist (fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) x :=
    le_torusNatDist_parentCounterexample hn32 hq hε hz hxp
  have h3 : Multiscale.torusNatDist (fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1))) x ≤
      Multiscale.torusNatDist (fun _ : Fin 4 ↦ ((-M : ℤ) : ZMod (towerSize 2 N 1)))
        (fun ν : Fin 4 ↦ ((if ν = 0 then 2 * M else -M : ℤ) : ZMod (towerSize 2 N 1))) :=
    hmin (_, _) (mem_filter.2 ⟨mem_univ _, ⟨hDb.1, 0, fun _ ↦ Or.inl rfl, hDb.2⟩, hxb⟩)
  omega

/-- **The corrected inserted cube of CMP 99b p. 412** (rs62 (3.13)–(3.14)), at level `j` of a tower
of depth `k > j` with `L = 2`, `|ι| ≤ 4`, `M ∣ N`, `6M ≤ N`, root radius `m = M 2^j ≥ 5`. For the
data of `not_forall_exists_support_subset_eq_one_on_torusBox` at level `j` (a root `□ ∈ 𝒟_j`,
centre `c`, `m ∣ c`, whose `□̃ = c + [−2m, 2m)^ι` meets a cube of `𝒟_{j+1}`, and EVERY cube of
`𝒟_{j+1}`, centre `p`, closest to `c` in the `ℓ¹` set distance), `|c − p|∞ ≤ 5m`; hence
`c + [−r, r)^ι ⊆ p + [−(r + 5m), r + 5m)^ι` and, for `r ≤ m`, inside the inserted cube
`□₀ = p + [−6m, 6m)^ι` (coordinate margin `m − r`; rs62 (3.14) is `r = 7m/8`). The printed `□̃ ⊆`
support fails (`not_forall_exists_support_subset_eq_one_on_torusBox`); the root's own cube fits. -/
theorem torusSupDist_le_and_torusBox_subset_of_closest {ι : Type*} [Fintype ι] [LinearOrder ι]
    {k j : ℕ} (hι : Fintype.card ι ≤ 4) (hjk : j + 1 ≤ k) (hMN : M ∣ N) (hN : 6 * M ≤ N)
    (hM : 5 ≤ M * 2 ^ j) :
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize 2 N k)), IsDomainSequence 2 N k M ϱ Ω →
      ∀ c : ι → ZMod (towerSize 2 N k), (∀ ν, M * 2 ^ j ∣ (c ν).val) →
      (∃ ε : ι → ZMod (towerSize 2 N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ j : ℕ) : ZMod (towerSize 2 N k))) ∧
        torusBox (c + ε) (M * 2 ^ j) ⊆
          univ.filter fun x ↦ towerIndex 2 N k (k - j) x ∈ levelSites 2 N k Ω (k - j)) →
      (∃ q : ι → ZMod (towerSize 2 N k), ((∀ ν, M * 2 ^ j * 2 ∣ (q ν).val) ∧
        ∃ ε : ι → ZMod (towerSize 2 N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ j * 2 : ℕ) : ZMod (towerSize 2 N k))) ∧
          torusBox (q + ε) (M * 2 ^ j * 2) ⊆ univ.filter fun x ↦
            towerIndex 2 N k (k - (j + 1)) x ∈ levelSites 2 N k Ω (k - (j + 1))) ∧
        (torusBox (c - fun _ ↦ ((2 * (M * 2 ^ j) : ℕ) : ZMod (towerSize 2 N k)))
            (4 * (M * 2 ^ j)) ∩
          torusBox (q - fun _ ↦ ((M * 2 ^ j * 2 : ℕ) : ZMod (towerSize 2 N k)))
            (2 * (M * 2 ^ j * 2))).Nonempty) →
      ∀ p : ι → ZMod (towerSize 2 N k), ((∀ ν, M * 2 ^ j * 2 ∣ (p ν).val) ∧
        ∃ ε : ι → ZMod (towerSize 2 N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ j * 2 : ℕ) : ZMod (towerSize 2 N k))) ∧
          torusBox (p + ε) (M * 2 ^ j * 2) ⊆ univ.filter fun x ↦
            towerIndex 2 N k (k - (j + 1)) x ∈ levelSites 2 N k Ω (k - (j + 1))) →
      (∃ x ∈ torusBox (p - fun _ ↦ ((M * 2 ^ j * 2 : ℕ) : ZMod (towerSize 2 N k)))
          (2 * (M * 2 ^ j * 2)),
        ∀ q : ι → ZMod (towerSize 2 N k), ((∀ ν, M * 2 ^ j * 2 ∣ (q ν).val) ∧
        ∃ ε : ι → ZMod (towerSize 2 N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ j * 2 : ℕ) : ZMod (towerSize 2 N k))) ∧
          torusBox (q + ε) (M * 2 ^ j * 2) ⊆ univ.filter fun x ↦
            towerIndex 2 N k (k - (j + 1)) x ∈ levelSites 2 N k Ω (k - (j + 1))) →
          ∀ y ∈ torusBox (q - fun _ ↦ ((M * 2 ^ j * 2 : ℕ) : ZMod (towerSize 2 N k)))
            (2 * (M * 2 ^ j * 2)),
            Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) →
      ZMod.torusSupDist c p ≤ 5 * (M * 2 ^ j) ∧
        ∀ r ≤ M * 2 ^ j, torusBox (c - fun _ ↦ (r : ZMod (towerSize 2 N k))) (2 * r) ⊆
          torusBox (p - fun _ ↦ ((r + 5 * (M * 2 ^ j) : ℕ) : ZMod (towerSize 2 N k)))
            (2 * (r + 5 * (M * 2 ^ j))) ∧
          torusBox (c - fun _ ↦ (r : ZMod (towerSize 2 N k))) (2 * r) ⊆
            torusBox (p - fun _ ↦ ((3 * (M * 2 ^ j * 2) : ℕ) : ZMod (towerSize 2 N k)))
              (6 * (M * 2 ^ j * 2)) := by
  rintro Ω - c hc - ⟨q, hqc, hcq⟩ p ⟨hp, -⟩ ⟨x, hx, hxq⟩
  have hmn : 2 * (M * 2 ^ j) ∣ towerSize 2 N k := by
    rw [towerSize_eq, show 2 * (M * 2 ^ j) = 2 ^ (j + 1) * M by ring]
    exact mul_dvd_mul (pow_dvd_pow 2 hjk) hMN
  have hn : 12 * (M * 2 ^ j) ≤ towerSize 2 N k := by
    rw [towerSize_eq, show 12 * (M * 2 ^ j) = 2 ^ (j + 1) * (6 * M) by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) hjk) hN
  have hD := torusSupDist_le_of_forall_torusNatDist_le hι hM hmn (by omega) hc hqc.1 hp hcq hx
    (hxq q hqc)
  refine ⟨hD, fun r hr ↦ ⟨torusBox_sub_subset_of_torusSupDist_le hD le_rfl (by omega), ?_⟩⟩
  have h := (torusBox_sub_subset_of_torusSupDist_le hD le_rfl (by omega)).trans
    (torusBox_sub_subset (r := 3 * (M * 2 ^ j * 2)) (r' := r + 5 * (M * 2 ^ j)) (by omega)
      (by omega) p)
  rwa [show 2 * (3 * (M * 2 ^ j * 2)) = 6 * (M * 2 ^ j * 2) by ring] at h

/-- **The shared geometric premises of `torusSupDist_le_and_torusBox_subset_of_closest` are
satisfiable** (at `j = 0`, depth one, `ι = Fin 4`, every `M ≥ 1` with `M ∣ N`, `16M ≤ N`): the
domain sequence, the root, the meeting cube and a closest parent, those of the negated printed
sentence `not_forall_exists_support_subset_eq_one_on_torusBox`, are met by the domains
`isDomainSequence_parentCounterexample`. The remaining premise `5 ≤ M 2^j` of that theorem holds
at `j = 0` iff `M ≥ 5`, so all its premises are met for `M ≥ 5` (RV4 F5). There rs62 §2.2
selects the parent `(4M, 0, 0, 0)` of `c = (−M)⁴`, at sup distance `5M`, so `5m` is sharp; that
selection is not formalised (row CMP99b-p412). -/
theorem not_forall_false_of_closest_parent (hM : 0 < M) (hMN : M ∣ N) (hN : 16 * M ≤ N) :
    ¬ ∀ Ω : ℕ → Finset (Fin 4 → ZMod (towerSize 2 N 1)), IsDomainSequence 2 N 1 M ϱ Ω →
      ∀ c : Fin 4 → ZMod (towerSize 2 N 1), (∀ ν, M * 2 ^ 0 ∣ (c ν).val) →
      (∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ 0 : ℕ) : ZMod (towerSize 2 N 1))) ∧
        torusBox (c + ε) (M * 2 ^ 0) ⊆
          univ.filter fun x ↦ towerIndex 2 N 1 (1 - 0) x ∈ levelSites 2 N 1 Ω (1 - 0)) →
      (∃ q : Fin 4 → ZMod (towerSize 2 N 1), ((∀ ν, M * 2 ^ 0 * 2 ∣ (q ν).val) ∧
        ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ 0 * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (q + ε) (M * 2 ^ 0 * 2) ⊆ univ.filter fun x ↦
            towerIndex 2 N 1 (1 - (0 + 1)) x ∈ levelSites 2 N 1 Ω (1 - (0 + 1))) ∧
        (torusBox (c - fun _ ↦ ((2 * (M * 2 ^ 0) : ℕ) : ZMod (towerSize 2 N 1)))
            (4 * (M * 2 ^ 0)) ∩
          torusBox (q - fun _ ↦ ((M * 2 ^ 0 * 2 : ℕ) : ZMod (towerSize 2 N 1)))
            (2 * (M * 2 ^ 0 * 2))).Nonempty) →
      ∀ p : Fin 4 → ZMod (towerSize 2 N 1), ((∀ ν, M * 2 ^ 0 * 2 ∣ (p ν).val) ∧
        ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ 0 * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (p + ε) (M * 2 ^ 0 * 2) ⊆ univ.filter fun x ↦
            towerIndex 2 N 1 (1 - (0 + 1)) x ∈ levelSites 2 N 1 Ω (1 - (0 + 1))) →
      (∃ x ∈ torusBox (p - fun _ ↦ ((M * 2 ^ 0 * 2 : ℕ) : ZMod (towerSize 2 N 1)))
          (2 * (M * 2 ^ 0 * 2)),
        ∀ q : Fin 4 → ZMod (towerSize 2 N 1), ((∀ ν, M * 2 ^ 0 * 2 ∣ (q ν).val) ∧
        ∃ ε : Fin 4 → ZMod (towerSize 2 N 1),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * 2 ^ 0 * 2 : ℕ) : ZMod (towerSize 2 N 1))) ∧
          torusBox (q + ε) (M * 2 ^ 0 * 2) ⊆ univ.filter fun x ↦
            towerIndex 2 N 1 (1 - (0 + 1)) x ∈ levelSites 2 N 1 Ω (1 - (0 + 1))) →
          ∀ y ∈ torusBox (q - fun _ ↦ ((M * 2 ^ 0 * 2 : ℕ) : ZMod (towerSize 2 N 1)))
            (2 * (M * 2 ^ 0 * 2)),
            Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) →
      False := by
  intro H
  simp only [pow_zero, mul_one, Nat.sub_zero] at H
  exact not_forall_exists_support_subset_eq_one_on_torusBox (ϱ := ϱ) hM hMN hN
    fun Ω hΩ c hc hroot hq p hp hx ↦ (H Ω hΩ c hc hroot hq p hp hx).elim

/-- **The nearest-set parent estimate of rs62 (3.1) on the tower**, every scale `L` and every
`d = |ι|`, at level `j` of a tower of depth `k > j`, `M ∣ N`, `6M ≤ N`, root radius
`m = M L^j > d`. For the data of `not_forall_exists_support_subset_eq_one_on_torusBox` at scale
`L` (a root `□ ∈ 𝒟_j`, centre `c`, `m ∣ c`, whose `□̃ = c + [−2m, 2m)^ι` meets a cube of
`𝒟_{j+1}`, and EVERY cube of `𝒟_{j+1}`, centre `p`, closest to `c` in the `ℓ¹` set distance),
`|c − p|∞ ≤ (L + d)m`; hence `c + [−r, r)^ι ⊆ p + [−(r + (L + d)m), r + (L + d)m)^ι` and, once
`r + (L + d)m ≤ 3mL`, inside the inserted cube `□₀ = p + [−3mL, 3mL)^ι` (rs62 (3.2)–(3.3):
coordinate margin `(2L − d)m − r`). At `L = 2` its hypotheses are those of
`torusSupDist_le_and_torusBox_subset_of_closest`, met by `not_forall_false_of_closest_parent`.
`m > d` absorbs the `+ d` of the half-open cubes; some such bound is forced (at `L = 2`, `d = 4`,
`m ≤ 4` the worst case exceeds `6m`: enumeration, row CMP99b-p412, not formalised). -/
theorem torusSupDist_le_add_card_mul_and_torusBox_subset_of_closest {ι : Type*} [Fintype ι]
    [LinearOrder ι] {L k j : ℕ} [NeZero L] (hjk : j + 1 ≤ k) (hMN : M ∣ N) (hN : 6 * M ≤ N)
    (hM : Fintype.card ι < M * L ^ j) :
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N k)), IsDomainSequence L N k M ϱ Ω →
      ∀ c : ι → ZMod (towerSize L N k), (∀ ν, M * L ^ j ∣ (c ν).val) →
      (∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j : ℕ) : ZMod (towerSize L N k))) ∧
        torusBox (c + ε) (M * L ^ j) ⊆
          univ.filter fun x ↦ towerIndex L N k (k - j) x ∈ levelSites L N k Ω (k - j)) →
      (∃ q : ι → ZMod (towerSize L N k), ((∀ ν, M * L ^ j * L ∣ (q ν).val) ∧
        ∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j * L : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (q + ε) (M * L ^ j * L) ⊆ univ.filter fun x ↦
            towerIndex L N k (k - (j + 1)) x ∈ levelSites L N k Ω (k - (j + 1))) ∧
        (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
            (4 * (M * L ^ j)) ∩
          torusBox (q - fun _ ↦ ((M * L ^ j * L : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ j * L))).Nonempty) →
      ∀ p : ι → ZMod (towerSize L N k), ((∀ ν, M * L ^ j * L ∣ (p ν).val) ∧
        ∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j * L : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (p + ε) (M * L ^ j * L) ⊆ univ.filter fun x ↦
            towerIndex L N k (k - (j + 1)) x ∈ levelSites L N k Ω (k - (j + 1))) →
      (∃ x ∈ torusBox (p - fun _ ↦ ((M * L ^ j * L : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ j * L)),
        ∀ q : ι → ZMod (towerSize L N k), ((∀ ν, M * L ^ j * L ∣ (q ν).val) ∧
        ∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j * L : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (q + ε) (M * L ^ j * L) ⊆ univ.filter fun x ↦
            towerIndex L N k (k - (j + 1)) x ∈ levelSites L N k Ω (k - (j + 1))) →
          ∀ y ∈ torusBox (q - fun _ ↦ ((M * L ^ j * L : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ j * L)),
            Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) →
      ZMod.torusSupDist c p ≤ (L + Fintype.card ι) * (M * L ^ j) ∧
        ∀ r, r + (L + Fintype.card ι) * (M * L ^ j) ≤ 3 * (M * L ^ j * L) →
          torusBox (c - fun _ ↦ (r : ZMod (towerSize L N k))) (2 * r) ⊆
            torusBox (p - fun _ ↦
              ((r + (L + Fintype.card ι) * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
              (2 * (r + (L + Fintype.card ι) * (M * L ^ j))) ∧
          torusBox (c - fun _ ↦ (r : ZMod (towerSize L N k))) (2 * r) ⊆
            torusBox (p - fun _ ↦ ((3 * (M * L ^ j * L) : ℕ) : ZMod (towerSize L N k)))
              (6 * (M * L ^ j * L)) := by
  rintro Ω - c hc - ⟨q, hqc, hcq⟩ p ⟨hp, -⟩ ⟨x, hx, hxq⟩
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hmn : M * L ^ j ∣ towerSize L N k := by
    rw [towerSize_eq, mul_comm M]
    exact mul_dvd_mul (pow_dvd_pow L (by omega)) hMN
  have hn : 6 * (M * L ^ j * L) ≤ towerSize L N k := by
    rw [towerSize_eq, show 6 * (M * L ^ j * L) = L ^ (j + 1) * (6 * M) by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hL hjk) hN
  have hD := torusSupDist_le_add_card_mul_of_forall_torusNatDist_le hL hM hmn hc
    (fun ν ↦ (dvd_mul_right _ L).trans (hqc.1 ν)) (fun ν ↦ (dvd_mul_right _ L).trans (hp ν))
    hcq hx (hxq q hqc)
  refine ⟨hD, fun r hr ↦ ⟨torusBox_sub_subset_of_torusSupDist_le hD le_rfl (by omega), ?_⟩⟩
  have h := (torusBox_sub_subset_of_torusSupDist_le hD le_rfl (by omega)).trans
    (torusBox_sub_subset (r := 3 * (M * L ^ j * L))
      (r' := r + (L + Fintype.card ι) * (M * L ^ j)) hr (by omega) p)
  rwa [show 2 * (3 * (M * L ^ j * L)) = 6 * (M * L ^ j * L) by ring] at h

/-- **The corrected inserted cube of CMP 99b p. 412 for every scale `L ≥ 2`** (rs62 (3.14)),
`|ι| ≤ 4`, level `j` of a tower of depth `k > j`, `M ∣ N`, `6M ≤ N`, root radius
`m = M L^j ≥ 5`: for the data of the negated sentence at scale `L`, every closest parent `p`
has `c + [−r, r)^ι ⊆ □₀ = p + [−3mL, 3mL)^ι` for `r ≤ m` (rs62 (3.14) is `r = 7m/8`). At
`L = 2` this is (3.13) (`torusSupDist_le_and_torusBox_subset_of_closest`), at `L ≥ 3` it is
(3.1) (`torusSupDist_le_add_card_mul_and_torusBox_subset_of_closest`, margin `(2L − 5)m`). -/
theorem torusBox_subset_of_closest {ι : Type*} [Fintype ι] [LinearOrder ι] {L k j : ℕ}
    [NeZero L] (hL : 2 ≤ L) (hι : Fintype.card ι ≤ 4) (hjk : j + 1 ≤ k) (hMN : M ∣ N)
    (hN : 6 * M ≤ N) (hM : 5 ≤ M * L ^ j) :
    ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N k)), IsDomainSequence L N k M ϱ Ω →
      ∀ c : ι → ZMod (towerSize L N k), (∀ ν, M * L ^ j ∣ (c ν).val) →
      (∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j : ℕ) : ZMod (towerSize L N k))) ∧
        torusBox (c + ε) (M * L ^ j) ⊆
          univ.filter fun x ↦ towerIndex L N k (k - j) x ∈ levelSites L N k Ω (k - j)) →
      (∃ q : ι → ZMod (towerSize L N k), ((∀ ν, M * L ^ j * L ∣ (q ν).val) ∧
        ∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j * L : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (q + ε) (M * L ^ j * L) ⊆ univ.filter fun x ↦
            towerIndex L N k (k - (j + 1)) x ∈ levelSites L N k Ω (k - (j + 1))) ∧
        (torusBox (c - fun _ ↦ ((2 * (M * L ^ j) : ℕ) : ZMod (towerSize L N k)))
            (4 * (M * L ^ j)) ∩
          torusBox (q - fun _ ↦ ((M * L ^ j * L : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ j * L))).Nonempty) →
      ∀ p : ι → ZMod (towerSize L N k), ((∀ ν, M * L ^ j * L ∣ (p ν).val) ∧
        ∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j * L : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (p + ε) (M * L ^ j * L) ⊆ univ.filter fun x ↦
            towerIndex L N k (k - (j + 1)) x ∈ levelSites L N k Ω (k - (j + 1))) →
      (∃ x ∈ torusBox (p - fun _ ↦ ((M * L ^ j * L : ℕ) : ZMod (towerSize L N k)))
          (2 * (M * L ^ j * L)),
        ∀ q : ι → ZMod (towerSize L N k), ((∀ ν, M * L ^ j * L ∣ (q ν).val) ∧
        ∃ ε : ι → ZMod (towerSize L N k),
        (∀ ν, ε ν = 0 ∨ ε ν = -((M * L ^ j * L : ℕ) : ZMod (towerSize L N k))) ∧
          torusBox (q + ε) (M * L ^ j * L) ⊆ univ.filter fun x ↦
            towerIndex L N k (k - (j + 1)) x ∈ levelSites L N k Ω (k - (j + 1))) →
          ∀ y ∈ torusBox (q - fun _ ↦ ((M * L ^ j * L : ℕ) : ZMod (towerSize L N k)))
            (2 * (M * L ^ j * L)),
            Multiscale.torusNatDist c x ≤ Multiscale.torusNatDist c y) →
      ∀ r ≤ M * L ^ j, torusBox (c - fun _ ↦ (r : ZMod (towerSize L N k))) (2 * r) ⊆
        torusBox (p - fun _ ↦ ((3 * (M * L ^ j * L) : ℕ) : ZMod (towerSize L N k)))
          (6 * (M * L ^ j * L)) := by
  intro Ω hΩ c hc hroot hq p hp hx r hr
  rcases (show L = 2 ∨ 3 ≤ L by omega) with rfl | hL3
  · exact ((torusSupDist_le_and_torusBox_subset_of_closest hι hjk hMN hN hM Ω hΩ c hc hroot hq p
      hp hx).2 r hr).2
  · refine ((torusSupDist_le_add_card_mul_and_torusBox_subset_of_closest hjk hMN hN
      (by omega) Ω hΩ c hc hroot hq p hp hx).2 r ?_).2
    have h1 := Nat.mul_le_mul_right (M * L ^ j) (show L + Fintype.card ι + 1 ≤ 3 * L by omega)
    have e1 : (L + Fintype.card ι + 1) * (M * L ^ j) =
        (L + Fintype.card ι) * (M * L ^ j) + M * L ^ j := by ring
    have e2 : 3 * L * (M * L ^ j) = 3 * (M * L ^ j * L) := by ring
    omega

end Parent

/-! ### The root-aware repair of the quadratic partition (rs62 §3.3) -/

section Repair

variable {κ : Type*} (S : Finset κ) {bp χ : ℝ} {b : κ → ℝ}

/-- **Reduction of the root-aware partition repair** (rs62 (3.7)–(3.8)) to its pointwise cover
condition. At a site, let `b_p ∈ [0, 1]` be the inserted raw bump, `χ ∈ [0, 1]` the root
cutoff and `b_β` (`β ∈ S`, any reals) the surviving raw bumps; the repaired bumps are
`b̂₀ = 1 − (1 − b_p)(1 − χ)` and `b̂_β = (1 − χ) b_β`. If the surviving bumps have square sum
`∑ b_β² ≥ 1` (e.g. one of them equals one), or `b_p = 1`, or `χ = 1`, the repaired square sum
`Ŵ` satisfies `1/2 ≤ Ŵ ≤ 1 + ∑ b_β²`. The square-sum form is the one available at the source
profile of CMP 95 (1.118), where no raw bump need equal one at a site (its plateau is
`[−1/3, 1/3]`). The cover condition at the bumps `coverBump` of `𝒟`, with the inserted bump of
rs61 (3.4) and the root cutoff of rs62 §3.5, is `one_le_sum_coverSurvivors_or` and
`one_le_sum_coverSurvivors_or_of_disjoint` (DomainCubePartition). -/
theorem one_half_le_sq_add_sum_sq_of_cover (hbp : bp ∈ Set.Icc (0 : ℝ) 1)
    (hχ : χ ∈ Set.Icc (0 : ℝ) 1)
    (hcov : 1 ≤ ∑ β ∈ S, b β ^ 2 ∨ bp = 1 ∨ χ = 1) :
    1 / 2 ≤ (1 - (1 - bp) * (1 - χ)) ^ 2 + ∑ β ∈ S, ((1 - χ) * b β) ^ 2 ∧
      (1 - (1 - bp) * (1 - χ)) ^ 2 + ∑ β ∈ S, ((1 - χ) * b β) ^ 2 ≤ 1 + ∑ β ∈ S, b β ^ 2 := by
  obtain ⟨hbp0, hbp1⟩ := hbp
  obtain ⟨hχ0, hχ1⟩ := hχ
  have hs0 : 0 ≤ ∑ β ∈ S, ((1 - χ) * b β) ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have h0 : χ ≤ 1 - (1 - bp) * (1 - χ) := by nlinarith [mul_nonneg (sub_nonneg.2 hχ1) hbp0]
  have h1 : 1 - (1 - bp) * (1 - χ) ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.2 hbp1) (sub_nonneg.2 hχ1)]
  refine ⟨?_, ?_⟩
  · rcases hcov with h | h | h
    · have hsingle : (1 - χ) ^ 2 ≤ ∑ β ∈ S, ((1 - χ) * b β) ^ 2 := by
        simp only [mul_pow, ← mul_sum]
        exact le_mul_of_one_le_right (sq_nonneg _) h
      nlinarith [mul_self_le_mul_self hχ0 h0, sq_nonneg (2 * χ - 1)]
    · subst h
      have h2 : (1 - (1 - (1 : ℝ)) * (1 - χ)) ^ 2 = 1 := by ring
      exact (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (by rw [h2]; exact le_add_of_nonneg_right hs0)
    · subst h
      have h2 : (1 - (1 - bp) * (1 - (1 : ℝ))) ^ 2 = 1 := by ring
      exact (by norm_num : (1 : ℝ) / 2 ≤ 1).trans (by rw [h2]; exact le_add_of_nonneg_right hs0)
  · have hle : ∑ β ∈ S, ((1 - χ) * b β) ^ 2 ≤ ∑ β ∈ S, b β ^ 2 := sum_le_sum fun β _ ↦ by
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
    have := pow_le_one₀ (n := 2) (hχ0.trans h0) h1
    linarith

/-- **The repaired cutoffs** (rs62 (3.8)): with `Ŵ > 0` the normalized `ĥ₀ = b̂₀ / √Ŵ`,
`ĥ_β = b̂_β / √Ŵ` of `one_half_le_sq_add_sum_sq_of_cover` have square sum one. -/
theorem sq_div_sqrt_add_sum_sq_div_sqrt_eq_one
    (hW : 0 < (1 - (1 - bp) * (1 - χ)) ^ 2 + ∑ β ∈ S, ((1 - χ) * b β) ^ 2) :
    ((1 - (1 - bp) * (1 - χ)) /
        Real.sqrt ((1 - (1 - bp) * (1 - χ)) ^ 2 + ∑ β ∈ S, ((1 - χ) * b β) ^ 2)) ^ 2 +
      ∑ β ∈ S, ((1 - χ) * b β /
        Real.sqrt ((1 - (1 - bp) * (1 - χ)) ^ 2 + ∑ β ∈ S, ((1 - χ) * b β) ^ 2)) ^ 2 = 1 := by
  simp only [div_pow, Real.sq_sqrt hW.le, ← sum_div]
  exact (add_div _ _ _).symm.trans (div_self hW.ne')

/-- **The repaired inserted cutoff is one where the root cutoff is** (rs62 (3.8)): `χ = 1`
gives `ĥ₀ = 1`. -/
theorem div_sqrt_sq_add_sum_sq_eq_one_of_eq_one (hχ : χ = 1) :
    (1 - (1 - bp) * (1 - χ)) /
        Real.sqrt ((1 - (1 - bp) * (1 - χ)) ^ 2 + ∑ β ∈ S, ((1 - χ) * b β) ^ 2) = 1 := by
  simp [hχ]

end Repair

end LatticeGauge
