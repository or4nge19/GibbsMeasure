/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau

/-!
# Alias waves of the straight-line average

On the fine torus `(ℤ/nN)^ι` blocked to `(ℤ/N)^ι` with blocks of odd side `n`, the coarse
momentum `p` has the aliases `m ∈ blockOffsets n` with fine momenta `aliasMomentum n N p m` and
coarse-unit momenta `q_m = p̃ + 2π m` (`coarseAngle`, `aliasPoint`). The alias wave
`aliasWave n N p m` is the fine plane wave `y ↦ e^{i q_m · (y - ⌊n/2⌋)/n}`, which puts the coarse
site `z` at the centre of its block.

* `aliasWave_add_single`, `aliasWave_add_nsmul_single`, `aliasWave_sub_nsmul_single`: a step
  along `μ` multiplies it by `e^{i q_{m,μ}/n}`.
* `aliasWave_torusBlockCenter_add`: at the site `r` of the block `z` it is `e_p(z) e^{i q_m · r/n}`.
* **Alias inversion** (`sum_boxMeanSymbol_mul_exp`): `∑_m U(q_m) e^{i q_m · r / n} = 1` on the
  block, so `e_p ∘ ⌊·/n⌋ = ∑_m U(q_m) ẽ_m` (`torusChar_torusBlockIndex_eq_sum`).
* **Pairings with the averages**: `∑_x (∑_m U(q_m) ẽ_m) χ = n^d ∑_z e_p (Q' χ)`
  (`sum_sum_aliasWave_mul`) and
  `n ∑_y (∑_m U(q_m) V(-q_{m,μ}) ẽ_m) A(·, μ) = n^d ∑_z e_p (Q A)(·, μ)`
  (`sum_sum_aliasWave_mul_link`): the adjoints of the scalar and the straight-line averages on
  coarse plane waves.
-/

@[expose] public section

open Finset Function Complex ZMod
open scoped Real

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

theorem coe_zmod_intCast (M : ℕ) [NeZero M] (k t : ℤ) :
    ((AddChar.zmod M (k : ZMod M) (t : ZMod M) : Circle) : ℂ) = cexp (2 * π * I * k * t / M) := by
  rw [AddChar.zmod_intCast, Circle.coe_exp]
  congr 1
  push_cast
  ring

section Waves

variable (n N : ℕ) [NeZero n] [NeZero N]

/-- The coarse momentum `p̃ = 2π p / N` in coarse units, with `p` read in `(-N/2, N/2]`. -/
noncomputable def coarseAngle (p : ι → ZMod N) : ι → ℂ :=
  fun σ ↦ 2 * π * ((p σ).valMinAbs : ℂ) / N

/-- The fine momentum `p.valMinAbs + N m` of the alias `m` of the coarse momentum `p`. -/
def aliasMomentum (p : ι → ZMod N) (m : ι → ℤ) : ι → ZMod (n * N) :=
  fun σ ↦ (((p σ).valMinAbs + N * m σ : ℤ) : ZMod (n * N))

/-- **The fine plane wave of the alias `m`**, `y ↦ e^{i q_m · (y - ⌊n/2⌋) / n}`, `q_m = p̃ + 2π m`:
the character of momentum `aliasMomentum` with the phase that puts the coarse site `z` at the
centre `n z + ⌊n/2⌋` of its block. -/
noncomputable def aliasWave (p : ι → ZMod N) (m : ι → ℤ) (y : ι → ZMod (n * N)) : ℂ :=
  cexp (-(I * ∑ σ, aliasPoint (coarseAngle N p) m σ * (n / 2 : ℕ) / n)) *
    torusChar (n * N) (aliasMomentum n N p m) y

end Waves

section WaveLemmas

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
theorem coe_zmod_aliasMomentum_one (p : ι → ZMod N) (m : ι → ℤ) (σ : ι) :
    ((AddChar.zmod (n * N) (aliasMomentum n N p m σ) 1 : Circle) : ℂ) =
      cexp (I * aliasPoint (coarseAngle N p) m σ / n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  rw [aliasMomentum, show (1 : ZMod (n * N)) = ((1 : ℤ) : ZMod (n * N)) by simp,
    coe_zmod_intCast]
  congr 1
  simp only [aliasPoint, coarseAngle]
  push_cast
  field_simp

/-- A unit step along `σ` multiplies the alias wave by `e^{i q_{m,σ} / n}`. -/
theorem aliasWave_add_single (p : ι → ZMod N) (m : ι → ℤ) (y : ι → ZMod (n * N)) (σ : ι) :
    aliasWave n N p m (y + Pi.single σ 1) =
      cexp (I * aliasPoint (coarseAngle N p) m σ / n) * aliasWave n N p m y := by
  rw [aliasWave, aliasWave, torusChar_add_single, coe_zmod_aliasMomentum_one]
  ring

omit [LinearOrder ι] in
/-- **The alias wave at a block site**: at `n z + ⌊n/2⌋ + r` it is
`e_p(z) e^{i q_m · r / n}`, the coarse character at the block times the phase of the position. -/
theorem aliasWave_torusBlockCenter_add (p : ι → ZMod N) (m : ι → ℤ) (z : ι → ZMod N)
    (r : ι → ℤ) :
    aliasWave n N p m (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) =
      torusChar N p z * cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * r σ / n) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hfac : ∀ σ, ((AddChar.zmod (n * N) (aliasMomentum n N p m σ)
      ((torusBlockCenter n N z + fun τ ↦ (r τ : ZMod (n * N))) σ) : Circle) : ℂ) =
        ((AddChar.zmod N (p σ) (z σ) : Circle) : ℂ) *
          cexp (I * aliasPoint (coarseAngle N p) m σ * ((n / 2 : ℕ) + r σ) / n) := fun σ ↦ by
    set a : ℤ := (p σ).valMinAbs
    set v : ℕ := (z σ).val
    have hp : p σ = (a : ZMod N) := (ZMod.coe_valMinAbs (p σ)).symm
    have hz : z σ = ((v : ℤ) : ZMod N) := by simp [v]
    have hsite : (torusBlockCenter n N z + fun τ ↦ (r τ : ZMod (n * N))) σ =
        ((((n * v + n / 2 : ℕ) : ℤ) + r σ : ℤ) : ZMod (n * N)) := by
      simp only [Pi.add_apply, torusBlockCenter, Int.cast_add, Int.cast_natCast, v]
    have hpz : ((AddChar.zmod N (p σ) (z σ) : Circle) : ℂ) =
        cexp (2 * π * I * (a : ℂ) * ((v : ℤ) : ℂ) / N) := by
      rw [hp, hz, coe_zmod_intCast]
    rw [hsite, aliasMomentum, coe_zmod_intCast, hpz, ← Complex.exp_add]
    have hexp : 2 * π * I * ((a + N * m σ : ℤ) : ℂ) * (((n * v + n / 2 : ℕ) : ℤ) + r σ : ℤ) /
        ((n * N : ℕ) : ℂ) = 2 * π * I * (a : ℂ) * ((v : ℤ) : ℂ) / N +
          I * aliasPoint (coarseAngle N p) m σ * ((n / 2 : ℕ) + r σ) / n +
            ((m σ * v : ℤ) : ℂ) * (2 * π * I) := by
      simp only [aliasPoint, coarseAngle]
      generalize n / 2 = h
      push_cast
      field_simp
      ring
    rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [aliasWave, torusChar, torusChar, prod_congr rfl fun σ _ ↦ hfac σ, prod_mul_distrib,
    ← Complex.exp_sum]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  rw [mul_sum, mul_sum, ← sum_neg_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun σ _ ↦ ?_
  ring

end WaveLemmas

/-! ### Alias inversion -/

section Inversion

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The window `[-⌊n/2⌋, n - ⌊n/2⌋)` of `n` integers, enumerated from its left end. -/
theorem sum_Ico_segment_eq {M : Type*} [AddCommMonoid M] (f : ℤ → M) :
    ∑ m ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)), f m =
      ∑ j ∈ range n, f ((j : ℤ) - (n / 2 : ℕ)) := by
  symm
  refine sum_nbij' (fun j ↦ (j : ℤ) - (n / 2 : ℕ)) (fun m ↦ (m + (n / 2 : ℕ)).toNat)
    (fun j hj ↦ ?_) (fun m hm ↦ ?_) (fun j _ ↦ ?_) (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [mem_range] at hj; simp only [mem_Ico]; omega
  · simp only [mem_Ico] at hm; simp only [mem_range]; omega
  · simp
  · simp only [mem_Ico] at hm; omega

/-- `∑_{m} e^{2πi m t / n}` over a window of `n` consecutive integers vanishes unless `n ∣ t`. -/
theorem sum_segment_exp_eq_zero {t : ℤ} (ht : ¬ (n : ℤ) ∣ t) :
    ∑ m ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)), cexp (2 * π * I * m * t / n) = 0 := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set ω := cexp (2 * π * I * t / n)
  have hω : ω ≠ 1 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h
    apply ht
    refine ⟨k, ?_⟩
    have : (t : ℂ) = n * k := by
      field_simp at hk
      exact hk
    exact_mod_cast this
  have hωn : ω ^ n = 1 := by
    rw [← Complex.exp_nat_mul, show (n : ℂ) * (2 * π * I * t / n) = t * (2 * π * I) by
      field_simp, Complex.exp_int_mul_two_pi_mul_I]
  have hgeom : ∑ j ∈ range n, ω ^ j = 0 := by
    have h := geom_sum_mul ω n
    rw [hωn, sub_self] at h
    exact (mul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hω)
  rw [sum_Ico_segment_eq]
  have hterm : ∀ j : ℕ, cexp (2 * π * I * (((j : ℤ) - (n / 2 : ℕ) : ℤ) : ℂ) * t / n) =
      cexp (-(2 * π * I * (n / 2 : ℕ) * t / n)) * ω ^ j := fun j ↦ by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    generalize n / 2 = h
    push_cast
    ring
  simp only [hterm, ← mul_sum, hgeom, mul_zero]

/-- **Alias inversion in one direction**: for `|r| ≤ ⌊n/2⌋` (odd `n`),
`∑_m u(q_m) e^{i q_m r / n} = 1`, `q_m = s + 2π m`. -/
theorem sum_lineMeanSymbol_mul_exp (hn : Odd n) (s : ℂ) {r : ℤ}
    (hr : r ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ))) :
    ∑ m ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
      lineMeanSymbol n (s + 2 * π * m) * cexp (I * (s + 2 * π * m) * r / n) = 1 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  obtain ⟨h, rfl⟩ := hn
  have hh : (2 * h + 1) / 2 = h := by omega
  rw [hh] at hr ⊢
  simp only [mem_Ico] at hr
  have hsplit : ∀ (m : ℤ) (k : ℕ), cexp (I * (s + 2 * π * m) * ((k : ℂ) - h) / (2 * h + 1 : ℕ)) *
      cexp (I * (s + 2 * π * m) * r / (2 * h + 1 : ℕ)) =
        cexp (I * s * ((k : ℂ) - h + r) / (2 * h + 1 : ℕ)) *
          cexp (2 * π * I * m * (((k : ℤ) - h + r : ℤ) : ℂ) / (2 * h + 1 : ℕ)) := fun m k ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e1 : ∀ m : ℤ, lineMeanSymbol (2 * h + 1) (s + 2 * π * m) *
      cexp (I * (s + 2 * π * m) * r / (2 * h + 1 : ℕ)) =
        ((2 * h + 1 : ℕ) : ℂ)⁻¹ * ∑ k ∈ range (2 * h + 1),
          cexp (I * s * ((k : ℂ) - h + r) / (2 * h + 1 : ℕ)) *
            cexp (2 * π * I * m * (((k : ℤ) - h + r : ℤ) : ℂ) / (2 * h + 1 : ℕ)) := fun m ↦ by
    rw [lineMeanSymbol, hh, mul_assoc, sum_mul]
    exact congrArg _ (sum_congr rfl fun k _ ↦ hsplit m k)
  simp only [e1, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single ((h : ℤ) - r).toNat]
  · have hk : ((((h : ℤ) - r).toNat : ℕ) : ℤ) - h + r = 0 := by omega
    have hk' : ((((h : ℤ) - r).toNat : ℕ) : ℂ) - h + r = 0 := by exact_mod_cast hk
    rw [hk, hk']
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      sum_const, Int.card_Ico, nsmul_eq_mul]
    have : (((2 * h + 1 : ℕ) : ℤ) - h - -(h : ℤ)).toNat = 2 * h + 1 := by omega
    rw [this]
    field_simp
  · intro k hk hne
    have hk2 : k < 2 * h + 1 := mem_range.1 hk
    rw [show ∑ m ∈ Ico (-(h : ℤ)) ((2 * h + 1 : ℕ) - (h : ℤ)),
        cexp (2 * π * I * m * (((k : ℤ) - h + r : ℤ) : ℂ) / (2 * h + 1 : ℕ)) = 0 from ?_,
      mul_zero]
    have := sum_segment_exp_eq_zero (n := 2 * h + 1) (t := (k : ℤ) - h + r) (by
      rintro ⟨c, hc⟩
      apply hne
      push_cast at hc hr
      have : c = 0 := by
        rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · nlinarith
        · exact hc0
        · nlinarith
      subst this
      omega)
    rw [hh] at this
    exact this
  · intro h0
    exfalso
    exact h0 (mem_range.2 (by omega))

/-- **Alias inversion**: for `r ∈ blockOffsets n` (odd `n`),
`∑_m U(q_m) e^{i q_m · r / n} = 1`, `q_m = p + 2π m`. -/
theorem sum_boxMeanSymbol_mul_exp (hn : Odd n) (p : ι → ℂ) {r : ι → ℤ}
    (hr : r ∈ blockOffsets (ι := ι) n) :
    ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint p m) *
      cexp (I * ∑ σ, aliasPoint p m σ * r σ / n) = 1 := by
  have hr' := mem_blockOffsets.1 hr
  have h1 : ∀ σ, ∑ j ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
      lineMeanSymbol n (p σ + 2 * π * j) * cexp (I * (p σ + 2 * π * j) * r σ / n) = 1 :=
    fun σ ↦ sum_lineMeanSymbol_mul_exp hn (p σ) (mem_Ico.2 (hr' σ))
  calc ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint p m) *
        cexp (I * ∑ σ, aliasPoint p m σ * r σ / n)
      = ∑ m ∈ blockOffsets (ι := ι) n, ∏ σ, (lineMeanSymbol n (p σ + 2 * π * m σ) *
          cexp (I * (p σ + 2 * π * m σ) * r σ / n)) := by
        refine sum_congr rfl fun m _ ↦ ?_
        rw [prod_mul_distrib, boxMeanSymbol, mul_sum, Complex.exp_sum]
        congr 1
        exact prod_congr rfl fun σ _ ↦ by simp only [aliasPoint]; ring_nf
    _ = ∏ σ, ∑ j ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
          lineMeanSymbol n (p σ + 2 * π * j) * cexp (I * (p σ + 2 * π * j) * r σ / n) := by
        rw [prod_univ_sum]
        rfl
    _ = 1 := by simp only [h1, prod_const_one]

end Inversion

/-! ### Pairings with the averages -/

section Pairings

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [NeZero n] in
theorem pathMeanSymbol_eq_sum (s : ℂ) :
    pathMeanSymbol n s = (n : ℂ)⁻¹ * ∑ k ∈ range n, cexp (I * s * k / n) := by
  rw [pathMeanSymbol, lineMeanSymbol, mul_left_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← Complex.exp_add]
  congr 1
  ring

/-- Sums over the fine sites are sums over the blocks and the offsets from the centres. -/
theorem sum_fine_eq {M : Type*} [AddCommMonoid M] (F : (ι → ZMod (n * N)) → M) :
    ∑ x, F x = ∑ z, ∑ r ∈ blockOffsets (ι := ι) n,
      F (torusBlockCenter n N z + fun σ ↦ (r σ : ZMod (n * N))) := by
  rw [sum_eq_sum_sum_torusBlockSite]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [← sum_blockOffsets_torusBlockCenter_add (L := n) z F]
  simp only [sum_zsmul_single_one]

/-- The coarse character of the block is the `U`-weighted sum of the alias waves. -/
theorem torusChar_torusBlockIndex_eq_sum (hn : Odd n) (p : ι → ZMod N) (x : ι → ZMod (n * N)) :
    torusChar N p (torusBlockIndex n N x) = ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint (coarseAngle N p) m) * aliasWave n N p m x := by
  conv_rhs => rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset x]
  simp only [aliasWave_torusBlockCenter_add, mul_left_comm _ (torusChar N p _), ← mul_sum]
  rw [sum_boxMeanSymbol_mul_exp hn _ (mem_blockOffsets.2 (torusBlockOffset_mem_box x)), mul_one]

/-- **The scalar pairing**: `∑_x (∑_m U(q_m) ẽ_m(x)) χ(x) = n^d ∑_z e_p(z) (Q' χ)(z)`. -/
theorem sum_sum_aliasWave_mul (hn : Odd n) (p : ι → ZMod N) (χ : (ι → ZMod (n * N)) → ℝ) :
    ∑ x, (∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
      aliasWave n N p m x) * χ x =
        (n : ℂ) ^ Fintype.card ι * ∑ z, torusChar N p z * torusSiteAverage n N χ z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [← torusChar_torusBlockIndex_eq_sum hn]
  rw [sum_fine_eq, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [torusSiteAverage_apply]
  simp only [sum_zsmul_single_one]
  push_cast
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [(torusBlockIndex_torusBlockOffset_torusBlockCenter_add z (mem_blockOffsets.1 hr)).1]
  field_simp

theorem aliasWave_add_nsmul_single (p : ι → ZMod N) (m : ι → ℤ) (y : ι → ZMod (n * N))
    (μ : ι) (j : ℕ) :
    aliasWave n N p m (y + j • Pi.single μ 1) =
      cexp (I * aliasPoint (coarseAngle N p) m μ * j / n) * aliasWave n N p m y := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [succ_nsmul, ← add_assoc, aliasWave_add_single, ih, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring

theorem aliasWave_sub_nsmul_single (p : ι → ZMod N) (m : ι → ℤ) (y : ι → ZMod (n * N))
    (μ : ι) (j : ℕ) :
    aliasWave n N p m (y - j • Pi.single μ 1) =
      cexp (-(I * aliasPoint (coarseAngle N p) m μ * j / n)) * aliasWave n N p m y := by
  have h := aliasWave_add_nsmul_single p m (y - j • Pi.single μ 1) μ j
  rw [sub_add_cancel] at h
  rw [h, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- **The bond pairing**: `n ∑_y (∑_m U(q_m) V(-q_{m,μ}) ẽ_m(y)) A(y, μ) =
n^d ∑_z e_p(z) (Q A)(z, μ)`. -/
theorem sum_sum_aliasWave_mul_link (hn : Odd n) (p : ι → ZMod N)
    (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) (μ : ι) :
    (n : ℂ) * ∑ y, (∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
      pathMeanSymbol n (-aliasPoint (coarseAngle N p) m μ) * aliasWave n N p m y) * A ⟨y, μ⟩ =
        (n : ℂ) ^ Fintype.card ι * ∑ z, torusChar N p z * torusLineAverage n N A ⟨z, μ⟩ := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set q := aliasPoint (coarseAngle N p)
  -- the average as a sum over the offsets and the steps
  have hQ : ∀ z, (torusLineAverage n N A ⟨z, μ⟩ : ℂ) = ((n : ℂ) ^ Fintype.card ι)⁻¹ *
      ∑ r ∈ blockOffsets (ι := ι) n, ∑ j ∈ range n,
        (A ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))) + j • Pi.single μ 1, μ⟩ :
          ℂ) := fun z ↦ by
    rw [torusLineAverage_apply]
    simp only [pathSum_replicate, sum_zsmul_single_one, ← mul_sum]
    push_cast
    rfl
  have hR : (n : ℂ) ^ Fintype.card ι * ∑ z, torusChar N p z * torusLineAverage n N A ⟨z, μ⟩ =
      ∑ j ∈ range n, ∑ y, torusChar N p (torusBlockIndex n N (y - j • Pi.single μ 1)) *
        A ⟨y, μ⟩ := by
    have h1 : ∀ j : ℕ, ∑ x, torusChar N p (torusBlockIndex n N x) *
        (A ⟨x + j • Pi.single μ 1, μ⟩ : ℂ) = ∑ y, torusChar N p (torusBlockIndex n N
          (y - j • Pi.single μ 1)) * A ⟨y, μ⟩ := fun j ↦
      Fintype.sum_equiv (Equiv.addRight (j • Pi.single μ 1)) _ _ fun x ↦ by simp
    calc (n : ℂ) ^ Fintype.card ι * ∑ z, torusChar N p z * torusLineAverage n N A ⟨z, μ⟩
        = ∑ z, ∑ r ∈ blockOffsets (ι := ι) n, ∑ j ∈ range n, torusChar N p z *
            (A ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))) + j • Pi.single μ 1,
              μ⟩ : ℂ) := by
          rw [mul_sum]
          refine sum_congr rfl fun z _ ↦ ?_
          rw [hQ, ← mul_assoc, mul_comm _ (torusChar N p z), mul_assoc,
            ← mul_assoc _ _ (∑ r ∈ _, _),
            mul_inv_cancel₀ (pow_ne_zero _ hn0), one_mul, mul_sum]
          simp only [mul_sum]
      _ = ∑ j ∈ range n, ∑ z, ∑ r ∈ blockOffsets (ι := ι) n, torusChar N p z *
            (A ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))) + j • Pi.single μ 1,
              μ⟩ : ℂ) :=
          (sum_congr rfl fun z _ ↦ Finset.sum_comm).trans Finset.sum_comm
      _ = ∑ j ∈ range n, ∑ x, torusChar N p (torusBlockIndex n N x) *
            (A ⟨x + j • Pi.single μ 1, μ⟩ : ℂ) := by
          refine sum_congr rfl fun j _ ↦ ?_
          rw [sum_fine_eq (n := n) (N := N)]
          refine sum_congr rfl fun z _ ↦ sum_congr rfl fun r hr ↦ ?_
          rw [(torusBlockIndex_torusBlockOffset_torusBlockCenter_add z
            (mem_blockOffsets.1 hr)).1]
      _ = _ := sum_congr rfl fun j _ ↦ h1 j
  rw [hR, Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [torusChar_torusBlockIndex_eq_sum hn, aliasWave_sub_nsmul_single, sum_mul]
  rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [pathMeanSymbol_eq_sum]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [q]
  field_simp

end Pairings

end LatticeGauge.Abelian
