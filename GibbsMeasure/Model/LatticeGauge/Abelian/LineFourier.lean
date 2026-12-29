/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbol
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSymbolBounds

/-!
# Alias waves and the Fourier form of the straight-line minimiser

On the fine torus `(ℤ/nN)^ι` blocked to `(ℤ/N)^ι` with blocks of side `n` (every `n`), the
coarse momentum `p` has the aliases `m ∈ blockOffsets n` with fine momenta
`aliasMomentum n N p m` and coarse-unit momenta `q_m = p̃ + 2π m` (`coarseAngle`, `aliasPoint`).
The alias wave `aliasWave n N p m` is the fine plane wave `y ↦ e^{i q_m · (y - ⌊n/2⌋)/n}`, which
puts the coarse site `z` at the centre of its block.

* `aliasWave_add_single`, `aliasWave_add_nsmul_single`, `aliasWave_sub_nsmul_single`: a step
  along `μ` multiplies it by `e^{i q_{m,μ}/n}`.
* `aliasWave_torusBlockCenter_add`: at the site `r` of the block `z` it is `e_p(z) e^{i q_m · r/n}`.
* **Alias inversion**, every `n` (`sum_boxMeanSymbol_mul_exp`): `∑_m U(-q_m) e^{i q_m · r / n} = 1`
  on the block, so `e_p ∘ ⌊·/n⌋ = ∑_m U(-q_m) ẽ_m` (`torusChar_torusBlockIndex_eq_sum`).
* **Pairings with the averages**, every `n`: `∑_x (∑_m U(-q_m) ẽ_m) χ = n^d ∑_z e_p (Q' χ)`
  (`sum_sum_aliasWave_mul`) and
  `n ∑_y (∑_m U(-q_m) V(-q_{m,μ}) ẽ_m) A(·, μ) = n^d ∑_z e_p (Q A)(·, μ)`
  (`sum_sum_aliasWave_mul_link`): the adjoints of the scalar and the straight-line averages on
  coarse plane waves.
* **Alias fields** `aliasField n N p c = ∑_m c_m(l.dir) ẽ_m(l.site)`: their straight-line average
  (`torusLineAverage_re_aliasField`), curl pairing (`sum_curl_re_aliasField_mul_curl`,
  `⟨curl Re X, curl A⟩ = Re n⁻² ∑_m ∑_μ (D c_μ - d_μ (d* · c)) ⟨ẽ_m, A_μ⟩`) and gauge pairing
  (`sum_divergence_re_aliasField_mul`), from the twisted-wave identities
  (`sum_curl_re_mul_curl_of_twist`, `sum_mul_divergence_gradient_of_twist`).
* **The alias equations of `h`** (where `D_0, N, N_G, Π ≠ 0`, every `n`; `U^* = U(-q_m)`):
  `d*(q_m) · h_{·ν} = U^* ω_ν / D` (`sum_fineDiffSymbol_neg_mul_lineLandauSymbol`),
  `D h_{μν} - d_μ (d* · h_{·ν}) = U^* V*_μ Λ_{μν}` (`fineLapSymbol_mul_lineLandauSymbol_sub`,
  `D(q_m) ≠ 0`), `∑_m U V_μ h_{μν} = δ_{μν}`
  (`sum_boxMeanSymbol_mul_pathMeanSymbol_mul_lineLandauSymbol`).
* **The minimiser of a coarse plane wave** (`lineLandauMinimizer_one_planeWave`, every `n`,
  `p ≠ 0`): `H (Re (a e_p ε_ν)) = Re ∑_m (a h_{·ν}(p̃, m) / n) ẽ_m` — the Euler system
  (`eq_lineLandauMinimizer_one_iff`) checked alias by alias.
* **The kernel** (`lineLandauMinimizer_one_single_apply`): at the fine link
  `(n z + ⌊n/2⌋ + r, μ)`, `H(δ_{(z', ν)}) = n⁻¹ Re (N^{-d} ∑_p e_p(z - z') K_{μν}(p̃; r / n))`,
  with `K_{μν}(0; r) = δ_{μν}` (`lineLandauKernelSymbol_zero`).
-/

@[expose] public section

open Finset Function Complex ZMod
open scoped Real ComplexOrder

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

/-- **Alias inversion in one direction**, for every `n`: for `r` in the window
`[-⌊n/2⌋, n - ⌊n/2⌋)`, `∑_m u(-q_m) e^{i q_m r / n} = 1`, `q_m = s + 2π m`. -/
theorem sum_lineMeanSymbol_mul_exp (s : ℂ) {r : ℤ}
    (hr : r ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ))) :
    ∑ m ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
      lineMeanSymbol n (-(s + 2 * π * m)) * cexp (I * (s + 2 * π * m) * r / n) = 1 := by
  have hnc : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  obtain ⟨h, hh⟩ : ∃ h, n / 2 = h := ⟨_, rfl⟩
  rw [hh] at hr ⊢
  simp only [mem_Ico] at hr
  have hsplit : ∀ (m : ℤ) (k : ℕ), cexp (I * -(s + 2 * π * m) * ((k : ℂ) - h) / n) *
      cexp (I * (s + 2 * π * m) * r / n) =
        cexp (I * s * ((h : ℂ) - k + r) / n) *
          cexp (2 * π * I * m * (((h : ℤ) - k + r : ℤ) : ℂ) / n) := fun m k ↦ by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e1 : ∀ m : ℤ, lineMeanSymbol n (-(s + 2 * π * m)) * cexp (I * (s + 2 * π * m) * r / n) =
      (n : ℂ)⁻¹ * ∑ k ∈ range n, cexp (I * s * ((h : ℂ) - k + r) / n) *
        cexp (2 * π * I * m * (((h : ℤ) - k + r : ℤ) : ℂ) / n) := fun m ↦ by
    rw [lineMeanSymbol, hh, mul_assoc, sum_mul]
    exact congrArg _ (sum_congr rfl fun k _ ↦ hsplit m k)
  simp only [e1, ← mul_sum]
  rw [sum_comm]
  simp only [← mul_sum]
  rw [sum_eq_single ((h : ℤ) + r).toNat]
  · have hk : (h : ℤ) - ((((h : ℤ) + r).toNat : ℕ) : ℤ) + r = 0 := by omega
    have hk' : (h : ℂ) - ((((h : ℤ) + r).toNat : ℕ) : ℂ) + r = 0 := by exact_mod_cast hk
    rw [hk, hk']
    simp only [Int.cast_zero, mul_zero, zero_div, Complex.exp_zero, mul_one,
      sum_const, Int.card_Ico, nsmul_eq_mul]
    have : ((n : ℤ) - h - -(h : ℤ)).toNat = n := by omega
    rw [this]
    field_simp
  · intro k hk hne
    have hk2 : (k : ℤ) < n := by exact_mod_cast mem_range.1 hk
    have hk0 : (0 : ℤ) ≤ k := Int.natCast_nonneg k
    rw [show ∑ m ∈ Ico (-(h : ℤ)) ((n : ℤ) - h),
        cexp (2 * π * I * m * (((h : ℤ) - k + r : ℤ) : ℂ) / n) = 0 from ?_, mul_zero]
    have := sum_segment_exp_eq_zero (n := n) (t := (h : ℤ) - k + r) (by
      rintro ⟨c, hc⟩
      apply hne
      have : c = 0 := by
        rcases lt_trichotomy c 0 with hc0 | hc0 | hc0
        · have := mul_le_mul_of_nonneg_left (show c ≤ -1 by omega) (Int.natCast_nonneg n)
          linarith
        · exact hc0
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ c by omega) (Int.natCast_nonneg n)
          linarith
      subst this
      omega)
    rw [hh] at this
    exact this
  · intro h0
    exfalso
    exact h0 (mem_range.2 (by omega))

/-- **Alias inversion**, for every `n`: for `r ∈ blockOffsets n`,
`∑_m U(-q_m) e^{i q_m · r / n} = 1`, `q_m = p + 2π m`. -/
theorem sum_boxMeanSymbol_mul_exp (p : ι → ℂ) {r : ι → ℤ}
    (hr : r ∈ blockOffsets (ι := ι) n) :
    ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint p m) *
      cexp (I * ∑ σ, aliasPoint p m σ * r σ / n) = 1 := by
  have hr' := mem_blockOffsets.1 hr
  have h1 : ∀ σ, ∑ j ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
      lineMeanSymbol n (-(p σ + 2 * π * j)) * cexp (I * (p σ + 2 * π * j) * r σ / n) = 1 :=
    fun σ ↦ sum_lineMeanSymbol_mul_exp (p σ) (mem_Ico.2 (hr' σ))
  calc ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint p m) *
        cexp (I * ∑ σ, aliasPoint p m σ * r σ / n)
      = ∑ m ∈ blockOffsets (ι := ι) n, ∏ σ, (lineMeanSymbol n (-(p σ + 2 * π * m σ)) *
          cexp (I * (p σ + 2 * π * m σ) * r σ / n)) := by
        refine sum_congr rfl fun m _ ↦ ?_
        rw [prod_mul_distrib, boxMeanSymbol, mul_sum, Complex.exp_sum]
        exact congrArg₂ (· * ·) rfl
          (prod_congr rfl fun σ _ ↦ by simp only [aliasPoint]; ring_nf)
    _ = ∏ σ, ∑ j ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
          lineMeanSymbol n (-(p σ + 2 * π * j)) * cexp (I * (p σ + 2 * π * j) * r σ / n) := by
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

/-- The coarse character of the block is the `U(-q_m)`-weighted sum of the alias waves, for
every `n`. -/
theorem torusChar_torusBlockIndex_eq_sum (p : ι → ZMod N) (x : ι → ZMod (n * N)) :
    torusChar N p (torusBlockIndex n N x) = ∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) * aliasWave n N p m x := by
  conv_rhs => rw [← torusBlockCenter_torusBlockIndex_add_torusBlockOffset x]
  simp only [aliasWave_torusBlockCenter_add, mul_left_comm _ (torusChar N p _), ← mul_sum]
  rw [sum_boxMeanSymbol_mul_exp _ (mem_blockOffsets.2 (torusBlockOffset_mem_box x)), mul_one]

/-- **The scalar pairing**, for every `n`:
`∑_x (∑_m U(-q_m) ẽ_m(x)) χ(x) = n^d ∑_z e_p(z) (Q' χ)(z)`. -/
theorem sum_sum_aliasWave_mul (p : ι → ZMod N) (χ : (ι → ZMod (n * N)) → ℝ) :
    ∑ x, (∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) *
      aliasWave n N p m x) * χ x =
        (n : ℂ) ^ Fintype.card ι * ∑ z, torusChar N p z * torusSiteAverage n N χ z := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  simp only [← torusChar_torusBlockIndex_eq_sum]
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

/-- **The bond pairing**, for every `n`: `n ∑_y (∑_m U(-q_m) V(-q_{m,μ}) ẽ_m(y)) A(y, μ) =
n^d ∑_z e_p(z) (Q A)(z, μ)`. -/
theorem sum_sum_aliasWave_mul_link (p : ι → ZMod N)
    (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) (μ : ι) :
    (n : ℂ) * ∑ y, (∑ m ∈ blockOffsets (ι := ι) n,
      boxMeanSymbol n (-aliasPoint (coarseAngle N p) m) *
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
  simp only [torusChar_torusBlockIndex_eq_sum, aliasWave_sub_nsmul_single, sum_mul]
  rw [Finset.sum_comm, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [pathMeanSymbol_eq_sum]
  simp only [mul_sum, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  simp only [q]
  field_simp

end Pairings

/-! ### Alias fields and the straight-line average -/

section AliasField

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [LinearOrder ι] in
/-- `∑_{r ∈ blockOffsets n} e^{i q · r / n} = n^d U(q)`. -/
theorem sum_blockOffsets_exp [DecidableEq ι] (q : ι → ℂ) :
    ∑ r ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, q σ * r σ / n) =
      (n : ℂ) ^ Fintype.card ι * boxMeanSymbol n q := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have h1 : ∀ σ, ∑ j ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
      cexp (I * (q σ * j / n)) = n * lineMeanSymbol n (q σ) := fun σ ↦ by
    rw [lineMeanSymbol, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, sum_Ico_segment_eq]
    refine sum_congr rfl fun k _ ↦ ?_
    congr 1
    generalize n / 2 = h
    push_cast
    ring
  calc ∑ r ∈ blockOffsets (ι := ι) n, cexp (I * ∑ σ, q σ * r σ / n)
      = ∑ r ∈ blockOffsets (ι := ι) n, ∏ σ, cexp (I * (q σ * r σ / n)) := by
        refine sum_congr rfl fun r _ ↦ ?_
        rw [mul_sum, Complex.exp_sum]
    _ = ∏ σ, ∑ j ∈ Ico (-((n / 2 : ℕ) : ℤ)) ((n : ℤ) - (n / 2 : ℕ)),
          cexp (I * (q σ * j / n)) := by
        rw [prod_univ_sum]
        rfl
    _ = _ := by
        rw [prod_congr rfl fun σ _ ↦ h1 σ, prod_mul_distrib, prod_const, card_univ, boxMeanSymbol]

variable (n N) in
/-- **An alias field**: `l ↦ ∑_m c_m(l.dir) ẽ_m(l.site)` for coefficients `c : alias → ι → ℂ`. -/
noncomputable def aliasField (p : ι → ZMod N) (c : (ι → ℤ) → ι → ℂ) :
    LatticeLink (ι → ZMod (n * N)) ι → ℂ :=
  fun l ↦ ∑ m ∈ blockOffsets (ι := ι) n, c m l.dir * aliasWave n N p m l.site

/-- **The straight-line average of an alias field**:
`Q (Re X)(z, μ) = Re (e_p(z) ∑_m c_m(μ) n U(q_m) V(q_{m,μ}))`. -/
theorem torusLineAverage_re_aliasField (p : ι → ZMod N) (c : (ι → ℤ) → ι → ℂ)
    (z : ι → ZMod N) (μ : ι) :
    torusLineAverage n N (fun l ↦ (aliasField n N p c l).re) ⟨z, μ⟩ =
      (torusChar N p z * ∑ m ∈ blockOffsets (ι := ι) n, c m μ * (n *
        boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
          pathMeanSymbol n (aliasPoint (coarseAngle N p) m μ))).re := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  have key : ∑ r ∈ blockOffsets (ι := ι) n, ∑ j ∈ range n, aliasField n N p c
      ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))) + j • Pi.single μ 1, μ⟩ =
        (n : ℂ) ^ Fintype.card ι * (torusChar N p z * ∑ m ∈ blockOffsets (ι := ι) n,
          c m μ * (n * boxMeanSymbol n (aliasPoint (coarseAngle N p) m) *
            pathMeanSymbol n (aliasPoint (coarseAngle N p) m μ))) := by
    simp only [aliasField, aliasWave_add_nsmul_single, aliasWave_torusBlockCenter_add]
    rw [(sum_congr rfl fun r _ ↦ Finset.sum_comm).trans Finset.sum_comm, mul_sum, mul_sum]
    refine sum_congr rfl fun m _ ↦ ?_
    have hj : ∑ j ∈ range n, cexp (I * aliasPoint (coarseAngle N p) m μ * j / n) =
        n * pathMeanSymbol n (aliasPoint (coarseAngle N p) m μ) := by
      rw [pathMeanSymbol_eq_sum, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul]
    have hr := sum_blockOffsets_exp (n := n) (aliasPoint (coarseAngle N p) m)
    calc _ = c m μ * torusChar N p z * ((∑ r ∈ blockOffsets (ι := ι) n,
          cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * r σ / n)) *
            ∑ j ∈ range n, cexp (I * aliasPoint (coarseAngle N p) m μ * j / n)) := by
          rw [sum_mul_sum, mul_sum (blockOffsets (ι := ι) n)]
          refine sum_congr rfl fun r _ ↦ ?_
          rw [mul_sum (range n)]
          refine sum_congr rfl fun j _ ↦ ?_
          ring
      _ = _ := by rw [hr, hj]; ring
  rw [torusLineAverage_apply]
  simp only [pathSum_replicate, sum_zsmul_single_one]
  rw [← mul_sum]
  simp only [← Complex.re_sum]
  rw [key, show ((n : ℂ) ^ Fintype.card ι) = (((n : ℝ) ^ Fintype.card ι : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast
      (NeZero.ne n))), one_mul]

end AliasField

/-! ### The alias equations of the minimiser symbol -/

section AliasSymbols

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℂ)

omit [Fintype ι] [DecidableEq ι] in
/-- `V(-q_{m,σ}) d(-q_{m,σ}) = ρ*(p_σ)`. -/
theorem pathMeanSymbol_mul_fineDiffSymbol_neg_aliasPoint (m : ι → ℤ) (σ : ι) :
    pathMeanSymbol n (-aliasPoint p m σ) * fineDiffSymbol n (-aliasPoint p m σ) =
      coarseDiffSymbol (-p σ) := by
  rw [pathMeanSymbol_mul_fineDiffSymbol, aliasPoint,
    show -(p σ + 2 * π * m σ) = -p σ + 2 * π * ((-m σ : ℤ) : ℂ) by push_cast; ring,
    coarseDiffSymbol_add_two_pi_mul]

omit [Fintype ι] [DecidableEq ι] in
/-- `V(q_{m,σ}) d(q_{m,σ}) = ρ(p_σ)`. -/
theorem pathMeanSymbol_mul_fineDiffSymbol_aliasPoint (m : ι → ℤ) (σ : ι) :
    pathMeanSymbol n (aliasPoint p m σ) * fineDiffSymbol n (aliasPoint p m σ) =
      coarseDiffSymbol (p σ) := by
  rw [pathMeanSymbol_mul_fineDiffSymbol, aliasPoint, coarseDiffSymbol_add_two_pi_mul]

omit [DecidableEq ι] in
/-- `∑_σ d_σ(q) d*_σ(q) = D(q)`. -/
theorem sum_fineDiffSymbol_neg_mul (q : ι → ℂ) :
    ∑ σ, fineDiffSymbol n (-q σ) * fineDiffSymbol n (q σ) = fineLapSymbol n q := by
  rw [fineLapSymbol]
  exact sum_congr rfl fun σ _ ↦ by rw [mul_comm, fineDiffSymbol_mul_neg]

/-- **The divergence equation in the alias class**:
`d*(q_m) · h_{·ν}(p, m) = U(-q_m) ω_ν / D(q_m)`. -/
theorem sum_fineDiffSymbol_neg_mul_lineLandauSymbol (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ σ, aliasN n p σ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (m : ι → ℤ)
    (ν : ι) :
    ∑ σ, fineDiffSymbol n (-aliasPoint p m σ) * lineLandauSymbol n p m σ ν =
      boxMeanSymbol n (-aliasPoint p m) * lineGaugeSymbol n p ν /
        fineLapSymbol n (aliasPoint p m) := by
  simp only [lineLandauSymbol_eq (n := n) p hD hN hG hPi m, mul_add, sum_add_distrib]
  have h1 : ∑ σ, fineDiffSymbol n (-aliasPoint p m σ) * (boxMeanSymbol n (-aliasPoint p m) *
      pathMeanSymbol n (-aliasPoint p m σ) * lineFormSymbol n p σ ν /
        fineLapSymbol n (aliasPoint p m)) =
      boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m) *
        ∑ σ, coarseDiffSymbol (-p σ) * lineFormSymbol n p σ ν := by
    rw [mul_sum]
    refine sum_congr rfl fun σ _ ↦ ?_
    rw [← pathMeanSymbol_mul_fineDiffSymbol_neg_aliasPoint (n := n) p m σ]
    ring
  have h2 : ∑ σ, fineDiffSymbol n (-aliasPoint p m σ) * (fineDiffSymbol n (aliasPoint p m σ) *
      boxMeanSymbol n (-aliasPoint p m) * lineGaugeSymbol n p ν /
        fineLapSymbol n (aliasPoint p m) ^ 2) =
      boxMeanSymbol n (-aliasPoint p m) * lineGaugeSymbol n p ν /
        fineLapSymbol n (aliasPoint p m) ^ 2 *
          ∑ σ, fineDiffSymbol n (-aliasPoint p m σ) * fineDiffSymbol n (aliasPoint p m σ) := by
    rw [mul_sum]
    exact sum_congr rfl fun σ _ ↦ by ring
  rw [h1, h2, sum_coarseDiffSymbol_mul_lineFormSymbol p hN hPi, sum_fineDiffSymbol_neg_mul]
  by_cases hDm : fineLapSymbol n (aliasPoint p m) = 0
  · simp [hDm]
  · field_simp
    ring

/-- **The curl equation in the alias class**:
`D(q_m) h_{μν} - d_μ(q_m) (d*(q_m) · h_{·ν}) = U(-q_m) V*_μ(q_m) Λ_{μν}`. -/
theorem fineLapSymbol_mul_lineLandauSymbol_sub (hD : fineLapSymbol n p ≠ 0)
    (hN : ∀ σ, aliasN n p σ ≠ 0) (hG : aliasNG n p ≠ 0) (hPi : aliasPi n p ≠ 0) (m : ι → ℤ)
    (hDm : fineLapSymbol n (aliasPoint p m) ≠ 0) (μ ν : ι) :
    fineLapSymbol n (aliasPoint p m) * lineLandauSymbol n p m μ ν -
        fineDiffSymbol n (aliasPoint p m μ) *
          ∑ σ, fineDiffSymbol n (-aliasPoint p m σ) * lineLandauSymbol n p m σ ν =
      boxMeanSymbol n (-aliasPoint p m) * pathMeanSymbol n (-aliasPoint p m μ) *
        lineFormSymbol n p μ ν := by
  rw [sum_fineDiffSymbol_neg_mul_lineLandauSymbol p hD hN hG hPi m,
    lineLandauSymbol_eq (n := n) p hD hN hG hPi m]
  field_simp
  ring

/-- **The averaging equation over the alias class**:
`∑_m U(q_m) V_μ(q_m) h_{μν}(p, m) = δ_{μν}`. -/
theorem sum_boxMeanSymbol_mul_pathMeanSymbol_mul_lineLandauSymbol
    (hD : fineLapSymbol n p ≠ 0) (hN : ∀ σ, aliasN n p σ ≠ 0) (hG : aliasNG n p ≠ 0)
    (hPi : aliasPi n p ≠ 0) (μ ν : ι) :
    ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint p m) *
        pathMeanSymbol n (aliasPoint p m μ) * lineLandauSymbol n p m μ ν =
      if μ = ν then 1 else 0 := by
  have hterm : ∀ m : ι → ℤ, boxMeanSymbol n (aliasPoint p m) *
      pathMeanSymbol n (aliasPoint p m μ) * lineLandauSymbol n p m μ ν =
        lineFormSymbol n p μ ν * (boxMeanSymbol n (aliasPoint p m) *
          boxMeanSymbol n (-aliasPoint p m) * (lineMeanSymbol n (aliasPoint p m μ) *
            lineMeanSymbol n (-aliasPoint p m μ)) / fineLapSymbol n (aliasPoint p m)) +
        coarseDiffSymbol (p μ) * lineGaugeSymbol n p ν * (boxMeanSymbol n (aliasPoint p m) *
          boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m) ^ 2) := fun m ↦ by
    rw [lineLandauSymbol_eq (n := n) p hD hN hG hPi m, ← pathMeanSymbol_mul_neg,
      ← pathMeanSymbol_mul_fineDiffSymbol_aliasPoint (n := n) p m μ]
    ring
  have h0 : (0 : ι → ℤ) ∈ blockOffsets (ι := ι) n := by
    rw [mem_blockOffsets]
    intro μ
    have := NeZero.pos n
    simp only [Pi.zero_apply]
    omega
  simp only [hterm, sum_add_distrib, ← mul_sum]
  rw [← add_sum_erase _ _ h0, ← add_sum_erase _ _ h0, aliasPoint_zero]
  have hX : ∑ m ∈ (blockOffsets (ι := ι) n).erase 0, boxMeanSymbol n (aliasPoint p m) *
      boxMeanSymbol n (-aliasPoint p m) * (lineMeanSymbol n (aliasPoint p m μ) *
        lineMeanSymbol n (-aliasPoint p m μ)) / fineLapSymbol n (aliasPoint p m) =
        aliasX n p μ := rfl
  have hY : ∑ m ∈ (blockOffsets (ι := ι) n).erase 0, boxMeanSymbol n (aliasPoint p m) *
      boxMeanSymbol n (-aliasPoint p m) / fineLapSymbol n (aliasPoint p m) ^ 2 =
        aliasY n p := rfl
  rw [hX, hY]
  have key := lineFormSymbol_mul_aliasN_add p hD hN hG hPi μ ν
  rw [aliasN, aliasNG] at key
  have e : (if μ = ν then (1 : ℂ) else 0) = (if μ = ν then fineLapSymbol n p else 0) /
      fineLapSymbol n p := by
    split_ifs
    · field_simp
    · simp
  rw [e, ← key]
  field_simp

end AliasSymbols

/-! ### Twisted waves: the curl and gauge pairings -/

section Twisted

variable {X : Type*} [AddCommGroup X] [Fintype X] (e : ι → X) {w : X → ℂ} {t : ι → ℂ}

omit [Fintype ι] [LinearOrder ι] in
theorem sum_mul_add_of_twist (ht : ∀ σ, t σ ≠ 0) (hw : ∀ x σ, w (x + e σ) = t σ * w x)
    (σ : ι) (f : X → ℂ) :
    ∑ x, w x * f (x + e σ) = (t σ)⁻¹ * ∑ x, w x * f x := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (e σ)) _ _ fun x ↦ ?_
  simp only [Equiv.coe_addRight, hw]
  field_simp [ht σ]

omit [Fintype ι] [LinearOrder ι] in
theorem sum_mul_sub_of_twist (hw : ∀ x σ, w (x + e σ) = t σ * w x) (σ : ι) (f : X → ℂ) :
    ∑ x, w x * f (x - e σ) = t σ * ∑ x, w x * f x := by
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight (e σ)) _ _ fun x ↦ ?_
  simp only [Equiv.subRight_apply]
  have := hw (x - e σ) σ
  rw [sub_add_cancel] at this
  rw [this]
  ring

/-- Sums over the ordered pairs `μ < ν` of `T μ ν + T ν μ` are sums over all pairs when `T` vanishes
on the diagonal. -/
theorem sum_lt_add_swap {M : Type*} [AddCommMonoid M] (T : ι → ι → M) (hT : ∀ μ, T μ μ = 0) :
    ∑ q : {q : ι × ι // q.1 < q.2}, (T q.1.1 q.1.2 + T q.1.2 q.1.1) = ∑ μ, ∑ ν, T μ ν := by
  classical
  have hsub : ∀ F : ι × ι → M, ∑ q : {q : ι × ι // q.1 < q.2}, F q.1 =
      ∑ q, if q.1 < q.2 then F q else 0 := fun F ↦ by
    rw [← sum_filter]
    exact (Finset.sum_subtype (univ.filter fun q : ι × ι ↦ q.1 < q.2) (fun q ↦ by simp) F).symm
  have hswap : ∑ q : ι × ι, (if q.1 < q.2 then T q.2 q.1 else 0) =
      ∑ q : ι × ι, if q.2 < q.1 then T q.1 q.2 else 0 :=
    Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ fun q ↦ rfl
  rw [sum_add_distrib, hsub (fun q ↦ T q.1 q.2), hsub (fun q ↦ T q.2 q.1), hswap,
    ← sum_add_distrib, ← Fintype.sum_prod_type']
  refine sum_congr rfl fun q _ ↦ ?_
  rcases lt_trichotomy q.1 q.2 with h | h | h
  · simp [h, not_lt.2 h.le]
  · simp [h, hT]
  · simp [h, not_lt.2 h.le]

/-- **The curl pairing of a twisted wave**: for `F(x, μ) = c_μ w(x)` with
`w(x + e_σ) = t_σ w(x)` and a real field `A`,
`⟨curl Re F, curl A⟩ = Re ∑_μ (∑_ν φ_{μν} (1 - t_ν⁻¹)) ∑_x w(x) A(x, μ)`,
`φ_{μν} = c_μ (1 - t_ν) - c_ν (1 - t_μ)`. -/
theorem sum_curl_re_mul_curl_of_twist (ht : ∀ σ, t σ ≠ 0) (hw : ∀ x σ, w (x + e σ) = t σ * w x)
    (c : ι → ℂ) (A : LatticeLink X ι → ℝ) :
    ∑ P, curl e (fun l ↦ (c l.dir * w l.site).re) P * curl e A P =
      (∑ μ, (∑ ν, (c μ * (1 - t ν) - c ν * (1 - t μ)) * (1 - (t ν)⁻¹)) *
        ∑ x, w x * A ⟨x, μ⟩).re := by
  set φ : ι → ι → ℂ := fun μ ν ↦ c μ * (1 - t ν) - c ν * (1 - t μ)
  set S : ι → ℂ := fun μ ↦ ∑ x, w x * A ⟨x, μ⟩
  have hcurl : ∀ P : LatticePlaquette X ι,
      curl e (fun l ↦ (c l.dir * w l.site).re) P = (w P.site * φ P.dir1 P.dir2).re := fun P ↦ by
    simp only [curl_apply, hw, φ, ← Complex.sub_re, ← Complex.add_re]
    congr 1
    ring
  have hpair : ∀ μ ν : ι, ∑ x, w x * φ μ ν * ((A ⟨x, μ⟩ + A ⟨x + e μ, ν⟩ - A ⟨x + e ν, μ⟩ -
      A ⟨x, ν⟩ : ℝ) : ℂ) = φ μ ν * (1 - (t ν)⁻¹) * S μ + φ ν μ * (1 - (t μ)⁻¹) * S ν := by
    intro μ ν
    have h1 := sum_mul_add_of_twist e ht hw μ (fun x ↦ (A ⟨x, ν⟩ : ℂ))
    have h2 := sum_mul_add_of_twist e ht hw ν (fun x ↦ (A ⟨x, μ⟩ : ℂ))
    have e1 : ∑ x, w x * φ μ ν * ((A ⟨x, μ⟩ + A ⟨x + e μ, ν⟩ - A ⟨x + e ν, μ⟩ - A ⟨x, ν⟩ : ℝ) : ℂ) =
        φ μ ν * (S μ + ∑ x, w x * (A ⟨x + e μ, ν⟩ : ℂ) - ∑ x, w x * (A ⟨x + e ν, μ⟩ : ℂ) -
          S ν) := by
      rw [show S μ + ∑ x, w x * (A ⟨x + e μ, ν⟩ : ℂ) - ∑ x, w x * (A ⟨x + e ν, μ⟩ : ℂ) - S ν =
          ∑ x, w x * ((A ⟨x, μ⟩ : ℂ) + A ⟨x + e μ, ν⟩ - A ⟨x + e ν, μ⟩ - A ⟨x, ν⟩) by
            simp only [S, ← sum_add_distrib, ← sum_sub_distrib]
            exact sum_congr rfl fun x _ ↦ by ring, mul_sum]
      exact sum_congr rfl fun x _ ↦ by push_cast; ring
    rw [e1, h1, h2]
    simp only [φ, S]
    ring
  calc ∑ P, curl e (fun l ↦ (c l.dir * w l.site).re) P * curl e A P
      = (∑ P : LatticePlaquette X ι, w P.site * φ P.dir1 P.dir2 * (curl e A P : ℂ)).re := by
        rw [Complex.re_sum]
        exact sum_congr rfl fun P _ ↦ by rw [hcurl, Complex.re_mul_ofReal]
    _ = (∑ q : {q : ι × ι // q.1 < q.2}, (φ q.1.1 q.1.2 * (1 - (t q.1.2)⁻¹) * S q.1.1 +
          φ q.1.2 q.1.1 * (1 - (t q.1.1)⁻¹) * S q.1.2)).re := by
        rw [sum_latticePlaquette_eq]
        congr 1
        refine sum_congr rfl fun q _ ↦ ?_
        rw [← hpair]
        simp only [curl_apply]
    _ = _ := by
        have h := sum_lt_add_swap (fun μ ν ↦ φ μ ν * (1 - (t ν)⁻¹) * S μ) fun μ ↦ by simp [φ]
        rw [h]
        congr 1
        exact sum_congr rfl fun μ _ ↦ by rw [sum_mul]

omit [LinearOrder ι] [Fintype X] in
/-- **The divergence of a twisted wave**: `δ Re F = Re ((∑_σ c_σ (t_σ⁻¹ - 1)) w)`. -/
theorem divergence_re_of_twist (ht : ∀ σ, t σ ≠ 0) (hw : ∀ x σ, w (x + e σ) = t σ * w x)
    (c : ι → ℂ) (x : X) :
    divergence e (fun l ↦ (c l.dir * w l.site).re) x =
      ((∑ σ, c σ * ((t σ)⁻¹ - 1)) * w x).re := by
  rw [divergence_apply, sum_mul, Complex.re_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h := hw (x - e σ) σ
  rw [sub_add_cancel] at h
  have h' : w (x - e σ) = (t σ)⁻¹ * w x := by rw [h]; field_simp [ht σ]
  rw [← Complex.sub_re, h']
  congr 1
  ring

omit [LinearOrder ι] in
/-- **The gauge pairing of a twisted wave**: `∑_x w(x) δ∇χ(x) = (∑_σ (1 - t_σ)(1 - t_σ⁻¹)) ∑ w χ`.
-/
theorem sum_mul_divergence_gradient_of_twist (ht : ∀ σ, t σ ≠ 0)
    (hw : ∀ x σ, w (x + e σ) = t σ * w x) (χ : X → ℝ) :
    ∑ x, w x * (divergence e (gradient e χ) x : ℂ) =
      (∑ σ, (1 - t σ) * (1 - (t σ)⁻¹)) * ∑ x, w x * χ x := by
  simp only [divergence_apply, gradient_apply, LatticeLink.target, sub_add_cancel]
  push_cast
  rw [sum_mul]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun σ _ ↦ ?_
  have h1 := sum_mul_add_of_twist e ht hw σ (fun x ↦ (χ x : ℂ))
  have h2 := sum_mul_sub_of_twist e hw σ (fun x ↦ (χ x : ℂ))
  have : ∑ x, w x * ((χ x : ℂ) - χ (x - e σ) - (χ (x + e σ) - χ x)) =
      2 * ∑ x, w x * χ x - ∑ x, w x * (χ (x - e σ) : ℂ) - ∑ x, w x * (χ (x + e σ) : ℂ) := by
    simp only [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ ↦ by ring
  rw [this, h1, h2, ← mul_sum]
  field_simp [ht σ]
  ring

end Twisted

/-! ### The pairings of alias fields -/

section AliasPairings

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [Fintype ι] [LinearOrder ι] in
theorem exp_div_eq_add (s : ℂ) : cexp (I * s / n) = 1 + fineDiffSymbol n s / n := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [fineDiffSymbol]
  field_simp
  ring

omit [Fintype ι] [LinearOrder ι] in
theorem inv_exp_div_eq_add (s : ℂ) : (cexp (I * s / n))⁻¹ = 1 + fineDiffSymbol n (-s) / n := by
  rw [← exp_div_eq_add, ← Complex.exp_neg]
  congr 1
  ring

omit [LinearOrder ι] in
theorem sum_curlCoeff_eq (q c : ι → ℂ) (μ : ι) :
    ∑ ν, (c μ * (1 - cexp (I * q ν / n)) - c ν * (1 - cexp (I * q μ / n))) *
        (1 - (cexp (I * q ν / n))⁻¹) =
      ((n : ℂ) ^ 2)⁻¹ * (fineLapSymbol n q * c μ -
        fineDiffSymbol n (q μ) * ∑ σ, fineDiffSymbol n (-q σ) * c σ) := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [← sum_fineDiffSymbol_neg_mul, sum_mul, mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun ν _ ↦ ?_
  rw [inv_exp_div_eq_add, exp_div_eq_add, exp_div_eq_add]
  field_simp
  ring

omit [LinearOrder ι] in
theorem sum_gaugeCoeff_eq (q : ι → ℂ) :
    ∑ σ, (1 - cexp (I * q σ / n)) * (1 - (cexp (I * q σ / n))⁻¹) =
      ((n : ℂ) ^ 2)⁻¹ * fineLapSymbol n q := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [← sum_fineDiffSymbol_neg_mul, mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [inv_exp_div_eq_add, exp_div_eq_add]
  field_simp
  ring

omit [LinearOrder ι] in
theorem sum_divCoeff_eq (q c : ι → ℂ) :
    ∑ σ, c σ * ((cexp (I * q σ / n))⁻¹ - 1) =
      (n : ℂ)⁻¹ * ∑ σ, fineDiffSymbol n (-q σ) * c σ := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [mul_sum]
  refine sum_congr rfl fun σ _ ↦ ?_
  rw [inv_exp_div_eq_add]
  field_simp
  ring

theorem re_aliasField_eq_sum (p : ι → ZMod N) (c : (ι → ℤ) → ι → ℂ) :
    (fun l ↦ (aliasField n N p c l).re) = ∑ m ∈ blockOffsets (ι := ι) n,
      fun l : LatticeLink (ι → ZMod (n * N)) ι ↦ (c m l.dir * aliasWave n N p m l.site).re := by
  funext l
  simp only [aliasField, Complex.re_sum, Finset.sum_apply]

/-- **The curl pairing of an alias field** with a real field `A`:
`⟨curl Re X, curl A⟩ = Re n⁻² ∑_m ∑_μ (D c_μ - d_μ (d* · c)) ∑_x ẽ_m(x) A(x, μ)`. -/
theorem sum_curl_re_aliasField_mul_curl (p : ι → ZMod N)
    (c : (ι → ℤ) → ι → ℂ) (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) :
    ∑ P, curl (Pi.single · 1) (fun l ↦ (aliasField n N p c l).re) P *
        curl (Pi.single · 1) A P =
      (((n : ℂ) ^ 2)⁻¹ * ∑ m ∈ blockOffsets (ι := ι) n, ∑ μ,
        (fineLapSymbol n (aliasPoint (coarseAngle N p) m) * c m μ -
          fineDiffSymbol n (aliasPoint (coarseAngle N p) m μ) *
            ∑ σ, fineDiffSymbol n (-aliasPoint (coarseAngle N p) m σ) * c m σ) *
          ∑ x, aliasWave n N p m x * A ⟨x, μ⟩).re := by
  rw [re_aliasField_eq_sum, map_sum]
  simp only [Finset.sum_apply, sum_mul]
  rw [sum_comm, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  rw [sum_curl_re_mul_curl_of_twist (Pi.single · 1) (fun σ ↦ Complex.exp_ne_zero _)
    (fun x σ ↦ aliasWave_add_single p m x σ) (c m) A]
  congr 1
  rw [mul_sum]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_curlCoeff_eq]
  ring

/-- **The gauge pairing of an alias field** with a real scalar `χ`:
`⟨δ Re X, δ ∇ χ⟩ = Re n⁻³ ∑_m D(q_m) (d*(q_m) · c_m) ∑_x ẽ_m(x) χ(x)`. -/
theorem sum_divergence_re_aliasField_mul (p : ι → ZMod N)
    (c : (ι → ℤ) → ι → ℂ) (χ : (ι → ZMod (n * N)) → ℝ) :
    ∑ x, divergence (Pi.single · 1) (fun l ↦ (aliasField n N p c l).re) x *
        divergence (Pi.single · 1) (gradient (Pi.single · 1) χ) x =
      (((n : ℂ) ^ 3)⁻¹ * ∑ m ∈ blockOffsets (ι := ι) n,
        fineLapSymbol n (aliasPoint (coarseAngle N p) m) *
          (∑ σ, fineDiffSymbol n (-aliasPoint (coarseAngle N p) m σ) * c m σ) *
            ∑ x, aliasWave n N p m x * χ x).re := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  rw [re_aliasField_eq_sum, map_sum]
  simp only [Finset.sum_apply, sum_mul]
  rw [sum_comm, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  simp only [divergence_re_of_twist (Pi.single · 1) (fun σ ↦ Complex.exp_ne_zero _)
    (fun x σ ↦ aliasWave_add_single p m x σ) (c m), ← Complex.re_mul_ofReal, ← Complex.re_sum]
  congr 1
  have h := sum_mul_divergence_gradient_of_twist (Pi.single · 1) (fun σ ↦ Complex.exp_ne_zero _)
    (fun x σ ↦ aliasWave_add_single (n := n) p m x σ) χ
  simp only [mul_assoc, ← mul_sum] at h ⊢
  rw [h, sum_gaugeCoeff_eq, sum_divCoeff_eq]
  field_simp

end AliasPairings

/-! ### The minimiser of a coarse plane wave -/

section PlaneWave

variable {n N : ℕ} [NeZero n] [NeZero N]

/-- The Euler system of one straight-line step, on the torus `(ℤ/n N)^ι`. -/
theorem eq_lineLandauMinimizer_one_iff (B : LatticeLink (ι → ZMod N) ι → ℝ)
    (A : LatticeLink (ι → ZMod (n * N)) ι → ℝ) :
    A = lineLandauMinimizer n N 1 B ↔
      torusLineAverage n N A = B ∧
        (∀ A' : LatticeLink (ι → ZMod (n * N)) ι → ℝ, torusLineAverage n N A' = 0 →
          ∑ P, curl (Pi.single · 1) A P * curl (Pi.single · 1) A' P = 0) ∧
        ∀ χ : (ι → ZMod (n * N)) → ℝ, torusSiteAverage n N χ = 0 →
          ∑ x, divergence (Pi.single · 1) A x *
            divergence (Pi.single · 1) (gradient (Pi.single · 1) χ) x = 0 :=
  eq_lineLandauMinimizer_iff_forall 1 B A

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
theorem coarseAngle_eq_ofReal (p : ι → ZMod N) :
    coarseAngle N p = fun σ ↦ ((2 * π * (p σ).valMinAbs / N : ℝ) : ℂ) := by
  funext σ
  simp only [coarseAngle]
  push_cast
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem abs_two_pi_mul_valMinAbs_div_le (x : ZMod N) : |2 * π * x.valMinAbs / N| ≤ π := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h1 : (|x.valMinAbs| : ℝ) * 2 ≤ N := by
    have := x.natAbs_valMinAbs_le
    have h2 : (x.valMinAbs.natAbs : ℝ) ≤ (N / 2 : ℕ) := by exact_mod_cast this
    have h3 : ((N / 2 : ℕ) : ℝ) * 2 ≤ N := by exact_mod_cast Nat.div_mul_le_self N 2
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    linarith
  rw [abs_div, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos, abs_of_pos hN, div_le_iff₀ hN]
  nlinarith [Real.pi_pos]

omit [Fintype ι] [LinearOrder ι] in
theorem two_pi_mul_valMinAbs_div_ne_zero {p : ι → ZMod N} (hp : p ≠ 0) :
    (fun σ ↦ 2 * π * (p σ).valMinAbs / N) ≠ 0 := by
  intro h
  apply hp
  funext σ
  have h1 := congrFun h σ
  simp only [Pi.zero_apply, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero, Real.pi_ne_zero,
    Int.cast_eq_zero, ZMod.valMinAbs_eq_zero, Nat.cast_eq_zero, false_or, NeZero.ne N,
    or_false] at h1
  exact h1

/-- **The straight-line minimiser of a coarse plane wave**: for every `n` and `p ≠ 0`,
`H (Re (a e_p ε_ν)) = Re ∑_m (a h_{·ν}(p̃, m) / n) ẽ_m`, `p̃ = coarseAngle N p`. -/
theorem lineLandauMinimizer_one_planeWave {p : ι → ZMod N} (hp : p ≠ 0) (a : ℂ)
    (ν : ι) :
    (lineLandauMinimizer n N 1
        (fun l ↦ (a * torusChar N p l.site * if l.dir = ν then 1 else 0).re) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) =
      fun l ↦ (aliasField n N p
        (fun m μ ↦ a * lineLandauSymbol n (coarseAngle N p) m μ ν / n) l).re := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  set pr : ι → ℝ := fun σ ↦ 2 * π * (p σ).valMinAbs / N
  have hpr : ∀ σ, |pr σ| ≤ π := fun σ ↦ abs_two_pi_mul_valMinAbs_div_le (p σ)
  have hP : coarseAngle N p = fun σ ↦ (pr σ : ℂ) := coarseAngle_eq_ofReal p
  have hD : fineLapSymbol n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact (fineLapSymbol_ofReal_pos_of_ne_zero (NeZero.ne n) hpr
      (two_pi_mul_valMinAbs_div_ne_zero hp)).ne'
  have hN : ∀ σ, aliasN n (coarseAngle N p) σ ≠ 0 := by
    rw [hP]; exact aliasN_ofReal_ne_zero (NeZero.ne n) hpr
  have hG : aliasNG n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact aliasNG_ofReal_ne_zero (NeZero.ne n) hpr
  have hPi : aliasPi n (coarseAngle N p) ≠ 0 := by
    rw [hP]; exact aliasPi_ofReal_ne_zero (NeZero.ne n) hpr
  have hDm : ∀ m ∈ blockOffsets (ι := ι) n,
      fineLapSymbol n (aliasPoint (coarseAngle N p) m) ≠ 0 := fun m hm ↦ by
    by_cases h0 : m = 0
    · rw [h0, aliasPoint_zero]; exact hD
    · rw [hP]; exact (fineLapSymbol_aliasPoint_pos hpr (mem_erase.2 ⟨h0, hm⟩)).ne'
  set P := coarseAngle N p
  set c : (ι → ℤ) → ι → ℂ := fun m μ ↦ a * lineLandauSymbol n P m μ ν / n
  have hdiv : ∀ m, ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ =
      a / n * (boxMeanSymbol n (-aliasPoint P m) * lineGaugeSymbol n P ν /
        fineLapSymbol n (aliasPoint P m)) := fun m ↦ by
    rw [← sum_fineDiffSymbol_neg_mul_lineLandauSymbol P hD hN hG hPi m, mul_sum]
    exact sum_congr rfl fun σ _ ↦ by simp only [c]; ring
  refine ((eq_lineLandauMinimizer_one_iff _ _).2 ⟨?_, ?_, ?_⟩).symm
  · funext ⟨z, μ⟩
    rw [torusLineAverage_re_aliasField]
    congr 1
    have h := sum_boxMeanSymbol_mul_pathMeanSymbol_mul_lineLandauSymbol P hD hN hG hPi μ ν
    calc torusChar N p z * ∑ m ∈ blockOffsets (ι := ι) n, c m μ * (n *
          boxMeanSymbol n (aliasPoint P m) * pathMeanSymbol n (aliasPoint P m μ))
        = a * torusChar N p z * ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (aliasPoint P m) *
            pathMeanSymbol n (aliasPoint P m μ) * lineLandauSymbol n P m μ ν := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          simp only [c]
          field_simp
      _ = _ := by rw [h]
  · intro A' hA'
    rw [sum_curl_re_aliasField_mul_curl]
    have hterm : ∀ m ∈ blockOffsets (ι := ι) n, ∀ μ,
        fineLapSymbol n (aliasPoint P m) * c m μ - fineDiffSymbol n (aliasPoint P m μ) *
          ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ =
        a / n * lineFormSymbol n P μ ν * (boxMeanSymbol n (-aliasPoint P m) *
          pathMeanSymbol n (-aliasPoint P m μ)) := fun m hm μ ↦ by
      have h := fineLapSymbol_mul_lineLandauSymbol_sub P hD hN hG hPi m (hDm m hm) μ ν
      rw [hdiv m, ← sum_fineDiffSymbol_neg_mul_lineLandauSymbol P hD hN hG hPi m]
      simp only [c]
      linear_combination (a / n) * h
    have hzero : ∀ μ, ∑ y, (∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
        pathMeanSymbol n (-aliasPoint P m μ) * aliasWave n N p m y) * A' ⟨y, μ⟩ = 0 := fun μ ↦ by
      have h := sum_sum_aliasWave_mul_link p A' μ
      simp only [hA', Pi.zero_apply, Complex.ofReal_zero, mul_zero, sum_const_zero] at h
      exact (mul_eq_zero.1 h).resolve_left hn0
    have h1 : ∑ m ∈ blockOffsets (ι := ι) n, ∑ μ, (fineLapSymbol n (aliasPoint P m) * c m μ -
        fineDiffSymbol n (aliasPoint P m μ) *
          ∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ) *
            ∑ x, aliasWave n N p m x * A' ⟨x, μ⟩ =
        ∑ μ, a / n * lineFormSymbol n P μ ν * ∑ m ∈ blockOffsets (ι := ι) n,
          boxMeanSymbol n (-aliasPoint P m) * pathMeanSymbol n (-aliasPoint P m μ) *
            ∑ x, aliasWave n N p m x * A' ⟨x, μ⟩ := by
      rw [sum_comm]
      refine sum_congr rfl fun μ _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [hterm m hm μ]
      ring
    have h2 : ∀ μ, ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
        pathMeanSymbol n (-aliasPoint P m μ) * ∑ x, aliasWave n N p m x * A' ⟨x, μ⟩ =
        ∑ y, (∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
          pathMeanSymbol n (-aliasPoint P m μ) * aliasWave n N p m y) * A' ⟨y, μ⟩ := fun μ ↦ by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m _ ↦ sum_congr rfl fun x _ ↦ by ring
    rw [h1]
    simp only [h2, hzero, mul_zero, sum_const_zero, Complex.zero_re]
  · intro χ hχ
    rw [sum_divergence_re_aliasField_mul]
    have hzero : ∑ x, (∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
        aliasWave n N p m x) * χ x = 0 := by
      have hpair := sum_sum_aliasWave_mul (n := n) p χ
      rw [hpair, hχ]
      simp
    have h1 : ∑ m ∈ blockOffsets (ι := ι) n, fineLapSymbol n (aliasPoint P m) *
        (∑ σ, fineDiffSymbol n (-aliasPoint P m σ) * c m σ) *
          ∑ x, aliasWave n N p m x * χ x =
        a / n * lineGaugeSymbol n P ν * ∑ m ∈ blockOffsets (ι := ι) n,
          boxMeanSymbol n (-aliasPoint P m) * ∑ x, aliasWave n N p m x * χ x := by
      rw [mul_sum]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [hdiv m]
      field_simp [hDm m hm]
    have h2 : ∑ m ∈ blockOffsets (ι := ι) n, boxMeanSymbol n (-aliasPoint P m) *
        ∑ x, aliasWave n N p m x * χ x = ∑ x, (∑ m ∈ blockOffsets (ι := ι) n,
          boxMeanSymbol n (-aliasPoint P m) * aliasWave n N p m x) * χ x := by
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun m _ ↦ sum_congr rfl fun x _ ↦ by ring
    rw [h1, h2, hzero, mul_zero, mul_zero, Complex.zero_re]

end PlaneWave

/-! ### The kernel -/

section ZeroMomentum

variable {n : ℕ} [NeZero n]

/-- `u(2π k) = 0` unless `n ∣ k`. -/
theorem lineMeanSymbol_two_pi_mul_eq_zero {k : ℤ} (hk : ¬ (n : ℤ) ∣ k) :
    lineMeanSymbol n (2 * π * k) = 0 := by
  rw [lineMeanSymbol]
  have h := sum_segment_exp_eq_zero (n := n) hk
  rw [sum_Ico_segment_eq] at h
  rw [show ∑ j ∈ range n, cexp (I * (2 * π * k) * ((j : ℂ) - (n / 2 : ℕ)) / n) =
      ∑ j ∈ range n, cexp (2 * π * I * (((j : ℤ) - (n / 2 : ℕ) : ℤ) : ℂ) * k / n) from
    sum_congr rfl fun j _ ↦ by congr 1; generalize n / 2 = h; push_cast; ring, h, mul_zero]

omit [NeZero n] in
/-- The offsets of a block of side `n` are smaller than `n` in absolute value, for every `n`. -/
theorem natAbs_lt_of_mem_blockOffsets {m : ι → ℤ} (hm : m ∈ blockOffsets n)
    (σ : ι) : (m σ).natAbs < n := by
  have hb := mem_blockOffsets.1 hm σ
  omega

/-- The reflected block mean `U(-q_m)` of a nonzero alias of the zero momentum vanishes, for
every `n`. -/
theorem boxMeanSymbol_neg_aliasPoint_zero_eq_zero {m : ι → ℤ}
    (hm : m ∈ nonzeroAliases (ι := ι) n) : boxMeanSymbol n (-aliasPoint 0 m) = 0 := by
  obtain ⟨hm0, hmb⟩ := mem_erase.1 hm
  obtain ⟨σ, hσ⟩ : ∃ σ, m σ ≠ 0 := by
    by_contra! h
    exact hm0 (funext h)
  refine prod_eq_zero (mem_univ σ) ?_
  simp only [Pi.neg_apply, aliasPoint, Pi.zero_apply, zero_add,
    show -(2 * (π : ℂ) * (m σ : ℂ)) = 2 * π * ((-m σ : ℤ) : ℂ) by push_cast; ring]
  refine lineMeanSymbol_two_pi_mul_eq_zero fun hd ↦ hσ ?_
  have := natAbs_lt_of_mem_blockOffsets hmb σ
  exact neg_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd (by
    rw [Int.abs_eq_natAbs, Int.natAbs_neg]; exact_mod_cast this))

/-- **At zero momentum the kernel symbol is the identity**: `K_{μν}(0; r) = δ_{μν}`, for every
`n`. -/
theorem lineLandauKernelSymbol_zero (r : ι → ℝ) (μ ν : ι) :
    lineLandauKernelSymbol n 0 r μ ν = if μ = ν then 1 else 0 := by
  have h0 : (0 : ι → ℤ) ∈ blockOffsets (ι := ι) n := by
    rw [mem_blockOffsets]
    intro μ
    have := NeZero.pos n
    simp only [Pi.zero_apply]
    omega
  have hU : boxMeanSymbol n (0 : ι → ℂ) = 1 := by
    simp [boxMeanSymbol, lineMeanSymbol_zero (NeZero.ne n)]
  have hD : fineLapSymbol n (0 : ι → ℂ) = 0 := by simp [fineLapSymbol, fineSineSymbol]
  have hNμ : aliasN n 0 μ = 1 := by
    simp [aliasN, hU, hD, lineMeanSymbol_zero (NeZero.ne n)]
  have hV : pathMeanSymbol n 0 = 1 := by
    simp [pathMeanSymbol, lineMeanSymbol_zero (NeZero.ne n)]
  have hd : fineDiffSymbol n 0 = 0 := by simp [fineDiffSymbol]
  rw [lineLandauKernelSymbol, ← add_sum_erase _ _ h0,
    sum_eq_zero (s := (blockOffsets (ι := ι) n).erase 0) fun m hm ↦ ?_]
  · unfold lineLandauSymbol
    simp only [aliasPoint_zero, ↓reduceIte, Pi.zero_apply, neg_zero, hd, hU, hNμ, hV, zero_mul,
      add_zero, mul_zero, sum_const_zero, Complex.exp_zero, one_mul]
    split_ifs <;> simp
  · unfold lineLandauSymbol
    rw [ite_eq_right_of_eq_false _ _ (eq_false (mem_erase.1 hm).1),
      boxMeanSymbol_neg_aliasPoint_zero_eq_zero hm]
    simp

end ZeroMomentum

section Kernel

variable {n N : ℕ} [NeZero n] [NeZero N]

omit [Fintype ι] [LinearOrder ι] [NeZero N] in
@[simp]
theorem coarseAngle_zero : coarseAngle N (0 : ι → ZMod N) = 0 := by
  funext σ
  simp [coarseAngle]

/-- **The coarse delta in plane waves**: `δ_{(z', ν)} = Re ∑_p N^{-d} \bar e_p(z') e_p ε_ν`. -/
theorem single_eq_sum_planeWave (z' : ι → ZMod N) (ν : ι) :
    (Pi.single (⟨z', ν⟩ : LatticeLink (ι → ZMod N) ι) (1 : ℝ)) =
      ∑ p, fun l : LatticeLink (ι → ZMod N) ι ↦ (((N : ℂ) ^ Fintype.card ι)⁻¹ *
        star (torusChar N p z') * torusChar N p l.site * if l.dir = ν then 1 else 0).re := by
  have hN : (N : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (NeZero.ne N))
  funext ⟨z, μ⟩
  simp only [Finset.sum_apply, ← Complex.re_sum]
  have h := sum_star_torusChar_mul_torusChar (M := N) z' z
  simp only [torusChar_comm z', torusChar_comm z] at h
  rw [show ∑ p, ((N : ℂ) ^ Fintype.card ι)⁻¹ * star (torusChar N p z') * torusChar N p z *
      (if μ = ν then 1 else 0) = ((N : ℂ) ^ Fintype.card ι)⁻¹ * (if μ = ν then 1 else 0) *
        ∑ p, star (torusChar N p z') * torusChar N p z by
    rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring, h]
  by_cases hz : z = z' <;> by_cases hμ : μ = ν
  · subst hz hμ; simp [hN]
  · simp [hμ, LatticeLink.ext_iff]
  · simp [LatticeLink.ext_iff, hz, Ne.symm hz]
  · simp [LatticeLink.ext_iff, hz, Ne.symm hz]

/-- **The kernel of one straight-line step at one momentum**: for every coefficient `a`, at the
fine link `(n z + ⌊n/2⌋ + r, μ)`, `H(Re (a e_p ε_ν)) = n⁻¹ Re (a e_p(z) K_{μν}(p̃; r / n))`,
`p̃ = coarseAngle N p`. -/
theorem lineLandauMinimizer_one_planeWave_apply (a : ℂ) (p : ι → ZMod N) (ν : ι)
    (z : ι → ZMod N) {r : ι → ℤ} (μ : ι) :
    (lineLandauMinimizer n N 1 (fun l ↦ (a * torusChar N p l.site *
        if l.dir = ν then 1 else 0).re) :
          LatticeLink (ι → ZMod (n * N)) ι → ℝ) ⟨torusBlockCenter n N z +
            (fun σ ↦ (r σ : ZMod (n * N))), μ⟩ =
      (n : ℝ)⁻¹ * (a * torusChar N p z *
        lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν).re := by
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
  by_cases hp : p = 0
  · subst hp
    set f : ι → ℝ := fun μ ↦ a.re * if μ = ν then 1 else 0 with hf
    have hconst : (fun l : LatticeLink (ι → ZMod N) ι ↦ (a * torusChar N 0 l.site *
        if l.dir = ν then 1 else 0).re) = fun l ↦ f l.dir := by
      funext l
      simp only [torusChar_zero_left, mul_one, hf]
      split_ifs <;> simp only [mul_one, mul_zero, Complex.zero_re]
    rw [hconst]
    refine (congrFun (lineLandauMinimizer_dirConst (L := n) (N := N) (ι := ι) 1 f)
      ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))), μ⟩).trans ?_
    rw [coarseAngle_zero, lineLandauKernelSymbol_zero]
    simp only [torusChar_zero_left, mul_one, pow_one, hf]
    split_ifs <;> simp only [mul_one, mul_zero, Complex.zero_re]
  rw [lineLandauMinimizer_one_planeWave hp]
  simp only [aliasField, aliasWave_torusBlockCenter_add]
  rw [← Complex.re_ofReal_mul]
  congr 1
  rw [lineLandauKernelSymbol, mul_sum, mul_sum]
  refine sum_congr rfl fun m _ ↦ ?_
  have he : cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * r σ / n) =
      cexp (I * ∑ σ, aliasPoint (coarseAngle N p) m σ * ((r σ : ℝ) / n : ℝ)) := by
    congr 2
    refine sum_congr rfl fun σ _ ↦ ?_
    push_cast
    ring
  rw [he]
  push_cast
  field_simp

/-- **The kernel of the straight-line minimiser of one step** (every `n`): at the fine link
`(n z + ⌊n/2⌋ + r, μ)`, `r ∈ blockOffsets n`,
`H(δ_{(z', ν)}) = n⁻¹ Re (N^{-d} ∑_p e_p(z - z') K_{μν}(p̃; r / n))`, `p̃ = coarseAngle N p`. -/
theorem lineLandauMinimizer_one_single_apply (z' : ι → ZMod N) (ν : ι)
    (z : ι → ZMod N) (r : ι → ℤ) (μ : ι) :
    (lineLandauMinimizer n N 1 (Pi.single ⟨z', ν⟩ 1) :
        LatticeLink (ι → ZMod (n * N)) ι → ℝ)
          ⟨torusBlockCenter n N z + (fun σ ↦ (r σ : ZMod (n * N))), μ⟩ =
      (n : ℝ)⁻¹ * (((N : ℂ) ^ Fintype.card ι)⁻¹ * ∑ p, torusChar N p (z - z') *
        lineLandauKernelSymbol n (coarseAngle N p) (fun σ ↦ (r σ : ℝ) / n) μ ν).re := by
  have hstar : ∀ p, star (torusChar N p z') * torusChar N p z = torusChar N p (z - z') :=
    fun p ↦ by rw [torusChar_comm p z', star_torusChar, torusChar_comm, sub_eq_neg_add,
      torusChar_add_right, mul_comm]
  rw [single_eq_sum_planeWave, map_sum]
  simp only [Finset.sum_apply]
  simp only [lineLandauMinimizer_one_planeWave_apply]
  rw [← mul_sum, ← Complex.re_sum, mul_sum]
  congr 2
  exact sum_congr rfl fun p _ ↦ by rw [← hstar p]; ring

end Kernel

end LatticeGauge.Abelian
