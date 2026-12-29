/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparedAnnulus
public import GibbsMeasure.Model.LatticeGauge.LargeField.ShellFilling

/-!
# The running-minimum length along the printed flow, and the last-annulus threshold of YM4_500

`YM4_sketch_500.tex` (Yang--Mills-LLM-experiment `5d883a6`; cited `500:L…`): the size `Ř_k` is
the smallest power of `L` not less than `(log min_{i≤k} x_i)^r` (500:L17334), the waiting depth
is `𝖭_j = Ř_j` (500:L6035) and the printed flow is `λ♯(j - i) - c₅ ≤ x_i - x_j ≤ B♯(j - i)`,
`i ≤ j` (500:L7514), `x_j = g_j⁻²`. Codex rs92 (2.4a): at explicit floors on `x_i`,
`Ř_{h+1} ≤ L Ř_i` for `h = i - 𝖭_i`, so a last internal annulus of bond diameter
`D ≤ C_b L M Ř_{h+1}` has `D ≤ C_b L² M Ř_i`, and the filling `3 D²` of the shell of nested boxes
meets the threshold of CMP 122 (1989) 355, p. 382, B:807, with the printed `24`.

* `BalabanParameters.lengthR_le_mul_lengthR`: `(log y′)^r ≤ L (log y)^r` gives `R(y′) ≤ L R(y)`.
* `log_pow_le_mul_log_pow`: `1 < y ≤ y′ ≤ 3 y` and `r log 3 ≤ log L · log y` give
  `(log y′)^r ≤ L (log y)^r`.
* `sub_le_inf'_of_flow`: the lower flow keeps the running minimum within `c₅` of `x_i`.
* **`BalabanParameters.lengthR_inf'_le_mul`**: `Ř_{h+1} ≤ L Ř_i` (rs92 (2.4a)).
* `LargeField.IsDynamicClass.lengthR_inf'_le_mul`: the same at a component of the dynamic class
  with the waiting depth `𝖭_j = Ř_j` (its depth `k_♭ ≥ 1` is the depth hypothesis).
* `eventually_flow_floors`: the floors hold at weak coupling (all large `x_i`).
* **`norm_argSelfAdjoint_lt_of_annulusWord_inf'`**: the threshold `δ′/(24 Ř_i⁴)` on the shell of
  nested boxes, from the diameter bound `D ≤ C_b L M Ř_{h+1}` through the flow.
* **`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus`**: the same threshold on
  the actual prepared last annulus of a component of the dynamic class (a box shell on the `V_h`
  lattice, `LargeField.IsDynamicClass.exists_preparedAnnulus_eq_box`), its diameter
  `D ≤ 100 L M Ř_{h+1}` proved.
* **`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_of_background`**: the
  same with `δ′_j = A₁ g t^{p₁}`, the background remainder discharged by `background_remainder_le`
  (`K = 5 D`, `β₀ = 0`, `C = 100 L² M`, `R = N = Ř_k`); its input is the background estimate.

**Scope.** YM4_500 boxed class; NOT CMP 122's original histories. Reduction, NOT the source
statement: the one analytic input is the background estimate `η ≤ c L^{-Ř_k} ε_j` (CMP 122a
(1.79)–(1.80), CMP 122 (1989) 355, B:797; Divergences RS44-FILLING, YM4-STRONG-MASS), and the
fields are read on the integer chart of the shell (for fields on the `V_h` torus itself:
`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_torus` and
`…_of_background_torus`, `LargeField.FreeEvolution`).
-/

@[expose] public section

namespace LatticeGauge

namespace BalabanParameters

/-- **One more power of `L`**: `(log y′)^r ≤ L (log y)^r` gives `R(y′) ≤ L R(y)`, both being least
powers of `L`. -/
theorem lengthR_le_mul_lengthR (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) {y y' : ℝ}
    (h : Real.log y' ^ 𝔭.r ≤ L * Real.log y ^ 𝔭.r) : 𝔭.lengthR L y' ≤ L * 𝔭.lengthR L y := by
  have h1 : Real.log y' ^ 𝔭.r ≤ ((L ^ (Nat.clog L ⌈Real.log y ^ 𝔭.r⌉₊ + 1) : ℕ) : ℝ) := by
    rw [pow_succ' L, Nat.cast_mul]
    exact h.trans (mul_le_mul_of_nonneg_left (𝔭.le_lengthR hL y) (by positivity))
  unfold lengthR
  rw [← pow_succ' L]
  exact Nat.pow_le_pow_right (by omega) (Nat.clog_le_of_le_pow (Nat.ceil_le.2 h1))

end BalabanParameters

/-- **A factor `3` costs one power of `L`** (Codex rs92 (2.4a)): if `1 < y ≤ y′ ≤ 3 y` and
`r log 3 ≤ log L · log y`, then `(log y′)^r ≤ L (log y)^r`, by `(1 + u)^r ≤ e^{r u}`. -/
theorem log_pow_le_mul_log_pow (r : ℕ) {L : ℕ} (hL : 0 < L) {y y' : ℝ} (hy : 1 < y)
    (hyy' : y ≤ y') (hy' : y' ≤ 3 * y) (hlog : r * Real.log 3 ≤ Real.log L * Real.log y) :
    Real.log y' ^ r ≤ L * Real.log y ^ r := by
  have hl : 0 < Real.log y := Real.log_pos hy
  have h0 : 0 ≤ Real.log y' := Real.log_nonneg (by linarith)
  have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  have h1 : Real.log y' ≤ Real.log 3 + Real.log y := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) hy'
  have hu : (r : ℝ) * (Real.log 3 / Real.log y) ≤ Real.log L := by
    rw [← mul_div_assoc, div_le_iff₀ hl]
    exact hlog
  have hsplit : Real.log 3 + Real.log y = Real.log y * (1 + Real.log 3 / Real.log y) := by
    field_simp
    ring
  have hexp : 1 + Real.log 3 / Real.log y ≤ Real.exp (Real.log 3 / Real.log y) := by
    linarith [Real.add_one_le_exp (Real.log 3 / Real.log y)]
  have hu0 : 0 ≤ 1 + Real.log 3 / Real.log y := by
    have := div_nonneg h3 hl.le
    linarith
  calc Real.log y' ^ r ≤ (Real.log 3 + Real.log y) ^ r := pow_le_pow_left₀ h0 h1 r
    _ = Real.log y ^ r * (1 + Real.log 3 / Real.log y) ^ r := by rw [hsplit, mul_pow]
    _ ≤ Real.log y ^ r * Real.exp (Real.log 3 / Real.log y) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hexp r) (by positivity)
    _ = Real.log y ^ r * Real.exp (r * (Real.log 3 / Real.log y)) := by rw [Real.exp_nat_mul]
    _ ≤ Real.log y ^ r * L := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        calc Real.exp (r * (Real.log 3 / Real.log y)) ≤ Real.exp (Real.log L) :=
              Real.exp_le_exp.2 hu
          _ = L := Real.exp_log (by exact_mod_cast hL)
    _ = L * Real.log y ^ r := mul_comm _ _

/-- **The running minimum stays within `c₅`** (the printed lower flow, 500:L7514): if
`λ (i - a) - c₅ ≤ x_a - x_i` for `a ≤ i`, with `λ ≥ 0`, then `min_{a ≤ i} x_a ≥ x_i - c₅`. -/
theorem sub_le_inf'_of_flow {x : ℕ → ℝ} {lam c₅ : ℝ} (hlam : 0 ≤ lam) {i : ℕ}
    (hflow : ∀ a, a ≤ i → lam * ((i : ℝ) - a) - c₅ ≤ x a - x i) :
    x i - c₅ ≤ (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one x := by
  refine Finset.le_inf' _ _ fun a ha ↦ ?_
  have ha' : a ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have h1 := hflow a ha'
  have h2 : (0 : ℝ) ≤ (i : ℝ) - a := sub_nonneg.2 (by exact_mod_cast ha')
  linarith [mul_nonneg hlam h2]

namespace BalabanParameters

/-- **`Ř_{h+1} ≤ L Ř_i` along the printed flow** (Codex rs92 (2.4a); 500:L7514, L17334, L6035):
let `u` (the source's `x_j = g_j⁻²`) satisfy the printed flow
`λ (b - a) - c₅ ≤ u_a - u_b ≤ B (b - a)` for `a ≤ b ≤ K`, with `λ, B ≥ 0`, put
`y_j = min_{a ≤ j} u_a` and `Ř_j = R(y_j)`. At a level `i ≤ K` of depth `Ř_i ≤ i`
(`h = i - Ř_i`) with the explicit floors `2 c₅ ≤ u_i`, `1 ≤ log u_i - log 2`,
`B L (log u_i)^r ≤ u_i / 2` and `r log 3 ≤ log L (log u_i - log 2)`: `Ř_{h+1} ≤ L Ř_i`. -/
theorem lengthR_inf'_le_mul (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {K i : ℕ} (hiK : i ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hdepth : 𝔭.lengthR L ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) ≤ i)
    (hc₅ : 2 * c₅ ≤ u i) (h2 : 1 ≤ Real.log (u i) - Real.log 2)
    (hBu : B * L * Real.log (u i) ^ 𝔭.r ≤ u i / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u i) - Real.log 2)) :
    𝔭.lengthR L ((Finset.range (i - 𝔭.lengthR L
        ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
          Finset.nonempty_range_add_one u) ≤
      L * 𝔭.lengthR L ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) := by
  set yi := (Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u with hyi
  set Ri := 𝔭.lengthR L yi with hRi
  have hR0 : 0 < Ri := by exact_mod_cast 𝔭.lengthR_pos (L := L) (by omega) yi
  obtain ⟨h₀, hh₀⟩ : ∃ h₀, i = h₀ + Ri := ⟨i - Ri, by omega⟩
  rw [show i - Ri = h₀ by omega]
  have hle : h₀ + 1 ≤ i := by omega
  have hyi_ge : u i - c₅ ≤ yi := sub_le_inf'_of_flow hlam fun a ha ↦ (hflow a i ha hiK).1
  have hyi_le : yi ≤ u i := Finset.inf'_le _ (Finset.self_mem_range_succ i)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hu0 : 0 < u i := by
    have hpow : 0 ≤ Real.log (u i) ^ 𝔭.r := pow_nonneg (by linarith) _
    have hBL : 0 ≤ B * L * Real.log (u i) ^ 𝔭.r :=
      mul_nonneg (mul_nonneg hB (Nat.cast_nonneg L)) hpow
    rcases (show 0 ≤ u i by linarith).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at h2
      linarith
  have hyi_half : u i / 2 ≤ yi := by linarith
  have hlogyi : Real.log (u i) - Real.log 2 ≤ Real.log yi := by
    rw [← Real.log_div hu0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) hyi_half
  have hyi0 : 0 < yi := by linarith
  have hyi1 : 1 < yi := by
    by_contra hc
    have := Real.log_nonpos hyi0.le (not_lt.1 hc)
    linarith
  have hRlt := 𝔭.lengthR_lt hL (show 1 ≤ Real.log yi by linarith)
  have hpow : Real.log yi ^ 𝔭.r ≤ Real.log (u i) ^ 𝔭.r :=
    pow_le_pow_left₀ (by linarith) (Real.log_le_log hyi0 hyi_le) _
  have hBR : B * Ri ≤ u i / 2 := by
    calc B * Ri ≤ B * (L * Real.log yi ^ 𝔭.r) := mul_le_mul_of_nonneg_left hRlt.le hB
      _ ≤ B * (L * Real.log (u i) ^ 𝔭.r) := by gcongr
      _ = B * L * Real.log (u i) ^ 𝔭.r := by ring
      _ ≤ u i / 2 := hBu
  have hup := (hflow (h₀ + 1) i hle hiK).2
  have hcast : ((i : ℕ) : ℝ) - ((h₀ + 1 : ℕ) : ℝ) ≤ Ri := by
    rw [hh₀]
    push_cast
    linarith
  have hyh_le : (Finset.range (h₀ + 1 + 1)).inf' Finset.nonempty_range_add_one u ≤ u (h₀ + 1) :=
    Finset.inf'_le _ (Finset.self_mem_range_succ _)
  have hyh_ge : yi ≤ (Finset.range (h₀ + 1 + 1)).inf' Finset.nonempty_range_add_one u :=
    Finset.inf'_mono u (Finset.range_subset_range.2 (by omega)) Finset.nonempty_range_add_one
  have hyh3 : (Finset.range (h₀ + 1 + 1)).inf' Finset.nonempty_range_add_one u ≤ 3 * yi := by
    linarith [mul_le_mul_of_nonneg_left hcast hB]
  refine 𝔭.lengthR_le_mul_lengthR (by omega) (log_pow_le_mul_log_pow 𝔭.r (by omega) hyi1
    hyh_ge hyh3 ?_)
  have hL0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  linarith [mul_le_mul_of_nonneg_left hlogyi hL0]

/-- **`R` is monotone above `1`**: `1 ≤ y ≤ y′` gives `R(y) ≤ R(y′)` (`L ≥ 1`). -/
theorem lengthR_le_lengthR (𝔭 : BalabanParameters) {L : ℕ} (hL : 0 < L) {y y' : ℝ}
    (hy : 1 ≤ y) (h : y ≤ y') : 𝔭.lengthR L y ≤ 𝔭.lengthR L y' := by
  unfold lengthR
  have h1 : Real.log y ^ 𝔭.r ≤ Real.log y' ^ 𝔭.r :=
    pow_le_pow_left₀ (Real.log_nonneg hy) (Real.log_le_log (by linarith) h) _
  exact Nat.pow_le_pow_right hL (Nat.clog_mono_right L (Nat.ceil_mono h1))

/-- **The floors bound the running minimum**: under the floors of `lengthR_inf'_le_mul` at `k`,
`y_k = min_{a ≤ k} u_a` satisfies `u_k / 2 ≤ y_k`, `1 < y_k` and `log u_k - log 2 ≤ log y_k`, and
`B ≤ u_k / 4`. -/
theorem floors_inf' (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ} {lam c₅ B : ℝ}
    {K k : ℕ} (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2) :
    u k / 2 ≤ (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u ∧
      1 < (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u ∧
      Real.log (u k) - Real.log 2 ≤
        Real.log ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) ∧ B ≤ u k / 4 := by
  set yk := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u with hyk
  have hyk_ge : u k - c₅ ≤ yk := sub_le_inf'_of_flow hlam fun a ha ↦ (hflow a k ha hkK).1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : 1 ≤ Real.log (u k) := by linarith
  have hpow : 1 ≤ Real.log (u k) ^ 𝔭.r := one_le_pow₀ hl1
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hu0 : 0 < u k := by
    have hBL : 0 ≤ B * L * Real.log (u k) ^ 𝔭.r := by positivity
    rcases (show 0 ≤ u k by linarith).lt_or_eq with h | h
    · exact h
    · rw [← h, Real.log_zero] at h2
      linarith
  have hhalf : u k / 2 ≤ yk := by linarith
  have hlogy : Real.log (u k) - Real.log 2 ≤ Real.log yk := by
    rw [← Real.log_div hu0.ne' two_ne_zero]
    exact Real.log_le_log (by positivity) hhalf
  have hy0 : 0 < yk := by linarith
  refine ⟨hhalf, ?_, hlogy, ?_⟩
  · by_contra hc
    have := Real.log_nonpos hy0.le (not_lt.1 hc)
    linarith
  · have h2L : 2 ≤ (L : ℝ) * Real.log (u k) ^ 𝔭.r := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2L hB]

/-- **One step changes `Ř` by at most one power of `L`** (500:L17334, "`Ř_k ≤ L Ř_{k+1}`"): at
the floors of `lengthR_inf'_le_mul` at `k`, for `j < k`, `Ř_j ≤ L Ř_{j+1}`: the running minimum
drops by at most `B ≤ y_{j+1} / 2` in one step, a factor below `3`. -/
theorem lengthR_inf'_le_mul_succ (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {K j k : ℕ} (hjk : j < k) (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2)) :
    𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) ≤
      L * 𝔭.lengthR L ((Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one u) := by
  obtain ⟨hhalf, hy1, hlogy, hB4⟩ := 𝔭.floors_inf' hL hkK hflow hlam hB hc₅ h2 hBu
  set yk := (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u with hyk
  set yj := (Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u with hyj
  set yj1 := (Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one u with hyj1
  have hkj1 : yk ≤ yj1 :=
    Finset.inf'_mono u (Finset.range_subset_range.2 (by omega)) Finset.nonempty_range_add_one
  have hj1j : yj1 ≤ yj :=
    Finset.inf'_mono u (Finset.range_subset_range.2 (by omega)) Finset.nonempty_range_add_one
  have hyj_le : yj ≤ u j := Finset.inf'_le _ (Finset.self_mem_range_succ j)
  have hstep := (hflow j (j + 1) (by omega) (by omega)).2
  push_cast at hstep
  have h3 : yj / 3 ≤ yj1 := by
    refine Finset.le_inf' _ _ fun a ha ↦ ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 ha) with ha' | rfl
    · have : yj ≤ u a := Finset.inf'_le _ (Finset.mem_range.2 ha')
      linarith
    · linarith
  refine 𝔭.lengthR_le_mul_lengthR (by omega) (log_pow_le_mul_log_pow 𝔭.r (by omega) (by linarith)
    hj1j (by linarith) ?_)
  have hL0 : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hlog' : Real.log yk ≤ Real.log yj1 := Real.log_le_log (by linarith) hkj1
  nlinarith [mul_le_mul_of_nonneg_left (hlogy.trans hlog') hL0]

/-- **(R3) for `Ř`** (500:L17334: `Ř` is a power of `L`, non-increasing, and `Ř_k ≤ L Ř_{k+1}`):
at the floors of `lengthR_inf'_le_mul` at `k`, for `j < k`, `Ř_j ∈ {Ř_{j+1}, L Ř_{j+1}}`. -/
theorem lengthR_inf'_eq_or_eq_mul (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {K j k : ℕ} (hjk : j < k) (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2)) :
    𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) =
        𝔭.lengthR L ((Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one u) ∨
      𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) =
        L * 𝔭.lengthR L ((Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one u) := by
  have hup := 𝔭.lengthR_inf'_le_mul_succ hL hjk hkK hflow hlam hB hc₅ h2 hBu hlog
  obtain ⟨-, hy1, -, -⟩ := 𝔭.floors_inf' hL hkK hflow hlam hB hc₅ h2 hBu
  have hkj1 : (Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u ≤
      (Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one u :=
    Finset.inf'_mono u (Finset.range_subset_range.2 (by omega)) Finset.nonempty_range_add_one
  have hdown : 𝔭.lengthR L ((Finset.range (j + 1 + 1)).inf' Finset.nonempty_range_add_one u) ≤
      𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u) :=
    𝔭.lengthR_le_lengthR (L := L) (by omega) (by linarith) (Finset.inf'_mono u
      (Finset.range_subset_range.2 (show j + 1 ≤ j + 1 + 1 by omega)) Finset.nonempty_range_add_one)
  unfold lengthR at hup hdown ⊢
  generalize Nat.clog L _ = a at hup hdown ⊢
  generalize Nat.clog L _ = c at hup hdown ⊢
  rw [← pow_succ'] at hup ⊢
  have h1 := (Nat.pow_le_pow_iff_right (by omega)).1 hup
  have h2 := (Nat.pow_le_pow_iff_right (by omega)).1 hdown
  rcases (show a = c ∨ a = c + 1 by omega) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

end BalabanParameters

/-- **Witness: the floors hold at weak coupling** (the floors of
`BalabanParameters.lengthR_inf'_le_mul` are satisfiable): for `L ≥ 2` and any `r`, `c₅`, `B`, all
large `t` satisfy `2 c₅ ≤ t`, `1 ≤ log t - log 2`, `B L (log t)^r ≤ t / 2` and
`r log 3 ≤ log L (log t - log 2)`. -/
theorem eventually_flow_floors (r : ℕ) {L : ℕ} (hL : 2 ≤ L) (c₅ B : ℝ) :
    ∀ᶠ t : ℝ in Filter.atTop, 2 * c₅ ≤ t ∧ 1 ≤ Real.log t - Real.log 2 ∧
      B * L * Real.log t ^ r ≤ t / 2 ∧
        r * Real.log 3 ≤ Real.log L * (Real.log t - Real.log 2) := by
  have hlogL : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  set K : ℝ := |B| * L with hK
  have hK0 : 0 ≤ K := by positivity
  have ho := (Real.isLittleO_pow_log_id_atTop (n := r)).def
    (show (0 : ℝ) < 1 / (2 * (K + 1)) by positivity)
  filter_upwards [Filter.eventually_ge_atTop (2 * c₅), Filter.eventually_ge_atTop (0 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log 2),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2 + r * Real.log 3 / Real.log L), ho]
    with t h1 h0 h2 h3 h4
  refine ⟨h1, by linarith, ?_, ?_⟩
  · have hp : 0 ≤ Real.log t ^ r := pow_nonneg (by linarith [Real.log_pos (by norm_num :
      (1 : ℝ) < 2)]) _
    rw [Real.norm_of_nonneg hp, id, Real.norm_of_nonneg h0] at h4
    have hB : B * L * Real.log t ^ r ≤ K * Real.log t ^ r := by
      rw [hK]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self B)
        (Nat.cast_nonneg L)) hp
    have hK' : K * Real.log t ^ r ≤ K * (1 / (2 * (K + 1)) * t) :=
      mul_le_mul_of_nonneg_left h4 hK0
    have hK'' : K * (1 / (2 * (K + 1)) * t) ≤ t / 2 := by
      rw [show K * (1 / (2 * (K + 1)) * t) = K / (K + 1) * (t / 2) by field_simp]
      exact mul_le_of_le_one_left (by linarith) ((div_le_one (by linarith)).2 (by linarith))
    linarith
  · have h5 : r * Real.log 3 / Real.log L ≤ Real.log t - Real.log 2 := by linarith
    exact ((div_le_iff₀ hlogL).1 h5).trans_eq (mul_comm _ _)

/-- **The threshold `δ′/(24 Ř_i⁴)` on the last internal annulus of YM4_500's boxed class**
(Codex rs92 §2.2, (2.4)–(2.6); CMP 122 (1989) 355, p. 382, B:807, with the printed `24`).
Reduction, NOT the source statement; YM4_500 boxed class, NOT CMP 122's original histories. Along
the printed flow at the floors of `BalabanParameters.lengthR_inf'_le_mul`, a shell of nested boxes
`E ∖ H` of bond diameter `D ≤ C_b L M Ř_{h+1}` (`h = i - Ř_i`) has `D ≤ (C_b L² M) Ř_i`, which
discharges the diameter input of `norm_argSelfAdjoint_lt_of_annulusWord` at `β₀ = 0` and the
running minimum `y_i`: if `t = log y_i ≥ max 1 ((C_b L² M)^{1/r})`, the faces of `E ∖ H` are
within `ε = δ′/(24 Ř_i⁴)` and the background remainder is `(10 D + 1) η ≤ δ′/8`, then
`‖V′(x, μ) - 1‖ ≤ δ′/4` and `‖arg V′(x, μ)‖ < δ′`. At the prepared last annulus of the dynamic
class the box shell and its diameter `D ≤ 100 L M Ř_{h+1}` are proved
(`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus`); the background remainder
is owed (Divergences RS44-FILLING). -/
theorem norm_argSelfAdjoint_lt_of_annulusWord_inf' (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L)
    (hr : 0 < 𝔭.r) {u : ℕ → ℝ} {lam c₅ B : ℝ} {K i : ℕ} (hiK : i ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B)
    (hdepth : 𝔭.lengthR L ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) ≤ i)
    (hc₅ : 2 * c₅ ≤ u i) (h2 : 1 ≤ Real.log (u i) - Real.log 2)
    (hBu : B * L * Real.log (u i) ^ 𝔭.r ≤ u i / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u i) - Real.log 2)) {Cb M : ℝ}
    (hCb : 0 ≤ Cb) (hM : 0 ≤ M)
    (hy : max 1 ((Cb * L ^ 2 * M) ^ (1 / (𝔭.r : ℝ))) ≤
      Real.log ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u))
    {δ : ℝ} (hδ : 0 < δ) {A : Type*} [CStarAlgebra A]
    {V₀ V' : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary A} {η : ℝ} (hη₀ : 0 ≤ η)
    {a b a' b' : Fin 4 → ℤ} {c : ℤ} (ha : ∀ ν, a ν < a' ν) (hab : ∀ ν, a' ν ≤ b' ν)
    (hb : ∀ ν, b' ν < b ν) (hc₁ : a' 0 - 1 ≤ c) (hc₂ : c ≤ b' 0) {D : ℕ}
    (hD : ∀ ν, b ν - a ν ≤ D)
    (hDh : (D : ℝ) ≤ Cb * L * M * (𝔭.lengthR L ((Finset.range (i - 𝔭.lengthR L
        ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
          Finset.nonempty_range_add_one u) : ℝ))
    {x : Fin 4 → ℤ} {μ : Fin 4} (hx : x ∈ integerBox a b \ integerBox a' b')
    (hz : x + Pi.single μ 1 ∈ integerBox a b \ integerBox a' b')
    (hV'x : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c x), V' l = 1)
    (hV'z : ∀ l ∈ pathLinks (Pi.single · 1) a
      (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)), V' l = 1)
    (hε : ∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4), p.site ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir1 1 ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir2 1 ∈ integerBox a b \ integerBox a' b' →
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈ integerBox a b \ integerBox a' b' →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) p : unitary A) : A) - 1‖ ≤
        δ / (24 * (𝔭.lengthR L
          ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ^ 4))
    (hηx : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c x),
      ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hηz : ∀ l ∈ pathLinks (Pi.single · 1) a (annulusWord [3, 2] 0 1 a b c (x + Pi.single μ 1)),
      ‖((V₀ l : unitary A) : A) - 1‖ ≤ η)
    (hη : ‖((V₀ ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η) (hκ : (10 * D + 1) * η ≤ δ / 8) :
    ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ δ / 4 ∧ ‖Unitary.argSelfAdjoint (V' ⟨x, μ⟩)‖ < δ := by
  have hRR := 𝔭.lengthR_inf'_le_mul hL hiK hflow hlam hB hdepth hc₅ h2 hBu hlog
  have hRR' : (𝔭.lengthR L ((Finset.range (i - 𝔭.lengthR L
      ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
        Finset.nonempty_range_add_one u) : ℝ) ≤
      L * (𝔭.lengthR L ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) := by
    exact_mod_cast hRR
  have hCLM : 0 ≤ Cb * L * M := mul_nonneg (mul_nonneg hCb (Nat.cast_nonneg L)) hM
  have hC0 : 0 ≤ Cb * L ^ 2 * M := mul_nonneg (mul_nonneg hCb (by positivity)) hM
  refine norm_argSelfAdjoint_lt_of_annulusWord 𝔭 (by omega) hr (C := Cb * L ^ 2 * M) (β₀ := 0)
    hC0 (by norm_num) (by rwa [sub_zero, mul_one]) hδ hη₀ ha hab hb hc₁ hc₂ hD ?_ hx hz hV'x
    hV'z hε hηx hηz hη hκ
  rw [add_zero, Real.rpow_one]
  calc (D : ℝ) ≤ Cb * L * M * (𝔭.lengthR L ((Finset.range (i - 𝔭.lengthR L
        ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
          Finset.nonempty_range_add_one u) : ℝ) := hDh
    _ ≤ Cb * L * M * (L * (𝔭.lengthR L
        ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) : ℝ)) :=
        mul_le_mul_of_nonneg_left hRR' hCLM
    _ = Cb * L ^ 2 * M * (𝔭.lengthR L
        ((Finset.range (i + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) := by ring

/-- **`Ř_{k_♭+1} ≤ L Ř_k` at a component of the dynamic class** (Codex rs92 (2.4a); 500:L17575
with `𝖭_j = Ř_j`, 500:L6035): the depth `k_♭ = k - Ř_k ≥ 1` of the class is the depth hypothesis
of `BalabanParameters.lengthR_inf'_le_mul`; YM4_500 boxed class, NOT CMP 122's original
histories. -/
theorem LargeField.IsDynamicClass.lengthR_inf'_le_mul {ι X : Type*} {Nc : ℕ → ℕ}
    {cell : (j : ℕ) → X → (ι → ZMod (Nc j))}
    {h : (j : ℕ) → LargeField.HistoryStep (ι → ZMod (Nc j))}
    (𝔭 : BalabanParameters) {L : ℕ} (hL : 2 ≤ L) {u : ℕ → ℝ} {lam c₅ B : ℝ} {K k : ℕ}
    (hkK : k ≤ K) (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) {C : Set (ι → ZMod (Nc k))}
    (hC : LargeField.IsDynamicClass cell h
      (fun j ↦ 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u)) k C)
    (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2)) :
    𝔭.lengthR L ((Finset.range (k - 𝔭.lengthR L
        ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
          Finset.nonempty_range_add_one u) ≤
      L * 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) :=
  𝔭.lengthR_inf'_le_mul hL hkK hflow hlam hB hC.2.1.le hc₅ h2 hBu hlog

/-- **The threshold `δ′/(24 Ř_k⁴)` on the prepared last annulus of YM4_500's dynamic class**
(Codex rs92 §2.2, (2.2), (2.4)–(2.6); CMP 122 (1989) 355, p. 382, B:807, with the printed `24`).
Reduction, NOT the source statement; YM4_500 boxed class, NOT CMP 122's original histories.
At a component `X` (`Z`, its sites) of the dynamic class of level `k` with the cells of side
`M Ř_j L^j` and the waiting depth `𝖭_j = Ř_j` (500:L6035, L17420), along the printed flow at the
floors of `BalabanParameters.lengthR_inf'_le_mul`: the prepared last annulus `E ∖ H` (`h = k_♭`,
`E = Z″_{h+1}(X)`, `H = X ∖ (Ω″_{h+1})^{∼2}`, `IsDynamicClass.exists_preparedAnnulus_eq_box`)
is the shell of two boxes of the `V_h` lattice, and for every field on its integer chart
(`ℤ⁴`) gauge fixed to `1` on the shell tree (`annulusWord`), whose faces in `E ∖ H` are within
`δ′/(24 Ř_k⁴)` and whose background `V₀` is within `η` on the root paths and the link, the
background remainder `(10 D + 1) η ≤ δ′/8` at `D = 100 L M Ř_{h+1}` gives
`‖V′(x, μ) - 1‖ ≤ δ′/4` and `‖arg V′(x, μ)‖ < δ′`. The diameter `D ≤ C_b L M Ř_{h+1}` of
`norm_argSelfAdjoint_lt_of_annulusWord_inf'` is proved (`C_b = 100`). The one analytic input is
the background remainder (reduced to the background estimate `η ≤ c L^{-N} ε_j` by
`LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_of_background`; owed,
Divergences RS44-FILLING). The bonds of the shell are those with both ends in `E ∖ H`; that these
are the unit-scale bonds the source reads (CMP 122a A:656, A:664–A:686) when `Z″_{h+1} ≠ Λ` is a
reading recorded in Divergences RS44-FILLING (W118 r88), not formalized. -/
theorem LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus
    (𝔭 : BalabanParameters) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hr : 0 < 𝔭.r) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {N K M k : ℕ} [NeZero N] (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    (hy : max 1 (((100 : ℝ) * L ^ 2 * M) ^ (1 / (𝔭.r : ℝ))) ≤
      Real.log ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u))
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j)
    {h : (j : ℕ) → HistoryStep (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R j) L j))}
    {C : Set (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R k) L k))}
    (hh : IsAdmissibleHistory (physicalCell (towerSize L N K) M L R) h Nwait k)
    (hC : IsDynamicClass (physicalCell (towerSize L N K) M L R) h Nwait k C)
    (hN : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k)) L (k - Nwait k))
    (hN' : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k + 1)) L (k - Nwait k + 1))
    (hd : M * R (k - Nwait k + 1) * L ^ (k - Nwait k + 1) ∣ towerSize L N K)
    (hd' : M * R (k - Nwait k) * L ^ (k - Nwait k) ∣ towerSize L N K)
    {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hΩ : ∀ x, x ∈ Ω (k - Nwait k + 1) ↔
      physicalCell (towerSize L N K) M L R (k - Nwait k + 1) x ∉
        smallFieldComplement (physicalCell (towerSize L N K) M L R) h (k - Nwait k + 1))
    {Z : Finset (Fin 4 → ZMod (towerSize L N K))}
    (hZ : ∀ x, x ∈ Z ↔ physicalCell (towerSize L N K) M L R k x ∈ C) {δ : ℝ} (hδ : 0 < δ) :
    ∃ aE bE aH bH : Fin 4 → ℤ,
      ((Z \ preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aE bE) ∧
      ((Z \ cubeGrow (M * L ^ (k - Nwait k + 1))
          (cubeCount (towerSize L N K) M L (k - Nwait k + 1)) 2
          (preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1)) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aH bH) ∧
      ∀ {A : Type*} [CStarAlgebra A] (V₀ V' : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary A)
        (η : ℝ) (c : ℤ) (x : Fin 4 → ℤ) (μ : Fin 4), 0 ≤ η → aH 0 - 1 ≤ c → c ≤ bH 0 →
        x ∈ integerBox aE bE \ integerBox aH bH →
        x + Pi.single μ 1 ∈ integerBox aE bE \ integerBox aH bH →
        (∀ l ∈ pathLinks (Pi.single · 1) aE (annulusWord [3, 2] 0 1 aE bE c x), V' l = 1) →
        (∀ l ∈ pathLinks (Pi.single · 1) aE
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)), V' l = 1) →
        (∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4),
          p.site ∈ integerBox aE bE \ integerBox aH bH →
          p.site + Pi.single p.dir1 1 ∈ integerBox aE bE \ integerBox aH bH →
          p.site + Pi.single p.dir2 1 ∈ integerBox aE bE \ integerBox aH bH →
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
            integerBox aE bE \ integerBox aH bH →
          ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) p : unitary A) : A) - 1‖ ≤
            δ / (24 * (𝔭.lengthR L
              ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ^ 4)) →
        (∀ l ∈ pathLinks (Pi.single · 1) aE (annulusWord [3, 2] 0 1 aE bE c x),
          ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        (∀ l ∈ pathLinks (Pi.single · 1) aE
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)),
          ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        ‖((V₀ ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η →
        (10 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ) + 1) * η ≤ δ / 8 →
        ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ δ / 4 ∧
          ‖Unitary.argSelfAdjoint (V' ⟨x, μ⟩)‖ < δ := by
  have hk := hC.2.1
  have hpos : 0 < Nwait k := by
    rw [hW k, hR k]
    exact_mod_cast 𝔭.lengthR_pos (by omega) _
  obtain ⟨aE, bE, aH, bH, h1, h2', h3, h4, hE, hH⟩ :=
    hC.exists_preparedAnnulus_eq_box hh (j := k - Nwait k) le_rfl (by omega) (by omega) hN hN'
      hd hd' hΩ hZ le_rfl
  have hRj : R (k - Nwait k + 1) = 𝔭.lengthR L ((Finset.range (k - 𝔭.lengthR L
      ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) + 1 + 1)).inf'
        Finset.nonempty_range_add_one u) := by
    rw [hR (k - Nwait k + 1), hW k, hR k]
  have hdepth : 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) ≤ k := by
    rw [← hR k, ← hW k]
    exact hk.le
  refine ⟨aE, bE, aH, bH, hE, hH, fun {A} _ V₀ V' η c x μ hη₀ hc₁ hc₂ hx hz hV'x hV'z hε hηx hηz
    hη hκ ↦ ?_⟩
  refine norm_argSelfAdjoint_lt_of_annulusWord_inf' 𝔭 hL hr hkK hflow hlam hB hdepth hc₅ h2 hBu
    hlog (Cb := 100) (M := M) (by norm_num) (Nat.cast_nonneg M) hy hδ hη₀ h1 h2' h3 hc₁ hc₂
    (D := 100 * (L * M * R (k - Nwait k + 1))) h4 ?_ hx hz hV'x hV'z hε hηx hηz hη hκ
  rw [hRj]
  push_cast
  exact le_of_eq (by ring)

/-- **The last-annulus threshold from the background estimate** (CMP 122 (1989) 355, pp. 381–382,
B:795–807: the per-link background bound `|V₀(b) - 1| < c L^{-N} ε_j` of B:797 and the
remainder of B:805; Codex rs76 (5.7)–(5.12)). Reduction, NOT the source statement; YM4_500 boxed
class, NOT CMP 122's original histories. `LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_`
`preparedAnnulus` composed with `background_remainder_le` at `K = 5 D`, `β₀ = 0`,
`C = 100 L² M`, `R = N = Ř_k` (the waiting depth `𝖭_k = Ř_k`, 500:L6035): with
`ε_j = A₀ g t^{p₀}`, `δ′_j = A₁ g t^{p₁}`, `Ř_k ≤ L t^q`, the waiting `L^{-Ř_k} ≤ t^{-ν}`,
`ν > q + p₀ - p₁` and `t ≥ (8 · 1100 L³ M c A₀/A₁)^{1/(ν - q - p₀ + p₁)}`, the background
remainder `(10 D + 1) η ≤ δ′_j/8` is discharged. The one analytic input left is the background
estimate `η ≤ c L^{-Ř_k} ε_j` on the root paths and the link, owed (Divergences RS44-FILLING; not
proved in the carrier, whose CellBackground chain gives only the region problem): CMP 122a (1.80)
(`reference_docs/1104178393/sections/1. The Basic Step of the Operation ℝ.md:646`, the printed
`M⁵` is `M⁷`, Divergences) and B:797 (`reference_docs/balaban1989/sections/1. The Conclusion of
the Operation R—Localization, Bounds, and Exponentiation.md:797`). `t`, `q`, `ν`, `p₀`, `p₁`,
`A₀`, `A₁`, `g`, `c` are binders. -/
theorem LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus_of_background
    (𝔭 : BalabanParameters) {L : ℕ} [NeZero L] (hL : 2 ≤ L) (hr : 0 < 𝔭.r) {u : ℕ → ℝ}
    {lam c₅ B : ℝ} {N K M k : ℕ} [NeZero N] (hkK : k ≤ K)
    (hflow : ∀ a b, a ≤ b → b ≤ K →
      lam * ((b : ℝ) - a) - c₅ ≤ u a - u b ∧ u a - u b ≤ B * ((b : ℝ) - a))
    (hlam : 0 ≤ lam) (hB : 0 ≤ B) (hc₅ : 2 * c₅ ≤ u k) (h2 : 1 ≤ Real.log (u k) - Real.log 2)
    (hBu : B * L * Real.log (u k) ^ 𝔭.r ≤ u k / 2)
    (hlog : 𝔭.r * Real.log 3 ≤ Real.log L * (Real.log (u k) - Real.log 2))
    (hy : max 1 (((100 : ℝ) * L ^ 2 * M) ^ (1 / (𝔭.r : ℝ))) ≤
      Real.log ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u))
    {R Nwait : ℕ → ℕ}
    (hR : ∀ j, R j = 𝔭.lengthR L ((Finset.range (j + 1)).inf' Finset.nonempty_range_add_one u))
    (hW : ∀ j, Nwait j = R j)
    {h : (j : ℕ) → HistoryStep (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R j) L j))}
    {C : Set (Fin 4 → ZMod (cubeCount (towerSize L N K) (M * R k) L k))}
    (hh : IsAdmissibleHistory (physicalCell (towerSize L N K) M L R) h Nwait k)
    (hC : IsDynamicClass (physicalCell (towerSize L N K) M L R) h Nwait k C)
    (hN : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k)) L (k - Nwait k))
    (hN' : 100 < cubeCount (towerSize L N K) (M * R (k - Nwait k + 1)) L (k - Nwait k + 1))
    (hd : M * R (k - Nwait k + 1) * L ^ (k - Nwait k + 1) ∣ towerSize L N K)
    (hd' : M * R (k - Nwait k) * L ^ (k - Nwait k) ∣ towerSize L N K)
    {Ω : ℕ → Finset (Fin 4 → ZMod (towerSize L N K))}
    (hΩ : ∀ x, x ∈ Ω (k - Nwait k + 1) ↔
      physicalCell (towerSize L N K) M L R (k - Nwait k + 1) x ∉
        smallFieldComplement (physicalCell (towerSize L N K) M L R) h (k - Nwait k + 1))
    {Z : Finset (Fin 4 → ZMod (towerSize L N K))}
    (hZ : ∀ x, x ∈ Z ↔ physicalCell (towerSize L N K) M L R k x ∈ C)
    {t q ν p₀ p₁ A₀ A₁ g cb : ℝ} (ht : 1 ≤ t)
    (hRt : (𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ≤
      L * t ^ q)
    (hcb : 0 ≤ cb) (hA₀ : 0 ≤ A₀) (hA₁ : 0 < A₁) (hg : 0 < g)
    (hwait : (L : ℝ) ^ (-(Nwait k : ℝ)) ≤ t ^ (-ν)) (hν : 0 < ν - (q + p₀ - p₁))
    (hT : (8 * (11 * (100 * (L : ℝ) ^ 2 * M) * cb * (A₀ / A₁) * L)) ^ (1 / (ν - (q + p₀ - p₁)))
      ≤ t) :
    ∃ aE bE aH bH : Fin 4 → ℤ,
      ((Z \ preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aE bE) ∧
      ((Z \ cubeGrow (M * L ^ (k - Nwait k + 1))
          (cubeCount (towerSize L N K) M L (k - Nwait k + 1)) 2
          (preparedDomains L N K M (k - Nwait k) 5 Ω Z (k - Nwait k + 1)) : Finset _) :
          Set (Fin 4 → ZMod (towerSize L N K))) =
        towerIndex L N K (K - (k - Nwait k)) ⁻¹' (ZMod.torusCast _ '' integerBox aH bH) ∧
      ∀ {A : Type*} [CStarAlgebra A] (V₀ V' : LatticeLink (Fin 4 → ℤ) (Fin 4) → unitary A)
        (η : ℝ) (c : ℤ) (x : Fin 4 → ℤ) (μ : Fin 4), 0 ≤ η → aH 0 - 1 ≤ c → c ≤ bH 0 →
        x ∈ integerBox aE bE \ integerBox aH bH →
        x + Pi.single μ 1 ∈ integerBox aE bE \ integerBox aH bH →
        (∀ l ∈ pathLinks (Pi.single · 1) aE (annulusWord [3, 2] 0 1 aE bE c x), V' l = 1) →
        (∀ l ∈ pathLinks (Pi.single · 1) aE
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)), V' l = 1) →
        (∀ p : LatticePlaquette (Fin 4 → ℤ) (Fin 4),
          p.site ∈ integerBox aE bE \ integerBox aH bH →
          p.site + Pi.single p.dir1 1 ∈ integerBox aE bE \ integerBox aH bH →
          p.site + Pi.single p.dir2 1 ∈ integerBox aE bE \ integerBox aH bH →
          p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 ∈
            integerBox aE bE \ integerBox aH bH →
          ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ V' l * V₀ l) p : unitary A) : A) - 1‖ ≤
            A₁ * g * t ^ p₁ / (24 * (𝔭.lengthR L
              ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ) ^ 4)) →
        (∀ l ∈ pathLinks (Pi.single · 1) aE (annulusWord [3, 2] 0 1 aE bE c x),
          ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        (∀ l ∈ pathLinks (Pi.single · 1) aE
          (annulusWord [3, 2] 0 1 aE bE c (x + Pi.single μ 1)),
          ‖((V₀ l : unitary A) : A) - 1‖ ≤ η) →
        ‖((V₀ ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ η →
        η ≤ cb * (L : ℝ) ^ (-(Nwait k : ℝ)) * (A₀ * g * t ^ p₀) →
        ‖((V' ⟨x, μ⟩ : unitary A) : A) - 1‖ ≤ A₁ * g * t ^ p₁ / 4 ∧
          ‖Unitary.argSelfAdjoint (V' ⟨x, μ⟩)‖ < A₁ * g * t ^ p₁ := by
  have ht0 : 0 < t := by linarith
  have hδ : 0 < A₁ * g * t ^ p₁ := by
    have := Real.rpow_pos_of_pos ht0 p₁
    positivity
  obtain ⟨aE, bE, aH, bH, hE, hH, key⟩ :=
    LargeField.IsDynamicClass.norm_argSelfAdjoint_lt_of_preparedAnnulus 𝔭 hL hr hkK hflow hlam
      hB hc₅ h2 hBu hlog hy hR hW hh hC hN hN' hd hd' hΩ hZ hδ
  refine ⟨aE, bE, aH, bH, hE, hH, fun {A} _ V₀ V' η c x μ hη₀ hc₁ hc₂ hx hz hV'x hV'z hε hηx hηz
    hη ha ↦ key V₀ V' η c x μ hη₀ hc₁ hc₂ hx hz hV'x hV'z hε hηx hηz hη ?_⟩
  have hk := hC.2.1
  have hRk : R k = 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) :=
    hR k
  have hpos : 0 < Nwait k := by
    rw [hW k, hRk]
    exact_mod_cast 𝔭.lengthR_pos (by omega) _
  have hdepth : 𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) ≤ k := by
    rw [← hRk, ← hW k]
    exact hk.le
  have hRR : R (k - Nwait k + 1) ≤ L * R k := by
    rw [hR (k - Nwait k + 1), hW k, hRk]
    exact 𝔭.lengthR_inf'_le_mul hL hkK hflow hlam hB hdepth hc₅ h2 hBu hlog
  have hM : 1 ≤ M := Nat.pos_of_ne_zero fun h0 ↦ NeZero.ne (towerSize L N K)
    (by simpa [h0] using hd)
  have hRR' : (R (k - Nwait k + 1) : ℝ) ≤ L * (R k : ℝ) := by exact_mod_cast hRR
  have hL' : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hLM : (0 : ℝ) ≤ 500 * L * M := by positivity
  have key2 := background_remainder_le (L := (L : ℝ)) (t := t)
    (R := (𝔭.lengthR L ((Finset.range (k + 1)).inf' Finset.nonempty_range_add_one u) : ℝ))
    (C := 100 * (L : ℝ) ^ 2 * M) (c := cb) (A₀ := A₀) (A₁ := A₁) (g := g) (β₀ := 0) (ν := ν)
    (r := q) (p₀ := p₀) (p₁ := p₁) (K := 5 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ))
    (a := η) (N := Nwait k) (by positivity) ht
    (by rw [← hRk]; exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [← hW k]; omega)) hRt
    (by nlinarith) hcb hA₀ hA₁ hg le_rfl hpos
    (by rw [← hRk, ← hW k]) (by positivity)
    (by rw [Real.rpow_zero, ← hRk]; push_cast; nlinarith [mul_le_mul_of_nonneg_left hRR' hLM])
    ha hwait (by rw [add_zero, mul_one]; exact hν)
    (by rw [add_zero, Real.rpow_one, mul_one]; exact hT)
  calc (10 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ) + 1) * η =
        (2 * (5 * ((100 * (L * M * R (k - Nwait k + 1)) : ℕ) : ℝ)) + 1) * η := by ring
    _ ≤ A₁ * g * t ^ p₁ / 8 := key2

end LatticeGauge
