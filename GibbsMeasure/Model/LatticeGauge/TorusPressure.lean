/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.VolumeTransfer

/-!
# Monotonicity and convexity of the torus pressure ([Y] Remark 6.6)

For a mirror-periodic source and the cells of side `ε (r + 1)`, the partition function of the torus
with `𝔫_μ = N · 2 (r + 1)` is `Tr 𝒮^N`, `𝒮 = A A⋆ ≥ 0` the same operator for all `N` and all tori
with the same cross-section (`torusPartition_eq_tsum_inner_pow_of_cross`). Hence ([Y] Remark 6.6),
in each direction and with no divisibility:

* `re_torusPartition_pow_le_pow_of_le` (Schatten monotonicity): `Z_{N'}^N ≤ Z_N^{N'}` for
  `1 ≤ N ≤ N'`, i.e. `Z^{1/|𝔫|}` is non-increasing;
* `re_torusPartition_pow_le_mul_pow` (log-convexity, Hölder on the eigenvalues):
  `Z_n^{q-p} ≤ Z_p^{q-n} Z_q^{n-p}` for `1 ≤ p ≤ n ≤ q`.

At zero source the pressure `ϖ(N) = |N|⁻¹ log Z` (`|N| = ∏_ν N_ν`, `𝔫_ν = N_ν · 2 (r + 1)`) is then
non-increasing in every entry (`torusPressure_antitone`), and the convexity of `x ↦ x ϖ` in one
entry gives `ϖ_a - ϖ_r ≤ (b/(b-a)) (ϖ_a - ϖ_b)` for `a < b < r`
(`sub_le_div_mul_sub_of_convex`); passing through the rectangular tori one entry at a time,
`ϖ(a) - ϖ(r) ≤ (1 + b/(b-a))^{d+1} (ϖ(a) - ϖ(b))` on the cubic tori
(`torusPressure_sub_le_pow_mul_sub`): with `a`, `b = La`, `r = L^{m-m'} a` this is (6.6),
`0 ≤ π_{m'} - π_m ≤ c_L (π_{m'} - π_{m'+1})`, `c_L = ((2L-1)/(L-1))⁴`.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §6.2, Remark 6.6, (6.6).
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace

/-! ### Convexity and monotonicity: the real-variable steps of (6.6) -/

/-- **One entry** ([Y] Remark 6.6): if `x ↦ x ϖ(x)` is convex at `b` between `a` and `r`,
`0 < a < b < r`, and `ϖ_b ≤ ϖ_a`, then `ϖ_a - ϖ_r ≤ (b/(b-a)) (ϖ_a - ϖ_b)`. -/
theorem sub_le_div_mul_sub_of_convex {a b r ϖa ϖb ϖr : ℝ} (ha : 0 < a) (hab : a < b)
    (hbr : b < r) (hconv : (r - a) * (b * ϖb) ≤ (r - b) * (a * ϖa) + (b - a) * (r * ϖr))
    (hmono : ϖb ≤ ϖa) : ϖa - ϖr ≤ b / (b - a) * (ϖa - ϖb) := by
  have hba : 0 < b - a := by linarith
  have hr : 0 < r := by linarith
  -- `r (b - a) (ϖ_a - ϖ_r) ≤ b (r - a) (ϖ_a - ϖ_b) ≤ r b (ϖ_a - ϖ_b)`
  have h1 : r * (b - a) * (ϖa - ϖr) ≤ b * (r - a) * (ϖa - ϖb) := by nlinarith
  have h2 : b * (r - a) * (ϖa - ϖb) ≤ b * r * (ϖa - ϖb) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
  rw [div_mul_eq_mul_div, le_div_iff₀ hba]
  have : r * ((ϖa - ϖr) * (b - a)) ≤ r * (b * (ϖa - ϖb)) := by nlinarith
  exact le_of_mul_le_mul_left this hr

/-- **From coordinatewise to all directions**: a function antitone in every coordinate on the
vectors with entries `≥ 1` is antitone there. -/
theorem antitoneOn_of_update {d : ℕ} {f : (Fin d → ℕ) → ℝ}
    (h : ∀ N : Fin d → ℕ, (∀ k, 1 ≤ N k) → ∀ μ x, N μ ≤ x → f (Function.update N μ x) ≤ f N)
    {N N' : Fin d → ℕ} (hN : ∀ k, 1 ≤ N k) (hNN' : N ≤ N') : f N' ≤ f N := by
  set m : ℕ → Fin d → ℕ := fun j i ↦ if i.val < j then N' i else N i with hm
  have hstep : ∀ j (hj : j < d), m (j + 1) = Function.update (m j) ⟨j, hj⟩ (N' ⟨j, hj⟩) := by
    intro j hj
    funext i
    rcases lt_trichotomy i.val j with h' | h' | h'
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h'; exact lt_irrefl _ h'
      simp [hm, Function.update_of_ne hi, h', Nat.lt_succ_of_lt h']
    · have hi : i = ⟨j, hj⟩ := Fin.ext h'
      subst hi
      simp [hm]
    · have hi : i ≠ ⟨j, hj⟩ := fun e ↦ by rw [e] at h'; exact lt_irrefl _ h'
      have h'' : ¬ i.val < j + 1 := by omega
      simp [hm, Function.update_of_ne hi, h'', not_lt.2 h'.le]
  have hge : ∀ j, ∀ k, 1 ≤ m j k := fun j k ↦ by
    simp only [hm]
    split_ifs
    · exact (hN k).trans (hNN' k)
    · exact hN k
  have hle : ∀ j ≤ d, f (m j) ≤ f N := by
    intro j
    induction j with
    | zero => intro _; simp [hm]
    | succ j ih =>
        intro hj
        rw [hstep j hj]
        refine (h _ (hge j) _ _ ?_).trans (ih (by omega))
        simp only [hm, lt_irrefl, ite_false]
        exact hNN' _
  have hd : m d = N' := by
    funext i
    simp [hm, i.isLt]
  rw [← hd]
  exact hle d le_rfl

/-- **All directions** ([Y] Remark 6.6): let `ϖ` be antitone on the vectors with entries `≥ a`,
`0 < a < b < r`, and in each entry satisfy `ϖ(·a·) - ϖ(·r·) ≤ c (ϖ(·a·) - ϖ(·b·))`, `c ≥ 0`. Then
`ϖ(a) - ϖ(r) ≤ (1 + c)^d (ϖ(a) - ϖ(b))` for the constant vectors, through the vectors with `i`
entries `r` and `d - i` entries `b`. -/
theorem sub_le_pow_mul_sub {d a b r : ℕ} {ϖ : (Fin d → ℕ) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hab : a ≤ b) (hbr : b ≤ r)
    (hanti : ∀ N N' : Fin d → ℕ, (∀ k, a ≤ N k) → N ≤ N' → ϖ N' ≤ ϖ N)
    (hstep : ∀ N : Fin d → ℕ, (∀ k, a ≤ N k) → ∀ μ,
      ϖ (Function.update N μ a) - ϖ (Function.update N μ r) ≤
        c * (ϖ (Function.update N μ a) - ϖ (Function.update N μ b))) :
    ϖ (fun _ ↦ a) - ϖ (fun _ ↦ r) ≤ (1 + c) ^ d * (ϖ (fun _ ↦ a) - ϖ (fun _ ↦ b)) := by
  set v : ℕ → Fin d → ℕ := fun i k ↦ if k.val < i then r else b with hv
  have hvi : ∀ i (hi : i < d), Function.update (v i) ⟨i, hi⟩ b = v i := fun i hi ↦ by
    funext k
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simp [hv]
    · rw [Function.update_of_ne hk]
  have hvs : ∀ i (hi : i < d), Function.update (v i) ⟨i, hi⟩ r = v (i + 1) := fun i hi ↦ by
    funext k
    by_cases hk : k = ⟨i, hi⟩
    · subst hk; simp [hv]
    · rw [Function.update_of_ne hk]
      have : k.val ≠ i := fun h ↦ hk (Fin.ext h)
      simp only [hv]
      split_ifs <;> first | rfl | omega
  have hf : ∀ i ≤ d, ϖ (fun _ ↦ a) - ϖ (v i) ≤ (1 + c) ^ i * (ϖ (fun _ ↦ a) - ϖ (v 0)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
        intro hi
        have hi' : i < d := by omega
        set P := Function.update (v i) ⟨i, hi'⟩ a with hP
        have hPa : ∀ k, a ≤ P k := fun k ↦ by
          by_cases hk : k = ⟨i, hi'⟩
          · subst hk; simp [hP]
          · rw [hP, Function.update_of_ne hk]
            simp only [hv]
            split_ifs <;> omega
        have h1 : ϖ (v i) ≤ ϖ P := hanti P (v i) hPa fun k ↦ by
          by_cases hk : k = ⟨i, hi'⟩
          · subst hk; simp [hP, hv, hab]
          · rw [hP, Function.update_of_ne hk]
        have h2 : ϖ P ≤ ϖ (fun _ ↦ a) := hanti _ P (fun _ ↦ le_rfl) fun k ↦ hPa k
        have h3 := hstep (v i) (fun k ↦ by simp only [hv]; split_ifs <;> omega) ⟨i, hi'⟩
        rw [hvi i hi', hvs i hi'] at h3
        have hih := ih (by omega)
        have : ϖ (fun _ ↦ a) - ϖ (v (i + 1)) ≤ (1 + c) * (ϖ (fun _ ↦ a) - ϖ (v i)) := by
          have h4 : c * (ϖ P - ϖ (v i)) ≤ c * (ϖ (fun _ ↦ a) - ϖ (v i)) :=
            mul_le_mul_of_nonneg_left (by linarith) hc
          nlinarith
        calc ϖ (fun _ ↦ a) - ϖ (v (i + 1)) ≤ (1 + c) * (ϖ (fun _ ↦ a) - ϖ (v i)) := this
          _ ≤ (1 + c) * ((1 + c) ^ i * (ϖ (fun _ ↦ a) - ϖ (v 0))) :=
            mul_le_mul_of_nonneg_left hih (by linarith)
          _ = (1 + c) ^ (i + 1) * (ϖ (fun _ ↦ a) - ϖ (v 0)) := by ring
  have hv0 : v 0 = fun _ ↦ b := by funext k; simp [hv]
  have hvd : v d = fun _ ↦ r := by funext k; simp [hv, k.isLt]
  have h := hf d le_rfl
  rwa [hv0, hvd] at h

namespace LatticeGauge

variable {G : Type*} [Group G] {n' : Type*} [Fintype n'] [DecidableEq n']
  (ρ : G →* unitaryGroup n' ℂ) (β : ℝ) {d : ℕ}
  [MeasurableSpace G] (ε : ℝ) (W : (Fin (d + 1) → ℝ) → ℂ) (ν : Measure G)
  [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace.CountablyGenerated G]
  (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n' n' ℂ) i j)
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]

/-! ### The same operator for all the tori with one cross-section -/

omit [MeasurableSpace.CountablyGenerated G] [ν.IsMulLeftInvariant] in
open Fin.NatCast in
/-- **One transfer operator for all the extents**: on the tori with the cross-section of a split
torus `𝔫` (`n + 2 = N · 2 (r + 1)`), the torus `𝔫'` with `𝔫'_μ = N' · 2 (r + 1)` has
`Z_{𝔫'} = Tr (Y K⁰ Y† K⁰)^{N'}` with the slab and face operators of `𝔫`. -/
theorem torusPartition_eq_tsum_inner_pow_of_cross (𝔫 𝔫' : Fin (d + 1) → ℕ)
    [∀ ν, NeZero (𝔫 ν)] [∀ ν, NeZero (𝔫' ν)] (μ : Fin (d + 1)) {n : ℕ} (m : Fin d → ℕ)
    [∀ j, NeZero (m j)] (h₀ : 𝔫 μ = n + 2) (hm : ∀ j, 𝔫 (μ.succAbove j) = m j)
    (hm' : ∀ j, 𝔫' (μ.succAbove j) = m j) {r N N' : ℕ} (hn : n + 2 = N * (2 * (r + 1)))
    (hN' : N' ≠ 0) (h𝔫' : 𝔫' μ = N' * (2 * (r + 1)))
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ p : LatticePlaquette (RectTorus 𝔫') (Fin (d + 1)), (p.dir1 = μ ∨ p.dir2 = μ) →
      (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) → W (rectBarycentre ε p) = 0)
    {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ
      (Lp ℂ 2 (Measure.pi fun _ : LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ ν))) :
    torusPartition ρ β ε W ν 𝔫' =
      ∑' j, ⟪b j, ((torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r *
        torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2)) *
        ContinuousLinearMap.adjoint (torusSlabOp ρ β hρ 𝔫 μ m h₀ hm ε W ν r) *
        torusTransferOp ρ β hρ 𝔫 μ m h₀ hm ε W ν (r : Fin (n + 2))) ^ N') (b j)⟫_ℂ := by
  have hN : N ≠ 0 := by rintro rfl; omega
  obtain ⟨n₁, h₀'⟩ : ∃ n₁, 𝔫' μ = n₁ + 2 := ⟨𝔫' μ - 2, by
    have h2 : 2 ≤ 𝔫' μ := by rw [h𝔫']; nlinarith [Nat.pos_of_ne_zero hN']
    omega⟩
  have hn' : n₁ + 2 = N' * (2 * (r + 1)) := by rw [← h₀', h𝔫']
  have hZ' := integral_prod_rectTorus_eq_tsum_inner_pow ρ β hρ 𝔫' μ m h₀' hm' ε W ν hn' hM1
    hM2 b
  have hr : r < n + 2 := by
    have : 0 < N := Nat.pos_of_ne_zero hN
    nlinarith
  have hr' : r < n₁ + 2 := by
    have : 0 < N' := Nat.pos_of_ne_zero hN'
    nlinarith
  rw [torusSlabOp_congr ρ β 𝔫' 𝔫 μ m h₀' hm' h₀ hm ε hρ W ν hr' hr,
    torusTransferOp_congr ρ β 𝔫' 𝔫 μ m h₀' hm' h₀ hm ε hρ W ν (t' := (r : Fin (n + 2)))
      (by rw [Fin.val_natCast, Fin.val_natCast, Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hr'])]
    at hZ'
  exact hZ'

/-! ### Schatten monotonicity and log-convexity in one direction -/

include hρ in
/-- **[Y] Remark 6.6: Schatten monotonicity without divisibility.** For a source with (M1)–(M2)
in the direction `μ`, and two tori with the same cross-section and `𝔫_μ = N · 2 (r + 1)`,
`𝔫'_μ = N' · 2 (r + 1)`, `1 ≤ N ≤ N'`: `Z_{𝔫'}^N ≤ Z_𝔫^{N'}`. -/
theorem re_torusPartition_pow_le_pow_of_le (hβ : 0 ≤ β) (𝔫 𝔫' : Fin (d + 1) → ℕ)
    [∀ ν, NeZero (𝔫 ν)] [∀ ν, NeZero (𝔫' ν)] (μ : Fin (d + 1)) {r N N' : ℕ} (hN : N ≠ 0)
    (hNN' : N ≤ N') (h𝔫 : 𝔫 μ = N * (2 * (r + 1))) (h𝔫' : 𝔫' μ = N' * (2 * (r + 1)))
    (hcross : ∀ j, 𝔫' (μ.succAbove j) = 𝔫 (μ.succAbove j))
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ (𝔪 : Fin (d + 1) → ℕ) (p : LatticePlaquette (RectTorus 𝔪) (Fin (d + 1))),
      (p.dir1 = μ ∨ p.dir2 = μ) → (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) →
        W (rectBarycentre ε p) = 0) :
    (torusPartition ρ β ε W ν 𝔫').re ^ N ≤ (torusPartition ρ β ε W ν 𝔫).re ^ N' := by
  obtain ⟨n, h₀⟩ : ∃ n, 𝔫 μ = n + 2 := ⟨𝔫 μ - 2, by
    have h2 : 2 ≤ 𝔫 μ := by rw [h𝔫]; nlinarith [Nat.pos_of_ne_zero hN]
    omega⟩
  have hn : n + 2 = N * (2 * (r + 1)) := by rw [← h₀, h𝔫]
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℕ, ∀ j, 𝔫 (μ.succAbove j) = m j := ⟨_, fun _ ↦ rfl⟩
  have hm' : ∀ j, 𝔫' (μ.succAbove j) = m j := fun j ↦ (hcross j).trans (hm j)
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by rw [← hm]; exact NeZero.ne _⟩
  obtain ⟨w, b, _⟩ := exists_countable_hilbertBasis_cross ν m
  obtain ⟨T, hT, hK, hZ⟩ := exists_torusPartition_eq_tsum_inner_pow ρ β ε W ν hρ hβ 𝔫 μ m h₀ hm
    hn hM1 (hM2 𝔫) b
  have hZ' := torusPartition_eq_tsum_inner_pow_of_cross ρ β ε W ν hρ 𝔫 𝔫' μ m h₀ hm hm' hn
    (by omega) h𝔫' hM1 (hM2 𝔫') b
  obtain ⟨w', c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (Measure.pi fun _ :
    LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))))
  rw [hZ, hZ']
  exact ContinuousLinearMap.re_tsum_inner_pow_pow_le b c (hT c) hK _ hN hNN'

include hρ in
/-- **[Y] Remark 6.6: log-convexity in one direction** (Hölder on the eigenvalues of `𝒮`). For
three tori with one cross-section and `𝔫_μ = P, n, Q` times `2 (r + 1)`, `1 ≤ P ≤ n ≤ Q`:
`Z_n^{Q-P} ≤ Z_P^{Q-n} Z_Q^{n-P}`. -/
theorem re_torusPartition_pow_le_mul_pow (hβ : 0 ≤ β) (𝔫₁ 𝔫₂ 𝔫₃ : Fin (d + 1) → ℕ)
    [∀ ν, NeZero (𝔫₁ ν)] [∀ ν, NeZero (𝔫₂ ν)] [∀ ν, NeZero (𝔫₃ ν)] (μ : Fin (d + 1))
    {r P N Q : ℕ} (hP : 1 ≤ P) (hPN : P ≤ N) (hNQ : N ≤ Q) (h₁ : 𝔫₁ μ = P * (2 * (r + 1)))
    (h₂ : 𝔫₂ μ = N * (2 * (r + 1))) (h₃ : 𝔫₃ μ = Q * (2 * (r + 1)))
    (hc₂ : ∀ j, 𝔫₂ (μ.succAbove j) = 𝔫₁ (μ.succAbove j))
    (hc₃ : ∀ j, 𝔫₃ (μ.succAbove j) = 𝔫₁ (μ.succAbove j))
    (hM1 : ∀ a : ℤ, ∀ x, W (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj (W x))
    (hM2 : ∀ (𝔪 : Fin (d + 1) → ℕ) (p : LatticePlaquette (RectTorus 𝔪) (Fin (d + 1))),
      (p.dir1 = μ ∨ p.dir2 = μ) → (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) →
        W (rectBarycentre ε p) = 0) :
    (torusPartition ρ β ε W ν 𝔫₂).re ^ (Q - P) ≤
      (torusPartition ρ β ε W ν 𝔫₁).re ^ (Q - N) * (torusPartition ρ β ε W ν 𝔫₃).re ^ (N - P) := by
  obtain ⟨n, h₀⟩ : ∃ n, 𝔫₁ μ = n + 2 := ⟨𝔫₁ μ - 2, by
    have h2 : 2 ≤ 𝔫₁ μ := by rw [h₁]; nlinarith
    omega⟩
  have hn : n + 2 = P * (2 * (r + 1)) := by rw [← h₀, h₁]
  obtain ⟨m, hm⟩ : ∃ m : Fin d → ℕ, ∀ j, 𝔫₁ (μ.succAbove j) = m j := ⟨_, fun _ ↦ rfl⟩
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by rw [← hm]; exact NeZero.ne _⟩
  obtain ⟨w, b, _⟩ := exists_countable_hilbertBasis_cross ν m
  obtain ⟨T, hT, hK, hZ⟩ := exists_torusPartition_eq_tsum_inner_pow ρ β ε W ν hρ hβ 𝔫₁ μ m h₀ hm
    hn hM1 (hM2 𝔫₁) b
  have hZ₂ := torusPartition_eq_tsum_inner_pow_of_cross ρ β ε W ν hρ 𝔫₁ 𝔫₂ μ m h₀ hm
    (fun j ↦ (hc₂ j).trans (hm j)) hn (by omega) h₂ hM1 (hM2 𝔫₂) b
  have hZ₃ := torusPartition_eq_tsum_inner_pow_of_cross ρ β ε W ν hρ 𝔫₁ 𝔫₃ μ m h₀ hm
    (fun j ↦ (hc₃ j).trans (hm j)) hn (by omega) h₃ hM1 (hM2 𝔫₃) b
  obtain ⟨w', c, -⟩ := exists_hilbertBasis ℂ (Lp ℂ 2 (Measure.pi fun _ :
    LatticeLink (∀ j : Fin d, ZMod (m j)) (Fin d) ↦ stdGaussianPi ((n' × n') ⊕ (n' × n'))))
  rw [hZ, hZ₂, hZ₃]
  exact ContinuousLinearMap.re_tsum_inner_pow_pow_le_mul b c (hT c) hK _ hP hPN hNQ

/-! ### The pressure at zero source -/

section Pressure

open Classical in
/-- **The pressure of the Wilson torus at zero source** `ϖ(N) = |N|⁻¹ log Z(0)` on the torus with
`𝔫_ν = N_ν · 2 (r + 1)`, `|N| = ∏_ν N_ν` (`0` if an entry vanishes). -/
def torusPressure (r : ℕ) (N : Fin (d + 1) → ℕ) : ℝ :=
  if h : ∀ k, N k ≠ 0 then
    haveI : ∀ k, NeZero (N k * (2 * (r + 1))) := fun k ↦ ⟨mul_ne_zero (h k) (by omega)⟩
    Real.log (torusPartition ρ β ε 0 ν (fun k ↦ N k * (2 * (r + 1)))).re / ∏ k, (N k : ℝ)
  else 0

omit [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace.CountablyGenerated G]
  [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant] in
theorem torusPressure_eq (r : ℕ) (N : Fin (d + 1) → ℕ) [∀ k, NeZero (N k)] :
    torusPressure ρ β ε ν r N =
      Real.log (torusPartition ρ β ε 0 ν (fun k ↦ N k * (2 * (r + 1)))).re / ∏ k, (N k : ℝ) :=
  dite_eq_left fun k ↦ NeZero.ne (N k)

omit [MeasurableSpace.CountablyGenerated G] [ν.IsMulLeftInvariant] [ν.IsInvInvariant] in
/-- The zero source satisfies (M1) and (M2). -/
theorem zero_M1_M2 (r : ℕ) :
    (∀ μ : Fin (d + 1), ∀ a : ℤ, ∀ x, (0 : (Fin (d + 1) → ℝ) → ℂ)
      (Function.update x μ (2 * a * (ε * (r + 1)) - x μ)) = conj ((0 : (Fin (d + 1) → ℝ) → ℂ) x)) ∧
    (∀ μ (𝔪 : Fin (d + 1) → ℕ) (p : LatticePlaquette (RectTorus 𝔪) (Fin (d + 1))),
      (p.dir1 = μ ∨ p.dir2 = μ) → (∃ a : ℤ, rectBarycentre ε p μ = a * (ε * (r + 1))) →
        (0 : (Fin (d + 1) → ℝ) → ℂ) (rectBarycentre ε p) = 0) :=
  ⟨fun _ _ _ ↦ by simp, fun _ _ _ _ _ ↦ rfl⟩

include hρ in
/-- **The pressure is non-increasing in each entry** (Schatten monotonicity, no divisibility). -/
theorem torusPressure_update_le (hβ : 0 ≤ β) (r : ℕ) {N : Fin (d + 1) → ℕ} (hN : ∀ k, 1 ≤ N k)
    (μ : Fin (d + 1)) {x : ℕ} (hx : N μ ≤ x) :
    torusPressure ρ β ε ν r (Function.update N μ x) ≤ torusPressure ρ β ε ν r N := by
  have : ∀ k, NeZero (N k) := fun k ↦ ⟨by have := hN k; omega⟩
  have hx0 : x ≠ 0 := by have := hN μ; omega
  have : ∀ k, NeZero (Function.update N μ x k) := fun k ↦ ⟨by
    rcases eq_or_ne k μ with rfl | hk
    · rw [Function.update_self]; exact hx0
    · rw [Function.update_of_ne hk]; exact NeZero.ne _⟩
  rw [torusPressure_eq, torusPressure_eq]
  set Z := (torusPartition ρ β ε 0 ν (fun k ↦ N k * (2 * (r + 1)))).re
  set Z' := (torusPartition ρ β ε 0 ν (fun k ↦ Function.update N μ x k * (2 * (r + 1)))).re
  have hZ := re_torusPartition_zero_pos ρ β hρ ν (fun k ↦ N k * (2 * (r + 1))) ε
  have hZ' := re_torusPartition_zero_pos ρ β hρ ν
    (fun k ↦ Function.update N μ x k * (2 * (r + 1))) ε
  obtain ⟨hM1, hM2⟩ := zero_M1_M2 (d := d) ε r
  have hS := re_torusPartition_pow_le_pow_of_le ρ β ε 0 ν hρ hβ
    (fun k ↦ N k * (2 * (r + 1))) (fun k ↦ Function.update N μ x k * (2 * (r + 1))) μ
    (NeZero.ne (N μ)) hx rfl (by simp) (fun j ↦ by simp) (hM1 μ) (hM2 μ)
  -- `N_μ log Z' ≤ x log Z`
  have hlog : (N μ : ℝ) * Real.log Z' ≤ x * Real.log Z := by
    rw [← Real.log_pow, ← Real.log_pow]
    exact Real.log_le_log (pow_pos hZ' _) hS
  have hR : 0 < ∏ k ∈ Finset.univ.erase μ, (N k : ℝ) :=
    Finset.prod_pos fun k _ ↦ by exact_mod_cast hN k
  have hprod : ∏ k, (N k : ℝ) = N μ * ∏ k ∈ Finset.univ.erase μ, (N k : ℝ) :=
    (Finset.mul_prod_erase _ _ (Finset.mem_univ μ)).symm
  have hprod' : ∏ k, (Function.update N μ x k : ℝ) =
      x * ∏ k ∈ Finset.univ.erase μ, (N k : ℝ) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hNμ : (0 : ℝ) < N μ := by exact_mod_cast hN μ
  have hxpos : (0 : ℝ) < x := by exact_mod_cast Nat.pos_of_ne_zero hx0
  rw [hprod, hprod', div_le_div_iff₀ (mul_pos hxpos hR) (mul_pos hNμ hR)]
  have := mul_le_mul_of_nonneg_right hlog hR.le
  nlinarith

include hρ in
/-- **The pressure is non-increasing** for `N ≤ N'` with entries `≥ 1`: `Z_{N'}^{1/|N'|} ≤
Z_N^{1/|N|}`, through the rectangular tori. -/
theorem torusPressure_antitone (hβ : 0 ≤ β) (r : ℕ) {N N' : Fin (d + 1) → ℕ}
    (hN : ∀ k, 1 ≤ N k) (hNN' : N ≤ N') :
    torusPressure ρ β ε ν r N' ≤ torusPressure ρ β ε ν r N :=
  antitoneOn_of_update (fun _ hM μ _ hx ↦ torusPressure_update_le ρ β ε ν hρ hβ r hM μ hx) hN hNN'

include hρ in
/-- **One entry of (6.6)**: for `1 ≤ a < b < c` in the entry `μ`,
`ϖ(·a·) - ϖ(·c·) ≤ (b/(b-a)) (ϖ(·a·) - ϖ(·b·))`, from the convexity of `x ↦ x ϖ(·x·)` (the
log-convexity of `Z`) and the monotonicity. -/
theorem torusPressure_update_sub_le (hβ : 0 ≤ β) (r : ℕ) {N : Fin (d + 1) → ℕ}
    (hN : ∀ k, 1 ≤ N k) (μ : Fin (d + 1)) {a b c : ℕ} (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) :
    torusPressure ρ β ε ν r (Function.update N μ a) -
        torusPressure ρ β ε ν r (Function.update N μ c) ≤
      (b / (b - a) : ℝ) * (torusPressure ρ β ε ν r (Function.update N μ a) -
        torusPressure ρ β ε ν r (Function.update N μ b)) := by
  have hNe : ∀ (x : ℕ), 1 ≤ x → ∀ k, NeZero (Function.update N μ x k) := fun x hx k ↦ ⟨by
    rcases eq_or_ne k μ with rfl | hk
    · rw [Function.update_self]; omega
    · rw [Function.update_of_ne hk]; have := hN k; omega⟩
  have hge : ∀ (x : ℕ), 1 ≤ x → ∀ k, 1 ≤ Function.update N μ x k := fun x hx k ↦ by
    rcases eq_or_ne k μ with rfl | hk
    · rw [Function.update_self]; exact hx
    · rw [Function.update_of_ne hk]; exact hN k
  set R := ∏ k ∈ Finset.univ.erase μ, (N k : ℝ) with hRdef
  have hR : 0 < R := Finset.prod_pos fun k _ ↦ by exact_mod_cast hN k
  have hprod : ∀ x : ℕ, ∏ k, (Function.update N μ x k : ℝ) = x * R := fun x ↦ by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ), Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  have hb : 1 ≤ b := by omega
  have hc : 1 ≤ c := by omega
  have := hNe a ha
  have := hNe b hb
  have := hNe c hc
  set Za := (torusPartition ρ β ε 0 ν (fun k ↦ Function.update N μ a k * (2 * (r + 1)))).re
  set Zb := (torusPartition ρ β ε 0 ν (fun k ↦ Function.update N μ b k * (2 * (r + 1)))).re
  set Zc := (torusPartition ρ β ε 0 ν (fun k ↦ Function.update N μ c k * (2 * (r + 1)))).re
  have hϖa : torusPressure ρ β ε ν r (Function.update N μ a) = Real.log Za / (a * R) := by
    rw [torusPressure_eq, hprod]
  have hϖb : torusPressure ρ β ε ν r (Function.update N μ b) = Real.log Zb / (b * R) := by
    rw [torusPressure_eq, hprod]
  have hϖc : torusPressure ρ β ε ν r (Function.update N μ c) = Real.log Zc / (c * R) := by
    rw [torusPressure_eq, hprod]
  have hZa : 0 < Za := re_torusPartition_zero_pos ρ β hρ ν _ ε
  have hZb : 0 < Zb := re_torusPartition_zero_pos ρ β hρ ν _ ε
  have hZc : 0 < Zc := re_torusPartition_zero_pos ρ β hρ ν _ ε
  obtain ⟨hM1, hM2⟩ := zero_M1_M2 (d := d) ε r
  have hlc : Zb ^ (c - a) ≤ Za ^ (c - b) * Zc ^ (b - a) :=
    re_torusPartition_pow_le_mul_pow ρ β ε 0 ν hρ hβ
      (fun k ↦ Function.update N μ a k * (2 * (r + 1)))
      (fun k ↦ Function.update N μ b k * (2 * (r + 1)))
      (fun k ↦ Function.update N μ c k * (2 * (r + 1))) μ ha hab.le hbc.le (by simp) (by simp)
      (by simp) (fun j ↦ by simp) (fun j ↦ by simp) (hM1 μ) (hM2 μ)
  have hconv : ((c : ℝ) - a) * Real.log Zb ≤
      ((c : ℝ) - b) * Real.log Za + ((b : ℝ) - a) * Real.log Zc := by
    have h := Real.log_le_log (pow_pos hZb _) hlc
    rw [Real.log_mul (pow_pos hZa _).ne' (pow_pos hZc _).ne', Real.log_pow, Real.log_pow,
      Real.log_pow] at h
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    exact h
  have hmono := torusPressure_update_le ρ β ε ν hρ hβ r (hge a ha) μ (x := b) (by simp; omega)
  rw [Function.update_idem] at hmono
  have hax : (0 : ℝ) < a := by exact_mod_cast ha
  have hbx : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hcx : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  rw [hϖa, hϖb] at hmono
  rw [hϖa, hϖb, hϖc]
  refine sub_le_div_mul_sub_of_convex (a := (a : ℝ)) (b := (b : ℝ)) (r := (c : ℝ))
    (ϖa := Real.log Za / (a * R)) (ϖb := Real.log Zb / (b * R)) (ϖr := Real.log Zc / (c * R))
    hax (by exact_mod_cast hab) (by exact_mod_cast hbc) ?_ hmono
  have hx : ∀ (x : ℝ) (L : ℝ), 0 < x → x * (L / (x * R)) = L / R := fun x L hx ↦ by
    field_simp
  rw [hx _ _ hax, hx _ _ hbx, hx _ _ hcx]
  rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
  have hRi : 0 < R⁻¹ := inv_pos.2 hR
  nlinarith [mul_le_mul_of_nonneg_right hconv hRi.le]

include hρ in
/-- **[Y] (6.6) on the Wilson torus**: for `1 ≤ a < b < c`, the pressures at zero source of the
cubic tori with `a`, `b`, `c` blocks of `2 (r + 1)` sites per side satisfy
`0 ≤ ϖ(a) - ϖ(c) ≤ (1 + b/(b-a))^{d+1} (ϖ(a) - ϖ(b))`; with `b = La`, `c = L^{m-m'} a` this is
`0 ≤ π_{m'} - π_m ≤ ((2L-1)/(L-1))^{d+1} (π_{m'} - π_{m'+1})`. -/
theorem torusPressure_sub_le_pow_mul_sub (hβ : 0 ≤ β) (r : ℕ) {a b c : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hbc : b < c) :
    0 ≤ torusPressure ρ β ε ν r (fun _ : Fin (d + 1) ↦ a) -
        torusPressure ρ β ε ν r (fun _ : Fin (d + 1) ↦ c) ∧
      torusPressure ρ β ε ν r (fun _ : Fin (d + 1) ↦ a) -
          torusPressure ρ β ε ν r (fun _ : Fin (d + 1) ↦ c) ≤
        (1 + (b / (b - a) : ℝ)) ^ (d + 1) * (torusPressure ρ β ε ν r (fun _ : Fin (d + 1) ↦ a) -
          torusPressure ρ β ε ν r (fun _ : Fin (d + 1) ↦ b)) := by
  have hc0 : (0 : ℝ) ≤ b / (b - a) := div_nonneg (Nat.cast_nonneg _)
    (by rw [sub_nonneg]; exact_mod_cast hab.le)
  refine ⟨sub_nonneg.2 (torusPressure_antitone ρ β ε ν hρ hβ r (fun _ ↦ ha)
    fun _ ↦ (hab.trans hbc).le), ?_⟩
  exact sub_le_pow_mul_sub hc0 hab.le hbc.le
    (fun N N' hN hNN' ↦ torusPressure_antitone ρ β ε ν hρ hβ r (fun k ↦ ha.trans (hN k)) hNN')
    fun N hN μ ↦ torusPressure_update_sub_le ρ β ε ν hρ hβ r (fun k ↦ ha.trans (hN k)) μ ha hab hbc

end Pressure

end LatticeGauge
