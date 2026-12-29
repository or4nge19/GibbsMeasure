/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermMembership

/-!
# The gauge identity of the probe gain

The proof of eq:interacting-P-probe-gain (QED3.tex 31a47c5 l.18285–18298): "Real gauge invariance
must be used before continuing to the complex gauge parameter. On the convex open set where
`|[t B_j - z dλ]_X|_∞ < e_j^{-1+ε}`, the analytic function `z ↦ E_j^d(X, [t B_j - z dλ]_X)` equals
`E_j^d(X, t B_j)` for real `z` near zero: the unrestricted connection is related to `t B_j` by a
real gauge transformation, and locality permits the restriction. The identity theorem gives this
equality throughout that set. In particular it holds at `z = t`". Here `E_j^d(X, ·)` is the
carrier's `chamberDeterminantTerm` at the step data of level `k`, `[·]_X` keeps the links based in
the cubes of `X` (the locality of `chamberDeterminantTerm_congr_of_cubeIndex`) and `dλ` is the
lattice gradient of a real `λ`; the sup norm is in the link variables, `L^k |·|` (the domain
`G̃_k` of `IsLocallyGaugeBounded`, on which `E_k^d(X, ·)` is complex differentiable under a
charge ceiling, `exists_chargeCeiling_differentiableAt_chamberDeterminantTerm`).

* `eq_of_differentiableOn_of_ofReal_eq`: the identity theorem in the form used: a function
  complex differentiable on an open preconnected set containing `0` that is constant on the real
  line is constant on the set.
* `convex_setOf_mul_norm_sub_mul_lt`: `{w | n ‖p - w v‖ < r}` is convex.
* `exists_chargeCeiling_chamberDeterminantTerm_restrict_sub_mul_gradient`: the gauge identity
  `E_k^d(X, [B - z dλ]_X) = E_k^d(X, B)` on the printed convex open set, at every level, cube side,
  character, connected polymer and charge below a ceiling.
* `exists_chargeCeiling_chamberDeterminantTerm_smul_restrict_sub_gradient`: its case `z = t`,
  `E_k^d(X, t B) = E_k^d(X, t [B - dλ]_X)` (`t B_X` of l.18283).

The search for an existing statement (2026-11-16, `git grep -n -E` with the pattern
`(theorem|lemma|def|abbrev|instance|structure|class) +[^ ]*<fragment>`, tested on the qualified
`_root_.Matrix.sum_norm_smul_one_sub_smul_apply_le`): the real gauge invariance of
`chamberDeterminantTerm` is `chamberDeterminantTerm_gauge_of_cubeIndex`; no statement for complex
gauge parameters, and none for `accumulatedDeterminant` (fragments
`accumulatedDeterminant[^ ]*[Gg]auge`, `[Gg]auge[^ ]*accumulatedDeterminant`: 0 hits).

## References

* QED3.tex 31a47c5: l.18264–18298 (eq:interacting-P-probe-gain, proof), l.8280–8296.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Function CubicalCell CubicalCochain EuclideanSpace LatticeGauge
open LatticeGauge.Abelian ZMod SimpleGraph AffineSignedPerm

namespace AbelianGauge

/-- **The identity theorem on a preconnected open set through the real line**: if `f` is complex
differentiable on an open preconnected `U ∋ 0` and `f x = c` at every real `x`, then `f = c` on
`U`. -/
theorem eq_of_differentiableOn_of_ofReal_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {f : ℂ → E} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) (hf : DifferentiableOn ℂ f U) {c : E} (hreal : ∀ x : ℝ, f x = c) :
    ∀ z ∈ U, f z = c := by
  have hseq : Tendsto (fun n : ℕ ↦ 1 / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n ↦
        Set.mem_compl_singleton_iff.2 (one_div_ne_zero (Nat.cast_add_one_ne_zero n))⟩
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = (fun _ ↦ c) z :=
    hseq.frequently (Eventually.frequently (Eventually.of_forall fun n ↦ by
      have e : 1 / ((n : ℂ) + 1) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
      rw [e]
      exact hreal _))
  exact fun z hz ↦
    (hf.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const hUc h0
      hfreq hz

/-- **A disc condition in a complex parameter is convex**: `{w | n ‖p - w v‖ < r}`. -/
theorem convex_setOf_mul_norm_sub_mul_lt (p v : ℂ) {n r : ℝ} (hn : 0 ≤ n) :
    Convex ℝ {w : ℂ | n * ‖p - w * v‖ < r} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hab' : (a : ℂ) + b = 1 := by exact_mod_cast hab
  have e : p - (a • x + b • y) * v = a • (p - x * v) + b • (p - y * v) := by
    simp only [Complex.real_smul]
    linear_combination (-p) * hab'
  have h1 : n * ‖p - (a • x + b • y) * v‖ ≤ a * (n * ‖p - x * v‖) + b * (n * ‖p - y * v‖) := by
    rw [e]
    calc n * ‖a • (p - x * v) + b • (p - y * v)‖ ≤
          n * (a * ‖p - x * v‖ + b * ‖p - y * v‖) := by
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (le_of_eq ?_)) hn
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * (n * ‖p - x * v‖) + b * (n * ‖p - y * v‖) := by ring
  refine h1.trans_lt ?_
  rcases ha.lt_or_eq with ha' | ha'
  · calc a * (n * ‖p - x * v‖) + b * (n * ‖p - y * v‖) < a * r + b * r :=
          add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx ha')
            (mul_le_mul_of_nonneg_left hy.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]
  · have hb1 : b = 1 := by rw [← ha', zero_add] at hab; exact hab
    rw [← ha', hb1, zero_mul, zero_add, one_mul]
    exact hy

/-- **The gauge identity of eq:interacting-P-probe-gain** (QED3.tex 31a47c5 l.18285–18298): there
are the constant `a'` and the charge ceiling `ē₀` of
`exists_chargeCeiling_differentiableAt_chamberDeterminantTerm` such that, at the step data of every
level `k` (`L ∣ M`, `M/L` odd, `4L < M`, `M` above the fermion threshold, odd `K' ≥ 13`,
`0 ≤ m ≤ L^{-k}`, `0 < e ≤ ē₀`, an antiperiodic-type character), for every connected polymer `X`,
every complex connection `B` and every real `λ`: on the convex open set `U` of the `z ∈ ℂ` with
`L^k |[B - z dλ]_X|_∞ < e^{-1+ε}`, if `0 ∈ U` (that is `L^k |[B]_X|_∞ < e^{-1+ε}`), then
`E_k^d(X, [B - z dλ]_X) = E_k^d(X, B)` for every `z ∈ U`. Proof: for real `z` the restriction agrees
with `B - z dλ` on the links of `X` (`chamberDeterminantTerm_congr_of_cubeIndex`) and `z λ` is a
real gauge (`chamberDeterminantTerm_gauge_of_cubeIndex`); on `U` the restricted connection lies in
`G̃_k`, so `z ↦ E_k^d(X, [B - z dλ]_X)` is complex differentiable there; `U` is open and convex, and
the identity theorem (`eq_of_differentiableOn_of_ofReal_eq`) concludes. -/
theorem exists_chargeCeiling_chamberDeterminantTerm_restrict_sub_mul_gradient {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
        (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ),
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l else 0‖ <
          e ^ (-1 + ε)) →
      ∀ z : ℂ, (∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l
          - z * (gradient (Pi.single · 1) lam l : ℂ) else 0‖ < e ^ (-1 + ε)) →
      chamberDeterminantTerm ρ L M K' k m e αχ X
          (fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l - z *
          (gradient (Pi.single · 1) lam l : ℂ) else 0) = chamberDeterminantTerm ρ L M K' k m e
          αχ X B := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_differentiableAt_chamberDeterminantTerm hρ hρ1 L hL hL5 hε hαh0 hαh1
  refine ⟨a', ha', ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ X
    hX B lam hB0 z hz ↦ ?_⟩
  have h3 : 3 * M + L ≤ L * (M * K') :=
    three_mul_add_le_mul_mul_of_thirteen_le hL.pos (by omega) h13
  have hr : (0 : ℝ) < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  have hreal : ∀ x : ℝ, chamberDeterminantTerm ρ L M K' k m e αχ X
      (fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l - (x : ℂ) *
      (gradient (Pi.single · 1) lam l : ℂ) else 0) = chamberDeterminantTerm ρ L M K' k m e αχ X
      B := fun x ↦ by
    refine (chamberDeterminantTerm_congr_of_cubeIndex hL hLM hoddM h4 h3 k m e αχ X
      (A := fun l ↦ B l - (x : ℂ) * (gradient (Pi.single · 1) lam l : ℂ))
      fun l hl ↦ by simp only [hl, ↓reduceIte]).trans ?_
    refine chamberDeterminantTerm_gauge_of_cubeIndex hL hLM hoddM h4 h3 k m e αχ X (x • lam)
      fun l _ ↦ ?_
    rw [_root_.map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  have hdiff : DifferentiableOn ℂ
      (fun w : ℂ ↦ chamberDeterminantTerm ρ L M K' k m e αχ X
      (fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l - w *
      (gradient (Pi.single · 1) lam l : ℂ) else 0))
      {w : ℂ | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
          w * (gradient (Pi.single · 1) lam l : ℂ) else 0‖ < e ^ (-1 + ε)} := fun w hw ↦ by
    have hmem : IsLocallyGaugeBounded (L ^ k) (L * (M * K')) M ((5 * M : ℕ) : ℝ) (e ^ (-1 + ε))
        (fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l - w *
            (gradient (Pi.single · 1) lam l : ℂ) else 0) :=
      ⟨0, _, (zero_add _).symm, fun _ ↦ by simp, fun l ↦ (hw l).le,
        fun _ ↦ ⟨0, fun _ _ _ _ ↦ (show _ = (0 : ℝ) by simp).trans_le hr.le⟩⟩
    have hinner : DifferentiableAt ℂ
        (fun w : ℂ ↦
        (fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l - w *
        (gradient (Pi.single · 1) lam l : ℂ) else 0)) w := by
      refine differentiableAt_pi.2 fun l ↦ ?_
      by_cases hl : cubeIndex (L ^ k * M) (L * K') l.site ∈ X
      · simp only [hl, ↓reduceIte]
        exact (differentiableAt_const _).sub (differentiableAt_id.mul_const _)
      · simp only [hl, ↓reduceIte]
        exact differentiableAt_const _
    exact ((H M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ _ hmem αχ hχ X hX).comp w
      hinner).differentiableWithinAt
  have hUo : IsOpen
      {w : ℂ | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
      w * (gradient (Pi.single · 1) lam l : ℂ) else 0‖ < e ^ (-1 + ε)} := by
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun l ↦ isOpen_lt ?_ continuous_const
    by_cases hl : cubeIndex (L ^ k * M) (L * K') l.site ∈ X
    · simp only [hl, ↓reduceIte]
      fun_prop
    · simp only [hl, ↓reduceIte]
      fun_prop
  have hUc : Convex ℝ
      {w : ℂ | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
      w * (gradient (Pi.single · 1) lam l : ℂ) else 0‖ < e ^ (-1 + ε)} := by
    rw [Set.ofPred_forall]
    refine convex_iInter fun l ↦ ?_
    by_cases hl : cubeIndex (L ^ k * M) (L * K') l.site ∈ X
    · simp only [hl, ↓reduceIte]
      exact convex_setOf_mul_norm_sub_mul_lt _ _ (by positivity)
    · simp only [hl, ↓reduceIte, norm_zero, mul_zero, hr, Set.ofPred_true]
      exact convex_univ
  have h0 : (0 : ℂ) ∈
      {w : ℂ | ∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
      w * (gradient (Pi.single · 1) lam l : ℂ) else 0‖ < e ^ (-1 + ε)} := fun l ↦ by
    simpa only [zero_mul, sub_zero] using hB0 l
  exact eq_of_differentiableOn_of_ofReal_eq hUo hUc.isPreconnected h0 hdiff hreal z hz

/-- **The gauge identity at `z = t`** (QED3.tex 31a47c5 l.18296–18298, "In particular it holds at
`z = t`"): with the constants of
`exists_chargeCeiling_chamberDeterminantTerm_restrict_sub_mul_gradient`, if
`L^k |t [B]_X|_∞ < e^{-1+ε}` and `L^k |t [B - dλ]_X|_∞ < e^{-1+ε}`, then
`E_k^d(X, t B) = E_k^d(X, t [B - dλ]_X)`, the restricted local constant removal `t B_X` of
l.18279–18283. -/
theorem exists_chargeCeiling_chamberDeterminantTerm_smul_restrict_sub_gradient {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ} (hε : 0 < ε) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a' : ℝ, 0 ≤ a' ∧ ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ (M K' : ℕ) [NeZero M] [NeZero K'], L ∣ M → Odd (M / L) → 4 * L < M →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' 2 ≤ (M : ℝ) → Odd K' → 13 ≤ K' →
      ∀ (k : ℕ) (m : ℝ), 0 ≤ m → m ≤ 1 / (L ^ k : ℕ) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
      (∀ I, Complex.exp (Complex.I * e * αχ I) ^ 2 = 1) →
      ∀ X : Finset (Fin 3 → ZMod (L * K')),
      ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
        (X : Set (Fin 3 → ZMod (L * K')))).Connected →
      ∀ (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
        (lam : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → ℝ),
      ∀ t : ℂ,
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then t * B l else
          0‖ < e ^ (-1 + ε)) →
      (∀ l, ((L ^ k : ℕ) : ℝ) * ‖t *
          (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
          (gradient (Pi.single · 1) lam l : ℂ) else 0)‖ <
        e ^ (-1 + ε)) →
      chamberDeterminantTerm ρ L M K' k m e αχ X (t • B) =
        chamberDeterminantTerm ρ L M K' k m e αχ X
            (fun l ↦ t *
            (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
            (gradient (Pi.single · 1) lam l : ℂ) else 0)) := by
  obtain ⟨a', ha', ē₀, hē₀, H⟩ :=
    exists_chargeCeiling_chamberDeterminantTerm_restrict_sub_mul_gradient hρ hρ1 L hL hL5 hε hαh0
      hαh1
  refine ⟨a', ha', ē₀, hē₀, fun M K' _ _ hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ X
    hX B lam t h0 ht ↦ ?_⟩
  have e1 :
      (fun l ↦ if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (t • B) l - t *
      (gradient (Pi.single · 1) lam l : ℂ) else 0) =
      fun l ↦ t *
          (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
          (gradient (Pi.single · 1) lam l : ℂ) else 0) := by
    funext l
    split_ifs
    · simp only [Pi.smul_apply, smul_eq_mul]
      ring
    · rw [mul_zero]
  have h := H M K' hLM hoddM h4 hthr hoddK h13 k m hm0 hm1 e he he₀ αχ hχ X hX (t • B) lam
    (fun l ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using h0 l) t (fun l ↦ by
      have e2 :
          (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then (t • B) l - t *
          (gradient (Pi.single · 1) lam l : ℂ) else 0) =
          t * (if cubeIndex (L ^ k * M) (L * K') l.site ∈ X then B l -
              (gradient (Pi.single · 1) lam l : ℂ) else 0) := congrFun e1 l
      rw [e2]
      exact ht l)
  rw [e1] at h
  exact h.symm

end AbelianGauge
