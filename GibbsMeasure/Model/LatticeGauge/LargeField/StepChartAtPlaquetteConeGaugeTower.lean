/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtPlaquetteConeBlockSum
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionPairTower

/-!
# The tower of pair gauge averages on the backward cone of a link, from the fine plaquettes

The inputs of the level induction of the pair gauge averages on the backward cone of a link of
level `j`, under the fine plaquette bound on a ball around the link (CMP 98 (52) on a ball): the
loops of the cone within any radius, and the bound of the transport of the average of a gauge
function along a path of the cone (the identity (A.9d) with the row bound (5.0)).

## Main results

* `LatticeGauge.exists_cone_loops_lt_of_ball`: the loops of the cone within a given radius.
* `LatticeGauge.exists_norm_towerGaugeAverage_sub_unitaryConj_le_of_cone_of_ball`: the transport of
  `Q'_t ω` along a path of the cone is within `|w| · 2 L^{K-t} Γ s` of its value.

Host: `LatticeGauge.towerGaugeAverage`, `LatticeGauge.towerBlockSumAverage` (carrier); no new
object.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- **The loops of the root averages on the backward cone of a link from the fine plaquettes near
the link, within a given radius** (CMP 98 (52) on a ball, PDF p. 26): for every `ρ > 0` there is
`a₀ > 0` such that, when the fine plaquettes of `U` within `(6 d + 6 + (5 d + 5) L) L^{K-j}` of the
corner of `c₀` are within `a (λ L^{-K})²` of `1`, `0 ≤ a ≤ a₀`, `0 < λ ≤ L^j`, the block loops of
the root averages at the links of the cone of `c₀` are within `ρ` of `1`. -/
theorem exists_cone_loops_lt_of_ball {L : ℕ} [NeZero L] (hL : 2 ≤ L) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ a₀ > 0, ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ i, j ≤ i → i < K → ∀ c' : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ((towerIndex L N i j c'.site = c₀.site ∨
            towerIndex L N i j c'.site = c₀.site + Pi.single c₀.dir 1) ∧
          (towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site ∨
            towerIndex L N i j (c'.site + Pi.single c'.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
          (torusBlockCenter L (towerSize L N i) c'.site)
          (blockLoopWord L c'.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < ρ := by
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ,
      κ = Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  refine ⟨min (1 / (3 * (432 * κ ^ 2 + 1))) (ρ / (4 * (q + 1))),
    lt_min (by positivity) (by positivity),
    fun N K _ hNc U j c₀ a lam ha haa₀ hlam0 hlamj hU i hji hiK c' hc' t ht ↦ ?_⟩
  have ha3 : a ≤ 1 / (3 * (432 * κ ^ 2 + 1)) := haa₀.trans (min_le_left _ _)
  have ha4 : a ≤ ρ / (4 * (q + 1)) := haa₀.trans (min_le_right _ _)
  have hκa : 432 * κ ^ 2 * a ≤ 1 / 3 := by
    rw [le_div_iff₀ (by positivity)] at ha3
    nlinarith
  have hκ' : 432 * (Real.pi * (Fintype.card ι + 1) * (2 * Fintype.card ι + 3)) ^ 2 * a ≤
      1 / 3 := by
    rw [← hκ]
    exact hκa
  have hqa : q * (2 * a) ≤ ρ / 2 := by
    rw [le_div_iff₀ (by positivity)] at ha4
    nlinarith
  have hN' : 2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N :=
    calc 2 * ((2 * Fintype.card ι + 3) * L + 1) = 2 * (coarsePlaquetteRadius ι L + 1) := by
          unfold coarsePlaquetteRadius
          ring
      _ ≤ L * N := hNc
  have hLn : 0 < L := by omega
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hsq : ∀ i, j ≤ i → (lam * ((L : ℝ) ^ i)⁻¹) ^ 2 ≤ 1 := fun i hji ↦ by
    have h1' : lam * ((L : ℝ) ^ i)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv]
      exact (div_le_one (by positivity)).2 (hlamj.trans (pow_le_pow_right₀ hL1 hji))
    exact pow_le_one₀ (by positivity) h1'
  have hx : towerIndex L N i j c'.site ∈
      ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) :=
    Finset.mem_insert.2 (hc'.1.imp id fun h ↦ Finset.mem_singleton.2 h)
  have h575 := torusDist_towerIndex_towerCorner_le_of_mem hji hiK.le c₀ hx
  have hε := pow_mul_sub_mul_mul_inv_pow_sq hLn (show j ≤ K by omega) a lam
  have hε1 := pow_mul_sub_mul_mul_inv_pow_sq hLn (show i + 1 ≤ K by omega) a lam
  have hloop := norm_pathHolonomy_blockLoopWord_levelFieldN_sub_one_le_of_near hL hN' U
    (towerCorner L N K j c₀.site) (j := K - j) (Nat.sub_le K j)
    (a := a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)
    (ε₀ := (L : ℝ) ^ (2 * (K - j)) * (a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2)) (by positivity) rfl
    (by
      rw [hε]
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right ha (hsq j le_rfl))
        (by positivity)).trans hκ')
    (s := (Fintype.card ι : ℝ) + 1)
    (fun p hp' ↦ hU p (hp'.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))))
    (by omega) hiK c' (by rw [show K - (K - j) = j by omega]; exact h575) ht
  rw [hε1, ← hq] at hloop
  have h2a : 2 * (a * (lam * ((L : ℝ) ^ (i + 1))⁻¹) ^ 2) ≤ 2 * a := by
    have := mul_le_of_le_one_right ha (hsq (i + 1) (by omega))
    linarith
  calc _ ≤ q * (2 * (a * (lam * ((L : ℝ) ^ (i + 1))⁻¹) ^ 2)) := hloop
    _ ≤ q * (2 * a) := mul_le_mul_of_nonneg_left h2a hq0
    _ ≤ ρ / 2 := hqa
    _ < ρ := by linarith

variable (A) in
/-- **The transport of the average of a gauge function along a path of the backward cone of a
link, from the fine plaquettes near the link** (the identity (A.9d) with the row bound (5.0);
CMP 98 (52) on a ball, (124), (130)–(131)): with `Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`, under the
plaquette premise, if `‖D(U) ω (l)‖ ≤ s` on the fine links of the cone, then for every level
`t ∈ [j, K]` and every path `w` of level `t` on the cone,
`‖Q'_t ω (x) - Ad(Ū^t(w)) Q'_t ω (x_w)‖ ≤ |w| · 2 L^{K-t} Γ s`. -/
theorem exists_norm_towerGaugeAverage_sub_unitaryConj_le_of_cone_of_ball [FiniteDimensional ℂ A]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (s : ℝ), 0 ≤ s →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(gaugeDirection (Pi.single · 1) U ω l : A)‖ ≤ s) →
      ∀ t, j ≤ t → t ≤ K → ∀ (x : ι → ZMod (towerSize L N t)) (w : List (ι × Bool)),
      (∀ b ∈ pathLinks (Pi.single · 1) x w,
        (towerIndex L N t j b.site = c₀.site ∨
          towerIndex L N t j b.site = c₀.site + Pi.single c₀.dir 1) ∧
        (towerIndex L N t j (b.site + Pi.single b.dir 1) = c₀.site ∨
          towerIndex L N t j (b.site + Pi.single b.dir 1) = c₀.site + Pi.single c₀.dir 1)) →
        ‖(towerGaugeAverage contourFamily U t ω x : A) -
            unitaryConj (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U t) x w)
              (towerGaugeAverage contourFamily U t ω (pathEnd (Pi.single · 1) x w))‖ ≤
          w.length * (2 * ((L : ℝ) ^ (K - t) *
            Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * s) := by
  obtain ⟨r, hr, HG⟩ := exists_towerGaugeAverage_sub_unitaryConj_eq_pathHolonomyDeriv_of_cone
    (ι := ι) (A := A) (L := L)
  obtain ⟨a₁, ha₁, HL⟩ := exists_cone_loops_lt_of_ball (ι := ι) A hL hr
  obtain ⟨α₀, hα₀, C₁', hC₁', a₂, ha₂, HB⟩ :=
    exists_norm_towerBlockSumAverage_apply_le_of_cone_of_ball (ι := ι) A hL
  refine ⟨α₀, hα₀, C₁', hC₁', min a₁ a₂, lt_min ha₁ ha₂, fun M₀ hM₀ hM₀4 N K _ hN U j c₀ a lam
    ha haa₀ hlam0 hlamj hU ω s hs hω t hjt htK x w hw ↦ ?_⟩
  have hNc : 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N :=
    hM₀.trans (Nat.mul_le_mul_left L hN)
  have hfin (y : ι → ZMod (towerSize L N j))
      (h : y = c₀.site ∨ y = c₀.site + Pi.single c₀.dir 1) :
      y ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) :=
    Finset.mem_insert.2 (h.imp id Finset.mem_singleton.2)
  have hor (y : ι → ZMod (towerSize L N j))
      (h : y ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _)) :
      y = c₀.site ∨ y = c₀.site + Pi.single c₀.dir 1 :=
    (Finset.mem_insert.1 h).imp id Finset.mem_singleton.1
  rw [HG N K U isContourChoice_contourFamily hjt htK c₀
    (fun t' hjt' ht'K c' h1 h2 τ hτ ↦ HL N K hNc U j c₀ a lam ha (haa₀.trans (min_le_left _ _))
      hlam0 hlamj hU t' hjt' ht'K c' ⟨hor _ h1, hor _ h2⟩ τ hτ)
    x w (fun b hb ↦ ⟨hfin _ (hw b hb).1, hfin _ (hw b hb).2⟩) ω]
  refine norm_pathHolonomyDeriv_le_of_pathLinks _ _ _ x w fun b hb ↦ ?_
  exact HB M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha (haa₀.trans (min_le_right _ _)) hlam0 hlamj hU
    (gaugeDirection (Pi.single · 1) U ω) s hs hω t hjt htK b (hw b hb)

variable (A) in
/-- **Lemma 5.2 (i) on the backward cone of a link, from the fine plaquettes near the link** (a
REDUCTION to (5.4) for the new averages of `W`; CMP 98 (52) on a ball, (89)–(91), (105)): there
are `r`, `C`, `α₀`, `C₁′`, `a₀` depending on `d`, `L` and the algebra such that, under the
plaquette premise, for a gauge function `ω` with `‖ω‖ ≤ α` and `‖D(U) ω‖ ≤ s` on the fine links
of the cone, `d L · 2 Γ s ≤ p`, `Γ = exp (2 d C₁′ α₀ / (L (L² - 1)))`, if the relative contour
variables of the new averages of `W` of level `i + 1` at the centres above `{c₀₋, c₀₊}` are
`e^{t}` with `‖t‖ ≤ q L^{K-i-1}`, `B (L² - 1) = 2 C p (q + 2 p)`, `q L^{K-j-1} ≤ r`,
`2 p L^{K-j-1} ≤ r`, `2 B L^{K-j-1} ≤ p` and `α + B L^{2(K-j)} ≤ 1/4`, then at every site `z` of
level `i ∈ [j, K]` above `{c₀₋, c₀₊}` the normaliser quotient of `e^{-iω}` is `e^{-iμ}` with
`‖μ - Q'_i ω (z)‖ ≤ B (L^{2(K-i)} - 1)`. -/
theorem exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_cone_of_ball
    [FiniteDimensional ℂ A] [Nontrivial A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∃ α₀ > 0, ∃ C₁' ≥ 0, ∃ a₀ > 0, ∀ M₀ : ℕ,
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * M₀ → 4 ≤ M₀ → ∀ (N K : ℕ) [NeZero N], M₀ ≤ N →
      ∀ (U W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (j : ℕ)
        (c₀ : LatticeLink (ι → ZMod (towerSize L N j)) ι) (a lam : ℝ), 0 ≤ a → a ≤ a₀ →
      0 < lam → lam ≤ (L : ℝ) ^ j →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        torusDist p.site (towerCorner L N K j c₀.site) ≤
          (6 * Fintype.card ι + 6 + (5 * Fintype.card ι + 5) * L) * (L : ℝ) ^ (K - j) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
          a * (lam * ((L : ℝ) ^ K)⁻¹) ^ 2) →
      ∀ (ω : (ι → ZMod (towerSize L N K)) → selfAdjoint A) (α s p q B : ℝ), 0 ≤ s → 0 ≤ q →
      0 ≤ B → (∀ x, ‖(ω x : A)‖ ≤ α) →
      (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        (towerIndex L N K j l.site = c₀.site ∨
          towerIndex L N K j l.site = c₀.site + Pi.single c₀.dir 1) →
        (towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site ∨
          towerIndex L N K j (l.site + Pi.single l.dir 1) = c₀.site + Pi.single c₀.dir 1) →
        ‖(gaugeDirection (Pi.single · 1) U ω l : A)‖ ≤ s) →
      Fintype.card ι * L *
          (2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * s) ≤ p →
      B * ((L : ℝ) ^ 2 - 1) = 2 * C * p * (q + 2 * p) →
      q * (L : ℝ) ^ (K - (j + 1)) ≤ r → 2 * p * (L : ℝ) ^ (K - (j + 1)) ≤ r →
      2 * B * (L : ℝ) ^ (K - (j + 1)) ≤ p → α + B * ((L : ℝ) ^ (K - j)) ^ 2 ≤ 1 / 4 →
      (∀ i, j ≤ i → i < K → ∀ z : ι → ZMod (towerSize L N i),
        towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
        ∀ n ∈ blockOffsets L, ∀ γ ∈ contourFamily n, ∃ t : A,
          ((pathHolonomy (Pi.single · 1) (towerNewAverage contourFamily U W (i + 1))
              (torusBlockCenter L (towerSize L N i) z) γ *
            (pathHolonomy (Pi.single · 1) (levelFieldN A L N K U (i + 1))
              (torusBlockCenter L (towerSize L N i) z) γ)⁻¹ : unitary A) : A) = exp t ∧
            ‖t‖ ≤ q * (L : ℝ) ^ (K - (i + 1))) →
      ∀ i, j ≤ i → i ≤ K → ∀ z : ι → ZMod (towerSize L N i),
        towerIndex L N i j z ∈ ({c₀.site, c₀.site + Pi.single c₀.dir 1} : Finset _) →
        ∃ μ : A, (towerNormalizerQuotient contourFamily U
            (fun x ↦ selfAdjoint.expUnitary (-ω x)) W i z : A) = exp (-(I • μ)) ∧
          ‖μ - (towerGaugeAverage contourFamily U i ω z : A)‖ ≤
            B * (((L : ℝ) ^ (K - i)) ^ 2 - 1) := by
  obtain ⟨r, hr, C, hC, HD⟩ := exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le (ι := ι) A
  obtain ⟨α₀, hα₀, C₁', hC₁', a₀, ha₀, HC⟩ :=
    exists_norm_towerGaugeAverage_sub_unitaryConj_le_of_cone_of_ball (ι := ι) A hL
  refine ⟨r, hr, C, hC, α₀, hα₀, C₁', hC₁', a₀, ha₀, fun M₀ hM₀ hM₀4 N K _ hN U W j c₀ a lam ha
    haa₀ hlam0 hlamj hU ω α s p q B hs hq hB0 hωα hω hp hB hqr hpr hBp hα hσ ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hpow : ∀ i, j ≤ i → (L : ℝ) ^ (K - (i + 1)) ≤ (L : ℝ) ^ (K - (j + 1)) := fun i hji ↦
    pow_le_pow_right₀ hL1 (by omega)
  have hΓs : 0 ≤ 2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * s :=
    mul_nonneg (mul_nonneg zero_le_two (Real.exp_pos _).le) hs
  have hp0 : 0 ≤ p := le_trans (mul_nonneg (by positivity) hΓs) hp
  refine HD L N K contourFamily isContourChoice_contourFamily U W ω j
    {c₀.site, c₀.site + Pi.single c₀.dir 1}
    (fun i ↦ q * (L : ℝ) ^ (K - (i + 1))) (fun i ↦ p * (L : ℝ) ^ (K - (i + 1)))
    (fun i ↦ B * (((L : ℝ) ^ (K - i)) ^ 2 - 1)) (fun i hji hiK ↦ ?_) ?_ (fun i hji hiK y hy ↦ ?_)
    (fun i hji hiK z hz ↦ ⟨hσ i hji hiK z hz, fun n hn γ hγ ↦ ?_⟩)
  · have hK : K - i = K - (i + 1) + 1 := by omega
    have H := pairTower_step_arith hL1 hC hp0 hq hB0 hB (K - (i + 1))
      ((mul_le_mul_of_nonneg_left (hpow i hji) (mul_nonneg zero_le_two hB0)).trans hBp)
    simp only [hK]
    exact ⟨(mul_le_mul_of_nonneg_left (hpow i hji) hq).trans hqr,
      H.1.trans ((mul_le_mul_of_nonneg_left (hpow i hji) (mul_nonneg zero_le_two hp0)).trans hpr),
      H.2⟩
  · simp
  · have h1 := norm_towerGaugeAverage_le isContourChoice_contourFamily U hωα hiK y
    have h2 : ((L : ℝ) ^ (K - i)) ^ 2 ≤ ((L : ℝ) ^ (K - j)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ hL1 (by omega)) 2
    have h3 := mul_le_mul_of_nonneg_left h2 hB0
    linarith
  · have hlen := length_le_of_mem_contourFamily hn hγ
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 hγ
    have hor := (Finset.mem_insert.1 hz).imp id Finset.mem_singleton.1
    have hC2 := HC M₀ hM₀ hM₀4 N K hN U j c₀ a lam ha haa₀ hlam0 hlamj hU ω s hs hω (i + 1)
      (by omega) hiK (torusBlockCenter L (towerSize L N i) z) (axialWord o n) fun b hb ↦ by
        have hb' := torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hn) hb
        exact ⟨hor.imp (fun h ↦ (towerIndex_succ_eq_towerIndex_torusBlockIndex hji _).trans
            ((congrArg (towerIndex L N i j) hb'.1).trans h))
          (fun h ↦ (towerIndex_succ_eq_towerIndex_torusBlockIndex hji _).trans
            ((congrArg (towerIndex L N i j) hb'.1).trans h)),
          hor.imp (fun h ↦ (towerIndex_succ_eq_towerIndex_torusBlockIndex hji _).trans
            ((congrArg (towerIndex L N i j) hb'.2).trans h))
          (fun h ↦ (towerIndex_succ_eq_towerIndex_torusBlockIndex hji _).trans
            ((congrArg (towerIndex L N i j) hb'.2).trans h))⟩
    refine (norm_sub_rev _ _).trans_le (hC2.trans ?_)
    have hm : (0 : ℝ) ≤ 2 * ((L : ℝ) ^ (K - (i + 1)) *
        Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * s :=
      mul_nonneg (mul_nonneg zero_le_two (mul_nonneg (by positivity) (Real.exp_pos _).le)) hs
    calc ((axialWord o n).length : ℝ) * (2 * ((L : ℝ) ^ (K - (i + 1)) *
          Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * s)
        ≤ ((Fintype.card ι * L : ℕ) : ℝ) * (2 * ((L : ℝ) ^ (K - (i + 1)) *
          Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1)))) * s) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) hm
      _ = Fintype.card ι * L *
          (2 * Real.exp (2 * Fintype.card ι * C₁' * α₀ / (L * ((L : ℝ) ^ 2 - 1))) * s) *
            (L : ℝ) ^ (K - (i + 1)) := by
          push_cast
          ring
      _ ≤ p * (L : ℝ) ^ (K - (i + 1)) := mul_le_mul_of_nonneg_right hp (by positivity)

end LatticeGauge

/-- info:
'LatticeGauge.exists_cone_loops_lt_of_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_cone_loops_lt_of_ball

/-- info:
'LatticeGauge.exists_norm_towerGaugeAverage_sub_unitaryConj_le_of_cone_of_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_towerGaugeAverage_sub_unitaryConj_le_of_cone_of_ball

/-- info:
'LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_cone_of_ball' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerNormalizerQuotient_eq_exp_and_norm_sub_le_of_cone_of_ball
