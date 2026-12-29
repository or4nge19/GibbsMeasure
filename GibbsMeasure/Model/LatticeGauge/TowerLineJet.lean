/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerSpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerLocal
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.GaugeAverageLocality
public import GibbsMeasure.Mathlib.Analysis.Complex.RealJet

/-!
# The jets of the linearised averages along a generator, uniformly

At the backgrounds `V_s = exp (i s B t₀)` along a generator `t₀` (`lineField t₀ (s • B)`, `B` a
real field), the linearised average of level `i` (`towerAverageDeriv`, `Q_i(V_s)`) is real analytic
in `s`, and its jets at `s = 0` obey Cauchy's estimates **uniformly in the volume and the depth**
when `B t₀` is small in the curl-aware norm at the spacing `η` of the finest torus:

  `‖∂_s^j Q_i(V_s) Y (c)|_{s=0}‖ ≤ j! C σ_i υ (β / r)^j`,

`σ_i = L^{K-i} η`, `‖B t₀‖_η ≤ β`, `‖Y‖_η ≤ υ` (links at most `η β`, curls at most `η² β`), with
`r > 0` and `C` depending on `d`, `L`, `A` only (`exists_norm_iteratedDeriv_towerAverageDeriv_le`).
At the constant curvature background this is the obligation (M3) **in the local frames**: there
`B` is the frame field of a coarse link, the background after the gauge transformation that makes
it small on the read cone of the link (the global gauge carries the seam angles `~ Θ M` and is not
uniform).

**Proof (double Cauchy, no BCH or `dexp`).** In logarithmic coordinates the twisted background is
`exp (i Y) V_s = exp (i Z(s, Y))`, `Z(z, W) = mulChart (z b) W` (Bałaban's chart, `b = B t₀`), and
the averaged fields of every level are `exp (i levelLogC Z j)` (`exists_levelField_unitaryField`).
So `levelCoord V_s i Y c = Ψ(s, Y)`, with

  `Ψ(z, W) = mulChart (-L_i Z(z, 0)) (L_i Z(z, W)) c`,  `L_i = levelLogC · i`,

holomorphic in `(z, W)` on a polydisc and bounded there by `C σ_i` (`exists_levelLogC_curlBall`:
every level of `levelLogC` on the curl-aware ball, analytic, with links at most `σ_j ε`). Then
`Q_i(V_s) Y (c) = ∂_w Ψ(s, w Y)|_{w=0}`, and the double Cauchy estimate
(`norm_iteratedDeriv_le_of_eq_deriv_complex`) gives the jets.

## Main results

* `exists_neg_I_smul_localLog_eq_argSelfAdjoint`, `exists_unitaryField_mulChart_eq`: Bałaban's
  chart of small self-adjoint fields is Hermitian, with unitary field `exp (i Y) exp (i Z₀)`.
* `exists_levelLogC_curlBall`: every level of the log tower on the curl-aware ball, uniformly
  (from `exists_levelLogC_le_of_near` at a smaller spacing, `exists_ball_coarseLogC` and
  `exists_levelField_unitaryField`).
* `exists_norm_iteratedDeriv_towerAverageDeriv_le`: **the jets along a generator** ((M3) in a
  frame), uniformly in `N`, `K`, `i`, `c`.

* `levelFieldN_apply_congr`, `towerAverageDeriv_apply_congr`: **locality along the tower**: for
  sets of links of every level closed under reading (`blockAverageReadLinks`), the averaged fields
  and the linearised averages on `S i` read only `S K`.
* `coe_levelCoord_gaugeTransform`, `coe_towerAverageDeriv_gaugeTransform`: **gauge covariance
  along the tower**, `Q_i(u · W) Y (c) = Ad(ū^i(x)) Q_i(W) (Ad(u⁻¹) Y) (c)`.

With these, (M3) at the constant curvature background `U_s` reduces to the jets theorem in the
frame of each coarse link: a gauge `u_s = exp (i s g t₀)` and a real field `B'`, small in the
curl-aware norm on the whole torus, with `u_s · U_s = exp (i s B' t₀)` on the read cone. The
construction of that frame is not in this file.
-/

@[expose] public section

open Complex Metric Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### Bałaban's chart at unitary points -/

section Chart

variable (A) in
/-- **The chart of two small unitaries is their argument**: there is `ρ > 0`, depending on `A`
only, such that for self-adjoint `a`, `b` of norm at most `ρ`, `exp (i a) exp (i b)` is within `2`
of `1` and `-i log (exp (i a) exp (i b)) = arg (exp (i a) exp (i b))`. -/
theorem exists_neg_I_smul_localLog_eq_argSelfAdjoint : ∃ ρ > 0, ∀ a b : selfAdjoint A,
    ‖(a : A)‖ ≤ ρ → ‖(b : A)‖ ≤ ρ →
    ‖((selfAdjoint.expUnitary a * selfAdjoint.expUnitary b : unitary A) : A) - 1‖ < 2 ∧
    -(I • NormedSpace.localLog ℂ A
      (NormedSpace.exp (I • (a : A)) * NormedSpace.exp (I • (b : A)))) =
      (Unitary.argSelfAdjoint (selfAdjoint.expUnitary a * selfAdjoint.expUnitary b) : A) := by
  obtain ⟨ρu, hρu, hu⟩ :=
    Metric.eventually_nhds_iff.1 (NormedSpace.eventually_localLog_coe_unitary A)
  set τ : ℝ := min ρu 2 with hτ
  have hτ0 : 0 < τ := lt_min hρu two_pos
  have hlog : 0 < Real.log (1 + τ / 2) := Real.log_pos (by linarith)
  refine ⟨Real.log (1 + τ / 2) / 2, by positivity, fun a b ha hb ↦ ?_⟩
  have hI (x : A) : ‖I • x‖ = ‖x‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  have he (x : A) : ‖NormedSpace.exp (I • x) - 1‖ ≤ Real.exp ‖x‖ - 1 := by
    simpa only [hI] using NormedSpace.norm_exp_sub_one_le (I • x)
  have hab : ‖NormedSpace.exp (I • (a : A)) * NormedSpace.exp (I • (b : A)) - 1‖ < τ := by
    refine (NormedSpace.norm_mul_sub_one_le _ _).trans_lt ?_
    have h1 := he a
    have h2 := he b
    have h3 : Real.exp ‖(a : A)‖ * Real.exp ‖(b : A)‖ ≤ 1 + τ / 2 := by
      rw [← Real.exp_add]
      calc Real.exp (‖(a : A)‖ + ‖(b : A)‖) ≤ Real.exp (Real.log (1 + τ / 2)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = 1 + τ / 2 := Real.exp_log (by linarith)
    have h4 : (1 + ‖NormedSpace.exp (I • (a : A)) - 1‖) *
        (1 + ‖NormedSpace.exp (I • (b : A)) - 1‖) ≤ Real.exp ‖(a : A)‖ * Real.exp ‖(b : A)‖ :=
      mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
    linarith
  have hcoe : ((selfAdjoint.expUnitary a * selfAdjoint.expUnitary b : unitary A) : A) =
      NormedSpace.exp (I • (a : A)) * NormedSpace.exp (I • (b : A)) := by
    simp only [Submonoid.coe_mul, selfAdjoint.expUnitary_coe]
  refine ⟨by rw [hcoe]; exact hab.trans_le (min_le_right _ _), ?_⟩
  rw [hu (by rw [dist_eq_norm]; exact hab.trans_le (min_le_left _ _)) _ hcoe, smul_smul, I_mul_I,
    neg_smul, one_smul, neg_neg]

variable (A) in
/-- **Bałaban's chart at unitary points**: there is `ρ > 0`, depending on `A` only, such that for
self-adjoint fields `Z₀`, `Y` with values of norm at most `ρ`, the chart `mulChart Z₀ Y` is
Hermitian and its unitary field is `exp (i Y) exp (i Z₀)`, link by link. -/
theorem exists_unitaryField_mulChart_eq : ∃ ρ > 0, ∀ {X : Type*} (Z₀ Y : X → selfAdjoint A),
    (∀ l, ‖(Z₀ l : A)‖ ≤ ρ) → (∀ l, ‖(Y l : A)‖ ≤ ρ) →
    ∃ h : fieldStar (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A))) =
        mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)),
      unitaryField _ h = fun l ↦ selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (Z₀ l) := by
  obtain ⟨ρ, hρ, harg⟩ := exists_neg_I_smul_localLog_eq_argSelfAdjoint A
  refine ⟨ρ, hρ, fun {X} Z₀ Y hZ hY ↦ ?_⟩
  have e (l : X) : mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) l =
      (Unitary.argSelfAdjoint (selfAdjoint.expUnitary (Y l) * selfAdjoint.expUnitary (Z₀ l)) :
        A) :=
    (harg (Y l) (Z₀ l) (hY l) (hZ l)).2
  have hs : fieldStar (mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A))) =
      mulChart (fun l ↦ (Z₀ l : A)) (fun l ↦ (Y l : A)) := by
    funext l
    rw [fieldStar_apply, e l]
    exact (Unitary.argSelfAdjoint _).2
  refine ⟨hs, funext fun l ↦ ?_⟩
  rw [← expUnitary_argSelfAdjoint (harg (Y l) (Z₀ l) (hY l) (hZ l)).1]
  exact congrArg selfAdjoint.expUnitary (Subtype.ext (e l))

end Chart

/-! ### Every level of the log tower on the curl-aware ball -/

section Levels

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **Every level of the log tower on the curl-aware ball, uniformly in the volume and the
depth**: for every `ε > 0` there is `r > 0`, depending on `d`, `L ≥ 2`, `A` and `ε` only, such that
on every tower with `L^K η ≤ 1`, for a field `Z` of the finest torus with links at most `η r` and
curls at most `η² r`, every level `j` of `levelLogC Z` has links at most `L^{K-j} η ε`, is analytic
in `Z`, and, for `Z` Hermitian, is Hermitian with
`levelField (exp (i Z)) j = exp (i levelLogC Z j)`. -/
theorem exists_levelLogC_curlBall (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A, (∀ l, ‖Z l‖ ≤ η * r) →
      (∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ η ^ 2 * r) →
      (∀ (j : Fin (K + 1)) l, ‖levelLogC A L N K Z j l‖ ≤ (L : ℝ) ^ (K - j : ℕ) * η * ε) ∧
      (∀ j : Fin (K + 1), AnalyticAt ℂ (fun W ↦ levelLogC A L N K W j) Z) ∧
      ∀ hZ : fieldStar Z = Z, ∀ j, ∃ hj : fieldStar (levelLogC A L N K Z j) =
        levelLogC A L N K Z j,
          levelField A L N K (unitaryField Z hZ) j = unitaryField (levelLogC A L N K Z j) hj := by
  obtain ⟨a₀, ha₀, -, b₀, hb₀, κa, hκa, -, κb, hκb, hnear⟩ :=
    exists_levelLogC_le_of_near (ι := ι) A L
  obtain ⟨a₁, ha₁, b₁, hb₁, κa₁, hκa₁, κb₁, hκb₁, hU⟩ :=
    exists_levelField_unitaryField (ι := ι) A L
  obtain ⟨Rb, hRb, hball⟩ := exists_ball_coarseLogC (ι := ι) (A := A) L
  obtain ⟨ε', hε'⟩ : ∃ ε' : ℝ, ε' = min ε (Rb / 2) := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε']; exact lt_min hε (by positivity)
  have hε'ε : ε' ≤ ε := by rw [hε']; exact min_le_left _ _
  have hε'R : ε' ≤ Rb / 2 := by rw [hε']; exact min_le_right _ _
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = κa + κa₁ := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := by rw [hκ]; exact add_nonneg hκa hκa₁
  have hκa' : κa ≤ κ := by rw [hκ]; exact le_add_of_nonneg_right hκa₁
  have hκa₁' : κa₁ ≤ κ := by rw [hκ]; exact le_add_of_nonneg_left hκa
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = min a₀ a₁ := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hα]; exact lt_min ha₀ ha₁
  have hαa₀ : α ≤ a₀ := by rw [hα]; exact min_le_left _ _
  have hαa₁ : α ≤ a₁ := by rw [hα]; exact min_le_right _ _
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (b₀ * Real.exp (-κb)) (b₁ * Real.exp (-κb₁)) := ⟨_, rfl⟩
  have hβ0 : 0 < β := by rw [hβ]; exact lt_min (by positivity) (by positivity)
  have hβb₀ : β ≤ b₀ * Real.exp (-κb) := by rw [hβ]; exact min_le_left _ _
  have hβb₁ : β ≤ b₁ * Real.exp (-κb₁) := by rw [hβ]; exact min_le_right _ _
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min α ε' := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; exact lt_min hα0 hε'0
  have hmα : m ≤ α := by rw [hm]; exact min_le_left _ _
  have hmε : m ≤ ε' := by rw [hm]; exact min_le_right _ _
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min 1 (m / (2 * κ + 2)) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτ]; exact lt_min one_pos (by positivity)
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact min_le_left _ _
  have hτκ : κ * τ ≤ m / 2 := by
    have h : τ ≤ m / (2 * κ + 2) := by rw [hτ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    linarith [show τ * (2 * κ + 2) = 2 * (κ * τ) + 2 * τ by ring]
  obtain ⟨r, hr⟩ : ∃ r : ℝ,
      r = min (min (τ * α / 2) (τ ^ 2 * β / 2)) (min (ε' / 2) (1 / 16)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hr]
    exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
  have hrα : r ≤ τ * α / 2 := by rw [hr]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hrβ : r ≤ τ ^ 2 * β / 2 := by rw [hr]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hrε : r ≤ ε' / 2 := by rw [hr]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr16 : r ≤ 1 / 16 := by rw [hr]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨r, hr0, fun N K _ η hη hN hσ Z hZl hZc ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hLK (j : ℕ) (hj : j ≤ K) : (L : ℝ) ^ j * η ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hj) hη.le) hσ
  have hη1 : η ≤ 1 := by simpa using hLK 0 (Nat.zero_le K)
  obtain ⟨η', hη'⟩ : ∃ η' : ℝ, η' = τ * η := ⟨_, rfl⟩
  have hη'0 : 0 < η' := by rw [hη']; positivity
  have hLη' (j : ℕ) : (L : ℝ) ^ j * η' = τ * ((L : ℝ) ^ j * η) := by rw [hη']; ring
  have hσ' : (L : ℝ) ^ K * η' ≤ 1 := by
    rw [hLη']
    calc τ * ((L : ℝ) ^ K * η) ≤ 1 * 1 := mul_le_mul hτ1 hσ (by positivity) zero_le_one
      _ = 1 := one_mul 1
  have hS (j : ℕ) (hj : j ≤ K) : towerSpacingSum L j η' ≤ τ := by
    refine (towerSpacingSum_le hL j hη'0.le).trans ?_
    rw [div_le_iff₀ (by linarith), hLη']
    exact mul_le_mul_of_nonneg_left ((hLK j hj).trans (by linarith)) hτ0.le
  have hS0 (j : ℕ) : 0 ≤ towerSpacingSum L j η' := towerSpacingSum_nonneg L j hη'0.le
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = r / τ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * r / τ ^ 2 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hZl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖Z l‖ ≤ η' * a := by
    have e : η' * a = η * r := by rw [hη', ha]; field_simp
    rw [e]
    exact hZl l
  have hp (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖((plaquetteHolonomy (Pi.single · 1) (expField Z) p : Aˣ) : A) - 1‖ ≤ η' ^ 2 * b := by
    have h := norm_plaquetteHolonomy_expField_sub_one_le_of_curlC (Pi.single · 1) Z hη.le hη1
      (by linarith) hZl p (hZc p)
    have e : η' ^ 2 * b = η ^ 2 * (2 * r) := by rw [hη', hb]; field_simp
    rw [e]
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg η))
    have h16 : 16 * r ^ 2 ≤ r := by
      calc 16 * r ^ 2 = (16 * r) * r := by ring
        _ ≤ 1 * r := mul_le_mul_of_nonneg_right (by linarith) hr0.le
        _ = r := one_mul r
    linarith
  -- the smallness conditions of Proposition 1 at the spacing `η'`
  have hcond (a₂ b₂ κa₂ κb₂ : ℝ) (hκa₂ : 0 ≤ κa₂) (hκb₂ : 0 ≤ κb₂) (hκaκ : κa₂ ≤ κ)
      (hαa : α ≤ a₂) (hβb : β ≤ b₂ * Real.exp (-κb₂)) :
      a + κa₂ * towerSpacingSum L K η' ≤ a₂ ∧
        b * Real.exp (κb₂ * towerSpacingSum L K η') ≤ b₂ := by
    have hSK := hS K le_rfl
    have hSK0 := hS0 K
    constructor
    · have h1 : a ≤ α / 2 := by
        rw [ha, div_le_iff₀ hτ0]
        linarith [show τ * α / 2 = α / 2 * τ by ring]
      have h2 : κa₂ * towerSpacingSum L K η' ≤ κ * τ := mul_le_mul hκaκ hSK hSK0 hκ0
      linarith
    · have h1 : b ≤ β := by
        rw [hb, div_le_iff₀ (by positivity)]
        linarith [show τ ^ 2 * β / 2 * 2 = β * τ ^ 2 by ring]
      have h2 : Real.exp (κb₂ * towerSpacingSum L K η') ≤ Real.exp κb₂ :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right hκb₂ (hSK.trans hτ1))
      have h3 : b₂ * Real.exp (-κb₂) * Real.exp κb₂ = b₂ := by
        rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc b * Real.exp (κb₂ * towerSpacingSum L K η') ≤ β * Real.exp κb₂ :=
            mul_le_mul h1 h2 (Real.exp_pos _).le hβ0.le
        _ ≤ b₂ * Real.exp (-κb₂) * Real.exp κb₂ :=
            mul_le_mul_of_nonneg_right hβb (Real.exp_pos _).le
        _ = b₂ := h3
  -- the links of every level
  obtain ⟨hca, hcb⟩ := hcond a₀ b₀ κa κb hκa hκb hκa' hαa₀ hβb₀
  have hlev := hnear N (fun _ ↦ Set.univ) hN K (fun _ _ _ _ _ _ ↦ Set.mem_univ _) Z η' a b
    hη'0.le hσ' ha0 hb0 hca hcb (fun l _ ↦ hZl' l) (fun p _ ↦ hp p)
  have hbnd (j : Fin (K + 1)) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      ‖levelLogC A L N K Z j l‖ ≤ (L : ℝ) ^ (K - j : ℕ) * η * ε' := by
    refine ((hlev j).1 l (Set.mem_univ _)).trans ?_
    have hSj := hS (K - j) (Nat.sub_le K j)
    have hSj0 := hS0 (K - j)
    have e : (L : ℝ) ^ (K - j : ℕ) * η' * (a + κa * towerSpacingSum L (K - j) η') =
        (L : ℝ) ^ (K - j : ℕ) * η * (r + τ * (κa * towerSpacingSum L (K - j) η')) := by
      rw [hη', ha]
      field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : κa * towerSpacingSum L (K - j) η' ≤ κ * τ := mul_le_mul hκa' hSj hSj0 hκ0
    have h2 : τ * (κa * towerSpacingSum L (K - j) η') ≤ κ * τ :=
      (mul_le_of_le_one_left (mul_nonneg hκa hSj0) hτ1).trans h1
    linarith
  -- analyticity, level by level
  have hlt (j : ℕ) (hj : j ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      ‖levelLogC A L N K Z ⟨j, by omega⟩ l‖ < Rb := by
    refine (hbnd ⟨j, by omega⟩ l).trans_lt ?_
    have h3 : (L : ℝ) ^ (K - j : ℕ) * η * ε' ≤ ε' :=
      mul_le_of_le_one_left hε'0.le (hLK (K - j) (Nat.sub_le K j))
    linarith
  have han (i : ℕ) (hi : i ≤ K) :
      AnalyticAt ℂ (fun W ↦ levelLogC A L N K W ⟨i, by omega⟩) Z := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have e : (fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          levelLogC A L N K W ⟨K, by omega⟩) = id :=
        funext fun W ↦ levelLogC_last K W
      rw [e]
      exact analyticAt_id
    | of_succ i hiK ih =>
      have e : (fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
          levelLogC A L N K W ⟨i, by omega⟩) = fun W ↦
            coarseLogC L (towerSize L N i) (levelLogC A L N K W ⟨i + 1, by omega⟩) :=
        funext fun W ↦ levelLogC_castSucc K W ⟨i, hiK⟩
      rw [e]
      have hV : ‖(levelLogC A L N K Z ⟨i + 1, by omega⟩ :
          LatticeLink (ι → ZMod (L * towerSize L N i)) ι → A)‖ < Rb :=
        (pi_norm_lt_iff hRb).2 (hlt (i + 1) hiK)
      have hc : AnalyticAt ℂ (coarseLogC (A := A) (ι := ι) L (towerSize L N i))
          (levelLogC A L N K Z ⟨i + 1, by omega⟩) :=
        analyticAt_pi_iff.2 fun c ↦ (hball (towerSize L N i) c).1 _ (mem_ball_zero_iff.2 hV)
      exact hc.comp ih
  obtain ⟨hua, hub⟩ := hcond a₁ b₁ κa₁ κb₁ hκa₁ hκb₁ hκa₁' hαa₁ hβb₁
  refine ⟨fun j l ↦ (hbnd j l).trans ?_, fun j ↦ ?_, fun hZ j ↦
    hU N hN K Z hZ η' a b hη'0.le hσ' ha0 hb0 hua hub hZl' hp j⟩
  · exact mul_le_mul_of_nonneg_left hε'ε (by positivity)
  · obtain ⟨i, hi⟩ := j
    exact han i (by omega)

end Levels

/-! ### The jets along a generator -/

section Jets

variable {L : ℕ} [NeZero L]

variable (A L) in
/-- **The log tower of Bałaban's chart on the curl-aware balls, uniformly**: for every `ε > 0`
there is `r > 0`, depending on `d`, `L ≥ 2`, `A` and `ε` only, such that on every tower with
`L^K η ≤ 1`, for a background `Z₀` and a field `W` with links at most `η r` and curls at most
`η² r`, every level `j` of `levelLogC (mulChart Z₀ W)` has links at most `L^{K-j} η ε` and is
analytic in `(Z₀, W)`, and for self-adjoint `Z₀`, `W` the averaged field of level `j` of
`exp (i W) exp (i Z₀)` is `exp (i levelLogC (mulChart Z₀ W) j)`. -/
theorem exists_levelLogC_mulChart_curlBall (hL : 2 ≤ L) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ Z₀ W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A,
      (∀ l, ‖Z₀ l‖ ≤ η * r) → (∀ p, ‖curlC (Pi.single · 1) Z₀ p‖ ≤ η ^ 2 * r) →
      (∀ l, ‖W l‖ ≤ η * r) → (∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r) →
      (∀ (j : Fin (K + 1)) l,
        ‖levelLogC A L N K (mulChart Z₀ W) j l‖ ≤ (L : ℝ) ^ (K - j : ℕ) * η * ε) ∧
      (∀ j : Fin (K + 1), AnalyticAt ℂ (fun q : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
          levelLogC A L N K (mulChart q.1 q.2) j) (Z₀, W)) ∧
      ∀ Z₀' W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A,
        (fun l ↦ (Z₀' l : A)) = Z₀ → (fun l ↦ (W' l : A)) = W → ∀ i (hi : i ≤ K),
        ∃ h : fieldStar (levelLogC A L N K (mulChart Z₀ W) ⟨i, by omega⟩) =
            levelLogC A L N K (mulChart Z₀ W) ⟨i, by omega⟩,
          levelFieldN A L N K
              (fun l ↦ selfAdjoint.expUnitary (W' l) * selfAdjoint.expUnitary (Z₀' l)) i =
            unitaryField _ h := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, han₁, hB⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨ρu, hρu, hU⟩ := exists_unitaryField_mulChart_eq A
  obtain ⟨rZ, hrZ, hLB⟩ := exists_levelLogC_curlBall (ι := ι) A L hL hε
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ,
      r₁ = min (min (rZ / 4) (1 / (4 * CB + 1))) (min ρB ρu) := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by
    rw [hr₁]; exact lt_min (lt_min (by positivity) (by positivity)) (lt_min hρB hρu)
  have hr₁Z : r₁ ≤ rZ / 4 := by rw [hr₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr₁B : r₁ ≤ ρB := by rw [hr₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr₁u : r₁ ≤ ρu := by rw [hr₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hCr : 4 * CB * r₁ ≤ 1 := by
    have h : r₁ ≤ 1 / (4 * CB + 1) := by
      rw [hr₁]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith [show r₁ * (4 * CB + 1) = 4 * CB * r₁ + r₁ by ring]
  refine ⟨r₁, hr₁0, fun N K _ η hη hN hσ Z₀ W hz1 hz2 hW1 hW2 ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hη2 : η ^ 2 ≤ η := pow_le_of_le_one hη.le hη1 two_ne_zero
  have hr₁η : η * r₁ ≤ min ρB ρu :=
    (mul_le_of_le_one_left hr₁0.le hη1).trans (le_min hr₁B hr₁u)
  have hzl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖Z₀ l‖ ≤ ρB :=
    (hz1 l).trans (hr₁η.trans (min_le_left _ _))
  have hWl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖W l‖ ≤ ρB :=
    (hW1 l).trans (hr₁η.trans (min_le_left _ _))
  have hCr2 : CB * r₁ ^ 2 ≤ r₁ / 4 := by
    calc CB * r₁ ^ 2 = 4 * CB * r₁ * r₁ / 4 := by ring
      _ ≤ 1 * r₁ / 4 := by gcongr
      _ = r₁ / 4 := by ring
  have hD (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      ‖mulChart Z₀ W l - W l - Z₀ l‖ ≤ η ^ 2 * (r₁ / 4) := by
    refine ((hB Z₀ W l (hzl l) (hWl l)).2.2.1).trans ?_
    calc CB * ‖W l‖ * ‖Z₀ l‖ ≤ CB * (η * r₁) * (η * r₁) := by
          gcongr
          · exact hW1 l
          · exact hz1 l
      _ = η ^ 2 * (CB * r₁ ^ 2) := by ring
      _ ≤ η ^ 2 * (r₁ / 4) := mul_le_mul_of_nonneg_left hCr2 (sq_nonneg η)
  have hl : ∀ l, ‖mulChart Z₀ W l‖ ≤ η * rZ := fun l ↦ by
    have e : ‖mulChart Z₀ W l‖ = ‖(mulChart Z₀ W l - W l - Z₀ l) + W l + Z₀ l‖ := by
      congr 1
      abel
    rw [e]
    have h1 := norm_add_le (mulChart Z₀ W l - W l - Z₀ l + W l) (Z₀ l)
    have h2 := norm_add_le (mulChart Z₀ W l - W l - Z₀ l) (W l)
    have h3 : η ^ 2 * (r₁ / 4) ≤ η * (r₁ / 4) := mul_le_mul_of_nonneg_right hη2 (by positivity)
    have h4 : η * (3 * r₁) ≤ η * rZ := mul_le_mul_of_nonneg_left (by linarith) hη.le
    have h5 := mul_pos hη hr₁0
    linarith [hD l, hW1 l, hz1 l]
  have hc : ∀ p, ‖curlC (Pi.single · 1) (mulChart Z₀ W) p‖ ≤ η ^ 2 * rZ := fun p ↦ by
    have e : curlC (Pi.single · 1) (mulChart Z₀ W) p = curlC (Pi.single · 1) W p +
        curlC (Pi.single · 1) Z₀ p +
        curlC (Pi.single · 1) (fun l ↦ mulChart Z₀ W l - W l - Z₀ l) p := by
      simp only [curlC_eq_sub]
      abel
    rw [e]
    set D := fun l ↦ mulChart Z₀ W l - W l - Z₀ l with hDdef
    have hDc : ‖curlC (Pi.single · 1) D p‖ ≤ 4 * (η ^ 2 * (r₁ / 4)) := by
      rw [curlC_eq_sub]
      have h₁ := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (D ⟨p.site, p.dir2⟩)
      have h₂ := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
        (D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
      have h₃ := norm_add_le (D ⟨p.site, p.dir1⟩) (D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      linarith [hD ⟨p.site, p.dir1⟩, hD ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        hD ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, hD ⟨p.site, p.dir2⟩]
    have h1 := norm_add_le (curlC (Pi.single · 1) W p + curlC (Pi.single · 1) Z₀ p)
      (curlC (Pi.single · 1) D p)
    have h2 := norm_add_le (curlC (Pi.single · 1) W p) (curlC (Pi.single · 1) Z₀ p)
    have h4 : η ^ 2 * (3 * r₁) ≤ η ^ 2 * rZ :=
      mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η)
    linarith [hW2 p, hz2 p]
  obtain ⟨hlev1, hlev2, hlev3⟩ := hLB N K η hη hN hσ (mulChart Z₀ W) hl hc
  have hjoint : AnalyticAt ℂ (fun q : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦ mulChart q.1 q.2) (Z₀, W) :=
    analyticAt_mulChart han₁ (p := (Z₀, W)) fun l ↦ (hB Z₀ W l (hzl l) (hWl l)).1
  refine ⟨hlev1, fun j ↦ (hlev2 j).comp_of_eq
    (f := fun q : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦ mulChart q.1 q.2) hjoint rfl,
    fun Z₀' W' hZ hW i hi ↦ ?_⟩
  subst hZ hW
  have hzu (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(Z₀' l : A)‖ ≤ ρu :=
    (hz1 l).trans (hr₁η.trans (min_le_right _ _))
  have hWu (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(W' l : A)‖ ≤ ρu :=
    (hW1 l).trans (hr₁η.trans (min_le_right _ _))
  obtain ⟨h₁, e₁⟩ := hU Z₀' W' hzu hWu
  obtain ⟨hj, ej⟩ := hlev3 h₁ ⟨i, by omega⟩
  refine ⟨hj, ?_⟩
  rw [← e₁, levelFieldN, dite_eq_left (show i < K + 1 by omega)]
  exact ej

variable (A L) in
/-- **The jets of the linearised averages along a generator, uniformly in the volume and the
depth** ((M3) in a frame): there are `r > 0` and `C`, depending on `d`, `L ≥ 2` and `A` only,
such that on every tower with `L^K η ≤ 1`, for a real field `B` with `‖B t₀‖_η ≤ β` (links at most
`η β`, curls at most `η² β`) and a fluctuation `Y` with `‖Y‖_η ≤ υ`, the linearised averages
`Q_i(V_s) Y` at `V_s = exp (i s B t₀)` (`lineField t₀ (s • B)`) satisfy, on every coarse link `c`
of every level `i ≤ K` and for every `j`,

  `‖∂_s^j (Q_i(V_s) Y)(c)|_{s=0}‖ ≤ j! C σ_i υ (β / r)^j`,  `σ_i = L^{K-i} η`. -/
theorem exists_norm_iteratedDeriv_towerAverageDeriv_le (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (t₀ : selfAdjoint A) (B : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
        (Y : FineField ι A L N K) (β υ : ℝ), 0 < β → 0 < υ →
      (∀ l, ‖((B l • t₀ : selfAdjoint A) : A)‖ ≤ η * β) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ ((B l • t₀ : selfAdjoint A) : A)) p‖ ≤
        η ^ 2 * β) →
      (∀ l, ‖(Y l : A)‖ ≤ η * υ) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * υ) →
      ∀ {i : ℕ}, i ≤ K → ∀ (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) (j : ℕ),
        ‖iteratedDeriv j (fun s : ℝ ↦ towerAverageDeriv (lineField t₀ (s • B)) i Y c) 0‖ ≤
          j.factorial * C * ((L : ℝ) ^ (K - i) * η) * υ * (β / r) ^ j := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, han₁, hB⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨ρa, hρa, harg⟩ := exists_neg_I_smul_localLog_eq_argSelfAdjoint A
  obtain ⟨ρu, hρu, hU⟩ := exists_unitaryField_mulChart_eq A
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min ρB ρa := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; exact lt_min hρB hρa
  have hεB : ε ≤ ρB := by rw [hε]; exact min_le_left _ _
  have hεa : ε ≤ ρa := by rw [hε]; exact min_le_right _ _
  obtain ⟨rZ, hrZ, hLB⟩ := exists_levelLogC_curlBall (ι := ι) A L hL hε0
  obtain ⟨r₁, hr₁⟩ : ∃ r₁ : ℝ,
      r₁ = min (min (rZ / 4) (1 / (4 * CB + 1))) (min ρB ρu) := ⟨_, rfl⟩
  have hr₁0 : 0 < r₁ := by
    rw [hr₁]; exact lt_min (lt_min (by positivity) (by positivity)) (lt_min hρB hρu)
  have hr₁Z : r₁ ≤ rZ / 4 := by rw [hr₁]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hr₁B : r₁ ≤ ρB := by rw [hr₁]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr₁u : r₁ ≤ ρu := by rw [hr₁]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hCr : 4 * CB * r₁ ≤ 1 := by
    have h : r₁ ≤ 1 / (4 * CB + 1) := by
      rw [hr₁]; exact (min_le_left _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    linarith [show r₁ * (4 * CB + 1) = 4 * CB * r₁ + r₁ by ring]
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = 2 * ε + CB * ε ^ 2 := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  refine ⟨r₁, hr₁0, M₀ / r₁, by positivity, fun N K _ η hη hN hσ t₀ B Y β υ hβ hυ hBl hBc hYl hYc
    i hi c j ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hη2 : η ^ 2 ≤ η := pow_le_of_le_one hη.le hη1 two_ne_zero
  have hi1 : i < K + 1 := Nat.lt_succ_of_le hi
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = (L : ℝ) ^ (K - i) * η := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; positivity
  have hσ1 : σ ≤ 1 := by
    rw [hσdef]
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K i)) hη.le) hσ
  have hσε : σ * ε ≤ ρB := (mul_le_of_le_one_left hε0.le hσ1).trans hεB
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r₁ / β := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = r₁ / υ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set b : LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
    fun l ↦ ((B l • t₀ : selfAdjoint A) : A) with hb
  set y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A := fun l ↦ (Y l : A) with hy
  -- the input balls
  have hball {x : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {t ρ' : ℝ} (hρ't : ρ' * t = r₁)
      (hx1 : ∀ l, ‖x l‖ ≤ η * t) (hx2 : ∀ p, ‖curlC (Pi.single · 1) x p‖ ≤ η ^ 2 * t)
      (z : ℂ) (hz : ‖z‖ ≤ ρ') : (∀ l, ‖(z • x) l‖ ≤ η * r₁) ∧
        ∀ p, ‖curlC (Pi.single · 1) (z • x) p‖ ≤ η ^ 2 * r₁ := by
    have hρ'0 : 0 ≤ ρ' := (norm_nonneg z).trans hz
    refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · rw [Pi.smul_apply, norm_smul]
      calc ‖z‖ * ‖x l‖ ≤ ρ' * (η * t) := mul_le_mul hz (hx1 l) (norm_nonneg _) hρ'0
        _ = η * r₁ := by rw [← hρ't]; ring
    · rw [← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply, norm_smul]
      calc ‖z‖ * ‖curlC (Pi.single · 1) x p‖ ≤ ρ' * (η ^ 2 * t) :=
            mul_le_mul hz (hx2 p) (norm_nonneg _) hρ'0
        _ = η ^ 2 * r₁ := by rw [← hρ't]; ring
  have hcurl4 {h : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {t : ℝ} (ht0 : 0 ≤ t)
      (ht : ∀ l, ‖h l‖ ≤ t) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) h p‖ ≤ 4 * t := by
    rw [curlC_eq_sub]
    have h₁ := norm_sub_le (h ⟨p.site, p.dir1⟩ + h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
      h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (h ⟨p.site, p.dir2⟩)
    have h₂ := norm_sub_le (h ⟨p.site, p.dir1⟩ + h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      (h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
    have h₃ := norm_add_le (h ⟨p.site, p.dir1⟩) (h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
    linarith [ht ⟨p.site, p.dir1⟩, ht ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
      ht ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, ht ⟨p.site, p.dir2⟩]
  have hzb := hball (show ρ * β = r₁ by rw [hρ]; field_simp) hBl hBc
  have hwy := hball (show δ * υ = r₁ by rw [hδ]; field_simp) hYl hYc
  have h0b : (∀ l, ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l‖ ≤ η * r₁) ∧
      ∀ p, ‖curlC (Pi.single · 1) (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) p‖ ≤
        η ^ 2 * r₁ := by
    refine ⟨fun l ↦ by simp only [Pi.zero_apply, norm_zero]; positivity, fun p ↦ ?_⟩
    simp only [curlC_eq_sub, Pi.zero_apply, add_zero, sub_zero, norm_zero]
    positivity
  -- the chart on the curl-aware balls
  have hZc (z : ℂ) (hz : ‖z‖ ≤ ρ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :
      (∀ l, ‖mulChart (z • b) W l‖ ≤ η * rZ) ∧
      (∀ p, ‖curlC (Pi.single · 1) (mulChart (z • b) W) p‖ ≤ η ^ 2 * rZ) ∧
      AnalyticAt ℂ (fun q : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
        (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦ mulChart q.1 q.2) (z • b, W) := by
    obtain ⟨hz1, hz2⟩ := hzb z hz
    have hr₁η : η * r₁ ≤ ρB := (mul_le_of_le_one_left hr₁0.le hη1).trans hr₁B
    have hzl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(z • b) l‖ ≤ ρB :=
      (hz1 l).trans hr₁η
    have hWl (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖W l‖ ≤ ρB := (hW1 l).trans hr₁η
    have hCr2 : CB * r₁ ^ 2 ≤ r₁ / 4 := by
      calc CB * r₁ ^ 2 = 4 * CB * r₁ * r₁ / 4 := by ring
        _ ≤ 1 * r₁ / 4 := by gcongr
        _ = r₁ / 4 := by ring
    have hD (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
        ‖mulChart (z • b) W l - W l - (z • b) l‖ ≤ η ^ 2 * (r₁ / 4) := by
      refine ((hB (z • b) W l (hzl l) (hWl l)).2.2.1).trans ?_
      calc CB * ‖W l‖ * ‖(z • b) l‖ ≤ CB * (η * r₁) * (η * r₁) := by
            gcongr
            · exact hW1 l
            · exact hz1 l
        _ = η ^ 2 * (CB * r₁ ^ 2) := by ring
        _ ≤ η ^ 2 * (r₁ / 4) := mul_le_mul_of_nonneg_left hCr2 (sq_nonneg η)
    refine ⟨fun l ↦ ?_, fun p ↦ ?_, ?_⟩
    · have e : ‖mulChart (z • b) W l‖ =
          ‖(mulChart (z • b) W l - W l - (z • b) l) + W l + (z • b) l‖ := by
        congr 1
        abel
      rw [e]
      have h1 := norm_add_le (mulChart (z • b) W l - W l - (z • b) l + W l) ((z • b) l)
      have h2 := norm_add_le (mulChart (z • b) W l - W l - (z • b) l) (W l)
      have h3 : η ^ 2 * (r₁ / 4) ≤ η * (r₁ / 4) := mul_le_mul_of_nonneg_right hη2 (by positivity)
      have h4 : η * (3 * r₁) ≤ η * rZ := mul_le_mul_of_nonneg_left (by linarith) hη.le
      have h5 := mul_pos hη hr₁0
      linarith [hD l, hW1 l, hz1 l]
    · have e : curlC (Pi.single · 1) (mulChart (z • b) W) p = curlC (Pi.single · 1) W p +
          curlC (Pi.single · 1) (z • b) p +
          curlC (Pi.single · 1) (fun l ↦ mulChart (z • b) W l - W l - (z • b) l) p := by
        simp only [curlC_eq_sub]
        abel
      rw [e]
      have hDc := hcurl4 (by positivity) hD p
      have h1 := norm_add_le (curlC (Pi.single · 1) W p + curlC (Pi.single · 1) (z • b) p)
        (curlC (Pi.single · 1) (fun l ↦ mulChart (z • b) W l - W l - (z • b) l) p)
      have h2 := norm_add_le (curlC (Pi.single · 1) W p) (curlC (Pi.single · 1) (z • b) p)
      have h4 : η ^ 2 * (3 * r₁) ≤ η ^ 2 * rZ :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg η)
      linarith [hW2 p, hz2 p]
    · exact analyticAt_mulChart han₁ (p := (z • b, W)) fun l ↦ (hB (z • b) W l (hzl l) (hWl l)).1
  -- the levels at the chart
  have hlev (z : ℂ) (hz : ‖z‖ ≤ ρ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :=
    hLB N K η hη hN hσ (mulChart (z • b) W) (hZc z hz W hW1 hW2).1 (hZc z hz W hW1 hW2).2.1
  have hcoarse (z : ℂ) (hz : ‖z‖ ≤ ρ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁)
      (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      ‖levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩ c'‖ ≤ σ * ε := by
    rw [hσdef]
    exact (hlev z hz W hW1 hW2).1 ⟨i, hi1⟩ c'
  -- the two-variable function
  set Ψ : LatticeLink (ι → ZMod (towerSize L N i)) ι →
      ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) → A :=
    fun c' q ↦ mulChart (-levelLogC A L N K (mulChart (q.1 • b) 0) ⟨i, hi1⟩)
      (levelLogC A L N K (mulChart (q.1 • b) q.2) ⟨i, hi1⟩) c' with hΨ
  have hΨan (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) (z : ℂ) (hz : ‖z‖ ≤ ρ)
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :
      AnalyticAt ℂ (Ψ c') (z, W) := by
    have hm1 : AnalyticAt ℂ (fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
        mulChart (q.1 • b) q.2) (z, W) :=
      (hZc z hz W hW1 hW2).2.2.comp_of_eq
        (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦ (q.1 • b, q.2))
        ((analyticAt_fst.smul analyticAt_const).prod analyticAt_snd) rfl
    have hm0 : AnalyticAt ℂ (fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
        mulChart (q.1 • b) 0) (z, W) :=
      (hZc z hz 0 h0b.1 h0b.2).2.2.comp_of_eq
        (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
          (q.1 • b, (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)))
        ((analyticAt_fst.smul analyticAt_const).prod analyticAt_const) rfl
    have hl1 := ((hlev z hz W hW1 hW2).2.1 ⟨i, hi1⟩).comp_of_eq
      (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
        mulChart (q.1 • b) q.2) hm1 rfl
    have hl0 := ((hlev z hz 0 h0b.1 h0b.2).2.1 ⟨i, hi1⟩).comp_of_eq
      (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
        mulChart (q.1 • b) 0) hm0 rfl
    have hout : AnalyticAt ℂ (fun q : (LatticeLink (ι → ZMod (towerSize L N i)) ι → A) ×
        (LatticeLink (ι → ZMod (towerSize L N i)) ι → A) ↦ mulChart q.1 q.2)
        (-levelLogC A L N K (mulChart (z • b) 0) ⟨i, hi1⟩,
          levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩) := by
      refine analyticAt_mulChart han₁ fun l ↦ (hB _ _ l ?_ ?_).1
      · dsimp only
        rw [Pi.neg_apply, norm_neg]
        exact (hcoarse z hz 0 h0b.1 h0b.2 l).trans hσε
      · exact (hcoarse z hz W hW1 hW2 l).trans hσε
    exact ((ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦ A) c').analyticAt _).comp
        (hout.comp_of_eq
          (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
            (-levelLogC A L N K (mulChart (q.1 • b) 0) ⟨i, hi1⟩,
              levelLogC A L N K (mulChart (q.1 • b) q.2) ⟨i, hi1⟩))
          (hl0.neg.prod hl1) rfl)
  have tri (a b' c₀ : A) : ‖a‖ ≤ ‖a - b' - c₀‖ + ‖b'‖ + ‖c₀‖ := by
    calc ‖a‖ = ‖(a - b' - c₀) + b' + c₀‖ := by congr 1; abel
      _ ≤ ‖a - b' - c₀‖ + ‖b'‖ + ‖c₀‖ := norm_add₃_le
  have hΨb (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) (z : ℂ) (hz : ‖z‖ ≤ ρ)
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :
      ‖Ψ c' (z, W)‖ ≤ σ * M₀ := by
    have hV := hcoarse z hz 0 h0b.1 h0b.2 c'
    have hW := hcoarse z hz W hW1 hW2 c'
    have h := (hB (-levelLogC A L N K (mulChart (z • b) 0) ⟨i, hi1⟩)
      (levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩) c'
      (by rw [Pi.neg_apply, norm_neg]; exact hV.trans hσε) (hW.trans hσε)).2.2.1
    have h3 := tri (mulChart (-levelLogC A L N K (mulChart (z • b) 0) ⟨i, hi1⟩)
      (levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩) c')
      (levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩ c')
      ((-levelLogC A L N K (mulChart (z • b) 0) ⟨i, hi1⟩) c')
    rw [Pi.neg_apply, norm_neg] at h h3
    have hp : CB * ‖levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩ c'‖ *
        ‖levelLogC A L N K (mulChart (z • b) 0) ⟨i, hi1⟩ c'‖ ≤ σ * (CB * ε ^ 2) := by
      calc _ ≤ CB * (σ * ε) * (σ * ε) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hW hCB) hV (norm_nonneg _)
              (mul_nonneg hCB (by positivity))
        _ = σ * (CB * ε ^ 2) * σ := by ring
        _ ≤ σ * (CB * ε ^ 2) * 1 :=
            mul_le_mul_of_nonneg_left hσ1 (mul_nonneg hσ0.le (mul_nonneg hCB (sq_nonneg ε)))
        _ = σ * (CB * ε ^ 2) := mul_one _
    change ‖mulChart (-levelLogC A L N K (mulChart (z • b) 0) ⟨i, hi1⟩)
      (levelLogC A L N K (mulChart (z • b) W) ⟨i, hi1⟩) c'‖ ≤ σ * M₀
    rw [hM₀]
    linarith
  -- small fluctuations lie in the ball
  have hsmall (Y'' : FineField ι A L N K) (h : ∀ l, ‖(Y'' l : A)‖ ≤ η ^ 2 * r₁ / 4) :
      (∀ l, ‖(Y'' l : A)‖ ≤ η * r₁) ∧
        ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * r₁ := by
    have h' : η ^ 2 * r₁ / 4 ≤ η * r₁ := by
      have := mul_le_mul_of_nonneg_right hη2 hr₁0.le
      have := mul_pos hη hr₁0
      linarith
    exact ⟨fun l ↦ (h l).trans h', fun p ↦
      (hcurl4 (by positivity) h p).trans (le_of_eq (by ring))⟩
  have h0s := hsmall 0 fun l ↦ by simpa using (by positivity : (0 : ℝ) ≤ η ^ 2 * r₁ / 4)
  have hzero : (fun l ↦ ((0 : FineField ι A L N K) l : A)) = 0 := by
    funext l
    simp
  -- the real points: the chart computes the right-trivialised averaged fields
  have hreal (s : ℝ) (hs : |s| ≤ ρ) (Y' : FineField ι A L N K)
      (hY1 : ∀ l, ‖(Y' l : A)‖ ≤ η * r₁)
      (hY2 : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * r₁)
      (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
      (levelCoord (lineField t₀ (s • B)) i Y' c' : A) = Ψ c' ((s : ℂ), fun l ↦ (Y' l : A)) := by
    have hsz : ‖(s : ℂ)‖ ≤ ρ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    set Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A :=
      fun l ↦ (s * B l) • t₀ with hZ₀
    have hZ₀b : (fun l ↦ (Z₀ l : A)) = (s : ℂ) • b := by
      funext l
      simp only [hZ₀, hb, Pi.smul_apply, selfAdjoint.val_smul, Complex.coe_smul, smul_smul]
    have hr₁η : η * r₁ ≤ ρu := (mul_le_of_le_one_left hr₁0.le hη1).trans hr₁u
    have hZ₀l (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖(Z₀ l : A)‖ ≤ ρu := by
      have h := (hzb (s : ℂ) hsz).1 l
      rw [← hZ₀b] at h
      exact h.trans hr₁η
    have hV (Y'' : FineField ι A L N K) : twistField (lineField t₀ (s • B)) Y'' =
        fun l ↦ selfAdjoint.expUnitary (Y'' l) * selfAdjoint.expUnitary (Z₀ l) := by
      funext l
      simp only [twistField, lineField, hZ₀, Pi.smul_apply, smul_eq_mul]
    obtain ⟨h₁, e₁⟩ := hU Z₀ Y' hZ₀l fun l ↦ (hY1 l).trans hr₁η
    obtain ⟨h₀, e₀⟩ := hU Z₀ (0 : FineField ι A L N K) hZ₀l fun l ↦ (h0s.1 l).trans hr₁η
    have hlev1 := (hlev (s : ℂ) hsz (fun l ↦ (Y' l : A)) hY1 hY2).2.2
    have hlev0 := (hlev (s : ℂ) hsz (fun l ↦ ((0 : FineField ι A L N K) l : A)) h0s.1 h0s.2).2.2
    have hc1 := hcoarse (s : ℂ) hsz (fun l ↦ (Y' l : A)) hY1 hY2 c'
    have hc0 := hcoarse (s : ℂ) hsz (fun l ↦ ((0 : FineField ι A L N K) l : A)) h0s.1 h0s.2 c'
    rw [← hZ₀b] at hlev1 hlev0 hc1 hc0
    obtain ⟨hW, eW⟩ := hlev1 h₁ ⟨i, hi1⟩
    obtain ⟨hW0, eW0⟩ := hlev0 h₀ ⟨i, hi1⟩
    have hT1 : levelFieldN A L N K (twistField (lineField t₀ (s • B)) Y') i =
        unitaryField _ hW := by
      rw [hV Y', ← e₁, levelFieldN, dite_eq_left hi1]
      exact eW
    have hT0 : levelFieldN A L N K (lineField t₀ (s • B)) i = unitaryField _ hW0 := by
      rw [← twistField_zero (lineField t₀ (s • B)), hV 0, ← e₀, levelFieldN, dite_eq_left hi1]
      exact eW0
    have hσa : σ * ε ≤ ρa := (mul_le_of_le_one_left hε0.le hσ1).trans hεa
    have key := (harg ⟨_, congrFun hW c'⟩ (-⟨_, congrFun hW0 c'⟩) (hc1.trans hσa)
      (by rw [NegMemClass.coe_neg, norm_neg]; exact hc0.trans hσa)).2
    change (Unitary.argSelfAdjoint
      (levelFieldN A L N K (twistField (lineField t₀ (s • B)) Y') i c' *
        (levelFieldN A L N K (lineField t₀ (s • B)) i c')⁻¹) : A) = _
    rw [hT1, hT0, show (unitaryField _ hW0 c')⁻¹ = selfAdjoint.expUnitary (-⟨_, congrFun hW0 c'⟩)
      from expUnitary_inv _]
    change (Unitary.argSelfAdjoint (selfAdjoint.expUnitary ⟨_, congrFun hW c'⟩ *
      selfAdjoint.expUnitary (-⟨_, congrFun hW0 c'⟩)) : A) = _
    rw [← key]
    change _ = mulChart (-levelLogC A L N K (mulChart ((s : ℂ) • b) 0) ⟨i, hi1⟩)
      (levelLogC A L N K (mulChart ((s : ℂ) • b) fun l ↦ (Y' l : A)) ⟨i, hi1⟩) c'
    rw [← hZ₀b, ← hzero]
    simp only [mulChart, Pi.neg_apply, NegMemClass.coe_neg]
  -- a neighbourhood of `0` lies in the ball
  have hnhds : ∀ᶠ Y' in 𝓝 (0 : FineField ι A L N K), (∀ l, ‖(Y' l : A)‖ ≤ η * r₁) ∧
      ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * r₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K)
      (show (0 : ℝ) < η ^ 2 * r₁ / 4 by positivity)] with Y' hY'
    rw [mem_ball_zero_iff] at hY'
    exact hsmall Y' fun l ↦ (norm_le_pi_norm Y' l).trans hY'.le
  -- the polydisc
  have hΦ (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ δ) :
      AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Ψ c (q.1, q.2 • y)) (z, w) :=
    (hΨan c z hz (w • y) (hwy w hw).1 (hwy w hw).2).comp_of_eq
      (f := fun q : ℂ × ℂ ↦ (q.1, q.2 • y))
      (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)) rfl
  have hM (z w : ℂ) (hz : ‖z‖ = ρ) (hw : ‖w‖ = δ) : ‖Ψ c (z, w • y)‖ ≤ σ * M₀ :=
    hΨb c z hz.le (w • y) (hwy w hw.le).1 (hwy w hw.le).2
  -- the identification on the real points
  set ιA : selfAdjoint A →ₗᵢ[ℝ] A := (selfAdjoint.submodule ℝ A).subtypeₗᵢ with hιA
  set W₀ : FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
    fun Y' l ↦ (Y' l : A) with hW₀
  have hW₀an : AnalyticAt ℝ W₀ 0 :=
    analyticAt_pi_iff.2 fun l ↦
      (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ selfAdjoint A) l)).analyticAt
        (0 : FineField ι A L N K) |>.congr (Eventually.of_forall fun _ ↦ rfl)
  have hW₀0 : W₀ 0 = 0 := by
    funext l
    simp [hW₀]
  have hsmul (t : ℝ) : W₀ (t • Y) = (t : ℂ) • y := by
    funext l
    simp only [hW₀, hy, Pi.smul_apply, selfAdjoint.val_smul, Complex.coe_smul]
  have hfg (s : ℝ) (hs : |s| < ρ) :
      ιA (towerAverageDeriv (lineField t₀ (s • B)) i Y c) =
        deriv (fun w : ℂ ↦ Ψ c ((s : ℂ), w • y)) 0 := by
    have hsz : ‖(s : ℂ)‖ ≤ ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs.le
    have hΨs (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
        AnalyticAt ℂ (fun W ↦ Ψ c' ((s : ℂ), W)) 0 :=
      (hΨan c' (s : ℂ) hsz 0 h0b.1 h0b.2).comp_of_eq
        (f := fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ((s : ℂ), W))
        (analyticAt_const.prod analyticAt_id) rfl
    have hev (c' : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
        (fun Y' ↦ (levelCoord (lineField t₀ (s • B)) i Y' c' : A)) =ᶠ[𝓝 0]
          fun Y' ↦ Ψ c' ((s : ℂ), W₀ Y') := by
      filter_upwards [hnhds] with Y' hY'
      exact hreal s hs.le Y' hY'.1 hY'.2 c'
    have hGd : DifferentiableAt ℝ (levelCoord (lineField t₀ (s • B)) i) 0 := by
      refine AnalyticAt.differentiableAt
        (analyticAt_pi_iff.2 fun c' ↦ AnalyticAt.of_coe_selfAdjoint
          (f := fun Y' : FineField ι A L N K ↦ levelCoord (lineField t₀ (s • B)) i Y' c') ?_)
      have h1 : AnalyticAt ℂ (fun W ↦ Ψ c' ((s : ℂ), W)) (W₀ 0) := by
        rw [hW₀0]
        exact hΨs c'
      exact ((h1.restrictScalars (𝕜 := ℝ)).comp hW₀an).congr (hev c').symm
    -- the derivative along the line `t Y`
    have hτ : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have hG0 : HasFDerivAt (levelCoord (lineField t₀ (s • B)) i)
        (towerAverageDeriv (lineField t₀ (s • B)) i) ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hasFDerivAt_levelCoord hGd
    have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
      (E := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) (0 : ℝ) hG0 hτ
    have h₁' := (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
        (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N i)) ι ↦ selfAdjoint A) c)).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) hc
    have h₁ : HasDerivAt (fun t : ℝ ↦ (levelCoord (lineField t₀ (s • B)) i (t • Y) c : A))
        (ιA (towerAverageDeriv (lineField t₀ (s • B)) i Y c)) 0 := h₁'
    have hφ : HasDerivAt (fun w : ℂ ↦ Ψ c ((s : ℂ), w • y))
        (deriv (fun w : ℂ ↦ Ψ c ((s : ℂ), w • y)) 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      refine (AnalyticAt.differentiableAt ?_).hasDerivAt
      exact (hΦ (s : ℂ) 0 hsz (by simp [hδ0.le])).comp_of_eq
        (f := fun w : ℂ ↦ (((s : ℂ), w) : ℂ × ℂ)) (analyticAt_const.prod analyticAt_id) rfl
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h₂ := HasDerivAt.scomp (0 : ℝ) hφ hof
    rw [one_smul] at h₂
    have hev' : (fun t : ℝ ↦ (levelCoord (lineField t₀ (s • B)) i (t • Y) c : A)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ Ψ c ((s : ℂ), ((t : ℂ)) • y) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with t ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      have htz : ‖(t : ℂ)‖ ≤ δ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht.le
      obtain ⟨h1, h2⟩ := hwy (t : ℂ) htz
      have e : (fun l ↦ ((t • Y) l : A)) = (t : ℂ) • y := hsmul t
      rw [hreal s hs.le (t • Y)
        (fun l ↦ by rw [show ((t • Y) l : A) = ((t : ℂ) • y) l from congrFun e l]; exact h1 l)
        (by rw [e]; exact h2) c]
      exact congrArg (fun W ↦ Ψ c ((s : ℂ), W)) e
    exact h₁.unique (h₂.congr_of_eventuallyEq hev')
  -- the jets are analytic at `0`
  have hf : AnalyticAt ℝ (fun s : ℝ ↦ towerAverageDeriv (lineField t₀ (s • B)) i Y c) 0 := by
    have hg : AnalyticAt ℂ (fun z ↦ deriv (fun w : ℂ ↦ Ψ c (z, w • y)) 0) 0 :=
      analyticAt_deriv_snd_of_analyticAt (Φ := fun q : ℂ × ℂ ↦ Ψ c (q.1, q.2 • y))
        (hΦ 0 0 (by simp [hρ0.le]) (by simp [hδ0.le]))
    have hgR : AnalyticAt ℝ (fun s : ℝ ↦ deriv (fun w : ℂ ↦ Ψ c ((s : ℂ), w • y)) 0) 0 :=
      (hg.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
    refine AnalyticAt.of_coe_selfAdjoint (hgR.congr ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ0] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    exact (hfg s hs).symm
  -- the double Cauchy estimate
  have key := norm_iteratedDeriv_le_of_eq_deriv_complex ιA hf
    (Φ := fun q : ℂ × ℂ ↦ Ψ c (q.1, q.2 • y)) hρ0 hδ0 hΦ hM hfg j
  rw [← hσdef]
  refine key.trans (le_of_eq ?_)
  rw [hρ, hδ, div_pow, div_pow]
  field_simp

end Jets

/-! ### Locality and gauge covariance of the linearised averages along the tower -/

section Frames

variable {L N K : ℕ}

/-- The derivative of the coordinate of level `i` along a line, on one coarse link. -/
theorem hasDerivAt_levelCoord_smul [NeZero L] [NeZero N]
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ}
    (hW : DifferentiableAt ℝ (levelCoord W i) 0) (Y : FineField ι A L N K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    HasDerivAt (fun τ : ℝ ↦ ((levelCoord W i (τ • Y) c : selfAdjoint A) : A))
      ((towerAverageDeriv W i Y c : selfAdjoint A) : A) 0 := by
  have hs : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have hB : HasFDerivAt (levelCoord W i) (towerAverageDeriv W i) ((0 : ℝ) • Y) := by
    rw [zero_smul]
    exact hasFDerivAt_levelCoord hW
  have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
    (E := LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A) (0 : ℝ) hB hs
  exact (coordL A c).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc

/-- **The linearised averages read only their cones**: for sets `S j` closed under reading, two
backgrounds equal on `S K` and two fluctuations equal on `S K` have the same linearised average
of level `i` on `S i`, where both coordinates are differentiable. -/
theorem towerAverageDeriv_apply_congr [NeZero L] [NeZero N]
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    {W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hWW : ∀ l ∈ S K, W l = W' l) {Y Y' : FineField ι A L N K} (hYY : ∀ l ∈ S K, Y l = Y' l)
    {i : ℕ} (hi : i ≤ K) (hW : DifferentiableAt ℝ (levelCoord W i) 0)
    (hW' : DifferentiableAt ℝ (levelCoord W' i) 0) {c : LatticeLink (ι → ZMod (towerSize L N i)) ι}
    (hc : c ∈ S i) : towerAverageDeriv W i Y c = towerAverageDeriv W' i Y' c := by
  have e (τ : ℝ) : levelCoord W i (τ • Y) c = levelCoord W' i (τ • Y') c := by
    have h₁ : ∀ l ∈ S K, twistField W (τ • Y) l = twistField W' (τ • Y') l := fun l hl ↦ by
      simp only [twistField, Pi.smul_apply, hWW l hl, hYY l hl]
    change Unitary.argSelfAdjoint (levelFieldN A L N K (twistField W (τ • Y)) i c *
      (levelFieldN A L N K W i c)⁻¹) = _
    simp only [levelFieldN_apply_congr hS h₁ hi c hc,
      levelFieldN_apply_congr hS hWW hi c hc]
    rfl
  have h := (hasDerivAt_levelCoord_smul W hW Y c).unique
    ((hasDerivAt_levelCoord_smul W' hW' Y' c).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp only [e τ]))
  exact Subtype.ext h

/-- **The contour variables read only their cones**: for sets `S j` closed under reading that
contain, at the level `i + 1`, the links of the step of `x` from every level `K - m ≤ i < K`, two
fields of the finest level equal on `S K` have the same contour variable of depth `m` at `x`. -/
theorem averageFrame_apply_congr [NeZero L] [NeZero N] (o : List ι)
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    {U U' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (h : ∀ l ∈ S K, U l = U' l) {m : ℕ} (hm : m ≤ K) {x : ι → ZMod (towerSize L N K)}
    (hx : ∀ i, K - m ≤ i → i < K → ∀ l ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
      (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))),
      l ∈ S (i + 1)) :
    averageFrame A L N K o U m x = averageFrame A L N K o U' m x := by
  have hf := contourFrame_apply_congr (fun n ↦ {axialWord o n})
    (fun u : unitary A ↦ u) hS h hm (fun i hi hiK Γ hΓ l hl ↦ by
      have hΓ' : Γ = axialWord o
          (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)) :=
        Finset.mem_singleton.1 hΓ
      exact hx i hi hiK l (hΓ' ▸ hl))
  exact Subtype.ext (by simpa only [contourFrame_axialWord] using hf)

/-- The derivative of the contour coordinate of depth `m` along a line, at one site. -/
theorem hasDerivAt_contourCoord_smul [NeZero L] [NeZero N] (o : List ι)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {m : ℕ}
    (hW : DifferentiableAt ℝ (contourCoord o W m) 0) (Y : FineField ι A L N K)
    (x : ι → ZMod (towerSize L N K)) :
    HasDerivAt (fun τ : ℝ ↦ ((contourCoord o W m (τ • Y) x : selfAdjoint A) : A))
      ((contourSliceDeriv o W m Y x : selfAdjoint A) : A) 0 := by
  have hs : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have hB : HasFDerivAt (contourCoord o W m) (contourSliceDeriv o W m) ((0 : ℝ) • Y) := by
    rw [zero_smul]
    exact hW.hasFDerivAt
  have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
    (E := (ι → ZMod (towerSize L N K)) → selfAdjoint A) (0 : ℝ) hB hs
  exact (coordL A x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc

/-- **The linearised contour gauges read only their cones**: for sets `S j` closed under reading
that contain the links of the steps of `x` (as in `averageFrame_apply_congr`), two backgrounds and
two fluctuations equal on `S K` have the same linearised contour gauge of depth `m` at `x`, where
both contour coordinates are differentiable. -/
theorem contourSliceDeriv_apply_congr [NeZero L] [NeZero N] (o : List ι)
    {S : (j : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N j)) ι)}
    (hS : ∀ j < K, ∀ c ∈ S j, ∀ l ∈ blockAverageReadLinks L (towerSize L N j) c, l ∈ S (j + 1))
    {W W' : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hWW : ∀ l ∈ S K, W l = W' l) {Y Y' : FineField ι A L N K} (hYY : ∀ l ∈ S K, Y l = Y' l)
    {m : ℕ} (hm : m ≤ K) (hW : DifferentiableAt ℝ (contourCoord o W m) 0)
    (hW' : DifferentiableAt ℝ (contourCoord o W' m) 0) {x : ι → ZMod (towerSize L N K)}
    (hx : ∀ i, K - m ≤ i → i < K → ∀ l ∈ pathLinks (Pi.single · 1)
      (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
      (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))),
      l ∈ S (i + 1)) :
    contourSliceDeriv o W m Y x = contourSliceDeriv o W' m Y' x := by
  have e (τ : ℝ) : contourCoord o W m (τ • Y) x = contourCoord o W' m (τ • Y') x := by
    have h₁ : ∀ l ∈ S K, twistField W (τ • Y) l = twistField W' (τ • Y') l := fun l hl ↦ by
      simp only [twistField, Pi.smul_apply, hWW l hl, hYY l hl]
    simp only [contourCoord, averageFrame_apply_congr o hS h₁ hm hx,
      averageFrame_apply_congr o hS hWW hm hx]
  have h := (hasDerivAt_contourCoord_smul o W hW Y x).unique
    ((hasDerivAt_contourCoord_smul o W' hW' Y' x).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ by simp only [e τ]))
  exact Subtype.ext h

/-- **The coordinate of level `i` of a gauge transform**: `Ad(ū^i(x))` of that of `W` at
`Ad(u⁻¹) Y`, `ū^i` the restricted gauge transformation of level `i` and `x` the site of `c`. -/
theorem coe_levelCoord_gaugeTransform [NeZero L] [NeZero N]
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (Y : FineField ι A L N K)
    {i : ℕ} (hi : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (levelCoord (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) i Y
        c : A) =
      (levelGaugeN A L N K u i c.site : A) * (levelCoord W i (frameConjInv u Y) c : A) *
        star (levelGaugeN A L N K u i c.site : A) := by
  change (Unitary.argSelfAdjoint (levelFieldN A L N K
    (twistField (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) Y)
    i c * (levelFieldN A L N K
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) i c)⁻¹) : A) = _
  rw [twistField_gaugeTransform, levelFieldN_gaugeTransform _ _ hi,
    levelFieldN_gaugeTransform _ _ hi, gaugeTransform_apply, gaugeTransform_apply]
  have e₁ : levelGaugeN A L N K u i c.site *
      levelFieldN A L N K (twistField W (frameConjInv u Y)) i c *
        (levelGaugeN A L N K u i (c.target (Pi.single · 1)))⁻¹ *
        (levelGaugeN A L N K u i c.site * levelFieldN A L N K W i c *
          (levelGaugeN A L N K u i (c.target (Pi.single · 1)))⁻¹)⁻¹ =
      levelGaugeN A L N K u i c.site * (levelFieldN A L N K (twistField W (frameConjInv u Y)) i c *
        (levelFieldN A L N K W i c)⁻¹) * (levelGaugeN A L N K u i c.site)⁻¹ := by
    group
  rw [e₁, Unitary.coe_argSelfAdjoint_conj]
  rfl

/-- **Gauge covariance of the linearised averages along the tower**:
`Q_i(u · W) Y (c) = Ad(ū^i(x)) Q_i(W) (Ad(u⁻¹) Y) (c)`, where both coordinates are differentiable.
-/
theorem coe_towerAverageDeriv_gaugeTransform [NeZero L] [NeZero N]
    (u : (ι → ZMod (towerSize L N K)) → unitary A)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K)
    (hW : DifferentiableAt ℝ (levelCoord W i) 0)
    (hW' : DifferentiableAt ℝ (levelCoord
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W) i) 0)
    (Y : FineField ι A L N K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    (towerAverageDeriv (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W)
        i Y c : A) =
      (levelGaugeN A L N K u i c.site : A) * (towerAverageDeriv W i (frameConjInv u Y) c : A) *
        star (levelGaugeN A L N K u i c.site : A) := by
  have h₁ := hasDerivAt_levelCoord_smul _ hW' Y c
  have h₂ := ((hasDerivAt_levelCoord_smul W hW (frameConjInv u Y) c).const_mul
    (levelGaugeN A L N K u i c.site : A)).mul_const (star (levelGaugeN A L N K u i c.site : A))
  refine h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_))
  simp only
  rw [coe_levelCoord_gaugeTransform u W _ hi, map_smul]

/-- **Near `1`, the loops of an analytic family are near `1`**: for backgrounds `F s` analytic in
a real parameter with `F 0 = 1`, for `s` near `0` the loops of every level are within `r` of `1`.
-/
theorem eventually_towerLoopsNear [NeZero L] [NeZero N]
    {F : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hF : ∀ l, AnalyticAt ℝ (fun s ↦ (F s l : A)) 0) (h1 : F 0 = 1) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ s in 𝓝 (0 : ℝ), TowerLoopsNear A L N K r (F s) := by
  obtain ⟨r₁, hr₁, H₁⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  have h0 : TowerLoopsNear A L N K r (F 0) := by rw [h1]; exact towerLoopsNear_one hr
  have h0' : TowerLoopsNear A L N K r₁ (F 0) := by rw [h1]; exact towerLoopsNear_one hr₁
  have hall : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j ∈ Finset.range K,
      ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K (F s) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < r := by
    rw [Filter.eventually_all_finset]
    intro j hj
    rw [Filter.eventually_all]
    intro c
    rw [Filter.eventually_all_finset]
    intro t ht
    have hjK : j < K := Finset.mem_range.1 hj
    have han : AnalyticAt ℝ (fun s ↦ ((pathHolonomy (Pi.single · 1)
        (levelFieldN A L N K (F s) (j + 1)) (torusBlockCenter L (towerSize L N j) c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A)) 0 :=
      analyticAt_coe_pathHolonomy _
        (fun l ↦ analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H₁ hf h₀) hF h0' (by omega) l) _ _
    exact (han.continuousAt.sub continuousAt_const).norm.eventually
      (gt_mem_nhds (h0 j hjK c t ht))
  filter_upwards [hall] with s hs
  exact fun j hj c t ht ↦ hs j (Finset.mem_range.2 hj) c t ht

/-- **Near `1`, the coordinates of an analytic family are differentiable**: for backgrounds
`F s` analytic in a real parameter with `F 0 = 1`, for `s` near `0` the coordinate of every level
`i ≤ K` is differentiable at `0` (the loops of every level stay near `1`). -/
theorem eventually_differentiableAt_levelCoord [NeZero L] [NeZero N]
    {F : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hF : ∀ l, AnalyticAt ℝ (fun s ↦ (F s l : A)) 0) (h1 : F 0 = 1) {i : ℕ} (hi : i ≤ K) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (levelCoord (F s) i) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  filter_upwards [eventually_towerLoopsNear hF h1 hr] with s hs
  exact (analyticAt_levelCoord (F s) hr (fun hf h₀ ↦ H hf h₀) hs hi).differentiableAt

/-- **Near `1`, the contour coordinates of an analytic family are differentiable**: for
backgrounds `F s` analytic in a real parameter with `F 0 = 1`, for `s` near `0` the contour
coordinate of every depth `m ≤ K` is differentiable at `0`. -/
theorem eventually_differentiableAt_contourCoord [NeZero L] [NeZero N] (o : List ι)
    {F : ℝ → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hF : ∀ l, AnalyticAt ℝ (fun s ↦ (F s l : A)) 0) (h1 : F 0 = 1) {m : ℕ} (hm : m ≤ K) :
    ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ (contourCoord o (F s) m) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  filter_upwards [eventually_towerLoopsNear hF h1 hr] with s hs
  exact (analyticAt_contourCoord o (F s) hr (fun hf h₀ ↦ H hf h₀) hs hm).differentiableAt

end Frames

end LatticeGauge
