/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerLineJet

/-!
# The jets of the linearised contour gauges along a generator, uniformly

At the backgrounds `V_s = exp (i s B t₀)` along a generator (`lineField t₀ (s • B)`), the
linearised contour gauge of depth `m` (`contourSliceDeriv`, `σ_m(V_s)`, the derivative of the
contour variables `averageFrame`) is real analytic in `s`, and its jets at `s = 0` obey Cauchy's
estimates uniformly in the volume and the depth when `B t₀` is small in the curl-aware norm:

  `‖∂_s^j σ_m(V_s) Y (x)|_{s=0}‖ ≤ j! C L^m η υ (β / r)^j`

(`exists_norm_iteratedDeriv_contourSliceDeriv_le`), `‖B t₀‖_η ≤ β`, `‖Y‖_η ≤ υ`, with `r > 0`
and `C` depending on `d`, `L`, `A` and the order `o` of the axial words only. These are the jets of
Q′ in a frame (the companion of `exists_norm_iteratedDeriv_towerAverageDeriv_le`).

**Proof.** The same double Cauchy estimate. In logarithmic coordinates the contour variable of
`exp (i W) exp (i Z₀)` is the product over the levels `K - k`, `k < m`, of the transports of
`exp (i levelLogC (mulChart Z₀ W) (K - k))` along the axial words; it and its inverse are
holomorphic in `(Z₀, W)` and within `exp (S_m) - 1` of `1`, `S_m ≤ |o| L ε L^m η`
(`exists_levelLogC_mulChart_curlBall`). The relative contour variable
`Φ(z, W) = -i log (F(z b, 0)⁻¹ F(z b, W))` is then bounded by `C L^m η` on the polydisc and equals
the contour coordinate on the real points.
-/

@[expose] public section

open Complex Metric Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- A unitary and a unit with the same value have inverses with the same value. -/
theorem coe_inv_unitary_eq_coe_inv_units {u : unitary A} {v : Aˣ} (h : (u : A) = (v : A)) :
    ((u⁻¹ : unitary A) : A) = ((v⁻¹ : Aˣ) : A) := by
  rw [← Unitary.star_eq_inv, Unitary.coe_star]
  refine (Units.inv_eq_of_mul_eq_one_right ?_).symm
  rw [← h]
  exact Unitary.mul_star_self_of_mem u.2

omit [Fintype ι] [LinearOrder ι] in
/-- **Inverse transports of `exp (i Z)` are close to `1`**: along a path of length `k`, within
`e^{k r} - 1` of `1` if every `‖Z(l)‖ ≤ r` (the reversed path, `pathHolonomy_invRev`). -/
theorem norm_pathHolonomy_expField_inv_sub_one_le {X : Type*} [AddCommGroup X] (e : ι → X)
    (Z : LatticeLink X ι → A) (x : X) (w : List (ι × Bool)) {r : ℝ} (hr : ∀ l, ‖Z l‖ ≤ r) :
    ‖(((pathHolonomy e (expField Z) x w)⁻¹ : Aˣ) : A) - 1‖ ≤ Real.exp (w.length * r) - 1 := by
  rw [← pathHolonomy_invRev, ← FreeGroup.invRev_length (L₁ := w)]
  exact norm_pathHolonomy_expField_sub_one_le e Z _ _ hr

variable (A L) in
/-- **The jets of the linearised contour gauges along a generator, uniformly in the volume and
the depth**: see the module documentation. -/
theorem exists_norm_iteratedDeriv_contourSliceDeriv_le (hL : 2 ≤ L) (o : List ι) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N K : ℕ) [NeZero N] (η : ℝ), 0 < η →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (t₀ : selfAdjoint A) (B : LatticeLink (ι → ZMod (towerSize L N K)) ι → ℝ)
        (Y : FineField ι A L N K) (β υ : ℝ), 0 < β → 0 < υ →
      (∀ l, ‖((B l • t₀ : selfAdjoint A) : A)‖ ≤ η * β) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ ((B l • t₀ : selfAdjoint A) : A)) p‖ ≤
        η ^ 2 * β) →
      (∀ l, ‖(Y l : A)‖ ≤ η * υ) →
      (∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤ η ^ 2 * υ) →
      ∀ {m : ℕ}, m ≤ K → ∀ (x : ι → ZMod (towerSize L N K)) (j : ℕ),
        ‖iteratedDeriv j (fun s : ℝ ↦ contourSliceDeriv o (lineField t₀ (s • B)) m Y x) 0‖ ≤
          j.factorial * C * ((L : ℝ) ^ m * η) * υ * (β / r) ^ j := by
  obtain ⟨ρℓ, hρℓ, -, hlog⟩ := NormedSpace.exists_norm_localLog_le A
  obtain ⟨ρu, hρu, hu⟩ :=
    Metric.eventually_nhds_iff.1 (NormedSpace.eventually_localLog_coe_unitary A)
  obtain ⟨ρa, hρa, han₁⟩ : ∃ ρa > 0, AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (ball 1 ρa) := by
    obtain ⟨ρ, hρ, h, -⟩ := NormedSpace.exists_norm_localLog_le A
    exact ⟨ρ, hρ, h⟩
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = min (min (ρℓ / 2) ρu) (min ρa 1) := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by
    rw [hτ]; exact lt_min (lt_min (by positivity) hρu) (lt_min hρa one_pos)
  have hτℓ : τ ≤ ρℓ / 2 := by rw [hτ]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hτu : τ ≤ ρu := by rw [hτ]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hτa : τ ≤ ρa := by rw [hτ]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hτ1 : τ ≤ 1 := by rw [hτ]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ℓo, hℓo⟩ : ∃ ℓo : ℝ, ℓo = (o.length * L : ℕ) := ⟨_, rfl⟩
  have hℓo0 : 0 ≤ ℓo := by rw [hℓo]; positivity
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = τ / (8 * ℓo + 1) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hℓε : 8 * ℓo * ε ≤ τ := by
    rw [hε, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  obtain ⟨r₁, hr₁0, hS⟩ := exists_levelLogC_mulChart_curlBall (ι := ι) A L hL hε0
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = 2 / ρℓ * (4 * ℓo * ε) := ⟨_, rfl⟩
  have hM₀0 : 0 ≤ M₀ := by rw [hM₀]; positivity
  refine ⟨r₁, hr₁0, M₀ / r₁, by positivity, fun N K _ η hη hN hσ t₀ B Y β υ hβ hυ hBl hBc hYl hYc
    m hm x j ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (show 1 ≤ L by omega)
  have hη1 : η ≤ 1 := le_trans (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)) hσ
  have hη2 : η ^ 2 ≤ η := pow_le_of_le_one hη.le hη1 two_ne_zero
  have hmK : m ≤ K := hm
  -- the chart ball
  let InB : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) → Prop := fun q ↦
    (∀ l, ‖q.1 l‖ ≤ η * r₁) ∧ (∀ p, ‖curlC (Pi.single · 1) q.1 p‖ ≤ η ^ 2 * r₁) ∧
      (∀ l, ‖q.2 l‖ ≤ η * r₁) ∧ (∀ p, ‖curlC (Pi.single · 1) q.2 p‖ ≤ η ^ 2 * r₁)
  have hSq (q : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)) (hq : InB q) :=
    hS N K η hη hN hσ q.1 q.2 hq.1 hq.2.1 hq.2.2.1 hq.2.2.2
  have hsum (k : ℕ) : towerSpacingSum L (k + 1) η = towerSpacingSum L k η + (L : ℝ) ^ k * η := by
    simp only [towerSpacingSum, Finset.sum_range_succ]
  have hmul (a b : A) (α β' : ℝ) (ha : ‖a - 1‖ ≤ Real.exp α - 1) (hb : ‖b - 1‖ ≤ Real.exp β' - 1) :
      ‖a * b - 1‖ ≤ Real.exp (α + β') - 1 := by
    refine (NormedSpace.norm_mul_sub_one_le a b).trans ?_
    rw [Real.exp_add]
    have h1 : 1 + ‖a - 1‖ ≤ Real.exp α := by linarith
    have h2 : 1 + ‖b - 1‖ ≤ Real.exp β' := by linarith
    have := mul_le_mul h1 h2 (by positivity) (Real.exp_pos _).le
    linarith
  -- the contour variables in the chart
  have hframe : ∀ (x : ι → ZMod (towerSize L N K)) k, k ≤ m →
      ∃ F G : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) → A,
      (∀ q, InB q → AnalyticAt ℂ F q ∧ AnalyticAt ℂ G q ∧
        ‖F q - 1‖ ≤ Real.exp (ℓo * ε * towerSpacingSum L k η) - 1 ∧
        ‖G q - 1‖ ≤ Real.exp (ℓo * ε * towerSpacingSum L k η) - 1) ∧
      ∀ Z₀' W' : FineField ι A L N K, InB ((fun l ↦ (Z₀' l : A)), (fun l ↦ (W' l : A))) →
        (averageFrame A L N K o (fun l ↦ selfAdjoint.expUnitary (W' l) *
          selfAdjoint.expUnitary (Z₀' l)) k x : A) =
            F ((fun l ↦ (Z₀' l : A)), (fun l ↦ (W' l : A))) ∧
        (((averageFrame A L N K o (fun l ↦ selfAdjoint.expUnitary (W' l) *
          selfAdjoint.expUnitary (Z₀' l)) k x)⁻¹ : unitary A) : A) =
            G ((fun l ↦ (Z₀' l : A)), (fun l ↦ (W' l : A))) := by
    intro x k
    induction k with
    | zero =>
      intro _
      refine ⟨fun _ ↦ 1, fun _ ↦ 1, fun q _ ↦ ⟨analyticAt_const, analyticAt_const, ?_, ?_⟩,
        fun Z₀' W' _ ↦ ⟨by simp [averageFrame_zero], by simp [averageFrame_zero]⟩⟩ <;>
        simp [towerSpacingSum]
    | succ k ih =>
      intro hk
      obtain ⟨F, G, hFG, hreal⟩ := ih (by omega)
      obtain ⟨i, hi⟩ : ∃ i, i = K - (k + 1) := ⟨_, rfl⟩
      have hik : i + 1 ≤ K := by omega
      have hKi : K - (i + 1) = k := by omega
      have hwd : ((axialWord o (torusBlockOffset L (towerSize L N i)
          (towerIndex L N K (i + 1) x))).length : ℝ) ≤ ℓo := by
        rw [hℓo]
        have h := List.sum_le_length_nsmul (o.map fun μ ↦ (torusBlockOffset L (towerSize L N i)
          (towerIndex L N K (i + 1) x) μ).natAbs) L (by
            simp only [List.mem_map]
            rintro _ ⟨μ, -, rfl⟩
            exact natAbs_torusBlockOffset_le _ μ)
        rw [length_axialWord]
        exact_mod_cast (by simpa using h)
      set P : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) → A := fun q ↦
        ((pathHolonomy (Pi.single · 1)
          (expField (levelLogC A L N K (mulChart q.1 q.2) ⟨i + 1, by omega⟩))
          (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
          (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))) :
            Aˣ) : A) with hP
      set Pinv : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ×
          (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) → A := fun q ↦
        (((pathHolonomy (Pi.single · 1)
          (expField (levelLogC A L N K (mulChart q.1 q.2) ⟨i + 1, by omega⟩))
          (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
          (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))))⁻¹ :
            Aˣ) : A) with hPinv
      refine ⟨fun q ↦ P q * F q, fun q ↦ G q * Pinv q, fun q hq ↦ ?_, fun Z₀' W' hq ↦ ?_⟩
      · obtain ⟨hl, han, -⟩ := hSq q hq
        obtain ⟨hF, hG, hF1, hG1⟩ := hFG q hq
        have hlink (l : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι) :
            ‖levelLogC A L N K (mulChart q.1 q.2) ⟨i + 1, by omega⟩ l‖ ≤ (L : ℝ) ^ k * η * ε := by
          have h := hl ⟨i + 1, by omega⟩ l
          simp only [hKi] at h
          exact h
        have hPa : AnalyticAt ℂ P q :=
          (analyticAt_pathHolonomy_expField _ _ _ _).comp_of_eq (han ⟨i + 1, by omega⟩) rfl
        have hPia : AnalyticAt ℂ Pinv q :=
          (analyticAt_coe_pathHolonomy_expField_inv _ _ _ _).comp_of_eq (han ⟨i + 1, by omega⟩)
            rfl
        have hlen : ∀ w : List (ι × Bool), (w.length : ℝ) ≤ ℓo →
            Real.exp (w.length * ((L : ℝ) ^ k * η * ε)) - 1 ≤
              Real.exp (ℓo * ε * ((L : ℝ) ^ k * η)) - 1 := fun w hw ↦ by
          have : (w.length : ℝ) * ((L : ℝ) ^ k * η * ε) ≤ ℓo * ε * ((L : ℝ) ^ k * η) := by
            have := mul_le_mul_of_nonneg_right hw (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ k * η * ε)
            linarith [show ℓo * ((L : ℝ) ^ k * η * ε) = ℓo * ε * ((L : ℝ) ^ k * η) by ring]
          linarith [Real.exp_le_exp.2 this]
        have hP1 : ‖P q - 1‖ ≤ Real.exp (ℓo * ε * ((L : ℝ) ^ k * η)) - 1 :=
          (norm_pathHolonomy_expField_sub_one_le _ _ _ _ hlink).trans (hlen _ hwd)
        have hPi1 : ‖Pinv q - 1‖ ≤ Real.exp (ℓo * ε * ((L : ℝ) ^ k * η)) - 1 := by
          exact (norm_pathHolonomy_expField_inv_sub_one_le _ _ _ _ hlink).trans (hlen _ hwd)
        rw [hsum]
        refine ⟨hPa.mul hF, hG.mul hPia, ?_, ?_⟩
        · have := hmul _ _ _ _ hP1 hF1
          rwa [show ℓo * ε * ((L : ℝ) ^ k * η) + ℓo * ε * towerSpacingSum L k η =
            ℓo * ε * (towerSpacingSum L k η + (L : ℝ) ^ k * η) by ring] at this
        · have := hmul _ _ _ _ hG1 hPi1
          rwa [show ℓo * ε * towerSpacingSum L k η + ℓo * ε * ((L : ℝ) ^ k * η) =
            ℓo * ε * (towerSpacingSum L k η + (L : ℝ) ^ k * η) by ring] at this
      · obtain ⟨hF, hG⟩ := hreal Z₀' W' hq
        obtain ⟨h, eh⟩ := (hSq _ hq).2.2 Z₀' W' rfl rfl (i + 1) hik
        have hstep : averageFrame A L N K o (fun l ↦ selfAdjoint.expUnitary (W' l) *
            selfAdjoint.expUnitary (Z₀' l)) (k + 1) x =
            pathHolonomy (Pi.single · 1) (unitaryField _ h)
              (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
              (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x))) *
              averageFrame A L N K o (fun l ↦ selfAdjoint.expUnitary (W' l) *
                selfAdjoint.expUnitary (Z₀' l)) k x := by
          rw [averageFrame_succ, ← hi, averageStep, eh]
        have hc := coe_pathHolonomy_unitaryField (Pi.single · 1) _ h
          (torusBlockCenter L (towerSize L N i) (towerIndex L N K i x))
          (axialWord o (torusBlockOffset L (towerSize L N i) (towerIndex L N K (i + 1) x)))
        rw [hstep, mul_inv_rev, Submonoid.coe_mul, Submonoid.coe_mul, hF, hG, hc,
          coe_inv_unitary_eq_coe_inv_units hc]
        exact ⟨rfl, rfl⟩
  choose F G hFG hreal using fun x' ↦ hframe x' m le_rfl
  -- the frames are near `1`
  have hSm : towerSpacingSum L m η ≤ (L : ℝ) ^ m * η := by
    have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
    refine (towerSpacingSum_le hL m hη.le).trans ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith [show (0 : ℝ) < (L : ℝ) ^ m * η by positivity]
  obtain ⟨σ', hσ'⟩ : ∃ σ' : ℝ, σ' = (L : ℝ) ^ m * η := ⟨_, rfl⟩
  have hσ'0 : 0 < σ' := by rw [hσ']; positivity
  have hσ'1 : σ' ≤ 1 := by
    rw [hσ']
    exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 hm) hη.le) hσ
  have hexp : Real.exp (ℓo * ε * towerSpacingSum L m η) - 1 ≤ Real.exp (ℓo * ε * σ') - 1 := by
    have := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hσ' ▸ hSm)
      (mul_nonneg hℓo0 hε0.le))
    linarith
  have hprod (x' : ι → ZMod (towerSize L N K)) (q₀ q : (LatticeLink (ι → ZMod (towerSize L N K)) ι
      → A) × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A)) (h₀ : InB q₀) (hq : InB q) :
      ‖G x' q₀ * F x' q - 1‖ ≤ 4 * ℓo * ε * σ' := by
    have h := hmul _ _ _ _ (((hFG x' q₀ h₀).2.2.2).trans hexp) (((hFG x' q hq).2.2.1).trans hexp)
    have hn : 0 ≤ ℓo * ε * σ' := mul_nonneg (mul_nonneg hℓo0 hε0.le) hσ'0.le
    have h2 : |ℓo * ε * σ' + ℓo * ε * σ'| ≤ 1 := by
      rw [abs_of_nonneg (by linarith)]
      have : ℓo * ε * σ' ≤ ℓo * ε := mul_le_of_le_one_right (mul_nonneg hℓo0 hε0.le) hσ'1
      nlinarith
    have h3 := Real.abs_exp_sub_one_le h2
    rw [abs_of_nonneg (by linarith [Real.add_one_le_exp (ℓo * ε * σ' + ℓo * ε * σ')]),
      abs_of_nonneg (by linarith)] at h3
    linarith
  have hsmallP : 4 * ℓo * ε * σ' ≤ τ / 2 := by
    have : 4 * ℓo * ε * σ' ≤ 4 * ℓo * ε :=
      mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num) hℓo0) hε0.le) hσ'1
    linarith
  -- the polydisc
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = r₁ / β := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = r₁ / υ := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set b : LatticeLink (ι → ZMod (towerSize L N K)) ι → A :=
    fun l ↦ ((B l • t₀ : selfAdjoint A) : A) with hb
  set y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A := fun l ↦ (Y l : A) with hy
  have hball {xx : LatticeLink (ι → ZMod (towerSize L N K)) ι → A} {t ρ' : ℝ}
      (hρ't : ρ' * t = r₁) (hx1 : ∀ l, ‖xx l‖ ≤ η * t)
      (hx2 : ∀ p, ‖curlC (Pi.single · 1) xx p‖ ≤ η ^ 2 * t)
      (z : ℂ) (hz : ‖z‖ ≤ ρ') : (∀ l, ‖(z • xx) l‖ ≤ η * r₁) ∧
        ∀ p, ‖curlC (Pi.single · 1) (z • xx) p‖ ≤ η ^ 2 * r₁ := by
    have hρ'0 : 0 ≤ ρ' := (norm_nonneg z).trans hz
    refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · rw [Pi.smul_apply, norm_smul]
      calc ‖z‖ * ‖xx l‖ ≤ ρ' * (η * t) := mul_le_mul hz (hx1 l) (norm_nonneg _) hρ'0
        _ = η * r₁ := by rw [← hρ't]; ring
    · rw [← curlLinear_apply, map_smul, Pi.smul_apply, curlLinear_apply, norm_smul]
      calc ‖z‖ * ‖curlC (Pi.single · 1) xx p‖ ≤ ρ' * (η ^ 2 * t) :=
            mul_le_mul hz (hx2 p) (norm_nonneg _) hρ'0
        _ = η ^ 2 * r₁ := by rw [← hρ't]; ring
  have hzb := hball (show ρ * β = r₁ by rw [hρ]; field_simp) hBl hBc
  have hwy := hball (show δ * υ = r₁ by rw [hδ]; field_simp) hYl hYc
  have hzero : (fun l ↦ ((0 : FineField ι A L N K) l : A)) = 0 := by
    funext l
    simp
  have h0b : (∀ l, ‖(0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) l‖ ≤ η * r₁) ∧
      ∀ p, ‖curlC (Pi.single · 1) (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) p‖ ≤
        η ^ 2 * r₁ := by
    refine ⟨fun l ↦ by simp only [Pi.zero_apply, norm_zero]; positivity, fun p ↦ ?_⟩
    simp only [curlC_eq_sub, Pi.zero_apply, add_zero, sub_zero, norm_zero]
    positivity
  have hInB (z : ℂ) (hz : ‖z‖ ≤ ρ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :
      InB (z • b, W) := ⟨(hzb z hz).1, (hzb z hz).2, hW1, hW2⟩
  -- the relative contour variable
  set Φ : (ι → ZMod (towerSize L N K)) → ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →
      A := fun x' q ↦ -(I • NormedSpace.localLog ℂ A (G x' (q.1 • b, 0) * F x' (q.1 • b, q.2)))
    with hΦ
  have hΦan (x' : ι → ZMod (towerSize L N K)) (z : ℂ) (hz : ‖z‖ ≤ ρ)
      (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :
      AnalyticAt ℂ (Φ x') (z, W) := by
    have hG0 : AnalyticAt ℂ (fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
        G x' (q.1 • b, 0)) (z, W) :=
      ((hFG x' _ (hInB z hz 0 h0b.1 h0b.2)).2.1).comp_of_eq
        (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
          (q.1 • b, (0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)))
        ((analyticAt_fst.smul analyticAt_const).prod analyticAt_const) rfl
    have hF1 : AnalyticAt ℂ (fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦
        F x' (q.1 • b, q.2)) (z, W) :=
      ((hFG x' _ (hInB z hz W hW1 hW2)).1).comp_of_eq
        (f := fun q : ℂ × (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) ↦ (q.1 • b, q.2))
        ((analyticAt_fst.smul analyticAt_const).prod analyticAt_snd) rfl
    have hl : AnalyticAt ℂ (NormedSpace.localLog ℂ A) (G x' (z • b, 0) * F x' (z • b, W)) := by
      refine han₁ _ ?_
      rw [mem_ball, dist_eq_norm]
      exact (hprod x' _ _ (hInB z hz 0 h0b.1 h0b.2) (hInB z hz W hW1 hW2)).trans_lt
        (by linarith)
    exact ((hl.comp_of_eq (hG0.mul hF1) rfl).const_smul (c := I)).neg
  have hΦb (z : ℂ) (hz : ‖z‖ ≤ ρ) (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hW1 : ∀ l, ‖W l‖ ≤ η * r₁) (hW2 : ∀ p, ‖curlC (Pi.single · 1) W p‖ ≤ η ^ 2 * r₁) :
      ‖Φ x (z, W)‖ ≤ σ' * M₀ := by
    have h := hprod x _ _ (hInB z hz 0 h0b.1 h0b.2) (hInB z hz W hW1 hW2)
    change ‖-(I • NormedSpace.localLog ℂ A (G x (z • b, 0) * F x (z • b, W)))‖ ≤ σ' * M₀
    rw [norm_neg, norm_smul, Complex.norm_I, one_mul]
    refine (hlog _ (h.trans (by linarith))).trans ?_
    rw [hM₀]
    calc 2 / ρℓ * ‖G x (z • b, 0) * F x (z • b, W) - 1‖ ≤ 2 / ρℓ * (4 * ℓo * ε * σ') :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = σ' * (2 / ρℓ * (4 * ℓo * ε)) := by ring
  -- the real points: the chart computes the contour coordinates
  have hreal' (x' : ι → ZMod (towerSize L N K)) (s : ℝ) (hs : |s| ≤ ρ)
      (Y' : FineField ι A L N K) (hY1 : ∀ l, ‖(Y' l : A)‖ ≤ η * r₁)
      (hY2 : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * r₁) :
      (contourCoord o (lineField t₀ (s • B)) m Y' x' : A) =
        Φ x' ((s : ℂ), fun l ↦ (Y' l : A)) := by
    have hsz : ‖(s : ℂ)‖ ≤ ρ := by rwa [Complex.norm_real, Real.norm_eq_abs]
    set Z₀ : FineField ι A L N K := fun l ↦ (s * B l) • t₀ with hZ₀
    have hZ₀b : (fun l ↦ (Z₀ l : A)) = (s : ℂ) • b := by
      funext l
      simp only [hZ₀, hb, Pi.smul_apply, selfAdjoint.val_smul, Complex.coe_smul, smul_smul]
    have hV (Y'' : FineField ι A L N K) : twistField (lineField t₀ (s • B)) Y'' =
        fun l ↦ selfAdjoint.expUnitary (Y'' l) * selfAdjoint.expUnitary (Z₀ l) := by
      funext l
      simp only [twistField, lineField, hZ₀, Pi.smul_apply, smul_eq_mul]
    have hV0 : lineField t₀ (s • B) = fun l ↦
        selfAdjoint.expUnitary ((0 : FineField ι A L N K) l) * selfAdjoint.expUnitary (Z₀ l) := by
      rw [← hV 0, twistField_zero]
    have hq : InB ((fun l ↦ (Z₀ l : A)), (fun l ↦ (Y' l : A))) := by
      rw [hZ₀b]; exact hInB _ hsz _ hY1 hY2
    have hq0 : InB ((fun l ↦ (Z₀ l : A)), (fun l ↦ ((0 : FineField ι A L N K) l : A))) := by
      rw [hZ₀b, hzero]; exact hInB _ hsz 0 h0b.1 h0b.2
    have e1 := (hreal x' Z₀ Y' hq).1
    have e0 := (hreal x' Z₀ 0 hq0).2
    have hcoe : (((averageFrame A L N K o (lineField t₀ (s • B)) m x')⁻¹ *
        averageFrame A L N K o (twistField (lineField t₀ (s • B)) Y') m x' : unitary A) : A) =
        G x' ((s : ℂ) • b, 0) * F x' ((s : ℂ) • b, fun l ↦ (Y' l : A)) := by
      rw [Submonoid.coe_mul, hV Y', hV0, e1, e0, hZ₀b, hzero]
    have hsm : ‖(((averageFrame A L N K o (lineField t₀ (s • B)) m x')⁻¹ *
        averageFrame A L N K o (twistField (lineField t₀ (s • B)) Y') m x' : unitary A) : A) -
          1‖ < ρu := by
      rw [hcoe]
      refine (hprod x' _ _ (hInB _ hsz 0 h0b.1 h0b.2) (hInB _ hsz _ hY1 hY2)).trans_lt ?_
      linarith
    have hlogu := hu (by rw [dist_eq_norm]; exact hsm) _ rfl
    change (Unitary.argSelfAdjoint ((averageFrame A L N K o (lineField t₀ (s • B)) m x')⁻¹ *
      averageFrame A L N K o (twistField (lineField t₀ (s • B)) Y') m x') : A) =
      -(I • NormedSpace.localLog ℂ A
        (G x' ((s : ℂ) • b, 0) * F x' ((s : ℂ) • b, fun l ↦ (Y' l : A))))
    rw [← hcoe, hlogu, smul_smul, I_mul_I, neg_smul, one_smul, neg_neg]
  -- small fluctuations lie in the ball
  have hsmall (Y'' : FineField ι A L N K) (h : ∀ l, ‖(Y'' l : A)‖ ≤ η ^ 2 * r₁ / 4) :
      (∀ l, ‖(Y'' l : A)‖ ≤ η * r₁) ∧
        ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y'' l : A)) p‖ ≤ η ^ 2 * r₁ := by
    have h' : η ^ 2 * r₁ / 4 ≤ η * r₁ := by
      have := mul_le_mul_of_nonneg_right hη2 hr₁0.le
      have := mul_pos hη hr₁0
      linarith
    refine ⟨fun l ↦ (h l).trans h', fun p ↦ ?_⟩
    rw [curlC_eq_sub]
    set D : LatticeLink (ι → ZMod (towerSize L N K)) ι → A := fun l ↦ (Y'' l : A) with hD
    have h₁ := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
      D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (D ⟨p.site, p.dir2⟩)
    have h₂ := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
      (D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
    have h₃ := norm_add_le (D ⟨p.site, p.dir1⟩) (D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
    linarith [h ⟨p.site, p.dir1⟩, h ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
      h ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, h ⟨p.site, p.dir2⟩]
  have hnhds : ∀ᶠ Y' in 𝓝 (0 : FineField ι A L N K), (∀ l, ‖(Y' l : A)‖ ≤ η * r₁) ∧
      ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y' l : A)) p‖ ≤ η ^ 2 * r₁ := by
    filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K)
      (show (0 : ℝ) < η ^ 2 * r₁ / 4 by positivity)] with Y' hY'
    rw [mem_ball_zero_iff] at hY'
    exact hsmall Y' fun l ↦ (norm_le_pi_norm Y' l).trans hY'.le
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
      ιA (contourSliceDeriv o (lineField t₀ (s • B)) m Y x) =
        deriv (fun w : ℂ ↦ Φ x ((s : ℂ), w • y)) 0 := by
    have hsz : ‖(s : ℂ)‖ ≤ ρ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hs.le
    have hΦs (x' : ι → ZMod (towerSize L N K)) :
        AnalyticAt ℂ (fun W ↦ Φ x' ((s : ℂ), W)) 0 :=
      (hΦan x' (s : ℂ) hsz 0 h0b.1 h0b.2).comp_of_eq
        (f := fun W : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦ ((s : ℂ), W))
        (analyticAt_const.prod analyticAt_id) rfl
    have hev (x' : ι → ZMod (towerSize L N K)) :
        (fun Y' ↦ (contourCoord o (lineField t₀ (s • B)) m Y' x' : A)) =ᶠ[𝓝 0]
          fun Y' ↦ Φ x' ((s : ℂ), W₀ Y') := by
      filter_upwards [hnhds] with Y' hY'
      exact hreal' x' s hs.le Y' hY'.1 hY'.2
    have hGd : DifferentiableAt ℝ (contourCoord o (lineField t₀ (s • B)) m) 0 := by
      refine AnalyticAt.differentiableAt
        (analyticAt_pi_iff.2 fun x' ↦ AnalyticAt.of_coe_selfAdjoint
          (f := fun Y' : FineField ι A L N K ↦ contourCoord o (lineField t₀ (s • B)) m Y' x') ?_)
      have h1 : AnalyticAt ℂ (fun W ↦ Φ x' ((s : ℂ), W)) (W₀ 0) := by
        rw [hW₀0]
        exact hΦs x'
      exact ((h1.restrictScalars (𝕜 := ℝ)).comp hW₀an).congr (hev x').symm
    have hτ' : HasDerivAt (fun t : ℝ ↦ t • Y) Y 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
    have hG0 : HasFDerivAt (contourCoord o (lineField t₀ (s • B)) m)
        (fderiv ℝ (contourCoord o (lineField t₀ (s • B)) m) 0) ((0 : ℝ) • Y) := by
      rw [zero_smul]
      exact hGd.hasFDerivAt
    have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := FineField ι A L N K)
      (E := (ι → ZMod (towerSize L N K)) → selfAdjoint A) (0 : ℝ) hG0 hτ'
    have h₁' := (coordL A x).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    have h₁ : HasDerivAt (fun t : ℝ ↦ (contourCoord o (lineField t₀ (s • B)) m (t • Y) x : A))
        (ιA (contourSliceDeriv o (lineField t₀ (s • B)) m Y x)) 0 := h₁'
    have hφ : HasDerivAt (fun w : ℂ ↦ Φ x ((s : ℂ), w • y))
        (deriv (fun w : ℂ ↦ Φ x ((s : ℂ), w • y)) 0) ((0 : ℝ) : ℂ) := by
      rw [Complex.ofReal_zero]
      refine (AnalyticAt.differentiableAt ?_).hasDerivAt
      exact (hΦan x (s : ℂ) hsz (0 • y) (hwy 0 (by simp [hδ0.le])).1
        (hwy 0 (by simp [hδ0.le])).2).comp_of_eq
        (f := fun w : ℂ ↦ ((s : ℂ), w • y)) (analyticAt_const.prod
          (analyticAt_id.smul analyticAt_const)) rfl
    have hof : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
    have h₂ := HasDerivAt.scomp (0 : ℝ) hφ hof
    rw [one_smul] at h₂
    have hev' : (fun t : ℝ ↦ (contourCoord o (lineField t₀ (s • B)) m (t • Y) x : A)) =ᶠ[𝓝 0]
        fun t : ℝ ↦ Φ x ((s : ℂ), ((t : ℂ)) • y) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ0] with t ht
      rw [mem_ball_zero_iff, Real.norm_eq_abs] at ht
      have htz : ‖(t : ℂ)‖ ≤ δ := by rw [Complex.norm_real, Real.norm_eq_abs]; exact ht.le
      obtain ⟨h1, h2⟩ := hwy (t : ℂ) htz
      have e : (fun l ↦ ((t • Y) l : A)) = (t : ℂ) • y := hsmul t
      rw [hreal' x s hs.le (t • Y)
        (fun l ↦ by rw [show ((t • Y) l : A) = ((t : ℂ) • y) l from congrFun e l]; exact h1 l)
        (by rw [e]; exact h2)]
      exact congrArg (fun W ↦ Φ x ((s : ℂ), W)) e
    exact h₁.unique (h₂.congr_of_eventuallyEq hev')
  -- the jets are analytic at `0`
  have hΦ2 (z w : ℂ) (hz : ‖z‖ ≤ ρ) (hw : ‖w‖ ≤ δ) :
      AnalyticAt ℂ (fun q : ℂ × ℂ ↦ Φ x (q.1, q.2 • y)) (z, w) :=
    (hΦan x z hz (w • y) (hwy w hw).1 (hwy w hw).2).comp_of_eq
      (f := fun q : ℂ × ℂ ↦ (q.1, q.2 • y))
      (analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)) rfl
  have hf : AnalyticAt ℝ (fun s : ℝ ↦ contourSliceDeriv o (lineField t₀ (s • B)) m Y x) 0 := by
    have hg : AnalyticAt ℂ (fun z ↦ deriv (fun w : ℂ ↦ Φ x (z, w • y)) 0) 0 :=
      analyticAt_deriv_snd_of_analyticAt (Φ := fun q : ℂ × ℂ ↦ Φ x (q.1, q.2 • y))
        (hΦ2 0 0 (by simp [hρ0.le]) (by simp [hδ0.le]))
    have hgR : AnalyticAt ℝ (fun s : ℝ ↦ deriv (fun w : ℂ ↦ Φ x ((s : ℂ), w • y)) 0) 0 :=
      (hg.restrictScalars (𝕜 := ℝ)).comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)
    refine AnalyticAt.of_coe_selfAdjoint (hgR.congr ?_)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hρ0] with s hs
    rw [mem_ball_zero_iff, Real.norm_eq_abs] at hs
    exact (hfg s hs).symm
  -- the double Cauchy estimate
  have hM (z w : ℂ) (hz : ‖z‖ = ρ) (hw : ‖w‖ = δ) : ‖Φ x (z, w • y)‖ ≤ σ' * M₀ :=
    hΦb z hz.le (w • y) (hwy w hw.le).1 (hwy w hw.le).2
  have key := norm_iteratedDeriv_le_of_eq_deriv_complex ιA hf
    (Φ := fun q : ℂ × ℂ ↦ Φ x (q.1, q.2 • y)) hρ0 hδ0 hΦ2 hM hfg j
  rw [← hσ']
  refine key.trans (le_of_eq ?_)
  rw [hρ, hδ, div_pow, div_pow]
  field_simp

end LatticeGauge
