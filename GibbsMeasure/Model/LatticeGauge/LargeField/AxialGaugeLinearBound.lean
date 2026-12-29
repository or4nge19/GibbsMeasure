/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialGaugeIdentification
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLinearBound

/-!
# CMP 99a (1.72)–(1.74) at the new averages of a field with (1.69), (1.71) derived

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 99a (1985), the proof of Theorem 4, PDF pp. 88–89: "Using (130) and (1.69) we
obtain" (1.71), "hence `|u₁(x) − 1| < 8dB₁(α₀ + α₁) 1/(1 − L⁻¹) ≦ 16dB₁(α₀ + α₁)`" (1.72), (1.73),
and "From (108) and (1.71) we obtain also" (1.74); CMP 98 (106)–(108), PDF p. 33.

* `exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall`: for a Hermitian field with links
  at most `η s` and curls at most `η² s`, the gauge of (106) at the unitary new averages over one
  axial word per offset is unitary on every level and within `8 d C s` of `1` (1.72); its averages
  on every level are within `8 d C s` of `1` (1.73); the relative transports (108) of its averages
  are within `2 d C s L⁻ⁱ` of `1` (1.74), the print's `4dB₁(α₀ + α₁) L^{n+1−j}` with
  `n = K − 1 − i`, `j = K`. The constant is linear in the size `s` of the field, as the print's.
* `exists_norm_sub_one_le_of_axial_of_curlBall`: the same bounds for a given unitary gauge `u` for
  which `(e^{iY})^u` is in the axial gauge (64), (66), (67) with (81), through
  `exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall`.

**Weaker than the print, said first.** The whole torus; `≤` in place of `<`; the field hypotheses
on all fine links and plaquettes (the print: `Ω_j`); the root average is CMP 109 (0.4) iterated,
not CMP 98 (42); the constant `C` is existential (the print's `B₁` is the constant of the field
hypothesis (1.69)); the second factor of (1.74) is read as the average of `u₁` (PDF p. 89 prints
`u₀ⁿ`); for the given gauge, the two displayed hypotheses of
`exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall` (the loops of the root averages of
`(e^{iY})^u` within `ρ` of `1`, and `‖ū‖ ‖ū⁻¹‖ ≤ 2` for the averages of `u`). The class
`Λ_k(U₀, α₃)` of CMP 98 (166)–(167) that the bounds (1.73)–(1.74) give (CMP 99a PDF p. 89) is
stated here on `finestGaugeTransformAverage`, not on the carrier's `IsGaugeAverageClass`.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: the whole torus; `≤` in place of `<`; the field condition is
the curl-aware ball on ALL fine links and plaquettes (the print's (1.69): on `Ω_j`); the root
average is CMP 109 (0.4) iterated, not CMP 98 (42); `C` existential; the gauge is the formula
(106) at the new averages (its identification with a given axial gauge is
`exists_norm_sub_one_le_of_axial_of_curlBall`); the second factor of (1.74) is read as the average
of `u₁` (PDF p. 89 prints `u₀ⁿ`).

**CMP 99a (1.72)–(1.74) with (1.71) derived, in linear form** (PDF pp. 88–89): for `L ≥ 2` there
are `r > 0` and `C ≥ 0`, depending on `d`, `L` and `A` only, such that for every volume with
`2 (R + 1) ≤ L N`, every duplicate-free ordering `o` of all the directions, every depth `K` and
spacing `η` with `L^K η ≤ 1`, and every Hermitian field `Y` with links at most `η s` and curls at
most `η² s`, `0 < s ≤ r`, the gauge `P` of (106) at the unit backgrounds and the unitary new
averages `W` of `e^{iY}` over one axial word per offset (CMP 98 (89)–(91)) has: (1.72) on every
level `i ≤ K`, `P_i` unitary and within `8 d C s` of `1`; (1.73) the averages of `P_K` on every
level within `8 d C s` of `1`; (1.74) the relative transports (108) of the averages of `P_K` of the
level `i + 1` from the centres of the level `i`, along the axial words, within `2 d C s L⁻ⁱ` of
`1`. (1.71) is `exists_norm_localLog_pathHolonomy_axialWord_le` at the link bound
`C s L⁻¹ L⁻ᵐ` of `W (m + 1)`, from
`exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall` and the bridge of
`exists_existsUnique_determination_axialWord_of_curlBall`; then
`norm_chartGaugeLevel_sub_one_le_four_mul_of_geometric` at `ρ = L⁻¹ ≤ 1/2` and
`norm_relTransport_chartGaugeLevel_sub_one_le`. BINDERS: `r`, `C` before `N`, `o`, `K`, `η`, `Y`,
`s`. -/
theorem exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
      0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
      (∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ((chartGaugeLevel A L N o 1
            (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) i x : Aˣ) : A) ∈
          unitary A ∧
        ‖((chartGaugeLevel A L N o 1
            (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) i x : Aˣ) : A) -
          1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s) ∧
      (∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun j ↦ Unitary.toUnits ∘
              (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) j) i
            (chartGaugeLevel A L N o 1
              (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K) x : Aˣ) :
              A) - 1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s) ∧
      ∀ i < K, ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
        ‖(relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
            (Unitary.toUnits ∘
              (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) (i + 1))
            (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
              (fun j ↦ Unitary.toUnits ∘
                (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) j) (i + 1)
              (chartGaugeLevel A L N o 1
                (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) K))
            (torusBlockCenter L (towerSize L N i) z) (axialWord o q) : A) - 1‖ ≤
          2 * (Fintype.card ι : ℝ) * C * s * ((L : ℝ)⁻¹) ^ i := by
  obtain ⟨r₁, hr₁, C₁, hC₁, H1⟩ :=
    exists_norm_towerNewAverageUnits_axialWord_expField_sub_one_le_of_curlBall (ι := ι) A L hL
  obtain ⟨r₂, hr₂, C₂, -, H2⟩ :=
    exists_existsUnique_determination_axialWord_of_curlBall (ι := ι) A L hL
  obtain ⟨ρ₀, hρ₀, H69⟩ := exists_norm_localLog_pathHolonomy_axialWord_le (ι := ι) (A := A)
  obtain ⟨δ, hδ0, hδ⟩ : ∃ δ > 0, ∀ y : A, ‖y‖ < δ → localLog ℂ A (NormedSpace.exp y) = y := by
    obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff_ball.1 (localLog_spec ℂ A).2.2.2.1
    exact ⟨ρ, hρ, fun x hx ↦ h x (by rwa [Metric.mem_ball, dist_zero_right])⟩
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = min r₁ (min r₂ (min (ρ₀ / (2 * ((Fintype.card ι : ℝ) * C₁ + 1)))
      (δ / (4 * ((Fintype.card ι : ℝ) * C₁ + 1))))) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    rw [hrdef]
    exact lt_min hr₁ (lt_min hr₂ (lt_min (by positivity) (by positivity)))
  refine ⟨r, hr0, C₁, hC₁, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc
  have hs₁ : s ≤ r₁ := hsr.trans (by rw [hrdef]; exact min_le_left _ _)
  have hs₂ : s ≤ r₂ :=
    hsr.trans (by rw [hrdef]; exact (min_le_right _ _).trans (min_le_left _ _))
  have hdC0 : 0 ≤ (Fintype.card ι : ℝ) * C₁ * s := by positivity
  have hs₀ : (Fintype.card ι : ℝ) * C₁ * s < ρ₀ := by
    have h : s ≤ ρ₀ / (2 * ((Fintype.card ι : ℝ) * C₁ + 1)) :=
      hsr.trans (by
        rw [hrdef]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hsδ : 2 * ((Fintype.card ι : ℝ) * C₁ * s) < δ := by
    have h : s ≤ δ / (4 * ((Fintype.card ι : ℝ) * C₁ + 1)) :=
      hsr.trans (by
        rw [hrdef]
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  obtain ⟨hbr', -⟩ := H2 N hN o ho ho' K η hη hσ Y hY s hs hs₂ hYl hYc 1 rfl
  have hL0 : (0 : ℝ) < L := Nat.cast_pos.2 (NeZero.pos L)
  have hLne : (L : ℝ) ≠ 0 := hL0.ne'
  have hσ0 : (L : ℝ) ^ (K - 0) * η ≤ 1 := by rw [Nat.sub_zero]; exact hσ
  have hlink : ∀ j, j ≤ K → ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι,
      ‖(towerNewAverageUnits (fun q ↦ {axialWord o q})
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y) j c : A) -
        1‖ ≤ C₁ * ((L : ℝ) ^ (K - j) * η) * s :=
    fun j hj c ↦ H1 N hN o ho ho' K 0 η hη hσ0 Y s hs hs₁ hYl hYc j (Nat.zero_le j) hj c
  -- the link bound of the unitary new averages, geometric in the level (r41's `hW`)
  have hW : ∀ (m : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N (m + 1))) ι),
      ‖((towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1) b :
        unitary A) : A) - 1‖ ≤ C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m := by
    intro m b
    by_cases hm : m + 1 ≤ K
    · have e : ((towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1) b :
          unitary A) : A) = (towerNewAverageUnits (fun q ↦ {axialWord o q})
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (expField Y)
            (m + 1) b : A) := by
        rw [hbr' (m + 1) hm, Function.comp_apply, Unitary.val_toUnits_apply]
      rw [e]
      have hp : (L : ℝ) ^ (K - (m + 1)) * (L : ℝ) ^ (m + 1) = (L : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hm]
      have hpos : (0 : ℝ) < (L : ℝ) ^ (m + 1) := pow_pos hL0 _
      have hx1 : (L : ℝ) ^ (K - (m + 1)) * η ≤ 1 / (L : ℝ) ^ (m + 1) := by
        rw [le_div_iff₀ hpos]
        calc (L : ℝ) ^ (K - (m + 1)) * η * (L : ℝ) ^ (m + 1) = (L : ℝ) ^ K * η := by
              rw [mul_right_comm, hp]
          _ ≤ 1 := hσ
      have hx : (L : ℝ) ^ (K - (m + 1)) * η ≤ (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m := by
        refine hx1.trans_eq ?_
        rw [one_div, ← inv_pow, pow_succ']
      refine (hlink (m + 1) hm b).trans ?_
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx hC₁) hs.le
      refine h.trans_eq ?_
      ring
    · have hle : K ≤ m + 1 := by omega
      have h1 : towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1) b = 1 := by
        rw [towerNewAverage_of_le _ _ _ hle]
        simp [levelFieldN, show ¬ (m + 1 < K + 1) by omega]
      rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
      positivity
  have hρ0 : (0 : ℝ) ≤ (L : ℝ)⁻¹ := inv_nonneg.2 hL0.le
  have hρ1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < L))
  have hρh : (L : ℝ)⁻¹ ≤ 1 / 2 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by exact_mod_cast hL)
  -- (1.71): the logarithms of the transports along the axial words
  have key : ∀ (m : ℕ) (z : ι → ZMod (towerSize L N m)), ∀ q ∈ blockOffsets (ι := ι) L,
      NormedSpace.exp (localLog ℂ A ((pathHolonomy (X := ι → ZMod (L * towerSize L N m))
          (Pi.single · 1) (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)
            (m + 1)) (torusBlockCenter L (towerSize L N m) z) (axialWord o q) : unitary A) : A)) =
        ((pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) : unitary A) : A) ∧
      ‖localLog ℂ A ((pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) : unitary A) : A)‖ ≤
        2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m)) := by
    intro m z q hq
    have hsm : (Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m) < ρ₀ := by
      have e : (Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m) =
          (Fintype.card ι : ℝ) * C₁ * s * ((L : ℝ) * (L : ℝ)⁻¹) * (L : ℝ)⁻¹ ^ m := by ring
      rw [e, mul_inv_cancel₀ hLne, mul_one]
      exact lt_of_le_of_lt (mul_le_of_le_one_right hdC0 (pow_le_one₀ hρ0 hρ1.le)) hs₀
    exact H69 (L := L) (M := towerSize L N m) ho
      (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1))
      (torusBlockCenter L (towerSize L N m) z) q hq (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m)
      (by positivity) hsm fun l _ ↦ hW m l
  have hr1 : ∀ (m : ℕ) (z : ι → ZMod (towerSize L N m)) (q : ι → ℤ),
      pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
          (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1))
          (torusBlockCenter L (towerSize L N m) z) (axialWord o q) =
        pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
            (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1))
            (torusBlockCenter L (towerSize L N m) z) (axialWord o q) *
          (pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
            ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (m + 1))
            (torusBlockCenter L (towerSize L N m) z) (axialWord o q))⁻¹ := by
    intro m z q
    rw [show pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
        ((1 : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) (m + 1))
        (torusBlockCenter L (towerSize L N m) z) (axialWord o q) = 1 from
      pathHolonomy_one _ _ _, inv_one, mul_one]
  have ha : 0 ≤ 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹)) := by positivity
  have hae : 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹)) =
      2 * ((Fintype.card ι : ℝ) * C₁ * s) := by
    have e : 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹)) =
        2 * ((Fintype.card ι : ℝ) * C₁ * s) * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
    rw [e, mul_inv_cancel₀ hLne, mul_one]
  have haδ : 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹)) < δ := by
    rw [hae]
    exact hsδ
  have hlam171 : ∀ m < K,
      2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m)) ≤
        2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹)) * (L : ℝ)⁻¹ ^ m :=
    fun m _ ↦ le_of_eq (by ring)
  have hlamδ : ∀ m,
      2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m)) < δ := by
    intro m
    have e : 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m)) =
        2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹)) * (L : ℝ)⁻¹ ^ m := by ring
    rw [e]
    exact lt_of_le_of_lt (mul_le_of_le_one_right ha (pow_le_one₀ hρ0 hρ1.le)) haδ
  have h8 : 4 * (2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹))) =
      8 * (Fintype.card ι : ℝ) * C₁ * s := by
    rw [hae]
    ring
  -- (1.72) on every level
  have h172 := norm_chartGaugeLevel_sub_one_le_four_mul_of_geometric (W₀ := 1)
    (W := towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) o hδ K
    (lam := fun m ↦ 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ m)))
    hρ0 hρh ha haδ hlam171
    (fun m z q ↦ pathHolonomy (X := ι → ZMod (L * towerSize L N m)) (Pi.single · 1)
      (towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY) (m + 1))
      (torusBlockCenter L (towerSize L N m) z) (axialWord o q))
    hr1 (fun m _ z q hq ↦ (key m z q hq).1) (fun m _ z q hq ↦ (key m z q hq).2)
  refine ⟨fun i hi x ↦ ⟨(h172 i hi x).1, (h172 i hi x).2.trans_eq h8⟩, fun i hi x ↦ ?_,
    fun i hi z q hq ↦ ?_⟩
  · rw [finestGaugeTransformAverage_chartGaugeLevel (W₀ := 1)
      (W := towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) o ho ho' hi]
    exact (h172 i hi x).2.trans_eq h8
  · rw [finestGaugeTransformAverage_chartGaugeLevel (W₀ := 1)
      (W := towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) o ho ho'
      (show i + 1 ≤ K by omega)]
    have h := norm_relTransport_chartGaugeLevel_sub_one_le (W₀ := 1)
      (W := towerNewAverage (fun q ↦ {axialWord o q}) 1 (unitaryField Y hY)) o ho ho' hδ
      (hlamδ i) i z hq _ (hr1 i z q) (key i z q hq).1 (key i z q hq).2
    refine h.trans_eq ?_
    have e : 2 * ((Fintype.card ι * L : ℝ) * (C₁ * s * (L : ℝ)⁻¹ * (L : ℝ)⁻¹ ^ i)) =
        2 * (Fintype.card ι : ℝ) * C₁ * s * ((L : ℝ)⁻¹) ^ i * ((L : ℝ) * (L : ℝ)⁻¹) := by ring
    rw [e, mul_inv_cancel₀ hLne, mul_one]

variable (A L) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
WEAKER THAN THE PRINT, said first: as
`exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall`, and with the two displayed
hypotheses of `exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall`: the loops of the root
averages of `(e^{iY})^u` within `ρ` of `1` (the print's (1.66) on `U′`), and `‖ū‖ ‖ū⁻¹‖ ≤ 2` for
the averages `ū` of `u` at the block centres (in the print the averages of a `G`-valued gauge are
`G`-valued and this number is `1`; that is not shown here).

**CMP 99a (1.72)–(1.74) for the gauge of a given axial gauge, (1.71) derived** (PDF pp. 88–89;
CMP 98 (64)–(87), (106)–(108)): for `L ≥ 2` there are `ρ > 0`, `r > 0` and `C ≥ 0`, depending on
`d`, `L` and `A` only, such that for every volume with `2 (R + 1) ≤ L N`, every duplicate-free
ordering `o` of all the directions, every depth `K` and spacing `η` with `L^K η ≤ 1`, every
Hermitian field `Y` with links at most `η s` and curls at most `η² s`, `0 < s ≤ r`, and every
unitary gauge `u` such that the root averages of `(e^{iY})^u` have trivial transports along the
axial words from every block centre of every level (64), (66), (67), with the two displayed
hypotheses and with average `1` on the coarsest level (81): (1.72) `u` is within `8 d C s` of
`1`; (1.73) its averages on every level `i ≤ K` are within `8 d C s` of `1`; (1.74) the relative
transports (108) of its averages of the level `i + 1` from the centres of the level `i`, along the
axial words, are within `2 d C s L⁻ⁱ` of `1`. With CMP 98 (166)–(167) these are the class
`Λ_k(1, α₃)` of the averages of `u`, `α₃ = 8 d C s` (CMP 99a PDF p. 89), in the averages
`finestGaugeTransformAverage`. BINDERS: `ρ`, `r`, `C` before `N`, `o`, `K`, `η`, `Y`, `s`, `u`. -/
theorem exists_norm_sub_one_le_of_axial_of_curlBall (hL : 2 ≤ L) :
    ∃ ρ > 0, ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N],
    2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
    ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) → ∀ (K : ℕ) (η : ℝ), 0 < η → (L : ℝ) ^ K * η ≤ 1 →
    ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (hY : fieldStar Y = Y) (s : ℝ),
      0 < s → s ≤ r → (∀ l, ‖Y l‖ ≤ η * s) → (∀ p, ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * s) →
    ∀ u : (ι → ZMod (towerSize L N K)) → unitary A,
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j), ∀ q ∈ blockOffsets (ι := ι) L,
        pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField Y hY)) (j + 1))
          (torusBlockCenter L (towerSize L N j) z) (axialWord o q) = 1) →
      (∀ j < K, ∀ c : LatticeLink (ι → ZMod (towerSize L N j)) ι, ∀ t ∈ loopIndex (ι := ι) L,
        ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L N K
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u
              (unitaryField Y hY)) (j + 1))
          (torusBlockCenter L (towerSize L N j) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
            unitary A) : A) - 1‖ < ρ) →
      (∀ j < K, ∀ z : ι → ZMod (towerSize L N j),
        ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
            (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) z) : Aˣ) : A)‖ *
          ‖(((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (j + 1)
            (Unitary.toUnits ∘ u) (torusBlockCenter L (towerSize L N j) z))⁻¹ : Aˣ) : A)‖ ≤
          2) →
      finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
          (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) 0
          (Unitary.toUnits ∘ u) = 1 →
      (∀ x, ‖((u x : unitary A) : A) - 1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s) ∧
      (∀ i ≤ K, ∀ x : ι → ZMod (towerSize L N i),
        ‖((finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
            (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) i
            (Unitary.toUnits ∘ u) x : Aˣ) : A) - 1‖ ≤ 8 * (Fintype.card ι : ℝ) * C * s) ∧
      ∀ i < K, ∀ z : ι → ZMod (towerSize L N i), ∀ q ∈ blockOffsets (ι := ι) L,
        ‖(relTransport (X := ι → ZMod (L * towerSize L N i)) (Pi.single · 1)
            (Unitary.toUnits ∘
              (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) (i + 1))
            (finestGaugeTransformAverage (fun q ↦ {axialWord o q}) L N K
              (fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ)) (i + 1)
              (Unitary.toUnits ∘ u))
            (torusBlockCenter L (towerSize L N i) z) (axialWord o q) : A) - 1‖ ≤
          2 * (Fintype.card ι : ℝ) * C * s * ((L : ℝ)⁻¹) ^ i := by
  obtain ⟨ρ, hρ, r₁, hr₁, C₁, -, HS1⟩ :=
    exists_toUnits_eq_chartGaugeLevel_of_axial_of_curlBall (ι := ι) A L hL
  obtain ⟨r₂, hr₂, C, hC, HA⟩ :=
    exists_norm_chartGaugeLevel_axialWord_sub_one_le_of_curlBall (ι := ι) A L hL
  refine ⟨ρ, hρ, min r₁ r₂, lt_min hr₁ hr₂, C, hC, ?_⟩
  intro N _ hN o ho ho' K η hη hσ Y hY s hs hsr hYl hYc u hax hloop hu h81
  obtain ⟨hid, -⟩ := HS1 N hN o ho ho' K η hη hσ Y hY s hs (hsr.trans (min_le_left _ _)) hYl hYc
    u hax hloop hu h81
  obtain ⟨h72, h73, h74⟩ :=
    HA N hN o ho ho' K η hη hσ Y hY s hs (hsr.trans (min_le_right _ _)) hYl hYc
  have hbg : (fun j ↦ Unitary.toUnits ∘
      (1 : (m : ℕ) → LatticeLink (ι → ZMod (towerSize L N m)) ι → unitary A) j) =
      fun m ↦ (1 : LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ) := by
    funext m l
    simp
  refine ⟨fun x ↦ ?_, fun i hi x ↦ ?_, fun i hi z q hq ↦ ?_⟩
  · have h := (h72 K le_rfl x).2
    rw [← hid, Function.comp_apply, Unitary.val_toUnits_apply] at h
    exact h
  · have h := h73 i hi x
    rw [hbg, ← hid] at h
    exact h
  · have h := h74 i hi z q hq
    rw [hbg, ← hid] at h
    exact h

end LatticeGauge
