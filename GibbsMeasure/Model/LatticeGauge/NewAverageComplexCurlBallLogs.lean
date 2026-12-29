/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform

/-!
# The logarithms read by the continued source chart on the curl-aware ball

T. Bałaban, CMP 98 (1985), 17, (63), (89)–(91), (105), (120)–(122); CMP 99 (1985), 389, (1.17),
(1.23)–(1.26): on the curl-aware ball of AVG-X (`exists_towerNewCoordC_curlBall`, background
`U = exp (i Z₀)` and field `Z` of norm at most `r`), the new averages along the whole tower are
gauge transforms by `exp (-α_j)` of `exp (i W_j)` with `‖W_j‖, ‖α_j‖ = O(L^{K-j} η r)`
(`exists_towerNewAverageUnits_curlBall`), uniformly in the volume, the depth, the background and
the contours. Hence every argument of a logarithm read by the chart — the loops of the block
averages, the relative contour variables of the new averages and the final quotient
`Ū^{K-i}_{new} Ū^{K-i}(U)⁻¹` — is within any prescribed `ρ` of `1` once `r` is small
(`exists_towerNewCoordC_curlBall_logs`). With `ρ` the radius of conjugation covariance of `log`
(`exists_localLog_conj`) these are the smallness hypotheses of the gauge covariance of the chart
(`towerNewCoordC_gaugeTransform_apply`, `towerNewCoordC_eq_unitaryConj_of_eqOn`).

* `exists_towerNewAverageUnits_curlBall`: the tower decomposition on the curl-aware ball, linear
  in the radius (constants ours).
* `norm_mul_sub_one_le_exp_add`: two factors within `e^a - 1`, `e^b - 1` of `1`.
* `exists_towerNewCoordC_curlBall_logs` (**brief item (b)**): for every `ρ > 0` a radius `r` such
  that every loop, every relative contour variable and every quotient read by the chart on the
  ball of radius `r` is within `ρ` of `1`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-- **Two factors near `1`**: if `‖x - 1‖ ≤ e^a - 1` and `‖y - 1‖ ≤ e^b - 1` then
`‖x y - 1‖ ≤ e^{a + b} - 1` (`norm_mul_sub_one_le`). -/
theorem norm_mul_sub_one_le_exp_add {x y : A} {a b : ℝ} (hx : ‖x - 1‖ ≤ Real.exp a - 1)
    (hy : ‖y - 1‖ ≤ Real.exp b - 1) : ‖x * y - 1‖ ≤ Real.exp (a + b) - 1 := by
  refine (norm_mul_sub_one_le x y).trans ?_
  have h₁ : 1 + ‖x - 1‖ ≤ Real.exp a := by linarith
  have h₂ : 1 + ‖y - 1‖ ≤ Real.exp b := by linarith
  have := mul_le_mul h₁ h₂ (by positivity) (Real.exp_pos a).le
  rw [Real.exp_add]
  linarith

variable [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

variable (A L) in
/-- **The tower decomposition on the curl-aware ball, linear in the radius** (CMP 98 (89)–(91),
(120)–(122)): there are `r₀ > 0` and `C`, depending on `d`, `L ≥ 2` and `A` only, such that for
every choice of contours, every volume with `2 (R + 1) ≤ L N`, every depth `K`, every fine
spacing `η` with `L^K η ≤ 1`, every `0 < r ≤ r₀`, every Hermitian background `Z₀` and every field
`Z` of the curl-aware ball of radius `r`, there are fields `W₀ j`, `W j` of the levels with links
at most `L^{K-j} η C r` such that the background tower is `exp (i W₀ j)` and the new averages of
`exp (i Z) U`, `U = exp (i Z₀)`, are the gauge transforms by `exp (-α_j)` of `exp (i W j)`, with
`‖α_j‖ ≤ C L^{K-j} η C r`. Constants ours. -/
theorem exists_towerNewAverageUnits_curlBall [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r₀ > 0, ∃ C ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη), ‖Z‖ ≤ r →
      ∃ W₀ W : (j : ℕ) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A,
        (∀ j ≤ K, ∀ l, ‖W₀ j l‖ ≤ (L : ℝ) ^ (K - j) * η * (C * r)) ∧
        (∀ j ≤ K, ∀ l, ‖W j l‖ ≤ (L : ℝ) ^ (K - j) * η * (C * r)) ∧
        ∀ j ≤ K,
          Unitary.toUnits ∘ levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) j =
            expField (W₀ j) ∧
          ∃ α : (ι → ZMod (towerSize L N j)) → A,
            (∀ z, ‖α z‖ ≤ C * ((L : ℝ) ^ (K - j) * η) * (C * r)) ∧
            towerNewAverageUnits F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
                (expField (ScaledSup.toFun Z) *
                  (Unitary.toUnits ∘ unitaryField (ScaledSup.toFun Z₀) hZ₀)) j =
              gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
                (fun z ↦ (expUnit (α z))⁻¹) (expField (W j)) := by
  obtain ⟨ρC, hρC, CC, hCC, hcb⟩ := exists_curlBall_mulChart (ι := ι) A
  obtain ⟨ρB, hρB, CB, hCB, ρB₁, hρB₁, hanB, hmc⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨rS, hrS, CS, hCS, hS⟩ := exists_norm_levelLogCN_le (ι := ι) A L hL
  obtain ⟨τT, hτT, CT, hCT, hT⟩ := exists_towerNewAverageUnits_gaugeTransform (ι := ι) A L hL
  set r₀ : ℝ := min (min ρC ρB) (min (1 / (4 * CC + 1)) (min (rS / 3) (τT / (3 * CS + 1))))
    with hr₀
  have hr₀0 : 0 < r₀ := lt_min (lt_min hρC hρB)
    (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  refine ⟨r₀, hr₀0, 3 * CS + CT + 1, by positivity,
    fun F hF N K _ η hη hN hσ r hr0 hrr₀ Z₀ hZ₀ hZ₀r Z hZr ↦ ?_⟩
  have hrC : r ≤ ρC := hrr₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrB : r ≤ ρB := hrr₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrCC : (4 * CC + 1) * r ≤ 1 := by
    have h : r ≤ 1 / (4 * CC + 1) := hrr₀.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have hrS' : 3 * r ≤ rS := by
    have h : r ≤ rS / 3 :=
      hrr₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hrT : (3 * CS + 1) * r ≤ τT := by
    have h : r ≤ τT / (3 * CS + 1) :=
      hrr₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  set t : ℝ := CS * (3 * r) with ht
  have ht0 : 0 ≤ t := by positivity
  have htT : t ≤ τT := by
    have : t ≤ (3 * CS + 1) * r := by rw [ht]; nlinarith
    linarith
  have htC : t ≤ (3 * CS + CT + 1) * r := by rw [ht]; nlinarith
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hη1 : η ≤ 1 := (le_mul_of_one_le_left hη.le (one_le_pow₀ hL1)).trans hσ
  obtain ⟨-, hY⟩ := hcb (towerSize L N K) η hη hη1 Z₀ Z r r hZ₀r hZr hrC hrC
  obtain ⟨hZ₀l, hZ₀c⟩ := (CurlNorm.norm_le_iff hr0.le).1 hZ₀r
  obtain ⟨hZl, -⟩ := (CurlNorm.norm_le_iff hr0.le).1 hZr
  have hY3 : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)
      (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun Z))‖ ≤ 3 * r := by
    refine hY.trans ?_
    have := mul_le_mul_of_nonneg_right (show 4 * CC * r ≤ 1 by linarith) hr0.le
    linarith
  obtain ⟨hYl, hYc⟩ := (CurlNorm.norm_le_iff (show (0 : ℝ) ≤ 3 * r by positivity)).1 hY3
  set Z₀f := ScaledSup.toFun Z₀ with hZ₀f
  set Zf := ScaledSup.toFun Z with hZf
  set Y := mulChart Z₀f Zf with hYdef
  set U := unitaryField Z₀f hZ₀ with hUdef
  have hYl' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖Y l‖ ≤ η * (3 * r) := by
    have h := hYl l
    rw [mul_comm]; exact h
  have hYc' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) Y p‖ ≤ η ^ 2 * (3 * r) := by
    have h := hYc p
    rw [mul_comm]; exact h
  have hZ₀l' (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : ‖Z₀f l‖ ≤ η * (3 * r) := by
    have h : ‖Z₀f l‖ ≤ r * η := hZ₀l l
    exact h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (show r ≤ 3 * r by linarith)
      hη.le) (mul_comm _ _))
  have hZ₀c' (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      ‖curlC (Pi.single · 1) Z₀f p‖ ≤ η ^ 2 * (3 * r) := by
    have h : ‖curlC (Pi.single · 1) Z₀f p‖ ≤ r * η ^ 2 := hZ₀c p
    exact h.trans (le_of_le_of_eq (mul_le_mul_of_nonneg_right (show r ≤ 3 * r by linarith)
      (sq_nonneg η)) (mul_comm _ _))
  have hlev (X : LatticeLink (ι → ZMod (towerSize L N K)) ι → A)
      (hXl : ∀ l, ‖X l‖ ≤ η * (3 * r)) (hXc : ∀ p, ‖curlC (Pi.single · 1) X p‖ ≤ η ^ 2 * (3 * r))
      (j : ℕ) (hj : j ≤ K) (l : LatticeLink (ι → ZMod (towerSize L N j)) ι) :
      ‖levelLogCN A L N K X j l‖ ≤ (L : ℝ) ^ (K - j) * η * t :=
    hS N hN K η hη hσ X (3 * r) (by positivity) hrS' hXl hXc j hj l
  have hU' : Unitary.toUnits ∘ U = expField (levelLogCN A L N K Z₀f K) := by
    rw [levelLogCN_self]; exact toUnits_comp_unitaryField Z₀f hZ₀
  have hGan (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) : AnalyticAt ℂ
      (fun Z' ↦ ((expField Z' * (Unitary.toUnits ∘ U)) l : A)) Zf := by
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply]
    exact (AnalyticAt.comp (exp_analytic (𝕂 := ℂ) _)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink
        (ι → ZMod (towerSize L N K)) ι ↦ A) l).analyticAt Zf).fun_const_smul).mul
          analyticAt_const
  have hGZ : expField Zf * (Unitary.toUnits ∘ U) = expField (levelLogCN A L N K Y K) := by
    rw [levelLogCN_self]
    funext l
    refine Units.ext ?_
    have hZ₀B : ‖Z₀f l‖ ≤ ρB := (hZ₀l l).trans ((mul_le_of_le_one_right hr0.le hη1).trans hrB)
    have hZB : ‖Zf l‖ ≤ ρB := (hZl l).trans ((mul_le_of_le_one_right hr0.le hη1).trans hrB)
    simp only [Pi.mul_apply, Units.val_mul, coe_expField, Function.comp_apply,
      Unitary.val_toUnits_apply, hUdef, coe_unitaryField]
    exact ((hmc Z₀f Zf l hZ₀B hZB).2.1).symm
  have hTall := hT F hF N K η t hη.le hσ ht0 htT U
    (levelLogCN A L N K Z₀f) (levelLogCN A L N K Y) hU' (fun j hj ↦ levelLogCN_of_lt Z₀f hj)
    (fun j hj ↦ levelLogCN_of_lt Y hj) (hlev Z₀f hZ₀l' hZ₀c') (hlev Y hYl' hYc')
    (fun Z' ↦ expField Z' * (Unitary.toUnits ∘ U)) Zf hGan hGZ
  have hpos (j : ℕ) : 0 ≤ (L : ℝ) ^ (K - j) * η := by positivity
  refine ⟨levelLogCN A L N K Z₀f, levelLogCN A L N K Y, fun j hj l ↦ ?_, fun j hj l ↦ ?_,
    fun j hj ↦ ?_⟩
  · exact (hlev Z₀f hZ₀l' hZ₀c' j hj l).trans (mul_le_mul_of_nonneg_left htC (hpos j))
  · exact (hlev Y hYl' hYc' j hj l).trans (mul_le_mul_of_nonneg_left htC (hpos j))
  · obtain ⟨hbg, ⟨α, hα, hdec⟩, -⟩ := hTall j hj
    refine ⟨hbg, α, fun z ↦ (hα z).trans ?_, ?_⟩
    · have hCT' : CT ≤ 3 * CS + CT + 1 := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right hCT' (hpos j)) htC ht0
        (mul_nonneg (by positivity) (hpos j))
    · rw [hGZ]
      exact hdec

variable (A L) in
/-- **The logarithms read by the continued source chart on the curl-aware ball are near `1`**
(brief item (b); CMP 98 (63), (89)–(91), (105); CMP 99 (1985), 389, (1.17)–(1.26)): for every
`ρ > 0` there is `r > 0`, depending on `d`, `L ≥ 2`, `A` and `ρ` only, such that for every choice
of contours, volume with `2 (R + 1) ≤ L N`, depth `K`, fine spacing `η` with `L^K η ≤ 1`,
Hermitian background `Z₀` and field `Z` of the curl-aware ball of radius `r` (`U = exp (i Z₀)`):
every loop of the block averages and every relative contour variable read by one step of the new
averages of `exp (i Z) U` at every level `j < K`, and the quotient `Ū^{K-i}_{new} Ū^{K-i}(U)⁻¹` on
every link of every level `i ≤ K`, are within `ρ` of `1`
(`exists_towerNewAverageUnits_curlBall`). With `ρ` from `exists_localLog_conj` these are the
hypotheses `hsmall`, `hq` of `towerNewCoordC_eq_unitaryConj_of_eqOn` at `(U, Z)`. -/
theorem exists_towerNewCoordC_curlBall_logs [FiniteDimensional ℂ A] (hL : 2 ≤ L) {ρ : ℝ}
    (hρ : 0 < ρ) :
    ∃ r > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη), ‖Z‖ ≤ r →
      (∀ j < K, ∀ c' : LatticeLink (ι → ZMod (towerSize L N j)) ι,
        (∀ t ∈ loopIndex (ι := ι) L,
          ‖((pathHolonomy (Pi.single · 1)
            (towerNewAverageUnits F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
              (expField (ScaledSup.toFun Z) *
                (Unitary.toUnits ∘ unitaryField (ScaledSup.toFun Z₀) hZ₀)) (j + 1))
            (torusBlockCenter L (towerSize L N j) c'.site)
            (blockLoopWord L c'.dir t.2.1 t.2.2) : Aˣ) : A) - 1‖ < ρ) ∧
        ∀ z, ∀ n ∈ blockOffsets L, ∀ Γ ∈ F n,
          ‖((pathHolonomy (Pi.single · 1)
              (towerNewAverageUnits F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
                (expField (ScaledSup.toFun Z) *
                  (Unitary.toUnits ∘ unitaryField (ScaledSup.toFun Z₀) hZ₀)) (j + 1))
              (torusBlockCenter L (towerSize L N j) z) Γ *
            (pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘
              levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) (j + 1))
              (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖ < ρ) ∧
      ∀ i ≤ K, ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        ‖(towerNewAverageUnits F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
            (expField (ScaledSup.toFun Z) *
              (Unitary.toUnits ∘ unitaryField (ScaledSup.toFun Z₀) hZ₀)) i c : A) *
          (((levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) i c)⁻¹ :
            unitary A) : A) - 1‖ < ρ := by
  obtain ⟨r₀, hr₀, C, hC, H⟩ := exists_towerNewAverageUnits_curlBall (ι := ι) A L hL
  set Rl : ℝ := 2 * Fintype.card ι * L + 2 * L with hRl
  set Λ : ℝ := 2 * C * C + 2 * (Rl + 1) * C with hΛ
  obtain ⟨x₀, hx₀, hx₀ρ⟩ := exists_pos_lt_of_continuous
    (f := fun x ↦ Real.exp (Λ * x) - 1) (by fun_prop) (by simp) hρ
  refine ⟨min r₀ x₀, lt_min hr₀ hx₀, fun F hF N K _ η hη hN hσ Z₀ hZ₀ hZ₀r Z hZr ↦ ?_⟩
  have hr0 : 0 < min r₀ x₀ := lt_min hr₀ hx₀
  obtain ⟨W₀, W, hW₀, hW, hdec⟩ :=
    H F hF N K η hη hN hσ (min r₀ x₀) hr0 (min_le_left _ _) Z₀ hZ₀ hZ₀r Z hZr
  set r := min r₀ x₀ with hr
  have hRl0 : 0 ≤ Rl := by positivity
  have hΛ0 : 0 ≤ Λ := by positivity
  have hexp (a b : ℝ) (h : a ≤ b) : Real.exp a - 1 ≤ Real.exp b - 1 := by
    linarith [Real.exp_le_exp.2 h]
  have hfin : Real.exp (Λ * r) - 1 < ρ :=
    (hexp _ _ (mul_le_mul_of_nonneg_left (min_le_right _ _) hΛ0)).trans_lt hx₀ρ
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hσj (j : ℕ) (hj : j ≤ K) : (L : ℝ) ^ (K - j) * η ≤ 1 :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 (Nat.sub_le K j)) hη.le).trans hσ
  have hCr : 0 ≤ C * r := by positivity
  have hWb (j : ℕ) (hj : j ≤ K) (l) : ‖W j l‖ ≤ C * r :=
    (hW j hj l).trans (mul_le_of_le_one_left hCr (hσj j hj))
  have hW₀b (j : ℕ) (hj : j ≤ K) (l) : ‖W₀ j l‖ ≤ C * r :=
    (hW₀ j hj l).trans (mul_le_of_le_one_left hCr (hσj j hj))
  have hαb (j : ℕ) (hj : j ≤ K) {α : (ι → ZMod (towerSize L N j)) → A}
      (hα : ∀ z, ‖α z‖ ≤ C * ((L : ℝ) ^ (K - j) * η) * (C * r)) (z) : ‖α z‖ ≤ C * (C * r) :=
    (hα z).trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC (hσj j hj)) hCr)
  have hexpα (a : A) (h : ‖a‖ ≤ C * (C * r)) :
      ‖NormedSpace.exp a - 1‖ ≤ Real.exp (C * (C * r)) - 1 :=
    (NormedSpace.norm_exp_sub_one_le a).trans (hexp _ _ h)
  have hhol (j : ℕ) (hj : j ≤ K) (x) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ Rl) :
      ‖((pathHolonomy (Pi.single · 1) (expField (W j)) x w : Aˣ) : A) - 1‖ ≤
        Real.exp (Rl * (C * r)) - 1 :=
    (norm_pathHolonomy_expField_sub_one_le _ _ _ _ (hWb j hj)).trans
      (hexp _ _ (mul_le_mul_of_nonneg_right hw hCr))
  have hhol₀ (j : ℕ) (hj : j ≤ K) (x) (w : List (ι × Bool)) (hw : (w.length : ℝ) ≤ Rl) :
      ‖((pathHolonomy (Pi.single · 1) (expField (W₀ j)) x w : Aˣ) : A) - 1‖ ≤
        Real.exp (Rl * (C * r)) - 1 :=
    (norm_pathHolonomy_expField_sub_one_le _ _ _ _ (hW₀b j hj)).trans
      (hexp _ _ (mul_le_mul_of_nonneg_right hw hCr))
  refine ⟨fun j hj c' ↦ ⟨fun t ht ↦ ?_, fun z n hn Γ hΓ ↦ ?_⟩, fun i hi c ↦ ?_⟩
  · obtain ⟨-, α, hα, hd⟩ := hdec (j + 1) hj
    obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
    have hlen : ((blockLoopWord L c'.dir t.2.1 t.2.2).length : ℝ) ≤ Rl := by
      have h := Abelian.length_blockLoopWord_le hn hΓ hΓ' c'.dir
      rw [hRl]
      exact_mod_cast h
    have hg := pathHolonomy_gaugeTransform (X := ι → ZMod (towerSize L N (j + 1)))
      (e := (Pi.single · 1)) (expField (W (j + 1))) (fun z ↦ (expUnit (α z))⁻¹)
      (torusBlockCenter L (towerSize L N j) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2)
    rw [hd]
    refine (congrArg (fun V : Aˣ ↦ ‖(V : A) - 1‖) hg).trans_lt ?_
    simp only [Units.val_mul, inv_inv, coe_expUnit_inv, coe_expUnit]
    have h₁ := hexpα _ ((norm_neg _).trans_le
      (hαb (j + 1) hj hα (torusBlockCenter L (towerSize L N j) c'.site)))
    have h₂ := hhol (j + 1) hj (torusBlockCenter L (towerSize L N j) c'.site) _ hlen
    have h₃ := hexpα _ (hαb (j + 1) hj hα (pathEnd (Pi.single · 1)
      (torusBlockCenter L (towerSize L N j) c'.site) (blockLoopWord L c'.dir t.2.1 t.2.2)))
    refine (norm_mul_sub_one_le_exp_add (norm_mul_sub_one_le_exp_add h₁ h₂) h₃).trans_lt
      ((hexp _ _ ?_).trans_lt hfin)
    nlinarith
  · obtain ⟨hbg, α, hα, hd⟩ := hdec (j + 1) hj
    have hlen : (Γ.length : ℝ) ≤ Rl := by
      have h := length_le_of_mem_contourFamily hn ((hF n).2 hΓ)
      have h' : (Γ.length : ℝ) ≤ Fintype.card ι * L := by exact_mod_cast h
      have : (Fintype.card ι : ℝ) * L ≤ Rl := by
        rw [hRl]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
      linarith
    have hg := pathHolonomy_gaugeTransform (X := ι → ZMod (towerSize L N (j + 1)))
      (e := (Pi.single · 1)) (expField (W (j + 1))) (fun z ↦ (expUnit (α z))⁻¹)
      (torusBlockCenter L (towerSize L N j) z) Γ
    rw [Units.val_mul, hd]
    refine (congrArg (fun V : Aˣ ↦ ‖(V : A) * (((pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘
        levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) (j + 1))
        (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖) hg).trans_lt ?_
    simp only [Units.val_mul, inv_inv, coe_expUnit_inv, coe_expUnit]
    have h₁ := hexpα _ ((norm_neg _).trans_le
      (hαb (j + 1) hj hα (torusBlockCenter L (towerSize L N j) z)))
    have h₂ := hhol (j + 1) hj (torusBlockCenter L (towerSize L N j) z) _ hlen
    have h₃ := hexpα _ (hαb (j + 1) hj hα (pathEnd (Pi.single · 1)
      (torusBlockCenter L (towerSize L N j) z) Γ))
    have h₄ : ‖(((pathHolonomy (Pi.single · 1) (Unitary.toUnits ∘
        levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) (j + 1))
        (torusBlockCenter L (towerSize L N j) z) Γ)⁻¹ : Aˣ) : A) - 1‖ ≤
          Real.exp (Rl * (C * r)) - 1 := by
      have hm := map_pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (e := (Pi.single · 1))
        (levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) (j + 1)) Unitary.toUnits
        (torusBlockCenter L (towerSize L N j) z) Γ
      have hb := congrArg (fun V ↦ pathHolonomy (X := ι → ZMod (towerSize L N (j + 1)))
        (Pi.single · 1) V (torusBlockCenter L (towerSize L N j) z) Γ) hbg
      calc _ = ‖((pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (Pi.single · 1)
            (levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) (j + 1))
            (torusBlockCenter L (towerSize L N j) z) Γ : unitary A) : A) - 1‖ := by
            rw [← hm, Unitary.val_inv_toUnits_apply, CStarRing.norm_coe_unitary_inv_sub_one]
        _ = ‖((pathHolonomy (X := ι → ZMod (towerSize L N (j + 1))) (Pi.single · 1)
            (expField (W₀ (j + 1))) (torusBlockCenter L (towerSize L N j) z) Γ : Aˣ) : A) -
              1‖ := by
            rw [← hb, ← hm, Unitary.val_toUnits_apply]
        _ ≤ _ := hhol₀ (j + 1) hj _ _ hlen
    refine (norm_mul_sub_one_le_exp_add (norm_mul_sub_one_le_exp_add
      (norm_mul_sub_one_le_exp_add h₁ h₂) h₃) h₄).trans_lt ((hexp _ _ ?_).trans_lt hfin)
    nlinarith
  · obtain ⟨hbg, α, hα, hd⟩ := hdec i hi
    have e : (((levelFieldN A L N K (unitaryField (ScaledSup.toFun Z₀) hZ₀) i c)⁻¹ :
        unitary A) : A) = (((expField (W₀ i) c)⁻¹ : Aˣ) : A) :=
      (Unitary.val_inv_toUnits_apply _).symm.trans
        (congrArg (fun u : Aˣ ↦ ((u⁻¹ : Aˣ) : A)) (congrFun hbg c))
    rw [e, hd, gaugeTransform_apply, inv_inv]
    simp only [Units.val_mul, coe_expUnit_inv, coe_expUnit, coe_expField, coe_expField_inv]
    refine (norm_exp_mul_exp_mul_exp_mul_exp_sub_one_le _ _ _ _).trans_lt
      ((hexp _ _ ?_).trans_lt hfin)
    have hI (a : A) : ‖I • a‖ = ‖a‖ := by rw [norm_smul, Complex.norm_I, one_mul]
    rw [norm_neg, norm_neg, hI, hI]
    have h₁ := hαb i hi hα c.site
    have h₂ := hWb i hi c
    have h₃ := hαb i hi hα (c.target (Pi.single · 1))
    have h₄ := hW₀b i hi c
    nlinarith

end LatticeGauge
