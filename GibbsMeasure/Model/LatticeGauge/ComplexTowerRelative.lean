/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRemainder
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.LinearizingBackground
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.LocalLogMul
public import GibbsMeasure.Mathlib.Analysis.Normed.Module.ScaledSupAnalytic

/-!
# The relative `k`-step average at a background, on the curl-aware ball (AVG-X)

T. Bałaban, CMP 99 (1985), 75, (1.20) and (1.56); CMP 98 (1985), Proposition 4, (134)–(135),
and Proposition 7 (uniformity in the background): the relative averaged variables
`Ũ′ᵏ = (U′U₀)‾ᵏ (Ū₀ᵏ)⁻¹` of a configuration `U′U₀` at a background `U₀`, in logarithmic
coordinates, `Q_k(U₀, ·)`, are analytic with a linear part bounded and a quadratic remainder,
uniformly in the depth `k` and the volume. Here in Bałaban's multiplicative chart
(`mulChart`, `U′U₀ = exp (i W) exp (i Z₀)`), on the curl-aware ball (`torusCurlScaling`, research
note RS6 (3.1); obligation AVG-X of RS14, (5.5)–(5.6)), on the whole torus.

* `exists_norm_mulChart_sub_sub_le`: the chart to second order, `‖mulChart Z₀ B - B - Z₀‖ ≤
  C ‖B‖ ‖Z₀‖` link by link (`NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le`), with
  `mulChart Z₀ 0 = Z₀` and `mulChart (-V) V = 0` near `0`.
* `exists_curlBall_mulChart`: the chart maps the curl-aware balls of radii `r₀`, `r` into the
  ball of radius `r₀ + r + 4 C r₀ r`, analytically in `B`.
* `relativeIterCoarseLogC A L N k Z₀ W`: the relative `k`-step average
  `-i log ((exp (i W) U₀)‾ᵏ (Ū₀ᵏ)⁻¹)`, `U₀ = exp (i Z₀)`.
* `exists_relativeIterCoarseLogC_curlBall` (**AVG-X on the whole torus**): there are `r > 0`, `C`
  depending on `d`, `L ≥ 2`, `A` only such that for every `N`, `k`, `η` with `L^k η ≤ 1` and
  `‖Z₀‖_η, ‖W‖_η ≤ r`: the relative average vanishes at `0`, is analytic at `W`, is the relative
  coarse field, and `‖Q_k(Z₀, W)‖_σ ≤ C ‖W‖_η`, `‖Q_k(Z₀, W) - Q_k(Z₀, ·)′(0) W‖_σ ≤ C ‖W‖_η²`,
  `σ = L^k η`. `A` is finite-dimensional (the curl-aware norm and the supremum norm then define
  the same topology).

**Proof.** The relative average is the composite of the fine chart `mulChart Z₀`, the `k`-step
average `iterCoarseLogC` and the coarse chart `mulChart (-Q_k Z₀)`. On the ball of radius `s` the
fine chart lands in the ball of radius `2 s` (`exists_curlBall_mulChart`), the `k`-step average
maps it into the coarse ball of radius `4 C_Q s` (CMP 98 Proposition 4 on the curl-aware ball,
`exists_iterCoarseLogC_curlBall`, at the flat background), and the coarse chart into a ball of
radius `M_F = O(s)`; the composite is analytic there. The estimates are the Cauchy estimates
between the curl-aware norms (`ScaledSup.norm_ofFun_le_of_analyticAt`), so `C = O(M_F / s)` is
independent of `k`, `N`, `η`.

**Reading.** CMP 99a (1.20) defines the relative variables as `(U′U₀)‾ⁿ (Ū₀ⁿ)⁻¹`, which is the
object here; CMP 98 (89), (120)–(121) averages them after the relative gauge transformation by
`g(y) = (R₀,y V₁)‾` at both ends of the coarse link, `g(c₋)⁻¹ Ũ′_c R(V̄₀ c) g(c₊)`. On the
averaged relative axial gauge `g = 1` (`exists_contourAverage_localLog_relative_eq_zero`), so
the two are the same object on the gauge slice where Bałaban uses them. The averaging is the
carrier's double-contour average (`coarseLogC`), the `U(n)` form; the `SU(n)` tower is
`exp (i iterCoarseLogC)` on small fields (`exists_levelAverage_specialUnitaryField`). The domain
form (layer scales on nested `Ω_j`) is not in this file.
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

/-! ### Bałaban's chart to second order -/

section MulChart

omit [Fintype ι] [LinearOrder ι] in
variable (A) in
/-- **Bałaban's chart to second order**: there are `ρ > 0`, `C` and a ball about `1` of
analyticity of the logarithm, depending on `A` only, such that for `‖Z₀ l‖, ‖B l‖ ≤ ρ` the product
`exp (i B l) exp (i Z₀ l)` lies in that ball, `exp (i mulChart Z₀ B l) = exp (i B l) exp (i Z₀ l)`,
`‖mulChart Z₀ B l - B l - Z₀ l‖ ≤ C ‖B l‖ ‖Z₀ l‖`, and `mulChart Z₀ 0 l = Z₀ l`. -/
theorem exists_norm_mulChart_sub_sub_le : ∃ ρ > 0, ∃ C ≥ 0, ∃ ρ₁ > 0,
    AnalyticOnNhd ℂ (NormedSpace.localLog ℂ A) (ball 1 ρ₁) ∧
    ∀ {Y : Type*} (Z₀ B : Y → A) (l : Y), ‖Z₀ l‖ ≤ ρ → ‖B l‖ ≤ ρ →
      ‖NormedSpace.exp (I • B l) * NormedSpace.exp (I • Z₀ l) - 1‖ < ρ₁ ∧
      NormedSpace.exp (I • mulChart Z₀ B l) =
        NormedSpace.exp (I • B l) * NormedSpace.exp (I • Z₀ l) ∧
      ‖mulChart Z₀ B l - B l - Z₀ l‖ ≤ C * ‖B l‖ * ‖Z₀ l‖ ∧ mulChart Z₀ 0 l = Z₀ l := by
  obtain ⟨ρ, hρ, C, hC, ρ₁, hρ₁, han, h⟩ :=
    NormedSpace.exists_norm_localLog_exp_mul_exp_sub_le A
  have hI (a : A) : ‖I • a‖ = ‖a‖ := by rw [norm_smul, Complex.norm_I, one_mul]
  refine ⟨ρ, hρ, C, hC, ρ₁, hρ₁, han, fun {Y} Z₀ B l hZ hB ↦ ?_⟩
  have key (B : Y → A) (hB : ‖B l‖ ≤ ρ) :
      ‖NormedSpace.exp (I • B l) * NormedSpace.exp (I • Z₀ l) - 1‖ < ρ₁ ∧
      NormedSpace.exp (I • mulChart Z₀ B l) =
        NormedSpace.exp (I • B l) * NormedSpace.exp (I • Z₀ l) ∧
      ‖mulChart Z₀ B l - B l - Z₀ l‖ ≤ C * ‖B l‖ * ‖Z₀ l‖ := by
    have hB' : ‖I • B l‖ ≤ ρ := by rwa [hI]
    have hZ' : ‖I • Z₀ l‖ ≤ ρ := by rwa [hI]
    obtain ⟨h₁, h₂, h₃⟩ := h _ _ hB' hZ'
    refine ⟨h₁, exp_I_smul_mulChart h₂, ?_⟩
    have e : mulChart Z₀ B l - B l - Z₀ l = -(I • (NormedSpace.localLog ℂ A
        (NormedSpace.exp (I • B l) * NormedSpace.exp (I • Z₀ l)) - I • B l - I • Z₀ l)) := by
      simp only [mulChart, smul_sub, smul_smul, I_mul_I, neg_smul, one_smul]
      abel
    rw [e, norm_neg, hI]
    calc _ ≤ C * ‖I • B l‖ * ‖I • Z₀ l‖ := h₃
      _ = C * ‖B l‖ * ‖Z₀ l‖ := by rw [hI, hI]
  refine ⟨(key B hB).1, (key B hB).2.1, (key B hB).2.2, ?_⟩
  have h0 := (key 0 (by simpa using hρ.le)).2.2
  simp only [Pi.zero_apply, norm_zero, mul_zero, zero_mul, sub_zero] at h0
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart of a field at its own opposite** is `0`: `log (exp (i V) exp (-i V)) = 0`. -/
theorem mulChart_neg_self {Y : Type*} (V : Y → A) : mulChart (-V) V = 0 := by
  funext l
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  have e : NormedSpace.exp (I • V l) * NormedSpace.exp (I • (-V) l) = 1 := by
    rw [Pi.neg_apply, smul_neg, ← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_right),
      add_neg_cancel, NormedSpace.exp_zero]
  simp only [mulChart, e, (NormedSpace.localLog_spec ℂ A).2.1, smul_zero, neg_zero,
    Pi.zero_apply]

end MulChart

/-! ### The chart on the curl-aware balls -/

section CurlBall

variable (A) in
/-- **Bałaban's chart on the curl-aware balls**: there are `ρ > 0` and `C`, depending on `A` only,
such that on every torus at every spacing `η ≤ 1`, for `‖Z₀‖_η ≤ r₀ ≤ ρ` and `‖B‖_η ≤ r ≤ ρ`, the
chart `mulChart Z₀` is analytic at `B` and `‖mulChart Z₀ B‖_η ≤ r₀ + r + 4 C r₀ r`. -/
theorem exists_curlBall_mulChart : ∃ ρ > 0, ∃ C ≥ 0,
    ∀ (M : ℕ) [NeZero M] (η : ℝ) (hη : 0 < η), η ≤ 1 →
    ∀ (Z₀ B : ScaledSup (torusCurlScaling (ι := ι) A M η hη)) (r₀ r : ℝ), ‖Z₀‖ ≤ r₀ → ‖B‖ ≤ r →
      r₀ ≤ ρ → r ≤ ρ →
      AnalyticAt ℂ (mulChart (ScaledSup.toFun Z₀)) (ScaledSup.toFun B) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A M η hη)
        (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun B))‖ ≤ r₀ + r + 4 * C * r₀ * r := by
  obtain ⟨ρ, hρ, C, hC, ρ₁, hρ₁, han, h⟩ := exists_norm_mulChart_sub_sub_le A
  refine ⟨ρ, hρ, C, hC, fun M _ η hη hη1 Z₀ B r₀ r hZ hB hr₀ hr ↦ ?_⟩
  have hr₀0 : 0 ≤ r₀ := (norm_nonneg _).trans hZ
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hB
  obtain ⟨hZl, hZc⟩ := (CurlNorm.norm_le_iff hr₀0).1 hZ
  obtain ⟨hBl, hBc⟩ := (CurlNorm.norm_le_iff hr0).1 hB
  set z := ScaledSup.toFun Z₀ with hz
  set b := ScaledSup.toFun B with hb
  have hzl (l : LatticeLink (ι → ZMod M) ι) : ‖z l‖ ≤ r₀ * η := hZl l
  have hbl (l : LatticeLink (ι → ZMod M) ι) : ‖b l‖ ≤ r * η := hBl l
  have hzρ (l : LatticeLink (ι → ZMod M) ι) : ‖z l‖ ≤ ρ :=
    (hzl l).trans ((mul_le_of_le_one_right hr₀0 hη1).trans hr₀)
  have hbρ (l : LatticeLink (ι → ZMod M) ι) : ‖b l‖ ≤ ρ :=
    (hbl l).trans ((mul_le_of_le_one_right hr0 hη1).trans hr)
  -- the defect of the chart on a link
  set D : LatticeLink (ι → ZMod M) ι → A := fun l ↦ mulChart z b l - b l - z l with hD
  have hDl (l : LatticeLink (ι → ZMod M) ι) : ‖D l‖ ≤ C * r₀ * r * η ^ 2 := by
    refine ((h z b l (hzρ l) (hbρ l)).2.2.1).trans ?_
    calc C * ‖b l‖ * ‖z l‖ ≤ C * (r * η) * (r₀ * η) := by
          gcongr
          · exact hbl l
          · exact hzl l
      _ = C * r₀ * r * η ^ 2 := by ring
  have hη2 : η ^ 2 ≤ η := by nlinarith
  constructor
  · have hjoint := analyticAt_mulChart (Y := LatticeLink (ι → ZMod M) ι) han (p := (z, b))
      (fun l ↦ (h z b l (hzρ l) (hbρ l)).1)
    exact AnalyticAt.comp (f := fun B' ↦ (z, B')) hjoint
      (AnalyticAt.prod analyticAt_const analyticAt_id)
  · have hCr : 0 ≤ C * r₀ * r := by positivity
    refine (CurlNorm.norm_le_iff (by positivity)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
    · change ‖mulChart z b l‖ ≤ (r₀ + r + 4 * C * r₀ * r) * η
      have e : mulChart z b l = D l + b l + z l := by simp only [hD]; abel
      rw [e]
      have h1 := norm_add_le (D l + b l) (z l)
      have h1' := norm_add_le (D l) (b l)
      have h2 : C * r₀ * r * η ^ 2 ≤ 4 * C * r₀ * r * η := by nlinarith
      nlinarith [hDl l, hbl l, hzl l]
    · change ‖curlC (Pi.single · 1) (mulChart z b) p‖ ≤ (r₀ + r + 4 * C * r₀ * r) * η ^ 2
      have e : curlC (Pi.single · 1) (mulChart z b) p = curlC (Pi.single · 1) b p +
          curlC (Pi.single · 1) z p + (D ⟨p.site, p.dir1⟩ +
            D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ - D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
            D ⟨p.site, p.dir2⟩) := by
        simp only [curlC_eq_sub, hD]
        abel
      rw [e]
      have hzc : ‖curlC (Pi.single · 1) z p‖ ≤ r₀ * η ^ 2 := hZc p
      have hbc : ‖curlC (Pi.single · 1) b p‖ ≤ r * η ^ 2 := hBc p
      have hd : ‖D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - D ⟨p.site, p.dir2⟩‖ ≤
            4 * (C * r₀ * r * η ^ 2) := by
        have n1 := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩) (D ⟨p.site, p.dir2⟩)
        have n2 := norm_sub_le (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
          (D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩)
        have n3 := norm_add_le (D ⟨p.site, p.dir1⟩) (D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩)
        linarith [hDl ⟨p.site, p.dir1⟩, hDl ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
          hDl ⟨p.site + Pi.single p.dir2 1, p.dir1⟩, hDl ⟨p.site, p.dir2⟩]
      have h1 := norm_add_le (curlC (Pi.single · 1) b p + curlC (Pi.single · 1) z p)
        (D ⟨p.site, p.dir1⟩ + D ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          D ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - D ⟨p.site, p.dir2⟩)
      have h2 := norm_add_le (curlC (Pi.single · 1) b p) (curlC (Pi.single · 1) z p)
      nlinarith

end CurlBall

/-! ### The relative average -/

section Relative

variable {L N : ℕ}

variable (A L N) in
/-- **The relative `k`-step average at a background** (CMP 99 (1985), 75, (1.20), the relative
variables `Ũ′ᵏ = (U′U₀)‾ᵏ (Ū₀ᵏ)⁻¹`; CMP 98 `Q_k(U₀, ·)`, in Bałaban's chart): at the background
`U₀ = exp (i Z₀)` and `U′ = exp (i W)`, the generator `-i log ((exp (i W) U₀)‾ᵏ (Ū₀ᵏ)⁻¹)` of the
coarse relative field, link by link, the averages `Ū` in logarithmic coordinates
(`iterCoarseLogC`, the configuration `exp (i W) U₀` in the chart `mulChart Z₀ W`). -/
noncomputable def relativeIterCoarseLogC (k : ℕ)
    (Z₀ W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) : LatticeLink (ι → ZMod N) ι → A :=
  mulChart (-iterCoarseLogC A L N k Z₀) (iterCoarseLogC A L N k (mulChart Z₀ W))

variable [NeZero L]

variable (A L) in
/-- **AVG-X on the whole torus: the relative average at a background, uniformly in the depth**
(CMP 98 Propositions 4 and 7, CMP 99a (1.56), on the curl-aware ball). There are `r > 0` and `C`,
depending on `d`, `L ≥ 2` and `A` only, such that for every `N`, `k`, `η` with `L^k η ≤ 1` and all
backgrounds `Z₀` and relative fields `W` of the `η`-ball of radius `r`, with `σ = L^k η`:

* the relative average vanishes at `W = 0` and is analytic at `W`;
* it is the relative coarse field: `exp (i Q_k(Z₀, W)) = exp (i Q_k(mulChart Z₀ W)) exp (-i Q_k Z₀)`
  on every coarse link, and `exp (i mulChart Z₀ W) = exp (i W) exp (i Z₀)` on every fine link;
* `‖Q_k(Z₀, W)‖_σ ≤ C ‖W‖_η` and `‖Q_k(Z₀, W) - Q_k(Z₀, ·)′(0) W‖_σ ≤ C ‖W‖_η²`. -/
theorem exists_relativeIterCoarseLogC_curlBall [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ C ≥ 0, ∀ (N : ℕ) [NeZero N] (k : ℕ) (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ k * η ≤ 1 →
      ∀ Z₀ W : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη),
      ‖Z₀‖ ≤ r → ‖W‖ ≤ r →
      relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀) 0 = 0 ∧
      AnalyticAt ℂ (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀)) (ScaledSup.toFun W) ∧
      (∀ c, NormedSpace.exp (I • relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀)
          (ScaledSup.toFun W) c) =
        NormedSpace.exp (I • iterCoarseLogC A L N k
          (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W)) c) *
          NormedSpace.exp (I • (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀)) c)) ∧
      (∀ l, NormedSpace.exp (I • mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W) l) =
        NormedSpace.exp (I • ScaledSup.toFun W l) * NormedSpace.exp (I • ScaledSup.toFun Z₀ l)) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀) (ScaledSup.toFun W))‖ ≤ C * ‖W‖ ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η)
          (mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη))
        (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀) (ScaledSup.toFun W) -
          fderiv ℂ (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀)) 0
            (ScaledSup.toFun W))‖ ≤ C * ‖W‖ ^ 2 := by
  obtain ⟨ρB, hρB, CB, hCB, ρ₁, hρ₁, -, hB⟩ := exists_norm_mulChart_sub_sub_le A
  obtain ⟨ρc, hρc, Cc, hCc, hcb⟩ := exists_curlBall_mulChart (ι := ι) A
  obtain ⟨rQ, hrQ, CQ, hCQ, hQ⟩ := exists_iterCoarseLogC_curlBall (ι := ι) A L hL
  -- the radius
  set ρm : ℝ := min ρc ρB with hρm
  have hρm0 : 0 < ρm := lt_min hρc hρB
  set s : ℝ := min (min ρm (1 / (2 * Cc + 2))) (min (rQ / 2) (ρm / (4 * CQ + 1))) with hs
  have hs0 : 0 < s := lt_min (lt_min hρm0 (by positivity)) (lt_min (by positivity) (by positivity))
  have hsρ : s ≤ ρm := (min_le_left _ _).trans (min_le_left _ _)
  have hsρc : s ≤ ρc := hsρ.trans (min_le_left _ _)
  have hsρB : s ≤ ρB := hsρ.trans (min_le_right _ _)
  have hsC' : s ≤ 1 / (2 * Cc + 2) := (min_le_left _ _).trans (min_le_right _ _)
  have hsC : Cc * s ≤ 1 / 2 := by
    have h := mul_le_mul_of_nonneg_left hsC' hCc
    have e : Cc * (1 / (2 * Cc + 2)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hs1 : s ≤ 1 / 2 := hsC'.trans (by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith)
  have hsQ : 2 * s ≤ rQ := by
    have := (min_le_right (min ρm (1 / (2 * Cc + 2))) (min (rQ / 2) (ρm / (4 * CQ + 1)))).trans
      (min_le_left _ _)
    linarith
  have hsm : 4 * CQ * s ≤ ρm := by
    have h := (min_le_right (min ρm (1 / (2 * Cc + 2))) (min (rQ / 2) (ρm / (4 * CQ + 1)))).trans
      (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  set m : ℝ := 4 * CQ * s with hm
  have hm0 : 0 ≤ m := by positivity
  set MF : ℝ := 2 * m + 4 * Cc * m * m with hMF
  have hMF0 : 0 ≤ MF := by positivity
  refine ⟨s / 4, by positivity, max (2 * MF / s) (8 * MF / s ^ 2),
    le_max_of_le_left (by positivity), fun N _ k η hη hN hσ1 Z₀ W hZ₀ hW ↦ ?_⟩
  have hσ0 : 0 < (L : ℝ) ^ k * η := mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k) hη
  have hη1 : η ≤ 1 := by
    have hLk : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ L))
    nlinarith
  have hZ₀s : ‖Z₀‖ ≤ s / 4 := hZ₀
  -- the fine chart on the ball of radius `s`
  have hΦ₁ (Y : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)) (hY : ‖Y‖ ≤ s) :
      AnalyticAt ℂ (mulChart (ScaledSup.toFun Z₀)) (ScaledSup.toFun Y) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)
        (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun Y))‖ ≤ 2 * s := by
    obtain ⟨h1, h2⟩ := hcb (towerSize L N k) η hη hη1 Z₀ Y (s / 4) s hZ₀s hY (by linarith) hsρc
    refine ⟨h1, h2.trans ?_⟩
    nlinarith
  -- the `k`-step average on the ball of radius `2 s`
  have hQan (Y : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))
      (hY : ‖Y‖ ≤ 2 * s) : AnalyticAt ℂ (iterCoarseLogC A L N k) (ScaledSup.toFun Y) :=
    (hQ N k η hη hN hσ1 Y 0 (hY.trans hsQ) (by rw [norm_zero]; exact hrQ.le)).1
  have hQb (Y : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))
      (hY : ‖Y‖ ≤ 2 * s) :
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (iterCoarseLogC A L N k (ScaledSup.toFun Y))‖ ≤ 2 * CQ * ‖Y‖ := by
    obtain ⟨-, h1, h2⟩ := hQ N k η hη hN hσ1 0 Y (by rw [norm_zero]; exact hrQ.le)
      (hY.trans hsQ)
    have hQ0 : iterCoarseLogC A L N k (ScaledSup.toFun
        (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))) = 0 :=
      iterCoarseLogC_zero_apply k
    rw [hQ0, sub_zero] at h2
    rw [ScaledSup.toFun_zero, zero_add] at h2
    have e : ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (iterCoarseLogC A L N k (ScaledSup.toFun Y)) =
        ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
          (iterCoarseLogC A L N k (ScaledSup.toFun Y) -
            fderiv ℂ (iterCoarseLogC A L N k) 0 (ScaledSup.toFun Y)) +
        ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
          (fderiv ℂ (iterCoarseLogC A L N k) 0 (ScaledSup.toFun Y)) :=
      (sub_add_cancel _ _).symm
    rw [e]
    have hY1 : ‖Y‖ ≤ 1 := by linarith
    have hY0 : 0 ≤ ‖Y‖ := norm_nonneg _
    calc _ ≤ CQ * ‖Y‖ ^ 2 + CQ * ‖Y‖ := (norm_add_le _ _).trans (add_le_add h2 h1)
      _ ≤ 2 * CQ * ‖Y‖ := by
          have := mul_le_mul_of_nonneg_left hY1 (mul_nonneg hCQ hY0)
          nlinarith
  -- link bounds from the curl-aware norms
  have hlinks {M : ℕ} [NeZero M] {σ : ℝ} {hσ : 0 < σ} (hσ1 : σ ≤ 1)
      (Y : ScaledSup (torusCurlScaling (ι := ι) A M σ hσ)) {r : ℝ} (hr : 0 ≤ r) (hY : ‖Y‖ ≤ r)
      (l : LatticeLink (ι → ZMod M) ι) : ‖ScaledSup.toFun Y l‖ ≤ r :=
    ((CurlNorm.norm_le_iff hr).1 hY).1 l |>.trans (mul_le_of_le_one_right hr hσ1)
  have hm1 : m ≤ ρB := hsm.trans (min_le_right _ _)
  have hmc : m ≤ ρc := hsm.trans (min_le_left _ _)
  -- the coarse background
  have hV₀ : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
      (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀))‖ ≤ m := by
    have h := hQb Z₀ (by linarith)
    have hneg : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀))‖ =
        ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
          (iterCoarseLogC A L N k (ScaledSup.toFun Z₀))‖ := norm_neg _
    rw [hneg]
    refine h.trans ?_
    rw [hm]
    nlinarith [norm_nonneg Z₀]
  -- the relative average on the ball of radius `s`: analytic, bounded by `MF`
  have hball (Y : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N k) η hη))
      (hY : ‖Y‖ ≤ s) :
      AnalyticAt ℂ (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀)) (ScaledSup.toFun Y) ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun Y)))‖ ≤ m ∧
      ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀) (ScaledSup.toFun Y))‖ ≤ MF := by
    obtain ⟨h₁an, h₁⟩ := hΦ₁ Y hY
    set Y₁ := ScaledSup.ofFun (torusCurlScaling (ι := ι) A (towerSize L N k) η hη)
      (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun Y)) with hY₁
    have hQY := hQb Y₁ h₁
    have hV : ‖ScaledSup.ofFun (torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
        (iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun Y)))‖ ≤ m := by
      refine hQY.trans ?_
      rw [hm]
      nlinarith
    obtain ⟨h₂an, h₂⟩ := hcb N ((L : ℝ) ^ k * η) hσ0 hσ1
      (ScaledSup.ofFun _ (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀)))
      (ScaledSup.ofFun _ (iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀)
        (ScaledSup.toFun Y)))) m m hV₀ hV hmc hmc
    refine ⟨?_, hV, h₂.trans (le_of_eq (by rw [hMF]; ring))⟩
    exact AnalyticAt.comp (g := mulChart (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀)))
      (f := fun W' ↦ iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀) W')) h₂an
      (AnalyticAt.comp (g := iterCoarseLogC A L N k) (hQan Y₁ h₁) h₁an)
  -- the value at `0`
  have hz (l : LatticeLink (ι → ZMod (towerSize L N k)) ι) : ‖ScaledSup.toFun Z₀ l‖ ≤ ρB :=
    (hlinks hη1 Z₀ (by positivity) hZ₀s l).trans (by linarith)
  have h0 : relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀) 0 = 0 := by
    have e : mulChart (ScaledSup.toFun Z₀) 0 = ScaledSup.toFun Z₀ := funext fun l ↦
      (hB (ScaledSup.toFun Z₀) 0 l (hz l) (by simpa using hρB.le)).2.2.2
    simp only [relativeIterCoarseLogC, e, mulChart_neg_self]
  have hW' : ‖W‖ ≤ s := hW.trans (by linarith)
  -- the Cauchy estimates
  have hC := ScaledSup.norm_ofFun_le_of_analyticAt
    (S₁ := torusCurlScaling (ι := ι) A (towerSize L N k) η hη)
    (S₂ := torusCurlScaling (ι := ι) A N ((L : ℝ) ^ k * η) hσ0)
    (F := relativeIterCoarseLogC A L N k (ScaledSup.toFun Z₀)) hs0
    (fun Y hY ↦ (hball Y hY.le).1) (fun Y hY ↦ (hball Y hY.le).2.2) h0 W hW
  refine ⟨h0, (hball W hW').1, fun c ↦ ?_, fun l ↦ ?_, ?_, ?_⟩
  · have hVc := hlinks hσ1 _ hm0 (hball W hW').2.1 c
    have hV₀c := hlinks hσ1 _ hm0 hV₀ c
    exact (hB (-iterCoarseLogC A L N k (ScaledSup.toFun Z₀))
      (iterCoarseLogC A L N k (mulChart (ScaledSup.toFun Z₀) (ScaledSup.toFun W))) c
      (hV₀c.trans hm1) (hVc.trans hm1)).2.1
  · exact (hB (ScaledSup.toFun Z₀) (ScaledSup.toFun W) l (hz l)
      ((hlinks hη1 W (by positivity) hW l).trans (by linarith))).2.1
  · refine hC.1.trans ?_
    gcongr
    exact le_max_left _ _
  · refine hC.2.trans ?_
    gcongr
    exact le_max_right _ _

end Relative

end LatticeGauge
