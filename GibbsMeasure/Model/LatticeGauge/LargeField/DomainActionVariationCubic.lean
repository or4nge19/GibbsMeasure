/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariationStar

/-!
# The functional `V` of CMP 102b (157) at `U₀ = 1` vanishes to third order

T. Bałaban, CMP 102 (1985) 277, (157) (F.md:87–93):
`𝔉(A′) = 𝒜(A′ - H D(A′)) = ½⟨A′, ∂*∂A′⟩ + V(A′)`, `D(A′) = O(|A′|²)` ((55)). `V` has no term
of degree `≤ 2`: `V(A′) = O(|A′|³)`. With
`Z = A′ - H D(A′)`: `𝒜(Z) - ½⟨Z, ∂*∂Z⟩` is cubic in `Z` (`norm_weightedWilsonActionC_one_sub_le`,
`DomainActionVariation`) and `½⟨Z, ∂*∂Z⟩ - ½⟨A′, ∂*∂A′⟩` is at least cubic because `H D(A′)` is
quadratic. Here for a VARIABLE chart `Φ` with the hypotheses (1) holomorphic, bounded by `M` and
zero at `0` on the layered ball of radius `ρ` and (2) `Φ′(0) H = 1`, `‖H‖ ≤ η` (lane BAL-AVG's
list; (3) locality and (4) star are not used), and the (0.4) instance.

## Main statements

* `norm_action_sub_quadratic_linearizingMap_le` (variable chart): on the ball of
  `linearizingMap_spec_of_fderiv`,
  `|V(A′)| ≤ (∑_p |c_p|) ‖τ‖ (36 e^{6b} + 3 K η) ‖A′‖³`, `K = 24 M / ρ²`, `b` its radius;
* `exists_norm_towerFlatAction_sub_quadratic_le`: the (0.4) instance at
  `D = towerFlatLinearizingMap`, `H = towerFlatVariationalH`, with constants depending on `d`, `L`
  and `A` only.

The factor `∑_p |c_p|` is the number of plaquettes of `Ω₀` (the volume): `V` is a sum over the
plaquettes, and this is the order of vanishing of the whole functional in the supremum norm; the
volume-free content of Proposition 4 is the local bound (98) of its gradient (owed).
-/

@[expose] public section

open Metric Finset

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **`V` of CMP 102b (157) vanishes to third order, for a variable chart** ((55), (157) at
`U₀ = 1`): let `Φ` be a chart of the layered space with (1) `Φ` holomorphic and bounded by `M` on
the ball of radius `ρ`, `Φ 0 = 0`, and (2) `Φ′(0) H = 1`, `‖H‖ ≤ η`. Then for every trace `τ`
(`τ (a b) = τ (b a)`), plaquette weights `c`, group `Γ` of the flat background and `‖A′‖ < b`
(the radius of `linearizingMap_spec_of_fderiv`),
`‖𝒜(A′ - H D(A′)) - ½ ∑_p c_p τ (curl A′(p)²)‖ ≤ (∑_p ‖c_p‖) ‖τ‖ (36 e^{6b} + 3 K η) ‖A′‖³`,
`D = linearizingMap (Φ - Φ′(0)) H`, `K = 24 M / ρ²`. -/
theorem norm_action_sub_quadratic_linearizingMap_le {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℂ Y] [CompleteSpace Y] {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ)
    (Φ : ScaledSup (layerCurlScaling A L K N Ω) → Y)
    (H : Y →L[ℂ] ScaledSup (layerCurlScaling A L K N Ω)) {ρ M η : ℝ} (hρ : 0 < ρ)
    (hΦ : AnalyticOnNhd ℂ Φ (ball 0 ρ))
    (hM : ∀ z ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) ρ, ‖Φ z‖ ≤ M)
    (hΦ0 : Φ 0 = 0) (hΦH : ∀ w, fderiv ℂ Φ 0 (H w) = w) (hη : ‖H‖ ≤ η)
    {B : ScaledSup (layerCurlScaling A L K N Ω)}
    (hB : B ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω))
      (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))) :
    ‖weightedWilsonActionC (Pi.single · 1) τ c (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Γ)
        (ScaledSup.toFun (B - H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B))) -
      ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
        curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)‖ ≤
      (∑ p, ‖c p‖) * ‖τ‖ * (36 * Real.exp (6 * min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1))) +
        3 * (24 * M / ρ ^ 2) * η) * ‖B‖ ^ 3 := by
  obtain ⟨-, hD⟩ := linearizingMap_spec_of_fderiv H hρ hΦ hM hΦ0 hΦH hη
  obtain ⟨-, hbd, -⟩ := hD B hB
  have hM0 : 0 ≤ M := nonneg_of_forall_mem_ball_zero hρ hM
  have hη0 : 0 ≤ η := (norm_nonneg H).trans hη
  set K₀ := 24 * M / ρ ^ 2 with hK₀
  have hK0 : 0 ≤ K₀ := by positivity
  set b := min (ρ / 8) (1 / (4 * K₀ * η + 1)) with hb
  have hBb : ‖B‖ < b := mem_ball_zero_iff.1 hB
  have hB0 := norm_nonneg B
  have hbη : 4 * K₀ * η * b ≤ 1 := by
    have h1 : b ≤ 1 / (4 * K₀ * η + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [mul_nonneg (mul_nonneg hK0 hη0) (hB0.trans hBb.le)]
  obtain ⟨Yv, hYv⟩ : ∃ Yv : ScaledSup (layerCurlScaling A L K N Ω),
      Yv = H (linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B) := ⟨_, rfl⟩
  rw [← hYv]
  -- `H D(B)` is quadratic
  have hY : ‖Yv‖ ≤ 2 * K₀ * η * ‖B‖ ^ 2 := by
    rw [hYv]
    refine (H.le_of_opNorm_le hη _).trans ?_
    calc η * ‖linearizingMap (fun z ↦ Φ z - fderiv ℂ Φ 0 z) H B‖ ≤ η * (2 * K₀ * ‖B‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hbd hη0
      _ = 2 * K₀ * η * ‖B‖ ^ 2 := by ring
  have hY2 : ‖Yv‖ ≤ ‖B‖ / 2 := by
    have h4 : ‖B‖ ^ 2 ≤ b * ‖B‖ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right hBb.le hB0
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg hη0 hK0)]
  -- the layered norm controls the supremum norms of the field and of its curl
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hl (Z : ScaledSup (layerCurlScaling A L K N Ω)) (l) : ‖ScaledSup.toFun Z l‖ ≤ ‖Z‖ := by
    have h := ScaledSup.weight_mul_norm_le Z l
    have hw : 1 ≤ (layerCurlScaling A L K N Ω).weight l := by
      change 1 ≤ ((Multiscale.layerScale L K Ω l.site)⁻¹)⁻¹
      rw [inv_inv]
      exact Multiscale.one_le_layerScale hL1 _
    nlinarith [norm_nonneg (ScaledSup.toFun Z l)]
  have hp (Z : ScaledSup (layerCurlScaling A L K N Ω)) (p) :
      ‖curlC (Pi.single · 1) (ScaledSup.toFun Z) p‖ ≤ ‖Z‖ := by
    have h := ScaledSup.derWeight_mul_norm_le Z p
    have hw : 1 ≤ (layerCurlScaling A L K N Ω).derWeight p := by
      change 1 ≤ (((Multiscale.layerScale L K Ω p.site)⁻¹) ^ 2)⁻¹
      rw [inv_pow, inv_inv]
      exact one_le_pow₀ (Multiscale.one_le_layerScale hL1 _)
    change (layerCurlScaling A L K N Ω).derWeight p *
      ‖curlC (Pi.single · 1) (ScaledSup.toFun Z) p‖ ≤ ‖Z‖ at h
    nlinarith [norm_nonneg (curlC (Pi.single · 1) (ScaledSup.toFun Z) p)]
  have hsup (Z : ScaledSup (layerCurlScaling A L K N Ω)) : ‖ScaledSup.toFun Z‖ ≤ ‖Z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg Z)).2 (hl Z)
  -- split `V = (𝒜(Z) - q(Z)) + (q(Z) - q(B))`
  have hZ : ‖ScaledSup.toFun (B - Yv)‖ ≤ 3 / 2 * ‖B‖ :=
    (hsup _).trans ((norm_sub_le _ _).trans (by linarith))
  have h1 := norm_weightedWilsonActionC_one_sub_le (Pi.single · 1) (Γ := Γ) τ hτ c
    (ScaledSup.toFun (B - Yv))
  have hcs (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
      curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p =
        curlC (Pi.single · 1) (ScaledSup.toFun B) p -
          curlC (Pi.single · 1) (ScaledSup.toFun Yv) p := by
    rw [ScaledSup.toFun_sub, ← curlLinear_apply, map_sub]
    rfl
  have h2 : ‖∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p *
        curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p) / 2) -
      ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
        curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)‖ ≤
      (∑ p, ‖c p‖) * (‖τ‖ * ((2 * ‖B‖ * ‖Yv‖ + ‖Yv‖ ^ 2) / 2)) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ ?_)
    rw [← mul_sub, norm_mul, hcs]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    set a := curlC (Pi.single · 1) (ScaledSup.toFun B) p
    set y := curlC (Pi.single · 1) (ScaledSup.toFun Yv) p
    have ha : ‖a‖ ≤ ‖B‖ := hp B p
    have hy : ‖y‖ ≤ ‖Yv‖ := hp Yv p
    have e0 : (a - y) * (a - y) - a * a = y * y - a * y - y * a := by noncomm_ring
    have e1 : τ ((a - y) * (a - y)) / 2 - τ (a * a) / 2 = τ (y * y - a * y - y * a) / 2 := by
      rw [← sub_div, ← map_sub, e0]
    rw [e1, norm_div, Complex.norm_ofNat]
    have h3 : ‖y * y - a * y - y * a‖ ≤ 2 * ‖B‖ * ‖Yv‖ + ‖Yv‖ ^ 2 := by
      calc ‖y * y - a * y - y * a‖ ≤ ‖y * y‖ + ‖a * y‖ + ‖y * a‖ :=
            (norm_sub_le _ _).trans (by linarith [norm_sub_le (y * y) (a * y)])
        _ ≤ ‖y‖ * ‖y‖ + ‖a‖ * ‖y‖ + ‖y‖ * ‖a‖ := by
            gcongr <;> exact norm_mul_le _ _
        _ ≤ 2 * ‖B‖ * ‖Yv‖ + ‖Yv‖ ^ 2 := by
            nlinarith [norm_nonneg a, norm_nonneg y, mul_le_mul ha hy (norm_nonneg y) hB0,
              mul_le_mul hy hy (norm_nonneg y) (norm_nonneg Yv)]
    calc ‖τ (y * y - a * y - y * a)‖ / 2 ≤ ‖τ‖ * ‖y * y - a * y - y * a‖ / 2 := by
          gcongr; exact τ.le_opNorm _
      _ ≤ ‖τ‖ * ((2 * ‖B‖ * ‖Yv‖ + ‖Yv‖ ^ 2) / 2) := by
          rw [mul_div_assoc]; gcongr
  -- assemble
  have hc0 : 0 ≤ ∑ p, ‖c p‖ := Finset.sum_nonneg fun p _ ↦ norm_nonneg _
  have hτ0 := norm_nonneg τ
  have hcube : (4 * ‖ScaledSup.toFun (B - Yv)‖) ^ 3 * Real.exp (4 * ‖ScaledSup.toFun (B - Yv)‖) /
      6 ≤ 36 * Real.exp (6 * b) * ‖B‖ ^ 3 := by
    have hz0 := norm_nonneg (ScaledSup.toFun (B - Yv))
    have he : Real.exp (4 * ‖ScaledSup.toFun (B - Yv)‖) ≤ Real.exp (6 * b) :=
      Real.exp_le_exp.2 (by linarith)
    have hp3 : (4 * ‖ScaledSup.toFun (B - Yv)‖) ^ 3 ≤ (6 * ‖B‖) ^ 3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    calc (4 * ‖ScaledSup.toFun (B - Yv)‖) ^ 3 * Real.exp (4 * ‖ScaledSup.toFun (B - Yv)‖) / 6
        ≤ (6 * ‖B‖) ^ 3 * Real.exp (6 * b) / 6 := by gcongr
      _ = 36 * Real.exp (6 * b) * ‖B‖ ^ 3 := by ring
  have hquad : (2 * ‖B‖ * ‖Yv‖ + ‖Yv‖ ^ 2) / 2 ≤ 3 * K₀ * η * ‖B‖ ^ 3 := by
    have hY0 := norm_nonneg Yv
    nlinarith [mul_le_mul_of_nonneg_left hY hB0, mul_le_mul hY2 hY hY0 (by positivity),
      mul_nonneg (mul_nonneg hK0 hη0) (pow_nonneg hB0 3)]
  calc _ = ‖(weightedWilsonActionC (Pi.single · 1) τ c
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → Γ) (ScaledSup.toFun (B - Yv)) -
        ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p *
          curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p) / 2)) +
        (∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p *
          curlC (Pi.single · 1) (ScaledSup.toFun (B - Yv)) p) / 2) -
        ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
          curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2))‖ := by
        congr 1; abel
    _ ≤ _ := norm_add_le _ _
    _ ≤ (∑ p, ‖c p‖) * (‖τ‖ * (36 * Real.exp (6 * b) * ‖B‖ ^ 3)) +
        (∑ p, ‖c p‖) * (‖τ‖ * (3 * K₀ * η * ‖B‖ ^ 3)) := by
        gcongr
        · exact h1.trans (by gcongr)
        · exact h2.trans (by gcongr)
    _ = _ := by ring

variable (A L) in
/-- **`V` of CMP 102b (157) at `U₀ = 1` vanishes to third order, the (0.4) instance**: there are
`a > 0`, `C ≥ 0` and `ϱ₀`, depending on `d`, `L` and `A` only, such that for every volume, depth,
domain sequence separated by `ϱ ≥ ϱ₀`, axial order, trace `τ`, plaquette weights `c` and `A′` in
the layered ball of radius `a`,
`‖𝒜(A′ - H D(A′)) - ½ ∑_p c_p τ (curl A′(p)²)‖ ≤ (∑_p ‖c_p‖) ‖τ‖ C ‖A′‖³`
(`D = towerFlatLinearizingMap`, `H = towerFlatVariationalH`, flat background in `unitary A`):
`norm_action_sub_quadratic_linearizingMap_le` at the chart
`structureNewCoordC contourFamily 1 (retainedBonds …)` (hypothesis (1):
`exists_structureNewCoordC_star`; (2): `exists_rightInverse_towerFlatVariationalH`). With
`τ = n⁻¹ tr` and `c` the indicator of the plaquettes of `Ω₀` this is the printed
`V(A′) = 𝔉(A′) - ½⟨A′, ∂*∂A′⟩`; the factor `∑_p ‖c_p‖` is the number of those plaquettes. -/
theorem exists_norm_towerFlatAction_sub_quadratic_le [Nonempty ι] [FiniteDimensional ℂ A]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (τ : A →L[ℂ] ℂ), (∀ a b, τ (a * b) = τ (b * a)) →
      ∀ (c : LatticePlaquette (ι → ZMod (towerSize L N K)) ι → ℂ),
      ∀ A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a,
        ‖weightedWilsonActionC (Pi.single · 1) τ c
            (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
            (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A'))) -
          ∑ p, c p * (τ (curlC (Pi.single · 1) (ScaledSup.toFun A') p *
            curlC (Pi.single · 1) (ScaledSup.toFun A') p) / 2)‖ ≤
          (∑ p, ‖c p‖) * ‖τ‖ * C * ‖A'‖ ^ 3 := by
  obtain ⟨r, hr, M, hM, Hst⟩ := exists_structureNewCoordC_star (ι := ι) A L hL
  obtain ⟨η', ϱ₁, hη', Hri⟩ := exists_rightInverse_towerFlatVariationalH (ι := ι) A L hL
  refine ⟨min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)),
    lt_min (by positivity) (one_div_pos.2 (by positivity)),
    36 * Real.exp (6 * min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1))) +
      3 * (24 * M / r ^ 2) * η', by positivity,
    max ϱ₁ (((Fintype.card ι : ℝ) * (Fintype.card ι + 3) + 2) * L),
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' τ hτ c A' hA' ↦ ?_⟩
  obtain ⟨hri, -, hHn⟩ := Hri ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ o ho ho'
  obtain ⟨han, hzero, hbd, -⟩ := Hst contourFamily isContourChoice_contourFamily N K Mc ϱ Ω hΩ
    hN ((le_max_right _ _).trans hϱ)
  exact norm_action_sub_quadratic_linearizingMap_le τ hτ c
    (fun Z : ScaledSup (layerCurlScaling A L K N Ω) ↦ structureNewCoordC contourFamily
      (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (retainedBonds L N K Ω) (ScaledSup.toFun Z))
    (towerFlatVariationalH A L K N Ω o) hr han hbd hzero hri hHn hA'

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
/-- **Witness of the trace hypothesis at a nonzero trace**: the normalised trace `n⁻¹ tr` of the
source (B.md:35) is a cyclic continuous linear functional on `n × n` matrices, nonzero for
nonempty colours. -/
theorem traceCLM_smul_mul_comm_and_ne_zero (n : Type*) [Fintype n] [DecidableEq n]
    [Nonempty n] :
    (∀ a b : Matrix n n ℂ, ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (a * b) =
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (b * a)) ∧
    ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (1 : Matrix n n ℂ) ≠ 0 := by
  refine ⟨fun a b ↦ by
    simp only [_root_.smul_apply, traceCLM_apply, Matrix.trace_mul_comm a b], ?_⟩
  have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [_root_.smul_apply, traceCLM_apply, Matrix.trace_one, smul_eq_mul]
  exact mul_ne_zero (inv_ne_zero hn) hn

end LatticeGauge
