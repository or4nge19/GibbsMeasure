/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalMatterNormalization
public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux

/-!
# The full mass of the twist-averaged matter measure on the small-field event

QED3.tex 31a47c5 eq:term-full-mass (prop:term-partition-bounds, l.15026–15028, proof
l.15055–15058): `(1 - ε₃) ν̄(1) ≤ ν̄(𝔊) ≤ ν̄(1)`, from prop:term-complement
(`μ̄(𝔊ᶜ) ≤ ε₃`, l.14435–14445) and positivity.

* `twistAverage_towerGood_bounds`: on the fine torus `(ℤ/L^k N)³` with the antiperiodic
  background, for the small-field event `𝔊` of the photon tower (`towerGood` at the [TP1]
  thresholds `qⱼ = (v + (j + 1) log L / 2)^{p₀}` and `c_k t`, read on the field strength through
  `plaquetteRelabel`), the twist average of the matter measures on `𝔊`,
  `𝒢⁻¹ ∫ dθ/(2π)³ ∫_F 1_𝔊(d f y) e^{-‖d f y‖²/2} det(D^ch[τ e^{2πi(f y + H_θ)/r}] + μ) dy`, is a
  real number `g = z_{r,n} μ̄(𝔊)` with `(1 - ε₃) z_{r,n} ≤ g ≤ z_{r,n}`,
  `ε₃ = 4 N³ e^{-v^{p₀}/2} + 3 N³ · 2 e^{-t²/2}` (`zeroFlux_tower_complement_le_threshold` at
  `d = 3`, `ℓ_* = N`; the print's `6 ℓ_*³ (e^{-p_{0,*}/2} + e^{-p_*²/(2C_0²)})` at
  `p_{0,*} = v^{p₀}`, `t = p_*/C_0`). With `ν̄ = a 𝒢⁻¹ ∫ …`, `a = e^{-ε n³}/D₀ > 0`, and
  `ν̄(1) = a z_{r,n}` (`ofReal_matterPartition_eq_twistAverage`), this is eq:term-full-mass.

Weaker than the print: in the transverse coordinates `y ∈ F` of the lattice torus with the
background `cubicBackground` (see `TerminalMatterNormalization`); the error is the carrier's
`ε₃` at the thresholds of `zeroFlux_tower_complement_le_threshold`.

## References

* QED3.tex 31a47c5 prop:term-complement l.14416–14496, prop:term-partition-bounds
  l.15016–15058.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell AffineSignedPerm Matrix LatticeGauge
  LatticeGauge.Abelian

namespace AbelianGauge

variable {s : Type*} [Fintype s] [DecidableEq s] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- **eq:term-full-mass at the carrier** (QED3.tex 31a47c5 l.15026–15028, proof l.15055–15058):
the twist average of the matter measures on the small-field event `𝔊` of the photon tower is a
real number `g` with `(1 - ε₃) z_{r,n} ≤ g ≤ z_{r,n}`, `z_{r,n} = matterPartition` on the fine
torus of side `L^k N`, `ε₃ = 4 N³ e^{-v^{p₀}/2} + 3 N³ · 2 e^{-t²/2}` (prop:term-complement in
lattice units). In the transverse coordinates of `TerminalMatterNormalization`. -/
theorem twistAverage_towerGood_bounds {L : ℕ} [NeZero L] (hL : Odd L) (hL2 : 2 ≤ L)
    (k N : ℕ) [NeZero N] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) {q : ℝ} (hq : 0 < q)
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1)
    (Mch : ℝ) {l : List (Fin 3)} (hl : l.Nodup) (hk : 3 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 1 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {t : ℝ} (ht : 0 ≤ t)
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1,
        ∑ c, u c * x.ofLp c = 0) :
    ∃ g : ℝ,
      ((∫ y, Real.exp (-(∑ p, coboundary (R := ℝ)
          (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
            (f y).ofLp p ^ 2) / 2) : ℝ) : ℂ)⁻¹ *
        ∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 * Real.pi) ^ 3)⁻¹ • ∫ y,
          (({u : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 →
              ℝ | plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u) ∈
                towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
                  (towerCurlScale L (Fin 3) k * t)}.indicator 1
            (coboundary (fun i : Fin 3 ↦
              (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1 (f y).ofLp) :
                ℝ) : ℂ) *
            (Real.exp (-(∑ p, coboundary (fun i : Fin 3 ↦
              (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
                (f y).ofLp p ^ 2) / 2) : ℂ) *
            chamberDetWeight (fun _ : Fin 3 ↦ towerSize L N k)
              (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ Mch
              (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1) (2 * Real.pi / q)
              (fun b ↦ (((f y).ofLp + twistConnection (fun _ : Fin 3 ↦ towerSize L N k)
                (2 * Real.pi / q) θ) b : AddCircle (2 * Real.pi / q))) = (g : ℂ) ∧
      (1 - (4 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
          3 * (N : ℝ) ^ 3 * (2 * Real.exp (-t ^ 2 / 2)))) *
          matterPartition (towerSize L N k) q σ w ρ Mch ≤ g ∧
        g ≤ matterPartition (towerSize L N k) q σ w ρ Mch := by
  have hr : 0 < 2 * Real.pi / q := div_pos (mul_pos two_pos Real.pi_pos) hq
  have hρ2 : ρ ^ 2 ≠ 1 := by
    intro h
    obtain ⟨h1, h2⟩ := abs_lt.1 hρ
    nlinarith
  set G : Set (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 →
      ℝ) :=
    {u | plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 u) ∈
      towerGood (Fin 3) L b k N (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
        (towerCurlScale L (Fin 3) k * t)} with hGdef
  have hGm : MeasurableSet G :=
    ((isClosed_towerGood b k N _ _).preimage
      ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp
        (PiLp.continuous_toLp 2 _))).measurableSet
  set Φ : (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ) →
      ℂ := fun u ↦ ((G.indicator 1 u : ℝ) : ℂ) with hΦdef
  have hΦm : Measurable Φ :=
    Complex.measurable_ofReal.comp (measurable_const.indicator hGm)
  have hΦ : ∀ u, ‖Φ u‖ ≤ 1 * Real.exp (1 * √(∑ p, u p ^ 2)) := by
    intro u
    have h1 : ‖Φ u‖ ≤ 1 := by
      simp only [hΦdef, Complex.norm_real]
      by_cases hu : u ∈ G
      · rw [Set.indicator_of_mem hu]
        simp
      · rw [Set.indicator_of_notMem hu]
        simp
    exact h1.trans (by simp)
  have hA := matterPartition_mul_integral_zeroFluxLaw_eq (towerSize L N k) hq hσ hσσ hw hρ2 Mch
    hΦm hΦ f hf
  set μ := zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch (2 * Real.pi / q)
    with hμ
  have hprob : IsProbabilityMeasure μ :=
    isProbabilityMeasure_zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) hσσ hw hρ2 Mch hr
  set Fs := fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
    (Pi.single ν 1)) (2 * Real.pi / q) 1 with hFs
  have hFsm : Measurable Fs := measurable_fieldStrength
  have hE : ∫ x, Φ (Fs x) ∂μ = ((μ.real (Fs ⁻¹' G) : ℝ) : ℂ) := by
    have h : (fun x ↦ Φ (Fs x)) = fun x ↦ (((Fs ⁻¹' G).indicator 1 x : ℝ) : ℂ) := by
      funext x
      simp only [hΦdef]
      by_cases hx : Fs x ∈ G
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Fs ⁻¹' G from hx)]
        rfl
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (show x ∉ Fs ⁻¹' G from hx)]
    rw [h, integral_complex_ofReal, integral_indicator_one (hFsm hGm)]
  have hc := zeroFlux_tower_complement_le_threshold (n := 2) hL hL2 (by norm_num) k N b hσ hσσ hw
    hw0 hwl hρ Mch hr hl hk hm hv h28 ht
  have h3 : Fintype.card (LatticeGauge.LatticePlaquette (Fin (2 + 1) → ZMod N) (Fin (2 + 1))) =
      3 * N ^ 3 := card_latticePlaquette_fin_three N
  set ε₃ : ℝ := 4 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
    3 * (N : ℝ) ^ 3 * (2 * Real.exp (-t ^ 2 / 2)) with hε₃
  have hε₃0 : 0 ≤ ε₃ := by positivity
  have hc2 : μ (Fs ⁻¹' Gᶜ) ≤ ENNReal.ofReal ε₃ := by
    rw [← Measure.map_apply hFsm hGm.compl]
    refine hc.trans (le_of_eq ?_)
    rw [h3, hε₃, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 3 * (N : ℝ) ^ 3)]
    congr 1
    · congr 1
      push_cast
      ring
    · congr 1
      rw [← ENNReal.ofReal_natCast]
      congr 1
      push_cast
      ring
  have hε : μ.real (Fs ⁻¹' G)ᶜ ≤ ε₃ := by
    rw [← Set.preimage_compl, measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal hε₃0 hc2
  have hpre : μ.real (Fs ⁻¹' G) = 1 - μ.real (Fs ⁻¹' G)ᶜ := by
    rw [probReal_compl_eq_one_sub (hFsm hGm)]
    ring
  have hle1 : μ.real (Fs ⁻¹' G) ≤ 1 := measureReal_le_one
  have hz := matterPartition_pos (towerSize L N k) hq hσσ hw hρ2 Mch
  refine ⟨matterPartition (towerSize L N k) q σ w ρ Mch * μ.real (Fs ⁻¹' G), ?_, ?_, ?_⟩
  · refine hA.symm.trans ?_
    rw [hE]
    push_cast
    ring
  · have h := mul_le_mul_of_nonneg_left (show 1 - ε₃ ≤ μ.real (Fs ⁻¹' G) by linarith) hz.le
    linarith
  · calc _ ≤ matterPartition (towerSize L N k) q σ w ρ Mch * 1 :=
          mul_le_mul_of_nonneg_left hle1 hz.le
      _ = _ := mul_one _

/-- **Witness of `twistAverage_towerGood_bounds`**: its tower hypotheses hold at `L = 3`, `N = 1`,
`k = 1` (`towerSize 3 1 1 = 3`), the directions `[0, 1]`, `p₀ = 3`, `v = 4`, `ρ = 1/2`, and there
the error is below one at `t = 10`: `ε₃ = 4 e^{-32} + 6 e^{-50} < 1`, so the lower bound
`(1 - ε₃) z_{r,n} ≤ g` is not vacuous. (The spin, weight and transverse hypotheses are witnessed
by `matterPartition_twistAverage_hypotheses_witness`.) -/
theorem twistAverage_towerGood_bounds_witness :
    Odd 3 ∧ (2 : ℕ) ≤ 3 ∧ [(0 : Fin 3), 1].Nodup ∧ 3 < 2 + [(0 : Fin 3), 1].length ∧
      (∀ μ ∈ [(0 : Fin 3), 1], 2 ≤ towerSize 3 1 1) ∧ (1 : ℝ) ≤ 4 ∧
      (28 : ℝ) ≤ ((3 : ℕ) : ℝ) * (4 : ℝ) ^ (3 - 1) ∧ |(1 / 2 : ℝ)| < 1 ∧
      4 * ((1 : ℕ) : ℝ) ^ 3 * Real.exp (-(4 : ℝ) ^ 3 / 2) +
        3 * ((1 : ℕ) : ℝ) ^ 3 * (2 * Real.exp (-(10 : ℝ) ^ 2 / 2)) < 1 := by
  have h32 : Real.exp (-(4 : ℝ) ^ 3 / 2) < 1 / 8 := by
    have h := Real.add_one_lt_exp (show (32 : ℝ) ≠ 0 by norm_num)
    rw [show -(4 : ℝ) ^ 3 / 2 = -32 by norm_num, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  have h50 : Real.exp (-(10 : ℝ) ^ 2 / 2) < 1 / 12 := by
    have h := Real.add_one_lt_exp (show (50 : ℝ) ≠ 0 by norm_num)
    rw [show -(10 : ℝ) ^ 2 / 2 = -50 by norm_num, Real.exp_neg,
      inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  refine ⟨by decide, by norm_num, by decide, by decide, fun μ _ ↦ ?_, by norm_num, by norm_num,
    by norm_num [abs_of_pos], ?_⟩
  · rw [towerSize_eq]
    norm_num
  · norm_num
    linarith

end AbelianGauge
