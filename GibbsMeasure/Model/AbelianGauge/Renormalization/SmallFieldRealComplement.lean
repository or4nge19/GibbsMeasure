/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberEventShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallFieldShiftedComplement

/-!
# The real complement of the small-field event

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19157–19178,
eq:interacting-real-complement:
for a real source of curvature `G`, `L = e^{-|G|²/2} μ̄(1_{(F_N \ 𝔊) + G} e^{⟨G, F⟩})` ("the real
source shift gives") and `0 ≤ L ≤ √ϖ₀ e^{|G|²/2}`.

* Weaker than the print, first: `L` is the zero-flux-law form `Z_{𝔊ᶜ}(a) / Z(0)` of
  `integral_zeroFluxLaw_indicator_mul_cexp_pairing_eq` (the zero-sector integral at the external
  connection `a`, restricted to the complement of the small-field event); its identification with
  the tower's twist average `ν̄^{a(t)}(F_N \ 𝔊) / ν̄(F_N)` and the identification
  `G_z = ∑_c z_c d â_c`, `‖G_z‖² = v_η |z|²` (l.19158–19160) are not stated here; the hypotheses of
  `zeroFlux_tower_complement_sub_one_le_printed` (weaker than the print as there); the last
  inequality of the display, `≤ ϖ_L = √ϖ₀ e^{𝐃/2}` (l.19057), is the monotonicity of `e^{x/2}` at
  `‖G‖² ≤ 𝐃`, not stated.
* `realComplement_div_eq_and_le_sqrt`: the identity and the bound.

## References

* QED3.tex 31a47c5 prop:interacting-complement l.19067–19178, prop:external-shift
  l.16943–16952.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge LatticeGauge.Abelian CubicalCochain CubicalCell AffineSignedPerm
  Matrix
open scoped RealInnerProductSpace

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s] {L : ℕ} [NeZero L]

/-- **eq:interacting-real-complement** (QED3.tex 31a47c5 l.19161–19176). Weaker than the print,
first: `L` in the zero-flux-law form `Z_{𝔊ᶜ}(a) / Z(0)` (the zero-sector integral at the external
connection of a real source `a`, restricted to the complement of the small-field event `𝔊`, over
the normalisation of the native zero-flux law), not the tower's twist average; the source enters
through its relabelled curvature `G` with `‖G‖ ≤ 1` (the print's `G_z`, `‖G_z‖² ≤ 1/4`); the
hypotheses of `zeroFlux_tower_complement_sub_one_le_printed`; the final `≤ ϖ_L` is not stated.
On the tower torus of side `N' = L^k N`: `Z_{𝔊ᶜ}(a) / Z(0) = e^{-‖G‖²/2} μ̄(1_{F - G ∉ 𝔊} e^{⟨G,
F⟩})`
(the real source shift for events), and this real number lies in `[0, √ϖ₀ e^{‖G‖²/2}]`
(the coordinate move, Cauchy–Schwarz, the tail and the domination at `2G`), with
`ϖ₀ = 18 ℓ_*³ e^{-p_{0*}/2} + 6 ℓ_*³ e^{-(p_*-1)²/(2C₀²)}` (l.19053–19054), `ℓ_* = N`. -/
theorem realComplement_div_eq_and_le_sqrt (hL : Odd L) (hL2 : 2 ≤ L) (k N : ℕ) [NeZero N]
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 < w i) {ρ : ℝ} (hρ1 : |ρ| < 1) (Mch : ℝ) {r : ℝ} (hr : 0 < r)
    {l : List (Fin 3)} (hl : l.Nodup) (hk : 2 + 1 < 2 + l.length)
    (hm : ∀ μ ∈ l, 2 ≤ towerSize L N k) {v : ℝ} (hv : 3 ≤ v) {p₀ : ℕ}
    (h28 : 28 ≤ p₀ * v ^ (p₀ - 1)) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) {p : ℝ} (hp : 1 ≤ p)
    (a : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 1 → ℝ)
    (G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))
    (hGa : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (coboundary
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1 a)) = G)
    (hG : ‖G‖ ≤ 1) :
    (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L
        N k) i))) r 1,
      {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) r 1 c = 0}.indicator (fun c ↦
        (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
          (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)) (fun μ ↦ fromBlocks (σ μ)
              0 0 (-σ μ)) w ρ Mch
            (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField (c + ((a, (0 :
                cocycles ℤ
              (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)))
                  (1 + 1))) :
                Configuration _ r 1)))).det *
          (({F : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 →
              ℝ |
          plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) ∉ towerGood (Fin 3) L b k N
            (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)}.indicator 1 (fieldStrength _ r 1 c) : ℝ) : ℂ)) c) /
      (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize
          L N k) i))) r 1,
        {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) r 1 c = 0}.indicator (fun c ↦
          (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
            (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)) (fun μ ↦ fromBlocks (σ
                μ) 0 0 (-σ μ)) w ρ Mch
              (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField c)).det) c) =
      ((Real.exp (-‖G‖ ^ 2 / 2) * ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) : ℝ) : ℂ) ∧
      0 ≤ Real.exp (-‖G‖ ^ 2 / 2) * ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) ∧
      Real.exp (-‖G‖ ^ 2 / 2) * ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) ≤
        √(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (‖G‖ ^ 2 / 2) := by
  have h2a := integral_zeroFluxLaw_indicator_mul_cexp_pairing_eq (n := (fun _ : Fin 3 ↦ towerSize L
      N k)) σ w ρ Mch hr hσ a
    {F : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3) 2 → ℝ |
          plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) ∉ towerGood (Fin 3) L b k N
            (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)}
  have hrel : Measurable fun F : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) :=
    ((plaquetteRelabel 2 (towerSize L N k)).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hpre : MeasurableSet {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
        F - G ∈ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)} :=
    (isClosed_towerGood (ι := Fin 3) (L := L) b k N
      (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
      (towerCurlScale L (Fin 3) k * p)).measurableSet.preimage (continuous_sub_right G).measurable
  have hS : MeasurableSet {F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) |
        F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)} :=
    (measurableSet_setOfPred.1 hpre).not.setOf
  have hhm : Measurable fun F : EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)) ↦
      {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫ :=
    (measurable_one.indicator hS).mul
      (Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable
  have hh0 : ∀ F : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)),
      0 ≤ {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫ :=
    fun F ↦ mul_nonneg (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) F) (Real.exp_pos _).le
  have hnorm : ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3
      ↦ towerSize L N k) i))) 1 a p ^ 2 = ‖G‖ ^ 2 := by
    rw [← hGa, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hpair : ∀ F : CubicalCell (Fin 3 → ZMod (towerSize L N k)) (Fin 3) 2 → ℝ,
      ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
          towerSize L N k) i))) 1 a p * F p =
        ⟪G, plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)⟫ := by
    intro F
    rw [← hGa, LinearIsometryEquiv.inner_map_map]
    simp [PiLp.inner_apply, mul_comm]
  have key : ((∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) : ℝ) : ℂ) =
      (Real.exp (‖G‖ ^ 2 / 2) : ℂ) *
        (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
            towerSize L N k) i))) r 1,
          {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) r 1 c = 0}.indicator (fun c ↦
            (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
              (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)) (fun μ ↦ fromBlocks (σ
                  μ) 0 0 (-σ μ)) w ρ Mch
                (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField (c + ((a, (0 :
                    cocycles ℤ
                  (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k)
                      i))) (1 + 1))) :
                    Configuration _ r 1)))).det *
              (({F : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i)) (Fin 3)
                  2 → ℝ |
          plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) ∉ towerGood (Fin 3) L b k N
            (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)}.indicator 1 (fieldStrength _ r 1 c) : ℝ) : ℂ)) c) /
        (∫ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
            towerSize L N k) i))) r 1,
          {c | fluxSector (fun _ : Fin 3 ↦ towerSize L N k) r 1 c = 0}.indicator (fun c ↦
            (Real.exp (-((∑ p, fieldStrength _ r 1 c p ^ 2) / 2)) : ℂ) *
              (chamberDirac (cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)) (fun μ ↦ fromBlocks (σ
                  μ) 0 0 (-σ μ)) w ρ Mch
                (cubicBackground (fun _ : Fin 3 ↦ towerSize L N k) 1 * linkField c)).det) c) := by
    rw [← hnorm, ← h2a]
    refine (congrArg Complex.ofReal
      ((integral_map hrel.aemeasurable hhm.aestronglyMeasurable).trans
        (integral_map measurable_fieldStrength.aemeasurable
          (hhm.comp hrel).aestronglyMeasurable))).trans ?_
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    beta_reduce
    rw [complexSourcePairing_ofReal, fieldStrength_configurationCongr, hpair,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    congr 1
    congr 1
    by_cases hc : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) r 1
            c)) - G ∈ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)
    · have h1 : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (fieldStrength (fun ν ↦
        cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) r 1 c)) ∉
          {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)} := fun h ↦ h hc
      have h2 : fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν
          1)) r 1 c - coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
              towerSize L N k) i))) 1 a ∉ {F : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦
                  towerSize L N k) i)) (Fin 3) 2 → ℝ |
          plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) ∉ towerGood (Fin 3) L b k N
            (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)} := fun h ↦ h (by
        rw [WithLp.toLp_sub, map_sub, hGa]
        exact hc)
      simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
    · have h2 : fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν
        1)) r 1 c - coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
            towerSize L N k) i))) 1 a ∈ {F : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦
                towerSize L N k) i)) (Fin 3) 2 → ℝ |
          plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F) ∉ towerGood (Fin 3) L b k N
            (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
            (towerCurlScale L (Fin 3) k * p)} := by
        change plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (fieldStrength (fun ν ↦
            cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) r 1 c -
          coboundary (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k)
              i))) 1 a)) ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)
        rw [WithLp.toLp_sub, map_sub, hGa]
        exact hc
      have h1 : plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 (fieldStrength (fun ν ↦
          cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1)) r 1 c)) ∈
          {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)} := hc
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h2, Pi.one_apply]
  have hint : ∫ F, {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}.indicator 1 F * Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) σ w ρ Mch r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
            r 1)).map fun F ↦ plaquetteRelabel 2 (towerSize L N k) (WithLp.toLp 2 F)) ≤ √(18 * (N :
                ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (‖G‖ ^ 2) := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hh0) hhm.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) (le_trans (le_of_eq
      (lintegral_congr fun F ↦ ?_)) (lintegral_indicator_mul_exp_inner_le_sqrt hL hL2 k N b hσ hσσ
        hw hρ1 Mch hr hl hk hm hv h28 hC₀ hp G hG))
    by_cases hF : F ∈ {F | F - G ∉ towerGood (Fin 3) L b k N
          (fun j ↦ (v + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀)
          (towerCurlScale L (Fin 3) k * p)}
    · rw [Set.indicator_of_mem hF, Set.indicator_of_mem hF, Pi.one_apply, Pi.one_apply, one_mul,
        one_mul]
    · rw [Set.indicator_of_notMem hF, Set.indicator_of_notMem hF, zero_mul, zero_mul,
        ENNReal.ofReal_zero]
  refine ⟨?_, mul_nonneg (Real.exp_pos _).le (integral_nonneg hh0), ?_⟩
  · rw [Complex.ofReal_mul, key, mul_div_assoc, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.exp_add, show -‖G‖ ^ 2 / 2 + ‖G‖ ^ 2 / 2 = 0 by ring, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  · calc _ ≤ Real.exp (-‖G‖ ^ 2 / 2) * (√(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (‖G‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
      _ = √(18 * (N : ℝ) ^ 3 * Real.exp (-v ^ p₀ / 2) +
        6 * (N : ℝ) ^ 3 * Real.exp (-(p - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (‖G‖ ^ 2 / 2) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          ring

end AbelianGauge
