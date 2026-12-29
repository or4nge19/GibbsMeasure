/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberExternalShift
public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux

/-!
# The modulus of the normalised external partition function

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19180–19185: "The source-shift identity
also gives, for complex marks, `|Φ̊(t)| ≤ exp(v_η/(2e²) ∑_c (Im t_c)²)`. It follows directly by
bounding the expectation of the real exponential and canceling its real quadratic
normalization." Here at every complex source `a` of the native zero-flux law on the cubic torus:
`‖Z(a) / Z(0)‖ ≤ exp(|d Im a|²/2)`.

* Weaker than the print, first: the zero-flux-law form `Z(a) / Z(0)` (`chamberExternalPartition`
  at the antiperiodic background); the identification of `Φ̊(t)` with it at `a = a(t)` and
  `|d Im a(t)|² = v_η e^{-2} ∑_c (Im t_c)²` (disjoint supports, l.19158–19160) are not stated; the
  hypotheses of `lintegral_exp_inner_map_zeroFluxLaw_le`; "on `|t|_∞ ≤ t_2` this is at most
  `e^{𝐃/2}`" (l.19186–19187) is not stated.
* `norm_chamberExternalPartition_div_le_exp`: the bound, from `integral_zeroFluxLaw_cexp_pairing_eq`
  and the Gaussian domination of the relabelled zero-flux law.

## References

* QED3.tex 31a47c5 l.19180–19187, prop:external-shift l.16943–16952,
  eq:interacting-zero-flux-Gaussian.
-/

@[expose] public section

noncomputable section

open MeasureTheory LatticeGauge LatticeGauge.Abelian CubicalCochain CubicalCell AffineSignedPerm
  Matrix
open scoped RealInnerProductSpace

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The modulus of the normalised external partition function** (QED3.tex 31a47c5
l.19180–19185). Weaker than the print, first: the zero-flux-law form `Z(a) / Z(0)` at a complex
source `a`, not the print's `Φ̊(t)` (the identification `a = a(t)`,
`|d Im a(t)|² = v_η e^{-2} ∑_c (Im t_c)²` is not stated); the hypotheses of
`lintegral_exp_inner_map_zeroFluxLaw_le`. On the cubic torus of side `m`, for the doubled spins
of Hermitian `σ` with the Clifford relations, weights `w_i ≠ 0` with nonnegative ends, `|ρ| < 1`,
every `M`, `r > 0`, every Euclidean parametrisation `f` of the transverse space and EVERY complex
source `a`: `‖Z(a) / Z(0)‖ ≤ exp(⟨d Im a, d Im a⟩ / 2)` (the source shift
`Z(a)/Z(0) = e^{-⟨d a, d a⟩/2} μ̄(e^{⟨d a, F⟩})`, the bound of the modulus of the expectation by the
expectation of `e^{⟨d Re a, F⟩}`, its Gaussian domination, and `Re⟨d a, d a⟩ = |d Re a|² - |d Im
a|²`). -/
theorem norm_chamberExternalPartition_div_le_exp {m : ℕ} [NeZero m]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1)
    (M : ℝ) {r : ℝ} (hr : 0 < r) {l : List (Fin 3)} (hl : l.Nodup)
    (hk : 2 + 1 < 2 + l.length) (hm : ∀ μ ∈ l, 2 ≤ m)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (f : F →ₗᵢ[ℝ] EuclideanSpace ℝ
      (CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ m) i)) (Fin 3) 1))
    (hf : ∀ x, x ∈ Set.range f ↔ ∀ u ∈ cocycles ℝ (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun
        _ : Fin 3 ↦ m) i))) 1, ∑ c, u c * x.ofLp c = 0)
    (a : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ m) i)) (Fin 3) 1 → ℂ) :
    ‖chamberExternalPartition (r := r) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ m) 1) f a /
        chamberExternalPartition (r := r) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ m) 1) f 0‖ ≤
      Real.exp ((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin
          3 ↦ m) i))) 1 (fun b ↦ (a b).im) p ^ 2) / 2) := by
  have h := integral_zeroFluxLaw_cexp_pairing_eq (n := fun _ : Fin 3 ↦ m) σ w ρ M hr hσ f hf a
  have hZ : chamberExternalPartition (r := r) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ m) 1) f a /
        chamberExternalPartition (r := r) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M
          (cubicBackground (fun _ : Fin 3 ↦ m) 1) f 0 =
      Complex.exp (-(complexSourceEnergy a / 2)) *
        ∫ c, Complex.exp (complexSourcePairing a (configurationCongr r 1 (cubicProjHom_steps (fun _
            : Fin 3 ↦ m)).symm c)) ∂zeroFluxLaw σ w ρ M r := by
    rw [h, mul_div_assoc, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero,
      one_mul]
  have hda : ∀ p, coboundary (R := ℂ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
      m) i))) 1 a p =
      ((coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m) i))) 1
          (fun b ↦ (a b).re) p : ℝ) : ℂ) +
        Complex.I * ((coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin
            3 ↦ m) i))) 1 (fun b ↦ (a b).im) p : ℝ) : ℂ) := by
    intro p
    rw [coboundary_apply_eq_sum, coboundary_apply_eq_sum, coboundary_apply_eq_sum]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    conv_lhs => rw [← Complex.re_add_im (a c)]
    ring
  have hRe_pair : ∀ c : Configuration (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦
      m) i))) r 1, (complexSourcePairing a c).re =
      ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m)
          i))) 1 (fun b ↦ (a b).re) p * fieldStrength _ r 1 c p := by
    intro c
    simp only [complexSourcePairing, Complex.re_sum, hda, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  have hRe_E : (complexSourceEnergy a).re =
      ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m)
          i))) 1 (fun b ↦ (a b).re) p ^ 2 -
        ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m)
            i))) 1 (fun b ↦ (a b).im) p ^ 2 := by
    simp only [complexSourceEnergy, Complex.re_sum, hda, sq, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.mul_im]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  obtain ⟨G, hGa⟩ : ∃ G : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod m) (Fin 3)),
      plaquetteRelabel 2 m (WithLp.toLp 2 (coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀
          i, ZMod ((fun _ : Fin 3 ↦ m) i))) 1 (fun b ↦ (a b).re))) = G :=
    ⟨_, rfl⟩
  have hnorm : ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3
      ↦ m) i))) 1 (fun b ↦ (a b).re) p ^ 2 = ‖G‖ ^ 2 := by
    rw [← hGa, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hpair : ∀ F : CubicalCell (Fin 3 → ZMod m) (Fin 3) 2 → ℝ,
      ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m)
          i))) 1 (fun b ↦ (a b).re) p * F p =
        ⟪G, plaquetteRelabel 2 m (WithLp.toLp 2 F)⟫ := by
    intro F
    rw [← hGa, LinearIsometryEquiv.inner_map_map]
    simp [PiLp.inner_apply, mul_comm]
  have hrel : Measurable fun F : CubicalCell (Fin 3 → ZMod m) (Fin 3) 2 → ℝ ↦
      plaquetteRelabel 2 m (WithLp.toLp 2 F) :=
    ((plaquetteRelabel 2 m).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hg : Measurable fun F : EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod m) (Fin 3)) ↦
      Real.exp ⟪G, F⟫ :=
    (Real.continuous_exp.comp (continuous_const.inner continuous_id)).measurable
  have hconv : ∫ c, Real.exp (∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod
      ((fun _ : Fin 3 ↦ m) i))) 1 (fun b ↦ (a b).re) p *
      fieldStrength _ r 1 (configurationCongr r 1 (cubicProjHom_steps (fun _ : Fin 3 ↦ m)).symm c)
          p) ∂zeroFluxLaw σ w ρ M r =
      ∫ F, Real.exp ⟪G, F⟫
        ∂(((zeroFluxLaw (m := fun _ : Fin 3 ↦ m) σ w ρ M r).map
          (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ m) (Pi.single ν 1)) r 1)).map
            fun F ↦ plaquetteRelabel 2 m (WithLp.toLp 2 F)) := by
    refine Eq.symm ((integral_map hrel.aemeasurable hg.aestronglyMeasurable).trans
      ((integral_map measurable_fieldStrength.aemeasurable
        (hg.comp hrel).aestronglyMeasurable).trans ?_))
    refine integral_congr_ae (ae_of_all _ fun c ↦ ?_)
    beta_reduce
    rw [fieldStrength_configurationCongr, hpair, Function.comp_apply]
  have hI : ‖∫ c, Complex.exp (complexSourcePairing a (configurationCongr r 1 (cubicProjHom_steps
      (fun _ : Fin 3 ↦ m)).symm c)) ∂zeroFluxLaw σ w ρ M r‖ ≤
      Real.exp ((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin
          3 ↦ m) i))) 1 (fun b ↦ (a b).re) p ^ 2) / 2) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Complex.norm_exp, hRe_pair]
    rw [hconv, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun F ↦ (Real.exp_pos ⟪G, F⟫).le)
      hg.aestronglyMeasurable]
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le
      ((lintegral_exp_inner_map_zeroFluxLaw_le hσ hσσ hw hw0 hwl hρ M hr hl hk hm G).trans ?_)
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    rw [hnorm]
    have hproj := (exactCurvatureSpace (Fin 3) m).norm_starProjection_apply_le G
    gcongr
  rw [hZ, norm_mul, Complex.norm_exp, Complex.neg_re, Complex.div_ofNat_re, hRe_E]
  calc Real.exp (-((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ :
      Fin 3 ↦ m) i))) 1 (fun b ↦ (a b).re) p ^ 2 -
        ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m)
            i))) 1 (fun b ↦ (a b).im) p ^ 2) / 2)) *
        ‖∫ c, Complex.exp (complexSourcePairing a (configurationCongr r 1 (cubicProjHom_steps (fun
            _ : Fin 3 ↦ m)).symm c)) ∂zeroFluxLaw σ w ρ M r‖ ≤
      Real.exp (-((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ :
          Fin 3 ↦ m) i))) 1 (fun b ↦ (a b).re) p ^ 2 -
        ∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ m)
            i))) 1 (fun b ↦ (a b).im) p ^ 2) / 2)) *
        Real.exp ((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ :
            Fin 3 ↦ m) i))) 1 (fun b ↦ (a b).re) p ^ 2) / 2) :=
      mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le
    _ = Real.exp ((∑ p, coboundary (R := ℝ) (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ :
        Fin 3 ↦ m) i))) 1 (fun b ↦ (a b).im) p ^ 2) / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring

end AbelianGauge
