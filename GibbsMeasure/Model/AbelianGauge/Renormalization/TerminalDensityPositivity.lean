/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Probability.Distributions.Gaussian.OpenPos
public import GibbsMeasure.Mathlib.MeasureTheory.Function.AENonnegOfSetIntegral
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TowerObservableUnits
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPartitionFree
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberRealInverses

/-!
# The positivity of the terminal density at real marks

QED3.tex 31a47c5, proof of prop:interacting-complement, l.19120–19138: the density
`χ_*(A) Y_*^x(A + c_θ; 𝒞(t))` of the small-field measure is nonnegative at real marks, a fact
that "does not follow from the formal Grassmann representation". For real marks the fine law
`ν^{θ,a(t)}` is nonnegative; by eq:term-Borel-observable its integrals against nonnegative bounded
Borel `Φ` are the integrals of `Φ χ_* Y_*^x` against `m_*`; the density is continuous, and every
point of `{χ_* = 1}` in the support of `m_*` has neighbourhoods of positive `m_*`-measure inside
`{χ_* = 1}` (approach along `u A`, `u ↑ 1`, l.19137–19138).

* Weaker than the print, first: the density is the carrier's iterated box density
  `towerFineDensity` (the right side of eq:term-iterated-density) in the printed units of
  `setIntegral_towerGood_fineWeight_eq_printedUnits`, at a REAL fine external field `r` (real
  marks, the seam field of the antiperiodic character, or `0`); its identification with
  `Y_*^x(·; 𝒞(t))` is eq:term-iterated-density at an external connection, not stated here. The
  points are those of the range of the terminal field, `A ∈ range (c_k⁻¹ • A_*)`, the support of
  `m_*` (the print reads it as `V_t(T_*^0)`, on which `m_*` is nondegenerate, l.13908–13912; that
  identification is not used). Strict positivity (l.19140–19141, from prop:interacting-factor) is
  not stated.
* `fineWeight_ofReal_pos`: the fine weight of the doubled spins is positive at every real field,
  at every mass `m` with `M + m - ρ/2 Σw > 0` (no sign on `m`).
* `exists_norm_towerFineDensity_le`: the iterated box density is bounded.
* `measure_inter_terminalSmall_ne_zero`: every neighbourhood `U` of a point of
  `{χ_* = 1} ∩ supp m_*` has `m_*(U ∩ {χ_* = 1}) ≠ 0`, for `p_* > 0`.
* `towerFineDensity_nonneg_of_mem_terminalSmall`: the positivity, at every such point.

## References

* QED3.tex 31a47c5 thm:term-density l.14140–14163, prop:interacting-complement l.19067–19172.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory LatticeGauge LatticeGauge.Abelian AffineSignedPerm
open scoped ComplexOrder

namespace AbelianGauge

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The fine weight is positive at every real field** (QED3.tex 31a47c5 l.19122–19123, "for
real marks, the original fine law is nonnegative"): for the doubled spins `diag(σ_μ, -σ_μ)` of
Hermitian `σ`, nonnegative weights, `ρ ≥ 0`, `M - ρ/2 Σw > 0` and `M + m - ρ/2 Σw > 0` (no sign
on `m`: a negative mass of size below `M - ρ/2 Σw` is allowed),
`w_N(B) = e^{-ε^v |X|} det 𝒟_{M+m}[e^{iqB}] / det 𝒟_M[1] > 0` for every real link field `B`. -/
theorem fineWeight_ofReal_pos (T : ℕ) [NeZero T] {σ : Fin 3 → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {M m : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i) (hm : 0 < M + m - ρ / 2 * ∑ i, w i) (εv q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℝ) :
    0 < fineWeight (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ εv q M m
      (fun l ↦ (B l : ℂ)) := by
  have hnum : 0 < det (chamberDiracC (ZMod.torusCast T) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
      w ρ (M + m) (linkPhaseC q fun l ↦ (B l : ℂ))) := by
    rw [linkPhaseC_ofReal_eq_circle, chamberDiracC_coe]
    exact det_chamberDirac_fromBlocks_neg_pos (ZMod.torusCast T) w ρ (M + m) hσ hρ hw
      (by linarith) _
  have hden := det_chamberDiracC_one_pos T hσ hw hρ hM
  rw [fineWeight, ← ofReal_re_eq_of_pos hnum, ← ofReal_re_eq_of_pos hden, ← Complex.ofReal_mul,
    ← Complex.ofReal_div]
  exact Complex.zero_lt_real.2 (div_pos (mul_pos (Real.exp_pos _) (Complex.pos_iff.1 hnum).1)
    (Complex.pos_iff.1 hden).1)

/-- **The iterated box density is bounded**: `|Y(A)| ≤ C` for every terminal field `A`, the fine
weight being bounded on the real fields plus `a` and the box measure finite. -/
theorem exists_norm_towerFineDensity_le {n : ℕ} {L : ℕ} [NeZero L]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin (n + 1)) L)) (k N : ℕ) [NeZero N]
    (qb : Fin k → ℝ) (εv q M m : ℝ)
    (a : LatticeLink (Fin (n + 1) → ZMod (towerSize L N k)) (Fin (n + 1)) → ℂ) :
    ∃ C, ∀ A, ‖towerFineDensity L γ w ρ b k N qb εv q M m a A‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_fineWeight_le (ZMod.torusCast (towerSize L N k)) γ w ρ εv q M m a
  refine ⟨C * (Measure.pi fun _ : TowerBasisIndex (Fin (n + 1)) L κ N k ↦ gaussianReal 0 1).real
    (towerBox (Fin (n + 1)) L k N qb), fun A ↦ ?_⟩
  unfold towerFineDensity
  exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun z _ ↦ hC _

variable {L : ℕ} [NeZero L]

/-- **The terminal law charges `{χ_* = 1}` near each of its points** (QED3.tex 31a47c5
l.19132–19138): in the printed units of `setIntegral_towerGood_fineWeight_eq_printedUnits`
(`m_* = (A ↦ c_k⁻¹ A)_* m_*^car`), for `p > 0` and a point `A` of `{χ_* = 1}` in the range of the
terminal field (the support of `m_*`), every neighbourhood `U` of `A` has
`m_*(U ∩ {χ_* = 1}) ≠ 0`: the points `u A`, `0 < u < 1`, lie in the open set `{|dB|_∞ < p}` and
tend to `A`, and the standard Gaussian charges every nonempty open set. -/
theorem measure_inter_terminalSmall_ne_zero (hL : Odd L) (k N : ℕ) [NeZero N] {p : ℝ}
    (hp : 0 < p) {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ terminalSmall (Fin 3) N p)
    (hA' : A ∈ Set.range fun x ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N x) :
    ∀ U ∈ nhds A, ((towerTerminalLaw (Fin 3) L k N).map
      fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A) (U ∩ terminalSmall (Fin 3) N p) ≠ 0 := by
  intro U hU
  have hlin0 : ∀ (u : ℝ) (y : EuclideanSpace ℝ (TowerCoord (Fin 3) L N k)),
      towerTerminalField (Fin 3) L k N (u • y) = u • towerTerminalField (Fin 3) L k N y := by
    intro u y
    have e : towerTerminalCoord (Fin 3) L (u • y).ofLp =
        u • towerTerminalCoord (Fin 3) L y.ofLp := by
      funext l
      simp [towerTerminalCoord]
    rw [towerTerminalField, towerTerminalField, e, Matrix.mulVec_smul]
  set T : EuclideanSpace ℝ (TowerCoord (Fin 3) L N k) → LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ :=
    fun x ↦ (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N x with hT
  have hTc : Continuous T := by
    rw [hT]
    exact (continuous_const : Continuous fun _ : EuclideanSpace ℝ (TowerCoord (Fin 3) L N k) ↦
      (towerCurlScale L (Fin 3) k)⁻¹).smul (continuous_towerTerminalField (ι := Fin 3) (L := L) k N)
  have hTs : ∀ (u : ℝ) y, T (u • y) = u • T y := by
    intro u y
    simp only [hT]
    rw [hlin0]
    exact smul_comm _ _ _
  obtain ⟨x, rfl⟩ := hA'
  have hA2 : ∀ pl, |Abelian.curl (Pi.single · 1) (T x) pl| ≤ p := by
    simpa only [terminalSmall, Set.mem_ofPred_eq] using hA
  have hlim : Filter.Tendsto (fun u : ℝ ↦ u • T x) (nhdsWithin 1 (Set.Iio 1)) (nhds (T x)) := by
    have h : Filter.Tendsto (fun u : ℝ ↦ u • T x) (nhds 1) (nhds ((1 : ℝ) • T x)) :=
      (continuous_id.smul continuous_const).tendsto 1
    rw [one_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨u, hu, hu01⟩ := ((hlim.eventually_mem (interior_mem_nhds.2 hU)).and
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT zero_lt_one) fun u hu ↦ hu)).exists
  set W : Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :=
    {B | ∀ pl, |Abelian.curl (Pi.single · 1) B pl| < p} with hW
  have hWo : IsOpen W := by
    have e : W = ⋂ pl, {B | |Abelian.curl (Pi.single · 1) B pl| < p} := by
      ext B
      simp [hW]
    rw [e]
    exact isOpen_iInter_of_finite fun pl ↦ isOpen_lt (continuous_abs.comp
      ((continuous_apply pl).comp (LinearMap.continuous_of_finiteDimensional _))) continuous_const
  have hWS : W ⊆ terminalSmall (Fin 3) N p := fun B hB ↦ by
    simp only [hW, Set.mem_ofPred_eq] at hB
    simp only [terminalSmall, Set.mem_ofPred_eq]
    exact fun pl ↦ (hB pl).le
  have huW : u • T x ∈ W := by
    simp only [hW, Set.mem_ofPred_eq]
    intro pl
    rw [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hu01.1]
    have h1 := hA2 pl
    have h0 := abs_nonneg (Abelian.curl (Pi.single · 1) (T x) pl)
    nlinarith [hu01.1, hu01.2]
  have hV : IsOpen (interior U ∩ W) := isOpen_interior.inter hWo
  have hne : (T ⁻¹' (interior U ∩ W)).Nonempty :=
    ⟨u • x, by rw [Set.mem_preimage, hTs]; exact ⟨hu, huW⟩⟩
  have key := (hV.preimage hTc).measure_ne_zero
    (stdGaussian (EuclideanSpace ℝ (TowerCoord (Fin 3) L N k))) hne
  have hmap : (stdGaussian (EuclideanSpace ℝ (TowerCoord (Fin 3) L N k))).map T =
      (towerTerminalLaw (Fin 3) L k N).map fun A ↦ (towerCurlScale L (Fin 3) k)⁻¹ • A := by
    rw [towerTerminalLaw_eq k N hL, Measure.map_map (measurable_const_smul _)
      (continuous_towerTerminalField (ι := Fin 3) (L := L) k N).measurable]
    rfl
  intro h0
  apply key
  rw [← Measure.map_apply hTc.measurable hV.measurableSet, hmap]
  exact measure_mono_null (Set.inter_subset_inter interior_subset hWS) h0

/-- **The density of the small-field measure is nonnegative at real marks** (QED3.tex 31a47c5
l.19120–19141). Weaker than the print, first: the density is the iterated box density
`towerFineDensity` (the right side of eq:term-iterated-density; its identification with
`Y_*^x(·; 𝒞(t))` is owed) at a real fine external field `r`, in the printed units of
`setIntegral_towerGood_fineWeight_eq_printedUnits` (`c_k = towerCurlScale`,
`c_θ = θ/(q c_k N)`), and the points are those of `{χ_* = 1}` (`p > 0`) in the support of `m_*`
(the range of `c_k⁻¹ A_*`; the print's `V_t(T_*^0)` by l.13908–13912, not used here); strict
positivity is not stated. For the
doubled spins of Hermitian `σ`, nonnegative weights, `ρ ≥ 0`, `M - ρ/2 Σw > 0`, `m ≥ 0`, every
real twist `θ`: `0 ≤ Y_r(c_k (A + c_θ))`. The proof is the print's: the identity
eq:term-Borel-observable with `Φ = 1_t` and the positive fine weight give nonnegative integrals
over every Borel `t ∩ {χ_* = 1}`, hence a density nonnegative almost everywhere there, and
everywhere on the support by continuity (`measure_inter_terminalSmall_ne_zero`). -/
theorem towerFineDensity_nonneg_of_mem_terminalSmall (hL : Odd L) (k N : ℕ) [NeZero N]
    {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian) {w : Fin 4 → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {M m : ℝ} (hM : 0 < M - ρ / 2 * ∑ i, w i)
    (hm : 0 ≤ m) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (qb : Fin k → ℝ) (εv q : ℝ)
    (r : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ) {p : ℝ} (hp : 0 < p)
    (θ : Fin 3 → ℝ) {A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ}
    (hA : A ∈ terminalSmall (Fin 3) N p)
    (hA' : A ∈ Set.range fun x ↦
      (towerCurlScale L (Fin 3) k)⁻¹ • towerTerminalField (Fin 3) L k N x) :
    0 ≤ towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
      (fun l ↦ (r l : ℂ))
      (towerCurlScale L (Fin 3) k •
        (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))) := by
  have := isProbabilityMeasure_towerTerminalLaw (ι := Fin 3) (L := L) k N
  have hfc : Continuous fun A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      towerFineDensity L (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b k N qb εv q M m
        (fun l ↦ (r l : ℂ))
        (towerCurlScale L (Fin 3) k •
          (A + fun l ↦ θ l.dir / (q * towerCurlScale L (Fin 3) k * N))) :=
    (continuous_towerFineDensity _ w ρ b k N qb εv q M m _).comp
      ((continuous_const_smul _).comp (continuous_id.add continuous_const))
  obtain ⟨C, hC⟩ := exists_norm_towerFineDensity_le (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b
    k N qb εv q M m (fun l ↦ (r l : ℂ))
  have hS := (isClosed_terminalSmall (ι := Fin 3) N p).measurableSet
  have hcnn : ∀ (ν : Measure (EuclideanSpace ℝ
      (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))) (g : _ → ℂ),
      (∀ F, 0 ≤ g F) → 0 ≤ ∫ F, g F ∂ν := by
    intro ν g hg
    have hgr : ∀ F, g F = ((g F).re : ℂ) := fun F ↦
      Complex.eq_re_of_ofReal_le (by rw [Complex.ofReal_zero]; exact hg F)
    rw [integral_congr_ae (ae_of_all _ hgr), integral_complex_ofReal]
    exact Complex.zero_le_real.2 (integral_nonneg fun F ↦ (Complex.nonneg_iff.1 (hg F)).1)
  have hpos : ∀ X : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) → ℝ,
      0 < fineWeight (ZMod.torusCast (towerSize L N k)) (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ))
        w ρ εv q M m ((fun l ↦ (X l : ℂ)) + fun l ↦ (r l : ℂ)) := fun X ↦ by
    have e : ((fun l ↦ (X l : ℂ)) + fun l ↦ (r l : ℂ)) = fun l ↦ ((X l + r l : ℝ) : ℂ) := by
      funext l
      simp
    rw [e]
    exact fineWeight_ofReal_pos (towerSize L N k) hσ hw hρ hM (by linarith) εv q _
  refine Set.mem_Ici.1 ((hfc.continuousWithinAt (x := A)).mem_of_ae_restrict_mem isClosed_Ici hS
    (measure_inter_terminalSmall_ne_zero hL k N hp hA hA') ?_)
  refine Filter.Eventually.mono ?_ fun y hy ↦ Set.mem_Ici.2 hy
  refine ae_restrict_nonneg_of_forall_setIntegral_nonneg (Integrable.of_bound
    hfc.aestronglyMeasurable C (ae_of_all _ fun A ↦ hC _)) fun t ht ↦ ?_
  have hΦm : Measurable fun y : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ ↦
      ((t.indicator (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp (measurable_const.indicator ht)
  have hΦC : ∀ y : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ,
      ‖((t.indicator (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ)‖ ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ t <;> simp [hy]
  have hB := setIntegral_towerGood_fineWeight_eq_printedUnits hL k N
    (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ b qb p _ hΦm hΦC εv q M m (fun l ↦ (r l : ℂ)) θ
  rw [Set.inter_comm, ← setIntegral_indicator ht]
  refine LE.le.trans_eq ?_ ((integral_congr_ae (ae_of_all _ fun y ↦ ?_)).trans hB.symm).symm
  · refine hcnn _ _ fun F ↦ ?_
    exact mul_nonneg (Complex.zero_le_real.2 (Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _))
      (hpos _).le
  · by_cases hy : y ∈ t <;> simp [hy]

end AbelianGauge
