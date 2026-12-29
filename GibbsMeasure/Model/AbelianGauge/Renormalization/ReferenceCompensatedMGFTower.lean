/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ReferenceCompensatedMGF
public import GibbsMeasure.Model.AbelianGauge.ReferenceCellCurvature
public import GibbsMeasure.Model.AbelianGauge.ChamberExternalShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ExternalPartitionTower
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ComplementSplit
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalMatterNormalization
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberActivitySpace

/-!
# The compensated generating function of the reference cells as the tower's twist average

QED3.tex 31a47c5 eq:external-generating-cells (l.17030–17033): for the marks `X_c = ⟨d â_c, F⟩`
of the reference cells, `E exp ∑_c (z_c X_c - v_η z_c²/2) = Φ̊(e z)`, with
`Φ̊(t) = Z^x(a(t)) / Z^x(0)` and `a(t) = e⁻¹ ∑_c t_c â_c` (eq:external-reference-partition,
l.17017–17024). On the tower torus `Φ̊` is the ratio of the tower's twist averages of the fine
weight, and that ratio splits into the small-field part and the complement, `Φ̊ = R_sf + L_c`
(eq:interacting-small-field-representation l.19081–19087 and the complement `L` after it).

* `coboundary_sum_mul_periodizedSource`: `d (∑_u x_u e⁻¹ â_{κ u}) = ∑_u x_u e⁻¹ d â_{κ u}`.
* `ofReal_referenceCompensatedMGF_eq_twistAverage_fineWeight_div`: at real marks, the
  compensated generating function of the reference cells is the ratio of the tower's twist
  averages at the external field `a(t)`.
* `ofReal_referenceCompensatedMGF_comp_symm_eq_of_split`: the same read through an equivalence
  of a finite set of marked cells with the reference cells, as `ψ = Φ = R_sf + L_c` on the real
  box.

## References

* QED3.tex 31a47c5: l.17017–17033, l.19081–19087.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open scoped ComplexOrder ContDiff

namespace AbelianGauge

open Extraction

/-- **The curvature of the field of the marks** (QED3.tex 31a47c5 l.17144–17146 and
eq:cells-source-curvature, periodized, summed over the marks): on the torus `(ℤ/n)³`, for a
continuous two-form `β` supported in `‖y - z‖ ≤ r`, placed at `v`, every labelling `κ` of a
finite mark type by cells, every real `e` and real marks `x`,
`d (∑_u x_u e⁻¹ â_{κ u}) = ∑_u x_u e⁻¹ d â_{κ u}`, `d â_c` the periodized cell sample
`referenceCellSample` (`coboundary_periodizedSource`). -/
theorem coboundary_sum_mul_periodizedSource {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, Continuous (β μ ν)) {z : ProbeSpace} {r : ℝ}
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) (n p : ℕ)
    (v : ProbeSpace) {ι : Type*} [Fintype ι] (κ : ι → Fin 3 → ℕ) (e : ℝ) (x : ι → ℝ) :
    coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
        (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
          (referenceCellForm p η v β (κ u)) b)) =
      fun σ ↦ ∑ u, x u * e⁻¹ * referenceCellSample n p η v β (κ u) σ := by
  have hcont := continuous_referenceCellForm hβ p η v
  have hsuppc : ∀ d, ∀ μ ν y, referenceCellForm p η v β d μ ν y ≠ 0 →
      ‖y - wallCentre p (η / 2) d (z + v)‖ ≤ r :=
    fun d ↦ wallForm_support (translateForm_support hsupp _) p (η / 2) d
  have hd : ∀ u, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ n) i))) 1
      ⇑(periodizedSource (fun _ ↦ n) η (referenceCellForm p η v β (κ u))) =
      ⇑(referenceCellSample n p η v β (κ u)) := fun u ↦
    coboundary_periodizedSource hη (hcont (κ u)) (hsuppc (κ u))
  have hfun : (fun b ↦ ∑ u, x u * (e⁻¹ * periodizedSource (fun _ ↦ n) η
      (referenceCellForm p η v β (κ u)) b)) =
      ∑ u, (x u * e⁻¹) • ⇑(periodizedSource (fun _ ↦ n) η
        (referenceCellForm p η v β (κ u))) := by
    funext b
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hfun, map_sum]
  funext σ
  simp only [coboundary_smul, hd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- WEAKER THAN THE PRINT, said first: at real marks `t` (the print's `z` real); the generating
function in the tower's form (the ratio of the tower's twist averages of the fine weight, not
`Z^x(a(t)) / Z^x(0)` on the reference torus); the placement in the margin form `hadm` of
`sum_sq_coboundary_sum_mul_periodizedSource`. The weights `w ≥ 0`, `ρ ≥ 0`, the mass `μ₀ > 0`,
the shift `m` and `ε^v` are binders at that generality.
**eq:external-generating-cells in the tower's measure** (QED3.tex 31a47c5 l.17030–17033 with
eq:external-reference-partition l.17017–17024): on the tower torus `(ℤ/T)³`, `T = L^k N = L p`,
`L` odd, for the `(2L)³` reference cells of side `pη/2` of a smooth probe `β` supported in
`‖y - z‖ ≤ r` with an admitted placement `η w_l`, every real `e` and every real `t`, the
compensated generating function `ψ(t) = e^{-v_η ∑_c (t_c/e)²/2} E⁽⁰⁾ e^{∑_c (t_c/e) X_c}` of the
zero-flux law at the mass `μ₀ + m` and the charge `q` is `ν̄^{a(t)}(F_N) / ν̄(F_N)`, the ratio of
the tower's twist averages of the fine weight (`M₀ = ρ/2 ∑ w + μ₀`, shift `m`) at the real
external field `a(t) = e⁻¹ ∑_c t_c â_c`. Proof: the source shift on the zero-flux law
(`integral_zeroFluxLaw_cexp_pairing_eq`), whose energy `‖d a(t)‖² = e⁻² v_η ∑_c t_c²`
(`sum_sq_coboundary_sum_mul_periodizedSource`, the cells are orthogonal) cancels the
compensation, and `chamberExternalPartition_div_eq_twistAverage_fineWeight_div`. -/
theorem ofReal_referenceCompensatedMGF_eq_twistAverage_fineWeight_div {L : ℕ} [NeZero L]
    (hL : Odd L) (k N : ℕ) [NeZero N] {p : ℕ} (hn : towerSize L N k = L * p) {q : ℝ}
    (hq : 0 < q) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (m εv : ℝ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r)
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) (wl : ProbeLattice)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + latticePoint η wl) μ ∧
      (z + latticePoint η wl) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    (e : ℝ) (t : (Fin 3 → Fin (2 * L)) → ℝ) :
    (referenceCompensatedMGF (towerSize L N k) p L w ρ (μ₀ + m) q η e (latticePoint η wl) β t :
        ℂ) =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ((∑ a, t a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ))
                    (LatticeLink.equivCubicalCell l)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) := by
  classical
  obtain ⟨V, hV⟩ := (matterPartition_twistAverage_hypotheses_witness (towerSize L N k)).1
  have hγ : (chamberGamma : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) =
      fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ) := rfl
  have hM₀ : 0 < ρ / 2 * ∑ i, w i + μ₀ - ρ / 2 * ∑ i, w i :=
    sub_pos.2 (lt_add_of_pos_right _ hμ₀)
  have hM : ρ / 2 * ∑ i, w i + μ₀ + m = μ₀ + m + ρ / 2 * ∑ i, w i := by ring
  have htower := chamberExternalPartition_div_eq_twistAverage_fineWeight_div hL k N hq
    isHermitian_pauli hw hρ (ρ / 2 * ∑ i, w i + μ₀) m εv hM₀ V.subtypeₗᵢ hV
    (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      ((∑ a : Fin 3 → Fin (2 * L), t a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ))
          (LatticeLink.equivCubicalCell l)) : ℝ) : ℂ))
  simp only [Equiv.apply_symm_apply] at htower
  rw [hM] at htower
  have hκ : Function.Injective (fun (a : Fin 3 → Fin (2 * L)) (i : Fin 3) ↦ (a i : ℕ)) :=
    fun a b hab ↦ funext fun i ↦ Fin.ext (congrFun hab i)
  have hE : ∑ σ, coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
      (fun b ↦ ∑ a, t a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ)) b)) σ ^ 2 =
      e⁻¹ ^ 2 * latticeVariance η β * ∑ a, t a ^ 2 :=
    sum_sq_coboundary_sum_mul_periodizedSource hβ hr hsupp hη hn (NeZero.pos L) wl hadm hκ
      (fun a μ ↦ (a μ).isLt) e t
  have hd : coboundary (R := ℝ)
      (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
      (fun b ↦ ∑ a, t a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ)) b)) =
      fun σ ↦ ∑ a : Fin 3 → Fin (2 * L), t a * e⁻¹ * referenceCellSample (towerSize L N k) p η
        (latticePoint η wl) β (fun i ↦ (a i : ℕ)) σ :=
    coboundary_sum_mul_periodizedSource (fun μ ν ↦ (hβ μ ν).continuous) hsupp hη
      (towerSize L N k) p (latticePoint η wl) (fun (a : Fin 3 → Fin (2 * L)) i ↦ (a i : ℕ)) e t
  have hpair : ∀ F : CubicalCell (∀ i : Fin 3, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))
      (Fin 3) (1 + 1) → ℝ,
      ∑ σ, coboundary (R := ℝ)
        (fun i : Fin 3 ↦ (Pi.single i 1 : ∀ i, ZMod ((fun _ : Fin 3 ↦ towerSize L N k) i))) 1
        (fun b ↦ ∑ a, t a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
          (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ)) b)) σ * F σ =
      ∑ a, e⁻¹ * t a * RandomField.pairing
        (referenceCellSample (towerSize L N k) p η (latticePoint η wl) β fun i ↦ a i) F := by
    intro F
    rw [hd]
    simp only [RandomField.pairing_eq_sum_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun σ _ ↦ by ring)
  have hpt : ∀ c : Configuration (fun ν : Fin 3 ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k)
      (Pi.single ν 1)) (2 * Real.pi / q) 1,
      ((Real.exp (∑ a, e⁻¹ * t a * RandomField.pairing
        (referenceCellSample (towerSize L N k) p η (latticePoint η wl) β fun i ↦ a i)
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ : Fin 3 ↦ towerSize L N k) (Pi.single ν 1))
          (2 * Real.pi / q) 1 c)) : ℝ) : ℂ) =
      Complex.exp (complexSourcePairing (fun b ↦ ((∑ a, t a * (e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L N k) η (referenceCellForm p η (latticePoint η wl) β
          fun i ↦ (a i : ℕ)) b) : ℝ) : ℂ))
        (configurationCongr (2 * Real.pi / q) 1
          (cubicProjHom_steps (fun _ : Fin 3 ↦ towerSize L N k)).symm c)) := by
    intro c
    rw [complexSourcePairing_ofReal, fieldStrength_configurationCongr, hpair, Complex.ofReal_exp]
  have hgm : Continuous fun F : CubicalCell (∀ _ : Fin 3, ZMod (towerSize L N k)) (Fin 3) 2 → ℝ ↦
      Real.exp (∑ a, e⁻¹ * t a * RandomField.pairing
        (referenceCellSample (towerSize L N k) p η (latticePoint η wl) β fun i ↦ a i) F) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun a _ ↦
      continuous_const.mul (RandomField.continuous_pairing _))
  have hint : ((∫ F, Real.exp (∑ a, e⁻¹ * t a * RandomField.pairing
        (referenceCellSample (towerSize L N k) p η (latticePoint η wl) β fun i ↦ a i) F)
        ∂cubicZeroFluxFieldLaw (towerSize L N k) w ρ (μ₀ + m) q : ℝ) : ℂ) =
      ∫ c, Complex.exp (complexSourcePairing (fun b ↦ ((∑ a, t a * (e⁻¹ * periodizedSource
        (fun _ ↦ towerSize L N k) η (referenceCellForm p η (latticePoint η wl) β
          fun i ↦ (a i : ℕ)) b) : ℝ) : ℂ))
        (configurationCongr (2 * Real.pi / q) 1
          (cubicProjHom_steps (fun _ : Fin 3 ↦ towerSize L N k)).symm c))
        ∂zeroFluxLaw (m := fun _ : Fin 3 ↦ towerSize L N k) pauli w ρ
          (μ₀ + m + ρ / 2 * ∑ i, w i) (2 * Real.pi / q) := by
    rw [cubicZeroFluxFieldLaw, integral_map measurable_fieldStrength.aemeasurable
      hgm.aestronglyMeasurable, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all _ hpt)
  have hshift := integral_zeroFluxLaw_cexp_pairing_eq (n := fun _ : Fin 3 ↦ towerSize L N k)
    pauli w ρ (μ₀ + m + ρ / 2 * ∑ i, w i) (div_pos Real.two_pi_pos hq) isHermitian_pauli
    V.subtypeₗᵢ hV (fun b ↦ ((∑ a, t a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
      (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ)) b) : ℝ) : ℂ))
  have hEn : complexSourceEnergy (fun b ↦ ((∑ a, t a * (e⁻¹ * periodizedSource
      (fun _ ↦ towerSize L N k) η (referenceCellForm p η (latticePoint η wl) β
        fun i ↦ (a i : ℕ)) b) : ℝ) : ℂ)) =
      ((e⁻¹ ^ 2 * latticeVariance η β * ∑ a, t a ^ 2 : ℝ) : ℂ) := by
    rw [complexSourceEnergy_ofReal, hE]
  have hsq : ∑ a, (e⁻¹ * t a) ^ 2 = e⁻¹ ^ 2 * ∑ a, t a ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have h0 : -latticeVariance η β * (∑ a, (e⁻¹ * t a) ^ 2) / 2 +
      (e⁻¹ ^ 2 * latticeVariance η β * ∑ a, t a ^ 2) / 2 = 0 := by
    rw [hsq]
    ring
  have h2 : Complex.exp (((e⁻¹ ^ 2 * latticeVariance η β * ∑ a, t a ^ 2 : ℝ) : ℂ) / 2) =
      (Real.exp ((e⁻¹ ^ 2 * latticeVariance η β * ∑ a, t a ^ 2) / 2) : ℂ) := by
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hone : (Real.exp (-latticeVariance η β * (∑ a, (e⁻¹ * t a) ^ 2) / 2) : ℂ) *
      Complex.exp (((e⁻¹ ^ 2 * latticeVariance η β * ∑ a, t a ^ 2 : ℝ) : ℂ) / 2) = 1 := by
    rw [h2, ← Complex.ofReal_mul, ← Real.exp_add, h0, Real.exp_zero, Complex.ofReal_one]
  have key : ∀ a b c d : ℂ, a * b = 1 → a * (b * c / d) = c / d := fun a b c d h ↦ by
    rw [← mul_div_assoc, ← mul_assoc, h, one_mul]
  rw [hγ, ← htower, referenceCompensatedMGF_apply, Complex.ofReal_mul, hint, hshift, hEn]
  exact key _ _ _ _ hone

/-- WEAKER THAN THE PRINT, said first: as
`ofReal_referenceCompensatedMGF_eq_twistAverage_fineWeight_div`; the marked cells are any finite
set `F` with an equivalence `e_F : F ≃ {0, …, 2L-1}³` that sends each cell to itself
(`heF`); the small-field event is any measurable `S`.
**The generating function of the reference cells is `Φ = R_sf + L_c` on the real box**
(QED3.tex 31a47c5 eq:external-generating-cells l.17030–17033 with
eq:external-reference-partition l.17017–17024, eq:interacting-small-field-representation
l.19081–19087 and the complement after it): a REDUCTION on three equations. PREMISES, named
first: `hRsf`, `R_sf(t) = ν̄^{a(t)}(S) / ν̄(F_N)`; `hLc`, `L_c(t) = ν̄^{a(t)}(Sᶜ) / ν̄(F_N)`, the
twist averages of the fine weight at `a(t) = e⁻¹ ∑_{u ∈ F} t_u â_u`; `hΦ`, `Φ = R_sf + L_c` on
the polydisc of radius `t_x/2`; no other premise but the closed conditions of
`ofReal_referenceCompensatedMGF_eq_twistAverage_fineWeight_div`, `S` measurable and `heF`.
CONCLUSION: for real marks `x` on `F` with `|x_u| < t_x/2`,
`ψ_ref(x ∘ e_F⁻¹) = Φ(x)`, `ψ_ref = referenceCompensatedMGF` on the tower torus at the mass
`μ₀ + m` and the charge `q`. Proof: the split of the twist average over `S` and `Sᶜ`
(`twistAverage_setIntegral_add_compl_fineWeight`), the reindexing of the marks along `e_F`, and
`ofReal_referenceCompensatedMGF_eq_twistAverage_fineWeight_div` at `x ∘ e_F⁻¹`. -/
theorem ofReal_referenceCompensatedMGF_comp_symm_eq_of_split {L : ℕ} [NeZero L]
    (hL : Odd L) (k N : ℕ) [NeZero N] {p : ℕ} (hn : towerSize L N k = L * p) {q : ℝ}
    (hq : 0 < q) {w : Fin 4 → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : 0 ≤ ρ) {μ₀ : ℝ}
    (hμ₀ : 0 < μ₀) (m εv : ℝ) {β : Fin 3 → Fin 3 → ProbeSpace → ℝ}
    (hβ : ∀ μ ν, ContDiff ℝ ∞ (β μ ν)) {z : ProbeSpace} {r : ℝ} (hr : 0 ≤ r)
    (hsupp : ∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) {η : ℝ} (hη : 0 < η) (wl : ProbeLattice)
    (hadm : ∀ μ, p * (η / 2) / 8 + (r + 2 * η) ≤ (z + latticePoint η wl) μ ∧
      (z + latticePoint η wl) μ ≤ 7 * (p * (η / 2)) / 8 - (r + 2 * η))
    (e : ℝ)
    {S : Set (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3)))}
    (hS : MeasurableSet S) {F : Finset (Fin 3 → ℕ)} (eF : ↥F ≃ (Fin 3 → Fin (2 * L)))
    (heF : ∀ u : ↥F, (u : Fin 3 → ℕ) = fun i ↦ (eF u i : ℕ)) {Φ Rsf Lc : (↥F → ℂ) → ℂ}
    {tx : ℝ}
    (hRsf : ∀ t : ↥F → ℂ, Rsf t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in S, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)))
    (hLc : ∀ t : ↥F → ℂ, Lc t =
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G in Sᶜ, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            ((fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ)) +
              fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
                ∑ u : ↥F, t u * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
                  (referenceCellForm p η (latticePoint η wl) β u)
                    (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)) /
      (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi,
          ((2 * Real.pi) ^ 3)⁻¹ • ∫ G, fineWeight (ZMod.torusCast (towerSize L N k))
            chamberGamma w ρ εv q (ρ / 2 * ∑ i, w i + μ₀) m
            (fun l ↦ ((towerTransversePotential (Fin 3) L k N G l +
              θ l.dir / (q * (towerSize L N k : ℕ)) : ℝ) : ℂ))
          ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
            (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL)))
    (hΦ : ∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) :
    ∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
      (referenceCompensatedMGF (towerSize L N k) p L w ρ (μ₀ + m) q η e (latticePoint η wl) β
        (x ∘ eF.symm) : ℂ) = Φ fun i ↦ (x i : ℂ) := by
  intro x hx
  have hmem : (fun i ↦ (x i : ℂ)) ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2) :=
    Set.mem_univ_pi.2 fun i ↦ by
      show ((x i : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (tx / 2)
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
      exact hx i
  have hsrc : (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      ∑ u : ↥F, (x u : ℂ) * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm p η (latticePoint η wl) β u)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) =
      fun l ↦ ((∑ a, (x ∘ eF.symm) a * (e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm p η (latticePoint η wl) β fun i ↦ (a i : ℕ))
          (LatticeLink.equivCubicalCell l)) : ℝ) : ℂ) := by
    funext l
    rw [Complex.ofReal_sum, ← Equiv.sum_comp eF]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Function.comp_apply, Equiv.symm_apply_apply, ← heF u]
    exact (Complex.ofReal_mul _ _).symm
  have hX : Measurable (towerTransversePotential (Fin 3) L k N) :=
    (continuous_towerTransversePotential k N).measurable
  have hsplit := twistAverage_setIntegral_add_compl_fineWeight (towerSize L N k) q chamberGamma
    w ρ εv (ρ / 2 * ∑ i, w i + μ₀) m
    ((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L N k))).map
      (exactCurvatureSpace (Fin 3) (towerSize L N k)).subtypeL) hX hS
    (fun l : LatticeLink (Fin 3 → ZMod (towerSize L N k)) (Fin 3) ↦
      ∑ u : ↥F, (x u : ℂ) * ((e⁻¹ * periodizedSource (fun _ ↦ towerSize L N k) η
        (referenceCellForm p η (latticePoint η wl) β u)
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
  rw [hΦ _ hmem, hRsf, hLc, ← add_div, hsplit, hsrc]
  exact ofReal_referenceCompensatedMGF_eq_twistAverage_fineWeight_div hL k N hn hq hw hρ hμ₀ m
    εv hβ hr hsupp hη wl hadm e (x ∘ eF.symm)

end AbelianGauge
