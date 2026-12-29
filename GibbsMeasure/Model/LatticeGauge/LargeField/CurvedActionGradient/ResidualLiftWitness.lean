/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.AbelianLine
public import GibbsMeasure.Model.LatticeGauge.LargeField.CurvedActionGradient.DepthZero

/-!
# A nonzero remainder on a curved abelian background

Translation of the exponential coordinates absorbs the background into the Wilson action.
A single link then gives a strictly negative remainder at the opposite cut of (90).
`exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_ne_zero` constructs the test
for arbitrary positive regularity thresholds and radius.
-/

@[expose] public section

namespace LatticeGauge

open Finset Multiscale
open scoped ComplexOrder

variable {X ι : Type*} [AddCommGroup X] [LinearOrder ι]

/-- In a commutative algebra an exponential background translates the field argument. -/
theorem weightedWilsonActionC_expUnitary [Fintype X] [Fintype ι] {A : Type*}
    [CommCStarAlgebra A] (e : ι → X) (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ)
    (Y : LatticeLink X ι → selfAdjoint A) :
    weightedWilsonActionC e τ c (selfAdjoint.expUnitary ∘ Y) =
      fun Z ↦ weightedWilsonActionC e τ c (1 : LatticeLink X ι → unitary A)
        (Z + fun l ↦ (Y l : A)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  funext Z
  have h : expField Z * (Unitary.toUnits ∘ (selfAdjoint.expUnitary ∘ Y)) =
      expField (Z + fun l ↦ (Y l : A)) := by
    funext l
    apply Units.ext
    simp only [Pi.mul_apply, Units.val_mul, Function.comp_apply, Unitary.val_toUnits_apply,
      selfAdjoint.expUnitary_coe, coe_expField, Pi.add_apply, smul_add, NormedSpace.exp_add]
  rw [weightedWilsonActionC_flat, weightedWilsonActionC,
    MonoidHom.toHomUnits_smulOneHom_unitary, h]

/-- The holonomy of a unitary exponential field is the exponential of its curl. -/
theorem coe_plaquetteHolonomy_expUnitary_eq_exp_curl {A : Type*} [CommCStarAlgebra A]
    (e : ι → X) (Y : LatticeLink X ι → selfAdjoint A) (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e (selfAdjoint.expUnitary ∘ Y) p : unitary A) : A) =
      NormedSpace.exp (Complex.I • curl e (fun l ↦ (Y l : A)) p) := by
  have h : Unitary.toUnits ∘ (selfAdjoint.expUnitary ∘ Y) =
      expField (fun l ↦ (Y l : A)) := by
    funext l
    apply Units.ext
    simp only [Function.comp_apply, Unitary.val_toUnits_apply, selfAdjoint.expUnitary_coe,
      coe_expField]
  rw [← coe_plaquetteHolonomy_expField_eq_exp_curl, ← h, plaquetteHolonomy_eq_pathHolonomy,
    plaquetteHolonomy_eq_pathHolonomy, ← map_pathHolonomy, Unitary.val_toUnits_apply]

variable [DecidableEq X] [Fintype X] [Fintype ι]

/-- Every incident plaquette contributes the same sine and cosine, in either orientation. -/
theorem weightedWilsonActionC_one_smul_single_derivatives (e : ι → X) (he : ∀ ν, e ν ≠ 0)
    (l : LatticeLink X ι) (z : ℂ) :
    let δ : LatticeLink X ι → ℂ := Pi.single l 1
    let m : ℝ := ∑ p : LatticePlaquette X ι, (curl e δ p).re ^ 2
    let F := weightedWilsonActionC e (ContinuousLinearMap.id ℂ ℂ) (fun _ ↦ 1)
      (1 : LatticeLink X ι → unitary ℂ)
    fderiv ℂ F (z • δ) δ = m * Complex.sin z ∧
      fderiv ℂ (fderiv ℂ F) (z • δ) δ δ = m * Complex.cos z := by
  dsimp only
  rw [fderiv_weightedWilsonActionC_one_smul_single_apply,
    fderiv_fderiv_weightedWilsonActionC_one_smul_single_apply, Complex.ofReal_sum,
    Finset.sum_mul, Finset.sum_mul]
  constructor <;> refine Finset.sum_congr rfl fun p _ ↦ ?_ <;>
    rcases curl_single_eq_one_or_eq_zero_or_eq_neg_one e he l p with h | h | h <;> simp [h]

/-- Exact current and tested remainder on the excited link. The opposite cubic vanishes
as a function of the whole field, so its derivative vanishes in every direction. -/
theorem weightedWilsonActionC_oppositeRemainder_expUnitary_single (e : ι → X)
    (he : ∀ ν, e ν ≠ 0) (l : LatticeLink X ι) (Y : LatticeLink X ι → selfAdjoint ℂ)
    (s t : ℂ) (hY : (fun b ↦ (Y b : ℂ)) = s • Pi.single l (1 : ℂ)) :
    let δ : LatticeLink X ι → ℂ := Pi.single l 1
    let m : ℝ := ∑ p : LatticePlaquette X ι, (curl e δ p).re ^ 2
    let W := selfAdjoint.expUnitary ∘ Y
    let τ := ContinuousLinearMap.id ℂ ℂ
    let F := weightedWilsonActionC e τ (fun _ ↦ 1) W
    let g := fun V (p : LatticePlaquette X ι) ↦ covPathGens e W V
      (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)
    let C := fun V ↦ ∑ p : LatticePlaquette X ι, (2 : ℂ)⁻¹ *
      (τ (List.expProdTaylor 4 ((g V p).map (Complex.I • ·)) -
        List.expProdTaylor 3 ((g V p).map (Complex.I • ·))) +
      τ (List.expProdTaylor 4 ((g V p).reverse.map ((-Complex.I) • ·)) -
        List.expProdTaylor 3 ((g V p).reverse.map ((-Complex.I) • ·))))
    current e τ 1 W l = m * Complex.sin s ∧ C = 0 ∧
      (fderiv ℂ F (t • δ) - fderiv ℂ F 0 - fderiv ℂ (fderiv ℂ F) 0 (t • δ) +
        fderiv ℂ C (t • δ)) δ = m * (Complex.sin (s + t) - Complex.sin s - t * Complex.cos s) := by
  intro δ m W τ F g C
  let F₀ := weightedWilsonActionC e τ (fun _ ↦ 1) (1 : LatticeLink X ι → unitary ℂ)
  have hF : F = fun Z ↦ F₀ (Z + s • δ) := by
    unfold F W
    rw [weightedWilsonActionC_expUnitary, hY]
  have hD : fderiv ℂ F = fun Z ↦ fderiv ℂ F₀ (Z + s • δ) := by
    rw [hF]
    exact funext fun _ ↦ fderiv_comp_add_right _
  have hD0 : fderiv ℂ F 0 δ = m * Complex.sin s := by
    simp only [hD, zero_add]
    exact (weightedWilsonActionC_one_smul_single_derivatives e he l s).1
  have hC : C = 0 := by
    funext V
    exact Finset.sum_eq_zero fun p _ ↦ by
      rw [trace_expProdTaylor_four_sub_three_add_reverse_eq_zero τ (g V p), mul_zero]
  refine ⟨?_, hC, ?_⟩
  · unfold F at hD0
    rw [fderiv_weightedWilsonActionC_zero_apply_eq_current e τ (fun x y ↦ mul_comm x y)
      τ one_ne_zero W δ (fun _ _ ↦ rfl), MonoidHom.toHomUnits_smulOneHom_unitary,
      current_toUnits, Complex.ofReal_one, one_pow, one_mul, Fintype.sum_eq_single l] at hD0
    · simpa only [δ, Pi.single_eq_same, one_mul, τ, ContinuousLinearMap.id_apply] using hD0
    · intro b hb
      simp [δ, Pi.single_eq_of_ne hb, τ]
  · have hD2 : fderiv ℂ (fderiv ℂ F) 0 = fderiv ℂ (fderiv ℂ F₀) (s • δ) := by
      simp only [hD, fderiv_comp_add_right, zero_add]
    have hDt : fderiv ℂ F (t • δ) δ = m * Complex.sin (s + t) := by
      simp only [hD, ← add_smul, add_comm t s]
      exact (weightedWilsonActionC_one_smul_single_derivatives e he l (s + t)).1
    have hc : fderiv ℂ (fderiv ℂ F₀) (s • δ) δ δ = m * Complex.cos s :=
      (weightedWilsonActionC_one_smul_single_derivatives e he l s).2
    simp only [hC, fderiv_zero, Pi.zero_apply, add_zero, _root_.sub_apply, hDt, hD0, hD2,
      map_smul, _root_.smul_apply, smul_eq_mul, hc]
    ring

open Filter Topology

/-- At depth zero every ball contains a point on the positive one-link ray where the
linearising map and its derivative vanish, independently of the rows and the lift.

Exercises: (i)+(iii) the field is nonzero and belongs to the prescribed ball. -/
theorem exists_smul_single_depth_zero {L N : ℕ} [NeZero L] [NeZero N]
    (W : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary ℂ)
    (R : (j : Fin (0 + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    {κ' : Type*} [Fintype κ']
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N 0)) ι) κ' ℂ)
    (H : ((j : Fin (0 + 1)) → R j → ℂ) →L[ℂ] ScaledSup S)
    (l : LatticeLink (ι → ZMod (towerSize L N 0)) ι) {r : ℝ} (hr : 0 < r) :
    let Φ := fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W R (ScaledSup.toFun Z)
    let D := linearizingMap (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) H
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      let A' := ScaledSup.ofFun S ((t : ℂ) • Pi.single l (1 : ℂ))
      A' ∈ Metric.ball (0 : ScaledSup S) r ∧ A' ≠ 0 ∧ D A' = 0 ∧ fderiv ℂ D A' = 0 := by
  intro Φ D
  obtain ⟨ρ, hρ, hd⟩ :=
    exists_linearizingMap_structureNewCoordC_depth_zero_eq_zero contourFamily W R S H
  let B := ScaledSup.ofFun S (Pi.single l (1 : ℂ))
  have hB : B ≠ 0 := by
    intro h
    have h1 := congrArg (fun Z : ScaledSup S ↦ ScaledSup.toFun Z l) h
    change (Pi.single l (1 : ℂ) : LatticeLink (ι → ZMod (towerSize L N 0)) ι → ℂ) l = 0 at h1
    rw [Pi.single_eq_same] at h1
    exact one_ne_zero h1
  let t := min 1 (min r ρ / (‖B‖ + 1))
  have hp := add_pos_of_nonneg_of_pos (norm_nonneg B) one_pos
  have ht : 0 < t := lt_min one_pos (div_pos (lt_min hr hρ) hp)
  have hsmall : ‖(t : ℂ) • B‖ < min r ρ := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left (lt_add_one ‖B‖) ht).trans_le
      ((le_div_iff₀ hp).1 (min_le_right _ _))
  have hmem : (t : ℂ) • B ∈ Metric.ball (0 : ScaledSup S) ρ :=
    mem_ball_zero_iff.2 (lt_min_iff.mp hsmall).2
  have hev : D =ᶠ[𝓝 ((t : ℂ) • B)] 0 := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with Z hZ
    exact hd Z hZ
  refine ⟨t, ht, min_le_left _ _, mem_ball_zero_iff.2 (lt_min_iff.mp hsmall).1,
    smul_ne_zero (Complex.ofReal_ne_zero.2 ht.ne') hB, hd _ hmem, ?_⟩
  exact (hev.fderiv_eq (𝕜 := ℂ)).trans (congrFun (fderiv_zero (𝕜 := ℂ)) _)

/-- The angle can meet both regularity thresholds while the plaquette and the current
on the selected link remain nontrivial. At depth zero all layer scales are one.

Exercises: (i)+(iii) joint plaquette and current bounds at a curved background. -/
theorem exists_expUnitary_single_curved {N L : ℕ} [NeZero N] [NeZero L] (hN : 2 ≤ N)
    {μ ν : ι} (hμν : μ < ν) (Ω : ℕ → Finset (ι → ZMod N))
    {εs εJs : ℝ} (hεs : 0 < εs) (hεJs : 0 < εJs) :
    let e := fun i ↦ (Pi.single i 1 : ι → ZMod N)
    let l : LatticeLink (ι → ZMod N) ι := ⟨0, μ⟩
    let δ : LatticeLink (ι → ZMod N) ι → ℂ := Pi.single l 1
    let m : ℝ := ∑ p : LatticePlaquette (ι → ZMod N) ι, (curl e δ p).re ^ 2
    let π := ContinuousLinearMap.id ℂ ℂ
    ∃ s : ℝ, 0 < s ∧ s ≤ Real.pi / 2 ∧ s ≤ εs ∧
      let Y := Pi.single l (Complex.selfAdjointEquiv.symm s)
      let W := selfAdjoint.expUnitary ∘ Y
      let εJ := 2 * Fintype.card ι * ‖π‖ * (L : ℝ) ^ 2 * s
      (fun b ↦ (Y b : ℂ)) = (s : ℂ) • δ ∧ 0 < m ∧
      plaquetteHolonomy e W ⟨0, μ, ν, hμν⟩ ≠ 1 ∧ current e π 1 W l ≠ 0 ∧
      0 ≤ εJ ∧ εJ ≤ εJs ∧
      (∀ p, ‖((plaquetteHolonomy e W p : unitary ℂ) : ℂ) - 1‖ ≤ s / layerScale L 0 Ω p.site ^ 2) ∧
      ∀ b, ‖current e π 1 W b‖ ≤ εJ / layerScale L 0 Ω b.site ^ 3 := by
  intro e l δ m π
  let c := 2 * Fintype.card ι * ‖π‖ * (L : ℝ) ^ 2
  have hc : 0 ≤ c := by unfold c; positivity
  have hc1 := add_pos_of_nonneg_of_pos hc one_pos
  let s := min (Real.pi / 2) (min εs (εJs / (c + 1)))
  have hs : 0 < s := lt_min (half_pos Real.pi_pos) (lt_min hεs (div_pos hεJs hc1))
  have hsπ : s ≤ Real.pi / 2 := min_le_left _ _
  have hsJ : s ≤ min εs (εJs / (c + 1)) := min_le_right _ _
  have hsin := Real.sin_pos_of_pos_of_lt_pi hs (hsπ.trans_lt (half_lt_self Real.pi_pos))
  refine ⟨s, hs, hsπ, hsJ.trans (min_le_left _ _), ?_⟩
  intro Y W εJ
  have hY : (fun b ↦ (Y b : ℂ)) = (s : ℂ) • δ := by
    funext b
    by_cases h : b = l
    · simp [Y, δ, h, Complex.selfAdjointEquiv_symm_apply]
    · simp [Y, δ, Pi.single_eq_of_ne h]
  let p₀ : LatticePlaquette (ι → ZMod N) ι := ⟨0, μ, ν, hμν⟩
  have he : ∀ i, e i ≠ 0 := pi_single_ne_zero hN
  have hσ : curl e δ p₀ = 1 := by
    rw [curl_apply]
    simp [δ, l, p₀, hμν.ne.symm, he ν]
  have hm : 0 < m := Finset.sum_pos' (fun p _ ↦ sq_nonneg _)
    ⟨p₀, mem_univ _, by rw [hσ]; simp⟩
  have hhol (p : LatticePlaquette (ι → ZMod N) ι) :
      ((plaquetteHolonomy e W p : unitary ℂ) : ℂ) =
        Complex.exp (Complex.I * (s * curl e δ p)) := by
    unfold W
    rw [coe_plaquetteHolonomy_expUnitary_eq_exp_curl, hY, ← Complex.exp_eq_exp_ℂ,
      smul_eq_mul, curl_smul_single]
  have hscale (x : ι → ZMod N) : layerScale L 0 Ω x = 1 := by
    rw [layerScale, Nat.eq_zero_of_le_zero (layer_le 0 Ω x), pow_zero]
  have hW (p : LatticePlaquette (ι → ZMod N) ι) :
      ‖((plaquetteHolonomy e W p : unitary ℂ) : ℂ) - 1‖ ≤ s / layerScale L 0 Ω p.site ^ 2 := by
    rw [hscale, one_pow, div_one, hhol]
    rcases curl_single_eq_one_or_eq_zero_or_eq_neg_one e he l p with h | h | h
    · rw [show curl e δ p = 1 from h, mul_one]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_of_nonneg hs.le)
    · rw [show curl e δ p = 0 from h, mul_zero, mul_zero, Complex.exp_zero, sub_self, norm_zero]
      exact hs.le
    · rw [show curl e δ p = -1 from h, mul_neg_one, ← Complex.ofReal_neg]
      exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq
        ((norm_neg s).trans (Real.norm_of_nonneg hs.le))
  refine ⟨hY, hm, ?_, ?_, mul_nonneg hc hs.le, ?_, hW, ?_⟩
  · intro h
    have hu := hhol p₀
    rw [show plaquetteHolonomy e W p₀ = 1 from h, hσ, mul_one, mul_comm Complex.I] at hu
    exact hsin.ne (by simpa only [OneMemClass.coe_one, Complex.one_im,
      Complex.exp_ofReal_mul_I_im] using congrArg Complex.im hu)
  · have hJ := (weightedWilsonActionC_oppositeRemainder_expUnitary_single e he l Y s 0 hY).1
    rw [show current e π 1 W l = m * Complex.sin s from hJ, ← Complex.ofReal_sin]
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 hm.ne') (Complex.ofReal_ne_zero.2 hsin.ne')
  · exact (mul_le_mul_of_nonneg_right (lt_add_one c).le hs.le).trans
      ((mul_comm _ _).trans_le ((le_div_iff₀ hc1).1 (hsJ.trans (min_le_right _ _))))
  · exact norm_current_le_of_plaquette_layerScale_pow (L := L) (k := 0) (Ω := Ω)
      NeZero.one_le (fun j _ hj ↦ (Nat.not_lt_zero j hj).elim)
      (fun j _ hj ↦ (Nat.not_lt_zero j hj).elim) le_rfl π W hs.le hW

universe u v

/-- At every positive choice of the three thresholds in (90), the same background works
for every scaled space and lift on the retained rows, including the covariant retained lift.

Exercises: (i)+(iii) joint regularity at depth zero with positive angle, nonzero curvature,
current and field, and a strictly positive tested norm. The lift correction and the opposite
cubic vanish here. -/
theorem exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_ne_zero
    {ι : Type u} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] (hN : 2 ≤ N)
    {μ ν : ι} (hμν : μ < ν) (ϱ : ℝ) {r εs εJs : ℝ}
    (hr : 0 < r) (hεs : 0 < εs) (hεJs : 0 < εJs) :
    let Ω := fun _ : ℕ ↦ (univ : Finset (ι → ZMod (towerSize L N 0)))
    let R := retainedBonds L N 0 Ω
    let e := fun i ↦ (Pi.single i 1 : ι → ZMod (towerSize L N 0))
    let l : LatticeLink (ι → ZMod (towerSize L N 0)) ι := ⟨0, μ⟩
    let δ : LatticeLink (ι → ZMod (towerSize L N 0)) ι → ℂ := Pi.single l 1
    let m : ℝ := ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι, (curl e δ p).re ^ 2
    let τ := ContinuousLinearMap.id ℂ ℂ
    IsDomainSequence L N 0 1 ϱ Ω ∧ (∀ x y, τ (x * y) = τ (y * x)) ∧
    ∃ s : ℝ, 0 < s ∧ s ≤ Real.pi / 2 ∧ s ≤ εs ∧
      let W := selfAdjoint.expUnitary ∘ Pi.single l (Complex.selfAdjointEquiv.symm s)
      let εJ := 2 * Fintype.card ι * ‖τ‖ * (L : ℝ) ^ 2 * s
      0 < m ∧ plaquetteHolonomy e W ⟨0, μ, ν, hμν⟩ ≠ 1 ∧ current e τ 1 W l ≠ 0 ∧
      0 ≤ εJ ∧ εJ ≤ εJs ∧
      (∀ p, ‖((plaquetteHolonomy e W p : unitary ℂ) : ℂ) - 1‖ ≤ s / layerScale L 0 Ω p.site ^ 2) ∧
      (∀ b, ‖current e τ 1 W b‖ ≤ εJ / layerScale L 0 Ω b.site ^ 3) ∧
      let F := weightedWilsonActionC e τ (fun _ ↦ 1) W
      let g := fun V (p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι) ↦
        covPathGens e W V (p.site + e p.dir1 + e p.dir2) (oppositeSquareWord p)
      let C := fun V ↦ ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((g V p).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((g V p).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((g V p).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((g V p).reverse.map ((-Complex.I) • ·))))
      C = 0 ∧ ∀ (κ' : Type v) [Fintype κ']
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N 0)) ι) κ' ℂ)
        (H : ((j : Fin (0 + 1)) → R j → ℂ) →L[ℂ] ScaledSup S),
        let Φ := fun Z : ScaledSup S ↦ structureNewCoordC contourFamily W R (ScaledSup.toFun Z)
        let D := linearizingMap (fun Z ↦ Φ Z - fderiv ℂ Φ 0 Z) H
        ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
          let A' := ScaledSup.ofFun S ((t : ℂ) • δ)
          let χ := A' - H (D A')
          let V := ScaledSup.toFun (ScaledSup.ofFun S δ) -
            ScaledSup.toFun (H (fderiv ℂ D A' (ScaledSup.ofFun S δ)))
          let Z := ScaledSup.toFun χ
          let z := (fderiv ℂ F Z - fderiv ℂ F 0 - fderiv ℂ (fderiv ℂ F) 0 Z + fderiv ℂ C Z) V
          A' ∈ Metric.ball (0 : ScaledSup S) r ∧ A' ≠ 0 ∧ χ = A' ∧ V = δ ∧
          z = ((m * (Real.sin (s + t) - Real.sin s - t * Real.cos s) : ℝ) : ℂ) ∧
          z.re < 0 ∧ 0 < ‖z‖ := by
  intro Ω R e l δ m τ
  refine ⟨⟨fun _ _ ↦ subset_refl _, fun _ _ _ y _ _ ↦ mem_univ y,
    fun _ _ x hx ↦ absurd (mem_univ x) hx⟩, fun x y ↦ mul_comm x y, ?_⟩
  have hn : 2 ≤ towerSize L N 0 := hN
  obtain ⟨s, hs, hsπ, hss, hY, hm, hp, hJ, hJ0, hJs, hW, hcur⟩ :=
    exists_expUnitary_single_curved (L := L) hn hμν Ω hεs hεJs
  refine ⟨s, hs, hsπ, hss, ?_⟩
  intro W εJ
  refine ⟨hm, hp, hJ, hJ0, hJs, hW, hcur, ?_⟩
  intro F g C
  have key := weightedWilsonActionC_oppositeRemainder_expUnitary_single e
    (pi_single_ne_zero hn) l (Pi.single l (Complex.selfAdjointEquiv.symm s)) s
  refine ⟨(key 0 hY).2.1, ?_⟩
  intro κ' _ S H Φ D
  obtain ⟨t, ht, ht1, hA, hne, hd, hd'⟩ := exists_smul_single_depth_zero W R S H l hr
  refine ⟨t, ht, ht1, ?_⟩
  intro A' χ V Z z
  have hχ : χ = A' := by
    change A' - H (D A') = A'
    rw [show D A' = 0 from hd, map_zero, sub_zero]
  have hV : V = δ := by
    unfold V
    rw [show fderiv ℂ D A' = 0 from hd', _root_.zero_apply, map_zero, ScaledSup.toFun_zero,
      sub_zero, ScaledSup.toFun_ofFun]
  have hz : z = ((m * (Real.sin (s + t) - Real.sin s - t * Real.cos s) : ℝ) : ℂ) := by
    unfold z Z
    rw [hχ, hV]
    push_cast
    exact (key t hY).2.2
  have hneg : z.re < 0 := by
    rw [hz, Complex.ofReal_re]
    exact mul_neg_of_pos_of_neg hm (sin_add_sub_sin_sub_mul_cos_lt_zero hs hsπ ht ht1)
  exact ⟨hA, hne, hχ, hV, hz, hneg, norm_pos_iff.2 fun h ↦ hneg.ne (congrArg Complex.re h)⟩

end LatticeGauge

/-- info:
'LatticeGauge.weightedWilsonActionC_expUnitary'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.weightedWilsonActionC_expUnitary

/-- info:
'LatticeGauge.coe_plaquetteHolonomy_expUnitary_eq_exp_curl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.coe_plaquetteHolonomy_expUnitary_eq_exp_curl

/-- info:
'LatticeGauge.weightedWilsonActionC_one_smul_single_derivatives'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.weightedWilsonActionC_one_smul_single_derivatives

/-- info:
'LatticeGauge.weightedWilsonActionC_oppositeRemainder_expUnitary_single'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.weightedWilsonActionC_oppositeRemainder_expUnitary_single

/-- info:
'LatticeGauge.exists_smul_single_depth_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_smul_single_depth_zero

/-- info:
'LatticeGauge.exists_expUnitary_single_curved'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_expUnitary_single_curved

/-- info:
'LatticeGauge.exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.exists_norm_oppositeRemainder_apply_fderiv_linearizingMap_ne_zero
