/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantHolderInteraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalWeights

/-!
# Small terminal interactions

The actual contour field and Hölder substitutions obey the terminal interaction and Berezin
remainder bounds below one charge ceiling. Source weights, covariance domination and interaction
smallness are consequences of the stopping volume and inverse-mass bounds. Multiplying the physical
potential by charge and mesh gives the actual link direction. The logarithmic charge is
`v = -log e`.
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge ExteriorAlgebra
open AbelianGauge AbelianGauge.Extraction

namespace AffineSignedPerm

/-- At sufficiently small charge, all four generator species contract into the terminal
Grassmann weight and the normalized Berezin remainder is at most half the terminal charge power.
The constants are chosen before mesh, volume, holonomies, pair indices and activities. -/
theorem exists_constant_contour_terminal_interaction_bounds
    {s : Type*} [DecidableEq s] [Fintype s]
    {γ : Fin 2 → Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ α : ℝ}
    (hγ : ∀ q ν, (γ q ν).IsHermitian)
    (hγγ : ∀ q ν ξ, γ q ν * γ q ξ + γ q ξ * γ q ν = if ν = ξ then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) {bl : ℝ} (hbl : 0 < bl)
    (hα0 : 0 ≤ α) (hα1 : α < 1)
    {ε : ℝ} (hε : 0 < ε) (hεmax : ε ≤ orderedEpsilon) :
    ∃ (D₀ : ℝ) (hD : 1 ≤ D₀), ∀ (L : ℕ) [NeZero L], Odd L → ∀ M : ℝ, 0 < M →
      ∃ V₀ > 0, ∀ v ≥ V₀,
      let a := D₀⁻¹ * Real.exp ((1 / 4 - ε) * v)
      ∀ (k J : ℕ) [NeZero J] [LinearOrder ((Fin 3 → ZMod J) × s)]
      [LinearOrder (((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s)]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * J))),
      (∀ ν, p (Pi.single ν 1) = Pi.single ν 1) →
      ∀ (θ : Fin 2 → Fin 3 → ℝ) (μ b : ℝ), 0 < μ → μ ≤ 1 → bl ≤ b → b ≤ 1 →
      (J : ℝ) ≤ L * M * v ^ 2 → μ⁻¹ ≤ L * (L * M * v ^ 2) →
      ∀ 𝒜 : Fin 2 → LatticeLink (Fin 3 → ZMod (L ^ k * J)) (Fin 3) → ℝ,
      (∀ q l, ‖𝒜 q l‖ ≤ (1 / 2 : ℝ) * Real.exp (ε * v)) →
      let A := fun q l ↦ Real.exp (-v) / (L : ℝ) ^ k * 𝒜 q l
      ∀ t : ℂ, ‖t‖ ≤ 1 →
      let β := torusBlockIndex (L ^ k) J (ι := Fin 3)
      let η : ℝ := (L ^ k : ℕ)⁻¹
      let z := fun q l ↦ (constantLink (fun ν ↦ θ q ν / (L ^ k : ℕ)) l : ℂ)
      let c := fun q l ↦ Complex.I *
        (A q ⟨(CubicalCell.linkEquiv.symm l).1, (CubicalCell.linkEquiv.symm l).2⟩ : ℂ)
      let ψ := fun q x ↦ Circle.toUnits (Circle.exp
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ))
          (fun l ↦ θ q l.dir / (L ^ k : ℕ))))
      let U := fun q u x ↦ Units.mk0 (Complex.exp (u * (Complex.I *
        (Abelian.nestedContourSumₗ p L k (fun ν ↦ ((x ν).val : ℤ)) (A q) : ℂ))))
          (Complex.exp_ne_zero _)
      let H := fun q u ↦ meanFieldC p (γ q) w ρ β η b μ
        (fun l ↦ z q l * Complex.exp (u * c q l)) (ψ q * U q u)
      let D := fun u ↦ (b : ℂ) •
        (1 : Matrix ((Fin 3 → ZMod J) × s) ((Fin 3 → ZMod J) × s) ℂ) -
        (b : ℂ) • (blockAverageUnits (s := s)
          (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1)
          (fun v ↦ (ψ 0 * U 0 u) v.1) * H 0 u)
      ∀ (Q : Type*) [Fintype Q]
      [LinearOrder ((((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s) ⊕ (Q × s))]
      (fst snd : Q → (Fin 3 → ℤ) × SignedPerm (Fin 3)),
      (∀ q, max ‖(fst q).1 - (snd q).1‖ 1 ≤ (L ^ k : ℕ)) →
      let δ := fun r ↦ Matrix.holderQuotient (s := s)
        (fun q ↦ (p (fst q).1, (fst q).2)) (fun q ↦ (p (snd q).1, (snd q).2))
        (fun q ↦ (max ‖(fst q).1 - (snd q).1‖ 1 / (L ^ k : ℕ)) ^ α)
        (fun q ↦ (Circle.exp (∑ ν, θ r ν / (L ^ k : ℕ) *
          ((snd q).1 ν - (fst q).1 ν)) : ℂ) * Complex.exp (t * (Complex.I *
            (Abelian.contourSumₗ (fun ν ↦ p (Pi.single ν 1)) (p (fst q).1)
              ((snd q).1 - (fst q).1) (A r) : ℂ))))
      let P := fun r ↦ fromCols (H r t)ᵀ (δ r * H r t)ᵀ
      ∀ (Y : Finset (Fin 3 → ZMod J)) (𝒮 : Finset (Finset (Fin 3 → ZMod J))),
      (∀ X ∈ 𝒮, X ⊆ Y ∧ X.Nonempty ∧
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod J)).induce (X : Set _)).Connected) →
      ∀ (Ω : Type*) (dom : Set Ω)
      (E : Finset (Fin 3 → ZMod J) → Ω → ExteriorAlgebra ℂ
        (((((Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3)) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
      (κ : ℝ), Polymer.decay₀ ≤ κ →
      let hψ := Real.exp (v / 4)
      let hχ := Real.exp ((1 / 4 - ε) * v)
      let B := Real.exp (-(1 / 4 - 7 * ε) * v)
      activityNorm (fun g ↦ Sum.elim (fun _ ↦ hψ) (fun _ ↦ hχ) (ofLex g).1)
        κ (Polymer.size J) dom E ≤ ENNReal.ofReal B →
      ∀ ζ ∈ dom, ∀ m : ℂ, ‖m‖ ≤ Real.exp (-(3 / 4 - 8 * ε) * v) →
      let W := gaussianForm (D t - D 0) +
        ExteriorAlgebra.map (pairMap (H 0 t)ᵀ (H 1 t)ᵀ)
          (gaussianForm (@diagonal _ ℂ LinearOrder.toDecidableEq _ fun _ ↦
            m / (((L ^ k : ℕ) : ℂ) ^ 3 * Fintype.card (SignedPerm (Fin 3))))) +
        ExteriorAlgebra.map (pairMap (P 0) (P 1)) (∑ X ∈ 𝒮, E X ζ)
      weightedCoeffNorm (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) (fun _ ↦ a) W
        ≤ Real.exp (-(1 / 4 - 9 * ε) * v) / 4 ∧
      ∀ (hEven : ∀ X ∈ 𝒮, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)),
      letI : Fact (∀ _ : ((Fin 3 → ZMod J) × s) ×ₗ Fin 2, 0 < a) :=
        ⟨fun _ ↦ mul_pos (inv_pos.mpr (zero_lt_one.trans_le hD)) (Real.exp_pos _)⟩
      let V : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
          (fun _ ↦ a) := ⟨W, by
        apply Subalgebra.add_mem
        · apply Subalgebra.add_mem
          · exact mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)
          · exact map_mem_even _
              (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _))
        · exact map_mem_even _ (Subalgebra.sum_mem _ hEven)⟩
      let r := ‖berezin (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2))
        (IsNilpotent.exp (gaussianForm (D 0)) * WeightedEven.val _ _ (NormedSpace.exp V)) /
          (D 0).det - 1‖
      r ≤ Real.exp (-(1 / 4 - 9 * ε) * v) / 2 ∧ r ≤ 1 / 16 := by
  classical
  obtain ⟨K, hK, C, hC, hbound⟩ := exists_constant_contour_holder_interaction_bounds
    hγ hγγ hw hρ hw0 hbl hα0 hα1
  let D₀ := max (3 * K) (max C 1)
  have hD : 1 ≤ D₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hKD : 3 * K ≤ D₀ := le_max_left _ _
  have hCD : C ≤ D₀ := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨D₀, hD, ?_⟩
  intro L _ hL M hM
  obtain ⟨V₀, hV₀, hthreshold⟩ := exists_terminalInteractionThreshold
    (L := (L : ℝ)) hε hεmax (by exact_mod_cast hL.pos) hM hK hC hD hKD hCD
    (Nat.cast_nonneg (Fintype.card s)) hbl
    (show 0 ≤ Polymer.count₀ by unfold Polymer.count₀; positivity)
  refine ⟨V₀, hV₀, ?_⟩
  intro v hv a k J _ _ _ p hp θ μ b hμ hμ1 hb hb1 hJv hμv 𝒜 h𝒜 A t ht
    β η z c ψ U H D Q _ _ fst snd hshort δ P Y 𝒮 h𝒮 Ω dom E κ hκ hψ hχ B hE ζ hζ m hm W
  obtain ⟨ha1, hfield, hholder, hdisc, hcov, hsmall⟩ :=
    hthreshold v hv J b μ (Nat.cast_nonneg _) hJv hb hb1 hμ hμv
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  let δ₀ := (1 / 2 : ℝ) * Real.exp (-(1 - ε) * v)
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hρ1 : 1 ≤ Real.exp ((3 / 4 - 4 * ε) * v) := by
    apply Real.one_le_exp_iff.mpr
    have hε' : ε ≤ 1 / 200 := hεmax
    exact mul_nonneg (by linarith only [hε']) (hV₀.trans_le hv).le
  have ht' : t ∈ ball (0 : ℂ) (292 * δ₀ * K)⁻¹ := by
    rw [mem_ball_zero_iff]
    exact ht.trans_lt ((by linarith only [hρ1] :
      1 < 2 * Real.exp ((3 / 4 - 4 * ε) * v)).trans hdisc)
  have hmesh : 0 < (L : ℝ) ^ k := pow_pos (by exact_mod_cast hL.pos) _
  have hA (q l) : ‖A q l‖ ≤ δ₀ / (L : ℝ) ^ k := by
    dsimp only [A]
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le hmesh.le)]
    calc
      _ ≤ Real.exp (-v) / (L : ℝ) ^ k * ((1 / 2 : ℝ) * Real.exp (ε * v)) :=
        mul_le_mul_of_nonneg_left (h𝒜 q l) (by positivity)
      _ = _ := by
        dsimp [δ₀]
        rw [show -(1 - ε) * v = -v + ε * v by ring, Real.exp_add]
        ring
  have h := hbound L hL k J p hp θ μ b hμ.le hμ1 hb hb1 δ₀ hδ₀ A hA a ha0 t ht'
    Q fst snd hshort Y 𝒮 h𝒮 Ω dom E κ B hψ hχ hκ (Real.exp_pos _).le
    hfield hholder hE ζ hζ m
  let R := 584 * Fintype.card ((Fin 3 → ZMod J) × s) * a ^ 2 *
      (b + 9 / 2 * b ^ 2 * K) * δ₀ * K * ‖t‖ +
    Fintype.card s * (J : ℝ) ^ 3 * ‖m‖ * (3 * b * K * a) ^ 2 +
    B * Polymer.count₀ * Y.card
  have hY : (Y.card : ℝ) ≤ (J : ℝ) ^ 3 := by
    have hh := Y.card_le_univ
    simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow] using
      (show (Y.card : ℝ) ≤ Fintype.card (Fin 3 → ZMod J) by exact_mod_cast hh)
  have hR : R ≤ Real.exp (-(1 / 4 - 9 * ε) * v) / 4 ∧ R ≤ 1 / 32 := by
    have hh := hsmall ‖m‖ B Y.card ‖t‖ (norm_nonneg _) hm (Real.exp_pos _).le le_rfl
      (Nat.cast_nonneg _) hY (norm_nonneg _) ht
    have hcard : (Fintype.card ((Fin 3 → ZMod J) × s) : ℝ) =
        Fintype.card s * (J : ℝ) ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card,
        Nat.cast_mul, Nat.cast_pow]
      ring
    simpa only [R, hcard] using hh
  refine ⟨h.1.trans hR.1, ?_⟩
  intro hEven V r
  have hr := (h.2 hμ ha1 hcov hEven).2 (hR.2.trans (by norm_num))
  change r ≤ 2 * R at hr
  constructor <;> linarith only [hr, hR.1, hR.2]

end AffineSignedPerm
