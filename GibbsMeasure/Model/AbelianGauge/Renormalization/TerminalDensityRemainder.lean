/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ConstantTerminalInteraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalDensity

/-!
# The terminal remainder at the actual contour connection

[TP1] Proposition 5.1 (`prop:term-remainder`) at the level of the Berezin integral: for the actual
contour data of `AffineSignedPerm.exists_constant_contour_terminal_interaction_bounds` (coarse
operator `D(t)` at the connection `t 𝒜 + c_θ` with physical background `|𝒜| ≤ e^{ε v}/2`,
substituted mass form and activities `V`, both Clifford legs), the terminal function
`Y_* = AffineSignedPerm.terminalDensity` at zero external slot is

  `Y_* = e^{-ε^v ℓ³} R^tw_θ (1 + r_*)`,  `R^tw_θ = det D_k(c_θ) / det D_k(0)`,
  `‖r_*‖ ≤ e^{-(1/4 - 9ε) v} / 2 ≤ 1/16`

(`exists_terminalDensity_eq_mul_one_add_remainder`), where `D_k(c_θ)` is the coarse operator at the
constant twist `θ / L^k` with the nested contour block phases, the reference `D(0)` of the
contour. The Gaussian completion `AffineSignedPerm.terminalDensity_eq_mul_one_add` against it
identifies `r_*` with the normalized Berezin remainder that the interaction theorem bounds, and
that bound forces `det D_k(c_θ) ≠ 0`. With `v = v_*` this is `|r_*| ≤ ε₁ = ½ e_*^{1/4 - 9ε}`.
For doubled spins and the running penalty, `R^tw_θ > 0` with its twist bound is
`AffineSignedPerm.exists_twistPrefactor_bounds`.

The gauge step of the paper (`Y_*(A + c_θ) = Y_*(A^g + c_θ)`) and the derivation of the activity
and mass bounds from the controlled trajectory are not part of this statement: the activity, the
mass and the physical background are its data, with the bounds of the controlled pair and of
`LatticeGauge.Abelian.exists_forall_ge_abs_physical_lineLandauMinimizer_le_stop`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), Proposition 5.1 (`eq:term-density-remainder`, `eq:term-terminal-Gaussian`).
-/

@[expose] public section

noncomputable section

open Matrix Finset Metric ChamberDirac LatticeGauge ExteriorAlgebra
open AbelianGauge AbelianGauge.Extraction

namespace AffineSignedPerm

/-- **The terminal remainder** ([TP1] Proposition 5.1): below one charge ceiling, at the actual
contour connection, `Y_* = e^{-ε^v ℓ³} R^tw_θ (1 + r_*)` with `‖r_*‖ ≤ e^{-(1/4 - 9ε) v}/2` and
`‖r_*‖ ≤ 1/16`; `R^tw_θ = det D_k(c_θ) / det D_k(0)` is the twist ratio. -/
theorem exists_terminalDensity_eq_mul_one_add_remainder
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
      ∀ (hEven : ∀ X ∈ 𝒮, E X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) (εv : ℝ),
      let Vint : WeightedEven (Pi.basisFun ℂ (((Fin 3 → ZMod J) × s) ×ₗ Fin 2)) 1 :=
        ⟨ExteriorAlgebra.map (pairMap (H 0 t)ᵀ (H 1 t)ᵀ)
            (gaussianForm (@diagonal _ ℂ LinearOrder.toDecidableEq _ fun _ ↦
              m / (((L ^ k : ℕ) : ℂ) ^ 3 * Fintype.card (SignedPerm (Fin 3))))) +
          ExteriorAlgebra.map (pairMap (P 0) (P 1)) (∑ X ∈ 𝒮, E X ζ), by
          apply Subalgebra.add_mem
          · exact map_mem_even _
              (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _))
          · exact map_mem_even _ (Subalgebra.sum_mem _ hEven)⟩
      ∃ r : ℂ, terminalDensity p (γ 0) w ρ β η b μ εv J 0
          (fun l ↦ z 0 l * Complex.exp (t * c 0 l)) (ψ 0 * U 0 t) Vint =
        Real.exp (-(εv * (J : ℝ) ^ 3)) *
          ((coarseOperatorC p (γ 0) w ρ β η b μ (z 0) (ψ 0)).det /
            (coarseOperatorC p (γ 0) w ρ β η b μ (fun _ ↦ 1) 1).det) * (1 + r) ∧
        ‖r‖ ≤ Real.exp (-(1 / 4 - 9 * ε) * v) / 2 ∧ ‖r‖ ≤ 1 / 16 := by
  obtain ⟨D₀, hD, h⟩ := exists_constant_contour_terminal_interaction_bounds hγ hγγ hw hρ hw0
    hbl hα0 hα1 hε hεmax
  refine ⟨D₀, hD, fun L _ hL M hM ↦ ?_⟩
  obtain ⟨V₀, hV₀, h'⟩ := h L hL M hM
  refine ⟨V₀, hV₀, ?_⟩
  intro v hv k J _ _ _ p hp θ μ b hμ hμ1 hb hb1 hJv hμv 𝒜 h𝒜 A t ht
    β η z c ψ U H Q _ _ fst snd hshort δ P Y 𝒮 h𝒮 Ω dom E κ hκ hψ hχ B hE ζ hζ m hm hEven εv
    Vint
  set a : ℝ := D₀⁻¹ * Real.exp ((1 / 4 - ε) * v)
  let D := fun u ↦ (b : ℂ) •
    (1 : Matrix ((Fin 3 → ZMod J) × s) ((Fin 3 → ZMod J) × s) ℂ) -
    (b : ℂ) • (blockAverageUnits (s := s)
      (fun v : (Fin 3 → ZMod (L ^ k * J)) × SignedPerm (Fin 3) ↦ β v.1)
      (fun v ↦ (ψ 0 * U 0 u) v.1) * H 0 u)
  have hD0 : D 0 = coarseOperatorC p (γ 0) w ρ β η b μ (z 0) (ψ 0) := by
    have hz0 : (fun l ↦ z 0 l * Complex.exp (0 * c 0 l)) = z 0 := by
      funext l
      simp
    have hψ0 : ψ 0 * U 0 0 = ψ 0 := by
      funext x
      ext
      simp [U]
    change coarseOperatorC p (γ 0) w ρ β η b μ (fun l ↦ z 0 l * Complex.exp (0 * c 0 l))
      (ψ 0 * U 0 0) = _
    rw [hz0, hψ0]
  rw [← hD0]
  have hc := (h' v hv k J p hp θ μ b hμ hμ1 hb hb1 hJv hμv 𝒜 h𝒜 t ht Q fst snd hshort Y 𝒮 h𝒮
    Ω dom E κ hκ hE ζ hζ m hm).2 hEven
  dsimp only at hc
  let : Fact (∀ _ : ((Fin 3 → ZMod J) × s) ×ₗ Fin 2, 0 < a) :=
    ⟨fun _ ↦ mul_pos (inv_pos.mpr (zero_lt_one.trans_le hD)) (Real.exp_pos _)⟩
  have ht0 : (D 0).det ≠ 0 := by
    intro h0
    have h1 := hc.2
    rw [h0, div_zero, zero_sub, norm_neg, norm_one] at h1
    norm_num at h1
  have hV : WeightedEven.gaussianFormEven (fun _ ↦ a) (D t - D 0) +
      WeightedEven.reweight _ 1 (fun _ ↦ a) Vint =
      ⟨gaussianForm (D t - D 0) + Vint.1, Subalgebra.add_mem _
        (mem_even_of_mem_exteriorPower_two (gaussianForm_mem_exteriorPower _)) Vint.2⟩ := rfl
  refine ⟨_, terminalDensity_eq_mul_one_add p (γ 0) w ρ β η b μ (wt := fun _ ↦ a) εv J _ _ _ _
    ht0 Vint, ?_⟩
  convert hc using 7
  all_goals first
    | rfl
    | (congr 2
       apply Subtype.ext
       change gaussianForm _ + Vint.1 = _
       exact (add_assoc _ _ _).symm)

end AffineSignedPerm
