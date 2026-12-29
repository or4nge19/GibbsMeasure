/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepMass
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberEvaluationRecovery
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivity

/-!
# The level-zero evaluation of the leg generators

QED3.tex 31a47c5, proof of thm:rgnl-current-step at `k = 0`: the evaluation homomorphisms
(l.12761–12770) read the old generators of lane C9's level-zero finite activity
`levelZeroFiniteActivity` — the ordinary legs `ψ`, `ψ̄` and the Hölder legs `χ`, `χ̄` of the pairs
`(x, x^{(3)})` of the first vertex (`levelZeroFirstFamily`, `pairGen`) — at a chamber field: at
level zero `H_0 = 1` ("At level zero these maps are identities on the chamber field",
l.10501–10502) and the Hölder quotient of the last bond has `d_X = η_0 = 1`, so `ψ ↦ Ψ`,
`χ(x, x^{(3)}) ↦ U_B(x, x^{(3)}) Ψ(x^{(3)}) - Ψ(x)` with `U_B` the bond phase. NEW statements;
the reading matrix is `evalMatrix 1 δ_{α,±B}`, `δ` the Hölder quotient of
`levelZeroFluctuationField` (weights `max(|c - c'|_∞, 1)^α`, transports `pairTransport q (±B)`).

* `AbelianGauge.pairMap_evalMatrix_one_single_inl_zero`,
  `AbelianGauge.pairMap_evalMatrix_one_single_inl_one`: the ordinary legs read the chamber
  generators.
* `AbelianGauge.pairMap_evalMatrix_one_holderQuotient_pairGen_zero`,
  `AbelianGauge.pairMap_evalMatrix_one_holderQuotient_pairGen_one`: the Hölder legs of the last
  bond read the covariant differences `e^{iqB}(x) Ψ(x^{(3)}) - Ψ(x)` and
  `e^{-iqB}(x) Ψ̄(x^{(3)}) - Ψ̄(x)` (`T ≥ 3`, `s_c ≥ 1`).
* `AbelianGauge.sum_map_comp_pairMap_firstVertex_levelZero_eq_map_gaussianForm` (l.12785–12787,
  "At zero the explicit first vertex gives this same identity with the chamber pairing"): for
  every insertion `Φ` of the chamber generators (`Φ = σ`, `Ψ ↦ Ψ^f`, for `ev_1`; `Φ = inr ∘ σ^c`,
  `Ψ ↦ Ψ^c`, for `ev`), the cube sum of the first vertices `𝒱_0(Z, □)` of `levelZeroFirstFamily`
  evaluated by `Φ ∘ pairMap (evalMatrix 1 δ_B) (evalMatrix 1 δ_{-B})` is
  `Φ_* gaussianForm (48⁻¹ (D_{B + Z} - D_B))`: r25's first vertex with its four evaluation
  hypotheses discharged.

NOT STATED here (weaker than the print, said first): `h𝒴₀`, `ev ∑_Y F_0(Y) = V_0^x` for the whole
level-zero finite activity (the two localizations and the shift `W_0^#(1, B)` of
`levelZeroFluctuationField` against the substitution of the block integration), `hFb₀`, the
level-zero log identity, `(EX₀)`, `(IN₀)`.

## References

* QED3.tex 31a47c5: l.10501–10502, l.10999–11026, l.11559–11561, l.12761–12787.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section LevelZeroLegs

variable {T : ℕ} [NeZero T] {sc : ℕ}

/-- **The ordinary legs read the chamber generators at level zero** (`H_0 = 1`, QED3.tex 31a47c5
l.10501–10502): the reading `pairMap (evalMatrix 1 δ) (evalMatrix 1 δ̄)` sends the ordinary leg
`ψ(a)` to the chamber generator `Ψ_a`, for all Hölder quotients `δ`, `δ̄`. -/
theorem pairMap_evalMatrix_one_single_inl_zero [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    (δ δb : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (a : ChamberSite T × (Fin 2 ⊕ Fin 2)) :
    pairMap (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ) δ) (evalMatrix 1 δb)
        (Pi.single (toLex (Sum.inl a, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) 1) =
      Pi.single (toLex (a, 0)) 1 := by
  rw [pairMap_single_zero]
  simp only [evalMatrix_apply_inl, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The barred ordinary legs read the barred chamber generators at level zero**:
`ψ̄(a) ↦ Ψ̄_a`. -/
theorem pairMap_evalMatrix_one_single_inl_one [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    (δ δb : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (a : ChamberSite T × (Fin 2 ⊕ Fin 2)) :
    pairMap (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ) δ) (evalMatrix 1 δb)
        (Pi.single (toLex (Sum.inl a, 1) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) 1) =
      Pi.single (toLex (a, 1)) 1 := by
  rw [pairMap_single_one]
  simp only [evalMatrix_apply_inl, Matrix.one_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- **The Hölder leg of the last bond reads the covariant difference at level zero** (QED3.tex
31a47c5 l.11023–11026 with l.9046–9050): for `T ≥ 3` and `s_c ≥ 1`, the Hölder quotient of
`levelZeroFluctuationField` (weight `max(|c - c'|_∞, 1)^α = 1` on the last bond, transport
`U_B(x, x^{(3)}) = e^{iqB}(x)`, `pairTransport_chamberNeighbor_last`) reads the pair leg
`χ(x, x^{(3)}, β)` as `e^{iqB}(x) Ψ(x^{(3)}, β) - Ψ(x, β)`. -/
theorem pairMap_evalMatrix_one_holderQuotient_pairGen_zero (hT : 3 ≤ T) (hsc : 1 ≤ sc)
    (q α : ℝ) [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (δb : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (x : ChamberSite T) (β : Fin 2 ⊕ Fin 2) :
    pairMap (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
        (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
          (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
          (fun y ↦ pairTransport q B y.1.1.1 y.1.2.1))) (evalMatrix 1 δb)
        (Pi.single (pairGen (sc := sc) 0
          (x, chamberNeighbor (ZMod.torusCast T) x (Fin.last 3), β)) 1) =
      bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last 3) •
          Pi.single (toLex ((chamberNeighbor (ZMod.torusCast T) x (Fin.last 3), β), 0)) 1 -
        Pi.single (toLex ((x, β), 0)) 1 := by
  have hp := HolderPair.ofSites_of_ne (sc := sc) (ne_chamberNeighbor_last (ZMod.torusCast T) x)
    ((torusSupDist_chamberNeighbor_last_le_one hT x).trans hsc)
  have hD : (max (ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1 : ℝ)
      1) ^ α = 1 := by
    rw [max_eq_right (by exact_mod_cast torusSupDist_chamberNeighbor_last_le_one hT x),
      Real.one_rpow]
  rw [pairGen, pairMap_single_zero]
  simp only [evalMatrix_apply_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.holderQuotient_apply_of_scalar, hp,
    hD, RCLike.ofReal_one, div_one, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, pairTransport_chamberNeighbor_last hT]

/-- **The barred Hölder leg of the last bond at level zero**: with the barred quotient at `-B`,
the pair leg `χ̄(x, x^{(3)}, β)` reads `e^{-iqB}(x) Ψ̄(x^{(3)}, β) - Ψ̄(x, β)`
(`U_{-B} = U_B⁻¹`: `linkPhaseC_neg`, `bondPhaseC_inv`). -/
theorem pairMap_evalMatrix_one_holderQuotient_pairGen_one (hT : 3 ≤ T) (hsc : 1 ≤ sc)
    (q α : ℝ) [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))]
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (δ : Matrix (HolderPair T sc × (Fin 2 ⊕ Fin 2)) (ChamberSite T × (Fin 2 ⊕ Fin 2)) ℂ)
    (x : ChamberSite T) (β : Fin 2 ⊕ Fin 2) :
    pairMap (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ) δ)
        (evalMatrix 1 (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
          (fun y : HolderPair T sc ↦ y.1.1) (fun y ↦ y.1.2)
          (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
          (fun y ↦ pairTransport q (-B) y.1.1.1 y.1.2.1)))
        (Pi.single (pairGen (sc := sc) 1
          (x, chamberNeighbor (ZMod.torusCast T) x (Fin.last 3), β)) 1) =
      (bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x (Fin.last 3))⁻¹ •
          Pi.single (toLex ((chamberNeighbor (ZMod.torusCast T) x (Fin.last 3), β), 1)) 1 -
        Pi.single (toLex ((x, β), 1)) 1 := by
  have hp := HolderPair.ofSites_of_ne (sc := sc) (ne_chamberNeighbor_last (ZMod.torusCast T) x)
    ((torusSupDist_chamberNeighbor_last_le_one hT x).trans hsc)
  have hD : (max (ZMod.torusSupDist x.1 (chamberNeighbor (ZMod.torusCast T) x (Fin.last 3)).1 : ℝ)
      1) ^ α = 1 := by
    rw [max_eq_right (by exact_mod_cast torusSupDist_chamberNeighbor_last_le_one hT x),
      Real.one_rpow]
  rw [pairGen, pairMap_single_one]
  simp only [evalMatrix_apply_inr, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.holderQuotient_apply_of_scalar, hp,
    hD, RCLike.ofReal_one, div_one, sub_smul, ite_smul, one_smul, zero_smul,
    Finset.sum_sub_distrib, pairTransport_chamberNeighbor_last hT, linkPhaseC_neg, bondPhaseC_inv]

/-- **The first vertex of the level-zero finite activity, evaluated** (QED3.tex 31a47c5
l.12785–12787, "At zero the explicit first vertex gives this same identity with the chamber
pairing: `D_0(B) = D_B + μ` and the mass form has no connection dependence"; the `G₁` term of
eq:rgnl-first-contour-evaluation l.12780–12784 at `k = 0`, with eq:rg-step-first-vertex
l.10999–11009 and its evaluation l.11023–11026): for `T ≥ 3`, `s_c ≥ 1` and every insertion `Φ`
of the chamber generators, the cube sum of the first vertices `𝒱_0(Z, □)` on the legs of lane
C9's `levelZeroFirstFamily` (ordinary legs `ψ`, `ψ̄`; Hölder legs `χ`, `χ̄` of the pairs
`(x, x^{(3)})`, `pairGen`; site measure `1/48`) evaluated by
`Φ ∘ pairMap (evalMatrix 1 δ_{α,B}) (evalMatrix 1 δ_{α,-B})` (the Hölder quotients of
`levelZeroFluctuationField`) is `Φ_* gaussianForm (48⁻¹ (D_{B + Z} - D_B))`, i.e.
`-⟨Φ Ψ̄, (D_{B + Z} - D_B) Φ Ψ⟩^ch`, for every complex `B`, `Z` and every `α`: r25's
`sum_map_firstVertex_levelZero_eq_map_gaussianForm` with its four evaluation hypotheses
discharged. At `Φ = σ` (`Ψ ↦ Ψ^f`) it is the evaluation `ev_1` (resp. `ev_f`) of the print; at
`Φ = inr ∘ σ^c` (`Ψ ↦ Ψ^c`) the evaluation `ev`. -/
theorem sum_map_comp_pairMap_firstVertex_levelZero_eq_map_gaussianForm (hT : 3 ≤ T)
    (hsc : 1 ≤ sc) (ρ q α : ℝ) [LinearOrder (ChamberSite T × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {E : Type*} [AddCommGroup E] [Module ℂ E]
    (Φ : ((ChamberSite T × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ] E)
    (B Z : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) {C : Type*} [Fintype C] [DecidableEq C]
    (cube : ChamberSite T → C) :
    ∑ c : C, ExteriorAlgebra.map (Φ ∘ₗ pairMap
        (evalMatrix (1 : Matrix (ChamberSite T × (Fin 2 ⊕ Fin 2)) _ ℂ)
          (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) (fun y : HolderPair T sc ↦ y.1.1)
            (fun y ↦ y.1.2) (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
            (fun y ↦ pairTransport q B y.1.1.1 y.1.2.1)))
        (evalMatrix 1 (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2)
          (fun y : HolderPair T sc ↦ y.1.1) (fun y ↦ y.1.2)
          (fun y ↦ (max (ZMod.torusSupDist y.1.1.1 y.1.2.1 : ℝ) 1) ^ α)
          (fun y ↦ pairTransport q (-B) y.1.1.1 y.1.2.1))))
        (firstVertex (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1))
          (fun a ↦ pairGen (sc := sc) 0
            (a.1, chamberNeighbor (ZMod.torusCast T) a.1 (Fin.last 3), a.2))
          (fun a ↦ pairGen (sc := sc) 1
            (a.1, chamberNeighbor (ZMod.torusCast T) a.1 (Fin.last 3), a.2))
          (48 : ℂ)⁻¹ (linkPhaseC q Z) {x | cube x = c}) =
      ExteriorAlgebra.map Φ (gaussianForm ((48 : ℂ)⁻¹ •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q (B + Z)) i -
        ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i))) := by
  refine sum_map_firstVertex_levelZero_eq_map_gaussianForm ρ q _ _ _ _ _ Φ B Z (fun a ↦ ?_)
    (fun a ↦ ?_) (fun x β' ↦ ?_) (fun x α' ↦ ?_) cube
  · rw [LinearMap.comp_apply]
    convert congrArg Φ (pairMap_evalMatrix_one_single_inl_zero _ _ a)
  · rw [LinearMap.comp_apply]
    convert congrArg Φ (pairMap_evalMatrix_one_single_inl_one _ _ a)
  · rw [LinearMap.comp_apply, ← map_smul, ← map_sub]
    convert congrArg Φ (pairMap_evalMatrix_one_holderQuotient_pairGen_zero hT hsc q α B _ x β')
  · rw [LinearMap.comp_apply, ← map_smul, ← map_sub]
    convert congrArg Φ (pairMap_evalMatrix_one_holderQuotient_pairGen_one hT hsc q α B _ x α')

end LevelZeroLegs

end AbelianGauge
