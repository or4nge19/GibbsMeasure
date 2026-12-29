/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReconstructionSubstitutionLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberScaledCorrectionLattice

/-!
# The lattice symmetry of the localized fluctuation activity and of `E_k^#`

The assembly of the lattice line of [NL1, prop:rgnl-symmetries], eq:rgnl-lattice-symmetry
(QED3.tex 31a47c5 l.12249–12260), at the chamber data of NLM1's `E_k^#`, from the premises of
`finiteActivity_finsetCongr` proved in `ReconstructionSubstitutionLattice`.

* `WeightedEven.val_liftContinuous_comp_map`: the continuous even lift commutes with an
  automorphism of the generators and a homeomorphism of the parameters.
* `isLatticeCovariant_fluctuationActivity_liftContinuous`: the connected logarithm `E^#` of lifted
  local terms is lattice covariant when the local terms are carried to each other by a
  substitution `h × a` of all generators (`det h = 1`, Gaussian form fixed), a measure-preserving
  homeomorphism of the box variables, a bijection of the terms and an automorphism of the cube
  graph preserving the gas (`fluctuationLogarithm_map_iso`).
* `chargeConj_mul_list_prod_mul_transpose`, `exists_smul_chargeConj_mul_inv_mul_eq_transpose`:
  for a word `S` in RN1's generators `γ₁, γ₂, γ₃, γ₅`, `𝖢⁻¹ S 𝖢 Sᵀ = (-1)^{|S|}` and
  `(-1)^{|S|} 𝖢⁻¹ S⁻¹ 𝖢 = Sᵀ` (`𝖢 = i γ₂`); for every `S` of the spin group there is a sign `c`
  with `c 𝖢⁻¹ S⁻¹ 𝖢 = Sᵀ`: the barred spin matrix `c (V' S' V)` of `a_g` at the source's
  `V = 𝖢`, `V' = -𝖢` (`= 𝖢⁻¹`), `S' = S⁻¹` is RN1's `Sᵀ`.
* `det_firstLatticeSubst_ne_zero`: RN1's substitution `a_g` is invertible for nonzero signs and
  invertible spin matrices.
* `weakenedFirstFamily_finsetCongr_blockSymm_add_seam` (`hG`),
  `fluctuationShift_finsetCongr_blockSymm_add_seam` (`hshift`),
  `localInteraction_finsetCongr_blockSymm_add_seam` (`hI`),
  `map_prodMap_reconstructionSubstitutionMap_finsetCongr_blockSymm_add_seam` (`hsub`) and
  **`chamberFiniteActivity_finsetCongr_blockSymm_add_seam`**: the premises of
  `finiteActivity_finsetCongr` in one parametrization of the step symmetry
  (`g = blockSymm (L^k M) r t` on the sites, `φ = blockSymm 1 r t = blockSymm L r a'` on the
  polymers, the weakening parameters relabelled by `weakeningParamPerm L r a'`), and its conclusion
  for NLM1's localized fluctuation activity `F` (`chamberFiniteActivity`) at the seam-shifted
  pairs `(𝒜 + A_χ, 𝒞)`, `(g 𝒜 + A_χ, g 𝒞)`: reduction of eq:rgnl-lattice-symmetry for `F` with
  the spin intertwiner, the photon covariance and the lattice clauses of `E`, `y` as premises.
* `isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap`,
  `chamberFiniteActivity_boxMap_finsetCongr_blockSymm_add_seam`,
  `chamberFluctuationLogarithm_finsetCongr_blockSymm_add_seam`: the local terms of `E_k^#` at the
  box map `σ_g` of MBM1's signed basis permutation, and `E_k^#` itself under the step symmetry
  (reduction: spin intertwiner and the lattice clauses of `E`, `y` as premises).
* `mul_spinMatrix_mul_of_conj_eq`, `bondHopping_mul_eq_of_conj_eq`: RN1's spin data
  `S γ_μ S⁻¹ = r_μ γ_μ` give the hopping intertwiner `hB`.
* `chamberFluctuationLogarithm_remainderFamily_finsetCongr_blockSymm_add_seam`: the reduction of
  eq:rgnl-lattice-symmetry for `E_k^#` to the two inputs of the incoming family, the lattice
  clause of its remainder on all pairs and the mass extraction (a scalar), and
  **`isLatticeCovariant_chamberActivityLogarithm`**: eq:rgnl-lattice-symmetry for NLM1's `E_k^#`
  at the chamber activities (`chamberActivityLogarithm`) at the antiperiodic character, for
  `𝓔 ∈ K_k^{x,ℂ}` and every step symmetry `(S, L a')` of `𝔾_k^L`, on all connection pairs — the
  hypothesis `hE` of `isLatticeCovariant_chamberScaledCorrection`;
  `isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace`: the lattice clause of
  `K_{k+1}^{x,ℂ}` for `E_k^*` at the same data. Both at every level `k ≥ 0` (at `k = 0` the
  photon family is MBM1's `H_0`), with the invariance of the polymer families (binders of `E_k^#`)
  as premises.
* `isLatticeCovariant_chamberActivityLogarithm_connected`,
  `isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace_connected`: the same at
  the source's polymer families (all wall-connected polymers), the invariance premises discharged.
* `mem_gaugeDomain_of_connectionAct_blockSymm_mem`,
  `isLatticeCovariant_univ_extendFamily_of_mem_chamberSingleActivitySpace`,
  `isLatticeCovariant_remainderFamily_of_isLatticeCovariant`,
  `isLatticeCovariant_univ_remainderFamily_fst_of_mem_chamberSingleActivitySpace`: the remainder
  of the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` of `E ∈ K_k^ℂ` is covariant on all pairs;
  **`isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst`** (`E_k^#` at the lift) and
  **`isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace`**
  (`_connected`: at the source's families): the lattice clause of `K_{k+1}` for the
  one-connection correction formed from `(m, E)` (l.12542–12543), every `k ≥ 0`.

## References

* [NL1] *The exact nonlinear renormalization step* (QED3.tex at 31a47c5), §RGNL symmetries.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven
open scoped Kronecker

namespace ExteriorAlgebra.WeightedEven

variable {I M X : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  {b : Module.Basis I ℂ M} {w : I → ℝ} [Fact (∀ i, 0 < w i)] [TopologicalSpace X]

/-- **The continuous even lift commutes with an automorphism of the generators and a
homeomorphism of the parameters** (home: `FluctuationField`, after `val_liftContinuous`; the
form of `val_liftContinuous_map` with a relabelling `σ` of the parameters): if
`f' (σ x) = φ_* f x` for every `x`, then `lift f' (σ x) = φ_* lift f x` in value. No continuity of
`f` is used. -/
theorem val_liftContinuous_comp_map (φe : M ≃ₗ[ℂ] M) {φ : M →ₗ[ℂ] M}
    (hφ : (φe : M →ₗ[ℂ] M) = φ) (σ : X ≃ₜ X) {f f' : X → ExteriorAlgebra ℂ M}
    (h : ∀ x, f' (σ x) = ExteriorAlgebra.map φ (f x)) (x : X) :
    val b w (liftContinuous b w f' (σ x)) =
      ExteriorAlgebra.map φ (val b w (liftContinuous b w f x)) := by
  subst hφ
  by_cases hf : ∃ G : C(X, WeightedEven b w), ∀ x, val b w (G x) = f x
  · obtain ⟨G, hG⟩ := hf
    have hf' : ∃ G' : C(X, WeightedEven b w), ∀ x, val b w (G' x) = f' x :=
      ⟨⟨fun x ↦ mapAlgEquiv b w φe (G (σ.symm x)),
        (mapAlgEquiv b w φe).continuous.comp (G.continuous.comp σ.symm.continuous)⟩,
        fun x ↦ by
          change ExteriorAlgebra.map (φe : M →ₗ[ℂ] M) (val b w (G (σ.symm x))) = f' x
          rw [hG, ← h, Homeomorph.apply_symm_apply]⟩
    rw [val_liftContinuous_of_exists hf', val_liftContinuous_of_exists ⟨G, hG⟩, h]
  · have hf' : ¬ ∃ G' : C(X, WeightedEven b w), ∀ x, val b w (G' x) = f' x := by
      rintro ⟨G', hG'⟩
      refine hf ⟨⟨fun x ↦ mapAlgEquiv b w φe.symm (G' (σ x)),
        (mapAlgEquiv b w φe.symm).continuous.comp (G'.continuous.comp σ.continuous)⟩,
        fun x ↦ ?_⟩
      change ExteriorAlgebra.map (φe.symm : M →ₗ[ℂ] M) (val b w (G' (σ x))) = f x
      rw [hG', h, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, LinearEquiv.symm_comp,
        ExteriorAlgebra.map_id, AlgHom.id_apply]
    simp only [liftContinuous, hf, hf', ↓reduceDIte, ContinuousMap.zero_apply, map_zero]

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

section LatticeLift

open Extraction

variable {κ G Lb T D : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G]
  (w : G → ℝ) (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : κ → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **The lattice motions of the connected logarithm at lifted local terms** (home:
`FluctuationActivity`, after `map_fluctuationActivity_eq`; [NL1, eq:rgnl-lattice-symmetry],
QED3.tex 31a47c5 l.12249–12260, "The photon box measure is invariant. The preceding commutation
rules through both localizations, integration and the connected series prove", l.12314–12318):
let `h` be a linear automorphism of the fluctuation pairs fixing `∑ₜ νₜ ψ̄ₜ ψₜ` with `det h = 1`,
`a` one of the old generators, `σ` a measure-preserving homeomorphism of the box variables, `φ`
an automorphism of the cube graph preserving the gas `Λ`, `τ` a bijection of the local terms
carrying their supports by `φ`, and `gD` a map of the connection pairs. If the local terms satisfy
`F(gD ζ; τ t, σ Φ) = (h × a)_* F(ζ; t, Φ)` for `ζ ∈ dom`, then `E^#` of their continuous lifts is
lattice covariant: `E^#(φ X; gD ζ) = a_* E^#(X; ζ)` (`fluctuationLogarithm_map_iso` at
`Ψ = (h × a)_* ∘ σ⁻¹*`, the field Gaussian integral intertwining it with `a_*`). -/
theorem isLatticeCovariant_fluctuationActivity_liftContinuous
    (h : (κ ×ₗ Fin 2 → ℂ) ≃ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ))
    (hh : map (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) (gaussianForm (Matrix.diagonal fun t ↦
      (ν t : ℂ))) = gaussianForm (Matrix.diagonal fun t ↦ (ν t : ℂ)))
    (hdet : LinearMap.det (h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _) = 1) (a : (G → ℂ) ≃ₗ[ℂ] (G → ℂ))
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (φ : cubeWallGraph (Fin 3) (ZMod n) ≃g cubeWallGraph (Fin 3) (ZMod n)) (τ : T ≃ T)
    (sup : T → Finset (Fin 3 → ZMod n)) (hs : ∀ t, sup (τ t) = φ.toEquiv.finsetCongr (sup t))
    (gD : D → D) (dom : Set D)
    (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (hF : ∀ ζ ∈ dom, ∀ t Φ, F (gD ζ) (τ t) (σ Φ) =
      map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (a : (G → ℂ) →ₗ[ℂ] (G → ℂ))) (F ζ t Φ))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (hΛ : ∀ X, φ.toEquiv.finsetCongr X ∈ Λ ↔ X ∈ Λ) :
    IsLatticeCovariant φ.toEquiv.finsetCongr gD (a : (G → ℂ) →ₗ[ℂ] (G → ℂ)) dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW ν μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ) := by
  intro X ζ hζ
  let P := mapAlgEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (h.prodCongr a)
  let Ψ := ((P.toAlgEquiv.toAlgHom).compLeftContinuous ℂ (α := ∀ l, Ω l) P.continuous).comp
    (ContinuousMap.compRightAlgHom ℂ _ (σ.symm : C(∀ l, Ω l, ∀ l, Ω l)))
  have hP : ∀ x, val _ _ (P x) = map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
      (a : (G → ℂ) →ₗ[ℂ] (G → ℂ))) (val _ _ x) := fun x ↦ rfl
  have hΨ : Continuous Ψ := (ContinuousMap.continuous_postcomp _).comp
    (ContinuousMap.compRightAlgHom_continuous ℂ _ _)
  have hσ' : MeasurePreserving σ.symm (Measure.pi μ) (Measure.pi μ) :=
    MeasurePreserving.symm σ.toMeasurableEquiv hσ
  have hint : ∀ G', fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ (Ψ G') =
      mapAlgEquiv (Pi.basisFun ℂ G) w a (fieldGaussianIntegral (Pi.basisFun ℂ G) w wW ν μ G') := by
    intro G'
    rw [fieldGaussianIntegral_apply, fieldGaussianIntegral_apply,
      ← ContinuousAlgEquiv.toContinuousLinearEquiv_apply,
      ← ContinuousLinearEquiv.integral_comp_comm]
    refine Eq.trans ?_ (hσ'.integral_comp σ.symm.measurableEmbedding _)
    congr 1
    funext Φ
    refine val_injective _ w ?_
    rw [ContinuousAlgEquiv.toContinuousLinearEquiv_apply, val_mapAlgEquiv, val_gaussianIntegral,
      val_gaussianIntegral]
    change gaussianPartialIntegral ν (val _ _ (P (G' (σ.symm Φ)))) = _
    rw [hP, gaussianPartialIntegral_map_prodMap ν _ hh, hdet, one_smul]
  have hV : ∀ t, liftContinuous _ _ (F (gD ζ) (τ t)) = Ψ (liftContinuous _ _ (F ζ t)) :=
    fun t ↦ ContinuousMap.ext fun Φ ↦ val_injective _ _ <| by
      have key := val_liftContinuous_comp_map (b := ((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod
        (Pi.basisFun ℂ G)).reindex toLex) (w := fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))
        (h.prodCongr a) rfl σ (hF ζ hζ t) (σ.symm Φ)
      rw [Homeomorph.apply_symm_apply] at key
      exact key.trans (hP _).symm
  have hΛ' : Λ.map (overlapGraphIso φ).toEquiv.toEmbedding = Λ := by
    refine Finset.eq_of_subset_of_card_le (fun Y hY ↦ ?_) (by rw [Finset.card_map])
    obtain ⟨X', hX', rfl⟩ := Finset.mem_map.1 hY
    exact (hΛ X').2 hX'
  have key := fluctuationLogarithm_map_iso (Pi.basisFun ℂ G) w wW ν μ
    (mapAlgEquiv (Pi.basisFun ℂ G) w a).toContinuousLinearEquiv
    (fun x y ↦ map_mul (mapAlgEquiv (Pi.basisFun ℂ G) w a) x y)
    (map_one (mapAlgEquiv (Pi.basisFun ℂ G) w a)) Ψ.toRingHom hΨ hint φ τ sup sup
    (fun t ↦ by rw [hs, Equiv.finsetCongr_apply]) (fun t ↦ liftContinuous _ _ (F ζ t))
    (fun t ↦ liftContinuous _ _ (F (gD ζ) t)) hV Λ X
  rw [hΛ'] at key
  change val _ _ (fluctuationLogarithm (Pi.basisFun ℂ G) w wW ν μ sup
      (fun t ↦ liftContinuous _ _ (F (gD ζ) t)) Λ (X.map φ.toEquiv.toEmbedding)) =
    map (a : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (val _ _ (fluctuationLogarithm (Pi.basisFun ℂ G) w wW ν μ
      sup (fun t ↦ liftContinuous _ _ (F ζ t)) Λ X))
  rw [key]
  rfl

/-- **The lattice motions of `E^#` for a contragredient fermion substitution and an invertible
substitution of the old generators** (`isLatticeCovariant_fluctuationActivity_liftContinuous` at
`h = pairMap P Q` with `Q Pᵀ = 1`, unit fluctuation covariance, and `a` with `det a ≠ 0`:
`map_pairMap_gaussianForm_one_of_mul_transpose`, `det_pairMap_of_mul_transpose`). -/
theorem isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap (P Q : Matrix κ κ ℂ)
    (hPQ : Q * P.transpose = 1) (a : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (ha : LinearMap.det a ≠ 0)
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (φ : cubeWallGraph (Fin 3) (ZMod n) ≃g cubeWallGraph (Fin 3) (ZMod n)) (τ : T ≃ T)
    (sup : T → Finset (Fin 3 → ZMod n)) (hs : ∀ t, sup (τ t) = φ.toEquiv.finsetCongr (sup t))
    (gD : D → D) (dom : Set D)
    (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (hF : ∀ ζ ∈ dom, ∀ t Φ, F (gD ζ) (τ t) (σ Φ) =
      map ((pairMap P Q).prodMap a) (F ζ t Φ))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (hΛ : ∀ X, φ.toEquiv.finsetCongr X ∈ Λ ↔ X ∈ Λ) :
    IsLatticeCovariant φ.toEquiv.finsetCongr gD a dom
      (fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ 1) μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ) := by
  have hdet : LinearMap.det (pairMap P Q) = 1 := det_pairMap_of_mul_transpose hPQ
  have hh : map (pairMap P Q) (gaussianForm (Matrix.diagonal fun t : κ ↦
      (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ)) := by
    have h1 : (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ)) = 1 := by
      simp only [Units.val_one]
      exact Matrix.diagonal_one
    rw [h1]
    exact map_pairMap_gaussianForm_one_of_mul_transpose hPQ
  exact isLatticeCovariant_fluctuationActivity_liftContinuous w wW (fun _ ↦ 1) μ
    ((pairMap P Q).equivOfDetNeZero (by rw [hdet]; exact one_ne_zero)) hh hdet
    (a.equivOfDetNeZero ha) σ hσ φ τ sup hs gD dom F hF Λ hΛ

end LatticeLift

end AbelianGauge

namespace AbelianGauge.Extraction

section ChargeConjugationWord

open Matrix

/-- **The charge-conjugation sign is multiplicative**: for `C C' = 1`, if `C' S C Sᵀ = a • 1` and
`C' T C Tᵀ = b • 1`, then `C' (S T) C (S T)ᵀ = (a b) • 1`. -/
theorem conj_mul_mul_transpose_mul {m : Type*} [Fintype m] [DecidableEq m]
    {C C' S T : Matrix m m ℂ} (hCC : C * C' = 1) {a b : ℂ} (hS : C' * S * C * Sᵀ = a • 1)
    (hT : C' * T * C * Tᵀ = b • 1) :
    C' * (S * T) * C * (S * T)ᵀ = (a * b) • 1 := by
  have key : C' * (S * T) * C * (S * T)ᵀ = C' * S * C * (C' * T * C * Tᵀ) * Sᵀ := by
    rw [transpose_mul]
    calc C' * (S * T) * C * (Tᵀ * Sᵀ) = C' * S * (C * C') * T * C * (Tᵀ * Sᵀ) := by
          rw [hCC, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [key, hT, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS, smul_smul, mul_comm b a]

/-- **The charge-conjugation sign of a word in RN1's generators** ([RN1, §2.1], RNM1.tex:398–401;
NLM1's "`(S⁻¹)ᵀ = ±𝖢⁻¹ S 𝖢`", QED3.tex 31a47c5 l.12305): for `𝖢 = i γ₂` (`𝖢⁻¹ = -i γ₂`) and a
product `S` of `γ₁, γ₂, γ₃, γ₅`, `𝖢⁻¹ S 𝖢 Sᵀ = (-1)^{|S|}`, `|S|` the length of the word (each
generator gives `-1`, `chargeConj_mul_chamberGamma_mul_transpose`,
`chargeConj_mul_chamberGammaFive_mul_transpose`). -/
theorem chargeConj_mul_list_prod_mul_transpose
    (l : List (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))
    (hl : ∀ x ∈ l, (∃ μ, x = chamberGamma μ) ∨ x = chamberGammaFive) :
    (-Complex.I • chamberGamma 1) * l.prod * (Complex.I • chamberGamma 1) * l.prodᵀ =
      ((-1 : ℂ) ^ l.length) • 1 := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hI' : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hCC : (Complex.I • chamberGamma 1) * (-Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul, chamberGamma_mul_self]
  have hC'C : (-Complex.I • chamberGamma 1) * (Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI', one_smul, chamberGamma_mul_self]
  induction l with
  | nil =>
    rw [List.prod_nil, Matrix.mul_one, transpose_one, Matrix.mul_one, hC'C, List.length_nil,
      pow_zero, one_smul]
  | cons x l ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    refine conj_mul_mul_transpose_mul hCC ?_ (ih fun y hy ↦ hl y (List.mem_cons_of_mem _ hy))
    rcases hl x List.mem_cons_self with ⟨μ, rfl⟩ | rfl
    · exact (chargeConj_mul_chamberGamma_mul_transpose μ).trans (neg_one_smul ℂ _).symm
    · exact (chargeConj_mul_chamberGammaFive_mul_transpose).trans (neg_one_smul ℂ _).symm

/-- **The barred spin matrix of a word at the source's charge conjugation** (the hand
computation `c = (-1)^{deg S}` of the round-149 note, proved): for `S` a product of `|S|` of RN1's
generators `γ₁, γ₂, γ₃, γ₅`, `V = 𝖢 = i γ₂` and `V' = -𝖢 = 𝖢⁻¹`,
`(-1)^{|S|} (V' S⁻¹ V) = Sᵀ` (`chargeConj_mul_list_prod_mul_transpose`,
`conj_eq_smul_transpose_of_conj_mul_transpose_eq`). -/
theorem neg_one_pow_smul_chargeConj_mul_inv_mul_eq_transpose
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ}
    (l : List (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ))
    (hl : ∀ x ∈ l, (∃ μ, x = chamberGamma μ) ∨ x = chamberGammaFive)
    (hSl : (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = l.prod) :
    ((-1 : ℂ) ^ l.length) • (-(Complex.I • chamberGamma 1) *
        ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * (Complex.I • chamberGamma 1)) =
      (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ := by
  have hI : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  have hI' : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
  have hCC : (Complex.I • chamberGamma 1) * (-Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, one_smul, chamberGamma_mul_self]
  have hC'C : (-Complex.I • chamberGamma 1) * (Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI', one_smul, chamberGamma_mul_self]
  have hcast : ((((-1 : ℤˣ) ^ l.length : ℤˣ) : ℤ) : ℂ) = (-1 : ℂ) ^ l.length := by push_cast; rfl
  have hw := chargeConj_mul_list_prod_mul_transpose l hl
  rw [← hSl, ← hcast] at hw
  have h2 := (conj_eq_smul_transpose_of_conj_mul_transpose_eq hCC hC'C hw).2.1
  have hεε : (-1 : ℂ) ^ l.length * (-1 : ℂ) ^ l.length = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  rw [← neg_smul, h2, hcast, smul_smul, hεε, one_smul]

/-- **The barred spin matrix at the source's charge conjugation** (the identity
`c (V' S' V) = Sᵀ` owed at the assembly, Divergences NLM1-8.1-M′ (y)): for `S` in RN1's spin group,
`V = 𝖢 = i γ₂`, `V' = -𝖢 = 𝖢⁻¹` and `S' = S⁻¹` there is a sign `c` (`c² = 1`; on a word,
`c = (-1)^{|S|}`, `neg_one_pow_smul_chargeConj_mul_inv_mul_eq_transpose`) with
`c (V' S' V) = Sᵀ`: the spin matrices `![S', c (V' S' V)]` of the substitution `a_g` of the
lattice lemmas are RN1's `![S⁻¹, Sᵀ]` of `chamberActivitySpace`
(`exists_chargeConj_conj_eq_of_mem_chamberSpinGroup`). -/
theorem exists_smul_chargeConj_mul_inv_mul_eq_transpose
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup) :
    ∃ c : ℂ, c * c = 1 ∧ c • (-(Complex.I • chamberGamma 1) *
        ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * (Complex.I • chamberGamma 1)) =
      (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ᵀ := by
  obtain ⟨ε, -, h2⟩ := exists_chargeConj_conj_eq_of_mem_chamberSpinGroup hS
  have hεε : ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  exact ⟨((ε : ℤ) : ℂ), hεε, by rw [← neg_smul, h2, smul_smul, hεε, one_smul]⟩

end ChargeConjugationWord

section FirstLatticeSubstDet

open Matrix

variable {N sc : ℕ} {s B₁ : Type*} [Fintype s] [DecidableEq s] [Finite B₁] [NeZero N]
  [LinearOrder (FirstLeg N sc s B₁)]

omit [Fintype s] in
/-- **The spin chart of the unit Kronecker matrix** (home: Mathlib staging, Matrix/Kronecker): for
an equivalence `e : ι ≃ Λ × s`, `(1 ⊗ 1)(e ·, e ·) = 1`. -/
theorem one_kronecker_one_submatrix_eq_one {ι Λ : Type*} [DecidableEq ι] [DecidableEq Λ]
    (e : ι ≃ Λ × s) : ((1 : Matrix Λ Λ ℂ) ⊗ₖ (1 : Matrix s s ℂ)).submatrix e e = 1 := by
  ext i j
  simp only [submatrix_apply, kroneckerMap_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h
    simp
  · have h' : ¬ ((e i).1 = (e j).1 ∧ (e i).2 = (e j).2) := fun h₁ ↦
      h (e.injective (Prod.ext h₁.1 h₁.2))
    rw [ite_eq_right h]
    by_cases h1 : (e i).1 = (e j).1
    · rw [ite_eq_left h1, ite_eq_right fun h2 ↦ h' ⟨h1, h2⟩, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

/-- **RN1's substitution `a_g` of the first-localization generators is invertible** (home:
`ChamberFiniteActivityLattice`, after `firstLatticeSubst`): for nonzero signs `ε_u`, `ε` and
invertible spin matrices, `det a_g ≠ 0` (`firstLatticeSubst_eq_pairMap`, `det_pairMap`: a signed
relabelling times `1 ⊗ M ω`, whose inverse is `1 ⊗ (M ω)⁻¹`). -/
theorem det_firstLatticeSubst_ne_zero (ρ : B₁ ≃ B₁) {εu : B₁ → ℂ} (hεu : ∀ b, εu b ≠ 0)
    (g : AffineSignedPerm (Fin 3)) {ε : (Fin 3 → ZMod N) → ℂ} (hε : ∀ x, ε x ≠ 0)
    {M : Fin 2 → Matrix s s ℂ} (hM : ∀ ω, (M ω).det ≠ 0) :
    LinearMap.det (firstLatticeSubst (sc := sc) ρ εu g ε M) ≠ 0 := by
  classical
  have := Fintype.ofFinite B₁
  have hd : ∀ i, (Sum.elim (fun b : B₁ × s ↦ εu b.1) fun ξ : ActivityLeg N sc s ↦
      ε (legSite ξ)) i ≠ 0 := by
    rintro (b | ξ)
    · exact hεu b.1
    · exact hε _
  have hK : ∀ ω, IsUnit ((((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc))
      (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ M ω).submatrix firstLegChart
        firstLegChart : Matrix (FirstLeg N sc s B₁) (FirstLeg N sc s B₁) ℂ)).det := fun ω ↦ by
    refine Matrix.isUnit_det_of_right_inverse (B := ((1 : Matrix (B₁ ⊕ (ChamberSite N ⊕
      HolderPair N sc)) (B₁ ⊕ (ChamberSite N ⊕ HolderPair N sc)) ℂ) ⊗ₖ (M ω)⁻¹).submatrix
        firstLegChart firstLegChart) ?_
    rw [Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (hM ω))]
    exact one_kronecker_one_submatrix_eq_one firstLegChart
  rw [firstLatticeSubst_eq_pairMap, det_pairMap]
  refine mul_ne_zero ?_ ?_ <;>
  · rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_permute, Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero (by simp) (Finset.prod_ne_zero_iff.2 fun i _ ↦ hd i))
      (hK _).ne_zero

end FirstLatticeSubstDet


section FiniteActivityLattice

open Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm OddCover CubicalCochain ZMod

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **`hG` of `finiteActivity_finsetCongr` for the three first families at the chamber data**
(eq:rgnl-G1–G3 on the lattice line of eq:rgnl-lattice-symmetry, QED3.tex 31a47c5
l.12249–12260; reduction, NOT the source statement: the spin intertwiner `(S, S')` of `r`, the
photon covariance and the lattice clauses of `E`, `y` are premises; Divergences NLM1-8.1-M′
(L-e)): for the relabelling `ψ = weakeningParamPerm L r a'` of the weakening parameters
(`blockSymm L r a' = blockSymm 1 r t`, `ht`), `G_j'(φ X, σ) = a_g G_j(X, σ ∘ ψ)` for `j = 0, 1, 2`
(`weakenedFirstFamily_{zero,one,two}_finsetCongr_blockSymm_add_seam`). -/
theorem weakenedFirstFamily_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3)) (a' t : Fin 3 → ℤ)
    (ht : blockSymm L r a' = blockSymm 1 r t) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hM₁ : (c • (V' * S' * V))ᵀ * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (Zf Zf' : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (X : Finset (Fin 3 → ZMod (L * K')))
    (σ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')) → ℂ)
    (j : Fin 3) :
    let g : AffineSignedPerm (Fin 3) := blockSymm (L ^ k * L ^ (i + 1)) r t
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ :=
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    let φ : Equiv.Perm (Fin 3 → ZMod (L * K')) := MulAction.toPerm (blockSymm 1 r t)
    let aG := firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)]
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    (∀ σ', Zf' σ' = connectionAct g
      (Zf fun j ↦ σ' (Sum.map (blockSymm 1 r t • ·) (blockSymm 1 r a' • ·) j))) →
    IsLatticeCovariant φ.finsetCongr (connectionPairAct g) aG Set.univ
      (fun X p ↦ E X (p.1 + Aχ, p.2)) →
    (∀ X, y (φ.finsetCongr X) = ExteriorAlgebra.map aG (y X)) →
    weakenedFirstFamily (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' Zf'
        (connectionAct g 𝒜 + Aχ) (connectionAct g 𝒞) E y j (φ.finsetCongr X) σ =
      ExteriorAlgebra.map aG (weakenedFirstFamily (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V' Zf
        (𝒜 + Aχ) 𝒞 E y j X (σ ∘ Polymer.weakeningParamPerm (n := L * K') (K := K') L r a')) := by
  intro g gB εu ρu φ aG Aχ hZ hE hy
  let ψ := Polymer.weakeningParamPerm (n := L * K') (K := K') L r a'
  have hψl : ∀ j, ψ (Sum.inl j) =
      Sum.inl (Sum.map (blockSymm 1 r t • ·) (blockSymm 1 r a' • ·) j) := by
    rintro (j | j) <;> simp only [ψ, Polymer.weakeningParamPerm, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, MulAction.toPerm_apply, ht]
  have hψr : ∀ j, ψ (Sum.inr j) = Sum.inr (MulAction.toPerm (blockSymm 1 r t) j) := fun j ↦ by
    simp only [ψ, Polymer.weakeningParamPerm, Equiv.sumCongr_apply, Sum.map_inr, ht]
  have hZ' : ∀ σ : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')) → ℂ,
      Zf' (fun j ↦ σ (Sum.inl j)) = connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t)
        (Zf (fun j ↦ σ (ψ (Sum.inl j)))) := fun σ ↦ by
    rw [hZ]
    simp only [hψl]
    rfl
  fin_cases j
  · exact weakenedFirstFamily_zero_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α V V'
      r t hS hM₁ hB hχ (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ψ hZ' 𝒜 𝒞 E E y y
      X σ
  · exact weakenedFirstFamily_one_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α hV c
      r t hS hB hχ ψ hZ' hψr 𝒜 𝒞 X (fun A C ↦ hE X (A, C) (Set.mem_univ _)) y y σ
  · exact weakenedFirstFamily_two_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α hV c
      r t hS hB hχ ψ hZ' hψr 𝒜 𝒞 E E X (hy X) σ

/-- **`hshift` of `finiteActivity_finsetCongr` at the chamber data** (the shift
`ψ^# ↦ ψ^# + W_k^#(s'', B)Ψ`, QED3.tex 31a47c5 l.11388–11393, on the lattice line of
eq:rgnl-lattice-symmetry; reduction, NOT the source statement: the spin intertwiner `(S, S')` of `r`
is a premise; Divergences NLM1-8.1-M′ (L-e)): `(h × a_g)` carries the shift at
`(𝒜 + A_χ) + 𝒞` and parameters `u ∘ φ` to the shift at `(g 𝒜 + A_χ) + g 𝒞` and `u`
(`pairMap_siteSpinMatrix_comp_pairMap_weakenedFluctuationField_blockSymm_add_seam`,
`map_prodMap_fluctuationShift`). -/
theorem fluctuationShift_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s)]
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (c' : ℝ) (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (u : (Fin 3 → ZMod (L * K')) → ℂ)
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))) :
    let g : AffineSignedPerm (Fin 3) := blockSymm (L ^ k * L ^ (i + 1)) r t
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ :=
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    let φ : Equiv.Perm (Fin 3 → ZMod (L * K')) := MulAction.toPerm (blockSymm 1 r t)
    let aG := firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)]
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    let Pf := pairMap (siteSpinMatrix ρu εu S') (siteSpinMatrix ρu εu (c • (V' * S' * V)))
    fluctuationShift (pairMap
        (weakenedFluctuationField (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c'
          (connectionAct g 𝒜 + Aχ + connectionAct g 𝒞) u)
        (barWeakenedFluctuationField (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V'
          (connectionAct g 𝒜 + Aχ + connectionAct g 𝒞) u))
      (ExteriorAlgebra.map (Pf.prodMap aG) x) =
    ExteriorAlgebra.map (Pf.prodMap aG) (fluctuationShift (pairMap
        (weakenedFluctuationField (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c'
          (𝒜 + Aχ + 𝒞) (u ∘ φ))
        (barWeakenedFluctuationField (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) V V'
          (𝒜 + Aχ + 𝒞) (u ∘ φ))) x) := by
  intro g gB εu ρu φ aG Aχ Pf
  have hW := pairMap_siteSpinMatrix_comp_pairMap_weakenedFluctuationField_blockSymm_add_seam γ w
    ρ hL hK' m q Γ a b' α r t hS hB hχ hV c c' (u ∘ φ) (𝒜 + 𝒞)
  dsimp only at hW
  have hc : (u ∘ φ) ∘ (MulAction.toPerm (blockSymm 1 r t)).symm = u :=
    funext fun z ↦ congrArg u (φ.apply_symm_apply z)
  rw [hc] at hW
  have e1 : connectionAct g 𝒜 + Aχ + connectionAct g 𝒞 =
      connectionAct (blockSymm (L ^ k * L ^ (i + 1)) r t) (𝒜 + 𝒞) + Aχ := by
    rw [map_add]
    abel
  have e2 : 𝒜 + Aχ + 𝒞 = 𝒜 + 𝒞 + Aχ := by abel
  rw [e1, e2]
  exact (map_prodMap_fluctuationShift hW x).symm

/-- **`hI` of `finiteActivity_finsetCongr` at the chamber data** (the local terms
`I(X) = 𝓔(X) - [|X| = 1] m' ⟨ψ̄, ψ⟩_X`, QED3.tex 31a47c5 l.12414–12421; reduction, NOT the source
statement: the lattice clause of `E` at the seam-shifted pairs is a premise): for `E` covariant
on all pairs and `(c V' S' V)ᵀ S' = 1`, the local terms move with the polymers
(`IsLatticeCovariant.localInteraction`, `firstLatticeSubst_ordinaryGen`). -/
theorem localInteraction_finsetCongr_blockSymm_add_seam {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    (hL : Odd L) {V V' : Matrix s s ℂ} (c : ℂ) (r : SignedPerm (Fin 3)) (t : Fin 3 → ℤ)
    {S' : Matrix s s ℂ} (hM₁ : (c • (V' * S' * V))ᵀ * S' = 1)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (X : Finset (Fin 3 → ZMod (L * K'))) :
    let g : AffineSignedPerm (Fin 3) := blockSymm (L ^ k * L ^ (i + 1)) r t
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ :=
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    let φ : Equiv.Perm (Fin 3 → ZMod (L * K')) := MulAction.toPerm (blockSymm 1 r t)
    let aG := firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)]
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    IsLatticeCovariant φ.finsetCongr (connectionPairAct g) aG Set.univ
      (fun X p ↦ E X (p.1 + Aχ, p.2)) →
    localInteraction (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
          cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
        (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) ν' m'
        (fun X ↦ E X (connectionAct g 𝒜 + Aχ, connectionAct g 𝒞)) (φ.finsetCongr X) =
      ExteriorAlgebra.map aG
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
            cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
          (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) ν' m'
          (fun X ↦ E X (𝒜 + Aχ, 𝒞)) X) := by
  intro g gB εu ρu φ aG Aχ hE
  have hcube : ∀ v : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))),
      cubeIndex (L ^ k * L ^ (i + 1)) (L * K') (chamberSiteAct g v).1 =
        φ (cubeIndex (L ^ k * L ^ (i + 1)) (L * K') v.1) := fun v ↦
    cubeIndex_blockSymm_smul (hL.pow.mul hL.pow) (by ring) r t v.1
  have hM : (![S', c • (V' * S' * V)] 1)ᵀ * ![S', c • (V' * S' * V)] 0 = 1 := by
    simpa only [Matrix.cons_val_one, Matrix.cons_val_zero, Matrix.head_cons] using hM₁
  let _ : LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s) :=
    LinearOrder.lift' (Sum.inr : ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K')))
        (L ^ k * L ^ (i + 1)) s →
      FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) Sum.inr_injective
  exact hE.localInteraction (ρ := chamberSiteAct g)
    (cube := fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
      cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1) hcube
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 0 v β)
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 1 v β)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ _) hM ν' m' X (𝒜, 𝒞) (Set.mem_univ _)

/-- **`hsub` of `finiteActivity_finsetCongr` at the chamber data in the cube parametrization**
(`map_prodMap_reconstructionSubstitutionMap_blockSymm_add_seam` at `a'' = L t'' + c_L - r c_L`,
`blockSymm (L^k) r a'' = blockSymm (L^k M) r t = g` and
`blockSymm 1 r a'' = blockSymm L r t'' = g_B`,
`blockSymm_pow_mul_pow_succ_eq`, `blockSymm_pow_succ_eq_pow`, `blockSymm_one_fineTranslation`;
the reconstruction cubes move by `φ = blockSymm 1 r t`, `cubeIndex_blockSymm_smul`). -/
theorem map_prodMap_reconstructionSubstitutionMap_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    (hL : Odd L) {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3))
    (t : Fin 3 → ℤ) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (bT μT hT : ℝ)
    (P : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2 → ℂ))
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (Y : Finset (Fin 3 → ZMod (L * K')))
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))) :
    let g : AffineSignedPerm (Fin 3) := blockSymm (L ^ k * L ^ (i + 1)) r t
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ :=
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    let φ : Equiv.Perm (Fin 3 → ZMod (L * K')) := MulAction.toPerm (blockSymm 1 r t)
    let aG := firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)]
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap
        (sc := L ^ k * L ^ (i + 1)) (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) γ w ρ V V'
        {x | cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x ∈ φ.finsetCongr Y} bT μT hT q
        (fun c ↦ (connectionAct g 𝒜 + Aχ + connectionAct g 𝒞)
          (LatticeLink.equivCubicalCell.symm c))))
      (ExteriorAlgebra.map (P.prodMap aG) x) =
    ExteriorAlgebra.map (P.prodMap aG) (ExteriorAlgebra.map (LinearMap.prodMap LinearMap.id
      (reconstructionSubstitutionMap (sc := L ^ k * L ^ (i + 1))
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) γ w ρ V V'
        {x | cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x ∈ Y} bT μT hT q
        (fun c ↦ (𝒜 + Aχ + 𝒞) (LatticeLink.equivCubicalCell.symm c)))) x) := by
  intro g gB εu ρu φ aG Aχ
  have hg : blockSymm (L ^ k) r ((L : ℤ) • (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) +
      (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) =
      blockSymm (L ^ k * L ^ (i + 1)) r t :=
    ((blockSymm_pow_mul_pow_succ_eq hL k i r t).trans (blockSymm_pow_succ_eq_pow hL k r _)).symm
  have hgB : blockSymm 1 r ((L : ℤ) • (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) +
      (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) =
      blockSymm L r (((L ^ i : ℕ) : ℤ) • t + (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) -
        r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))) :=
    blockSymm_one_fineTranslation L r _
  have hcube : ∀ x : Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K'))),
      cubeIndex (L ^ k * L ^ (i + 1)) (L * K') (blockSymm (L ^ k * L ^ (i + 1)) r t • x) =
        φ (cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x) := fun x ↦
    cubeIndex_blockSymm_smul (hL.pow.mul hL.pow) (by ring) r t x
  have key := map_prodMap_reconstructionSubstitutionMap_blockSymm_add_seam (γ := γ) (w := w)
    (ρ := ρ) (K := L * K') (sc := L ^ k * L ^ (i + 1)) hL hV bT μT hT q r _ hχ hS hB c φ
    (fun x ↦ by rw [hg]; exact hcube x) P 𝒜 𝒞 Y x
  rw [hg, hgB] at key
  exact key

/-- **The localized fluctuation activity under the lattice symmetries at the chamber data**
(the conclusion of `finiteActivity_finsetCongr` for NLM1's `F`, eq:rgnl-finite-activity, on the
lattice line of eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12249–12260, l.12314–12318;
reduction, NOT the source statement: the spin intertwiner `(S, S')` of `r`, the photon covariance
`hZ`, and the lattice clauses of `E` and `y` at the seam-shifted pairs are premises; Divergences
NLM1-8.1-M′ (L-e)): at FBM1's source frame, for odd `L`, `M = L^{i+1}`, `K' ≥ 13`, the cube
symmetry `g = blockSymm (L^k M) r t` moving the polymers by `φ = blockSymm 1 r t`
(`= blockSymm L r a'`, `ht`: a translation of the parameter cubes `π_{LM}`), the antiperiodic
character, `V V' = 1` and `(c V' S' V)ᵀ S' = 1`,
`F(φ Y; g 𝒜 + A_χ, g 𝒞; Z') = (h × a_g) F(Y; 𝒜 + A_χ, 𝒞; Z)` for photon fields with
`Z'(σ') = g Z(σ' ∘ (g_H, g_R))`, a covariant `E` (on all pairs) and `y`, and an invariant polymer
family `𝒳`; `h = pairMap (siteSpinMatrix g_B ε_{g_B} S') (siteSpinMatrix g_B ε_{g_B} (c V' S' V))`
on the fluctuation generators and `a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c V' S' V]`.
The relabelling of the weakening parameters is `weakeningParamPerm L r a'`
(`filter_weakeningCells_subset_finsetCongr`, `union_biUnion_weakeningCells_finsetCongr`); the other
premises of `finiteActivity_finsetCongr` are
`map_prodMap_reconstructionSubstitutionMap_finsetCongr_blockSymm_add_seam` (`hsub`),
`weakenedFirstFamily_finsetCongr_blockSymm_add_seam` (`hG`),
`fluctuationShift_finsetCongr_blockSymm_add_seam` (`hshift`) and
`localInteraction_finsetCongr_blockSymm_add_seam` (`hI`). -/
theorem chamberFiniteActivity_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s)]
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3)) (a' t : Fin 3 → ℤ)
    (ht : blockSymm L r a' = blockSymm 1 r t) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hM₁ : (c • (V' * S' * V))ᵀ * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (c' bT μT hT ν' : ℝ) (m' : ℂ)
    (Zf Zf' : ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (Y : Finset (Fin 3 → ZMod (L * K'))) :
    let g : AffineSignedPerm (Fin 3) := blockSymm (L ^ k * L ^ (i + 1)) r t
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ :=
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    let φ : Equiv.Perm (Fin 3 → ZMod (L * K')) := MulAction.toPerm (blockSymm 1 r t)
    let aG := firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)]
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    let Pf := pairMap (siteSpinMatrix ρu εu S') (siteSpinMatrix ρu εu (c • (V' * S' * V)))
    (∀ σ', Zf' σ' = connectionAct g
      (Zf fun j ↦ σ' (Sum.map (blockSymm 1 r t • ·) (blockSymm 1 r a' • ·) j))) →
    IsLatticeCovariant φ.finsetCongr (connectionPairAct g) aG Set.univ
      (fun X p ↦ E X (p.1 + Aχ, p.2)) →
    (∀ X, y (φ.finsetCongr X) = ExteriorAlgebra.map aG (y X)) →
    (∀ X, φ.finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳) →
    chamberFiniteActivity (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' E y 𝒳 Zf'
        (connectionAct g 𝒜 + Aχ, connectionAct g 𝒞) (φ.finsetCongr Y) =
      ExteriorAlgebra.map (Pf.prodMap aG) (chamberFiniteActivity (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V'
        bT μT hT ν' m' E y 𝒳 Zf (𝒜 + Aχ, 𝒞) Y) := by
  intro g gB εu ρu φ aG Aχ Pf hZ hE hy h𝒳
  have hinr : (Pf.prodMap aG) ∘ₗ LinearMap.inr ℂ
      ((((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2) → ℂ) _ =
      LinearMap.inr ℂ _ _ ∘ₗ aG := LinearMap.ext fun x ↦ Prod.ext (by exact map_zero Pf) rfl
  unfold chamberFiniteActivity
  refine Eq.trans ?_ (AlgHom.toLinearMap_apply _ _)
  refine finiteActivity_finsetCongr φ (Polymer.weakeningParamPerm (n := L * K') (K := K') L r a')
    φ h𝒳 (fun X ↦ ?_) (fun X P ↦ ?_) h𝒳 (fun X ↦ ?_) (fun X P ↦ ?_)
    (ExteriorAlgebra.map (Pf.prodMap aG)).toLinearMap (fun Y x ↦ ?_) (fun j X σ ↦ ?_)
    (fun u x ↦ ?_) (fun X ↦ ?_) Y
  · have h := Polymer.filter_weakeningCells_subset_finsetCongr (n := L * K') (K := K') rfl r a' X
    rw [ht] at h
    exact h
  · have h := Polymer.union_biUnion_weakeningCells_finsetCongr (n := L * K') (K := K') rfl r a'
      X P
    rw [ht] at h
    exact h
  · rfl
  · simp only [Equiv.finsetCongr_apply, Finset.map_union]
  · simp only [AlgHom.toLinearMap_apply]
    have key := map_prodMap_reconstructionSubstitutionMap_finsetCongr_blockSymm_add_seam γ w ρ hL hV
      c r t hS hB q hχ bT μT hT Pf 𝒜 𝒞 Y x
    exact key
  · simp only [AlgHom.toLinearMap_apply]
    rw [ExteriorAlgebra.map_map_eq_of_comp_eq hinr]
    have key := weakenedFirstFamily_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α hV c r
      a' t ht hS hM₁ hB hχ Zf Zf' E y 𝒜 𝒞 X σ j hZ hE hy
    rw [key]
  · simp only [AlgHom.toLinearMap_apply]
    have key := fluctuationShift_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α hV c r t
      hS hB hχ c' 𝒜 𝒞 u x
    exact key
  · simp only [AlgHom.toLinearMap_apply]
    rw [ExteriorAlgebra.map_map_eq_of_comp_eq hinr]
    have key := localInteraction_finsetCongr_blockSymm_add_seam hL c r t hM₁ αχ ν' m' E 𝒜 𝒞 X hE
    rw [key]

/-- **The local terms of `E_k^#` at a box map** (the premise `hF` of
`isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap` at the chamber data; reduction,
NOT the source statement, as `chamberFiniteActivity_finsetCongr_blockSymm_add_seam`): for photon
fields `Z_b(z)` of box points `z` and a map `σ_b` of the box with
`Z_b(σ_b z; σ') = g Z_b(z; σ' ∘ (g_H, g_R))`, the localized fluctuation activity at the moved pair
`(g (ζ.1 - A_χ) + A_χ, g ζ.2)`, the moved polymer and the box point `σ_b Φ` is
`(h × a_g)` of the one at `ζ`, `Y` and `Φ`. -/
theorem chamberFiniteActivity_boxMap_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s)]
    (hL : Odd L) (hK' : 13 ≤ K') (m q : ℝ) (Γ : Matrix s s ℂ) (a b' α : ℝ)
    {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ) (r : SignedPerm (Fin 3)) (a' t : Fin 3 → ℤ)
    (ht : blockSymm L r a' = blockSymm 1 r t) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hM₁ : (c • (V' * S' * V))ᵀ * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (c' bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {Bx : Type*}
    (Zb : Bx → ((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) (σb : Bx → Bx)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod (L * K'))) (Φ : Bx)
    (g gB : AffineSignedPerm (Fin 3)) (hg : g = blockSymm (L ^ k * L ^ (i + 1)) r t)
    (hgB : gB = blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ))))
    (φ : Equiv.Perm (Fin 3 → ZMod (L * K'))) (hφ : φ = MulAction.toPerm (blockSymm 1 r t))
    (aG : (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (haG : aG = firstLatticeSubst (sc := L ^ k * L ^ (i + 1))
      (MulAction.toPerm gB : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))
      (latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB) g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)])
    (Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (hAχ : Aχ = fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (Pf : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2 → ℂ))
    (hPf : Pf = pairMap
      (siteSpinMatrix (MulAction.toPerm gB : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))
        (latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB) S')
      (siteSpinMatrix (MulAction.toPerm gB : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))
        (latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB) (c • (V' * S' * V))))
    (hZb : ∀ z σ', Zb (σb z) σ' = connectionAct g
      (Zb z fun j ↦ σ' (Sum.map (blockSymm 1 r t • ·) (blockSymm 1 r a' • ·) j)))
    (hE : IsLatticeCovariant φ.finsetCongr (connectionPairAct g) aG Set.univ
      (fun X p ↦ E X (p.1 + Aχ, p.2)))
    (hy : ∀ X, y (φ.finsetCongr X) = ExteriorAlgebra.map aG (y X))
    (h𝒳 : ∀ X, φ.finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳) :
    chamberFiniteActivity (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' E y 𝒳 (Zb (σb Φ))
        (connectionAct g (ζ.1 - Aχ) + Aχ, connectionAct g ζ.2) (φ.finsetCongr Y) =
      ExteriorAlgebra.map (Pf.prodMap aG) (chamberFiniteActivity (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V'
        bT μT hT ν' m' E y 𝒳 (Zb Φ) ζ Y) := by
  subst hg hgB hφ haG hAχ hPf
  have hA := chamberFiniteActivity_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ a b' α hV c
    r a' t ht hS hM₁ hB hχ c' bT μT hT ν' m' (Zb Φ) (Zb (σb Φ)) E y 𝒳
    (ζ.1 - fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    ζ.2 Y (hZb Φ) hE hy h𝒳
  rw [sub_add_cancel] at hA
  exact hA

/-- **NLM1's `E_k^#` under the lattice symmetries at the chamber data** (reduction of
eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12249–12260, for `E_k^#`
(`chamberFluctuationLogarithm`) at FBM1's source frame, NOT the source statement: the spin
intertwiner `(S, S')` of `r` and the lattice clauses of `E`, `y` at the seam-shifted pairs are
premises, discharged at the chamber activities by
`isLatticeCovariant_chamberActivityLogarithm`; Divergences NLM1-8.1-M′ (L-e)): for odd `L` and
`K'`, `M = L^{i+1}`, `K' ≥ 13`, a coordinate sign change `r` (`r.right = 1`), the cube
symmetry `g = blockSymm (L^k M) r t` moving the polymers by `φ = blockSymm 1 r t = blockSymm L r a'`
and the photon parameters by `(blockSymm 1 r t, blockSymm 1 r a')` (`ht'`), MBM1's reflection
eigenbasis `b`, the antiperiodic character, `V V' = 1`, `(c V' S' V)ᵀ S' = 1` and polymer families
`𝒳`, `𝒴`, `Λ` invariant under `φ`,
`E_k^#(φ X; g 𝒜 + A_χ, g 𝒞) = a_g E_k^#(X; 𝒜 + A_χ, 𝒞)`,
`a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S', c V' S' V]`. The local terms are carried to each
other by `h × a_g` at the box map `σ_g = boxSignedPerm` of the signed basis permutation
(`chamberFiniteActivity_finsetCongr_blockSymm_add_seam` at the photon fields
`Z(σ'; z)`, `Z(σ'; σ_g z)`, `exists_weakenedBasisFluctuation_boxSignedPerm_eq_connectionAct`);
`h` has determinant one and fixes the unit Gaussian form (`siteSpinMatrix_mul_transpose`), `σ_g`
preserves the box law (`measurePreserving_boxSignedPerm`), `a_g` is invertible
(`det_firstLatticeSubst_ne_zero`), and the connected logarithm is lattice covariant
(`isLatticeCovariant_fluctuationActivity_liftContinuous`). -/
theorem chamberFluctuationLogarithm_finsetCongr_blockSymm_add_seam
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s)]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (m q : ℝ)
    (Γ : Matrix s s ℂ) (a b' α : ℝ) {V V' : Matrix s s ℂ} (hV : V * V' = 1) (c : ℂ)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a' t : Fin 3 → ℤ)
    (ht : blockSymm L r a' = blockSymm 1 r t)
    (ht' : blockSymm (L ^ (i + 1)) r t = blockSymm (L ^ (i + 1) * L) r a')
    {S S' : Matrix s s ℂ} (hS : S * S' = 1) (hM₁ : (c • (V' * S' * V))ᵀ * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (c' bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
          (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) s
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (𝒜 𝒞 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)
    (X : Finset (Fin 3 → ZMod (L * K'))) :
    let g : AffineSignedPerm (Fin 3) := blockSymm (L ^ k * L ^ (i + 1)) r t
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ :=
      latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB
    let ρu : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) := MulAction.toPerm gB
    let φ : Equiv.Perm (Fin 3 → ZMod (L * K')) := MulAction.toPerm (blockSymm 1 r t)
    let aG := firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu g
      (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g) ![S', c • (V' * S' * V)]
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    IsLatticeCovariant φ.finsetCongr (connectionPairAct g) aG Set.univ
      (fun X p ↦ E X (p.1 + Aχ, p.2)) →
    (∀ X, y (φ.finsetCongr X) = ExteriorAlgebra.map aG (y X)) →
    (∀ X, φ.finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳) → (∀ X, φ.finsetCongr X ∈ 𝒴 ↔ X ∈ 𝒴) →
    (∀ X, φ.finsetCongr X ∈ Λ ↔ X ∈ Λ) →
    chamberFluctuationLogarithm (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' E y 𝒳 b p₀
        wW wl 𝒴 Λ (φ.finsetCongr X) (connectionAct g 𝒜 + Aχ, connectionAct g 𝒞) =
      ExteriorAlgebra.map aG (chamberFluctuationLogarithm (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V'
        bT μT hT ν' m' E y 𝒳 b p₀ wW wl 𝒴 Λ X (𝒜 + Aχ, 𝒞)) := by
  intro g gB εu ρu φ aG Aχ hE hy h𝒳 h𝒴 hΛ
  obtain ⟨tb, htb⟩ := exists_weakenedBasisFluctuation_boxSignedPerm_eq_connectionAct
    (n := L ^ k) (L := L) (N := L ^ (i + 1) * K') (M := L ^ (i + 1)) (K := L * K')
    (M' := L ^ (i + 1)) (K' := K') (by ring) rfl hL.pow hL hL.pow (hL.mul hK'o) hL.pow hK'o
    hr t a' ht' k hb
  let π := sliceBasisSignedPerm (L ^ (i + 1) * K') hL hr (((L ^ (i + 1) : ℕ) : ℤ) • a' +
    (fun _ ↦ ((L ^ (i + 1) / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((L ^ (i + 1) / 2 : ℕ) : ℤ)) tb
  let σb := ProbabilityTheory.boxSignedPerm π.right (fun Υ' ↦ π.left (π.right Υ')) p₀
  have hσb := ProbabilityTheory.measurePreserving_boxSignedPerm (Fact.out : 0 < p₀) π.right
    (fun Υ' ↦ π.left (π.right Υ'))
  have hεne : ∀ (N : ℕ) (g' : AffineSignedPerm (Fin 3)) (x : Fin 3 → ZMod N),
      latticeSymmetrySign N g' x ≠ 0 := fun N g' x h ↦ by
    have h1 := latticeSymmetrySign_mul_self N g' x
    rw [h, zero_mul] at h1
    exact zero_ne_one h1
  have hS'd : S'.det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det hS
    rw [Matrix.det_mul, h, mul_zero, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hM₁d : (c • (V' * S' * V)).det ≠ 0 := fun h ↦ by
    have h1 := congrArg Matrix.det hM₁
    rw [Matrix.det_mul, Matrix.det_transpose, h, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hdetA : LinearMap.det aG ≠ 0 :=
    det_firstLatticeSubst_ne_zero ρu (hεne _ gB) g (hεne _ g) fun ω ↦ by
      fin_cases ω
      · exact hS'd
      · exact hM₁d
  let φg : SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K')) ≃g
      SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K')) :=
    ⟨φ, fun {x y} ↦ cubeWallGraph_adj_smul (blockSymm 1 r t) x y⟩
  let τ : 𝒴 ≃ 𝒴 := Equiv.subtypeEquiv φ.finsetCongr fun X ↦ (h𝒴 X).symm
  have key := isLatticeCovariant_fluctuationActivity_liftContinuous_pairMap wl wW
    (fun _ : (Fin 3 → ZMod (L ^ (i + 1) * K')) × κb ⊕ NoncentralFace (Fin 3) L (L ^ (i + 1) * K') ↦
      ProbabilityTheory.boxGaussian p₀) (siteSpinMatrix ρu εu S')
    (siteSpinMatrix ρu εu (c • (V' * S' * V)))
    (by
      convert siteSpinMatrix_mul_transpose ρu
        (fun v ↦ latticeSymmetrySign_mul_self (L * (L ^ (i + 1) * K')) gB v) hM₁)
    aG hdetA σb hσb φg τ Subtype.val
    (fun _ ↦ rfl) (fun ζ ↦ (connectionAct g (ζ.1 - Aχ) + Aχ, connectionAct g ζ.2)) Set.univ
    (fun ζ Y z ↦ chamberFiniteActivity (sc := L ^ k * L ^ (i + 1)) γ w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m Γ
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q a b' α (L ^ k) c' V V' bT μT hT ν' m' E y 𝒳
      (weakenedBasisFluctuation (L ^ k) L (L ^ (i + 1)) (L * K') (L ^ (i + 1)) K' k b
        fun c ↦ (z c : ℝ)) ζ Y)
    (fun ζ _ Y Φ ↦ chamberFiniteActivity_boxMap_finsetCongr_blockSymm_add_seam γ w ρ hL hK' m q Γ
      a b' α hV c r a' t ht hS hM₁ hB hχ c' bT μT hT ν' m' E y 𝒳
      (fun z ↦ weakenedBasisFluctuation (L ^ k) L (L ^ (i + 1)) (L * K') (L ^ (i + 1)) K' k b
        fun c ↦ (z c : ℝ)) σb ζ Y Φ g gB rfl rfl φ rfl aG rfl Aχ rfl
      (pairMap (siteSpinMatrix ρu εu S') (siteSpinMatrix ρu εu (c • (V' * S' * V)))) rfl
      (fun z σ' ↦ htb p₀ z σ') hE hy h𝒳) Λ hΛ X (𝒜 + Aχ, 𝒞)
    (Set.mem_univ _)
  beta_reduce at key
  rw [add_sub_cancel_right] at key
  exact key

end FiniteActivityLattice

section ChamberActivityLattice

open Matrix LatticeGauge LatticeGauge.Abelian AffineSignedPerm OddCover CubicalCochain ZMod Polymer

/-- **The spin matrices under a spin intertwiner of a sign change** (home:
`ChamberDirac/Reflection`, after `bondDirection_mul`): if `S γ_μ S' = r_μ γ_μ` for every `μ` and
`r` changes signs only (`r.right = 1`), then `S γ_v S' = γ_{r v}`. -/
theorem mul_spinMatrix_mul_of_conj_eq {n : ℕ} {s : Type*} [Fintype s]
    {γ : Fin (n + 1) → Matrix s s ℂ} {S S' : Matrix s s ℂ} {r : SignedPerm (Fin (n + 1))}
    (hr : r.right = 1) (hSr : ∀ μ, S * γ μ * S' = ((r.left μ : ℤ) : ℂ) • γ μ)
    (v : Fin (n + 1) → ℝ) :
    S * spinMatrix γ v * S' = spinMatrix γ (r • v) := by
  simp only [spinMatrix, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [hSr, smul_smul, SignedPerm.smul_apply, hr, inv_one, Equiv.Perm.one_apply, Units.smul_def,
    zsmul_eq_mul]
  push_cast
  ring_nf

/-- **The hopping matrices under a spin intertwiner of a sign change** (the premise `hB` of the
lattice lemmas from RN1's spin data, `S γ_μ S⁻¹ = r_μ γ_μ`, `r.right = 1`):
`w(r r', i) = S w(r', i) S'` for `S S' = 1` (`bondHopping_eq_spinMatrix`, `bondDirection_mul`,
`mul_spinMatrix_mul_of_conj_eq`). -/
theorem bondHopping_mul_eq_of_conj_eq {n : ℕ} {s : Type*} [Fintype s] [DecidableEq s]
    {γ : Fin (n + 1) → Matrix s s ℂ} {S S' : Matrix s s ℂ} {r : SignedPerm (Fin (n + 1))}
    (hr : r.right = 1) (hSr : ∀ μ, S * γ μ * S' = ((r.left μ : ℤ) : ℂ) • γ μ) (hS : S * S' = 1)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (r' : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S' := by
  rw [bondHopping_eq_spinMatrix, bondHopping_eq_spinMatrix, bondDirection_mul,
    ← mul_spinMatrix_mul_of_conj_eq hr hSr, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hS]

/-- **`E_k^#` at the chamber activities under the step symmetries, on the first-localization
generators** (reduction of the lattice line of [NL1, prop:rgnl-symmetries],
eq:rgnl-lattice-symmetry, QED3.tex 31a47c5 l.12249–12260, at NLM1's data with the source's
`M = L^{i+1}` and frame, to the lattice clause of the incoming remainder; the step before the
restriction to the activity legs): for a family `𝓔` on any connection domain whose normalized
remainder `𝓔^r` (of the extension of `𝓔` by zero to all pairs and to the first-localization
generators) is covariant on all pairs (`hR`, at every action on the unit legs), `S` in RN1's spin
group with sign action `r` (`r.right = 1`), the step symmetry `g = blockSymm (L L^k M) r a'`
(RN1's `(S, L a')`, polymers moved by `blockSymm L r a'`), the antiperiodic character and polymer
families invariant under the step symmetry, the connected logarithm at the remainder
`E = 𝓔^r(· - A_χ)` and the mass term at the incoming mass `m_k + m(𝓔)` satisfies
`E_k^#(g X; g 𝒜 + A_χ, g 𝒞) = a_g E_k^#(X; 𝒜 + A_χ, 𝒞)`,
`a_g = firstLatticeSubst g_B ε_{g_B} g ε_g ![S⁻¹, Sᵀ]`
(`chamberFluctuationLogarithm_finsetCongr_blockSymm_add_seam` at `V = 𝖢 = i γ₂`, `V' = -𝖢`,
`S' = S⁻¹`, `c (V' S⁻¹ V) = Sᵀ` (`exists_smul_chargeConj_mul_inv_mul_eq_transpose`), the
intertwiner `hB` from `hSr` (`bondHopping_mul_eq_of_conj_eq`), the mass term covariant at every
mass, `firstLatticeSubst_localInteraction_zero`). The two inputs of `𝓔` are the remainder clause
`hR` and the mass extraction `m(𝓔)` (a scalar; no clause of it is used). Instances:
`𝓔 ∈ K_k^{x,ℂ}` (`hR` = `isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace`;
`isLatticeCovariant_chamberActivityLogarithm`) and the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)` of
`E ∈ K_k^ℂ` (`isLatticeCovariant_univ_remainderFamily_fst_of_mem_chamberSingleActivitySpace`;
`isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst`). Every level `k ≥ 0`; MBM1's
reflection eigenbasis `bE` (the source's basis). -/
theorem chamberFluctuationLogarithm_remainderFamily_finsetCongr_blockSymm_add_seam
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ))}
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (hR : ∀ (ρu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ≃
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))) (εu : (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) → ℂ),
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm L r a')).finsetCongr
        (connectionPairAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        (firstLatticeSubst (sc := L ^ k * L ^ (i + 1)) ρu εu
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
          (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K')))
            (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
        (remainderFamily (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
            cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
          (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign (L ^ k * L ^ (i + 1)) (L * K')) 0
          (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))))) (extendFamily _ 𝓔 X ζ))))
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      Λp ↔ X ∈ Λp)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ))
    (X : Finset (Fin 3 → ZMod (L * K'))) :
    let t : Fin 3 → ℤ := (L : ℤ) • a' + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))
    let gB : AffineSignedPerm (Fin 3) := blockSymm L r (((L ^ i : ℕ) : ℤ) • t +
      (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L ^ i / 2 : ℕ) : ℤ)))
    let g : AffineSignedPerm (Fin 3) := blockSymm (L * L ^ k * L ^ (i + 1)) r a'
    let Aχ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ :=
      fun l ↦ ((seam (n := fun _ ↦ L ^ k * (L * (L ^ (i + 1) * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)
    let E := fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
        cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
      (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) (smallPolymers (L * K') L) ν'
      (polymerLiftSign (L ^ k * L ^ (i + 1)) (L * K')) 0
      (fun X ζ ↦ ExteriorAlgebra.map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
        ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) →
          FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (L ^ (i + 1) * K')))))) (extendFamily _ 𝓔 X ζ)) X
      (ζ.1 - Aχ, ζ.2)
    let y := localInteraction (fun x : ChamberSite (L ^ k * (L * (L ^ (i + 1) * K'))) ↦
        cubeIndex (L ^ k * L ^ (i + 1)) (L * K') x.1)
      (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 0)
      (ordinaryGen (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) 1) ν'
      (mₖ + chamberMassExtraction L k (L ^ (i + 1)) K' ν' 𝓔) 0
    chamberFluctuationLogarithm (sc := L ^ k * L ^ (i + 1)) chamberGamma w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m chamberGammaFive
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
        ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
        (mₖ + chamberMassExtraction L k (L ^ (i + 1)) K' ν' 𝓔) E y 𝒳 bE p₀ wW wl 𝒴 Λp
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X)
        (connectionAct g ζ.1 + Aχ, connectionAct g ζ.2) =
      ExteriorAlgebra.map (firstLatticeSubst (sc := L ^ k * L ^ (i + 1))
          (MulAction.toPerm gB : Equiv.Perm (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))
          (latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB) g
          (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K'))) g)
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (chamberFluctuationLogarithm (sc := L ^ k * L ^ (i + 1)) chamberGamma w ρ
        (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K'))))
        (torusBlockIndex (L ^ k) (L * (L ^ (i + 1) * K'))) m chamberGammaFive
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (L ^ (i + 1) * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K')))) q (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹
          (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k)
          ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν'
          (mₖ + chamberMassExtraction L k (L ^ (i + 1)) K' ν' 𝓔) E y 𝒳 bE p₀ wW wl 𝒴 Λp X
          (ζ.1 + Aχ, ζ.2)) := by
  intro t gB g Aχ E y
  obtain ⟨c, -, hc⟩ := exists_smul_chargeConj_mul_inv_mul_eq_transpose hS
  have hV : (Complex.I • chamberGamma 1) * -(Complex.I • chamberGamma 1) = 1 := by
    rw [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, smul_smul, chamberGamma_mul_self,
      Complex.I_mul_I, neg_one_smul, neg_neg]
  have hS1 : (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = 1 :=
    S.mul_inv
  have hM₁ : (c • (-(Complex.I • chamberGamma 1) *
      ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      (Complex.I • chamberGamma 1)))ᵀ *
      ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) = 1 := by
    rw [hc, Matrix.transpose_transpose, hS1]
  have hB : ∀ r' i', bondHopping chamberGamma w ρ (r * r') i' =
      (S : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) * bondHopping chamberGamma w ρ r' i' *
        ((S⁻¹ : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) :
          Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) :=
    fun r' i' ↦ bondHopping_mul_eq_of_conj_eq hr hSr hS1 w ρ r' i'
  have ht : blockSymm L r a' = blockSymm 1 r t := (blockSymm_one_fineTranslation L r a').symm
  have ht' : blockSymm (L ^ (i + 1)) r t = blockSymm (L ^ (i + 1) * L) r a' := by
    rw [mul_comm (L ^ (i + 1)) L]
    exact (blockSymm_mul_eq hL.pow hL r a').symm
  have hnM : Odd (L ^ k * L ^ (i + 1)) := hL.pow.mul hL.pow
  have hgg : blockSymm (L ^ k * L ^ (i + 1)) r t = blockSymm (L * L ^ k * L ^ (i + 1)) r a' := by
    rw [show L * L ^ k * L ^ (i + 1) = L * (L ^ k * L ^ (i + 1)) by ring]
    exact (blockSymm_mul_eq hnM hL r a').symm
  have hR' := hR (MulAction.toPerm gB) (latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB)
  have hy0 := fun X ↦ firstLatticeSubst_localInteraction_zero (n := L ^ k) (M := L ^ (i + 1))
    (Nu := L ^ (i + 1) * K') (Nc := K') rfl hL hnM S r a' (MulAction.toPerm gB)
    (latticeSymmetrySign (L * (L ^ (i + 1) * K')) gB) ν'
    (mₖ + chamberMassExtraction L k (L ^ (i + 1)) K' ν' 𝓔) X
  have key := chamberFluctuationLogarithm_finsetCongr_blockSymm_add_seam chamberGamma w ρ hL hK'
    hK'o m q chamberGammaFive (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α hV c hr a' t ht ht'
    hS1 hM₁ hB hχ (L : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α)
    ν' (mₖ + chamberMassExtraction L k (L ^ (i + 1)) K' ν' 𝓔) E y 𝒳 hbE p₀ wW wl 𝒴 Λp ζ.1 ζ.2 X
    (by
      rw [hgg, ← ht, hc]
      intro X p _
      simp only [E, Aχ, add_sub_cancel_right, Prod.mk.eta]
      exact hR' X p (Set.mem_univ _))
    (by
      rw [hgg, ← ht, hc]
      exact hy0)
    (by
      rw [← ht]
      exact h𝒳)
    (by
      rw [← ht]
      exact h𝒴)
    (by
      rw [← ht]
      exact hΛ)
  rw [hgg, ← ht, hc] at key
  exact key

/-- **The lattice line of [NL1, prop:rgnl-symmetries], eq:rgnl-lattice-symmetry, for `E_k^#` at
the chamber activities at the antiperiodic character** (QED3.tex 31a47c5 l.12249–12260,
l.12314–12318; the hypothesis
`hE` of `isLatticeCovariant_chamberScaledCorrection` at `ε' = latticeSymmetrySign`,
`Ms = ![S⁻¹, Sᵀ]`, `domF = univ`, for the source's `M = L^{i+1}` and FBM1's frame `τ_f`, `τ_c`):
for `𝓔 ∈ K_k^{x,ℂ}`, `S` in RN1's spin group with sign action `r` (`r.right = 1`,
`S γ_μ S⁻¹ = r_μ γ_μ`), every translation `a'` (the step symmetry `(S, L a')` of `𝔾_k^L`:
`blockSymm (L L^k M) r a'` on the sites, `blockSymm L r a'` on the polymers), the antiperiodic
character `e^{i q αχ {ν}} = -1`, MBM1's reflection eigenbasis and polymer families `𝒳`, `𝒴`, `Λ`
invariant under the step symmetry, `E_k^#(g X; g ζ) = a_g E_k^#(X; ζ)` on all connection pairs,
`a_g = chamberLatticeSubst g ε_g ![S⁻¹, Sᵀ]` (RN1's `a_{g̃}⁻¹`, the convention of
`IsLatticeCovariant`). The source's hypotheses `L` odd (`L ≥ 5`), `ℓ/(LM) = K'` odd and `≥ 13`
(QED3.tex l.7208–7210, l.10242) enter as `hL`, `hK'o`, `hK'`. Every level `k ≥ 0`: at `k = 0`
the weakened photon family is MBM1's level-zero `H_0`
(`weakenedDiagonal_mul_lineLandauMinimizer_linkMap_blockSymm`). NOT the source statement in one
respect (Divergences NLM1-8.1-M′ (ad)): the polymer families `𝒳`, `𝒴`, `Λ` are binders of
`E_k^#` with their invariance under the step symmetry as premises (`h𝒳`, `h𝒴`, `hΛ`; true for
the wall-connected and the small polymers, `connected_induce_finsetCongr_toPerm`,
`finsetCongr_toPerm_mem_smallPolymers_iff`; discharged at the source's families in
`isLatticeCovariant_chamberActivityLogarithm_connected`). -/
theorem isLatticeCovariant_chamberActivityLogarithm
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε αd κd R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ αd
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e ε αd κd
      R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      Λp ↔ X ∈ Λp) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K')))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (chamberActivityLogarithm w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp mₖ 𝓔) := by
  intro X ζ _
  have hnM : Odd (L ^ k * L ^ (i + 1)) := hL.pow.mul hL.pow
  have hLN : 2 * (L + 2) ≤ L * K' := by
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    calc 2 * (L + 2) ≤ L * 13 := by omega
      _ ≤ L * K' := Nat.mul_le_mul_left L hK'
  have key := chamberFluctuationLogarithm_remainderFamily_finsetCongr_blockSymm_add_seam w ρ hL hK'
    hK'o α m q hχ ν' mₖ hS hr hSr a'
    (fun ρu εu ↦ isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace
      (n := L ^ k) (M := L ^ (i + 1)) (Nu := L ^ (i + 1) * K') (Nc := K') rfl hLN hL hnM he h𝓔 hS
      r hr hSr a' ρu εu ν') 𝒳 hbE p₀ wW wl 𝒴 Λp h𝒳 h𝒴 hΛ ζ X
  have key2 := congrArg (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr :
    ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) →
      FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))))) key
  rw [ExteriorAlgebra.map_map_eq_of_comp_eq (funLeft_comp_firstLatticeSubst _ _ _ _ _)] at key2
  unfold chamberActivityLogarithm
  exact key2

/-- **eq:rgnl-lattice-symmetry for `E_k^#` at the source's polymer families** (QED3.tex 31a47c5
l.12249–12260; the families of both localizations and of the Mayer expansion are all wall-connected
polymers, l.12012–12024): `isLatticeCovariant_chamberActivityLogarithm` with the invariance premises
discharged (`connected_induce_finsetCongr_toPerm`), at every level `k ≥ 0`. -/
theorem isLatticeCovariant_chamberActivityLogarithm_connected
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε αd κd R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ αd
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e ε αd κd
      R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K')))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (chamberActivityLogarithm w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp mₖ 𝓔) :=
  isLatticeCovariant_chamberActivityLogarithm w ρ hL hK' hK'o α m q hχ ν' mₖ he h𝓔 hS hr hSr a'
    𝒳 hbE p₀ wW wl 𝒴 Λp (fun X ↦ by rw [h𝒳c, h𝒳c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒴c, h𝒴c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [hΛc, hΛc]; exact connected_induce_finsetCongr_toPerm _ X)

/-- **The lattice clause of `E_k^*` at the antiperiodic character** (the lattice part of [NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528, l.12580, for the source's `M = L^{i+1}`
and frame: `isLatticeCovariant_chamberScaledCorrection` with its input
`isLatticeCovariant_chamberActivityLogarithm`, `domF = univ`, the signs of the level-`k + 1`
torus `latticeSymmetrySign_siteCast`): for `𝓔 ∈ K_k^{x,ℂ}`, `S` in RN1's spin group with sign
action `r` (`r.right = 1`), every translation `a'` of the level-`k + 1` cubes and reblock and
polymer families invariant under the step symmetry, `E_k^*(g Y; g ζ) = a_g E_k^*(Y; ζ)` on every
domain, `g = blockSymm (L L^k M) r a'` on the sites, `blockSymm 1 r a'` on the coarse polymers,
`a_g = chamberLatticeSubst g ε_g ![S⁻¹, Sᵀ]`: the lattice clause of `K_{k+1}^{x,ℂ}`
(`chamberActivitySpace`) for `E_k^*`, at every level `k ≥ 0`. NOT the source statement in the
respect of `isLatticeCovariant_chamberActivityLogarithm` (invariant polymer families as
premises). -/
theorem isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε αd κd R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ αd
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e ε αd κd
      R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      Λp ↔ X ∈ Λp) (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳' : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr
      X ∈ 𝒳' ↔ X ∈ 𝒳')
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ))) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L * L ^ k * (L ^ (i + 1) * K'))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom'
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) := by
  have hε : latticeSymmetrySign (L * L ^ k * (L ^ (i + 1) * K'))
      (blockSymm (L * L ^ k * L ^ (i + 1)) r a') ∘
        siteCast (show L ^ k * (L * (L ^ (i + 1) * K')) = L * L ^ k * (L ^ (i + 1) * K') by ring) =
      latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K')))
        (blockSymm (L * L ^ k * L ^ (i + 1)) r a') :=
    funext fun x ↦ latticeSymmetrySign_siteCast _ _ x
  refine isLatticeCovariant_chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀
    wW wl _ _ 𝒴 Λp 𝒳' mₖ 𝓔 hL r a' _ _ h𝒳' (domF := Set.univ) (fun _ _ ↦ Set.mem_univ _) ?_
  rw [hε]
  exact isLatticeCovariant_chamberActivityLogarithm w ρ hL hK' hK'o α m q hχ ν' mₖ he h𝓔 hS hr
    hSr a' 𝒳 hbE p₀ wW wl 𝒴 Λp h𝒳 h𝒴 hΛ

/-- **The lattice clause of `E_k^*` at the source's polymer families** (QED3.tex 31a47c5 l.12528,
l.12580; all wall-connected polymers, l.12012–12024, also for the reblocking):
`isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace` with the invariance
premises discharged (`connected_induce_finsetCongr_toPerm`), at every level `k ≥ 0`. -/
theorem isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace_connected
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε αd κd R₀ : ℝ} (he : 0 < e)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ αd
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
        (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e ε αd κd
      R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ))) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L * L ^ k * (L ^ (i + 1) * K'))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom'
      (chamberScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ 𝓔) :=
  isLatticeCovariant_chamberScaledCorrection_of_mem_chamberActivitySpace w ρ hL hK' hK'o α m q
    hχ ν' mₖ he h𝓔 hS hr hSr a' 𝒳 hbE p₀ wW wl 𝒴 Λp
    (fun X ↦ by rw [h𝒳c, h𝒳c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒴c, h𝒴c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [hΛc, hΛc]; exact connected_induce_finsetCongr_toPerm _ X) 𝒳'
    (fun X ↦ by rw [h𝒳'c, h𝒳'c]; exact connected_induce_finsetCongr_toPerm _ X) dom'

/-- **The block symmetries preserve the complement of the gauge domain** (home:
`ChamberSingleActivitySpace`, after `connectionAct_blockSymm_mem_gaugeDomain`): for odd `n`, `M`
and `M K = N`, `g B ∈ R̃_k` only if `B ∈ R̃_k`, `g = blockSymm (n M) r a` (`g⁻¹` is a block
symmetry, `AffineSignedPerm.blockSymm_inv`). -/
theorem mem_gaugeDomain_of_connectionAct_blockSymm_mem {n N M K : ℕ} [NeZero n] [NeZero M]
    [NeZero K] {R θ θ₁ θ₂ θ₃ : ℝ} (hMK : M * K = N) (hn : Odd n) (hM : Odd M)
    (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ) {B : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ}
    (h : connectionAct (blockSymm (n * M) r a) B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃) :
    B ∈ gaugeDomain n N M R θ θ₁ θ₂ θ₃ := by
  subst hMK
  have h' := connectionAct_blockSymm_mem_gaugeDomain hn hM r⁻¹ (-(r⁻¹ • a)) h
  rwa [← AffineSignedPerm.blockSymm_inv, ← connectionAct_mul, inv_mul_cancel,
    connectionAct_one] at h'

/-- **The extension by zero of `E ∈ K_k^ℂ` is covariant under the step group on all
connections** (the lattice clause of `K_k^ℂ`, `chamberSingleActivitySpace`, at the fine
representative of a level-`(k + 1)` symmetry, extended off `R̃_k` by
`mem_gaugeDomain_of_connectionAct_blockSymm_mem`): for `S` in the spin group with sign action `r`
(`r.right = 1`), odd `L` and `n M`, `M N_c = N_u` and the step symmetry
`g = blockSymm (L n M) r a'` (RN1's `(S, L a')`), `E(g X; g 𝒜) = a_g E(X; 𝒜)` for every `𝒜`,
`a_g = chamberLatticeSubst g ε_g ![S⁻¹, Sᵀ]`. -/
theorem isLatticeCovariant_univ_extendFamily_of_mem_chamberSingleActivitySpace
    {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc]
    [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))]
    (hMN : M * Nc = Nu) (hL : Odd L) (hnM : Odd (n * M)) {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      gaugeDomain (ι := Fin 3) n (L * Nu) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n (L * Nu) M (L * Nc) e ε θ κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionAct (blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (extendFamily _ E) := by
  have hE' := (mem_chamberSingleActivitySpace_iff.1 hE).2.2.2.1 S hS r hr hSr
    ((L : ℤ) • a' + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)))
  have hGb : blockSymm (L * n * M) r a' = blockSymm (n * M) r ((L : ℤ) • a' +
      (fun _ ↦ ((L / 2 : ℕ) : ℤ)) - r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) := by
    rw [show L * n * M = L * (n * M) by ring]
    exact blockSymm_mul_eq hnM hL r a'
  rw [blockSymm_one_fineTranslation, ← hGb] at hE'
  have hMK : M * (L * Nc) = L * Nu := by rw [← hMN]; ring
  intro X B _
  by_cases hB : B ∈ gaugeDomain (ι := Fin 3) n (L * Nu) M R₀ θ (connectionThreshold e ε 1)
      (connectionThreshold e ε 2) (connectionThreshold e ε 3)
  · exact hE' X B hB
  · have hgB : connectionAct (blockSymm (L * n * M) r a') B ∉ gaugeDomain (ι := Fin 3) n (L * Nu)
        M R₀ θ (connectionThreshold e ε 1) (connectionThreshold e ε 2)
        (connectionThreshold e ε 3) := fun h ↦
      hB (mem_gaugeDomain_of_connectionAct_blockSymm_mem hMK (Nat.odd_mul.1 hnM).1
        (Nat.odd_mul.1 hnM).2 r _ (by rwa [hGb] at h))
    rw [extendFamily_apply_of_notMem _ hB, extendFamily_apply_of_notMem _ hgB, map_zero]

/-- **The normalized remainder of a covariant family on the first-localization generators is
covariant** (the extraction step of `isLatticeCovariant_remainderFamily_of_mem_chamberActivitySpace`
for any family; home: `ChamberFiniteActivityLattice`, before that theorem, whose proof is then
this lemma): for odd `L` and `n M`, `M N_c = N_u`, `2 (L + 2) ≤ L N_c` (RN1's admissible side),
the step symmetry `g = blockSymm (L n M) r a'` and a domain containing `0`, if `F` is covariant
under `a_g = firstLatticeSubst ρ ε_u g ε_g ![S⁻¹, Sᵀ]`, so is its normalized remainder (small
polymers `d_M(X) ≤ L`, antiperiodic extraction signs `polymerLiftSign`,
`IsLatticeCovariant.remainderFamily`). -/
theorem isLatticeCovariant_remainderFamily_of_isLatticeCovariant {n L M Nu Nc : ℕ} [NeZero n]
    [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc]
    [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*} [Fintype B₁]
    [LinearOrder (FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁)]
    (hMN : M * Nc = Nu) (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M))
    (S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))} (h0 : 0 ∈ dom)
    {F : Finset (Fin 3 → ZMod (L * Nc)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
      ExteriorAlgebra ℂ (FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ)}
    (hF : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom F) (ν : ℝ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom
      (remainderFamily (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
        (polymerLiftSign (n * M) (L * Nc)) 0 F) :=
  hF.remainderFamily (ρ := chamberSiteAct (blockSymm (L * n * M) r a'))
    (cube := fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1) h0 (map_zero _)
    (cubeIndex_chamberSiteAct_blockSymm (Nc := Nc) hMN hL hnM r a') (ordinaryGen_injective 0)
    (ordinaryGen_injective 1) ordinaryGen_one_ne_zero
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 0 v β)
    (fun v β ↦ firstLatticeSubst_ordinaryGen ρu εu _ _ _ 1 v β)
    (fun i y γ h ↦ firstLatticeSubst_row ρu εu _ _ _ 0 i y γ h)
    (fun i y γ h ↦ firstLatticeSubst_row ρu εu _ _ _ 1 i y γ h)
    (fun v ↦ latticeSymmetrySign_mul_self _ _ _)
    (fun X ↦ finsetCongr_toPerm_mem_smallPolymers_iff _ X) ν (polymerLiftSign (n * M) (L * Nc))
    (fun X hX x hx x' hx' ↦ by
      have hX' := mem_smallPolymers.1 hX
      have hsz : size (L * Nc) X ≤ L := by
        unfold size
        exact ENNReal.toReal_le_of_le_ofReal (Nat.cast_nonneg L)
          (by rw [ENNReal.ofReal_natCast]; exact hX'.2)
      have h := polymerLiftSign_blockSymm_mul hMN hLN hL hnM r a' hX'.1 hsz
        (mem_filter.1 hx).2 (mem_filter.1 hx').2
      rwa [latticeSymmetrySign_siteCast, latticeSymmetrySign_siteCast] at h)

/-- **The remainder of the first-connection lift of `E ∈ K_k^ℂ` is covariant on all connection
pairs** (the input `hR` of
`chamberFluctuationLogarithm_remainderFamily_finsetCongr_blockSymm_add_seam` at the lift
`(𝒜, 𝒞) ↦ E(𝒜)` of `chamberSingleScaledCorrection`; the analogue of
`isLatticeCovariant_univ_remainderFamily_of_mem_chamberActivitySpace`): under the hypotheses of
`isLatticeCovariant_univ_extendFamily_of_mem_chamberSingleActivitySpace` and
`2 (L + 2) ≤ L N_c`, the normalized remainder of the image of the lift along the activity legs
`Sum.inr` is covariant on all pairs, for every action `ρ`, `ε_u` on the unit legs
(`IsLatticeCovariant.comp_fst`, `firstLatticeSubst_comp_extendByZero_inr`,
`isLatticeCovariant_remainderFamily_of_isLatticeCovariant`). -/
theorem isLatticeCovariant_univ_remainderFamily_fst_of_mem_chamberSingleActivitySpace
    {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu] [NeZero Nc]
    [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2))] {B₁ : Type*} [Fintype B₁]
    [LinearOrder (FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁)]
    (hMN : M * Nc = Nu) (hLN : 2 * (L + 2) ≤ L * Nc) (hL : Odd L) (hnM : Odd (n * M))
    {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      gaugeDomain (ι := Fin 3) n (L * Nu) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace n (L * Nu) M (L * Nc) e ε θ κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ) (ρu : B₁ ≃ B₁) (εu : B₁ → ℂ)
    (ν : ℝ) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (firstLatticeSubst ρu εu (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (remainderFamily (fun x : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) x.1)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁ 1) (smallPolymers (L * Nc) L) ν
        (polymerLiftSign (n * M) (L * Nc)) 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) →
            FirstLeg (n * (L * Nu)) (n * M) (Fin 2 ⊕ Fin 2) B₁)))
          (extendFamily Set.univ (restrictFamily Set.univ fun X
            (ζ : (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
              (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ)) ↦
              extendFamily _ E X ζ.1) X ζ))) := by
  have h1 := isLatticeCovariant_univ_extendFamily_of_mem_chamberSingleActivitySpace hMN hL hnM hE
    hS r hr hSr a'
  have h3 : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (blockSymm (L * n * M) r a')
        (latticeSymmetrySign (n * (L * Nu)) (blockSymm (L * n * M) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (fun X (ζ : (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ)) ↦ extendFamily _ E X ζ.1) :=
    fun X ζ _ ↦ h1.comp_fst X ζ (Set.mem_univ ζ.1)
  exact isLatticeCovariant_remainderFamily_of_isLatticeCovariant hMN hLN hL hnM S r a' ρu εu
    (Set.mem_univ 0) ((h3.extendFamily_restrictFamily fun _ _ ↦ Set.mem_univ _).map_of_comp
      (firstLatticeSubst_comp_extendByZero_inr ρu εu _ _ _)) ν

/-- **eq:rgnl-lattice-symmetry for `E_k^#` at the first-connection lift of `E ∈ K_k^ℂ`** (the
hypothesis `hE` of `isLatticeCovariant_chamberSingleScaledCorrection` at `ε' = latticeSymmetrySign`,
`Ms = ![S⁻¹, Sᵀ]`, `domF = univ`; QED3.tex 31a47c5 l.12249–12260 with l.12542–12543, "Restriction
to `𝒞 = 0` gives the one-connection correction formed from `(m, 𝓔|₀)`"): under the hypotheses of
`isLatticeCovariant_chamberActivityLogarithm` with `𝓔 ∈ K_k^{x,ℂ}` replaced by the lift
`(𝒜, 𝒞) ↦ E(𝒜)` of `E ∈ K_k^ℂ` (`chamberSingleActivitySpace`),
`E_k^#(g X; g ζ) = a_g E_k^#(X; ζ)` on all connection pairs
(`chamberFluctuationLogarithm_remainderFamily_finsetCongr_blockSymm_add_seam` with `hR` from
`isLatticeCovariant_univ_remainderFamily_fst_of_mem_chamberSingleActivitySpace`), at every level
`k ≥ 0`. NOT the source statement in the respect of `isLatticeCovariant_chamberActivityLogarithm`
(invariant polymer families as premises; discharged in
`isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace_connected`). -/
theorem isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e
      ε θ κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      Λp ↔ X ∈ Λp) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm L r a')).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K')))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) Set.univ
      (chamberActivityLogarithm w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp mₖ
        (restrictFamily Set.univ fun X
          (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
            (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)) ↦
            extendFamily _ E X ζ.1)) := by
  intro X ζ _
  have hnM : Odd (L ^ k * L ^ (i + 1)) := hL.pow.mul hL.pow
  have hLN : 2 * (L + 2) ≤ L * K' := by
    have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
    calc 2 * (L + 2) ≤ L * 13 := by omega
      _ ≤ L * K' := Nat.mul_le_mul_left L hK'
  have key := chamberFluctuationLogarithm_remainderFamily_finsetCongr_blockSymm_add_seam w ρ hL hK'
    hK'o α m q hχ ν' mₖ (dom := Set.univ) (𝓔 := restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ (i + 1) * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E X ζ.1) hS hr hSr a'
    (fun ρu εu ↦ isLatticeCovariant_univ_remainderFamily_fst_of_mem_chamberSingleActivitySpace
      (n := L ^ k) (M := L ^ (i + 1)) (Nu := L ^ (i + 1) * K') (Nc := K') rfl hLN hL hnM hE hS
      r hr hSr a' ρu εu ν') 𝒳 hbE p₀ wW wl 𝒴 Λp h𝒳 h𝒴 hΛ ζ X
  have key2 := congrArg (ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ (lexMap (Sum.inr :
    ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2) →
      FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))))) key
  rw [ExteriorAlgebra.map_map_eq_of_comp_eq (funLeft_comp_firstLatticeSubst _ _ _ _ _)] at key2
  unfold chamberActivityLogarithm
  exact key2

/-- **The lattice clause of the one-connection correction at the antiperiodic character** (the
lattice part of [NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5 l.12528,
l.12542–12543 "Restriction to `𝒞 = 0` gives the one-connection correction formed from
`(m, 𝓔|₀)`", l.12580 "The map `(S, a) ↦ (S, a/L)` identifies the lattice actions", for the
source's `M = L^{i+1}` and frame: `isLatticeCovariant_chamberSingleScaledCorrection` with its
input `isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst`, `domF = univ`, the signs of
the level-`k + 1` torus `latticeSymmetrySign_siteCast`): for `E ∈ K_k^ℂ`, `S` in RN1's spin group
with sign action `r` (`r.right = 1`), every translation `a'` of the level-`k + 1` cubes and
reblock and polymer families invariant under the step symmetry, the one-connection correction
satisfies `E_k^*(g Y; g 𝒜) = a_g E_k^*(Y; 𝒜)` on every domain, `g = blockSymm (L L^k M) r a'` on
the sites, `blockSymm 1 r a'` on the coarse polymers, `a_g = chamberLatticeSubst g ε_g ![S⁻¹, Sᵀ]`:
the lattice clause of `K_{k+1}` (`chamberSingleActivitySpace`), at every level `k ≥ 0`. NOT the
source statement in the respect of `isLatticeCovariant_chamberActivityLogarithm` (invariant
polymer families as premises; discharged in
`isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace_connected`). -/
theorem isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e
      ε θ κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr X ∈
      Λp ↔ X ∈ Λp) (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳' : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a')).finsetCongr
      X ∈ 𝒳' ↔ X ∈ 𝒳')
    (dom₁' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ)) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a')).finsetCongr
      (connectionAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L * L ^ k * (L ^ (i + 1) * K'))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) := by
  have hε : latticeSymmetrySign (L * L ^ k * (L ^ (i + 1) * K'))
      (blockSymm (L * L ^ k * L ^ (i + 1)) r a') ∘
        siteCast (show L ^ k * (L * (L ^ (i + 1) * K')) = L * L ^ k * (L ^ (i + 1) * K') by ring) =
      latticeSymmetrySign (L ^ k * (L * (L ^ (i + 1) * K')))
        (blockSymm (L * L ^ k * L ^ (i + 1)) r a') :=
    funext fun x ↦ latticeSymmetrySign_siteCast _ _ x
  refine isLatticeCovariant_chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν'
    𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳' mₖ E hL r a' _ _ h𝒳' (domF := Set.univ) (fun _ _ ↦ Set.mem_univ _) ?_
  rw [hε]
  exact isLatticeCovariant_chamberActivityLogarithm_extendFamily_fst w ρ hL hK' hK'o α m q hχ ν'
    mₖ hE hS hr hSr a' 𝒳 hbE p₀ wW wl 𝒴 Λp h𝒳 h𝒴 hΛ

/-- **The lattice clause of the one-connection correction at the source's polymer families**
(QED3.tex 31a47c5 l.12528, l.12542–12543, l.12580; all wall-connected polymers, l.12012–12024,
also for the reblocking):
`isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace` with the
invariance premises discharged (`connected_induce_finsetCongr_toPerm`), at every level `k ≥ 0`:
for `E ∈ K_k^ℂ` the one-connection correction formed from `(m, E)` satisfies the lattice clause
of `K_{k+1}` under every step symmetry `(S, L a')`. -/
theorem isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace_connected
    (w : Fin 4 → ℝ) (ρ : ℝ) {L k i K' : ℕ} [NeZero L] [NeZero K']
    [LinearOrder (FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (L ^ (i + 1) * K')) (L * L ^ k * L ^ (i + 1))
      (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hK' : 13 ≤ K') (hK'o : Odd K') (α m q : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (ν' : ℝ) (mₖ : ℂ) {e ε θ κ R₀ : ℝ}
    {E : Finset (Fin 3 → ZMod (L * K')) →
      gaugeDomain (ι := Fin 3) (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hE : E ∈ chamberSingleActivitySpace (L ^ k) (L * (L ^ (i + 1) * K')) (L ^ (i + 1)) (L * K') e
      ε θ κ R₀)
    {S : (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ)ˣ} (hS : S ∈ chamberSpinGroup)
    {r : SignedPerm (Fin 3)} (hr : r.right = 1)
    (hSr : ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
      ((r.left μ : ℤ) : ℂ) • chamberGamma μ) (a' : Fin 3 → ℤ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    {bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hbE : IsReflectionEigenbasis bE)
    (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (L ^ (i + 1) * K'))) (L ^ k * L ^ (i + 1)) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (L ^ (i + 1) * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λp ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) (𝒳' : Finset (Finset (Fin 3 → ZMod (L * K'))))
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (dom₁' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (L ^ (i + 1) * K'))) (Fin 3) → ℂ)) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a')).finsetCongr
      (connectionAct (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
      (chamberLatticeSubst (blockSymm (L * L ^ k * L ^ (i + 1)) r a')
        (latticeSymmetrySign (L * L ^ k * (L ^ (i + 1) * K'))
          (blockSymm (L * L ^ k * L ^ (i + 1)) r a'))
        ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE (L ^ (i + 1)) k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (L ^ (i + 1) * K')))) L k
          (L * (L ^ (i + 1) * K'))) 𝒴 Λp 𝒳' mₖ E) :=
  isLatticeCovariant_chamberSingleScaledCorrection_of_mem_chamberSingleActivitySpace w ρ hL hK' hK'o
    α m q hχ ν' mₖ hE hS hr hSr a' 𝒳 hbE p₀ wW wl 𝒴 Λp
    (fun X ↦ by rw [h𝒳c, h𝒳c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒴c, h𝒴c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [hΛc, hΛc]; exact connected_induce_finsetCongr_toPerm _ X) 𝒳'
    (fun X ↦ by rw [h𝒳'c, h𝒳'c]; exact connected_induce_finsetCongr_toPerm _ X) dom₁'

end ChamberActivityLattice

end AbelianGauge.Extraction
