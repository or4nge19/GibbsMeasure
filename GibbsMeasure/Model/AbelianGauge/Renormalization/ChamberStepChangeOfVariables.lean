/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.WickComparison
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators
public import GibbsMeasure.Model.AbelianGauge.Renormalization.OperatorSymmetry

/-!
# The change of variables of the step at the density level

The first step of the proof of the exact block density identity (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798, used by thm:rgnl-current-step l.12744–12747):
for a fixed photon coordinate `ζ`, the change of the integrated variables `Ψ ↦ e^{i e_k ω_k} Ψ`,
`Ψ̄ ↦ e^{-i e_k ω_k} Ψ̄` "leaves the weighted Berezin functional unchanged, since each mode's
factors cancel in its top monomial"; the transport identity
`U_{B - dω_k}(c, c') e^{i e_k ω_k(c')} = e^{i e_k ω_k(c)} U_B(c, c')` "intertwines the Dirac
operator and every average", so it holds for `H_k` and `D_k`; it "turns the first connection
argument `𝒜 + 𝒵 - dω_k` into `𝒜 + 𝒵`" and "removes the gauge from the block Gaussian factor".

* `ExteriorAlgebra.WeightedEven.blockIntegral_gaussianDensity_gauge`: the block integral of a
  Gaussian density `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D' Ψ⟩ + V')` with the averages `Q'`, `Q̄'` and the
  outgoing fields `h Φ`, `h⁻¹ Φ̄` equals that of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D Ψ⟩ + V)` with `Q`,
  `Q̄`, `Φ`, `Φ̄`, whenever `D = u⁻¹ D' u`, `Q = h⁻¹ Q' u`, `Q̄ = h Q̄' u⁻¹` and `V` is the gauge
  image of `V'` (the Berezin invariance `berezinPartial_exp_blockAction_mul_gauge`; the Gaussian
  form of `D'` is carried to that of `D` by `map_pairMap_gaussianForm`), and its element form
  `blockIntegral_gaussianDensity_mk_gauge`; the witness `exists_gaussianDensity_gauge_data`
  (every gauge `u`, `h`).
* `AbelianGauge.chamberSitePhase_sub_gradient`: the level-`k` block phases of a gauged connection,
  `ψ_{B - ∇ω}(x) = ψ_B(x) e^{-iqω(x)} e^{iqω(c_z)}`, `c_z` the centre of the unit block `z` of `x`;
  `bondPhaseC_linkPhaseC_sub_gradient`: the bond phases are conjugated by `e^{-iqω}`.
* `AbelianGauge.coarseOperatorC_chamber_sub_gradient`,
  `AbelianGauge.meanFieldC_chamber_sub_gradient`: `D_k(B - ∇ω) = u D_k(B) u⁻¹` and
  `H_k(B - ∇ω) = e^{iqω} H_k(B) u⁻¹` at the chamber data, `u(z) = e^{iqω(c_z)}`
  (`chamberUnitGaugePhase`).
* `AbelianGauge.chamberInputDensity_eq_inputDensityAt_of_eq`: the input density read at a given
  photon connection `P = H_k^ph A`;
  `AbelianGauge.blockIntegral_chamberInputDensity_of_eq_sub_gradient`: the change of variables
  for one photon coordinate, at a block field with `H_k^ph A = X - ∇ω`.
* `AbelianGauge.blockAverageUnits_inv_chamberStepBlockPhase` (the barred form of
  `blockAverageUnits_chamberStepBlockPhase`),
  `diagonal_mul_blockAverageUnits_chamberStepBlockPhase`,
  `diagonal_mul_blockAverageUnits_inv_chamberStepBlockPhase`: `ω^∓ 𝒜_k(±(𝓑_k + 𝒞 + A_χ)) u^±` are
  the gauge-free averages of `±(𝒯 + A_χ)`.
* `AbelianGauge.stepTransform_chamberInputDensity_eq_blockTransform`: at the step data, `T_k^x`
  of the input density at `A_k(ζ)` is the block transformation with the gauge-free averages of
  `𝒯 + A_χ` and the unphased outgoing fields of the densities at the photon connection
  `𝒜 + 𝒵(ζ)`. REDUCTION on the gauge identity of the evaluated interaction (`hV`: gauge
  covariance of `H_k`, `H̄_k`, the Hölder quotients, the mass pairing and the activity), the
  remaining part of step A2 of the route (lanes/c9det/r8/d5-route.md); a nonzero witness of `hV`
  (the scalar activity `1`, every gauge) is `map_pairMap_chamberStepInteraction_one`.

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10770 and its proof l.10771–10870;
  eq:rg-step-block-transformation l.10666–10682.
-/

@[expose] public section

noncomputable section

open Finset Matrix MeasureTheory ExteriorAlgebra

namespace ExteriorAlgebra.WeightedEven

section Gauge

variable {κ μ : Type*} [Fintype κ] [LinearOrder κ] [DecidableEq κ] [Fintype μ] [LinearOrder μ]
  [DecidableEq μ]
  (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (w₂ : μ ×ₗ Fin 2 → ℝ)

/-- **A gauge of the integrated pairs carries a Gaussian density to a Gaussian density** (QED3.tex
31a47c5 l.10780–10792): for `Ψ ↦ u Ψ`, `Ψ̄ ↦ u⁻¹ Ψ̄`, the density
`(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D' Ψ⟩ + V')` is carried to `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D Ψ⟩ + V)` when
`D = u⁻¹ D' u` and `V` is the image of `V'`. -/
theorem map_pairMap_val_gaussianDensity (u : κ → ℂˣ) (D₀ D D' : Matrix κ κ ℂ) (c : ℂ)
    (V V' : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w)
    (hD : (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * D' * diagonal (fun t ↦ (u t : ℂ)) = D)
    (hV : map (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
      (val _ w V') = val _ w V) :
    map (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
        (val _ w (gaussianDensity w D₀ D' c V')) = val _ w (gaussianDensity w D₀ D c V) := by
  have h : val _ w (gaussianFormEven w D + V) =
      map (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
        (val _ w (gaussianFormEven w D' + V')) := by
    simp only [map_add, val_gaussianFormEven, map_pairMap_gaussianForm, diagonal_transpose, hD,
      hV]
  simp only [gaussianDensity, map_smul]
  rw [val_exp_eq_map_val_exp (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w _ h]

omit [LinearOrder μ] in
/-- **The change of variables of the block integral of a Gaussian density** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798): the block integral with the averages `Q'`,
`Q̄'` and the outgoing fields `h Φ`, `h⁻¹ Φ̄` of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D' Ψ⟩ + V')` equals the
block integral with the averages `Q = h⁻¹ Q' u`, `Q̄ = h Q̄' u⁻¹` and the outgoing fields `Φ`, `Φ̄`
of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, D Ψ⟩ + V)`, `D = u⁻¹ D' u`, `V` the image of `V'` under
`Ψ ↦ u Ψ`, `Ψ̄ ↦ u⁻¹ Ψ̄` (the Berezin functional is unchanged: each pair contributes
`u_t u_t⁻¹ = 1`). -/
theorem blockIntegral_gaussianDensity_gauge (u : κ → ℂˣ) (h : μ → ℂˣ) (D₀ D D' : Matrix κ κ ℂ)
    (c : ℂ) (V V' : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) (Q Q' Qb Qb' : Matrix μ κ ℂ)
    (b : ℂ) (φ φ' : μ → μ ×ₗ Fin 2 → ℂ)
    (hD : (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * D' * diagonal (fun t ↦ (u t : ℂ)) = D)
    (hQ : (diagonal fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ)) * Q' * diagonal (fun t ↦ (u t : ℂ)) = Q)
    (hQb : (diagonal fun z ↦ (h z : ℂ)) * Qb' * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) = Qb)
    (hV : map (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
      (val _ w V') = val _ w V) :
    blockIntegral w w₂ Q' Qb' b (fun z ↦ (h z : ℂ) • φ z) (fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ) • φ' z)
        (gaussianDensity w D₀ D' c V') =
      blockIntegral w w₂ Q Qb b φ φ' (gaussianDensity w D₀ D c V) := by
  -- the Berezin lemma reads the diagonals over `κ` at the order's decidable equality
  obtain rfl : ‹DecidableEq κ› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  apply val_injective (Pi.basisFun ℂ (μ ×ₗ Fin 2)) w₂
  have hl : ((pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ))).prodMap
      (LinearMap.id : (μ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (μ ×ₗ Fin 2 → ℂ))) ∘ₗ
        LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ) = LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ) ∘ₗ
          pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) :=
    LinearMap.ext fun _ ↦ by simp
  have e1 := DFunLike.congr_fun (map_comp_map (LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ))
    ((pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ))).prodMap
      (LinearMap.id : (μ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (μ ×ₗ Fin 2 → ℂ))))
    (val _ w (gaussianDensity w D₀ D' c V'))
  have e2 := DFunLike.congr_fun (map_comp_map
    (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
    (LinearMap.inl ℂ _ (μ ×ₗ Fin 2 → ℂ))) (val _ w (gaussianDensity w D₀ D' c V'))
  simp only [AlgHom.comp_apply] at e1 e2
  rw [val_blockIntegral, val_blockIntegral,
    berezinPartial_exp_blockAction_mul_gauge 0 Q' Qb' b φ φ' u h, Matrix.mul_zero,
    Matrix.zero_mul, hQ, hQb, e1, hl, ← e2,
    map_pairMap_val_gaussianDensity w u D₀ D D' c V V' hD hV]

omit [LinearOrder μ] in
/-- `blockIntegral_gaussianDensity_gauge` for interactions given as elements with their evenness
proofs (`V = ⟨x, hx⟩`, `V' = ⟨x', hx'⟩`): the gauge hypothesis reads `x ↦ x'` directly. -/
theorem blockIntegral_gaussianDensity_mk_gauge (u : κ → ℂˣ) (h : μ → ℂˣ)
    (D₀ D D' : Matrix κ κ ℂ) (c : ℂ) (x x' : ExteriorAlgebra ℂ (κ ×ₗ Fin 2 → ℂ))
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (hx' : x' ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ (κ ×ₗ Fin 2 → ℂ)))
    (Q Q' Qb Qb' : Matrix μ κ ℂ) (b : ℂ) (φ φ' : μ → μ ×ₗ Fin 2 → ℂ)
    (hD : (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * D' * diagonal (fun t ↦ (u t : ℂ)) = D)
    (hQ : (diagonal fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ)) * Q' * diagonal (fun t ↦ (u t : ℂ)) = Q)
    (hQb : (diagonal fun z ↦ (h z : ℂ)) * Qb' * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) = Qb)
    (hV : map (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
      x' = x) :
    blockIntegral w w₂ Q' Qb' b (fun z ↦ (h z : ℂ) • φ z) (fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ) • φ' z)
        (gaussianDensity w D₀ D' c ⟨x', hx'⟩) =
      blockIntegral w w₂ Q Qb b φ φ' (gaussianDensity w D₀ D c ⟨x, hx⟩) :=
  blockIntegral_gaussianDensity_gauge w w₂ u h D₀ D D' c ⟨x, hx⟩ ⟨x', hx'⟩ Q Q' Qb Qb' b φ φ' hD
    hQ hQb hV

omit [LinearOrder μ] [Fact (∀ q, 0 < w q)] in
/-- **Witness of the hypotheses of `blockIntegral_gaussianDensity_gauge`** for every gauge `u`,
`h` and all gauge-free data `D`, `Q`, `Q̄`, `V`: the gauged data `D' = u D u⁻¹`, `Q' = h Q u⁻¹`,
`Q̄' = h⁻¹ Q̄ u` and the image `V'` of `V` under `Ψ ↦ u⁻¹ Ψ`, `Ψ̄ ↦ u Ψ̄`. -/
theorem exists_gaussianDensity_gauge_data (u : κ → ℂˣ) (h : μ → ℂˣ) (D : Matrix κ κ ℂ)
    (Q Qb : Matrix μ κ ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    ∃ (D' : Matrix κ κ ℂ) (Q' Qb' : Matrix μ κ ℂ)
      (V' : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w),
      (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * D' * diagonal (fun t ↦ (u t : ℂ)) = D ∧
      (diagonal fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ)) * Q' * diagonal (fun t ↦ (u t : ℂ)) = Q ∧
      (diagonal fun z ↦ (h z : ℂ)) * Qb' * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) = Qb ∧
      map (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)))
        (val _ w V') = val _ w V := by
  have hu : (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun t ↦ (u t : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun t ↦ Units.inv_mul (u t))
  have hu' : (diagonal fun t ↦ (u t : ℂ)) * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun t ↦ Units.mul_inv (u t))
  have hh : (diagonal fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ)) * diagonal (fun z ↦ (h z : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun z ↦ Units.inv_mul (h z))
  have hh' : (diagonal fun z ↦ (h z : ℂ)) * diagonal (fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext fun z ↦ Units.mul_inv (h z))
  refine ⟨(diagonal fun t ↦ (u t : ℂ)) * D * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)),
    (diagonal fun z ↦ (h z : ℂ)) * Q * diagonal (fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)),
    (diagonal fun z ↦ (((h z)⁻¹ : ℂˣ) : ℂ)) * Qb * diagonal (fun t ↦ (u t : ℂ)),
    ⟨map (pairMap (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) (diagonal fun t ↦ (u t : ℂ)))
      (val _ w V), map_mem_even _ V.2⟩, ?_, ?_, ?_, ?_⟩
  · simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  · simp only [← Matrix.mul_assoc, hh, Matrix.one_mul]
    rw [Matrix.mul_assoc, hu, Matrix.mul_one]
  · simp only [← Matrix.mul_assoc, hh', Matrix.one_mul]
    rw [Matrix.mul_assoc, hu', Matrix.mul_one]
  · change map _ (map _ (val _ w V)) = _
    have e := DFunLike.congr_fun (map_comp_map
      (pairMap (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ)) (diagonal fun t ↦ (u t : ℂ)))
      (pairMap (diagonal fun t ↦ (u t : ℂ)) (diagonal fun t ↦ (((u t)⁻¹ : ℂˣ) : ℂ))))
      (val _ w V)
    simp only [AlgHom.comp_apply] at e
    rw [e, pairMap_comp_pairMap, hu', hu, pairMap_one_one, map_id, AlgHom.id_apply]

end Gauge

end ExteriorAlgebra.WeightedEven

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section ChamberGauge

/-- **The level-`k` block phases of a gauged connection** (QED3.tex 31a47c5 l.10783–10787, the
transport identity along the nested contours, l.7640–7643): for a real gauge `ω` of the photon
sites of the level-`k` torus `(ℤ/T)³`, `T = L^k (L N)`,
`ψ_{B - ∇ω}(x) = ψ_B(x) e^{-iqω(x)} u(z)`, `u(z) = e^{iqω(c_z)}` the gauge at the centre of the
unit block `z` of `x` (`chamberUnitGaugePhase`). -/
theorem chamberSitePhase_sub_gradient (L k N : ℕ) {T : ℕ} [NeZero T] (hT : T = L ^ k * (L * N))
    (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) = fun x ↦
      chamberSitePhase L k q B x * Circle.toUnits (Circle.exp (-(q * ω x))) *
        chamberUnitGaugePhase L k N q ω (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) := by
  subst hT
  have h := expPhaseC_nestedPhaseMap_sub_gradient (ZMod.torusCast (L ^ k * (L * N))) L k
    (ZMod.torusCast_torusLift _) q B ω
  simp only [ZMod.torusCast_single] at h
  have hu : ∀ c, (Circle.toUnits (Circle.exp (-(q * ω c))))⁻¹ =
      Circle.toUnits (Circle.exp (q * ω c)) := fun c ↦ by
    rw [Circle.exp_neg, map_inv, inv_inv]
  simp only [siteCast_rfl]
  funext x
  have hx := congrFun h (x, 1)
  rw [blockIndex_torusLift_eq_torusLift_torusCoarse, hu] at hx
  exact hx

/-- The bond phases of the link field of a gauged connection are conjugated by `e^{-iqω}` at the
photon sites of the two ends (`linkPhaseC_sub_gradient`, `bondPhaseC_mul_gaugeLinkField`). -/
theorem bondPhaseC_linkPhaseC_sub_gradient {T : ℕ} (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) (x : ChamberSite T)
    (i : Fin 4) :
    bondPhaseC (ZMod.torusCast T) (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        x i =
      (((Circle.toUnits (Circle.exp (-(q * ω x.1))))⁻¹ : ℂˣ) : ℂ) *
        bondPhaseC (ZMod.torusCast T) (linkPhaseC q B) x i *
        (Circle.toUnits (Circle.exp (-(q * ω (chamberNeighbor (ZMod.torusCast T) x i).1))) :
          ℂ) := by
  have hl := linkPhaseC_sub_gradient (ZMod.torusCast T) q B ω
  simp only [ZMod.torusCast_single] at hl
  rw [hl]
  exact bondPhaseC_mul_gaugeLinkField (ZMod.torusCast T) (linkPhaseC q B) _ x i

/-- **The coarse operator of a gauged connection at the chamber data** (QED3.tex 31a47c5
l.10788–10792: the transport identity "intertwines the Dirac operator and every average", so it
holds for `D_k`): `D_k(B - ∇ω) = u D_k(B) u⁻¹`, `u = e^{iqω(c_z)}` on the unit sites
(`chamberUnitGaugePhase`), at every mesh `η ≠ 0`, block coefficient `b` and mass `μ`. -/
theorem coarseOperatorC_chamber_sub_gradient (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
    [NeZero T] (hT : T = L ^ k * (L * N)) (ρ η b μ q : ℝ)
    (hη : η ≠ 0) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) =
      diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (chamberUnitGaugePhase L k N q ω a.1 : ℂ)) *
        coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ (linkPhaseC q B)
          (chamberSitePhase L k q B) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) := by
  have h := coarseOperatorC_gauge (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ
    sum_smul_bondDirection_standard (linkPhaseC q B)
    (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) (chamberSitePhase L k q B)
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x))))
    (fun z ↦ (chamberUnitGaugePhase L k N q ω z)⁻¹) hη
    (bondPhaseC_linkPhaseC_sub_gradient q B ω)
  simp only [inv_inv] at h
  rw [chamberSitePhase_sub_gradient L k N hT q B ω]
  exact h

/-- **The field map of a gauged connection at the chamber data** (QED3.tex 31a47c5 l.10788–10792,
NLM1's `H_k(B¹)(x, ·) = e^{i e Λ(x)} H_k(B)(x, ·) e^{-i e Λ^u}`):
`H_k(B - ∇ω) = e^{iqω} H_k(B) u⁻¹`, `u = e^{iqω(c_z)}` on the unit sites. -/
theorem meanFieldC_chamber_sub_gradient (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
    [NeZero T] (hT : T = L ^ k * (L * N)) (ρ η b μ q : ℝ)
    (hη : η ≠ 0) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) =
      diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
          (((Circle.toUnits (Circle.exp (-(q * ω a.1.1))))⁻¹ : ℂˣ) : ℂ)) *
        meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ (linkPhaseC q B)
          (chamberSitePhase L k q B) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) := by
  have h := meanFieldC_gauge (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ
    sum_smul_bondDirection_standard (linkPhaseC q B)
    (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) (chamberSitePhase L k q B)
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x))))
    (fun z ↦ (chamberUnitGaugePhase L k N q ω z)⁻¹) hη
    (bondPhaseC_linkPhaseC_sub_gradient q B ω)
  simp only [inv_inv] at h
  rw [chamberSitePhase_sub_gradient L k N hT q B ω]
  exact h

/-- **The input density at a block field with a given photon field**: `𝓕_k^x(A, C)` is the
density `inputDensityAt` at the photon connection `P = H_k^ph A` (definitional, stated for any
`P` with `H_k^ph A = P`, so that a gauge form `P = X - ∇ω` can be inserted without rewriting the
field). -/
theorem chamberInputDensity_eq_inputDensityAt_of_eq (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (C P : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hP : chamberPhotonField L k N hT A = P) :
    chamberInputDensity ρ μk L k N sc hT cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C =
      inputDensityAt (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) N (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μk εv N (∑ X ∈ Pol, 𝔓 X C)
        (linkPhaseC q (chamberSeamField T αχ)) (chamberSitePhase L k q (chamberSeamField T αχ))
        (linkPhaseC q (P + C + chamberSeamField T αχ))
        (chamberSitePhase L k q (P + C + chamberSeamField T αχ))
        ⟨chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 P C,
          chamberStepInteraction_mem_even ρ μk L k N sc hT cube q α αχ m Pol h𝓔 P C⟩ := by
  subst hP
  rfl

/-- **The change of variables of the block integral of the input density** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798), at a block field `A` whose photon field is a
real gauge `X - ∇ω` of a connection `X` on the level-`k` torus `(ℤ/L^k (L N))³`: with the
averages `Q = o⁻¹ Q' u`, `Q̄ = o Q̄' u⁻¹` (`u = e^{iqω(c_z)}` on the unit sites, `o` the outgoing
phases) and the outgoing fields `c o Ψ'`, `c o⁻¹ Ψ̄'`, the block integral of the input density
`𝓕_k^x(A, C)` is the block integral with `Q`, `Q̄`, `c Ψ'`, `c Ψ̄'` of the density at the photon
connection `X`. REDUCTION on `hV`, the gauge identity of the evaluated interaction. -/
theorem blockIntegral_chamberInputDensity_of_eq_sub_gradient (ρ μk : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * (L * N)) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (A : LatticeLink (Fin 3 → ZMod (L * N)) (Fin 3) → ℝ)
    (X C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod (L ^ k * (L * N))) → ℝ)
    (hA : chamberPhotonField L k (L * N) rfl A = X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))
    (Q Q' Qb Qb' : Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2)) ℂ) (o : (Fin 3 → ZMod N) → ℂˣ) (b c : ℂ)
    (hQ : (diagonal fun z : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ (((o z.1)⁻¹ : ℂˣ) : ℂ)) * Q' *
      diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
        (chamberUnitGaugePhase L k N q ω a.1 : ℂ)) = Q)
    (hQb : (diagonal fun z : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ (o z.1 : ℂ)) * Qb' *
      diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
        (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) = Qb)
    (hV : map (pairMap (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (chamberUnitGaugePhase L k N q ω a.1 : ℂ))
          (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
            (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)))
        (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
          (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) C) =
      chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔 X C) :
    WeightedEven.blockIntegral 1 1 Q' Qb' b
        (fun z ↦ (c * (o z.1 : ℂ)) • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (c * (((o z.1)⁻¹ : ℂˣ) : ℂ)) • Pi.single (toLex (z, 1)) 1)
        (chamberInputDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔 A C) =
      WeightedEven.blockIntegral 1 1 Q Qb b (fun z ↦ c • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ c • Pi.single (toLex (z, 1)) 1)
        (inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * N) (∑ X ∈ Pol, 𝔓 X C)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
          (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
          ⟨chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔 X C,
            chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 X C⟩) := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hφ : (fun z : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ (c * (o z.1 : ℂ)) •
      (Pi.single (toLex (z, 0)) 1 : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) =
      fun z ↦ (o z.1 : ℂ) • (c • Pi.single (toLex (z, 0)) 1) :=
    funext fun z ↦ by rw [smul_smul, mul_comm]
  have hφ' : (fun z : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) ↦ (c * (((o z.1)⁻¹ : ℂˣ) : ℂ)) •
      (Pi.single (toLex (z, 1)) 1 : ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) =
      fun z ↦ (((o z.1)⁻¹ : ℂˣ) : ℂ) • (c • Pi.single (toLex (z, 1)) 1) :=
    funext fun z ↦ by rw [smul_smul, mul_comm]
  rw [hφ, hφ']
  rw [chamberInputDensity_eq_inputDensityAt_of_eq ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓 𝓔
    h𝓔 A C _ hA]
  unfold inputDensityAt
  rw [sub_add_eq_add_sub X _ C, sub_add_eq_add_sub (X + C) _ (chamberSeamField _ αχ)]
  have hD := coarseOperatorC_chamber_sub_gradient L k N rfl ρ ((L ^ k : ℕ) : ℝ)⁻¹
    (blockPenaltyCoeff L k) μk q hη (X + C + chamberSeamField (L ^ k * (L * N)) αχ) ω
  have hD' : (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
      (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) *
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ -
          fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (X + C + chamberSeamField (L ^ k * (L * N)) αχ -
          fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) *
      diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
        (chamberUnitGaugePhase L k N q ω a.1 : ℂ)) =
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q (X + C + chamberSeamField (L ^ k * (L * N)) αχ)) := by
    rw [hD]
    simp only [← Matrix.mul_assoc, diagonal_mul_diagonal, Units.inv_mul, diagonal_one,
      Matrix.one_mul]
    rw [Matrix.mul_assoc, diagonal_mul_diagonal]
    simp only [Units.inv_mul, diagonal_one, Matrix.mul_one]
  have key := WeightedEven.blockIntegral_gaussianDensity_mk_gauge 1 1
    (fun a ↦ chamberUnitGaugePhase L k N q ω a.1) (fun z ↦ o z.1)
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
      (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))) _ _
    (-(εv * ((L * N : ℕ) : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X C)
    (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔 X C)
    (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
      (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) C)
    (chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 X C)
    (chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 _ C)
    Q Q' Qb Qb' b (fun z ↦ c • Pi.single (toLex (z, 0)) 1)
    (fun z ↦ c • Pi.single (toLex (z, 1)) 1) hD' hQ hQb hV
  convert key using 3

/-- **The barred averages of the step after the change of variables** (QED3.tex 31a47c5
l.10793–10794, "The barred identity has the inverse phase"): `𝒜_k(-(𝓑_k + 𝒞 + A_χ)) diag(u⁻¹) =
diag(ω⁻¹) 𝒜_k(-(𝒯 + A_χ))`, the barred form of `blockAverageUnits_chamberStepBlockPhase`. -/
theorem blockAverageUnits_inv_chamberStepBlockPhase (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    {s : Type*} [Fintype s] [DecidableEq s] (h : L ^ k * (L * N) = L ^ (k + 1) * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    blockAverageUnits (s := s) (torusBlockIndex L N)
        (fun e ↦ (chamberStepBlockPhase L k N q αχ A' C' e)⁻¹) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × s ↦ (((chamberUnitGaugePhase L k N q
          (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1)⁻¹ : ℂˣ) : ℂ)) =
      diagonal (fun a : (Fin 3 → ZMod N) × s ↦
          (((chamberStepOutgoingPhase L k N q A' a.1)⁻¹ : ℂˣ) : ℂ)) *
        blockAverageUnits (s := s) (torusBlockIndex L N) (fun e ↦
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ) e)⁻¹) := by
  rw [chamberStepBlockPhase, chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient L N k rfl h,
    sub_add_eq_add_sub, sub_add_eq_add_sub]
  exact blockAverageUnits_inv_chamberBlockPhase_sub_gradient L k N q _ _

/-- **The step averages in the form of the change of variables**: `ω⁻¹ 𝒜_k(𝓑_k + 𝒞 + A_χ) u =
𝒜_k(𝒯 + A_χ)` (`blockAverageUnits_chamberStepBlockPhase`). -/
theorem diagonal_mul_blockAverageUnits_chamberStepBlockPhase (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {s : Type*} [Fintype s] [DecidableEq s] (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    (diagonal fun a : (Fin 3 → ZMod N) × s ↦
      (((chamberStepOutgoingPhase L k N q A' a.1)⁻¹ : ℂˣ) : ℂ)) *
      blockAverageUnits (s := s) (torusBlockIndex L N) (chamberStepBlockPhase L k N q αχ A' C') *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × s ↦ (chamberUnitGaugePhase L k N
          q (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1 : ℂ)) =
      blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)) := by
  rw [Matrix.mul_assoc, blockAverageUnits_chamberStepBlockPhase L k N h q αχ A' C',
    ← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp only [Units.inv_mul, diagonal_one, Matrix.one_mul]

/-- **The barred step averages in the form of the change of variables**: `ω 𝒜_k(-(𝓑_k + 𝒞 +
A_χ)) u⁻¹ = 𝒜_k(-(𝒯 + A_χ))`. -/
theorem diagonal_mul_blockAverageUnits_inv_chamberStepBlockPhase (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {s : Type*} [Fintype s] [DecidableEq s] (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    (diagonal fun a : (Fin 3 → ZMod N) × s ↦ (chamberStepOutgoingPhase L k N q A' a.1 : ℂ)) *
      blockAverageUnits (s := s) (torusBlockIndex L N)
        (fun e ↦ (chamberStepBlockPhase L k N q αχ A' C' e)⁻¹) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × s ↦ (((chamberUnitGaugePhase L k N q
          (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1)⁻¹ : ℂˣ) : ℂ)) =
      blockAverageUnits (s := s) (torusBlockIndex L N) (fun e ↦
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ) e)⁻¹) := by
  rw [Matrix.mul_assoc, blockAverageUnits_inv_chamberStepBlockPhase L k N h q αχ A' C',
    ← Matrix.mul_assoc, diagonal_mul_diagonal]
  simp only [Units.mul_inv, diagonal_one, Matrix.one_mul]

/-- **The change of variables of the step at the density level** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798; eq:rg-step-block-transformation
l.10666–10682): at the step data (level-`k` torus `(ℤ/L^k (L N))³`, blocks `torusBlockIndex L N`,
`b_L = 1/L`, the outgoing phases `e^{i e_k ω_k(A')}` at the `L`-spaced sites), `T_k^x` of the
input densities at the photon block fields `A_k(ζ)` equals the block transformation with the
gauge-free averages `𝒜_k(±(𝒯 + A_χ))`, `𝒯 = 𝒜 + 𝒞`, `𝒜 = L^{1/2} H_{k+1}^ph A'`, the unphased
outgoing fields `L⁻¹ Ψ'`, `L⁻¹ Ψ̄'`, of the densities at the photon connection `𝒜 + 𝒵(ζ)`,
`𝒵(ζ) = H_k^ph Sq_k ζ` ("Gauge covariance of the activity and invariance of the mass pairing
consequently turn its first connection argument `𝒜 + 𝒵 - dω_k` into `𝒜 + 𝒵`. The same change
removes the gauge from the block Gaussian factor."). The operator part (`D_k`, the averages, the
Berezin invariance) is proved here. REDUCTION on `hV`: the gauge identity of the evaluated
interaction `I_k^x[m, 𝓔](𝒜 + 𝒵 - ∇ω_k, 𝒞) ↦ I_k^x[m, 𝓔](𝒜 + 𝒵, 𝒞)` under `Ψ ↦ u Ψ`,
`Ψ̄ ↦ u⁻¹ Ψ̄` (owed: gauge covariance of `H_k` (`meanFieldC_chamber_sub_gradient`), of `H̄_k`, of
the Hölder quotients, of the mass pairing and of the activity on the domain, route step A2d). -/
theorem stepTransform_chamberInputDensity_eq_blockTransform (ρ μk : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (cube : ChamberSite (L ^ k * (L * N)) → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) (p₀ : ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hV : ∀ ζ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N → ℝ,
      map (pairMap (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (chamberUnitGaugePhase L k N q
            (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1 : ℂ))
          (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
            (((chamberUnitGaugePhase L k N q
              (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1)⁻¹ : ℂˣ) :
                ℂ)))
        (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) -
              fun l ↦ (gradient (Pi.single · 1)
                (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) l : ℂ))
          (connectionScale L (L ^ k) N (C', 0)).1) =
      chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
        ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))
        (connectionScale L (L ^ k) N (C', 0)).1) :
    stepTransform (s := Fin 2 ⊕ Fin 2) 1 p₀ (torusBlockIndex L N)
        (chamberStepBlockPhase L k N q αχ A' C') (1 / L) L (chamberStepOutgoingPhase L k N q A')
        (fun ζ ↦ chamberInputDensity ρ μk L k (L * N) sc rfl cube q α αχ εv m Pol 𝔓 𝓔 h𝓔
          (chamberBlockField L N k bE A' ζ) (connectionScale L (L ^ k) N (C', 0)).1) =
      WeightedEven.blockTransform 1 1 1
        (Measure.pi fun _ : (Fin 3 → ZMod N) × κb ⊕ NoncentralFace (Fin 3) L N ↦
          ProbabilityTheory.gaussianReal 0 1) (Set.univ.pi fun _ ↦ Set.Icc (-p₀) p₀)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2) (torusBlockIndex L N) fun e ↦
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' + (connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ) e)⁻¹)
        ((((1 : ℝ) / L : ℝ) : ℂ) * (L : ℂ) ^ 3)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 0)) 1)
        (fun z ↦ (L : ℂ)⁻¹ • Pi.single (toLex (z, 1)) 1)
        (fun ζ ↦ inputDensityAt (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk εv (L * N)
          (∑ X ∈ Pol, 𝔓 X (connectionScale L (L ^ k) N (C', 0)).1)
          (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αχ))
          (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
              (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ) +
                (connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ))
          ⟨chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
            ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
              chamberPhotonField L k (L * N) rfl (chamberBlockFluctuation L N k bE ζ))
            (connectionScale L (L ^ k) N (C', 0)).1,
            chamberStepInteraction_mem_even ρ μk L k (L * N) sc rfl cube q α αχ m Pol h𝓔 _ _⟩) := by
  have hQ := diagonal_mul_blockAverageUnits_chamberStepBlockPhase L k N (s := Fin 2 ⊕ Fin 2) h q
    αχ A' C'
  have hQb := diagonal_mul_blockAverageUnits_inv_chamberStepBlockPhase L k N
    (s := Fin 2 ⊕ Fin 2) h q αχ A' C'
  rw [stepTransform, WeightedEven.blockTransform, WeightedEven.blockTransform]
  refine congrArg (HSMul.hSMul (1 : ℂ)) (congrArg (MeasureTheory.integral _)
    (funext fun ζ ↦ ?_))
  exact blockIntegral_chamberInputDensity_of_eq_sub_gradient ρ μk L k N sc cube q α αχ εv m Pol 𝔓
    𝓔 h𝓔 _ _ _ _ (chamberPhotonField_chamberBlockField_eq_sub_gradient L N k bE rfl h A' ζ) _ _ _ _
    _ _ _ hQ hQb (hV ζ)

/-- **Witness of the premise `hV`** (a nonzero activity, every gauge, every character): for the
scalar activity `𝓔 = 1` on every polymer and the mass `0`, the evaluated interaction is the scalar
`#Pol` at every photon connection, so it is unchanged by every gauge `Ψ ↦ u Ψ`, `Ψ̄ ↦ u⁻¹ Ψ̄`
(`exists_ne_zero_even_chamberActivity` is this family). -/
theorem map_pairMap_chamberStepInteraction_one (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] {T : ℕ} [NeZero T] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (hT : T = L ^ k * N) (cube : ChamberSite T → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (Pol : Finset (Finset Cb))
    (u : (Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2) → ℂˣ)
    (P P' C : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    map (pairMap (diagonal fun a ↦ (u a : ℂ)) (diagonal fun a ↦ (((u a)⁻¹ : ℂˣ) : ℂ)))
        (chamberStepInteraction ρ μk L k N sc hT cube q α αχ 0 Pol (fun _ _ ↦ 1) P C) =
      chamberStepInteraction ρ μk L k N sc hT cube q α αχ 0 Pol (fun _ _ ↦ 1) P' C := by
  simp only [chamberStepInteraction_zero_eq_sum_map, map_sum, map_one]

end ChamberGauge

end AbelianGauge
