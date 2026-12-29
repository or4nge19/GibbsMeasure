/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelZeroStepFirstVertex
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepRelabel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivitySlope

/-!
# The mass slot of the step at level zero

QED3.tex 31a47c5 at `k = 0`: the means of the level-zero block integration are the scaled outgoing
fields, `Ψ^c = ψ'_L`, `Ψ̄^c = ψ̄'_L` (l.10989; eq:rg-step-induced-fields l.10483–10486 with
`H_0 = 1`, "At level zero these maps are identities on the chamber field" l.10501–10502;
eq:rg-step-coarse-scaling l.10467–10472; the scaling `f_L(c, g) = L⁻¹ f(c/L, g)` l.10440–10443),
and "The chamber measure changes by `L³` and each field by `L⁻¹`. Hence
`⟨ψ̄'_L, ψ'_L⟩ = L ⟨ψ̄', ψ'⟩`, giving `m⁺ = L m'`" (l.10863–10866) at `k = 0`, where the mass
form of the level-zero density is `-m ⟨Ψ̄, Ψ⟩^ch` at the chamber measure `1/48`. NEW statements,
the level-zero twins of route step A4 (`map_chamberLegScaling_neg_smul_diagBilin`, which scales
the mass leg form, and `map_meanSubstitution_stepInteraction_chamber`, which needs `1 ≤ k`, `F_∞`
and `K_k` invertible); at level zero there is no leg form: the mass sits in the Gaussian form of
`chamberLevelZeroDensity`, and NO premise is needed.

* `ExteriorAlgebra.map_smul_gaussianForm`,
  `ExteriorAlgebra.map_smul_pairMap_transpose_gaussianForm`: a scalar multiple of a substitution
  scales a quadratic form by the square, and the substitution `c • pairMap Hᵀ H̄ᵀ` sends
  `gaussianForm D` to `gaussianForm ((c c) • H̄ᵀ D H)`.
* `AffineSignedPerm.evalMatrix_mul_diagonal_mul_transpose`: the ordinary-leg contraction of two
  evaluation matrices is `c H̄ᵀ H` (the case `H̄ = 1` is
  `evalMatrix_one_mul_diagonal_mul_transpose`).
* `AbelianGauge.map_pairMap_evalMatrix_neg_smul_diagBilin`: the mass term `-m ν ⟨ψ̄, ψ⟩` of the
  evaluated interaction `stepInteraction` is `gaussianForm ((m ν) • H̄ᵀ H)`.
* `AbelianGauge.terminalFieldMaps_levelZero_eq_barMeanFieldC`: the barred companion of
  `terminalFieldMaps_levelZero_eq_meanFieldC`, `H̄^c = H̄_1` at level zero, no premise.
* `AbelianGauge.meanFieldC_levelZero_step_eq_submatrix`,
  `AbelianGauge.barMeanFieldC_levelZero_step_eq_submatrix` (eq:rg-step-coarse-scaling at `k = 0`,
  `b_L Γ_0 𝒜_0♯ R_L = R_L H_1(B')`): at the step data the field maps `H_1(B')`, `H̄_1(B')` of the
  OUTPUT density on `(ℤ/L L^0 N)³` (charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`) are
  the field maps of the level-zero block integration read at the relabelled fine site.
* `AbelianGauge.smul_pairMap_levelZero_step_single_zero`,
  `AbelianGauge.smul_pairMap_levelZero_step_single_one` (l.10989, `Ψ^c = ψ'_L`,
  `Ψ̄^c = ψ̄'_L`): the outgoing part `L⁻¹ pairMap Hᵀ H̄ᵀ` of the substitution sends the fine
  generator at the relabelled site `R_L a` to `L⁻¹ ∑_z H_1(B')_{az} Ψ'_z` (resp. the barred).
* `AbelianGauge.map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction` (THE MASS
  SLOT, l.10863–10866 at `k = 0`): the means carry the mass form `-m ⟨Ψ̄^c, Ψ^c⟩^ch` at chamber
  measure `1/48` to the evaluated interaction of the OUTPUT density at level one with mass `L m`
  and no activity, `-(L m) ⟨ψ̄', ψ'⟩` at the level-one chamber measure `L⁻³/48`
  (`48⁻¹ L⁻² = L · L⁻³/48`).
* `AbelianGauge.map_gaussianForm_levelZeroFluctuation_eq_add_chamberStepInteraction` (the split of
  eq:rg-step-first-exponent l.10979–10988 with l.12802–12806 at `k = 0`): the fluctuation exponent
  at the substituted fields is `V_0^x` — the evaluated first vertices plus the mass difference
  `-m (⟨Ψ̄^f, Ψ^f⟩^ch - ⟨Ψ̄^c, Ψ^c⟩^ch)` — plus the `W`-free, `ζ`-free mass slot.

NOT STATED here (weaker than the print, said first): `h𝒴₀` (`ev ∑_Y F_0(Y) = V_0^x` for lane C9's
`levelZeroFiniteActivity`), the evaluation of its leg generators, `hFb₀` and the level-zero log
identity; `(EX₀)`, `(IN₀)` and the clause `0 ≤ ε^{v,+} - L³ ε^v ≤ L³ q⁷` (l.12739–12741).

## References

* QED3.tex 31a47c5: l.10440–10443, l.10467–10502, l.10855–10866, l.10979–10995, l.12802–12806.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra

namespace ExteriorAlgebra

section Scalar

variable {R κ M : Type*} [CommRing R] [Fintype κ] [LinearOrder κ] [AddCommGroup M] [Module R M]

/-- **A scalar multiple of a substitution scales a quadratic form by the square**:
`(c f)_* (-ψ̄ D ψ) = c² f_* (-ψ̄ D ψ)` for every linear map `f` of the generators. -/
theorem map_smul_gaussianForm (f : (κ ×ₗ Fin 2 → R) →ₗ[R] M) (c : R) (D : Matrix κ κ R) :
    map (c • f) (gaussianForm D) = (c * c) • map f (gaussianForm D) := by
  simp only [gaussianForm, map_neg, map_sum, map_smul, map_mul, map_apply_ι,
    LinearMap.smul_apply, smul_mul_smul_comm, smul_neg, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact smul_comm _ _ _

variable {κ' : Type*} [Fintype κ'] [LinearOrder κ']

/-- **A quadratic form at scaled means**: `(c • pairMap Hᵀ H̄ᵀ)_* gaussianForm D =
gaussianForm ((c c) • H̄ᵀ D H)`, i.e. `-⟨c H̄ Ψ̄', D c H Ψ'⟩ = -c² ⟨Ψ̄', H̄ᵀ D H Ψ'⟩`. -/
theorem map_smul_pairMap_transpose_gaussianForm (H Hb : Matrix κ κ' R) (c : R)
    (D : Matrix κ κ R) :
    map (c • pairMap Hᵀ Hbᵀ) (gaussianForm D) = gaussianForm ((c * c) • (Hbᵀ * D * H)) := by
  rw [map_smul_gaussianForm, map_pairMap_gaussianForm, transpose_transpose, gaussianForm_smul]

end Scalar

end ExteriorAlgebra

namespace AffineSignedPerm

/-- **The ordinary-leg contraction of two evaluation matrices**: for `W̄ = evalMatrix H̄ δ̄`,
`W = evalMatrix H δ` and the diagonal `D` with `c` on the ordinary legs and `0` on the pair legs,
`W̄ D Wᵀ = c H̄ᵀ H` (at every decidable equality of the legs). The case `H̄ = 1` is
`evalMatrix_one_mul_diagonal_mul_transpose`. -/
theorem evalMatrix_mul_diagonal_mul_transpose {C Q V : Type*} [Fintype C] [Fintype Q]
    {dQ : DecidableEq (C ⊕ Q)} (H Hb : Matrix C V ℂ) (δ δb : Matrix Q C ℂ) (c : ℂ) :
    evalMatrix Hb δb * diagonal (Sum.elim (fun _ : C ↦ c) 0) * (evalMatrix H δ)ᵀ =
      c • (Hbᵀ * H) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Finset.mul_sum]
  simp only [mul_diagonal, transpose_apply, evalMatrix_apply_inl, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, mul_zero, zero_mul, sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

/-- **The mass term of an evaluated interaction is a Gaussian form** (`stepInteraction`,
[NL1, eq:rg-step-interaction-action]): evaluating the ordinary legs at `ψ = H Ψ`, `ψ̄ = H̄ Ψ̄`
(the pair legs do not enter), `-m ν ∑_x ∑_β ψ̄_β(x) ψ_β(x)` is `gaussianForm ((m ν) • H̄ᵀ H)`. -/
theorem map_pairMap_evalMatrix_neg_smul_diagBilin {V s Q P C : Type*} [Fintype V] [Fintype s]
    [DecidableEq s] [Fintype Q] [LinearOrder ((V × s) ⊕ Q)] [Fintype P] [LinearOrder P]
    [DecidableEq C] [Fintype C] (cube : V → C) (H Hb : Matrix (V × s) P ℂ)
    (δ δb : Matrix Q (V × s) ℂ) (m : ℂ) (ν : ℝ) :
    ExteriorAlgebra.map (pairMap (evalMatrix H δ) (evalMatrix Hb δb))
        (-(m • diagBilin cube (fun a ↦ (toLex (Sum.inl a, 0) : ((V × s) ⊕ Q) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν 1 univ)) =
      gaussianForm ((m * (ν : ℂ)) • (Hbᵀ * H)) := by
  rw [diagBilin_one_univ_eq_neg_gaussianForm, smul_neg, neg_neg, ← gaussianForm_smul,
    map_pairMap_gaussianForm, Matrix.mul_smul, Matrix.smul_mul,
    evalMatrix_mul_diagonal_mul_transpose, smul_smul]

section LevelZero

variable (L : ℕ) [NeZero L] (N : ℕ) [NeZero N]

/-- **The barred mean field of the step at level zero** (QED3.tex 31a47c5 eq:rg-step-mean-fields
l.10477–10480 and eq:rg-step-induced-fields l.10483–10486 at `k = 0`, barred, with `H̄_0 = 1`):
on the level-zero torus, for every complex connection `B`, the field map of the transposed
`D_0(B)ᵀ` with the reversed block phases is the level-one barred mean field `H̄_1(B)`
(`barMeanFieldC`). A THEOREM WITHOUT PREMISE, the barred companion of
`terminalFieldMaps_levelZero_eq_meanFieldC` (the `k ≥ 1` twin
`barMeanFieldC_mul_terminalFieldMaps_chamber` needs `1 ≤ k`, `F_∞` and `K_k` invertible). -/
theorem terminalFieldMaps_levelZero_eq_barMeanFieldC {s : Type*} [DecidableEq s] [Fintype s]
    {T : ℕ} [NeZero T] (hL : 1 < L) (h₀ : T = L * N) (hT : T = L ^ 0 * (L * N))
    (h : T = L ^ (0 + 1) * N) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ μ q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)) =
      barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (0 + 1) q B) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hM : barMeanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast h x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L (0 + 1)) (L * μ) (linkPhaseC q B) (chamberSitePhase L (0 + 1) q B) =
      ChamberDirac.terminalFieldMaps (((L : ℝ) : ℂ) •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1)ᵀ)
        (blockAverageUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := s) (fun v : ChamberSite T ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        ((L : ℝ) * (1 / (L : ℝ))) := by
    have hR : (((((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ : ℝ) : ℂ))⁻¹ •
        ∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (((L : ℝ) * μ : ℝ) : ℂ) • 1 = ((L : ℝ) : ℂ) •
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast T) γ w ρ (linkPhaseC q B) i +
          (μ : ℂ) • 1) := by
      rw [show ((L ^ (0 + 1) : ℕ) : ℝ) = (L : ℝ) by rw [zero_add, pow_one], Complex.ofReal_inv,
        inv_inv, smul_add, smul_smul, Complex.ofReal_mul]
    have hb : blockPenaltyCoeff (L : ℝ) (0 + 1) = (L : ℝ) * (1 / (L : ℝ)) := by
      rw [zero_add, blockPenaltyCoeff_one (by exact_mod_cast hL.ne'), mul_one_div_cancel hL0]
    unfold barMeanFieldC
    rw [hR, hb, Matrix.transpose_smul]
    congr 1
    · simp only [torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h,
        chamberSitePhase_zero_add_one_siteCast L N hT h₀ q B]
    · simp only [torusBlockIndex_pow_zero_add_one_siteCast L N h₀ h,
        chamberSitePhase_zero_add_one_siteCast L N hT h₀ q B]
  rw [hM, ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ hL0]

/-- **The level-one field map of the output density is the field map of the level-zero block
integration at the relabelled site** (QED3.tex 31a47c5 eq:rg-step-coarse-scaling l.10467–10472
at `k = 0`, `b_L H_0 Γ_0 𝒜_0♯ R_L = R_L H_1(B')` with `H_0 = 1`, l.10501–10502): at the step
data `B = L^{1/2} H_1^ph A' + 𝒞'_L + A_χ` on `T₀ = L^0 (L N)` (bound by `hB`), the mean field
`H_1(B')` of the OUTPUT density on `(ℤ/L L^0 N)³` (charge `L^{1/2} q`, connection
`H_1^ph A' + 𝒞' + A_{χ'}`, `α_χ' = L^{-1/2} α_χ`, mass `L μ`) is `b_L F_0(B)⁻¹ 𝒜_0♯(B)` read at
the fine site `siteCast e`. A THEOREM WITHOUT PREMISE (`terminalFieldMaps_levelZero_eq_meanFieldC`
and `meanFieldC_step` at `k = 0`). -/
theorem meanFieldC_levelZero_step_eq_submatrix (hL : 1 < L) (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ) :
    meanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) ((L : ℝ) * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ))).submatrix (fun a ↦ ((siteCast e a.1.1, a.1.2), a.2)) id := by
  subst hB
  rw [terminalFieldMaps_levelZero_eq_meanFieldC L N hL h₀ rfl h]
  exact meanFieldC_step L 0 N (0 + 1) hT' h e chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) ((L : ℝ) * μ) q αχ A' C'

/-- **The barred level-one field map of the output density at the relabelled site** (QED3.tex
31a47c5 eq:rg-step-coarse-scaling l.10467–10472 and eq:rg-step-induced-fields l.10483–10486 at
`k = 0`, barred): at the step data, `H̄_1(B')` of the OUTPUT density is the barred field map of
the level-zero block integration (transposed `D_0(B)ᵀ`, reversed block phases) read at the fine
site `siteCast e`. A THEOREM WITHOUT PREMISE. -/
theorem barMeanFieldC_levelZero_step_eq_submatrix (hL : 1 < L) (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ) :
    barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) ((L : ℝ) * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ))).submatrix (fun a ↦ ((siteCast e a.1.1, a.1.2), a.2)) id := by
  subst hB
  rw [terminalFieldMaps_levelZero_eq_barMeanFieldC L N hL h₀ rfl h]
  exact barMeanFieldC_step L 0 N (0 + 1) hT' h e chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (0 + 1)) ((L : ℝ) * μ) q αχ A' C'

/-- **`Ψ^c = ψ'_L` at level zero** (QED3.tex 31a47c5 l.10989, "Here `Ψ^c = ψ'_L`"; the means
eq:rg-step-mean-fields l.10477–10480 and eq:rg-step-induced-fields l.10483–10486 at `k = 0`, the
scaling `f_L(c, g) = L⁻¹ f(c/L, g)` l.10440–10443): the outgoing part `L⁻¹ pairMap Hᵀ H̄ᵀ` of the
substitution of the level-zero block integration (`val_blockIntegral_chamberLevelZeroDensity`,
`H = b_L F_0⁻¹ 𝒜_0♯` at the step data) sends the fine generator `Ψ` at the relabelled site
`siteCast e a` to `L⁻¹ ∑_z H_1(B')_{az} Ψ'_z`, the outgoing field `ψ' = H_1(B') Ψ'` of the OUTPUT
density scaled by `L⁻¹`, for every barred matrix `H̄`. -/
theorem smul_pairMap_levelZero_step_single_zero (hL : 1 < L) (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (Hb : Matrix (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ)
    (a : ChamberSite (L * L ^ 0 * N) × (Fin 2 ⊕ Fin 2)) :
    ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ Hbᵀ) (Pi.single (toLex (((siteCast e a.1.1, a.1.2), a.2), 0)) 1) =
      (L : ℂ)⁻¹ • ∑ z, meanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) ((L : ℝ) * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) a z •
          Pi.single (toLex (z, 0)) 1 := by
  rw [LinearMap.smul_apply, pairMap_single_zero,
    meanFieldC_levelZero_step_eq_submatrix L N hL ρ μ q αχ A' C' h₀ h hT' e B hB]
  refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
  exact congrArg₂ (· • ·) rfl (by congr; exact Subsingleton.elim _ _)

/-- **`Ψ̄^c = ψ̄'_L` at level zero** (QED3.tex 31a47c5 l.10989, "`Ψ̄^c = ψ̄'_L`"; barred
eq:rg-step-induced-fields l.10483–10486 at `k = 0`): the same substitution sends the barred fine
generator at `siteCast e a` to `L⁻¹ ∑_z H̄_1(B')_{az} Ψ̄'_z`, for every unbarred matrix `H`. -/
theorem smul_pairMap_levelZero_step_single_one (hL : 1 < L) (ρ μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    (H : Matrix (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ)
    (a : ChamberSite (L * L ^ 0 * N) × (Fin 2 ⊕ Fin 2)) :
    ((L : ℂ)⁻¹ • pairMap Hᵀ (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ) (Pi.single (toLex (((siteCast e a.1.1, a.1.2), a.2), 1)) 1) =
      (L : ℂ)⁻¹ • ∑ z, barMeanFieldC (n := 2) (ZMod.torusCast (L * L ^ 0 * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ (0 + 1)) N (siteCast hT' x)) ((L ^ (0 + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (0 + 1)) ((L : ℝ) * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (0 + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (0 + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (0 + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ 0 * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) a z •
          Pi.single (toLex (z, 1)) 1 := by
  rw [LinearMap.smul_apply, pairMap_single_one,
    barMeanFieldC_levelZero_step_eq_submatrix L N hL ρ μ q αχ A' C' h₀ h hT' e B hB]
  refine congrArg _ (Finset.sum_congr rfl fun z _ ↦ ?_)
  exact congrArg₂ (· • ·) rfl (by congr; exact Subsingleton.elim _ _)

/-- **The mass slot of the step at level zero** (QED3.tex 31a47c5 l.10863–10866 at `k = 0`, "The
chamber measure changes by `L³` and each field by `L⁻¹`. Hence `⟨ψ̄'_L, ψ'_L⟩ = L ⟨ψ̄', ψ'⟩`,
giving `m⁺ = L m'`", with `Ψ^c = ψ'_L` l.10989): at the step data, the means
`L⁻¹ pairMap Hᵀ H̄ᵀ` of the level-zero block integration carry the mass form
`gaussianForm (48⁻¹ m · 1) = -m ⟨Ψ̄, Ψ⟩^ch` (chamber measure `1/48`) to the evaluated interaction
`I_1^x[L m, 0](H_1^ph A', 𝒞')` of the OUTPUT density at level one (`chamberStepInteraction`
at `k = 0 + 1` on `(ℤ/L L^0 N)³`, charge `L^{1/2} q`, character `L^{-1/2} α_χ`, reference mass
`L μ`, mass `L m`, no activity, any polymers and cube map), i.e.
`-m ⟨Ψ̄^c, Ψ^c⟩^ch = -(L m) ⟨ψ̄', ψ'⟩` at the level-one chamber measure `L⁻³/48`. A THEOREM WITHOUT
PREMISE; the level-zero twin of route step A4 (`map_chamberLegScaling_neg_smul_diagBilin`). -/
theorem map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction (hL : 1 < L)
    (ρ μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (sc : ℕ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L * L ^ 0 * N) → Cb) (Pol : Finset (Finset Cb)) :
    ExteriorAlgebra.map ((L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
      (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ)
        (gaussianForm (((48 : ℂ)⁻¹ * m) • 1)) =
      chamberStepInteraction ρ ((L : ℝ) * μ) L (0 + 1) N sc hT' cube
        ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m) Pol
        (fun _ _ ↦ 0) (chamberPhotonField L (0 + 1) N hT' A') C' := by
  have hE : Function.Bijective fun a : ChamberSite (L * L ^ 0 * N) × (Fin 2 ⊕ Fin 2) ↦
      (((siteCast e a.1.1, a.1.2), a.2) : ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) :=
    (((siteCast e).prodCongr (Equiv.refl (SignedPerm (Fin 3)))).prodCongr
      (Equiv.refl (Fin 2 ⊕ Fin 2))).bijective
  have hL0 : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  rw [map_smul_pairMap_transpose_gaussianForm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    smul_smul]
  unfold chamberStepInteraction stepInteraction
  simp only [Finset.sum_const_zero, add_zero]
  rw [map_pairMap_evalMatrix_neg_smul_diagBilin,
    meanFieldC_levelZero_step_eq_submatrix L N hL ρ μ q αχ A' C' h₀ h hT' e B hB,
    barMeanFieldC_levelZero_step_eq_submatrix L N hL ρ μ q αχ A' C' h₀ h hT' e B hB,
    transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ hE, Matrix.submatrix_id_id]
  congr 2
  rw [show ((L ^ (0 + 1) : ℕ) : ℝ) = (L : ℝ) by rw [zero_add, pow_one]]
  push_cast
  field_simp

/-- **The split of the level-zero fluctuation exponent into `V_0^x` and the mass slot** (QED3.tex
31a47c5 eq:rg-step-first-exponent l.10979–10988 with l.10989–10991 and, at `k = 0`, the
polynomial contours l.12802–12806, `I(Ψ^f) - I(Ψ^c)`): at the step data, for every substitution
`σ = σ_W + inr ∘ σ^c` (bound by `hσ`) whose outgoing part is the means
`σ^c = L⁻¹ pairMap Hᵀ H̄ᵀ` of the level-zero block integration (bound by `hσc`; at
`σ_W = inl ∘ pairMap ((48⁻¹ F_0)⁻ᵀ) 1` it is the substitution
of `val_blockIntegral_chamberLevelZeroDensity`) and every evaluation `φ` of the vertex generators
as in `sum_map_firstVertex_levelZero_eq_map_gaussianForm`, the image of the fluctuation exponent
is `V_0^x` — the evaluated first vertices `𝒱_0(Z, □)` at `Z = A + C + A_χ - B` plus the mass
difference `σ_* G_m - (inr ∘ σ^c)_* G_m = -m (⟨Ψ̄^f, Ψ^f⟩^ch - ⟨Ψ̄^c, Ψ^c⟩^ch)`,
`G_m = gaussianForm (48⁻¹ m · 1)` — plus the `W`-free, `ζ`-free mass slot
`inr_* I_1^x[L m, 0](H_1^ph A', 𝒞')` of the OUTPUT density
(`map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction`). -/
theorem map_gaussianForm_levelZeroFluctuation_eq_add_chamberStepInteraction (hL : 1 < L)
    (ρ μ q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (sc : ℕ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ 0 * N)) (Fin 3) → ℂ)
    (h₀ : L ^ 0 * (L * N) = L * N) (h : L ^ 0 * (L * N) = L ^ (0 + 1) * N)
    (hT' : L * L ^ 0 * N = L ^ (0 + 1) * N) (e : L * L ^ 0 * N = L ^ 0 * (L * N))
    (B : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hB : B = (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (0 + 1) N h A' +
      (connectionScale L (L ^ 0) N (C', 0)).1 + chamberSeamField (L ^ 0 * (L * N)) αχ)
    [LinearOrder (ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L * L ^ 0 * N) → Cb) (Pol : Finset (Finset Cb))
    (σ σW : ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
        (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (σc : ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (hσ : σ = σW + LinearMap.inr ℂ ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ σc)
    (hσc : σc = (L : ℂ)⁻¹ • pairMap (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ chamberBlockPhase L 0 N q B (siteCast h₀ v.1))
        (1 / (L : ℝ)))ᵀ
      (ChamberDirac.terminalFieldMaps
        (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1)ᵀ
        (blockAverageUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (blockLiftUnits (s := Fin 2 ⊕ Fin 2)
          (fun v : ChamberSite (L ^ 0 * (L * N)) ↦ torusBlockIndex L N (siteCast h₀ v.1))
          fun v ↦ (chamberBlockPhase L 0 N q B (siteCast h₀ v.1))⁻¹)
        (1 / (L : ℝ)))ᵀ)
    {G : Type*} [LinearOrder G] (ψ ψb χ χb : ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2) → G)
    (φ : (G → ℂ) →ₗ[ℂ] ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
    (A : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N))) (Fin 3) → ℂ)
    (hψ : ∀ a, φ (Pi.single (ψ a) 1) = σ
        (Pi.single (toLex (a, 0)) 1))
    (hψb : ∀ a, φ (Pi.single (ψb a) 1) = σ
        (Pi.single (toLex (a, 1)) 1))
    (hχ : ∀ x β', φ (Pi.single (χ (x, β')) 1) =
      bondPhaseC (ZMod.torusCast (L ^ 0 * (L * N))) (linkPhaseC q B) x (Fin.last (2 + 1)) •
        σ
          (Pi.single (toLex ((chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * N))) x
            (Fin.last (2 + 1)), β'), 0)) 1) -
        σ
          (Pi.single (toLex ((x, β'), 0)) 1))
    (hχb : ∀ x α', φ (Pi.single (χb (x, α')) 1) =
      (bondPhaseC (ZMod.torusCast (L ^ 0 * (L * N))) (linkPhaseC q B) x (Fin.last (2 + 1)))⁻¹ •
        σ
          (Pi.single (toLex ((chamberNeighbor (ZMod.torusCast (L ^ 0 * (L * N))) x
            (Fin.last (2 + 1)), α'), 1)) 1) -
        σ
          (Pi.single (toLex ((x, α'), 1)) 1))
    {Cc : Type*} [Fintype Cc] [DecidableEq Cc] (cubeC : ChamberSite (L ^ 0 * (L * N)) → Cc) :
    ExteriorAlgebra.map σ
      (gaussianForm ((48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2)
        (ZMod.torusCast (L ^ 0 * (L * N))) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField (L ^ 0 * (L * N)) αχ)) i +
          ((μ : ℂ) + m) • 1) -
      (48 : ℂ)⁻¹ • (∑ i, bondDifferenceC (n := 2) (ZMod.torusCast (L ^ 0 * (L * N)))
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ (linkPhaseC q B) i + (μ : ℂ) • 1))) =
    (∑ c : Cc, ExteriorAlgebra.map φ (firstVertex (ZMod.torusCast (L ^ 0 * (L * N)))
        chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ ψ ψb χ χb (48 : ℂ)⁻¹
        (linkPhaseC q ((fun l ↦ (A l : ℂ)) + C + chamberSeamField (L ^ 0 * (L * N)) αχ - B))
        {x | cubeC x = c}) +
      (ExteriorAlgebra.map σ
          (gaussianForm (((48 : ℂ)⁻¹ * m) • 1)) -
        ExteriorAlgebra.map (LinearMap.inr ℂ
          ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) _ ∘ₗ σc)
          (gaussianForm (((48 : ℂ)⁻¹ * m) • 1)))) +
      ExteriorAlgebra.map (LinearMap.inr ℂ
        ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (chamberStepInteraction ρ ((L : ℝ) * μ) L (0 + 1) N sc hT' cube
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m) Pol
          (fun _ _ ↦ 0) (chamberPhotonField L (0 + 1) N hT' A') C') := by
  have hc : ExteriorAlgebra.map (LinearMap.inr ℂ
      ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
      (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ∘ₗ σc)
        (gaussianForm (((48 : ℂ)⁻¹ * m) • 1)) =
      ExteriorAlgebra.map (LinearMap.inr ℂ
        ((ChamberSite (L ^ 0 * (L * N)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)
        (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))
        (chamberStepInteraction ρ ((L : ℝ) * μ) L (0 + 1) N sc hT' cube
          ((L : ℝ) ^ (1 / 2 : ℝ) * q) α ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ) ((L : ℂ) * m) Pol
          (fun _ _ ↦ 0) (chamberPhotonField L (0 + 1) N hT' A') C') := by
    rw [← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply, hσc,
      map_smul_pairMap_gaussianForm_levelZero_eq_chamberStepInteraction L N hL ρ μ q α αχ m sc A'
        C' h₀ h hT' e B hB cube Pol]
  subst hσ
  rw [map_gaussianForm_levelZeroFluctuation_eq_sum_map_firstVertex_add ρ μ q αχ m ψ ψb χ χb φ _
    A C B hψ hψb hχ hχb cubeC, ← hc]
  abel

end LevelZero

end AbelianGauge
