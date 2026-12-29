/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Complex.SchwarzReflection
public import GibbsMeasure.Model.LatticeGauge.LargeField.Reality
public import GibbsMeasure.Model.LatticeGauge.SmallFieldStep

/-!
# The complete exponent on pairs is Schwarz-symmetric and real at `(U, 0)`

The large-field operation of T. Bałaban, CMP 122 (1989) 355, (1.71), p. 380, integrates `exp` of
the complete exponent at an analytic exterior pair, and needs it real at the pairs `(U, 0)` of a
real configuration and the zero current. This file proves that from Schwarz reflection of the
local terms (`EffectiveActionData.IsSchwarzAt`; register row W118-7).

* `unitsConjHom`: the involution `u ↦ (u^⋆)⁻¹` of `Aˣ` is a group homomorphism; it preserves
  the complexification `G^c` of a closed subgroup of the unitary group
  (`unitsConjHom_mem_complexification`), commutes with plaquette holonomies
  (`plaquetteHolonomy_unitsConjHom`), and `configPairConj` applies it linkwise.
* `pairPlaquetteAction fC 𝐔`: the holomorphic plaquette action `∑_p fC(𝐔(∂p))` of an energy
  `fC` on `Aˣ` with `fC((u^⋆)⁻¹) = conj (fC u)`; it is Schwarz-symmetric
  (`isSchwarzOn_pairPlaquetteAction`). For `SU(n)`, `matrixWilsonEnergyC` is
  `1 - (tr u + tr u⁻¹) / (2n)` (`matrixWilsonEnergyC_unitsConjHom`), which equals the normalised
  Wilson energy on unitaries (`matrixWilsonEnergyC_toUnits`).
* `EffectiveActionData.pairAction`: the exponent CMP 109 (1.6) on multi-level pairs `Q j`, the
  terms of level `j + 1` evaluated at `Q (j + 1)`. **Theorem** (`isSchwarzOn_pairAction`): if
  the terms are Schwarz-symmetric at every level, the exponent is Schwarz-symmetric on the
  multi-level pairs in the domains; it is real at `(U, 0)` (`im_pairAction_zeroCurrent`) and at
  the physical pairs, where it is the effective action (`pairAction_realPair`).

**Along the recursion.** The step of the renormalisation group is built from constrained
integrations (`IsSchwarzOn.log_integral_mul_exp`, the operation `𝐓`), real cutoffs and
equivariant changes of variables (`IsSchwarzOn.ofReal_mul`, `IsSchwarzOn.comp`,
`apply_eq_of_unique_solution`, the preparation), normalised resamplings
(`IsSchwarzOn.log_integral_mul_exp_div`, the operation `𝐑`), localisation series and limits
(`IsSchwarzOn.tsum`, `IsSchwarzOn.of_tendsto`). Each preserves Schwarz symmetry, so along the
recursion every exponent is Schwarz-symmetric (`IsSchwarzOn.of_recursion`) and real at the
fixed points. The step constructors themselves are not formalized (the construction is not in
Lean); a constructor built from these operations preserves `IsSchwarzAt`.

**`IsSchwarzAt` is not implied by the inductive class**: the analytic extensions of the local
terms off the physical pairs are arbitrary, and a term can vanish on the physical graph and be
imaginary at `(U, 0)` (research notes RS4 §1.2, RS12 `notes_schwarz.md` §0). The hypothesis `hD`
of `isSchwarzOn_pairAction` is discharged by completing the data
(`EffectiveActionData.isSchwarzAt_schwarzCompletion` in `LargeField.SchwarzCompletion`), which
keeps the class, its constants and the physical action.
-/

@[expose] public section

open Complex Finset
open scoped ComplexConjugate

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The involution of `Aˣ` -/

/-- **The involution `u ↦ (u^⋆)⁻¹` of the units**, a group homomorphism. -/
def unitsConjHom : Aˣ →* Aˣ where
  toFun u := (star u)⁻¹
  map_one' := by simp
  map_mul' u v := by rw [star_mul, mul_inv_rev]

theorem unitsConjHom_apply (u : Aˣ) : unitsConjHom u = (star u)⁻¹ :=
  rfl

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **`G^c` is stable under `u ↦ (u^⋆)⁻¹`**: the involution fixes `G` and maps `exp z` to
`exp (-z^⋆)`, `-z^⋆ ∈ 𝔤^c` (`Unitary.star_mem_complexLieAlgebra`). -/
theorem unitsConjHom_mem_complexification {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {u : Aˣ} (hu : u ∈ Unitary.complexification G hG) :
    unitsConjHom u ∈ Unitary.complexification G hG := by
  suffices h : Unitary.complexification G hG ≤
      (Unitary.complexification G hG).comap unitsConjHom from h hu
  refine (Subgroup.closure_le _).2 ?_
  rintro _ (⟨g, hg, rfl⟩ | ⟨z, hz, rfl⟩)
  · have : unitsConjHom (Unitary.toUnits g) = Unitary.toUnits g := by
      ext
      simp [unitsConjHom_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
    simp only [Subgroup.coe_comap, Set.mem_preimage, this]
    exact Unitary.toUnits_mem_complexification hg
  · have : unitsConjHom (Subgroup.isUnit_exp_real z).unit =
        (Subgroup.isUnit_exp_real (-star z)).unit := by
      rw [unitsConjHom_apply]
      refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
      have h := exp_neg_mul_exp_cstar (-star z)
      rw [neg_neg] at h
      simpa [Units.coe_star, NormedSpace.star_exp] using h
    simp only [Subgroup.coe_comap, Set.mem_preimage, this]
    exact Unitary.exp_mem_complexification (neg_mem (Unitary.star_mem_complexLieAlgebra hz))

theorem configPairConj_eq (P : ConfigPair X ι A) :
    configPairConj P = (unitsConjHom ∘ P.1, star ∘ P.2) :=
  rfl

/-- **The involution commutes with plaquette holonomies.** -/
theorem plaquetteHolonomy_unitsConjHom [AddGroup X] [LT ι] (e : ι → X)
    (U : LatticeLink X ι → Aˣ) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (unitsConjHom ∘ U) p = unitsConjHom (plaquetteHolonomy e U p) := by
  simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply, map_mul, map_inv]

/-! ### The holomorphic plaquette action -/

section Plaquette

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n : ℕ} [NeZero n]

/-- **The holomorphic plaquette action** `∑_p fC(𝐔(∂p))` of a complexified configuration. -/
noncomputable def pairPlaquetteAction (fC : Aˣ → ℂ) (U : LatticeLink (ι → ZMod n) ι → Aˣ) :
    ℂ :=
  ∑ p : LatticePlaquette (ι → ZMod n) ι, fC (plaquetteHolonomy (Pi.single · 1) U p)

/-- **The holomorphic plaquette action is Schwarz-symmetric** when the energy is. -/
theorem pairPlaquetteAction_unitsConjHom {fC : Aˣ → ℂ}
    (hfC : ∀ u, fC (unitsConjHom u) = conj (fC u)) (U : LatticeLink (ι → ZMod n) ι → Aˣ) :
    pairPlaquetteAction fC (unitsConjHom ∘ U) = conj (pairPlaquetteAction fC U) := by
  simp only [pairPlaquetteAction, map_sum, plaquetteHolonomy_unitsConjHom, hfC]

/-- **On unitary configurations the holomorphic plaquette action is the plaquette action.** -/
theorem pairPlaquetteAction_toUnits {fC : Aˣ → ℂ} {f : unitary A → ℝ}
    (hf : ∀ u : unitary A, fC (Unitary.toUnits u) = f u)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    pairPlaquetteAction fC (Unitary.toUnits ∘ U) =
      (EffectiveActionData.plaquetteAction f U : ℂ) := by
  simp only [pairPlaquetteAction, EffectiveActionData.plaquetteAction, ofReal_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← hf]
  congr 1
  simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply, map_mul, map_inv]

end Plaquette

/-! ### The Wilson energy of `SU(n)` on units -/

section Matrix

variable {m : Type*} [Fintype m] [DecidableEq m]

open scoped Matrix.Norms.L2Operator

/-- **The holomorphic Wilson energy** `1 - (tr u + tr u⁻¹) / (2n)` on `GL(n, ℂ)`. -/
noncomputable def matrixWilsonEnergyC (u : (Matrix m m ℂ)ˣ) : ℂ :=
  1 - (Fintype.card m : ℂ)⁻¹ * ((u : Matrix m m ℂ).trace + ((u⁻¹ : (Matrix m m ℂ)ˣ) :
    Matrix m m ℂ).trace) / 2

/-- **The holomorphic Wilson energy is Schwarz-symmetric.** -/
theorem matrixWilsonEnergyC_unitsConjHom (u : (Matrix m m ℂ)ˣ) :
    matrixWilsonEnergyC (unitsConjHom u) = conj (matrixWilsonEnergyC u) := by
  have h1 : ((unitsConjHom u : (Matrix m m ℂ)ˣ) : Matrix m m ℂ).trace =
      conj (((u⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ).trace) := by
    rw [unitsConjHom_apply, Units.coe_star_inv, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose]
    rfl
  have h2 : (((unitsConjHom u)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ).trace =
      conj ((u : Matrix m m ℂ).trace) := by
    rw [unitsConjHom_apply, inv_inv, Units.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.trace_conjTranspose]
    rfl
  simp only [matrixWilsonEnergyC, h1, h2, map_sub, map_one, map_mul, map_div₀, map_add,
    map_inv₀, map_natCast, map_ofNat]
  ring

/-- **On unitaries the holomorphic Wilson energy is the normalised Wilson energy.** -/
theorem matrixWilsonEnergyC_toUnits (u : unitary (Matrix m m ℂ)) :
    matrixWilsonEnergyC (Unitary.toUnits u) = (normalizedWilsonEnergy m u : ℂ) := by
  have hinv : (((Unitary.toUnits u)⁻¹ : (Matrix m m ℂ)ˣ) : Matrix m m ℂ).trace =
      conj ((u : Matrix m m ℂ).trace) := by
    change ((star u : unitary (Matrix m m ℂ)) : Matrix m m ℂ).trace = _
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    rfl
  have h0 : ((Unitary.toUnits u : (Matrix m m ℂ)ˣ) : Matrix m m ℂ) = u := rfl
  simp only [matrixWilsonEnergyC, normalizedWilsonEnergy, hinv, h0, add_conj]
  have hc : (Fintype.card m : ℂ)⁻¹ = (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, re_ofReal_mul]
  push_cast
  ring

end Matrix

/-! ### The exponent on multi-level pairs -/

namespace EffectiveActionData

variable [Fintype ι] [DecidableEq ι] [LinearOrder ι] {n M L : ℕ} [NeZero n]
  (D : EffectiveActionData ι A n M L)

/-- **The involution of multi-level pairs**, levelwise. -/
def multiPairConj (Q : ℕ → ConfigPair X ι A) : ℕ → ConfigPair X ι A :=
  fun j ↦ configPairConj (Q j)

variable (proj : A →L[ℂ] A) (fC : Aˣ → ℂ)

/-- **The complete exponent on multi-level pairs** (CMP 109 (1.6), complexified): the Wilson part
at the configuration `(Q 0).1`, the terms of level `j + 1` at the pair `Q (j + 1)`. -/
noncomputable def pairAction (k : ℕ) (Q : ℕ → ConfigPair (ι → ZMod n) ι A) : ℂ :=
  ((-((D.coupling k ^ 2)⁻¹) : ℝ) : ℂ) * pairPlaquetteAction fC (Q 0).1 +
    ∑ j ∈ range k, (((-(D.beta (j + 1) (D.coupling j)) : ℝ) : ℂ) * pairPlaquetteAction fC (Q 0).1 +
      (D.termSum (j + 1) (D.coupling j) (Q (j + 1)) -
        D.termSum (j + 1) (D.coupling j) (realPair n L proj (j + 1) 1)))

/-- **At the physical pairs the complete exponent is the effective action.** -/
theorem pairAction_realPair {f : unitary A → ℝ}
    (hf : ∀ u : unitary A, fC (Unitary.toUnits u) = f u) (k : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    D.pairAction proj fC k (fun j ↦ realPair n L proj j U) = D.action proj f k U := by
  have hW : pairPlaquetteAction fC (realPair n L proj 0 U).1 =
      (plaquetteAction f U : ℂ) := pairPlaquetteAction_toUnits hf U
  simp only [pairAction, action, hW]
  push_cast
  ring

/-- **The multi-level pairs in the domains** of every level `1 ≤ j ≤ k`. -/
def pairDomain (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) →
    Set (ConfigPair (ι → ZMod n) ι A)) (k : ℕ) : Set (ℕ → ConfigPair (ι → ZMod n) ι A) :=
  {Q | ∀ j, 1 ≤ j → j ≤ k → ∀ Xc, IsLocalizationDomain _ Xc → Q j ∈ 𝒰 j Xc}

variable {D proj fC}
variable {𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) →
  Set (ConfigPair (ι → ZMod n) ι A)} {γ : ℝ}

theorem isSchwarzOn_const_of_im_eq_zero {Z : Type*} {Θ : Z → Z} {S : Set Z} {c : ℂ}
    (hc : c.im = 0) : IsSchwarzOn Θ S (fun _ ↦ c) := fun _ _ _ ↦ by
  rw [conj_eq_iff_im.2 hc]

omit [LinearOrder ι] [NeZero n] in
/-- **The term sum of a level is Schwarz-symmetric** on the multi-level pairs in the domains. -/
theorem isSchwarzOn_termSum {k j : ℕ} (hj1 : 1 ≤ j) (hjk : j ≤ k) (hD : D.IsSchwarzAt 𝒰 γ j)
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) γ) :
    IsSchwarzOn multiPairConj (pairDomain 𝒰 k) (fun Q ↦ D.termSum j g (Q j)) :=
  isSchwarzOn_finsum fun Xc ↦ isSchwarzOn_finsum fun hX Q hQ hΘQ ↦
    hD Xc hX g hg (Q j) (hQ j hj1 hjk Xc hX) (hΘQ j hj1 hjk Xc hX)

/-- **The complete exponent is Schwarz-symmetric** (register row W118-7): if the energy is
Schwarz-symmetric, the terms are Schwarz-symmetric at every level `1 ≤ j ≤ k` with couplings in
`[0, γ]`, and the physical pair of `1` lies in the domains, then `pairAction` is
Schwarz-symmetric on the multi-level pairs in the domains. -/
theorem isSchwarzOn_pairAction (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    (hfC : ∀ u, fC (unitsConjHom u) = conj (fC u)) {k : ℕ}
    (hD : ∀ j, 1 ≤ j → j ≤ k → D.IsSchwarzAt 𝒰 γ j)
    (hg : ∀ j < k, D.coupling j ∈ Set.Icc (0 : ℝ) γ)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j 1) :
    IsSchwarzOn multiPairConj (pairDomain 𝒰 k) (D.pairAction proj fC k) := by
  have hW : IsSchwarzOn multiPairConj (pairDomain 𝒰 k)
      (fun Q ↦ pairPlaquetteAction fC (Q 0).1) := fun Q _ _ ↦
    pairPlaquetteAction_unitsConjHom hfC (Q 0).1
  refine (hW.ofReal_mul (χ := fun _ ↦ -((D.coupling k ^ 2)⁻¹)) fun _ _ _ ↦ rfl).add ?_
  refine isSchwarzOn_sum _ fun j hj ↦ ?_
  have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
  refine (hW.ofReal_mul (χ := fun _ ↦ -(D.beta (j + 1) (D.coupling j))) fun _ _ _ ↦ rfl).add
    ((isSchwarzOn_termSum (by omega) hjk (hD _ (by omega) hjk) (hg j (by omega))).sub
      (isSchwarzOn_const_of_im_eq_zero ?_))
  exact im_termSum_eq_zero hproj (hD _ (by omega) hjk) (hg j (by omega)) (h1 _ (by omega) hjk)

/-- **The complete exponent is real at `(U, 0)`** (Y-B12, the real-positivity invariant): under
the hypotheses of `isSchwarzOn_pairAction`, if the pairs `(U, 0)` of a unitary configuration and
the zero current lie in the domains, the exponent there is real, so that its exponential is a
positive real number. -/
theorem im_pairAction_zeroCurrent (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a))
    (hfC : ∀ u, fC (unitsConjHom u) = conj (fC u)) {k : ℕ}
    (hD : ∀ j, 1 ≤ j → j ≤ k → D.IsSchwarzAt 𝒰 γ j)
    (hg : ∀ j < k, D.coupling j ∈ Set.Icc (0 : ℝ) γ)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j 1)
    {U : LatticeLink (ι → ZMod n) ι → unitary A}
    (hU : ∀ j, 1 ≤ j → j ≤ k → ∀ Xc, IsLocalizationDomain _ Xc →
      ((Unitary.toUnits ∘ U, 0) : ConfigPair (ι → ZMod n) ι A) ∈ 𝒰 j Xc) :
    (D.pairAction proj fC k (fun _ ↦ (Unitary.toUnits ∘ U, 0))).im = 0 :=
  (isSchwarzOn_pairAction hproj hfC hD hg h1).im_eq_zero hU
    (funext fun _ ↦ configPairConj_toUnits U fun _ ↦ IsSelfAdjoint.zero A)

end EffectiveActionData

end LatticeGauge
