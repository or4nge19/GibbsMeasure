/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.InductiveClass

/-!
# The real structure of effective actions: Schwarz reflection of the local terms

The large-field operation of T. Bałaban, CMP 122 (1989) 355, (1.71), p. 380, integrates
`exp` of the effective action at the pair `(U, 0)` of a real configuration and the **zero**
current, and uses that this exponential is a positive real number. The inductive hypotheses of
CMP 109 (1.7)–(1.19) (`inductiveClass`) identify the local terms with physical values only on
the diagonal `𝐉 = J(U)` (`realPair`); they do not make the terms real at `(U, 0)`. Research note
RS4 §1.2 records an explicit counterperturbation `i ε q_X(𝐔, 𝐉)`, `q_X` vanishing on the diagonal,
which keeps every clause of the class and makes the term non-real at `(U, 0)`; that counterexample
is not formalized here. The missing invariant is **Schwarz reflection**.

* `configPairConj`: the antiholomorphic involution `Θ(𝐔, 𝐉) = ((𝐔^⋆)⁻¹, 𝐉^⋆)` of the pairs
  (`configPairConj_configPairConj`), whose fixed points include every pair `(U, J)` of a unitary
  configuration and a self-adjoint current (`configPairConj_toUnits`).
* `EffectiveActionData.IsSchwarzAt`: `E(Θ P) = conj E(P)` for the terms of level `j` on the
  domains; it implies reality at every fixed point in the domains
  (`IsSchwarzAt.im_term_eq_zero`), in particular at the zero current
  (`IsSchwarzAt.isRealAtZeroCurrent`, `IsRealAtZeroCurrent`) and at the physical pairs, so that
  the effective action is real (`action_im_eq_zero_of_isSchwarzAt`, CMP 109 Theorem 3, "the
  right side is real"). The bare data satisfy it (`bare_isSchwarzAt`).

`IsSchwarzAt` is an invariant the inductive class must carry and the renormalisation step must
preserve (register row W118-7); this file does not add it to `inductiveClass`.
-/

@[expose] public section

open Complex
open scoped ComplexStarModule

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A]

/-! ### The involution of the pairs -/

/-- **The antiholomorphic involution of the pairs** `Θ(𝐔, 𝐉) = ((𝐔^⋆)⁻¹, 𝐉^⋆)`, linkwise; its
fixed points are the unitary configurations with self-adjoint currents. -/
def configPairConj (P : ConfigPair X ι A) : ConfigPair X ι A :=
  (fun l ↦ (star (P.1 l))⁻¹, fun l ↦ star (P.2 l))

theorem configPairConj_configPairConj (P : ConfigPair X ι A) :
    configPairConj (configPairConj P) = P := by
  refine Prod.ext (funext fun l ↦ Units.ext ?_) (funext fun l ↦ star_star _)
  simp only [configPairConj, Units.coe_star_inv, inv_inv, Units.coe_star, star_star]

/-- **Unitary configurations with self-adjoint currents are fixed by `Θ`.** -/
theorem configPairConj_toUnits (U : LatticeLink X ι → unitary A) {J : LatticeLink X ι → A}
    (hJ : ∀ l, IsSelfAdjoint (J l)) :
    configPairConj ((Unitary.toUnits ∘ U, J) : ConfigPair X ι A) = (Unitary.toUnits ∘ U, J) := by
  refine Prod.ext (funext fun l ↦ Units.ext ?_) (funext fun l ↦ (hJ l).star_eq)
  change (((star (Unitary.toUnits (U l)))⁻¹ : Aˣ) : A) = ((U l : unitary A) : A)
  rw [Units.coe_star_inv]
  change star ((star (U l) : unitary A) : A) = (U l : A)
  rw [Unitary.coe_star, star_star]

/-! ### Schwarz reflection of the local terms -/

namespace EffectiveActionData

variable [Fintype ι] [DecidableEq ι] {n M L : ℕ} (D : EffectiveActionData ι A n M L)
  (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount n M L j)) → Set (ConfigPair (ι → ZMod n) ι A))
  (γ : ℝ)

/-- **Schwarz reflection** of the terms of level `j`: `E^{(j)}(X, g, Θ P) = conj E^{(j)}(X, g, P)`
for every localisation domain, every coupling in `[0, γ]` and every pair `P` of the domain whose
reflection is in the domain. -/
def IsSchwarzAt (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ, ∀ P ∈ 𝒰 j Xc,
    configPairConj P ∈ 𝒰 j Xc → D.term j Xc g (configPairConj P) = star (D.term j Xc g P)

/-- **Reality at the zero current** (RS4 (1.6), the weak form): the terms of level `j` are real at
the pairs `(U, 0)` of the domains, `U` a unitary configuration. -/
def IsRealAtZeroCurrent (j : ℕ) : Prop :=
  ∀ Xc, IsLocalizationDomain _ Xc → ∀ g ∈ Set.Icc (0 : ℝ) γ,
    ∀ U : LatticeLink (ι → ZMod n) ι → unitary A,
      ((Unitary.toUnits ∘ U, 0) : ConfigPair (ι → ZMod n) ι A) ∈ 𝒰 j Xc →
        (D.term j Xc g (Unitary.toUnits ∘ U, 0)).im = 0

variable {D 𝒰 γ}

/-- **Schwarz reflection makes the terms real at the fixed points of `Θ`.** -/
theorem IsSchwarzAt.im_term_eq_zero {j : ℕ} (hD : D.IsSchwarzAt 𝒰 γ j)
    {Xc : Finset (ι → ZMod (cubeCount n M L j))} (hX : IsLocalizationDomain _ Xc) {g : ℝ}
    (hg : g ∈ Set.Icc (0 : ℝ) γ) {P : ConfigPair (ι → ZMod n) ι A} (hP : P ∈ 𝒰 j Xc)
    (hfix : configPairConj P = P) : (D.term j Xc g P).im = 0 := by
  have h := hD Xc hX g hg P hP (hfix.symm ▸ hP)
  rw [hfix] at h
  exact conj_eq_iff_im.1 h.symm

/-- **Schwarz reflection gives reality at the zero current.** -/
theorem IsSchwarzAt.isRealAtZeroCurrent {j : ℕ} (hD : D.IsSchwarzAt 𝒰 γ j) :
    D.IsRealAtZeroCurrent 𝒰 γ j := fun _ hX _ hg U hU ↦
  hD.im_term_eq_zero hX hg hU (configPairConj_toUnits U fun _ ↦ IsSelfAdjoint.zero A)

/-- **The bare data are Schwarz-symmetric** (their terms vanish). -/
theorem bare_isSchwarzAt (γ₀ : ℝ) (j : ℕ) :
    (EffectiveActionData.bare ι A n M L γ₀).IsSchwarzAt 𝒰 γ j := fun _ _ _ _ _ _ _ ↦ by
  simp [EffectiveActionData.bare]

/-- **The current of a unitary configuration is self-adjoint** when the projection preserves
self-adjoint elements. -/
theorem isSelfAdjoint_current {proj : A →L[ℂ] A}
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a)) (ξ : ℝ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) (l : LatticeLink (ι → ZMod n) ι) :
    IsSelfAdjoint (current (Pi.single · 1) proj ξ U l) := by
  simp only [current_unitary]
  refine IsSelfAdjoint.smul (IsSelfAdjoint.all _) ?_
  refine isSelfAdjoint_sum _ fun ν _ ↦ isSelfAdjoint_sum _ fun b _ ↦ ?_
  exact hproj _ (ℑ _).2

/-- **The physical pairs are fixed by `Θ`** when the projection preserves self-adjoint elements. -/
theorem configPairConj_realPair {proj : A →L[ℂ] A}
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a)) [NeZero n] (j : ℕ)
    (U : LatticeLink (ι → ZMod n) ι → unitary A) :
    configPairConj (realPair n L proj j U) = realPair n L proj j U :=
  configPairConj_toUnits U fun l ↦ isSelfAdjoint_current hproj _ U l

/-- **The term sums are real at Schwarz-symmetric data** on the admissible physical pairs. -/
theorem im_termSum_eq_zero [NeZero n] {proj : A →L[ℂ] A}
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a)) {j : ℕ} (hD : D.IsSchwarzAt 𝒰 γ j)
    {g : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) γ) {U : LatticeLink (ι → ZMod n) ι → unitary A}
    (hU : IsAdmissibleAt proj 𝒰 j U) : (D.termSum j g (realPair n L proj j U)).im = 0 := by
  refine finsum_induction (fun z : ℂ ↦ z.im = 0) rfl (fun x y hx hy ↦ by simp [hx, hy])
    fun Xc ↦ finsum_induction (fun z : ℂ ↦ z.im = 0) rfl (fun x y hx hy ↦ by simp [hx, hy])
      fun h ↦ hD.im_term_eq_zero h hg (hU Xc h) (configPairConj_realPair hproj j U)

/-- **The effective action of Schwarz-symmetric data is real** (CMP 109 Theorem 3, "the right
side is real"): at every configuration `U` such that the physical pairs of `U` and of `1` lie in
the domains of every level `1 ≤ j ≤ k`, with couplings `g_j ∈ [0, γ]`. -/
theorem action_im_eq_zero_of_isSchwarzAt [LinearOrder ι] [NeZero n] {proj : A →L[ℂ] A}
    (hproj : ∀ a, IsSelfAdjoint a → IsSelfAdjoint (proj a)) (f : unitary A → ℝ) {k : ℕ}
    (hD : ∀ j, 1 ≤ j → j ≤ k → D.IsSchwarzAt 𝒰 γ j)
    (hg : ∀ j < k, D.coupling j ∈ Set.Icc (0 : ℝ) γ)
    {U : LatticeLink (ι → ZMod n) ι → unitary A}
    (hU : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j U)
    (h1 : ∀ j, 1 ≤ j → j ≤ k → IsAdmissibleAt proj 𝒰 j 1) :
    (D.action proj f k U).im = 0 := by
  rw [action, add_im, ofReal_im, zero_add, im_sum]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hjk : j + 1 ≤ k := Finset.mem_range.1 hj
  rw [add_im, ofReal_im, zero_add, sub_im,
    im_termSum_eq_zero hproj (hD _ (by omega) hjk) (hg j (by omega)) (hU _ (by omega) hjk),
    im_termSum_eq_zero hproj (hD _ (by omega) hjk) (hg j (by omega)) (h1 _ (by omega) hjk),
    sub_zero]

end EffectiveActionData

end LatticeGauge
