/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.IsometryInsertion

/-!
# Bosonic insertions and their transport

A **bosonic insertion** depends on the configuration only through a function `f` of the field
strength: `bosonIns f c = f (F c) · 1` (`bosonIns`). It is local in the plaquettes `R₂` read by `f`
and in no chamber site (`isLocalIns_bosonIns`), multiplicative in `f` (`bosonIns_mul`), and the
moves of the insertions act on it by pulling back the field strength:

* translations, `shiftAut a (bosonIns f) = bosonIns (f ∘ τ_a*)` (`shiftAut_bosonIns`);
* reflections, `Θ (bosonIns f) = bosonIns (conj ∘ f ∘ θ*)` (`reflectAut_bosonIns`): the Grassmann
  reflection is antilinear and fixes the scalars up to conjugation;
* gauge transformations fix it (`gaugeAut_bosonIns`);
* lattice isometries, `isometryIns φ (bosonIns f) = bosonIns (f ∘ φ*)` (`isometryIns_bosonIns`),
  and their inverses (`isometryIns_symm_bosonIns`).

These are the bosonic factors of [LP1] (the tilt `e^{tV}` and its restrictions to the cells): in
the chessboard estimates they move with the slab moves as the field strength does.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3 (the tilted functional on bosonic integrands, `thm:diag-amplification`).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AbelianGauge

namespace AffineSignedPerm

section Bosonic

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

variable (s p r) in
/-- **The bosonic insertion** of a function `f` of the field strength: `c ↦ f (F c) · 1`. -/
def bosonIns (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) : ConfigEven s p r :=
  fun c ↦ ⟨algebraMap ℂ _ (f (fieldStrength _ r 1 c)), Subalgebra.algebraMap_mem _ _⟩

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem bosonIns_apply (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    (bosonIns s p r f c).1 = algebraMap ℂ
      (ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))
        (f (fieldStrength _ r 1 c)) :=
  rfl

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem bosonIns_mul (f g : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    bosonIns s p r (f * g) = bosonIns s p r f * bosonIns s p r g :=
  funext fun _ ↦ Subtype.ext (map_mul (algebraMap ℂ _) _ _)

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem bosonIns_one : bosonIns s p r 1 = 1 :=
  funext fun _ ↦ Subtype.ext (map_one (algebraMap ℂ _))

omit [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
theorem bosonIns_prod {ι : Type*} (t : Finset ι)
    (f : ι → (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    bosonIns s p r (∏ i ∈ t, f i) = ∏ i ∈ t, bosonIns s p r (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, bosonIns_one]
  | insert j t hj ih => rw [Finset.prod_insert hj, Finset.prod_insert hj, bosonIns_mul, ih]

omit [DecidableEq X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The translations pull back the field strength**: `T_a (f ∘ F) = f ∘ τ_a* ∘ F`. -/
theorem shiftAut_bosonIns (a : X) (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    shiftAut a (bosonIns s p r f) = bosonIns s p r (fun F ↦ f (pullback
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toFun
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).dirs
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).sign
      (fun μ ↦ p (Pi.single μ 1)) 2 F)) := by
  funext c
  refine Subtype.ext ?_
  change map (siteRelabel (siteShift a)) (algebraMap ℂ _ (f (fieldStrength _ r 1
    (pullbackConfig (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r 1 c)))) = _
  rw [AlgHom.commutes, fieldStrength_pullbackConfig]
  rfl

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The reflections pull back the field strength and conjugate**:
`Θ (f ∘ F) = conj ∘ f ∘ θ* ∘ F`. -/
theorem reflectAut_bosonIns (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    {m : Fin (n + 1) → ℤ} (hm : m ⬝ᵥ m ∣ 2) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    θ.reflectAut hm (r := r) hγ hγγ (bosonIns s p r f) = bosonIns s p r (fun F ↦
      starRingEnd ℂ (f (pullback θ.toFun θ.dirs θ.sign (fun μ ↦ p (Pi.single μ 1)) 2 F))) := by
  funext c
  refine Subtype.ext ?_
  change CliffordAlgebra.reverse (mapSemilinear (grassmannReflection (chamberReflect θ)
    (spinMatrix γ (unitNormal m))) (algebraMap ℂ _ (f (fieldStrength _ r 1 (reflect θ r 1 c))))) =
      _
  rw [mapSemilinear_algebraMap, CliffordAlgebra.reverse.commutes, fieldStrength_reflect]
  rfl

omit [DecidableEq X] [DecidableEq s] in
/-- **The gauge transformations fix the bosonic insertions.** -/
theorem gaugeAut_bosonIns (g : X → Circle) (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    gaugeAut s p r g (bosonIns s p r f) = bosonIns s p r f :=
  funext fun _ ↦ Subtype.ext (AlgHom.commutes _ _)

omit [DecidableEq X] [DecidableEq s] in
/-- **The inverse gauge transformations fix the bosonic insertions.** -/
theorem gaugeAut_symm_bosonIns (g : X → Circle) (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    (gaugeAut s p r g).symm (bosonIns s p r f) = bosonIns s p r f := by
  rw [MulEquiv.symm_apply_eq, gaugeAut_bosonIns]

omit [DecidableEq X] [DecidableEq s] in
/-- **A bosonic insertion is local in the plaquettes read by its function** and in no chamber
site, for a bounded measurable function. -/
theorem isLocalIns_bosonIns {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ} (hf : Measurable f) {K : ℝ}
    (hK : ∀ F, ‖f F‖ ≤ K) (hloc : ∀ F F', (∀ σ ∈ R₂, F σ = F' σ) → f F = f F') :
    IsLocalIns ∅ R₂ ∅ (bosonIns s p r f) := by
  have hrepr (z : ℂ) (S) :
      (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (algebraMap ℂ _ z) S = z * (Pi.basisFun ℂ _).ExteriorAlgebra.repr 1 S := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  refine ⟨fun q ↦ algebraMap ℂ _ (f q.2), fun c ↦ rfl, fun q q' h ↦ ?_,
    fun _ ↦ Subalgebra.algebraMap_mem _ _, fun _ ↦ Subalgebra.algebraMap_mem _ _,
    fun S ↦ ?_, K * ∑ S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) S‖,
    fun q S ↦ ?_⟩
  · simp only
    rw [hloc q.2 q'.2 h.2]
  · simp only [hrepr]
    exact (hf.comp measurable_snd).mul measurable_const
  · rw [hrepr, norm_mul]
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK q.2)
    exact mul_le_mul (hK q.2) (Finset.single_le_sum (f := fun S ↦
      ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr
        (1 : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) S‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ S)) (norm_nonneg _) hK0

end Bosonic

section Isometry

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [AddCommGroup Y]
  [DecidableEq Y] [Fintype Y] {s : Type*} [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X}
  {p' : (Fin (n + 1) → ℤ) →+ Y} {r : ℝ}
  (φ : LatticeIsometry (fun μ ↦ p (Pi.single μ 1)) (fun μ ↦ p' (Pi.single μ 1)))
  {S S' : Matrix s s ℂ}

omit [DecidableEq Y] [Fintype Y] [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
/-- **The lattice isometries pull back the field strength**: `φ_* (f ∘ F) = f ∘ φ* ∘ F`. -/
theorem isometryIns_bosonIns (hSS' : S * S' = 1) (f : (CubicalCell X (Fin (n + 1)) 2 → ℝ) → ℂ) :
    isometryIns φ hSS' (bosonIns s p r f) = bosonIns s p' r (fun F ↦ f (pullback φ.toFun
      φ.dirs φ.sign (fun μ ↦ p' (Pi.single μ 1)) 2 F)) := by
  funext c
  refine Subtype.ext ?_
  change ExteriorAlgebra.map (isometrySubst φ S S') (algebraMap ℂ _ (f (fieldStrength _ r 1
    (pullbackConfig φ r 1 c)))) = _
  rw [AlgHom.commutes, fieldStrength_pullbackConfig]
  rfl

omit [DecidableEq Y] [Fintype Y] [LinearOrder ((Y × SignedPerm (Fin (n + 1))) × s)] in
/-- **The inverse lattice isometries push the field strength forward.** -/
theorem isometryIns_symm_bosonIns (hSS' : S * S' = 1)
    (f : (CubicalCell Y (Fin (n + 1)) 2 → ℝ) → ℂ) :
    (isometryIns φ hSS').symm (bosonIns s p' r f) =
      bosonIns s p r (fun F ↦ f ((φ.pullbackEquiv ℝ 2).symm F)) := by
  rw [MulEquiv.symm_apply_eq, isometryIns_bosonIns]
  congr 1
  funext F
  exact (congrArg f ((φ.pullbackEquiv ℝ 2).symm_apply_apply F)).symm

end Isometry

end AffineSignedPerm
