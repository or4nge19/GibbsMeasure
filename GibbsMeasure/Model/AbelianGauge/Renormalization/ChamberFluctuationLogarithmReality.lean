/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberAntiperiodicCharge

/-!
# The reality of the chamber fluctuation logarithm

NLM1, eq:rgnl-reality-symmetry (QED3.tex 31a47c5 l.12271–12275) at the chamber objects: the
reality map `𝐊 = conj ∘ map S`, `S = legSpinSubst firstLegChart 1 ![ϰ̄, ϰ̄]` with RN1's
`ϰ = γ₅ 𝖢 = σ₂ ⊗ σ₂` (l.8530–8537), extended to the fluctuation generators by `U = 1 ⊗ ϰ`
(l.12293–12299: "Wick pairings are real and invariant under `W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`"), carries
the localized fluctuation activity `F(Y)` at the reflected box point and `-ζ̄` to `F(Y)` at the box
point and `ζ`; "the four actions are continuous ring automorphisms, linear except for `𝐊`.
Equivariant substitutions commute with them on generators, hence on the algebra. Real finite
differences (eq:rgnl-finite-difference) also commute" (l.12286–12288).

* `mapSemilinear_star_map_prodMap_map_inr`, `mapSemilinear_star_map_prodMap_map_prodMap_id`,
  `mapSemilinear_star_map_prodMap_fluctuationShift`: the coefficient conjugation after a product
  substitution `h × S` on the old generators, on a substitution of the old generators, and on the
  fluctuation shift `ψ^# ↦ ψ^# + W ψ`.
* `mapRingHom_map_legSpinSubst_localInteraction_chamber`: `𝐊` on the chamber local terms
  (the mass form is real, `ϰ` monomial with entries `±1`).
* `mapSemilinear_star_map_chamberFiniteActivity_neg_star`: the vertex identity of `F(Y)`
  (`map_finiteActivity_of_vertex` at the antilinear `𝐊`).
* `isRealFamily_chamberFluctuationLogarithm`, `isRealFamily_chamberFluctuationLogarithm_seam`:
  eq:rgnl-reality-symmetry for the chain's `E_k^#` at `α_χ = 0` and at every character, from the
  reality of `𝓔` on a `ζ ↦ -ζ̄`-invariant domain and real masses.
* `isRealFamily_chamberScaledCorrection_of_isRealFamily`,
  `isRealFamily_chamberScaledCorrection_seam_of_isRealFamily`: the reality clause of `E_k^*`.
* `im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace`,
  `im_chamberVacuumExtraction_eq_zero_of_isRealFamily_connectionDomain`: `m` and `ε_v` are real
  on `K_k^x` (RN1, prop:rg-scalar-counterterms).
* `isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace`,
  `isRealFamily_chamberSingleScaledCorrection_seam_of_mem_chamberRealSingleActivitySpace`: the
  reality clause of prop:rgnl-scaled-correction for real data (`𝓔 ∈ K_k^x`, resp. `E ∈ K_k`, real
  `m_k`) at every character, its inputs discharged.

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries.
* [RN1] *Renormalization step*, §2.1–2.2 (QED3.tex l.8526–8644).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix
  ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace ExteriorAlgebra

section ProdStar

variable {P N : Type*} [AddCommGroup P] [Module ℂ P] [StarAddMonoid P] [StarModule ℂ P]
  [AddCommGroup N] [Module ℂ N] [StarAddMonoid N] [StarModule ℂ N]

/-- **The coefficient conjugation after a product substitution on the old generators**:
`star_* ((h × S)_* (inr_* g)) = inr_* (star_* (S_* g))`. -/
theorem mapSemilinear_star_map_prodMap_map_inr (h : P →ₗ[ℂ] P) (kr : N →ₗ[ℂ] N)
    (g : ExteriorAlgebra ℂ N) :
    mapSemilinear (starLinearEquiv ℂ : (P × N) ≃ₗ⋆[ℂ] (P × N)).toLinearMap
        (map (h.prodMap kr) (map (LinearMap.inr ℂ P N) g)) =
      map (LinearMap.inr ℂ P N)
        (mapSemilinear (starLinearEquiv ℂ : N ≃ₗ⋆[ℂ] N).toLinearMap (map kr g)) :=
  mapSemilinear_star_map_map (fun v ↦ Prod.ext (by simp [Prod.fst_star])
    (by simp [Prod.snd_star])) g

/-- **The coefficient conjugation after a product substitution intertwines substitutions of the
old generators**: if `star (S (R v)) = R' (star (S v))`, then
`star_* ((h × S)_* ((1 × R)_* x)) = (1 × R')_* (star_* ((h × S)_* x))`. -/
theorem mapSemilinear_star_map_prodMap_map_prodMap_id (h : P →ₗ[ℂ] P) {kr R R' : N →ₗ[ℂ] N}
    (hR : ∀ v, star (kr (R v)) = R' (star (kr v))) (x : ExteriorAlgebra ℂ (P × N)) :
    mapSemilinear (starLinearEquiv ℂ : (P × N) ≃ₗ⋆[ℂ] (P × N)).toLinearMap
        (map (h.prodMap kr) (map (LinearMap.prodMap LinearMap.id R) x)) =
      map (LinearMap.prodMap LinearMap.id R')
        (mapSemilinear (starLinearEquiv ℂ : (P × N) ≃ₗ⋆[ℂ] (P × N)).toLinearMap
          (map (h.prodMap kr) x)) :=
  mapSemilinear_star_map_map (fun v ↦ Prod.ext (by simp [Prod.fst_star])
    (by simp [Prod.snd_star, hR])) x

/-- **The coefficient conjugation after a product substitution intertwines the fluctuation
shifts** `ψ^# ↦ ψ^# + f ψ`: if `star (h (f v)) = f' (star (S v))`, then
`star_* ((h × S)_* (shift_f x)) = shift_{f'} (star_* ((h × S)_* x))`. -/
theorem mapSemilinear_star_map_prodMap_fluctuationShift (h : P →ₗ[ℂ] P) {kr : N →ₗ[ℂ] N}
    {f f' : N →ₗ[ℂ] P} (hf : ∀ v, star (h (f v)) = f' (star (kr v)))
    (x : ExteriorAlgebra ℂ (P × N)) :
    mapSemilinear (starLinearEquiv ℂ : (P × N) ≃ₗ⋆[ℂ] (P × N)).toLinearMap
        (map (h.prodMap kr) (fluctuationShift f x)) =
      fluctuationShift f' (mapSemilinear (starLinearEquiv ℂ : (P × N) ≃ₗ⋆[ℂ] (P × N)).toLinearMap
        (map (h.prodMap kr) x)) := by
  unfold fluctuationShift
  exact mapSemilinear_star_map_map (fun v ↦ Prod.ext
    (by simp [Prod.fst_star, hf, star_add]) (by simp [Prod.snd_star])) x

end ProdStar

end ExteriorAlgebra

namespace AbelianGauge

open Extraction ExteriorAlgebra

section LocalChamber

/-- **`𝐊` on the chamber local terms** (QED3.tex 31a47c5 l.12414–12423 for the reality map, with
"`ϰᵀ ϰ = 1` preserves the mass form", l.12378–12379): for RN1's `ϰ = γ₅ (i γ₂)` (monomial with
entries `±1`, `fromBlocks_zero_smul_pauli_one_eq_zero`, `star_fromBlocks_pauli_mul_self`),
`S = legSpinSubst firstLegChart 1 ![ϰ̄, ϰ̄]` and a real mass `m̄ = m`, if `𝐊 F'(X) = F(X)` for every
`X` then `𝐊 I'(X) = I(X)` for the local terms `I = F - [|X| = 1] m ⟨ψ̄, ψ⟩_X`. -/
theorem mapRingHom_map_legSpinSubst_localInteraction_chamber {N sc : ℕ} [NeZero N] {B₁ : Type*}
    [Finite B₁] [LinearOrder (FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁)] {Cc : Type*} [DecidableEq Cc]
    (cube : ChamberSite N → Cc) (ν : ℝ) {m : ℂ} (hm : starRingEnd ℂ m = m)
    {F' F : Finset Cc → ExteriorAlgebra ℂ (FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁ ×ₗ Fin 2 → ℂ)}
    (hF : ∀ X, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]) (F' X)) = F X)
    (X : Finset Cc) :
    mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)])
        (localInteraction cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
          (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) ν m F' X)) =
      localInteraction cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) ν m F X := by
  have := Fintype.ofFinite B₁
  set π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    (Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))
  have hM : ∀ (ω : Fin 2) (β γ : Fin 2 ⊕ Fin 2), γ ≠ π β →
      ![(Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map (starRingEnd ℂ),
        (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map (starRingEnd ℂ)] ω β γ = 0 := fun ω β γ h ↦ by
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) ω
    · change starRingEnd ℂ _ = 0
      rw [fromBlocks_zero_smul_pauli_one_eq_zero _ _ β γ h, map_zero]
    · change starRingEnd ℂ _ = 0
      rw [fromBlocks_zero_smul_pauli_one_eq_zero _ _ β γ h, map_zero]
  have hc : ∀ β : Fin 2 ⊕ Fin 2, starRingEnd ℂ
      ((Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map (starRingEnd ℂ) β (π β) *
        (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map (starRingEnd ℂ) β (π β)) = 1 := fun β ↦ by
    have h := star_fromBlocks_pauli_mul_self β
    simp only [Complex.star_def] at h
    rw [Matrix.map_apply, h, map_one]
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks] at hF ⊢
  rw [legSpinSubst_eq_monomialSubst firstLegChart 1 _ π hM] at hF ⊢
  exact mapRingHom_map_monomialSubst_localInteraction _ _ π _ _ hc (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ν hm hF X

end LocalChamber

section Vertex

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero K'] (w : Fin 4 → ℝ)
  (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ] ((Fin 3 → ZMod N') → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The vertex identity of the localized fluctuation activity under the reality map** (NLM1,
proof of prop:rgnl-symmetries, eq:rgnl-reality-symmetry, QED3.tex 31a47c5 l.12286–12299 and
l.12358–12385, at the chamber objects; reduction to the reality of the incoming data): at the
chamber spin matrices, RN1's `ϰ = γ₅ (i γ₂)` and `𝖢 = i γ₂`, real linear fine and coarse phase
maps `τ`, `τ_c`, a real mass `m̄' = m'`, and photon fields with `Z'(σ') = -Z̄(σ')` at real `σ'`
(the reflected box point, `weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star`):
`star_* ((U × S)_* F(Y; -ζ̄, Z'; 𝓔', y')) = F(Y; ζ, Z; 𝓔, y)` for `U = (1 ⊗ ϰ̄)ᵀ` on both bars of
the fluctuation generators and `S = legSpinSubst firstLegChart 1 ![ϰ̄, ϰ̄]` on the old ones, when
`𝐊 𝓔'(X; -ζ̄) = 𝓔(X; ζ)` for every `ζ` and `𝐊 y'(X) = y(X)` (`𝓔' = 𝓔`, `y' = y` is the
reality of the incoming data). Every term of `F(Y)` is a value at real vertices
(`map_finiteActivity_of_vertex` at the antilinear `𝐊`); there `sub_{X,-B̄}`
(`star_legSpinSubst_reconstructionSubstitutionMap_neg_star`), the first families
(`mapRingHom_map_legSpinSubst_weakenedFirstFamily_neg_star`), the `W_k^#` shift
(`star_pairMap_pairMap_weakenedFluctuationField_neg_star`) and the local terms
(`mapRingHom_map_legSpinSubst_localInteraction_chamber`) are intertwined. -/
theorem mapSemilinear_star_map_chamberFiniteActivity_neg_star
    [LinearOrder (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N'))]
    (hτ : ∀ A, τ (star A) = star (τ A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (c' bT μT hT ν' : ℝ) {m' : ℂ} (hm' : starRingEnd ℂ m' = m')
    (E' E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y' y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]) (E' X (-star ζ))) =
      E X ζ)
    (hy : ∀ X, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]) (y' X)) = y X)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hZ : ∀ σ', star σ' = σ' → Zf' σ' = -star (Zf σ'))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)) (Y : Finset (Fin 3 → ZMod K)) :
    mapSemilinear (starLinearEquiv ℂ : ((((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
        (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ)) ≃ₗ⋆[ℂ]
          ((((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
            (FirstLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))).toLinearMap
      (map ((pairMap ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
          ((1 : Matrix (Fin 3 → ZMod N') (Fin 3 → ZMod N') ℂ) ⊗ₖ
            (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ).prodMap
          (legSpinSubst firstLegChart 1
            ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
              (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]))
        (chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q a
          b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν'
          m' E' y' 𝒳 Zf' (-star ζ) Y)) =
      chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q a b' α
        ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y 𝒳
        Zf ζ Y := by
  obtain ⟨h1, hμ, hΓ5, -, hϰt⟩ := chamberReality_spec
  obtain ⟨hκC, hV'W', hVc, hV'c⟩ := chamberReality_chargeConj_spec
  have hW'o : (chamberGammaFive * (Complex.I • chamberGamma 1))ᵀ *
      (chamberGammaFive * (Complex.I • chamberGamma 1)) = 1 := by
    rw [hϰt]
    exact h1
  have hB0 : (-star ζ).1 + (-star ζ).2 = -star (ζ.1 + ζ.2) := by
    change -star ζ.1 + -star ζ.2 = -star (ζ.1 + ζ.2)
    rw [star_add, neg_add]
  have hreal : ∀ {ι : Type} (t : ι → ℂ), (∀ j, t j = 0 ∨ t j = 1) →
      ∀ j, starRingEnd ℂ (t j) = t j := fun t ht j ↦ by
    rcases ht j with h | h <;> simp [h]
  unfold chamberFiniteActivity
  rw [hB0]
  refine map_finiteActivity_of_vertex ((mapSemilinear _).comp (ExteriorAlgebra.map _).toRingHom) 𝒳
    _ _ _ _ _ _ 𝒳 _ _ _ _ _ _ Y (fun _ ↦ True) Set.univ (fun _ _ _ _ _ ↦ trivial) ?_ ?_
    (fun _ _ ↦ ⟨trivial, trivial⟩) ?_ ?_
  · intro X _ x
    exact mapSemilinear_star_map_prodMap_map_prodMap_id _
      (fun v ↦ star_legSpinSubst_reconstructionSubstitutionMap_neg_star p chamberGamma w ρ _ bT μT
        hT q _ _ h1 hμ hVc hV'c hκC hV'W' _ v) x
  · intro X _ i X' _ P _ _ t ht _
    refine (mapSemilinear_star_map_prodMap_map_inr _ _ _).trans ?_
    congr 1
    rw [← mapRingHom_starRingEnd_eq]
    exact mapRingHom_map_legSpinSubst_weakenedFirstFamily_neg_star chamberGamma w ρ p L β₁ m
      chamberGammaFive τ π τc q a b' ℓ₁ α _ _ h1 hW'o hμ hΓ5 hVc hV'c hκC hV'W' hτ hτc Zf Zf'
      ζ.1 ζ.2 E' E y' y hE hy i X' t (hreal t ht)
      (hZ _ (funext fun j ↦ by
        rw [Pi.star_apply, Complex.star_def]
        exact hreal t ht (Sum.inl j)))
  · intro X _ P _ _ t ht _ x _
    have key := star_pairMap_pairMap_weakenedFluctuationField_neg_star (sc := sc) chamberGamma w ρ p
      L β₁ m chamberGammaFive τ π τc q a b' ℓ₁ α c' _ _ h1 hμ hΓ5 hVc hV'c hκC hV'W' hτ hτc
      (ζ.1 + ζ.2) t
    have ht' : (fun c ↦ starRingEnd ℂ (t c)) = t := funext (hreal t ht)
    rw [ht'] at key
    exact mapSemilinear_star_map_prodMap_fluctuationShift _ key x
  · intro X _
    refine (mapSemilinear_star_map_prodMap_map_inr _ _ _).trans ?_
    congr 1
    rw [← mapRingHom_starRingEnd_eq]
    exact mapRingHom_map_legSpinSubst_localInteraction_chamber _ ν' hm' (fun X ↦ hE X ζ) X

end Vertex

end AbelianGauge

namespace AbelianGauge.Extraction

open ExteriorAlgebra

section RealUniv

/-- The conjugation of the coefficients of a matrix is `star` entrywise. -/
theorem map_star_eq_map_starRingEnd {m n : Type*} (M : Matrix m n ℂ) :
    M.map star = M.map (starRingEnd ℂ) :=
  rfl

/-- **A real family extended by zero off a domain invariant under `ζ ↦ -ζ̄` is real on all
connection pairs** (both values vanish off the domain). -/
theorem IsRealFamily.univ_of_extendFamily {C D G : Type*} [AddCommGroup D] [StarAddMonoid D]
    {kr : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {dom : Set D} {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsRealFamily kr dom (extendFamily dom E)) (hdom : ∀ ζ ∈ dom, -star ζ ∈ dom) :
    IsRealFamily kr Set.univ (extendFamily dom E) := by
  intro X ζ _
  by_cases hζ : ζ ∈ dom
  · exact hE X ζ hζ
  · have h' : -star ζ ∉ dom := fun h ↦ hζ (by simpa [star_neg] using hdom _ h)
    rw [extendFamily_apply_of_notMem _ h', extendFamily_apply_of_notMem _ hζ, map_zero, map_zero]

/-- **The extension by zero carries the chamber reality requirement to the first localization**:
if `𝓔` is real for `𝐊 = conj ∘ map (chamberReality κ)`, its extension by zero from the chamber
legs is real for `conj ∘ map (legSpinSubst firstLegChart 1 ![κ̄, κ̄])`
(`legSpinSubst_firstLegChart_comp_extendByZero_inr`; the extension by zero is real). -/
theorem IsRealFamily.map_extendByZero_inr {N sc : ℕ} {s B₁ : Type*} [Fintype s] {Cc D : Type*}
    [AddCommGroup D] [StarAddMonoid D] {κ : Matrix s s ℂ} {dom : Set D}
    {E : Finset Cc → D → ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)}
    (hE : IsRealFamily (chamberReality κ) dom E) :
    IsRealFamily (legSpinSubst firstLegChart 1 ![κ.map star, κ.map star]) dom fun X ζ ↦
      map (Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁))) (E X ζ) := by
  intro X ζ hζ
  have hc := legSpinSubst_firstLegChart_comp_extendByZero_inr (N := N) (sc := sc) (B₁ := B₁) 1
    ![κ.map star, κ.map star]
  have hf : ∀ v : ActivityLeg N sc s ×ₗ Fin 2 → ℂ, ⇑(starRingEnd ℂ) ∘
      Function.ExtendByZero.linearMap ℂ ℂ
        (lexMap (Sum.inr : ActivityLeg N sc s → FirstLeg N sc s B₁)) v =
      Function.ExtendByZero.linearMap ℂ ℂ (lexMap Sum.inr) (⇑(starRingEnd ℂ) ∘ v) := fun v ↦ by
    funext j
    simp only [Function.comp_apply, Function.ExtendByZero.linearMap_apply]
    rw [Function.apply_extend (starRingEnd ℂ)]
    congr 1
    funext i
    simp
  rw [← AlgHom.comp_apply, map_comp_map, hc, ← map_comp_map, AlgHom.comp_apply,
    mapRingHom_map_of_comp (starRingEnd ℂ) hf]
  exact congrArg _ (hE X ζ hζ)

/-- **The remainder of the extended real chamber activity is real on all connection pairs** (the
premise `hE` of `isRealFamily_chamberFluctuationLogarithm` at the chamber data; [RN1, §3.1]: the
extraction commutes with the reality map): if `𝓔` is real for `𝐊 = conj ∘ map (chamberReality ϰ)`
on a domain invariant under `ζ ↦ -ζ̄` (`neg_star_mem_connectionDomain`), RN1's `ϰ = γ₅ (i γ₂)`, and
the lift signs are real, the normalized remainder `𝓔^r = R 𝓔'` of the extension `𝓔'` of `𝓔` by
zero (off the domain and to the first-localization generators) satisfies `𝐊 𝓔^r(X; -ζ̄) =
𝓔^r(X; ζ)` for every `ζ` (`IsRealFamily.univ_of_extendFamily`,
`IsRealFamily.map_extendByZero_inr`, `IsRealFamily.remainderFamily`). -/
theorem isRealFamily_univ_remainderFamily_chamber {N sc : ℕ} [NeZero N] {B₁ : Type*}
    [Fintype B₁] [LinearOrder (FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁)] {Cc D : Type*} [DecidableEq Cc]
    [AddCommGroup D] [StarAddMonoid D] {dom : Set D}
    {𝓔 : Finset Cc → dom → ExteriorAlgebra ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (h𝓔 : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom
      (extendFamily dom 𝓔)) (hdom : ∀ ζ ∈ dom, -star ζ ∈ dom) (cube : ChamberSite N → Cc)
    (𝒮 : Finset (Finset Cc)) (ν : ℝ) (σs : Finset Cc → ChamberSite N → ℂ)
    (hσs : ∀ Y x, starRingEnd ℂ (σs Y x) = σs Y x) :
    IsRealFamily (legSpinSubst firstLegChart 1
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) Set.univ
      (remainderFamily cube (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 0)
        (ordinaryGen N sc (Fin 2 ⊕ Fin 2) B₁ 1) 𝒮 ν σs 0
        (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
          ActivityLeg N sc (Fin 2 ⊕ Fin 2) → FirstLeg N sc (Fin 2 ⊕ Fin 2) B₁)))
            (extendFamily dom 𝓔 X ζ))) := by
  have hE := (h𝓔.univ_of_extendFamily hdom).map_extendByZero_inr (B₁ := B₁)
  set π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    (Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))
  have hM : ∀ (ω : Fin 2) (β γ : Fin 2 ⊕ Fin 2), γ ≠ π β →
      ![(Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map star,
        (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map star] ω β γ = 0 := fun ω β γ h ↦ by
    refine Fin.cases ?_ (Fin.cases ?_ fun i ↦ i.elim0) ω
    · change star _ = 0
      rw [fromBlocks_zero_smul_pauli_one_eq_zero _ _ β γ h, star_zero]
    · change star _ = 0
      rw [fromBlocks_zero_smul_pauli_one_eq_zero _ _ β γ h, star_zero]
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks] at hE ⊢
  rw [legSpinSubst_eq_monomialSubst firstLegChart 1 _ π hM] at hE ⊢
  exact hE.remainderFamily (Set.mem_univ 0) ordinaryGen_one_ne_zero π
    (fun β ↦ (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
      0).map star β (π β))
    (fun β ↦ (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
      0).map star β (π β)) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) 𝒮 ν σs hσs

end RealUniv

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction ExteriorAlgebra ExteriorAlgebra.WeightedEven MeasureTheory

section Logarithm

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] (w : Fin 4 → ℝ)
  (ρ : ℝ) {Bc : Type*} [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **[NL1, prop:rgnl-symmetries, eq:rgnl-reality-symmetry] for `E_k^#` at the chamber objects**
(QED3.tex 31a47c5 l.12271–12275, with the proof l.12286–12299 and l.12358–12385; reduction to the
reality of the incoming data, NOT the source statement, which is about `E_k^*(m, 𝓔)` for
`𝓔 ∈ K_k^x`): at the chamber spin matrices, RN1's `ϰ = γ₅ (i γ₂)` and `𝖢 = i γ₂`, real linear
fine and coarse phase maps `τ`, `τ_c` (the source's `τ_k`, `nestedPhaseMap_star`, and coarse
transports, `coarseTransportMap_star`) and a real mass `m̄' = m'`, if the incoming activity is
real on all connection pairs (`𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)`) and `𝐊 y(X) = y(X)`, then the connected
logarithm `E_k^#` of the fluctuation integral is real for `𝐊 = conj ∘ map S`,
`S = legSpinSubst firstLegChart 1 ![ϰ̄, ϰ̄]`, on every domain: the local terms satisfy the vertex
identity at the reflected box point (`mapSemilinear_star_map_chamberFiniteActivity_neg_star`,
`weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star`), and the fluctuation integral
commutes with the substitution `U = (1 ⊗ ϰ̄)ᵀ` of the fluctuation generators (`Uᵀ U = 1`), the
box reflection and the conjugation (`isRealFamily_fluctuationActivity_liftContinuous_pairMap`). -/
theorem isRealFamily_chamberFluctuationLogarithm
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (hτ : ∀ A, τ (star A) = star (τ A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (c' bT μT hT ν' : ℝ) {m' : ℂ} (hm' : starRingEnd ℂ m' = m')
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (hE : IsRealFamily (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) Set.univ E)
    (hy : ∀ X, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) (y X)) = y X)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K)))
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsRealFamily (legSpinSubst firstLegChart 1
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) dom
      (chamberFluctuationLogarithm chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q
        a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m'
        E y 𝒳 bE p₀ wW wl 𝒴 Λ) := by
  obtain ⟨h1, -, -, -, hϰt⟩ := chamberReality_spec
  simp only [map_star_eq_map_starRingEnd] at hE hy ⊢
  have hS : legSpinSubst (firstLegChart (N := L ^ k * (L * (M * K'))) (sc := sc)
      (B₁ := Fin 3 → ZMod (L * (M * K')))) 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)] ∘ₗ
      legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)] =
      LinearMap.id := by
    rw [legSpinSubst_comp, mul_one]
    have h : (fun ω : Fin 2 ↦ ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map
        (starRingEnd ℂ), (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)] ω *
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]
          ((1 : Equiv.Perm (Fin 2)) ω)) = fun _ ↦ 1 := by
      funext ω
      fin_cases ω <;>
      · change (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ) *
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ) = 1
        rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h, legSpinSubst_one_one]
  have hU : ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ *
      (((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ)ᵀ = 1 := by
    rw [transpose_transpose, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
      Matrix.one_mul, ← transpose_map, ← Matrix.map_mul, hϰt, h1,
      Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]
  have hF : ∀ ζ ∈ dom, ∀ (Y : 𝒴)
      (Φ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Set.Icc (-p₀) p₀),
      mapSemilinear (starLinearEquiv ℂ : ((((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ
          Fin 2 → ℂ) × (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ)) ≃ₗ⋆[ℂ]
          ((((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
            (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
              (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))).toLinearMap
        (map ((pairMap ((1 : Matrix (Fin 3 → ZMod (L * (M * K')))
            (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
            (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
            ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
              (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ).prodMap
            (legSpinSubst firstLegChart 1
              ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
                (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]))
          (chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q
            a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT
            ν' m' E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦
              ((Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀) Φ c : ℝ))
            (-star ζ) Y)) =
        chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q a
          b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m'
          E y 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (Φ c : ℝ)) ζ Y :=
    fun ζ _ Y Φ ↦ mapSemilinear_star_map_chamberFiniteActivity_neg_star w ρ p β₁ m τ π τc q a b'
      α ℓ₁ hτ hτc c' bT μT hT ν' hm' E E y y (fun X ζ ↦ hE X ζ (Set.mem_univ _)) hy 𝒳
      (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (Φ c : ℝ)) _
      (fun _ hσ' ↦ weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star (L ^ k) L M K M K' k
        bE Φ hσ') ζ Y
  have key := isRealFamily_fluctuationActivity_liftContinuous_pairMap wl wW
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
    ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
    ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ (by convert hU)
    (LinearEquiv.ofLinearMap _ _ hS hS)
    (Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀)
    (ProbabilityTheory.measurePreserving_piCongrRight_iccNeg Fact.out)
    (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K)) dom
    (fun ζ (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Set.Icc (-p₀) p₀) ↦
      chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q a b'
        α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E y
        𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (z c : ℝ)) ζ Y) hF Λ
  unfold chamberFluctuationLogarithm
  exact key

end Logarithm

end AbelianGauge

namespace AbelianGauge

open Extraction ExteriorAlgebra

section ScaledCorrection

/-- **The reality clause of `E_k^*` at the periodic character** (the reality part of [NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528 and l.12583–12585: "Charge and reality
commute with the real scaling. … its real subspace for real data", at `α_χ = 0`; the input
`hE` of `isRealFamily_chamberScaledCorrection` discharged by
`isRealFamily_chamberFluctuationLogarithm` on all connection pairs): for RN1's
`ϰ = γ₅ (i γ₂)`, if `𝓔` satisfies the reality requirement of `K_k^x`
(`𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)`, `𝐊 = conj ∘ map (chamberReality ϰ)`) on a domain invariant under
`ζ ↦ -ζ̄` (the connection domain: `neg_star_mem_connectionDomain`), the fine and coarse phase
maps are real (the source's `τ_k`, `nestedPhaseMap_star`; coarse transports,
`coarseTransportMap_star`), the mass `m_k` is real and the extracted mass `m(𝓔)` is real
([RN1, prop:rg-scalar-counterterms]: "`m` and `ε_v` are real on `K_k^x`"; on the one-connection
space `im_chamberMassExtraction_eq_zero_of_isRealFamily`), then `E_k^*` is real on every
domain. -/
theorem isRealFamily_chamberScaledCorrection_of_isRealFamily (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ)
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (τf : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
    (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
      ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
    (hτf : ∀ A, τf (star A) = star (τf A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h𝓔 : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom
      (extendFamily dom 𝓔)) (hdom : ∀ ζ ∈ dom, -star ζ ∈ dom)
    (hmk : starRingEnd ℂ mₖ = mₖ)
    (hmE : starRingEnd ℂ (chamberMassExtraction L k M K' ν' 𝓔) =
      chamberMassExtraction L k M K' ν' 𝓔)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q 0 ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳' mₖ 𝓔) := by
  have hm : starRingEnd ℂ (mₖ + chamberMassExtraction L k M K' ν' 𝓔) =
      mₖ + chamberMassExtraction L k M K' ν' 𝓔 := by
    rw [map_add, hmk, hmE]
  refine isRealFamily_chamberScaledCorrection w ρ L α bE M k K' m q ν' 𝒳 p₀ wW wl τf τc 𝒴 Λp 𝒳'
    mₖ 𝓔 (chamberGammaFive * (Complex.I • chamberGamma 1)) (domF := Set.univ) (dom' := dom')
    (fun _ _ ↦ Set.mem_univ _) ?_
  exact isRealFamily_chamberFluctuationLogarithm w ρ (ZMod.torusCast _)
    (torusBlockIndex (L ^ k) (L * (M * K'))) m τf (torusBlockIndex L (M * K')) τc q
    (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) hτf hτc (L : ℝ)⁻¹
    (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m) ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' hm _ _
    (isRealFamily_univ_remainderFamily_chamber h𝓔 hdom _ _ ν' _ fun X x ↦ by
      rcases mul_self_eq_one_iff.1 (polymerLiftSign_mul_self (L ^ k * M) (L * K') X x) with
        h | h <;> simp [h])
    (fun X ↦ mapRingHom_map_legSpinSubst_localInteraction_chamber _ ν' hm (fun _ ↦ by simp) X)
    𝒳 bE p₀ wW wl 𝒴 Λp Set.univ

end ScaledCorrection

end AbelianGauge

namespace AbelianGauge

section TwoPoint

open ExteriorAlgebra ExteriorAlgebra.WeightedEven MeasureTheory

variable {κ G Lb T : Type*} [Fintype κ] [LinearOrder κ] [Fintype G] [LinearOrder G]
  (w : G → ℝ) (wW : ℝ) [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (κ ×ₗ Fin 2) ⊕ G))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] [Fact (∀ j, 0 < w j)] [Fintype Lb]
  [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [Fintype T]

/-- **The reality map between two points of `E^#` at lifted local terms** (the pointwise form of
`isRealFamily_fluctuationActivity_liftContinuous_pairMap`; home: `FluctuationReality`): for a
contragredient fermion substitution `P`, `Q` (`Q Pᵀ = 1`), a measure-preserving homeomorphism `σ`
of the box variables and two points `ζ'`, `ζ`, if
`star_* (pairMap P Q × kr)_* F(ζ'; t, σ Φ) = F(ζ; t, Φ)` for every `t` and `Φ`, then
`𝐊 E^#(X; ζ') = E^#(X; ζ)` for `𝐊 = conj ∘ map kr`
(`mapRingHom_map_fluctuationActivity_eq`, `WeightedEven.val_liftContinuous_comp_homeomorph`). -/
theorem mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq {D : Type*}
    (P Q : Matrix κ κ ℂ) (hPQ : Q * P.transpose = 1) (kr : (G → ℂ) ≃ₗ[ℂ] (G → ℂ))
    (σ : (∀ l, Ω l) ≃ₜ (∀ l, Ω l)) (hσ : MeasurePreserving σ (Measure.pi μ) (Measure.pi μ))
    (sup : T → Finset (Fin 3 → ZMod n))
    (F : D → T → (∀ l, Ω l) → ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)))
    (Λ : Finset (Finset (Fin 3 → ZMod n))) (X : Finset (Fin 3 → ZMod n)) {ζ ζ' : D}
    (hF : ∀ t Φ, mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((pairMap P Q).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) (F ζ' t (σ Φ))) = F ζ t Φ) :
    mapRingHom (starRingEnd ℂ) (map (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))
        (fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ 1) μ sup
          (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ X ζ')) =
      fluctuationActivity (Pi.basisFun ℂ G) w wW (fun _ ↦ 1) μ sup
        (fun ζ t ↦ liftContinuous _ _ (F ζ t)) Λ X ζ := by
  have hdet : LinearMap.det (pairMap P Q) = 1 := det_pairMap_of_mul_transpose hPQ
  have hh : map (pairMap P Q) (gaussianForm (Matrix.diagonal fun t : κ ↦
      (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ))) =
      gaussianForm (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ)) := by
    have h1 : (Matrix.diagonal fun t : κ ↦ (((fun _ ↦ (1 : ℂˣ)) : κ → ℂˣ) t : ℂ)) = 1 := by
      simp only [Units.val_one]
      exact Matrix.diagonal_one
    rw [h1]
    exact map_pairMap_gaussianForm_one_of_mul_transpose hPQ
  let h := (pairMap P Q).equivOfDetNeZero (by rw [hdet]; exact one_ne_zero)
  let Pm := mapAlgEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)) (h.prodCongr kr)
  let K := starEquiv (((Pi.basisFun ℂ (κ ×ₗ Fin 2)).prod (Pi.basisFun ℂ G)).reindex toLex)
    (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q))
  let θ : ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) →
      ExteriorAlgebra ℂ ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) := fun x ↦
    mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap
      (map ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) x)
  have hinj : Function.Injective θ := by
    intro x y hxy
    have h1 := congrArg (mapSemilinear (starLinearEquiv ℂ :
        ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ)) ≃ₗ⋆[ℂ] ((κ ×ₗ Fin 2 → ℂ) × (G → ℂ))).toLinearMap) hxy
    simp only [θ, mapSemilinear_star_mapSemilinear_star] at h1
    have h2 := congrArg (ExteriorAlgebra.map
      ((h.symm : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)).prodMap
        (kr.symm : (G → ℂ) →ₗ[ℂ] (G → ℂ)))) h1
    have hc : ((h.symm : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (κ ×ₗ Fin 2 → ℂ)).prodMap
        (kr.symm : (G → ℂ) →ₗ[ℂ] (G → ℂ))) ∘ₗ ((h : (κ ×ₗ Fin 2 → ℂ) →ₗ[ℂ] _).prodMap
          (kr : (G → ℂ) →ₗ[ℂ] (G → ℂ))) = LinearMap.id :=
      LinearMap.ext fun v ↦ by simp
    rwa [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ← AlgHom.comp_apply,
      ExteriorAlgebra.map_comp_map, hc, ExteriorAlgebra.map_id, AlgHom.id_apply,
      AlgHom.id_apply] at h2
  refine mapRingHom_map_fluctuationActivity_eq w wW (fun _ ↦ 1) μ h hh hdet (fun _ ↦ by simp) kr
    σ hσ sup _ Λ X fun t _ Φ ↦ ?_
  have key := val_liftContinuous_comp_homeomorph _ _
    (Pm.toContinuousLinearEquiv.trans K).toHomeomorph (θ := θ) (fun _ ↦ rfl) hinj
    (by simp only [θ, map_zero]) σ.symm
    (f := F ζ' t) (f' := F ζ t) (fun x ↦ by
      rw [← hF t (σ.symm x), Homeomorph.apply_symm_apply]
      rfl) (σ Φ)
  rw [Homeomorph.symm_apply_apply] at key
  exact key.symm

end TwoPoint

end AbelianGauge

namespace AbelianGauge

open Extraction ExteriorAlgebra ExteriorAlgebra.WeightedEven MeasureTheory

section LogarithmTwo

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] (w : Fin 4 → ℝ)
  (ρ : ℝ) {Bc : Type*} [DecidableEq Bc]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (τc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L * (M * K'))) → ℂ))
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The reality map between `E_k^#` of two incoming families** (the pointwise two-family form
of `isRealFamily_chamberFluctuationLogarithm`; reduction, NOT the source statement): under its
hypotheses, if `𝐊 𝓔'(X; -ζ̄) = 𝓔(X; ζ)` for every `ζ` and `𝐊 y'(X) = y(X)`, then
`𝐊 E_k^#[𝓔', y'](X; -ζ̄) = E_k^#[𝓔, y](X; ζ)` at every `X`, `ζ`
(`mapSemilinear_star_map_chamberFiniteActivity_neg_star`,
`mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq` at the two points). At the
antiperiodic character the two families are the activity read at `𝒜 ∓ A_χ`. -/
theorem mapRingHom_map_legSpinSubst_chamberFluctuationLogarithm_neg_star
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (hτ : ∀ A, τ (star A) = star (τ A)) (hτc : ∀ A, τc (star A) = star (τc A))
    (c' bT μT hT ν' : ℝ) {m' : ℂ} (hm' : starRingEnd ℂ m' = m')
    (E' E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y' y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2)
        (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (hE : ∀ X ζ, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) (E' X (-star ζ))) = E X ζ)
    (hy : ∀ X, mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) (y' X)) = y X)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod (L * (M * K'))) ×ₗ
      Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    mapRingHom (starRingEnd ℂ) (map (legSpinSubst firstLegChart 1
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map star])
      (chamberFluctuationLogarithm chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q
        a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m'
        E' y' 𝒳 bE p₀ wW wl 𝒴 Λ X (-star ζ))) =
      chamberFluctuationLogarithm chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q
        a b' α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m'
        E y 𝒳 bE p₀ wW wl 𝒴 Λ X ζ := by
  obtain ⟨h1, -, -, -, hϰt⟩ := chamberReality_spec
  simp only [map_star_eq_map_starRingEnd] at hE hy ⊢
  have hS : legSpinSubst (firstLegChart (N := L ^ k * (L * (M * K'))) (sc := sc)
      (B₁ := Fin 3 → ZMod (L * (M * K')))) 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)] ∘ₗ
      legSpinSubst firstLegChart 1
      ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)] =
      LinearMap.id := by
    rw [legSpinSubst_comp, mul_one]
    have h : (fun ω : Fin 2 ↦ ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map
        (starRingEnd ℂ), (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)] ω *
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ),
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ)]
          ((1 : Equiv.Perm (Fin 2)) ω)) = fun _ ↦ 1 := by
      funext ω
      fin_cases ω <;>
      · change (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ) *
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ) = 1
        rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [h, legSpinSubst_one_one]
  have hU : ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ *
      (((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
        (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ)ᵀ = 1 := by
    rw [transpose_transpose, ← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul,
      Matrix.one_mul, ← transpose_map, ← Matrix.map_mul, hϰt, h1,
      Matrix.map_one _ (map_zero _) (map_one _), one_kronecker_one]
  exact mapRingHom_map_fluctuationActivity_liftContinuous_pairMap_eq wl wW
    (fun _ ↦ ProbabilityTheory.boxGaussian p₀)
    ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
    ((1 : Matrix (Fin 3 → ZMod (L * (M * K'))) (Fin 3 → ZMod (L * (M * K'))) ℂ) ⊗ₖ
      (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ (by convert hU)
    (LinearEquiv.ofLinearMap _ _ hS hS)
    (Homeomorph.piCongrRight fun _ ↦ ProbabilityTheory.iccNeg p₀)
    (ProbabilityTheory.measurePreserving_piCongrRight_iccNeg Fact.out)
    (Subtype.val : 𝒴 → Finset (Fin 3 → ZMod K))
    (fun (b : Bool) (Y : 𝒴)
      (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') →
        Set.Icc (-p₀) p₀) ↦ cond b
      (chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q a b'
        α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E'
        y' 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (z c : ℝ)) (-star ζ) Y)
      (chamberFiniteActivity chamberGamma w ρ p β₁ m chamberGammaFive τ π (expPhaseC q τc) q a b'
        α ℓ₁ c' (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1)) bT μT hT ν' m' E
        y 𝒳 (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (z c : ℝ)) ζ Y))
    Λ X (ζ' := true) (ζ := false)
    (fun Y Φ ↦ mapSemilinear_star_map_chamberFiniteActivity_neg_star w ρ p β₁ m τ π τc q a b'
      α ℓ₁ hτ hτc c' bT μT hT ν' hm' E' E y' y hE hy 𝒳
      (weakenedBasisFluctuation (L ^ k) L M K M K' k bE fun c ↦ (Φ c : ℝ)) _
      (fun _ hσ' ↦ weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star (L ^ k) L M K M K' k
        bE Φ hσ') ζ Y)

end LogarithmTwo

end AbelianGauge

/-! ### Periods of the fermion readings and the chain's `E_k^#` -/

namespace AbelianGauge

open Extraction ExteriorAlgebra ExteriorAlgebra.WeightedEven

section Period

variable {L k N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N')))
  (β₁ : (Fin 3 → ZMod (L ^ k * N')) → Fin 3 → ZMod N') (m : ℝ) (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod N') → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * N')) (Fin 3) 1 → ℂ) → (Fin 3 → ZMod N') → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] {D : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ}

/-- **A period of the fermion readings moves from the first connection into the activity
argument of `F(Y)`** (the fermion objects of NLM1's `F = Loc (G_{≤3}^W + G₄ + G₅)` read
`B = 𝒜 + 𝒞`, the activity `(𝒜, 𝒞)`; the local terms `I(X) = 𝓔(X; 𝒜, 𝒞) - …` read the activity
only): if `D` is a period of the coarse phases, the link field, the fine phases `τ`, FBM1's nested
phases and the pair transports, then `F[𝓔](Y; 𝒜 + D, 𝒞) = F[𝓔(· + D, ·)](Y; 𝒜, 𝒞)`
(`reconstructionSubstitutionMap_add_of_period`, `weakenedFirstFamily_add_of_period`,
`weakenedFluctuationField_add_of_period`, `barWeakenedFluctuationField_add_of_period`). At the
antiperiodic character `D = 2 A_χ`. -/
theorem chamberFiniteActivity_add_fst_of_period
    [LinearOrder (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N'))]
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hnp : nestedPhaseMap p L k ZMod.torusLift (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) =
      0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * N') sc s (Fin 3 → ZMod N') ×ₗ Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)) (Y : Finset (Fin 3 → ZMod K)) :
    chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 Zf
        (ζ.1 + D, ζ.2) Y =
      chamberFiniteActivity γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        (fun X ζ ↦ E X (ζ.1 + D, ζ.2)) y 𝒳 Zf ζ Y := by
  have hB : (ζ.1 + D, ζ.2).1 + (ζ.1 + D, ζ.2).2 = ζ.1 + ζ.2 + D := add_right_comm _ _ _
  have hsub : ∀ Y' : Finset (Fin 3 → ZMod K),
      reconstructionSubstitutionMap (sc := sc) p γ w ρ V V' {x | cubeIndex sc K x ∈ Y'} bT μT hT
        q (fun c ↦ (ζ.1 + ζ.2 + D) (LatticeLink.equivCubicalCell.symm c)) =
      reconstructionSubstitutionMap (sc := sc) p γ w ρ V V' {x | cubeIndex sc K x ∈ Y'} bT μT hT
        q (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) := fun Y' ↦
    reconstructionSubstitutionMap_add_of_period p γ w ρ V V' _ bT μT hT q hl hnp
      (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c))
  have hfam := weakenedFirstFamily_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' hψ hl
    hτ hU Zf ζ.1 ζ.2 E y
  unfold chamberFiniteActivity
  rw [hB]
  simp only [hsub, hfam,
    weakenedFluctuationField_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ c' hψ hl hτ hU,
    barWeakenedFluctuationField_add_of_period γ w ρ p L β₁ m Γ τ π ψc q a b' α ℓ₁ V V' hψ hl hτ
      hU]

end Period

section PeriodLogarithm

variable {L k M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*}
  [DecidableEq Bc] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * (L * (M * K')))))
  (β₁ : (Fin 3 → ZMod (L ^ k * (L * (M * K')))) → Fin 3 → ZMod (L * (M * K'))) (m : ℝ)
  (Γ : Matrix s s ℂ)
  (τ : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod (L ^ k * (L * (M * K')))) × SignedPerm (Fin 3) → ℂ))
  (π : (Fin 3 → ZMod (L * (M * K'))) → Bc)
  (ψc : (CubicalCell (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) 1 → ℂ) →
    (Fin 3 → ZMod (L * (M * K'))) → ℂˣ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]
  {D : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ}

/-- **A period of the fermion readings moves from the first connection into the activity
argument of `E_k^#`** (`chamberFiniteActivity_add_fst_of_period` under the fluctuation
integral): under its hypotheses, `E_k^#[𝓔](X; 𝒜 + D, 𝒞) = E_k^#[𝓔(· + D, ·)](X; 𝒜, 𝒞)`. -/
theorem chamberFluctuationLogarithm_add_fst_of_period
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × s)]
    (hψ : ∀ C, ψc (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = ψc C)
    (hl : ∀ C, expLinkC q (C + fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C)
    (hτ : τ (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) = 0)
    (hnp : nestedPhaseMap p L k ZMod.torusLift (fun c ↦ D (LatticeLink.equivCubicalCell.symm c)) =
      0)
    (hU : ∀ B c c', pairTransport q (B + D) c c' = pairTransport q B c c')
    (c' : ℝ) (V V' : Matrix s s ℂ) (bT μT hT ν' : ℝ) (m' : ℂ)
    (E : Finset (Fin 3 → ZMod K) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
          Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ
        Fin 2 → ℂ))
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) sc s (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (X : Finset (Fin 3 → ZMod K))
    (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) :
    chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m' E y 𝒳 bE
        p₀ wW wl 𝒴 Λ X (ζ.1 + D, ζ.2) =
      chamberFluctuationLogarithm γ w ρ p β₁ m Γ τ π ψc q a b' α ℓ₁ c' V V' bT μT hT ν' m'
        (fun X ζ ↦ E X (ζ.1 + D, ζ.2)) y 𝒳 bE p₀ wW wl 𝒴 Λ X ζ := by
  unfold chamberFluctuationLogarithm fluctuationActivity
  refine congrArg _ (fluctuationLogarithm_congr _ _ _ _ _ Λ X fun Y _ ↦ ?_)
  exact congrArg _ (funext fun z ↦ chamberFiniteActivity_add_fst_of_period γ w ρ p β₁ m Γ τ π ψc
    q a b' α ℓ₁ hψ hl hτ hnp hU c' V V' bT μT hT ν' m' E y 𝒳 _ ζ Y)

end PeriodLogarithm

end AbelianGauge

/-! ### The reality of the chain's `E_k^#` at every character -/

namespace AbelianGauge

open Function Matrix LatticeGauge LatticeGauge.Abelian Extraction AffineSignedPerm EuclideanSpace
  ExteriorAlgebra

section SeamReality

/-- **The reality of the chain's `E_k^#` at every character** (eq:rgnl-reality-symmetry,
QED3.tex 31a47c5 l.12271–12275, for the chain's `E_k^#` at `α_χ`: activity `𝓔^r(𝒜 - A_χ, 𝒞)` at
the pair `(𝒜 + A_χ, 𝒞)`, fermions at `𝒜 + A_χ + 𝒞`; the source's antiperiodic fermions l.948–949
and frame `τ_k`, `τ(z', z)`; the input `hE` of `isRealFamily_chamberScaledCorrection_seam`;
reduction to the reality of `𝓔` on its domain, NOT the source statement): for
`e^{iqα_χ{ν}} = -1`, odd `L`, `M`, `K'`, RN1's `ϰ = γ₅ (i γ₂)`, if `𝓔` satisfies the reality
requirement of `K_k^x` on a domain invariant under `ζ ↦ -ζ̄` and the masses `m_k`, `m(𝓔)` are
real, then `𝐊 E_k^#(X; -ζ̄) = E_k^#(X; ζ)` for the chain's `E_k^#` on every domain. The fermion
readings do not see `2 A_χ` (`expLinkC_add_seam_add_seam`, `nestedPhaseMap_seam_eq_zero`,
`coarseTransportMap_seam_eq_zero`, `pairTransport_add_seam_add_seam`), so
`-ζ̄ + A_χ = -(ζ + A_χ)‾ + 2 A_χ` moves into the activity argument
(`chamberFluctuationLogarithm_add_fst_of_period`), where the reality of `𝓔^r` on all pairs
(`isRealFamily_univ_remainderFamily_chamber`) closes the two-family identity
(`mapRingHom_map_legSpinSubst_chamberFluctuationLogarithm_neg_star`). -/
theorem isRealFamily_chamberFluctuationLogarithm_seam (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ)
    [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h𝓔 : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom
      (extendFamily dom 𝓔)) (hdom : ∀ ζ ∈ dom, -star ζ ∈ dom)
    (hmk : starRingEnd ℂ mₖ = mₖ)
    (hmE : starRingEnd ℂ (chamberMassExtraction L k M K' ν' 𝓔) =
      chamberMassExtraction L k M K' ν' 𝓔)
    (domF : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsRealFamily (legSpinSubst firstLegChart 1
        ![(chamberGammaFive * (Complex.I • chamberGamma 1)).map star,
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map star]) domF
      (fun X ζ ↦ chamberFluctuationLogarithm chamberGamma w ρ (ZMod.torusCast _)
        (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
          (L * (M * K')))) q (1 / (L ^ k : ℕ))
        (blockPenaltyCoeff L k) α (L ^ k) (L : ℝ)⁻¹ (Complex.I • chamberGamma 1)
        (-(Complex.I • chamberGamma 1)) (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
        ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' (mₖ + chamberMassExtraction L k M K' ν' 𝓔)
        (fun X ζ ↦ remainderFamily (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
          cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) (smallPolymers (L * K') L) ν'
          (polymerLiftSign (L ^ k * M) (L * K')) 0
          (fun X ζ ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (lexMap (Sum.inr :
            ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
              FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
                (Fin 3 → ZMod (L * (M * K'))))))
            (extendFamily _ 𝓔 X ζ)) X
          (ζ.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
            (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2))
        (localInteraction (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦
            cubeIndex (L ^ k * M) (L * K') x.1)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 0)
          (ordinaryGen (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
            (Fin 3 → ZMod (L * (M * K'))) 1) ν'
          (mₖ + chamberMassExtraction L k M K' ν' 𝓔) 0) 𝒳 bE p₀ wW wl 𝒴 Λp X
        (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)) := by
  intro X ζ _
  have hm : starRingEnd ℂ (mₖ + chamberMassExtraction L k M K' ν' 𝓔) =
      mₖ + chamberMassExtraction L k M K' ν' 𝓔 := by
    rw [map_add, hmk, hmE]
  have hSstar : star (fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) =
        fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ) :=
    funext fun l ↦ by rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
  have hSS : (fun c ↦ ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) =
      (fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ)) +
        fun b ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ b : ℝ) : ℂ) := by
    funext c
    simp only [Pi.add_apply, Equiv.apply_symm_apply]
  have hχ2 : ∀ I, Complex.exp (Complex.I * q * αχ I) ^ 2 = 1 := fun I ↦ by
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [hχ μ]
    norm_num
  have hτf : nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift
      (fun c ↦ ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, nestedPhaseMap_seam_eq_zero hL.pos (dvd_mul_right _ _) αχ, add_zero]
  have hτc : coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))
      (fun c ↦ ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) = 0 := by
    rw [hSS, map_add, coarseTransportMap_seam_eq_zero, add_zero]
  have hlink : ∀ C, expLinkC q (C + fun c ↦
        ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
        (LatticeLink.equivCubicalCell.symm c)) = expLinkC q C := fun C ↦ by
    rw [hSS, ← add_assoc]
    exact expLinkC_add_seam_add_seam q αχ hχ2 C
  have hK : Odd (L ^ k * (L * (M * K'))) := hL.pow.mul (hL.mul (hMo.mul hK'o))
  have hR := isRealFamily_univ_remainderFamily_chamber (B₁ := Fin 3 → ZMod (L * (M * K'))) h𝓔
    hdom (fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (smallPolymers (L * K') L) ν' (polymerLiftSign (L ^ k * M) (L * K')) fun X x ↦ by
      rcases mul_self_eq_one_iff.1 (polymerLiftSign_mul_self (L ^ k * M) (L * K') X x) with
        h | h <;> simp [h]
  have hpt : (((-star ζ).1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), (-star ζ).2) :
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) =
      ((-star (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)).1 +
        ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)),
        (-star (ζ.1 + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ.2)).2) := by
    refine Prod.ext ?_ rfl
    change -star ζ.1 + _ = -(star (ζ.1 + _)) + _
    rw [star_add, hSstar]
    abel
  beta_reduce
  rw [hpt, chamberFluctuationLogarithm_add_fst_of_period chamberGamma w ρ (ZMod.torusCast _)
    (torusBlockIndex (L ^ k) (L * (M * K'))) m chamberGammaFive
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
    (torusBlockIndex L (M * K'))
    (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k
      (L * (M * K')))) q (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k)
    (fun C ↦ expPhaseC_add_of_map_eq_zero q hτc C) hlink hτf hτf
    (fun B c c' ↦ pairTransport_add_seam_add_seam hK hχ B c c')]
  refine mapRingHom_map_legSpinSubst_chamberFluctuationLogarithm_neg_star w ρ (ZMod.torusCast _)
    (torusBlockIndex (L ^ k) (L * (M * K'))) m
    (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
    (torusBlockIndex L (M * K'))
    (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) q
    (1 / (L ^ k : ℕ)) (blockPenaltyCoeff L k) α (L ^ k) (nestedPhaseMap_star _ L k _)
    (coarseTransportMap_star _ L k _) (L : ℝ)⁻¹ (blockPenaltyCoeff L k) ((L ^ k : ℕ) * m)
    ((1 / (L ^ k : ℕ) : ℝ) ^ α) ν' hm _ _ _ _ (fun X' ζ' ↦ ?_)
    (fun X' ↦ mapRingHom_map_legSpinSubst_localInteraction_chamber _ ν' hm (fun _ ↦ by simp) X')
    𝒳 bE p₀ wW wl 𝒴 Λp X _
  have hpt' : ((((-star ζ').1 +
      ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (-star ζ').2) :
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)).1 -
        fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ),
      ((((-star ζ').1 + ((fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
          fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)), (-star ζ').2) :
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)).2)) =
      -star (ζ'.1 - fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ k * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ), ζ'.2) := by
    refine Prod.ext ?_ rfl
    change -star ζ'.1 + _ - _ = -(star (ζ'.1 - _))
    rw [star_sub, hSstar]
    abel
  rw [hpt']
  exact hR X' _ trivial

end SeamReality

end AbelianGauge

namespace AbelianGauge

open Extraction ExteriorAlgebra AffineSignedPerm

section SeamScaled

/-- **The reality clause of `E_k^*` at every character, with its input discharged** (the reality
part of [NL1, prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12528 and l.12583–12585, at the
source's antiperiodic fermions l.948–949 and frame `τ_k`, `τ(z', z)`;
`isRealFamily_chamberScaledCorrection_seam` with
`hE := isRealFamily_chamberFluctuationLogarithm_seam` on all connection pairs): for
`e^{iqα_χ{ν}} = -1`, odd `L`, `M`, `K'`, RN1's `ϰ = γ₅ (i γ₂)`, if `𝓔` satisfies the reality
requirement of `K_k^x` on a domain invariant under `ζ ↦ -ζ̄` and the masses `m_k`, `m(𝓔)` are
real, then `E_k^*(m, 𝓔)` at `α_χ` is real for `𝐊 = conj ∘ map (chamberReality ϰ)` on every
domain. -/
theorem isRealFamily_chamberScaledCorrection_seam_of_isRealFamily (w : Fin 4 → ℝ) (ρ : ℝ)
    (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (mₖ : ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ))}
    (𝓔 : Finset (Fin 3 → ZMod (L * K')) → dom →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ))
    (h𝓔 : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom
      (extendFamily dom 𝓔)) (hdom : ∀ ζ ∈ dom, -star ζ ∈ dom)
    (hmk : starRingEnd ℂ mₖ = mₖ)
    (hmE : starRingEnd ℂ (chamberMassExtraction L k M K' ν' 𝓔) =
      chamberMassExtraction L k M K' ν' 𝓔)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴 Λp
        𝒳' mₖ 𝓔) :=
  isRealFamily_chamberScaledCorrection_seam w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl _ _ 𝒴 Λp 𝒳'
    mₖ 𝓔 (chamberGammaFive * (Complex.I • chamberGamma 1)) (domF := Set.univ) (dom' := dom')
    (fun _ _ ↦ Set.mem_univ _)
    (isRealFamily_chamberFluctuationLogarithm_seam w ρ L α bE M k K' m q hχ hL hMo hK'o ν' 𝒳 p₀
      wW wl 𝒴 Λp mₖ 𝓔 h𝓔 hdom hmk hmE Set.univ)

end SeamScaled

end AbelianGauge

namespace AbelianGauge

open Function Metric ExteriorAlgebra CubicalCell Parametrix ChamberDirac AffineSignedPerm
  Localization Extraction Polymer SimpleGraph MeasureTheory EuclideanSpace
  ExteriorAlgebra.WeightedEven Filter Matrix LatticeGauge LatticeGauge.Abelian

section RealData

/-- **RN1's mass extraction is real on `K_k^x`** ([RN1, prop:rg-scalar-counterterms]: "Both `m`
and `ε_v` are real on `K_k^x`", QED3.tex 31a47c5 l.8849–8850, on the two-connection space
`K_k^{x,ℂ}`, l.8665–8668): for `𝓔 ∈ K_k^{x,ℂ}` (`chamberActivitySpace`) satisfying the reality
requirement of `K_k^x` (`𝐊 𝓔(X; -ζ̄) = 𝓔(X; ζ)` on the connection domain,
`𝐊 = conj ∘ map (chamberReality ϰ)`), `e > 0`, cube side `L^k M` odd and `2 (L + 2) ≤ L K'`,
`m(𝓔)` is real: the counterterm of the generators of `𝓔(·; 0)` is `m 1`
(`exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant` with
`isChamberZeroCovariant_of_mem_chamberActivitySpace`), `m = m(𝓔)`, and the monomial reality map
with `ϰ² = 1` and the real lift signs make `m` real (`im_eq_zero_of_massCounterterm_eq_smul_one`;
the one-connection form is `im_chamberMassExtraction_eq_zero_of_isRealFamily`). -/
theorem im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace {L k M K' : ℕ} [NeZero L]
    [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] {e ε θ κ R₀ : ℝ} (he : 0 < e) (hnM : Odd (L ^ k * M))
    (hK : 2 * (L + 2) ≤ L * K') (ν' : ℝ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ chamberActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔)) :
    (chamberMassExtraction L k M K' ν' 𝓔).im = 0 := by
  obtain ⟨m, hm⟩ := exists_massCounterterm_eq_smul_one_of_isChamberZeroCovariant hnM
    (by ring : M * (L * K') = L * (M * K')) hK
    (isChamberZeroCovariant_of_mem_chamberActivitySpace he h𝓔) ν'
  have hg : Function.Injective (lexMap (Sum.inr :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) →
        FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
          (Fin 3 → ZMod (L * (M * K'))))) :=
    lexMap_injective Sum.inr_injective
  have h0 := zero_mem_connectionDomain (ι := Fin 3) (M := M) (R := R₀) (θ := θ) (L ^ k)
    (L * (M * K')) (connectionThreshold_pos (ε := ε) he 1)
    (connectionThreshold_pos (ε := ε) he 2) (connectionThreshold_pos (ε := ε) he 3)
    (Real.rpow_pos_of_pos he (-1 + 2 * ε))
    (Real.rpow_pos_of_pos he (-1 + 3 * ε))
  rw [chamberMassExtraction_eq_of_massCounterterm_eq ν' 𝓔 fun q ↦
    (massCounterterm_map_eq_of_single hg (fun i ↦ extendByZero_single hg i 1)
      (ψ := fun a ↦ (toLex (Sum.inl a, 0) :
        ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (fun a b h ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) h) _ ν' _
      (fun X ↦ extendFamily _ 𝓔 X 0) q).trans (hm q)]
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks,
    chamberReality_eq_monomialSubst _ (fromBlocks_zero_smul_pauli_one_eq_zero _ _)] at hr
  refine im_eq_zero_of_massCounterterm_eq_smul_one
    (cube := fun x : ChamberSite (L ^ k * (L * (M * K'))) ↦ cubeIndex (L ^ k * M) (L * K') x.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) :
      ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (fun a b h ↦ by simpa using congrArg (fun j ↦ (ofLex j).2) h) _ _
    ((Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)))
    ((Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1)))
    _ _ ?_ ?_ ?_ ?_ (of_ite_mul_of_ite_eq_one _ _ star_fromBlocks_pauli_mul_self) ν'
    (polymerLiftSign (L ^ k * M) (L * K')) _
    (fun X _ ↦ hr.zero h0 X)
    (fun X x ↦ by
      rcases mul_self_eq_one_iff.1 (polymerLiftSign_mul_self (L ^ k * M) (L * K') X x) with
        h | h <;> simp [h])
    (hm 0)
  all_goals intro _ _; rfl

/-- **RN1's vacuum extraction is real on `K_k^x`** ([RN1, prop:rg-scalar-counterterms]: "Both `m`
and `ε_v` are real on `K_k^x`", QED3.tex 31a47c5 l.8849–8850, on the two-connection space,
l.8665–8668): if `𝓔` satisfies the reality requirement of `K_k^x` on the connection domain and
`e > 0`, then `ε_v(𝓔)` is real (`im_vacuumCounterterm_eq_zero` at the zero connection pair; the
one-connection form is `im_chamberVacuumExtraction_eq_zero_of_isRealFamily`). -/
theorem im_chamberVacuumExtraction_eq_zero_of_isRealFamily_connectionDomain {L k M K' : ℕ}
    [NeZero L] [NeZero M] [NeZero K']
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    {e ε θ R₀ : ℝ} (he : 0 < e) (ν' : ℝ)
    {𝓔 : Finset (Fin 3 → ZMod (L * K')) →
      connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)) →
      ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ
        Fin 2 → ℂ)}
    (hr : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε))) (extendFamily _ 𝓔)) :
    (chamberVacuumExtraction L k M K' ν' 𝓔).im = 0 := by
  have h0 := zero_mem_connectionDomain (ι := Fin 3) (M := M) (R := R₀) (θ := θ) (L ^ k)
    (L * (M * K')) (connectionThreshold_pos (ε := ε) he 1)
    (connectionThreshold_pos (ε := ε) he 2) (connectionThreshold_pos (ε := ε) he 3)
    (Real.rpow_pos_of_pos he (-1 + 2 * ε))
    (Real.rpow_pos_of_pos he (-1 + 3 * ε))
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks,
    chamberReality_eq_monomialSubst _ (fromBlocks_zero_smul_pauli_one_eq_zero _ _)] at hr
  unfold chamberVacuumExtraction
  exact im_vacuumCounterterm_eq_zero _ _ ν' _ (fun X _ ↦ hr.zero h0 X) 0

/-- **The reality clause of `E_k^*` for real data, at every character** ([NL1,
prop:rgnl-scaled-correction], QED3.tex 31a47c5 l.12526–12532: "For real data its value belongs to
`K_{k+1}^x`", proof l.12583–12585, at the source's antiperiodic fermions l.948–949 and frame
`τ_k`, `τ(z', z)`): for `e^{iqα_χ{ν}} = -1`, odd `L`, `M`, `K'`, `2 (L + 2) ≤ L K'`, `e > 0`,
`𝓔 ∈ K_k^x` (`chamberRealActivitySpace`) and real `m_k`, `E_k^*(m_k, 𝓔)` at `α_χ` is real for
`𝐊 = conj ∘ map (chamberReality ϰ)`, `ϰ = γ₅ (i γ₂)`, on every domain
(`isRealFamily_chamberScaledCorrection_seam_of_isRealFamily` with the domain
`neg_star_mem_connectionDomain` and `m(𝓔)` real by
`im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace`). The ball `Ball_k^x(4)` of the
source is not needed for this clause. -/
theorem isRealFamily_chamberScaledCorrection_seam_of_mem_chamberRealActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (hK : 2 * (L + 2) ≤ L * K')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) {e ε θ κ R₀ : ℝ} (he : 0 < e)
    {E : holomorphicActivitySpace
        (fun g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ
        (size (L * K'))
      (connectionDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3) (e ^ (-1 + 2 * ε))
        (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (L ^ k * (L * (M * K'))))).compLeft (Fin 3))
        (L ^ k * M) (L * K'))
      (fun X ζ ζ' ↦ AgreeOnMeets (cubeIndex (L ^ k * M) (L * K')) X ζ.1 ζ'.1)}
    (hE : E ∈ chamberRealActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    {mₖ : ℂ} (hmk : starRingEnd ℂ mₖ = mₖ)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ))) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom'
      (chamberScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴 Λp
        𝒳' mₖ E.1) := by
  have hr := (mem_chamberRealActivitySpace.1 hE).1
  have hnM : Odd (L ^ k * M) := hL.pow.mul hMo
  have hmE := im_chamberMassExtraction_eq_zero_of_mem_chamberActivitySpace he hnM hK ν'
    (mem_chamberRealActivitySpace.1 hE).2 hr
  exact isRealFamily_chamberScaledCorrection_seam_of_isRealFamily w ρ L α bE M k K' m q hχ hL hMo
    hK'o ν' 𝒳 p₀ wW wl 𝒴 Λp 𝒳' mₖ _ hr (fun _ ↦ neg_star_mem_connectionDomain) hmk
    (Complex.conj_eq_iff_im.2 hmE) dom'

/-- **The reality clause of the one-connection correction for real data, at every character**
([NL1, prop:rgnl-scaled-correction] read on `K_k`, QED3.tex 31a47c5 l.12526–12532 and
l.12542–12543 with l.12583–12585, at the source's antiperiodic fermions l.948–949 and frame): for
`e^{iqα_χ{ν}} = -1`, odd `L`, `M`, `K'`, `2 (L + 2) ≤ L K'`, `e > 0`, `E ∈ K_k`
(`chamberRealSingleActivitySpace`) and real `m_k`, the one-connection correction at `α_χ` is
real for `𝐊 = conj ∘ map (chamberReality ϰ)` on every domain
(`isRealFamily_chamberSingleScaledCorrection_seam` with its input
`isRealFamily_chamberFluctuationLogarithm_seam` at the first-connection lift `(𝒜, 𝒞) ↦ E(𝒜)`,
real on all pairs since `R̃_k` is invariant under `𝒜 ↦ -𝒜̄`, `neg_star_mem_gaugeDomain`;
`m(lift) = m(E)`, `chamberMassExtraction_restrictFamily_fst`, real by
`im_chamberMassExtraction_eq_zero_of_isRealFamily`). -/
theorem isRealFamily_chamberSingleScaledCorrection_seam_of_mem_chamberRealSingleActivitySpace
    (w : Fin 4 → ℝ) (ρ : ℝ) (L : ℕ) [NeZero L] (α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (M : ℕ) [NeZero M] (k K' : ℕ)
    [NeZero K'] (m q : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hMo : Odd M) (hK'o : Odd K') (hK : 2 * (L + 2) ≤ L * K')
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))]
    [LinearOrder (ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ k * (M * K')) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (ν' : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) (p₀ : ℝ) [Fact (0 < p₀)] (wW : ℝ)
    (wl : FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ wW) wl
      (ofLex g : (((Fin 3 → ZMod (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λp 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) {e ε θ κ R₀ : ℝ} (he : 0 < e)
    {E : holomorphicActivitySpace
        (fun g : ActivityLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ
        (size (L * K'))
      (gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ (connectionThreshold e ε 1)
        (connectionThreshold e ε 2) (connectionThreshold e ε 3))
      (activityLegs ((Int.castAddHom (ZMod (L ^ k * (L * (M * K'))))).compLeft (Fin 3))
        (L ^ k * M) (L * K'))
      (fun X A A' ↦ ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3),
        l.Meets (Pi.single · 1) (cubeIndex (L ^ k * M) (L * K') ⁻¹'
          (X : Set (Fin 3 → ZMod (L * K')))) → A.1 l = A'.1 l)}
    (hE : E ∈ chamberRealSingleActivitySpace (L ^ k) (L * (M * K')) M (L * K') e ε θ κ R₀)
    {mₖ : ℂ} (hmk : starRingEnd ℂ mₖ = mₖ)
    (dom₁' : Set (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ)) :
    IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))) dom₁'
      (chamberSingleScaledCorrection w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K'))) 𝒴 Λp
        𝒳' mₖ E.1) := by
  have hr := (mem_chamberRealSingleActivitySpace.1 hE).1
  have hmE := im_chamberMassExtraction_eq_zero_of_isRealFamily he (hL.pow.mul hMo) hK ν'
    (mem_chamberRealSingleActivitySpace.1 hE).2 hr
  have hlift : IsRealFamily (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1)))
      Set.univ (extendFamily Set.univ (restrictFamily Set.univ fun X
        (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
          (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
          extendFamily _ E.1 X ζ.1)) := by
    intro X ζ _
    rw [extendFamily_apply_of_mem _ (Set.mem_univ _), extendFamily_apply_of_mem _ (Set.mem_univ _)]
    change mapRingHom (starRingEnd ℂ) (ExteriorAlgebra.map _ (extendFamily _ _ X (-star ζ.1))) =
      extendFamily _ _ X ζ.1
    by_cases h : ζ.1 ∈ gaugeDomain (ι := Fin 3) (L ^ k) (L * (M * K')) M R₀ θ
        (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3)
    · exact hr X ζ.1 h
    · rw [extendFamily_apply_of_notMem _ h, extendFamily_apply_of_notMem _ fun h' ↦ h (by
        simpa using neg_star_mem_gaugeDomain h')]
      simp
  have hmE' : starRingEnd ℂ (chamberMassExtraction L k M K' ν' (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E.1 X ζ.1)) =
      chamberMassExtraction L k M K' ν' (restrictFamily Set.univ fun X
      (ζ : (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)) ↦
        extendFamily _ E.1 X ζ.1) := by
    rw [chamberMassExtraction_restrictFamily_fst]
    exact Complex.conj_eq_iff_im.2 hmE
  exact isRealFamily_chamberSingleScaledCorrection_seam w ρ L α bE M k K' m q αχ ν' 𝒳 p₀ wW wl _
    _ 𝒴 Λp 𝒳' mₖ _ _ (domF := Set.univ) (dom₁' := dom₁') (fun _ _ ↦ Set.mem_univ _)
    (isRealFamily_chamberFluctuationLogarithm_seam w ρ L α bE M k K' m q hχ hL hMo hK'o ν' 𝒳 p₀
      wW wl 𝒴 Λp mₖ _ hlift (fun _ _ ↦ Set.mem_univ _) hmk hmE' Set.univ)

end RealData

end AbelianGauge
