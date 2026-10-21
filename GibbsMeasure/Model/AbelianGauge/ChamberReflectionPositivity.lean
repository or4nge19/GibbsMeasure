/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberLaw
public import GibbsMeasure.Model.AbelianGauge.ReflectionPositivity
public import GibbsMeasure.Model.ChamberDirac.Mirror
public import GibbsMeasure.Specification.RandomField.ReflectionPositivity

/-!
# Reflection positivity of the photon–chamber-fermion law

Let `C` be a chamber mirror (`AffineSignedPerm.ChamberMirror`): a split reflection of the photon
cochains with a compatible split of the chamber sites, a background `seam` and a gauge carrying it
to the adapted twist. For every background `τ₀` invariant under the reflection and trivial on the
cut links, the finite-volume law `chamberLaw` with background `τ₀ · seam` is reflection positive:
`0 ≤ ∫ conj (G (θ c)) G (c)` for every bounded measurable observable `G` of the phases and field
strengths of the closed upper half ([M] Theorem 4.10 = [Q] Theorem 2.5, for scalar observables).

## The proof

The weight is `e^{-‖F‖²/2} |det 𝒟̄|²`. By the Grassmann reflection positivity of the twisted chamber
determinant (`ChamberSplit.normSq_det_chamberDirac_eq_sum`),
`|det 𝒟̄(seam · v)|² = ∑_{t t'} c_{t t'}(v) P_{t t'}(θ* v)⋆ P_{t t'}(v)`, `v = τ₀ · u(c)` the link
field of the configuration; the pair moments `P_{t t'}` depend only on the closed-upper link phases
(`upperLinkField`), and the crossing phases `c_{t t'}` are products of cut-link phases, i.e. charges
on the cut links (`crossCoeff_mul_star_eq_cutCharge`). Each term is the reflected integrand of the
charged photon measure with the observable `G P_{t t'}`, whose integral is nonnegative
(`AbelianGauge.integral_rpIntegrand_nonneg`).

## Main results

* `linkField_reflect`: the link field of the reflected configuration is the reflected link field.
* `AffineSignedPerm.ChamberMirror.weight_smul_conj_mul_eq_sum`: the reflected integrand of the
  law is a finite sum of charged photon integrands.
* `AffineSignedPerm.ChamberMirror.integral_conj_mul_chamberLaw_nonneg`: reflection positivity of
  `chamberLaw` on the observables of the closed upper half, for every Hermitian Clifford family,
  `wᵢ ≥ 0`, `|ρ| ≤ 1` and every real mass; `integral_conj_mul_chamberLaw_seam_nonneg` for the seam
  alone.
* `AffineSignedPerm.ChamberMirror.isReflectionPositiveOn_map_fieldStrength_chamberLaw`: the same
  for the field-strength law, in the vocabulary `RandomField.IsReflectionPositiveOn`.

The Gram representation of the reflected Grassmann functional `Z_𝕋[Θ G' G]` for non-scalar
insertions `G ∈ 𝒢⁺` ([M] Theorem 4.10 in full) is not stated: the functional itself is not
defined for non-scalar insertions (`Model/AbelianGauge/ChamberLaw`, owed). Invariance of the law
under the reflection is not stated here.

## References

* [M] the QED₃ manuscript, Proposition 4.1, (4.3)–(4.10), Theorem 4.10.
* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, Theorem 2.5.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell Matrix AffineSignedPerm Set Real
open scoped ENNReal ComplexConjugate ComplexOrder

namespace AbelianGauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- **The link field of the reflected configuration** is the reflected link field. -/
theorem linkField_reflect (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    linkField (reflect θ r 1 c) = reflectLinkField θ (linkField c) := by
  funext b
  rw [linkField, phase_reflect, AddCircle.toCircle_zsmul]
  rfl

end AbelianGauge

namespace AffineSignedPerm.ChamberMirror

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {p : (Fin (n + 1) → ℤ) →+ X} (C : ChamberMirror p) {s : Type*} [Fintype s] [DecidableEq s]
  {r : ℝ}

/-! ### The crossing phases as charges on the cut links -/

/-- The photon link of a crossing mode (the link under its bond of type `n + 1`). -/
noncomputable def modeLink
    (m : Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) : CubicalCell X (Fin (n + 1)) 1 :=
  bondLink p (Sum.elim (fun j ↦ (C.split.modeEquiv (s := s)).symm j)
    (fun j ↦ (C.split.modeEquiv (s := s)).symm j) (ofLex m)).1.1

open Classical in
/-- The exponent of the link phase of a crossing mode: `∓1` for a `ψ`/`ψ̄` mode of a crossing bond
of type `n + 1` (times the orientation of the bond along its link), `0` otherwise. -/
noncomputable def modeExp
    (m : Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) : ℤ :=
  let q := Sum.elim (fun j ↦ (C.split.modeEquiv (s := s)).symm j)
    (fun j ↦ (C.split.modeEquiv (s := s)).symm j) (ofLex m)
  (if chamberNeighbor p q.1.1 q.2.1 ∉ C.split.upper ∧ q.2.1 = Fin.last (n + 1) then
    ((q.1.1.2.left (q.1.1.2.right 0) : ℤˣ) : ℤ) else 0) *
  Sum.elim (fun _ ↦ -1) (fun _ ↦ 1) (ofLex m)

omit [DecidableEq s] in
/-- **The crossing phases are link phases**: `c_m(v) = v (b_m) ^ (e_m)`. -/
theorem crossCoeff_eq (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (m : Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) :
    C.split.crossCoeff v m = ((v (C.modeLink m) ^ C.modeExp m : Circle) : ℂ) := by
  classical
  have hlast (y : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
      bondPhase p v y i = v (bondLink p y) ^ (if i = Fin.last (n + 1) then
        ((y.2.left (y.2.right 0) : ℤˣ) : ℤ) else 0) := by
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      rw [ite_eq_left rfl, bondPhase_last_eq_zpow]
    · rw [ite_eq_right hi, zpow_zero]
      simp [bondPhase, hi]
  have key (q : C.split.Up × Fin (n + 2) × s) (ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
      (if chamberNeighbor p q.1.1 q.2.1 ∉ C.split.upper then
        ((if ε = 1 then bondPhase p v q.1.1 q.2.1 else (bondPhase p v q.1.1 q.2.1)⁻¹ :
          Circle) : ℂ) else 1) =
        ((v (bondLink p q.1.1) ^ ((if chamberNeighbor p q.1.1 q.2.1 ∉ C.split.upper ∧
          q.2.1 = Fin.last (n + 1) then ((q.1.1.2.left (q.1.1.2.right 0) : ℤˣ) : ℤ) else 0) *
            ε) : Circle) : ℂ) := by
    obtain ⟨⟨y, hy⟩, i, α⟩ := q
    by_cases hc : chamberNeighbor p y i ∉ C.split.upper
    · rw [ite_eq_left hc, hlast y i]
      by_cases hi : i = Fin.last (n + 1)
      · subst hi
        rcases hε with rfl | rfl <;> simp [hc, _root_.zpow_neg]
      · rcases hε with rfl | rfl <;> simp [hc, hi]
    · simp [hc]
  induction m using Lex.rec with | _ m => ?_
  rcases m with j | j
  · have h := key ((C.split.modeEquiv (s := s)).symm j) (-1) (Or.inr rfl)
    simp only [show ((-1 : ℤ) = 1) = False from by decide, ite_false] at h
    exact h
  · have h := key ((C.split.modeEquiv (s := s)).symm j) 1 (Or.inl rfl)
    simp only [ite_true] at h
    exact h

/-- The charge of a crossing mode on the cut links: its link exponent at its link. -/
noncomputable def modeCharge
    (m : Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))
    (b : C.photon.Ct 1) : ℤ :=
  if C.modeLink m = b.1 then C.modeExp m else 0

omit [DecidableEq s] in
/-- A crossing mode with a nonzero link exponent sits over a cut link. -/
theorem modeLink_mem_cut
    (m : Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) (h : C.modeExp m ≠ 0) :
    C.modeLink m ∈ C.photon.toLatticeReflection.cut 1 := by
  classical
  have key (q : C.split.Up × Fin (n + 2) × s)
      (hq : (if chamberNeighbor p q.1.1 q.2.1 ∉ C.split.upper ∧ q.2.1 = Fin.last (n + 1) then
        ((q.1.1.2.left (q.1.1.2.right 0) : ℤˣ) : ℤ) else 0) ≠ 0) :
      bondLink p q.1.1 ∈ C.photon.toLatticeReflection.cut 1 := by
    obtain ⟨⟨y, hy⟩, i, α⟩ := q
    by_cases hc : chamberNeighbor p y i ∉ C.split.upper ∧ i = Fin.last (n + 1)
    · obtain ⟨h1, rfl⟩ := hc
      exact C.bondLink_mem_cut hy h1
    · exact absurd (ite_eq_right hc) hq
  induction m using Lex.rec with | _ m => ?_
  rcases m with j | j
  · exact key _ (left_ne_zero_of_mul h)
  · exact key _ (left_ne_zero_of_mul h)

omit [DecidableEq s] in
theorem zpow_modeExp_eq_prod (v : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (m : Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) :
    v (C.modeLink m) ^ C.modeExp m = ∏ b : C.photon.Ct 1, v b ^ C.modeCharge m b := by
  classical
  by_cases h : C.modeExp m = 0
  · simp [modeCharge, h]
  · rw [Finset.prod_eq_single (⟨C.modeLink m, C.modeLink_mem_cut m h⟩ : C.photon.Ct 1)
      (fun b _ hb ↦ by
        rw [modeCharge, ite_eq_right (fun hb' ↦ hb (Subtype.ext hb'.symm)), zpow_zero])
      (by simp)]
    simp [modeCharge]

/-- The charge on the cut links of a pair of sets of crossing modes. -/
noncomputable def pairCharge
    (tt : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) ×
      Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
        Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) (b : C.photon.Ct 1) : ℤ :=
  ∑ m ∈ tt.1, C.modeCharge m b - ∑ m ∈ tt.2, C.modeCharge m b

theorem zpow_finsetSum {G ι : Type*} [CommGroup G] (a : G) (t : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ t, f i) = ∏ i ∈ t, a ^ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert x t hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, _root_.zpow_add, ih]

omit [DecidableEq s] in
/-- **The crossing phases are a charge on the cut links** ([M] Lemma 4.8): for a background
trivial on the cut links, `c_t c_{t'}⋆ = ∏_b u_b ^ q_b`, `u_b` the phase of the cut link `b`. -/
theorem crossCoeff_mul_star_eq_cutCharge (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (hτ₀ : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (tt : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) ×
      Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
        Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
    (∏ m ∈ tt.1, C.split.crossCoeff (τ₀ * AbelianGauge.linkField c) m) *
        star (∏ m ∈ tt.2, C.split.crossCoeff (τ₀ * AbelianGauge.linkField c) m) =
      AbelianGauge.cutCharge C.photon (C.pairCharge tt) c := by
  have hv (b : C.photon.Ct 1) : (τ₀ * AbelianGauge.linkField c) (b : CubicalCell X _ 1) =
      (AbelianGauge.phase _ r 1 c b).toCircle := by
    rw [Pi.mul_apply, hτ₀ b b.2, one_mul]
    rfl
  set w : (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) → Circle :=
    fun m ↦ (τ₀ * AbelianGauge.linkField c) (C.modeLink m) ^ C.modeExp m with hw
  have h1 (t : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
      ∏ m ∈ t, C.split.crossCoeff (τ₀ * AbelianGauge.linkField c) m =
        Circle.coeHom (∏ m ∈ t, w m) := by
    rw [map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ C.crossCoeff_eq _ m
  have hcirc : (∏ m ∈ tt.1, w m) * (∏ m ∈ tt.2, w m)⁻¹ =
      ∏ b : C.photon.Ct 1, (AbelianGauge.phase _ r 1 c b).toCircle ^ C.pairCharge tt b := by
    simp only [hw, zpow_modeExp_eq_prod, ← hv]
    rw [Finset.prod_comm, Finset.prod_comm (s := tt.2), ← Finset.prod_inv_distrib,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [pairCharge, _root_.zpow_sub, zpow_finsetSum, zpow_finsetSum]
  rw [h1, h1, AbelianGauge.cutCharge, ← hcirc]
  change Circle.coeHom _ * star (Circle.coeHom _) = Circle.coeHom (_ * _)
  rw [map_mul]
  congr 1
  exact (Circle.coe_inv_eq_conj _).symm

/-! ### The observables of the closed upper half -/

open Classical in
/-- **The link field of the closed-upper data**: `τ₀` times the link phases of the upper and
boundary links, extended by `1`. On the data of a configuration it agrees with `τ₀ · u(c)` on the
closed upper half (`bondPhase_upperLinkField`). -/
noncomputable def upperLinkField (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (data : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ)) :
    CubicalCell X (Fin (n + 1)) 1 → Circle :=
  τ₀ * fun b ↦ if h : b ∈ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1 then
    (data.1 ⟨b, h⟩).toCircle else 1

omit [Fintype X] in
theorem bondPhase_upperLinkField (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    {x : X × SignedPerm (Fin (n + 1))} (hx : x ∈ C.split.upper)
    (hy : chamberNeighbor p x (Fin.last (n + 1)) ∈ C.split.upper) :
    bondPhase p (C.upperLinkField τ₀ (AbelianGauge.upperData C.photon c)) x (Fin.last (n + 1)) =
      bondPhase p (τ₀ * AbelianGauge.linkField c) x (Fin.last (n + 1)) := by
  rw [bondPhase_last_eq_zpow, bondPhase_last_eq_zpow]
  congr 1
  simp only [upperLinkField, Pi.mul_apply, dite_eq_left (C.bondLink_mem_upper hx hy)]
  rfl

/-- **The pair moments are observables of the closed upper half.** -/
theorem pairMoment_upperLinkField (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1)
    (tt : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) ×
      Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
        Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
    C.split.pairMoment γ w ρ M (C.upperLinkField τ₀ (AbelianGauge.upperData C.photon c)) tt =
      C.split.pairMoment γ w ρ M (τ₀ * AbelianGauge.linkField c) tt := by
  have h := C.split.upperBlock_congr γ w ρ M (v := C.upperLinkField τ₀
    (AbelianGauge.upperData C.photon c)) (v' := τ₀ * AbelianGauge.linkField c)
    fun x hx hy ↦ C.bondPhase_upperLinkField τ₀ c hx hy
  simp only [ChamberSplit.pairMoment, ChamberSplit.upperMatrix, h]

/-- **The pair moments of the closed-upper data are continuous in its link phases.** -/
theorem continuous_pairMoment_upperLinkField (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (tt : Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
      Fin (Fintype.card (C.split.Up × Fin (n + 2) × s))) ×
      Finset (Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)) ⊕ₗ
        Fin (Fintype.card (C.split.Up × Fin (n + 2) × s)))) :
    Continuous fun a : AbelianGauge.ClosedUpper C.photon 1 → AddCircle r ↦
      C.split.pairMoment γ w ρ M (C.upperLinkField τ₀ (a, 0)) tt := by
  classical
  have hv : Continuous fun a : AbelianGauge.ClosedUpper C.photon 1 → AddCircle r ↦
      C.upperLinkField τ₀ (a, 0) := by
    refine continuous_const.mul (continuous_pi fun b ↦ ?_)
    by_cases h : b ∈ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1
    · simp only [dite_eq_left h]
      exact AddCircle.continuous_toCircle.comp (continuous_apply _)
    · simp only [dite_eq_right h]
      exact continuous_const
  have hD := continuous_chamberDirac p γ w ρ M
  have hA : Continuous fun v : CubicalCell X (Fin (n + 1)) 1 → Circle ↦
      C.split.upperMatrix γ w ρ M v :=
    continuous_matrix fun i j ↦ by
      set a := (C.split.compEquiv (s := s)).symm i
      set b := (C.split.compEquiv (s := s)).symm j
      exact (continuous_apply_apply (a.1.1, a.2) (b.1.1, b.2)).comp hD
  have hG (l : List (Fin (Fintype.card (C.split.Up × s)) ×ₗ Fin 2 → ℂ)) :
      Continuous fun a : AbelianGauge.ClosedUpper C.photon 1 → AddCircle r ↦
        ExteriorAlgebra.gaussianMoment (C.split.upperMatrix γ w ρ M (C.upperLinkField τ₀ (a, 0)))
          l :=
    (ExteriorAlgebra.continuous_gaussianMoment l).comp (hA.comp hv)
  exact (hG _).mul (continuous_star.comp (hG _))

/-! ### Reflection positivity -/

/-- **The reflected integrand of the law is a sum of charged photon integrands** ([M] (4.3),
(4.6)–(4.10)): for a background `τ₀` invariant under the reflection and trivial on the cut links,
`e^{-‖F‖²/2} |det 𝒟̄(τ₀ · seam · u)|² G(θ c)⋆ G(c) = ∑_{t t'} rpIntegrand (G P_{t t'}) q_{t t'}`. -/
theorem weight_smul_conj_mul_eq_sum {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1)
    (Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) → ℂ)
    (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    AbelianGauge.photonFermionWeight p σ w ρ M (τ₀ * C.seam) c •
        (conj (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
          Φ (AbelianGauge.upperData C.photon c)) =
      ∑ tt, AbelianGauge.rpIntegrand C.photon
        (fun data ↦ Φ data * C.split.pairMoment σ w ρ M (C.upperLinkField τ₀ data) tt)
        (C.pairCharge tt) c := by
  set v := τ₀ * AbelianGauge.linkField c with hv
  have hτv : τ₀ * C.seam * AbelianGauge.linkField c = C.seam * v := by
    rw [hv, mul_comm τ₀ C.seam, mul_assoc]
  have hrefl : reflectLinkField C.split.refl v =
      τ₀ * AbelianGauge.linkField (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c) := by
    rw [hv, reflectLinkField_mul, hτ₀, AbelianGauge.linkField_reflect, C.photon_eq]
  have hdet := C.split.normSq_det_chamberDirac_eq_sum M hσσ hσ hρ hw C.seam v C.gauge
    C.gauge_spec
  rw [Complex.real_smul, AbelianGauge.photonFermionWeight, hτv, Complex.ofReal_mul, hdet,
    Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun tt _ ↦ ?_
  rw [hv, C.crossCoeff_mul_star_eq_cutCharge τ₀ hτ₀cut c tt, ← hv, hrefl,
    ← C.pairMoment_upperLinkField, ← C.pairMoment_upperLinkField, AbelianGauge.rpIntegrand]
  simp only [map_mul, Complex.star_def]
  ring

/-- **Reflection positivity of the photon–chamber-fermion law** ([M] Theorem 4.10 = [Q] Theorem 2.5,
scalar observables): for a Hermitian Clifford family `σ`, weights `wᵢ ≥ 0`, `|ρ| ≤ 1`, any mass
`M`, a background `τ₀` invariant under the reflection and trivial on the cut links, and the
adapted seam, every bounded measurable observable `G = Φ ∘ upperData` of the closed upper half
satisfies `0 ≤ ∫ G(θ c)⋆ G(c) d chamberLaw`. -/
theorem integral_conj_mul_chamberLaw_nonneg {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r)
    {Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) → ℂ} (hΦ : Measurable Φ) {K : ℝ}
    (hK : ∀ q, ‖Φ q‖ ≤ K) :
    0 ≤ ∫ c, conj (Φ (AbelianGauge.upperData C.photon
        (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
          Φ (AbelianGauge.upperData C.photon c)
            ∂AbelianGauge.chamberLaw p σ w ρ M (τ₀ * C.seam) r := by
  have : Fact (0 < r) := ⟨hr⟩
  have hbound (tt) : ∃ L, ∀ data : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ),
      ‖C.split.pairMoment σ w ρ M (C.upperLinkField τ₀ data) tt‖ ≤ L := by
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn
      (C.continuous_pairMoment_upperLinkField (r := r) σ w ρ M τ₀ tt).continuousOn
    exact ⟨L, fun data ↦ hL data.1 (mem_univ _)⟩
  have hmeas (tt) : Measurable fun data : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) ↦
        Φ data * C.split.pairMoment σ w ρ M (C.upperLinkField τ₀ data) tt :=
    hΦ.mul ((C.continuous_pairMoment_upperLinkField (r := r) σ w ρ M τ₀ tt).measurable.comp
      measurable_fst)
  have hΨ (tt) : ∃ L, ∀ data : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ),
      ‖Φ data * C.split.pairMoment σ w ρ M (C.upperLinkField τ₀ data) tt‖ ≤ L := by
    obtain ⟨L, hL⟩ := hbound tt
    refine ⟨K * L, fun data ↦ ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hK _) (hL _) (norm_nonneg _) ((norm_nonneg _).trans (hK data))
  have hsum : ∫ c, AbelianGauge.photonFermionWeight p σ w ρ M (τ₀ * C.seam) c •
      (conj (Φ (AbelianGauge.upperData C.photon
        (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
          Φ (AbelianGauge.upperData C.photon c)) =
      ∑ tt, ∫ c, AbelianGauge.rpIntegrand C.photon
        (fun data ↦ Φ data * C.split.pairMoment σ w ρ M (C.upperLinkField τ₀ data) tt)
        (C.pairCharge tt) c := by
    simp_rw [C.weight_smul_conj_mul_eq_sum hσ hσσ hw hρ M hτ₀ hτ₀cut Φ]
    refine integral_finsetSum _ fun tt _ ↦ ?_
    obtain ⟨L, hL⟩ := hΨ tt
    exact AbelianGauge.integrable_rpIntegrand C.photon hr (hmeas tt) hL _
  rw [AbelianGauge.integral_chamberLaw, hsum, Complex.real_smul]
  refine mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 (integral_nonneg
    (AbelianGauge.photonFermionWeight_nonneg p σ w ρ M _)))) (Finset.sum_nonneg fun tt _ ↦ ?_)
  obtain ⟨L, hL⟩ := hΨ tt
  exact AbelianGauge.integral_rpIntegrand_nonneg C.photon hr (hmeas tt) hL _

open Classical in
/-- **Reflection positivity of the field-strength law** in the random-field vocabulary: the image
of `chamberLaw` under `c ↦ F(c)` is reflection positive for the oriented pullback of the photon
reflection, on the observables of the closed upper plaquettes. This is the finite-volume input of
the infinite-volume reflection positivity (`RandomField.IsReflectionPositiveOn.of_map`). -/
theorem isReflectionPositiveOn_map_fieldStrength_chamberLaw {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw p σ w ρ M (τ₀ * C.seam) r).map
        (AbelianGauge.fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1))
      (CubicalCochain.pullback C.photon.toFun C.photon.dirs C.photon.sign
        (fun μ ↦ p (Pi.single μ 1)) (1 + 1))
      (C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1)) := by
  intro G hG hb
  obtain ⟨K, hK⟩ := hb
  have hGm : Measurable G := hG.mono cylinderEvents_le_pi le_rfl
  have hdep := hG.dependsOn_of_cylinderEvents
  set ext : (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
      CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ :=
    fun d σ ↦ if h : σ ∈ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1)
      then d ⟨σ, h⟩ else 0 with hext
  have hextm : Measurable ext := by
    refine Measurable.of_eval fun σ ↦ ?_
    by_cases h : σ ∈ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1)
    · simp only [hext, dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [hext, dite_eq_right h]
      exact measurable_const
  have hG' (c : AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
      G (AbelianGauge.fieldStrength _ r 1 c) = G (ext (AbelianGauge.upperData C.photon c).2) :=
    hdep fun σ hσ ↦ by
      rw [hext]
      dsimp only
      rw [dite_eq_left hσ]
      rfl
  have hfs := AbelianGauge.measurable_fieldStrength (e := fun μ ↦ p (Pi.single μ 1)) (r := r)
    (k := 1)
  have hθm := (LinearMap.continuous_of_finiteDimensional (CubicalCochain.pullback (R := ℝ)
    C.photon.toFun C.photon.dirs C.photon.sign (fun μ ↦ p (Pi.single μ 1)) (1 + 1))).measurable
  rw [integral_map (f := fun F ↦ conj (G (CubicalCochain.pullback C.photon.toFun C.photon.dirs
    C.photon.sign (fun μ ↦ p (Pi.single μ 1)) (1 + 1) F)) * G F) hfs.aemeasurable
    ((Complex.continuous_conj.measurable.comp (hGm.comp hθm)).mul hGm).aestronglyMeasurable]
  simp_rw [← AbelianGauge.fieldStrength_reflect]
  simp_rw [hG']
  exact C.integral_conj_mul_chamberLaw_nonneg hσ hσσ hw hρ M hτ₀ hτ₀cut hr
    ((hGm.comp hextm).comp measurable_snd) (K := K) fun q ↦ hK _

/-- **Reflection positivity with the seam as the only background**: the adapted character that
is trivial along the mirror (`τ₀ = 1`). -/
theorem integral_conj_mul_chamberLaw_seam_nonneg {σ : Fin (n + 1) → Matrix s s ℂ}
    (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) → ℂ} (hΦ : Measurable Φ) {K : ℝ}
    (hK : ∀ q, ‖Φ q‖ ≤ K) :
    0 ≤ ∫ c, conj (Φ (AbelianGauge.upperData C.photon
        (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
          Φ (AbelianGauge.upperData C.photon c) ∂AbelianGauge.chamberLaw p σ w ρ M C.seam r := by
  have h := C.integral_conj_mul_chamberLaw_nonneg hσ hσσ hw hρ M (τ₀ := 1)
    (reflectLinkField_one _) (fun _ _ ↦ rfl) hr hΦ hK
  rwa [one_mul] at h

end AffineSignedPerm.ChamberMirror
