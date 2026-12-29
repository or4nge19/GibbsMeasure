/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationRowsJet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocalSupForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalEquationCurved

/-!
# The current part of the form `β` of CMP 102 (99) in coordinates, bilinearly

T. Bałaban, CMP 102 (1985), 277, (79): the current part `⟨H C^{(2)}(A′, A″), J⟩` of the form of
`Δ₁` is, in the coordinates of a real basis, the bilinear form of the matrix `Ξ` of the second jets
of the real rows at the multiplier from the current (CMP 99 (1985), 389, (3.134)–(3.136)).

* `fderiv_fderiv_apply_sum_smul_sum_smul'`: the second derivative on two finite sums;
* `apply_toFun_eq_dotProduct_secondJet_mulVec`: `J (H y) = ⟨v, Ξ v′⟩` for the second jets `y` of
  the rows at Hermitian `u`, `u′` with coordinates `v`, `v′`, when `J (H δ_p (b i))` is real
  (the polarised form of `re_apply_toFun_eq_re_star_dotProduct_secondJet_mulVec`).
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

attribute [local instance] instDecidableEqLevelBondRows instDecidableEqRetainedRows

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]

omit [Fintype ι] [LinearOrder ι] in
/-- **The second derivative of a real row on two finite sums**:
`D²g(0) (∑ r_p e_p) (∑ r′_q e′_q) = ∑_p ∑_q r_p r′_q D²g(0) e_p e′_q`. -/
theorem fderiv_fderiv_apply_sum_smul_sum_smul' {L N K : ℕ} {σ : Type*} [Fintype σ]
    (g : FineField ι A L N K → selfAdjoint A) (r r' : σ → ℝ) (e e' : σ → FineField ι A L N K) :
    fderiv ℝ (fderiv ℝ g) 0 (∑ p, r p • e p) (∑ q, r' q • e' q) =
      ∑ p, ∑ q, (r p * r' q) • fderiv ℝ (fderiv ℝ g) 0 (e p) (e' q) := by
  rw [map_sum (fderiv ℝ (fderiv ℝ g) 0), _root_.sum_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_smul, _root_.smul_apply, map_sum (fderiv ℝ (fderiv ℝ g) 0 (e p)), Finset.smul_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_smul, smul_smul]

/-- **The current pairing of the second jet through a lift, bilinearly** (CMP 102 (1985), 277,
(79), polarised): if `J (H δ_p (b i))` is real for every retained row `p` and colour `i`, and the
rows of `y` are the second jets `D²Q_c(0) u u′` of the real rows at Hermitian fields `u`, `u′`,
then `J (H y) = v ⬝ Ξ v′` for the coordinates `v`, `v′` of `u`, `u′` and the matrix `Ξ` of the
second jets at the multiplier `φ_{(c, i)} = Re J (H δ_p (b i))` on the bond `c` of the levels of
the retained row `p`, `0` on the other bonds. -/
theorem apply_toFun_eq_dotProduct_secondJet_mulVec [FiniteDimensional ℂ A]
    {κ P : Type*} [Fintype κ] [Fintype P]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L N K Mc : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
    (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
    (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ)
    (hJ : ∀ (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (i : κ),
      (J (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).im = 0)
    (u u' : FineField ι A L N K) (y : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A)
    (hy : ∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j), y j c =
      ((fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W j Y c.1)) 0 u u' : selfAdjoint A) : A))
    (φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ)
    (hφm : ∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      if retainedLevelBond hΩ s.1 s.2 = c then (J (ScaledSup.toFun (H fun j c' ↦
        (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
          ⟨j, c'⟩))).re else 0 : ℝ) : ℂ))
    (Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
      (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ)
    (hΞ : Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ))) :
    J (ScaledSup.toFun (H y)) =
      (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
        ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) ⬝ᵥ
          (Ξ *ᵥ fun r ↦ ((b.repr (u' ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) := by
  obtain ⟨vr, hvr⟩ : ∃ vr : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ,
      vr = fun r ↦ b.repr (u ⟨r.1.1, r.1.2⟩) r.2 := ⟨_, rfl⟩
  obtain ⟨vr', hvr'⟩ : ∃ vr' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℝ,
      vr' = fun r ↦ b.repr (u' ⟨r.1.1, r.1.2⟩) r.2 := ⟨_, rfl⟩
  obtain ⟨φ', hφ'⟩ : ∃ φ' : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → κ → ℝ,
      φ' = fun s i ↦ (J (ScaledSup.toFun (H fun j c' ↦ (Pi.single s (b i : A) :
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩))).re := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ : ∃ X : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → κ →
      (((ι → ZMod (towerSize L N K)) × ι) × κ) → (((ι → ZMod (towerSize L N K)) × ι) × κ) → ℝ,
      X = fun s i p q ↦ b.repr (fderiv ℝ (fderiv ℝ (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W s.1 Y s.2.1)) 0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2))
          (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i := ⟨_, rfl⟩
  -- the left side, row by row
  have hL : J (ScaledSup.toFun (H y)) =
      ((∑ s, ∑ i, ∑ p, ∑ q, vr p * (φ' s i * X s i p q) * vr' q : ℝ) : ℂ) := by
    rw [apply_toFun_eq_sum_repr_mul_apply_toFun_single b S H J y, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hJs : J (ScaledSup.toFun (H fun j c' ↦ (Pi.single s (b i : A) :
        (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A) ⟨j, c'⟩)) = ((φ' s i : ℝ) : ℂ) := by
      rw [hφ']
      exact Complex.ext (by simp) (by simp [hJ s i])
    have hrow : b.ofSelfAdjoint.repr (y s.1 s.2) i =
        ((∑ p, ∑ q, vr p * vr' q * X s i p q : ℝ) : ℂ) := by
      rw [hy, Module.Basis.ofSelfAdjoint_repr_coe]
      congr 1
      conv_lhs => rw [eq_sum_repr_smul_single b u, eq_sum_repr_smul_single b u']
      rw [fderiv_fderiv_apply_sum_smul_sum_smul' (fun Y : FineField ι A L N K ↦
        towerNewCoord contourFamily W s.1 Y s.2.1), map_sum, Finsupp.coe_finsetSum,
        Finset.sum_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_smul, Finsupp.smul_apply, smul_eq_mul, hX, hvr, hvr']
    rw [hrow, hJs, ← Complex.ofReal_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    ring
  have hφm' : ∀ c i, φm c i = ∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
      if retainedLevelBond hΩ s.1 s.2 = c then ((φ' s i : ℝ) : ℂ) else 0 := by
    intro c i
    rw [hφm, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs
    · rw [hφ']
    · exact Complex.ofReal_zero
  -- the entries of `Ξ`
  have hΞpq : ∀ p q, Ξ p q = ((∑ s, ∑ i, φ' s i * X s i p q : ℝ) : ℂ) := by
    intro p q
    rw [hΞ, Matrix.of_apply]
    simp only [hφm', Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    have h1 : ∀ i : κ, (∑ c, ∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then ((φ' s i : ℝ) : ℂ) *
          ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ) else 0) = ∑ s, ((φ' s i * X s i p q : ℝ) : ℂ) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), Complex.ofReal_mul, hX]
      beta_reduce
      rw [fderiv_fderiv_towerNewCoord_retainedLevelBond hΩ]
    simp only [h1]
    push_cast
    exact Finset.sum_comm
  -- the right side
  have hv : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (u ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = fun r ↦ (vr r : ℂ) := by rw [hvr]
  have hv' : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
      ((b.repr (u' ⟨r.1.1, r.1.2⟩) r.2 : ℝ) : ℂ)) = fun r ↦ (vr' r : ℂ) := by rw [hvr']
  have hR : (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦ (vr r : ℂ)) ⬝ᵥ
      (Ξ *ᵥ fun r ↦ (vr' r : ℂ)) =
      ((∑ p, ∑ q, ∑ s, ∑ i, vr p * (φ' s i * X s i p q) * vr' q : ℝ) : ℂ) := by
    simp only [dotProduct, mulVec, hΞpq]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦
      Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hswap : ∑ p, ∑ q, ∑ s, ∑ i, vr p * (φ' s i * X s i p q) * vr' q =
      ∑ s, ∑ i, ∑ p, ∑ q, vr p * (φ' s i * X s i p q) * vr' q := by
    calc ∑ p, ∑ q, ∑ s, ∑ i, vr p * (φ' s i * X s i p q) * vr' q =
          ∑ p, ∑ q, ∑ x : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ,
            vr p * (φ' x.1 x.2 * X x.1 x.2 p q) * vr' q := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ p, ∑ x : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ, ∑ q,
            vr p * (φ' x.1 x.2 * X x.1 x.2 p q) * vr' q :=
          Finset.sum_congr rfl fun p _ ↦ Finset.sum_comm
      _ = ∑ x : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) × κ, ∑ p, ∑ q,
            vr p * (φ' x.1 x.2 * X x.1 x.2 p q) * vr' q := Finset.sum_comm
      _ = _ := Fintype.sum_prod_type _
  rw [hv, hv', hR, hL, hswap]

/-- **A bilinear form on scaled fields is determined on self-adjoint fields**: two `ℂ`-bilinear
forms on `ScaledSup S` (fields with values in a C⋆-algebra) that agree on every pair of fields with
self-adjoint values are equal (`z = Re z + i Im z`). -/
theorem eq_of_forall_apply_ofFun_coe {X P : Type*} {S : ScaledSupData ℂ X P A}
    {B₁ B₂ : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ}
    (h : ∀ u u' : X → selfAdjoint A, B₁ (ScaledSup.ofFun S fun l ↦ (u l : A))
      (ScaledSup.ofFun S fun l ↦ (u' l : A)) = B₂ (ScaledSup.ofFun S fun l ↦ (u l : A))
        (ScaledSup.ofFun S fun l ↦ (u' l : A))) :
    B₁ = B₂ := by
  have hdec : ∀ Z : ScaledSup S, Z = ScaledSup.ofFun S (fun l ↦
      ((realPart (ScaledSup.toFun Z l) : selfAdjoint A) : A)) + Complex.I • ScaledSup.ofFun S
        (fun l ↦ ((imaginaryPart (ScaledSup.toFun Z l) : selfAdjoint A) : A)) := fun Z ↦ by
    have hZ : ScaledSup.toFun Z = fun l ↦
        ((realPart (ScaledSup.toFun Z l) : selfAdjoint A) : A) +
          Complex.I • ((imaginaryPart (ScaledSup.toFun Z l) : selfAdjoint A) : A) :=
      funext fun l ↦ (realPart_add_I_smul_imaginaryPart _).symm
    exact (congrArg (ScaledSup.ofFun S) hZ).trans rfl
  refine LinearMap.ext₂ fun x δ ↦ ?_
  rw [hdec x, hdec δ]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h]

/-- **The current part of `β` in coordinates, at every pair of complex fields** (CMP 102 (1985),
277, (79); CMP 99 (1985), 389, (3.134)–(3.136)): at a background with the layer bound
`‖W(∂p) - 1‖ ≤ α ℓ(p)⁻²`, on every scaled space, if `J (H δ_p (b i))` is real for every retained
row `p` and colour `i`, then `J (H (Φ″(0) x δ)) = c(x) ⬝ Ξ c(δ)` for all fields `x`, `δ`, with `c`
the coordinates in `b.ofSelfAdjoint` and `Ξ` the matrix of
`apply_toFun_eq_dotProduct_secondJet_mulVec`. Proof: that theorem on self-adjoint fields
(`exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer`) and
`eq_of_forall_apply_ofFun_coe`. -/
theorem exists_apply_toFun_secondJet_eq_dotProduct_of_layer
    [FiniteDimensional ℂ A] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ α₀ > 0, ∃ ν₁ : ℕ, ∀ (N K Mc : ℕ) [NeZero N], ν₁ ≤ N →
      ∀ (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (hΩ : IsDomainSequence L N K Mc ϱ Ω), 2 * (Fintype.card ι + 1) * L ≤ ϱ →
      ∀ (W : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (α : ℝ), 0 ≤ α → α ≤ α₀ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
          α / layerScale L K Ω p.site ^ 2) →
      ∀ {P : Type*} [Fintype P]
        (S : ScaledSupData ℂ (LatticeLink (ι → ZMod (towerSize L N K)) ι) P A)
        (H : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ] ScaledSup S)
        (J : (LatticeLink (ι → ZMod (towerSize L N K)) ι → A) →L[ℂ] ℂ),
      (∀ (s : Σ j : Fin (K + 1), retainedBonds L N K Ω j) (i : κ),
        (J (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).im = 0) →
      ∀ φm : LevelBond (univ : Finset (ι → ZMod (towerSize L N K))) L K Ω → κ → ℂ,
      (∀ c i, φm c i = ((∑ s : (Σ j : Fin (K + 1), retainedBonds L N K Ω j),
        if retainedLevelBond hΩ s.1 s.2 = c then (J (ScaledSup.toFun (H fun j c' ↦
          (Pi.single s (b i : A) : (Σ j : Fin (K + 1), retainedBonds L N K Ω j) → A)
            ⟨j, c'⟩))).re else 0 : ℝ) : ℂ)) →
      ∀ Ξ : Matrix (((ι → ZMod (towerSize L N K)) × ι) × κ)
          (((ι → ZMod (towerSize L N K)) × ι) × κ) ℂ,
      Ξ = Matrix.of (fun p q : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
          ∑ c, ∑ i : κ, φm c i * ((b.repr (fderiv ℝ (fun Yf : FineField ι A L N K ↦
            fderiv ℝ (fun Y : FineField ι A L N K ↦ towerNewCoord contourFamily W
              (K - (c.1.1.1 : ℕ)) Y ⟨towerIndex L N K (K - (c.1.1.1 : ℕ)) c.1.1.2, c.1.2⟩) Yf)
                0 (Pi.single ⟨p.1.1, p.1.2⟩ (b p.2)) (Pi.single ⟨q.1.1, q.1.2⟩ (b q.2))) i :
                  ℝ) : ℂ)) →
      ∀ x δ : ScaledSup S,
        J (ScaledSup.toFun (H (fderiv ℂ (fderiv ℂ (fun Z : ScaledSup S ↦
          structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))) 0
            x δ))) =
          (fun r : ((ι → ZMod (towerSize L N K)) × ι) × κ ↦
            b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
            (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) := by
  classical
  obtain ⟨α₀, hα₀, ν₁, H3⟩ :=
    exists_fderiv_fderiv_structureNewCoordC_apply_eq_coe_of_layer (ι := ι) (A := A) hL
  refine ⟨α₀, hα₀, ν₁, fun N K Mc _ hN ϱ Ω hΩ hϱ W α hα hαα hW P _ S H J hJ φm hφm Ξ hΞ ↦ ?_⟩
  obtain ⟨cL, hcL⟩ : ∃ cL : ScaledSup S →ₗ[ℂ] (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      ∀ Z, cL Z = fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun Z ⟨r.1.1, r.1.2⟩) r.2 :=
    ⟨LinearMap.pi fun r ↦ (b.ofSelfAdjoint.coord r.2) ∘ₗ
        (LinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N K)) ι ↦ A)
          ⟨r.1.1, r.1.2⟩) ∘ₗ (ScaledSup.equiv S).toLinearMap,
      fun Z ↦ funext fun r ↦ by simp⟩
  obtain ⟨g, hg⟩ : ∃ g : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →ₗ[ℂ] ℂ,
      ∀ y, g y = J (ScaledSup.toFun (H y)) :=
    ⟨(J.comp ((ScaledSup.equiv S).toContinuousLinearMap.comp H)).toLinearMap, fun _ ↦ rfl⟩
  have key := eq_of_forall_apply_ofFun_coe (S := S)
    (B₁ := (fderiv ℂ (fderiv ℂ (fun Z : ScaledSup S ↦
      structureNewCoordC contourFamily W (retainedBonds L N K Ω) (ScaledSup.toFun Z))) 0
        ).toLinearMap₁₂.compr₂ g)
    (B₂ := (Matrix.toLinearMap₂' ℂ Ξ).compl₁₂ cL cL) fun u u' ↦ by
      rw [LinearMap.compr₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply, hg,
        LinearMap.compl₁₂_apply, Matrix.toLinearMap₂'_apply', hcL, hcL]
      simp only [ScaledSup.toFun_ofFun, Module.Basis.ofSelfAdjoint_repr_coe]
      exact apply_toFun_eq_dotProduct_secondJet_mulVec b hΩ W S H J hJ u u' _
        (fun j c ↦ H3 N K Mc hN ϱ Ω hΩ hϱ W α hα hαα hW S u u' j c) φm hφm Ξ hΞ
  intro x δ
  have h1 := congrArg (fun B : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ ↦ B x δ) key
  rw [LinearMap.compr₂_apply, ContinuousLinearMap.toLinearMap₁₂_apply, hg,
    LinearMap.compl₁₂_apply, Matrix.toLinearMap₂'_apply', hcL, hcL] at h1
  exact h1

/-- **A coordinate in `b.ofSelfAdjoint` is bounded by the norm**:
`‖c_c(y)‖ ≤ C_b ‖y‖`, `C_b = ∑_c ‖coord c‖`. -/
theorem norm_ofSelfAdjoint_repr_le [FiniteDimensional ℂ A] {κ : Type*} [Fintype κ]
    (b : Module.Basis κ ℝ (selfAdjoint A)) (y : A) (c : κ) :
    ‖b.ofSelfAdjoint.repr y c‖ ≤
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) * ‖y‖ := by
  have h := (LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c)).le_opNorm y
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply] at h
  exact h.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum
    (f := fun c' ↦ ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ c)) (norm_nonneg y))

/-- **A symmetric matrix in the sup form maps the scale `ℓ⁻¹` to the scale `ℓ⁻³`, on the
coordinates of a scaled field**: on nested domains separated by `ϱ ≥ 2 R L`, for `Ξ` with
`Ξ(b′, b) = Ξ(b, b′)` and `‖(Ξ v)(y)‖ ≤ e ℓ(y)⁻² sup_{dist(y′, y) ≤ R ℓ(y)} ‖v(y′)‖`, on every
scaled space whose value weights are at least `ℓ`, every entry of `Ξ c(x)` is at most
`C_b L √#κ e ℓ⁻³ ‖x‖` (`c` the coordinates in `b.ofSelfAdjoint`). -/
theorem norm_mulVec_repr_le_of_supForm [FiniteDimensional ℂ A] {κ P : Type*} [Fintype κ]
    [Fintype P] (b : Module.Basis κ ℝ (selfAdjoint A)) {n L k : ℕ} [NeZero n]
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hsym : ∀ p q, Ξ q p = Ξ p q)
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A)
    (hS : ∀ l, layerScale L k Ω l.site ≤ S.weight l) (x : ScaledSup S)
    (bb : ((ι → ZMod n) × ι) × κ) :
    ‖(Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) bb‖ ≤
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) *
        (L * (√(Fintype.card κ) * e)) * (layerScale L k Ω bb.1.1 ^ 3)⁻¹ * ‖x‖ := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ,
      Cb = ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := ⟨_, rfl⟩
  rw [← hCb]
  have hCb0 : 0 ≤ Cb := hCb ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hℓ : ∀ z : ι → ZMod n, 0 < layerScale L k Ω z := fun z ↦ layerScale_pos (by omega) z
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  obtain ⟨y, i⟩ := bb
  -- the values of `x` on the range of the row
  have hxv : ∀ b' : ((ι → ZMod n) × ι) × κ, Ξ (y, i) b' ≠ 0 →
      ‖b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩) b'.2‖ ≤
        Cb * (L * (layerScale L k Ω y.1)⁻¹) * ‖x‖ := by
    intro b' h0
    have h1 := norm_ofSelfAdjoint_repr_le b (ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩) b'.2
    rw [← hCb] at h1
    have h3 : layerScale L k Ω b'.1.1 * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖ ≤ ‖x‖ :=
      (mul_le_mul_of_nonneg_right (hS ⟨b'.1.1, b'.1.2⟩) (norm_nonneg _)).trans
        (ScaledSup.weight_mul_norm_le x ⟨b'.1.1, b'.1.2⟩)
    have hs : layerScale L k Ω y.1 ≤ L * layerScale L k Ω b'.1.1 :=
      layerScale_le_mul_of_apply_ne_zero_of_norm_euclideanField_mulVec_le_iSup hL hΩ hsep hR hϱ
        Ξ hΞ (b := b') (b' := (y, i)) (by rw [hsym]; exact h0)
    have hy0 := hℓ y.1
    have h5 : layerScale L k Ω y.1 * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖ ≤ L * ‖x‖ :=
      calc layerScale L k Ω y.1 * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖
          ≤ L * layerScale L k Ω b'.1.1 * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖ :=
            mul_le_mul_of_nonneg_right hs (norm_nonneg _)
        _ = L * (layerScale L k Ω b'.1.1 * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖) := by ring
        _ ≤ L * ‖x‖ := mul_le_mul_of_nonneg_left h3 hL0
    have h4 : ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖ ≤ L * (layerScale L k Ω y.1)⁻¹ * ‖x‖ :=
      calc ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖ = (layerScale L k Ω y.1)⁻¹ *
            (layerScale L k Ω y.1 * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖) :=
            (inv_mul_cancel_left₀ hy0.ne' _).symm
        _ ≤ (layerScale L k Ω y.1)⁻¹ * (L * ‖x‖) :=
            mul_le_mul_of_nonneg_left h5 (inv_nonneg.2 hy0.le)
        _ = L * (layerScale L k Ω y.1)⁻¹ * ‖x‖ := by ring
    calc ‖b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩) b'.2‖
        ≤ Cb * ‖ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩‖ := h1
      _ ≤ Cb * (L * (layerScale L k Ω y.1)⁻¹ * ‖x‖) := mul_le_mul_of_nonneg_left h4 hCb0
      _ = Cb * (L * (layerScale L k Ω y.1)⁻¹) * ‖x‖ := by ring
  have hsum := sum_norm_apply_le_of_norm_euclideanField_mulVec_le_iSup Ξ _ _ hΞ y
    (div_nonneg he (pow_nonneg (hℓ y.1).le 2)) i
  have hM : 0 ≤ Cb * (L * (layerScale L k Ω y.1)⁻¹) * ‖x‖ :=
    mul_nonneg (mul_nonneg hCb0 (mul_nonneg hL0 (inv_nonneg.2 (hℓ y.1).le))) (norm_nonneg x)
  calc ‖(Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) (y, i)‖
      ≤ ∑ b', ‖Ξ (y, i) b'‖ *
          ‖b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨b'.1.1, b'.1.2⟩) b'.2‖ := by
        simp only [mulVec, dotProduct]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' _ ↦ (norm_mul_le _ _))
    _ ≤ ∑ b', ‖Ξ (y, i) b'‖ * (Cb * (L * (layerScale L k Ω y.1)⁻¹) * ‖x‖) := by
        refine Finset.sum_le_sum fun b' _ ↦ ?_
        rcases eq_or_ne (Ξ (y, i) b') 0 with h0 | h0
        · rw [h0, norm_zero, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (hxv b' h0) (norm_nonneg _)
    _ = (∑ b', ‖Ξ (y, i) b'‖) * (Cb * (L * (layerScale L k Ω y.1)⁻¹) * ‖x‖) := by
        rw [Finset.sum_mul]
    _ ≤ √(Fintype.card κ) * (e / layerScale L k Ω y.1 ^ 2) *
          (Cb * (L * (layerScale L k Ω y.1)⁻¹) * ‖x‖) := mul_le_mul_of_nonneg_right hsum hM
    _ = Cb * (L * (√(Fintype.card κ) * e)) * (layerScale L k Ω y.1 ^ 3)⁻¹ * ‖x‖ := by
        ring

/-- **The bilinear form of a symmetric matrix in the sup form on a single link is of the scale
`ℓ⁻³`**: under the hypotheses of `norm_mulVec_repr_le_of_supForm`,
`‖c(δ_l u) ⬝ Ξ c(x)‖ ≤ C_b² #κ L √#κ e ℓ(l)⁻³ ‖u‖ ‖x‖` for every link `l` and value `u`. -/
theorem norm_dotProduct_single_mulVec_repr_le_of_supForm [FiniteDimensional ℂ A] {κ P : Type*}
    [Fintype κ] [Fintype P] (b : Module.Basis κ ℝ (selfAdjoint A)) {n L k : ℕ} [NeZero n]
    {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ} (hL : 1 ≤ L)
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hsym : ∀ p q, Ξ q p = Ξ p q)
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A)
    (hS : ∀ l, layerScale L k Ω l.site ≤ S.weight l) (l : LatticeLink (ι → ZMod n) ι) (u : A)
    (x : ScaledSup S) :
    ‖(fun r : ((ι → ZMod n) × ι) × κ ↦ b.ofSelfAdjoint.repr
        (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2)‖ ≤
      (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) ^ 2 *
        Fintype.card κ * (L * (√(Fintype.card κ) * e)) * (layerScale L k Ω l.site ^ 3)⁻¹ *
          ‖u‖ * ‖x‖ := by
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ,
      Cb = ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ := ⟨_, rfl⟩
  rw [← hCb]
  have hCb0 : 0 ≤ Cb := hCb ▸ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = Cb * ‖u‖ *
      (Cb * (L * (√(Fintype.card κ) * e)) * (layerScale L k Ω l.site ^ 3)⁻¹ * ‖x‖) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    rw [hX]
    have := layerScale_pos (k := k) (Ω := Ω) (by omega : 0 < L) l.site
    positivity
  have hw : ∀ r : ((ι → ZMod n) × ι) × κ, ‖b.ofSelfAdjoint.repr
      (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) ⟨r.1.1, r.1.2⟩) r.2‖ *
      ‖(Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) r‖ ≤
        if (⟨r.1.1, r.1.2⟩ : LatticeLink (ι → ZMod n) ι) = l then X else 0 := by
    intro r
    by_cases h : (⟨r.1.1, r.1.2⟩ : LatticeLink (ι → ZMod n) ι) = l
    · rw [ite_eq_left h, ScaledSup.toFun_ofFun, h, Pi.single_eq_same, hX]
      have h1 := norm_ofSelfAdjoint_repr_le b u r.2
      rw [← hCb] at h1
      have h2 := norm_mulVec_repr_le_of_supForm b hL hΩ hsep hR hϱ he Ξ hsym hΞ S hS x r
      rw [← hCb] at h2
      have hs : r.1.1 = l.site := congrArg LatticeLink.site h
      rw [hs] at h2
      exact mul_le_mul h1 h2 (norm_nonneg _) (mul_nonneg hCb0 (norm_nonneg _))
    · rw [ite_eq_right h, ScaledSup.toFun_ofFun, Pi.single_eq_of_ne h, map_zero,
        Finsupp.zero_apply, norm_zero, zero_mul]
  have hcount : ∑ r : ((ι → ZMod n) × ι) × κ,
      (if (⟨r.1.1, r.1.2⟩ : LatticeLink (ι → ZMod n) ι) = l then X else 0) =
        Fintype.card κ * X := by
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single (l.site, l.dir) fun p hp ↦ ?_]
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl
    · refine Finset.sum_eq_zero fun c _ ↦ ite_eq_right fun h ↦ hp ?_
      rw [← h]
  calc _ ≤ ∑ r : ((ι → ZMod n) × ι) × κ, ‖b.ofSelfAdjoint.repr
          (ScaledSup.toFun (ScaledSup.ofFun S (Pi.single l u)) ⟨r.1.1, r.1.2⟩) r.2‖ *
          ‖(Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2) r‖ := by
        simp only [dotProduct]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ norm_mul_le _ _)
    _ ≤ ∑ r : ((ι → ZMod n) × ι) × κ,
          (if (⟨r.1.1, r.1.2⟩ : LatticeLink (ι → ZMod n) ι) = l then X else 0) :=
        Finset.sum_le_sum fun r _ ↦ hw r
    _ = Fintype.card κ * X := hcount
    _ = _ := by rw [hX]; ring

section Trace

variable {κ : Type*} [Fintype κ] [DecidableEq κ] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)

include htr hb in
/-- **A bilinear form of a symmetric matrix in the sup form is the trace pairing with an operator
into `|·|_(-3)`** (the print's `Δ^{(2)}_π`, small in the weighted norms; T. Bałaban, CMP 99 (1985),
389, (3.134)–(3.137)): under the hypotheses of `norm_dotProduct_single_mulVec_repr_le_of_supForm`,
a bilinear form `ξ` on `ScaledSup S` with `ξ δ x = c(δ) ⬝ Ξ c(x)` is
`ξ δ x = ∑_l τ (δ_l (Ξ_S x)_l)` for a linear `Ξ_S` into the fields of the norm `|·|_(-3)` with
`|Ξ_S x|_(-3) ≤ C_b² #κ L √#κ e ∑_c ‖b_c‖² ‖x‖` (`Ξ_S x` the dual gradient of `ξ(·, x)`). -/
theorem exists_sum_trace_mul_eq_and_norm_le_of_supForm [FiniteDimensional ℂ A] {P : Type*}
    [Fintype P] {n L k : ℕ} [NeZero n] [NeZero L] {Ω : ℕ → Finset (ι → ZMod n)} {ϱ R e : ℝ}
    (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y :
        ℝ))
    (hR : 0 ≤ R) (hϱ : 2 * R * L ≤ ϱ) (he : 0 ≤ e)
    (Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ)
    (hsym : ∀ p q, Ξ q p = Ξ p q)
    (hΞ : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι),
      ‖euclideanField (Ξ *ᵥ v) x‖ ≤ e / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι //
          ((SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist
            y.1 x.1 : ℝ) ≤ R * layerScale L k Ω x.1}, ‖euclideanField v y.1‖)
    (S : ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) P A)
    (hS : ∀ l, layerScale L k Ω l.site ≤ S.weight l)
    (ξ : ScaledSup S →ₗ[ℂ] ScaledSup S →ₗ[ℂ] ℂ)
    (hξ : ∀ δ x, ξ δ x = (fun r : ((ι → ZMod n) × ι) × κ ↦
      b.ofSelfAdjoint.repr (ScaledSup.toFun δ ⟨r.1.1, r.1.2⟩) r.2) ⬝ᵥ
        (Ξ *ᵥ fun r ↦ b.ofSelfAdjoint.repr (ScaledSup.toFun x ⟨r.1.1, r.1.2⟩) r.2)) :
    ∃ Ξs : ScaledSup S →ₗ[ℂ] ScaledSup (ScaledSupData.ofScale
        (fun l : LatticeLink (ι → ZMod n) ι ↦ layerScale L k Ω l.site)
        (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
        (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0 :
          ScaledSupData ℂ (LatticeLink (ι → ZMod n) ι) Empty A),
      (∀ δ x : ScaledSup S, ∑ l, (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)
        (ScaledSup.toFun δ l * ScaledSup.toFun (Ξs x) l) = ξ δ x) ∧
      ∀ x : ScaledSup S, ‖Ξs x‖ ≤
        (∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖) ^ 2 *
        Fintype.card κ * (L * (√(Fintype.card κ) * e)) * (∑ c, ‖(b c : A)‖ ^ 2) * ‖x‖ := by
  have hL1 : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = (∑ c', ‖LinearMap.toContinuousLinearMap
      (b.ofSelfAdjoint.coord c')‖) ^ 2 * Fintype.card κ * (L * (√(Fintype.card κ) * e)) :=
    ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by
    rw [hM]
    have : 0 ≤ ∑ c', ‖LinearMap.toContinuousLinearMap (b.ofSelfAdjoint.coord c')‖ :=
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    positivity
  refine ⟨(ScaledSup.dualGradient S _ (fun c ↦ (b c : A))).toLinearMap ∘ₗ
      (LinearMap.toContinuousLinearMap :
        (ScaledSup S →ₗ[ℂ] ℂ) ≃ₗ[ℂ] (ScaledSup S →L[ℂ] ℂ)).toLinearMap ∘ₗ ξ.flip,
    fun δ x ↦ ?_, fun x ↦ ?_⟩
  · have h := sum_trace_mul_toFun_dualGradient b τ htr hb S (ScaledSupData.ofScale
      (fun l : LatticeLink (ι → ZMod n) ι ↦ layerScale L k Ω l.site)
      (fun l ↦ layerScale_pos (k := k) (Ω := Ω) (Nat.pos_of_ne_zero (NeZero.ne L)) l.site) 3
      (fun _ : Empty ↦ (0 : ℝ)) (fun _ ↦ le_rfl) 0 0) (LinearMap.toContinuousLinearMap (ξ.flip x))
      δ
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply] at h
    exact h
  · have hf : ∀ (l : LatticeLink (ι → ZMod n) ι) (v : A),
        ‖LinearMap.toContinuousLinearMap (ξ.flip x) (ScaledSup.ofFun S (Pi.single l v))‖ ≤
          M * ‖x‖ * (layerScale L k Ω l.site ^ 3)⁻¹ * ‖v‖ := by
      intro l v
      rw [LinearMap.coe_toContinuousLinearMap', LinearMap.flip_apply, hξ]
      refine (norm_dotProduct_single_mulVec_repr_le_of_supForm b hL1 hΩ hsep hR hϱ he Ξ hsym hΞ S
        hS l v x).trans (le_of_eq ?_)
      rw [hM]
      ring
    refine (ScaledSup.norm_dualGradient_ofScale_le S (fun c ↦ (b c : A))
      (LinearMap.toContinuousLinearMap (ξ.flip x)) (mul_nonneg hM0 (norm_nonneg x)) hf).trans
        (le_of_eq ?_)
    rw [hM]
    ring

end Trace

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.fderiv_fderiv_apply_sum_smul_sum_smul''
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.fderiv_fderiv_apply_sum_smul_sum_smul'

/-- info: 'LatticeGauge.Multiscale.apply_toFun_eq_dotProduct_secondJet_mulVec'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.apply_toFun_eq_dotProduct_secondJet_mulVec

/-- info: 'LatticeGauge.Multiscale.eq_of_forall_apply_ofFun_coe'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.eq_of_forall_apply_ofFun_coe

/-- info: 'LatticeGauge.Multiscale.exists_apply_toFun_secondJet_eq_dotProduct_of_layer'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_apply_toFun_secondJet_eq_dotProduct_of_layer

/-- info: 'LatticeGauge.Multiscale.norm_ofSelfAdjoint_repr_le'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_ofSelfAdjoint_repr_le

/-- info: 'LatticeGauge.Multiscale.norm_mulVec_repr_le_of_supForm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_mulVec_repr_le_of_supForm

/-- info: 'LatticeGauge.Multiscale.norm_dotProduct_single_mulVec_repr_le_of_supForm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_dotProduct_single_mulVec_repr_le_of_supForm

/-- info: 'LatticeGauge.Multiscale.exists_sum_trace_mul_eq_and_norm_le_of_supForm'
  depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_sum_trace_mul_eq_and_norm_le_of_supForm
