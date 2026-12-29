/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberInputDensityConstantMode
public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingLog
public import GibbsMeasure.Model.AbelianGauge.Renormalization.QuadraticReadingSubstitution
public import GibbsMeasure.Model.ChamberDirac.BlockFieldEigen

/-!
# The reading of the input density at the constant antiperiodic field, exactly

QED3_supplement.tex 4c4750b, Proposition 6.3, proof, Step 2 (l.4985–5017): the number `𝗓_k` is
minus the component of degree `(1, 1)` of `log (𝓕_k(Ω_k; Ψ) / 𝓕_k(Ω_k; 0))` at
`(Ψ̄_u, Ψ_u)`, and inserting the fields gives `𝗓_k = d_k + Z_k m_k - Z_k ∑_X ∫∫ f̄ᵀ E_{k,20} f`.
The carrier states the bound `|𝗓 - d| ≤ N⁻³ a⁻² ‖I‖_a`
(`norm_quadraticReading_chamberInputDensity_pi_sub_le`); this file owns the identities:

* `AbelianGauge.Extraction.quadraticReading_val_gaussianDensity_of_mulVec_eq`: at a unit
  eigenvector `v` of `A` with eigenvalue `d`, the reading of `(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)`
  is `d` minus the component of `V` at `(v̄, v)`;
* `AffineSignedPerm.vecMul_evalMatrix_inl`, `AffineSignedPerm.vecMul_evalMatrix_inr`: the
  evaluated vectors at the ordinary legs and at the pair legs;
* `AffineSignedPerm.meanFieldC_one_mulVec_const`: at the trivial link field and phases the field
  map sends `1 ⊗ u` to `b / (μ + b)` times `1 ⊗ u` on the fine sites (l.5007,
  `H_k(Ω_k) Ψ_u = Z_k^{1/2} f`, at the trivial field);
* `AffineSignedPerm.bilinearCoeff_stepInteraction`: the component of the evaluated interaction
  `I_k^x[m, 𝓔]` at `(v', v)` is `-m ν ∑ (H̄ v')(H v)` plus the components of the activities at the
  evaluated vectors `(v' (H̄, δ̄ H̄), v (H, δ H))`;
* `AbelianGauge.quadraticReading_chamberInputDensity_pi_eq`: the reading of the level-`k` input
  density at the constant antiperiodic field and the normalised constant mode is EXACTLY
  `d = (b_k⁻¹ + (L^k m)⁻¹)⁻¹` minus the component of its evaluated interaction.

## References

* QED3_supplement.tex 4c4750b: Proposition 6.3, proof, Step 2 (l.4985–5017); Theorem 5.16, proof,
  Steps 7–9 (l.4577–4609).
-/

@[expose] public section

noncomputable section

open Matrix Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm ZMod
  CubicalCell

namespace AbelianGauge.Extraction

/-- **The reading at a unit eigenvector, exactly** (QED3_supplement.tex 4c4750b l.4985–5017): for
`det D₀ ≠ 0`, a vector `v` with `∑ ‖v i‖² = 1` and `A v = d v`, the reading of
`(det D₀)⁻¹ e^c exp(-⟨Ψ̄, A Ψ⟩ + V)` at `v` is `d` minus the component of degree `(1, 1)` of `V`
at `(v̄, v)`. -/
theorem quadraticReading_val_gaussianDensity_of_mulVec_eq {κ : Type*} [Fintype κ]
    [LinearOrder κ] [DecidableEq κ] (w : κ ×ₗ Fin 2 → ℝ) [Fact (∀ q, 0 < w q)] (v : κ → ℂ)
    (hvv : ∑ i, ‖v i‖ ^ 2 = 1) {D₀ : Matrix κ κ ℂ} (hD₀ : D₀.det ≠ 0) (A : Matrix κ κ ℂ) {d : ℂ}
    (hA : A *ᵥ v = d • v) (c : ℂ) (V : WeightedEven (Pi.basisFun ℂ (κ ×ₗ Fin 2)) w) :
    quadraticReading v (WeightedEven.val _ w (WeightedEven.gaussianDensity w D₀ A c V)) =
      d - bilinearCoeff (star v) v (WeightedEven.val _ w V) := by
  have hvv' : star v ⬝ᵥ v = 1 := by
    have h : ∀ i, star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i ↦ by
      rw [← starRingEnd_apply, Complex.conj_mul']
      push_cast
      rfl
    simp only [dotProduct, Pi.star_apply, h]
    rw [← Complex.ofReal_sum, hvv, Complex.ofReal_one]
  rw [quadraticReading_val_gaussianDensity w v hD₀ A c V, hA, dotProduct_smul, hvv', smul_eq_mul,
    mul_one]

end AbelianGauge.Extraction

namespace AffineSignedPerm

section Evaluation

variable {V C Q : Type*} [Fintype V] [Fintype C]

/-- **The evaluated vector at an ordinary leg**: `(v (H, δ H))(x) = (H v)(x)`. -/
theorem vecMul_evalMatrix_inl (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) (v : V → ℂ) (x : C) :
    (v ᵥ* evalMatrix H δ) (Sum.inl x) = (H *ᵥ v) x := by
  simp only [vecMul, dotProduct, evalMatrix_apply_inl, mulVec]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- **The evaluated vector at a pair leg**: `(v (H, δ H))(q) = (δ (H v))(q)`, the Hölder quotient
of the field `H v`. -/
theorem vecMul_evalMatrix_inr (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) (v : V → ℂ) (q : Q) :
    (v ᵥ* evalMatrix H δ) (Sum.inr q) = (δ *ᵥ (H *ᵥ v)) q := by
  simp only [vecMul, dotProduct, evalMatrix_apply_inr, mulVec, Finset.mul_sum]
  exact Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

end Evaluation

section FreeConstant

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) {B : Type*} [DecidableEq B]
  [Fintype B]

/-- **The free field map on a vector constant in the block** (QED3_supplement.tex 4c4750b l.5007,
`H_k(Ω_k) Ψ_u = Z_k^{1/2} f`, at the trivial link field and phases; the field-map twin of
`coarseOperatorC_one_mulVec_const`): for a Hermitian spin family, nonnegative balanced weights,
`ρ ≥ 0`, positive mesh, penalty and mass and blocks of equal size, the field map of the trivial
link field with the trivial phases sends `1 ⊗ u` to `b / (μ + b)` times `1 ⊗ u` on the fine
chamber sites. -/
theorem meanFieldC_one_mulVec_const {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ ν, (γ ν).IsHermitian) {w : Fin (n + 2) → ℝ} (hw0 : ∀ i, 0 ≤ w i)
    (hwb : ∀ r, ∑ i, w i • bondDirection r i = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) (β : X → B)
    (hβ : Function.Surjective β) {η b μ : ℝ} (hη : 0 < η) (hb : 0 < b) (hμ : 0 < μ) {N : ℕ}
    (hN0 : N ≠ 0) (hN : ∀ e, #{x | β x = e} = N) (u : s → ℂ) :
    meanFieldC p γ w ρ β η b μ (fun _ ↦ 1) (fun _ ↦ 1) *ᵥ (fun e : B × s ↦ u e.2) =
      ((b / (μ + b) : ℝ) : ℂ) • fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2 := by
  have hF : IsUnit (blockedOperatorC p γ w ρ β η b μ (fun _ ↦ (1 : ℂ))
      (fun _ ↦ (1 : ℂˣ))).det := by
    have H := (isUnit_det_fineOperatorC_blockedOperatorC_coarseOperatorC_of_circle p hγ hw0 hwb
      hρ β hη hb hμ hN0 hN (fun _ ↦ (1 : Circle)) (fun _ ↦ (1 : ℂˣ)) (fun _ ↦ by simp)).2.1
    simpa only [Circle.coe_one] using H
  have hsurj : Function.Surjective (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) := fun e ↦
    (hβ e).elim fun x hx ↦ ⟨(x, 1), hx⟩
  have hR : ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ (fun _ ↦ (1 : ℂ)) i + (μ : ℂ) • 1) *ᵥ
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2) =
      (μ : ℂ) • fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2 := by
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, sum_bondDifferenceC_one_mulVec_const,
      smul_zero, zero_add, Matrix.one_mulVec]
  have hQ' : blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun _ ↦ (1 : ℂˣ)) *ᵥ (fun e : B × s ↦ u e.2) =
      fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2 := by
    funext a
    rw [blockLiftUnits_mulVec_apply]
    simp
  have hQ : blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun _ ↦ (1 : ℂˣ)) *ᵥ (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ u a.2) =
      fun e : B × s ↦ u e.2 := by
    rw [← hQ', Matrix.mulVec_mulVec, blockAverageUnits_mul_blockLiftUnits _ _ hsurj,
      Matrix.one_mulVec]
  rw [meanFieldC]
  rw [blockedOperatorC] at hF
  exact ChamberDirac.terminalFieldMaps_mulVec_eq_smul hF (add_pos hμ hb).ne' hR hQ' hQ

end FreeConstant

section Interaction

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {Q Cb : Type*} [Fintype Q] [Fintype Cb] [DecidableEq Cb]
  [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]

/-- **The component of degree `(1, 1)` of the evaluated interaction** (QED3_supplement.tex
4c4750b l.5011–5017: the fields `ψ = H Ψ`, `χ = δ ψ`, `ψ̄ = H̄ Ψ̄`, `χ̄ = δ̄ ψ̄` inserted into
`-m ⟨ψ̄, ψ⟩ + ∑_X 𝓔(X)`): the component of `I_k^x[m, 𝓔] = stepInteraction …` at `(v', v)` is
`-m ν ∑_a (H̄ v')(a) (H v)(a)` plus, for every polymer, the component of the activity at the
evaluated vectors `v' (H̄, δ̄ H̄)` and `v (H, δ H)`. -/
theorem bilinearCoeff_stepInteraction (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    (δ δb : Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
    (v' v : B × s → ℂ) :
    AbelianGauge.Extraction.bilinearCoeff v' v
        (stepInteraction p γ w ρ β η b μ cube ν δ δb z ψ m Pol 𝓔) =
      -(m * ((ν : ℂ) * ∑ a, (barMeanFieldC p γ w ρ β η b μ z ψ *ᵥ v') a *
          (meanFieldC p γ w ρ β η b μ z ψ *ᵥ v) a)) +
        ∑ Y ∈ Pol, AbelianGauge.Extraction.bilinearCoeff
          (v' ᵥ* evalMatrix (barMeanFieldC p γ w ρ β η b μ z ψ) δb)
          (v ᵥ* evalMatrix (meanFieldC p γ w ρ β η b μ z ψ) δ) (𝓔 Y) := by
  have hU : AbelianGauge.Extraction.sitesOver cube (univ : Finset Cb) = univ := by
    simp [AbelianGauge.Extraction.sitesOver]
  have hS : ∑ x ∈ AbelianGauge.Extraction.sitesOver cube univ, ∑ σ, ∑ σ',
      (ν : ℂ) * (1 : Matrix s s ℂ) σ σ' *
        ((v' ᵥ* evalMatrix (barMeanFieldC p γ w ρ β η b μ z ψ) δb) (Sum.inl (x, σ)) *
          (v ᵥ* evalMatrix (meanFieldC p γ w ρ β η b μ z ψ) δ) (Sum.inl (x, σ'))) =
      (ν : ℂ) * ∑ a, (barMeanFieldC p γ w ρ β η b μ z ψ *ᵥ v') a *
        (meanFieldC p γ w ρ β η b μ z ψ *ᵥ v) a := by
    rw [hU, Fintype.sum_prod_type (f := fun a ↦ (barMeanFieldC p γ w ρ β η b μ z ψ *ᵥ v') a *
      (meanFieldC p γ w ρ β η b μ z ψ *ᵥ v) a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [Finset.sum_eq_single σ (fun σ' _ h ↦ by rw [Matrix.one_apply_ne (Ne.symm h), mul_zero,
      zero_mul]) (by simp), Matrix.one_apply_eq, mul_one, vecMul_evalMatrix_inl,
      vecMul_evalMatrix_inl]
  rw [stepInteraction, AbelianGauge.Extraction.bilinearCoeff_map_pairMap, _root_.map_add,
    _root_.map_neg, _root_.map_smul, _root_.map_sum,
    AbelianGauge.Extraction.bilinearCoeff_diagBilin cube Sum.inl, hS, smul_eq_mul]

end Interaction

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section Reading

variable (L : ℕ) [NeZero L]

/-- **The reading of the input density at the constant antiperiodic field, exactly**
(QED3_supplement.tex 4c4750b l.4985–5017: `𝗓_k` is minus the component of degree `(1, 1)` of
`log (𝓕_k(Ω_k; Ψ) / 𝓕_k(Ω_k; 0))` at `(Ψ̄_u, Ψ_u)`, and `D_k(Ω_k) Ψ_u = d_k(μ_k) Ψ_u`, l.5007):
for `ρ ≥ 0`, `L > 1`, `k ≥ 1`, every fine side `T = L^k N`, a nonzero charge `q`, a positive mass
`m`, every mass `m'` and vacuum `ε^v` of the density, every activity `𝓔`, polymer family and
external term and a unit spinor `u`: the reading of the level-`k` input density at the block
field `π / (q N)`, the character `π / q` and zero external connection, at
`Ψ_u = N^{-3/2} e^{-i π ∑ y / N} u`, is `d = (b_k⁻¹ + (L^k m)⁻¹)⁻¹` minus the component of
degree `(1, 1)` of the evaluated interaction `I_k^x[m', 𝓔](H_k Ω, 0)` at `(Ψ̄_u, Ψ_u)`. The
identity twin of the bound `norm_quadraticReading_chamberInputDensity_pi_sub_le`; the component
is split by `AffineSignedPerm.bilinearCoeff_stepInteraction`. -/
theorem quadraticReading_chamberInputDensity_pi_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (hL : 1 < L)
    {k : ℕ} (hk : 1 ≤ k) (N : ℕ) [NeZero N] {T : ℕ} [NeZero T] (hT : T = L ^ k * N) (sc : ℕ)
    [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
    (cube : ChamberSite T → Cb) {q : ℝ} (hq : q ≠ 0) (α : ℝ) (εv m' : ℂ)
    (Pol : Finset (Finset Cb))
    (𝔓 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) → ℂ)
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X ζ, 𝓔 X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) {m : ℝ} (hm : 0 < m)
    (u : Fin 2 ⊕ Fin 2 → ℂ) (hu : ∑ σ, ‖u σ‖ ^ 2 = 1) :
    quadraticReading ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
        (WeightedEven.val _ 1 (chamberInputDensity ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
          (fun _ ↦ Real.pi / q) εv m' Pol 𝔓 𝓔 h𝓔 (fun _ ↦ Real.pi / (q * N)) 0)) =
      (((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ) -
        bilinearCoeff (star ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u))
          ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
          (chamberStepInteraction ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α (fun _ ↦ Real.pi / q)
            m' Pol 𝓔 (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N))) 0) := by
  have hd : (((blockPenaltyCoeff L k * ((L : ℝ) ^ k * m) /
      ((L : ℝ) ^ k * m + blockPenaltyCoeff L k) : ℝ) : ℂ)) =
      (((blockPenaltyCoeff L k)⁻¹ + ((L : ℝ) ^ k * m)⁻¹)⁻¹ : ℝ) := by
    have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
    have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
      lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)) (sub_le_blockPenaltyCoeff hL1 hk)
    have hμ : 0 < (L : ℝ) ^ k * m := mul_pos (pow_pos (by linarith) k) hm
    congr 1
    field_simp
  have hA := coarseOperatorC_chamberPhotonField_pi_mulVec_towerConstantMode L hρ hL hk N hT hq
    hm u
  rw [hd] at hA
  have hA' := congrArg (fun x ↦ (N : ℝ) ^ (-(3 / 2 : ℝ)) • x) hA
  simp only [← Matrix.mulVec_smul] at hA'
  rw [smul_comm] at hA'
  exact quadraticReading_val_gaussianDensity_of_mulVec_eq 1
    ((N : ℝ) ^ (-(3 / 2 : ℝ)) • towerConstantMode N (fun _ ↦ Real.pi) u)
    (sum_norm_sq_rpow_smul_towerConstantMode N _ u hu)
    (det_coarseOperatorC_chamberSeamField_ne_zero L hρ hL hk N hT q (fun _ ↦ Real.pi / q) hm)
    _ hA' (-(εv * (N : ℂ) ^ 3) + ∑ X ∈ Pol, 𝔓 X 0)
    ⟨chamberStepInteraction ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α (fun _ ↦ Real.pi / q) m'
      Pol 𝓔 (chamberPhotonField L k N hT (fun _ ↦ Real.pi / (q * N))) 0,
      chamberStepInteraction_mem_even ρ ((L : ℝ) ^ k * m) L k N sc hT cube q α
        (fun _ ↦ Real.pi / q) m' Pol h𝓔 _ 0⟩

end Reading

end AbelianGauge

/-! ### Axiom guards -/

/-- info:
'AbelianGauge.Extraction.quadraticReading_val_gaussianDensity_of_mulVec_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.Extraction.quadraticReading_val_gaussianDensity_of_mulVec_eq

/-- info:
'AffineSignedPerm.vecMul_evalMatrix_inl'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.vecMul_evalMatrix_inl

/-- info:
'AffineSignedPerm.vecMul_evalMatrix_inr'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.vecMul_evalMatrix_inr

/-- info:
'AffineSignedPerm.meanFieldC_one_mulVec_const'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.meanFieldC_one_mulVec_const

/-- info:
'AffineSignedPerm.bilinearCoeff_stepInteraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.bilinearCoeff_stepInteraction

/-- info:
'AbelianGauge.quadraticReading_chamberInputDensity_pi_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.quadraticReading_chamberInputDensity_pi_eq
