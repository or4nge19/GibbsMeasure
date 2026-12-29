/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTerminalInputPhotonBase
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalFieldRowsBar
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PairTransportGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoarseTwistDeriv
public import GibbsMeasure.Model.ChamberDirac.TerminalLegs

/-!
# The first line of the leg bounds at the stop

QED3.tex 31a47c5, prop:interacting-local-insertions, the first line of eq:interacting-leg-first
(l.17494), `|Leg_A|(u; y') ≤ 3 C^F ∑_{w ∈ pos(u)} E(w, y')`, and its weighted row
(l.17614-17629): a leg is a component row of `H_*` or of `δ_{α,A} H_*`; for a short pair its
position is its first unit block, for a long pair both endpoint blocks; long pairs by
`|δ_{α,A} v| ≤ e |v(x')| + |v(x)|`, short pairs by the Hölder input; the barred legs by the
charge conjugation and `A ↦ -A`. At the stop these are the premises `B_hleg` and `B_hfix` of the
reference frame, on the closed `t_x` polydisc (l.18536).

* `AbelianGauge.sum_norm_repr_pairMap_basisFun_le`: the coefficient rows of a substitution of
  generators from the columns of its two matrices.
* `AbelianGauge.sum_norm_evalMatrix_holderQuotient_apply_le`: the columns of an evaluation matrix
  (the legs) from the decay of the field map, of its short Hölder rows and the long-pair rule.
* `AbelianGauge.blockMajorant_mul_meanFieldC_le`: a row block of `δ H` from `δ F⁻¹`.
* `AbelianGauge.blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le`,
  `AbelianGauge.isUnit_det_blockedOperatorC_neg_transpose`: the blocked operator of the transposed
  representation by the charge conjugation, its inverse in a weight and its invertibility.
* `AbelianGauge.blockMajorant_barMeanFieldC_le_of_blockMajorantNorm_expWeight_inv`: the decay of
  the barred field map from the weighted inverse at the reversed data and a charge conjugation.
* `AbelianGauge.sum_mul_exp_le_and_mul_exp_le_of_sum_fiber_le`: the weighted row and the entry
  bound of one leg from its decay at two positions.
* `AbelianGauge.referenceTail_hleg_hfix_of_legRows`: the premises `B_hleg`, `B_hfix` of the
  reference frame from the first line of eq:interacting-leg-first and the premise `B_heX`.
* `AbelianGauge.sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le`: the first line at a
  complex connection, a REDUCTION on the decays of `H_k`, `H̄_k` and of the short Hölder rows.
* `AbelianGauge.abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc`: the imaginary part, the
  probe charge and the block phases on the polydisc of the marks.

## References

* QED3.tex 31a47c5: l.17394-17447, l.17488-17508, l.17610-17629, l.18528-18549.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal Kronecker

universe u

namespace AbelianGauge

/-- **The coefficient rows of a substitution of generators** (QED3.tex 31a47c5 l.17452-17457,
l.17610-17611: the coefficient `Leg_A(u; y', β')` of `Ψ_{β'}(y')` after substituting in the
generator `u`; the barred generator has only barred coefficients): for `F = pairMap P P̄` on the
standard bases, if every column of `P` and of `P̄` summed over a coarse block `y'` is at most
`R(v, y')`, then so is the coefficient row of every generator `(v, a)`. -/
theorem sum_norm_repr_pairMap_basisFun_le {ι κ Z : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] [LinearOrder κ] [DecidableEq Z] (P Pb : Matrix κ ι ℂ) (πκ : κ → Z)
    (R : ι → Z → ℝ)
    (hrow : ∀ v y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖P k v‖ ≤ R v y')
    (hrowb : ∀ v y', ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), ‖Pb k v‖ ≤ R v y')
    (i : ι ×ₗ Fin 2) (y' : Z) :
    ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ πκ (ofLex j).1 = y'),
      ‖(Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr
        (ExteriorAlgebra.pairMap P Pb (Pi.basisFun ℂ (ι ×ₗ Fin 2) i)) j‖ ≤
      R (ofLex i).1 y' := by
  classical
  have hsplit : ∀ f : κ ×ₗ Fin 2 → ℝ,
      ∑ j ∈ univ.filter (fun j : κ ×ₗ Fin 2 ↦ πκ (ofLex j).1 = y'), f j =
        ∑ k ∈ univ.filter (fun k ↦ πκ k = y'), (f (toLex (k, 0)) + f (toLex (k, 1))) := by
    intro f
    rw [sum_filter, sum_filter, ← Equiv.sum_comp toLex, Fintype.sum_prod_type]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [Fin.sum_univ_two]
    by_cases h : πκ k = y' <;> simp [h]
  obtain ⟨⟨v, a⟩, rfl⟩ := toLex.surjective i
  rw [hsplit]
  revert a
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (ExteriorAlgebra.pairMap P Pb
        (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 0)) = P k v := fun k ↦ by
      rw [Pi.basisFun_repr, Pi.basisFun_apply]
      simp [ExteriorAlgebra.pairMap, blockDiagonal_apply]
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (ExteriorAlgebra.pairMap P Pb
        (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 0)))) (toLex (k, 1)) = 0 := fun k ↦ by
      rw [Pi.basisFun_repr, Pi.basisFun_apply]
      simp [ExteriorAlgebra.pairMap, blockDiagonal_apply]
    simp only [h0, h1, norm_zero, add_zero, ofLex_toLex]
    exact hrow v y'
  · have h0 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (ExteriorAlgebra.pairMap P Pb
        (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 1)) = Pb k v := fun k ↦ by
      rw [Pi.basisFun_repr, Pi.basisFun_apply]
      simp [ExteriorAlgebra.pairMap, blockDiagonal_apply]
    have h1 : ∀ k, (Pi.basisFun ℂ (κ ×ₗ Fin 2)).repr (ExteriorAlgebra.pairMap P Pb
        (Pi.basisFun ℂ (ι ×ₗ Fin 2) (toLex (v, 1)))) (toLex (k, 0)) = 0 := fun k ↦ by
      rw [Pi.basisFun_repr, Pi.basisFun_apply]
      simp [ExteriorAlgebra.pairMap, blockDiagonal_apply]
    simp only [h0, h1, norm_zero, zero_add, ofLex_toLex]
    exact hrowb v y'

/-- **The legs of an evaluation matrix at two positions** (QED3.tex 31a47c5
prop:interacting-local-insertions, the first line of eq:interacting-leg-first, l.17494; proof
l.17610-17618): the column of `ev(H, δ_U)` at a fine generator is a row of `H` or of `δ_U H`.
PREMISES, named first: `|H| ≤ C E`; on the short pairs (`sh q`) the rows of `δ_U H` summed over a
coarse block are at most `C E` from the block of the first point; on the long pairs `D ≥ 1` and
`|U| ≤ 3`; the two positions of a column are both the block of the site for a spinor column, both
the block of the first point for a short pair, the blocks of the two points for a long pair.
CONCLUSION: every column summed over a coarse block `y'` is at most `3 C ∑_k E(w_k, y')`. The
long pairs: `|δ_U v| ≤ (|U| |v(x')| + |v(x)|) / D`. -/
theorem sum_norm_evalMatrix_holderQuotient_apply_le {V s κ Q Y : Type*} [Fintype V]
    [DecidableEq V] [Fintype s] [DecidableEq s] [Fintype κ] [DecidableEq Y] (πV : V → Y)
    (π' : κ → Y) (fst snd : Q → V) (sh : Q → Prop) {D : Q → ℝ} {U : Q → ℂ} {E : Y → Y → ℝ}
    (hE0 : ∀ y y', 0 ≤ E y y') {C : ℝ} (hC : 0 ≤ C) {H : Matrix (V × s) κ ℂ}
    (hH : ∀ y y', blockMajorant (fun a : V × s ↦ πV a.1) π' H y y' ≤ C * E y y')
    (hδH : ∀ r : Q × s, sh r.1 → ∀ y', ∑ e ∈ univ.filter (fun e ↦ π' e = y'),
      ‖(Matrix.holderQuotient (s := s) fst snd D U * H) r e‖ ≤ C * E (πV (fst r.1)) y')
    (hD : ∀ q, ¬ sh q → 1 ≤ D q) (hU : ∀ q, ¬ sh q → ‖U q‖ ≤ 3)
    (pos : (V × s) ⊕ (Q × s) → Fin 2 → Y) (hpos₁ : ∀ a o, pos (Sum.inl a) o = πV a.1)
    (hposs : ∀ r, sh r.1 → ∀ o, pos (Sum.inr r) o = πV (fst r.1))
    (hposl : ∀ r, ¬ sh r.1 →
      pos (Sum.inr r) 0 = πV (fst r.1) ∧ pos (Sum.inr r) 1 = πV (snd r.1))
    (v : (V × s) ⊕ (Q × s)) (y' : Y) :
    ∑ k ∈ univ.filter (fun k ↦ π' k = y'),
      ‖evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U) k v‖ ≤
      3 * C * ∑ o, E (pos v o) y' := by
  rcases v with a | r
  · simp only [evalMatrix_apply_inl, Fin.sum_univ_two, hpos₁]
    have h1 := sum_norm_le_blockMajorant (fun a : V × s ↦ πV a.1) π' H (a := a) rfl y'
    have h2 := hH (πV a.1) y'
    have h3 := hE0 (πV a.1) y'
    nlinarith
  · have e : ∀ k, evalMatrix H (Matrix.holderQuotient (s := s) fst snd D U) k (Sum.inr r) =
        (Matrix.holderQuotient (s := s) fst snd D U * H) r k := fun k ↦ by
      rw [evalMatrix_apply_inr, Matrix.mul_apply]
    simp only [e, Fin.sum_univ_two]
    by_cases hr : sh r.1
    · rw [hposs r hr 0, hposs r hr 1]
      have h2 := hδH r hr y'
      have h3 := hE0 (πV (fst r.1)) y'
      nlinarith
    · rw [(hposl r hr).1, (hposl r hr).2]
      have hD1 := hD r.1 hr
      have hD0 : 0 < D r.1 := zero_lt_one.trans_le hD1
      refine (ChamberDirac.sum_norm_holderQuotient_mul_apply_le πV π' fst snd U H r hD0
        y').trans ?_
      rw [div_le_iff₀ hD0]
      have h1 := hH (πV (snd r.1)) y'
      have h2 := hH (πV (fst r.1)) y'
      have hm1 := blockMajorant_nonneg (fun a : V × s ↦ πV a.1) π' H (πV (snd r.1)) y'
      have hU1 := hU r.1 hr
      have hE1 := hE0 (πV (fst r.1)) y'
      have hE2 := hE0 (πV (snd r.1)) y'
      have hUm : ‖U r.1‖ * blockMajorant (fun a : V × s ↦ πV a.1) π' H (πV (snd r.1)) y' ≤
          3 * (C * E (πV (snd r.1)) y') :=
        mul_le_mul hU1 h1 hm1 (by norm_num)
      have hX : 0 ≤ 3 * C * (E (πV (fst r.1)) y' + E (πV (snd r.1)) y') := by positivity
      nlinarith

/-- **A row block of the Hölder quotient of the field map from that of the inverse** (the field
map `H = b F⁻¹ Q♯` of l.17391-17395, whose block lift contributes only its phase bound): for any
matrix `δ` on the fine labels, `0 ≤ b ≤ 1` and inverse phases `|ψ⁻¹| ≤ c`,
`|δ H|(y, y') ≤ c K(y, y')` if `|δ F⁻¹|(y, y') ≤ K(y, y')`. -/
theorem blockMajorant_mul_meanFieldC_le {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] {s : Type*} [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X)
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B]
    [Fintype B] (β : X → B) (η : ℝ) {b : ℝ} (μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (ψ : X → ℂˣ) {R : Type*} [Fintype R] (pR : R → B)
    (δ : Matrix R ((X × SignedPerm (Fin (n + 1))) × s) ℂ) {c : ℝ} {K : B → B → ℝ}
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hc : 0 ≤ c) (hψ : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c)
    (hK : ∀ y y', blockMajorant pR (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (δ * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹) y y' ≤ K y y') (y y' : B) :
    blockMajorant pR Prod.fst (δ * meanFieldC p γ w ρ β η b μ z ψ) y y' ≤ c * K y y' := by
  have hQ' : ∀ y'' y''' : B,
      blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) y'' y''' ≤ c * (if y'' = y''' then 1 else 0) := fun y'' y''' ↦
    blockMajorant_blockLiftUnits_le (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) hc (fun v ↦ hψ v.1) y'' y'''
  have e : δ * meanFieldC p γ w ρ β η b μ z ψ = (b : ℂ) •
      (δ * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) := by
    have e0 : meanFieldC p γ w ρ β η b μ z ψ = (b : ℂ) •
        ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1)) := rfl
    rw [e0, Matrix.mul_smul, Matrix.mul_assoc]
  have hbn : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hb0]
    exact hb1
  have hmul := blockMajorant_mul_le pR (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
    Prod.fst (δ * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹)
    (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1))
    y y'
  have hsum : ∑ y'', blockMajorant pR (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
        (δ * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹) y y'' *
      blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1)) y'' y' ≤ c * K y y' := by
    calc _ ≤ ∑ y'', K y y'' * (c * (if y'' = y' then 1 else 0)) :=
          Finset.sum_le_sum fun y'' _ ↦ mul_le_mul (hK y y'') (hQ' y'' y')
            (blockMajorant_nonneg _ _ _ _ _) ((blockMajorant_nonneg _ _ _ _ _).trans (hK y y''))
      _ = c * K y y' := by
          rw [Finset.sum_eq_single y' (fun y'' _ h ↦ by rw [ite_eq_right h]; ring)
            (fun h ↦ absurd (Finset.mem_univ y') h), ite_eq_left (rfl : y' = y')]
          ring
  rw [e]
  refine (blockMajorant_smul_le _ _ (b : ℂ) _ y y').trans ?_
  calc ‖(b : ℂ)‖ * blockMajorant pR Prod.fst
        (δ * (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1)) y y' ≤ 1 * (c * K y y') :=
        mul_le_mul hbn (hmul.trans hsum) (blockMajorant_nonneg _ _ _ _ _) zero_le_one
    _ = c * K y y' := one_mul _

section ChargeConj


variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] {s B : Type*}
  [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B] (p : (Fin (n + 1) → ℤ) →+ X)
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) {η b : ℝ} (μ : ℝ)
  (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)

/-- **The blocked operator of the transposed representation by the charge conjugation, the
inverse in a weight** (QED3.tex 31a47c5 l.17431-17434, the barred maps by the monomial charge
conjugation, `F(-γᵀ) = (1 ⊗ V') F(γ) (1 ⊗ V)` by `kronecker_one_mul_blockedOperatorC_mul`): for a
charge conjugation `V` (`V V' = V' V = 1`, `V (-γ_νᵀ) V' = γ_ν`) whose two matrices have row sums
at most one and a weight `e^{a d}` (`a ≥ 0`, `d(y, y) = 0`, the triangle inequality),
`‖F(-γᵀ; z, ψ)⁻¹‖ ≤ K` in the weight when `‖F(γ; z, ψ)⁻¹‖ ≤ K`. -/
theorem blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) {V V' : Matrix s s ℂ}
    (hVV' : V * V' = 1) (hV'V : V' * V = 1) (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν)
    (hV : ∀ i, ∑ j, ‖V i j‖ ≤ 1) (hV' : ∀ i, ∑ j, ‖V' i j‖ ≤ 1) {a K : ℝ} (ha : 0 ≤ a)
    {d : B → B → ℝ} (hd0 : ∀ y, d y y = 0) (hd : ∀ x y z, d x z ≤ d x y + d y z)
    (hS : (blockMajorantNorm (expWeight a d)
      (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) (fun a' ↦ β a'.1.1)
      (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ K) :
    (blockMajorantNorm (expWeight a d)
      (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) (fun a' ↦ β a'.1.1)
      (blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z ψ)⁻¹ : ℝ) ≤ K := by
  have hP : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V) * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hVV', one_kronecker_one]
  have hP' : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV'V, one_kronecker_one]
  have hγ' : (fun ν ↦ V' * γ ν * V) = fun ν ↦ -(γ ν)ᵀ := by
    funext ν
    have h1 : V' * γ ν * V = V' * (V * (-(γ ν)ᵀ) * V') * V := by rw [hγV ν]
    rw [h1]
    simp only [← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV'V, Matrix.mul_one]
  have hk := kronecker_one_mul_blockedOperatorC_mul p γ w ρ β η b μ hw z ψ hη.ne' hV'V
  have hF : blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z ψ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        blockedOperatorC p γ w ρ β η b μ z ψ *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V) := by
    rw [hk, hγ']
  have hinv : (blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z ψ)⁻¹ =
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V') *
        ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
          ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
            V)) := by
    rw [hF, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv hP, inv_eq_right_inv hP']
  have hw1 : ∀ i j k : B, expWeight a d i k ≤ expWeight a d i j * expWeight a d j k :=
    expWeight_le_mul ha hd
  have hwd : ∀ y : B, expWeight a d y y ≤ 1 := fun y ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, hd0, mul_zero, Real.exp_zero, NNReal.coe_one]
  have hpb : ∀ a b : (X × SignedPerm (Fin (n + 1))) × s, a.1 = b.1 → β a.1.1 = β b.1.1 :=
    fun a b h ↦ by rw [h]
  have hV1 := Matrix.blockMajorantNorm_one_kronecker_le (w := expWeight a d) hwd
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hpb V hV
  have hV'1 := Matrix.blockMajorantNorm_one_kronecker_le (w := expWeight a d) hwd
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) hpb V' hV'
  have hm1 := blockMajorantNorm_mul_le hw1
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
    (fun a ↦ β a.1.1)
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V')
    ((blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ *
      ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V))
  have hm2 := blockMajorantNorm_mul_le hw1
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (fun a ↦ β a.1.1)
    (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V)
  have hK0 : 0 ≤ K := (NNReal.coe_nonneg _).trans hS
  rw [hinv]
  have e1 := NNReal.coe_le_coe.2 hm1
  have e2 := NNReal.coe_le_coe.2 hm2
  rw [NNReal.coe_mul] at e1 e2
  calc _ ≤ _ := e1
    _ ≤ 1 * (K * 1) := mul_le_mul hV'1
        (e2.trans (mul_le_mul hS hV1 (NNReal.coe_nonneg _) hK0)) (NNReal.coe_nonneg _)
        zero_le_one
    _ = K := by ring

/-- **The blocked operator of the transposed representation is invertible with that of the
representation** (the charge conjugation `F(-γᵀ) = (1 ⊗ V') F(γ) (1 ⊗ V)`,
`kronecker_one_mul_blockedOperatorC_mul`, with `V V' = V' V = 1`). -/
theorem isUnit_det_blockedOperatorC_neg_transpose
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) {V V' : Matrix s s ℂ}
    (hVV' : V * V' = 1) (hV'V : V' * V = 1) (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det) :
    IsUnit (blockedOperatorC p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ z ψ).det := by
  have hP : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V) * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hVV', one_kronecker_one]
  have hP' : ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V') * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ
      V) = 1 := by
    rw [← mul_kronecker_mul, Matrix.one_mul, hV'V, one_kronecker_one]
  have hγ' : (fun ν ↦ V' * γ ν * V) = fun ν ↦ -(γ ν)ᵀ := by
    funext ν
    have h1 : V' * γ ν * V = V' * (V * (-(γ ν)ᵀ) * V') * V := by rw [hγV ν]
    rw [h1]
    simp only [← Matrix.mul_assoc, hV'V, Matrix.one_mul]
    rw [Matrix.mul_assoc, hV'V, Matrix.mul_one]
  have hk := kronecker_one_mul_blockedOperatorC_mul p γ w ρ β η b μ hw z ψ hη.ne' hV'V
  rw [hγ'] at hk
  rw [← hk, Matrix.det_mul, Matrix.det_mul]
  exact ((Matrix.isUnit_det_of_right_inverse hP').mul hF).mul
    (Matrix.isUnit_det_of_right_inverse hP)

end ChargeConj

/-- **The decay of the barred field map from the weighted inverse at the reversed data**
(QED3.tex 31a47c5 l.17431-17434: the barred map is `𝖢⁻¹ H_*(-A) 𝖢`, "so the same estimates
apply"; the field map `H_* = b S_* J Q_*^T(-A)` whose block lift contributes only its phase
bound, l.17391-17395): for a charge conjugation `V` (`V V' = V' V = 1`, `V (-γ_νᵀ) V' = γ_ν`)
whose two matrices have row sums at most one, a distance `d` on the blocks with `d(y, y) = 0` and
the triangle inequality, `a ≥ 0` and `|ψ| ≤ c`: if `‖F_∞(z⁻¹, ψ⁻¹)⁻¹‖ ≤ K` in the weight
`e^{a d}`, then `|H̄(z, ψ)|(y, y') ≤ c K e^{-a d(y, y')}`. -/
theorem blockMajorant_barMeanFieldC_le_of_blockMajorantNorm_expWeight_inv {n : ℕ} {X : Type*}
    [AddCommGroup X] [Fintype X] [DecidableEq X] {s B : Type*} [Fintype s] [DecidableEq s]
    [Fintype B] [DecidableEq B] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) {η b : ℝ} (μ : ℝ)
    (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {V V' : Matrix s s ℂ} (hVV' : V * V' = 1) (hV'V : V' * V = 1)
    (hγV : ∀ ν, V * (-(γ ν)ᵀ) * V' = γ ν) (hV : ∀ i, ∑ j, ‖V i j‖ ≤ 1)
    (hV' : ∀ i, ∑ j, ‖V' i j‖ ≤ 1) {a c K : ℝ} (ha : 0 ≤ a) {d : B → B → ℝ}
    (hd0 : ∀ y, d y y = 0) (hd : ∀ x y z, d x z ≤ d x y + d y z) (hc : 0 ≤ c)
    (hψ : ∀ x, ‖((ψ x : ℂˣ) : ℂ)‖ ≤ c)
    (hS : (blockMajorantNorm (expWeight a d)
      (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) (fun a' ↦ β a'.1.1)
      (blockedOperatorC p γ w ρ β η b μ z⁻¹ ψ⁻¹)⁻¹ : ℝ) ≤ K) (y y' : B) :
    blockMajorant (fun a' : (X × SignedPerm (Fin (n + 1))) × s ↦ β a'.1.1) Prod.fst
      (barMeanFieldC p γ w ρ β η b μ z ψ) y y' ≤ c * K * Real.exp (-(a * d y y')) := by
  have hS' := blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le p γ w ρ β μ z⁻¹ ψ⁻¹ hw hη hVV'
    hV'V hγV hV hV' ha hd0 hd hS
  have hψ' : ∀ x, ‖(((ψ⁻¹ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ c := fun x ↦ by
    rw [Pi.inv_apply, inv_inv]
    exact hψ x
  rw [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ z ψ hw]
  exact (blockMajorant_inv_blockedOperatorC_le_and_meanFieldC_le p (fun ν ↦ -(γ ν)ᵀ) w ρ β η μ
    z⁻¹ ψ⁻¹ hb0 hb1 hc hψ' hS').2 y y'

/-- **The weighted row and the entry bound of one leg** (QED3.tex 31a47c5 proof of
prop:interacting-local-insertions, l.17619-17629: with `d(y', pos(u)) = min_w d(y', w)`,
`∑_{y', β'} |Leg| e^{(γ^F/2) d(y', pos(u))} ≤ 3 C^F |pos(u)| (24/γ^F)³ ≤ h_L`; "multiplying each
endpoint decay by this weight leaves decay rate at least `γ^F/2`"; the lattice sum l.17443-17447).
For a nonnegative row `g` on coarse labels `j` with coarse site `π'(j)`, two positions `w_0, w_1`
on the torus `(ℤ/N)³` with the periodic sup distance, a weight exponent `e(j)` at most the
distance of `π'(j)` to each position, the row decay
`∑_{π'(j) = y'} g(j) ≤ 3 C ∑_o e^{-γ d(w_o, y')}` and `0 < γ^F ≤ min(γ, 1)`,
`0 ≤ ϑ₀ ≤ γ^F/2`, `6 C (24/γ^F)³ ≤ h_L`: the weighted row
`∑_j g(j) e^{ϑ₀ e(j)}` is at most `h_L`, and every entry has
`g(j) e^{ϑ₀ e(j)} ≤ e^{-(γ^F/4) e(j)} h_L`. -/
theorem sum_mul_exp_le_and_mul_exp_le_of_sum_fiber_le {κ : Type*} [Fintype κ] {N : ℕ}
    [NeZero N] (π' : κ → Fin 3 → ZMod N) (g : κ → ℝ) (hg : ∀ j, 0 ≤ g j)
    (w : Fin 2 → Fin 3 → ZMod N) (e : κ → ℕ)
    (he : ∀ o j, (e j : ℝ) ≤ ZMod.torusSupDist (w o) (π' j)) {C γ γF ϑ₀ hL : ℝ} (hC : 0 ≤ C)
    (hγF : 0 < γF) (hγF1 : γF ≤ 1) (hγ : γF ≤ γ) (hϑ₀ : 0 ≤ ϑ₀) (hϑ : ϑ₀ ≤ γF / 2)
    (hhL : 6 * C * (24 / γF) ^ 3 ≤ hL)
    (hrow : ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j ≤
      3 * C * ∑ o, Real.exp (-(γ * (ZMod.torusSupDist (w o) y' : ℝ)))) :
    ∑ j, g j * Real.exp (ϑ₀ * e j) ≤ hL ∧
      ∀ j, g j * Real.exp (ϑ₀ * e j) ≤ Real.exp (-(γF / 4 * e j)) * hL := by
  have hd : ∀ a b : Fin 3 → ZMod N, (0 : ℝ) ≤ ZMod.torusSupDist a b :=
    fun _ _ ↦ Nat.cast_nonneg _
  have hkey : ∀ D : ℝ, 0 ≤ D →
      Real.exp (ϑ₀ * D) * Real.exp (-(γ * D)) ≤ Real.exp (-(γF / 2 * D)) := fun D hD ↦ by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith
  have hsum : ∀ x : Fin 3 → ZMod N,
      ∑ y, Real.exp (-(γF / 2 * (ZMod.torusSupDist x y : ℝ))) ≤ (24 / γF) ^ 3 := fun x ↦ by
    have h := LatticeGauge.sum_exp_neg_mul_torusSupDist_le x (half_pos hγF)
      (by linarith : γF / 2 ≤ 6)
    have e : (12 : ℝ) / (γF / 2) = 24 / γF := by
      rw [div_div_eq_mul_div]
      norm_num
    rwa [e] at h
  have h24 : (1 : ℝ) ≤ (24 / γF) ^ 3 := by
    have h1 : (1 : ℝ) ≤ 24 / γF := by rw [le_div_iff₀ hγF]; linarith
    exact one_le_pow₀ h1
  have hfib : ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j * Real.exp (ϑ₀ * e j) ≤
      3 * C * ∑ o, Real.exp (-(γF / 2 * (ZMod.torusSupDist (w o) y' : ℝ))) := by
    intro y'
    have hem : ∀ j ∈ univ.filter (fun j ↦ π' j = y'), (e j : ℝ) ≤
        min (ZMod.torusSupDist (w 0) y' : ℝ) (ZMod.torusSupDist (w 1) y') := fun j hj ↦ by
      have hj' := (mem_filter.1 hj).2
      refine le_min ?_ ?_
      · rw [← hj']
        exact he 0 j
      · rw [← hj']
        exact he 1 j
    have hmo : ∀ o, min (ZMod.torusSupDist (w 0) y' : ℝ) (ZMod.torusSupDist (w 1) y') ≤
        ZMod.torusSupDist (w o) y' := fun o ↦ by
      fin_cases o
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hS0 : 0 ≤ ∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j := sum_nonneg fun j _ ↦ hg j
    calc ∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j * Real.exp (ϑ₀ * e j)
        ≤ ∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j * Real.exp (ϑ₀ *
            min (ZMod.torusSupDist (w 0) y' : ℝ) (ZMod.torusSupDist (w 1) y')) :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (hem j hj) hϑ₀)) (hg j)
      _ = (∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j) * Real.exp (ϑ₀ *
            min (ZMod.torusSupDist (w 0) y' : ℝ) (ZMod.torusSupDist (w 1) y')) := by
          rw [sum_mul]
      _ ≤ (3 * C * ∑ o, Real.exp (-(γ * (ZMod.torusSupDist (w o) y' : ℝ)))) * Real.exp (ϑ₀ *
            min (ZMod.torusSupDist (w 0) y' : ℝ) (ZMod.torusSupDist (w 1) y')) :=
          mul_le_mul_of_nonneg_right (hrow y') (Real.exp_pos _).le
      _ = 3 * C * ∑ o, Real.exp (ϑ₀ *
            min (ZMod.torusSupDist (w 0) y' : ℝ) (ZMod.torusSupDist (w 1) y')) *
            Real.exp (-(γ * (ZMod.torusSupDist (w o) y' : ℝ))) := by
          rw [mul_assoc, sum_mul]
          congr 1
          exact sum_congr rfl fun o _ ↦ mul_comm _ _
      _ ≤ 3 * C * ∑ o, Real.exp (-(γF / 2 * (ZMod.torusSupDist (w o) y' : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun o _ ↦ ?_) (by positivity)
          refine le_trans ?_ (hkey _ (hd (w o) y'))
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2
            (mul_le_mul_of_nonneg_left (hmo o) hϑ₀)) (Real.exp_pos _).le
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [← Finset.sum_fiberwise univ π' (fun j ↦ g j * Real.exp (ϑ₀ * e j))]
    calc ∑ y', ∑ j ∈ univ.filter (fun j ↦ π' j = y'), g j * Real.exp (ϑ₀ * e j)
        ≤ ∑ y', 3 * C * ∑ o, Real.exp (-(γF / 2 * (ZMod.torusSupDist (w o) y' : ℝ))) :=
          sum_le_sum fun y' _ ↦ hfib y'
      _ = 3 * C * ∑ o, ∑ y', Real.exp (-(γF / 2 * (ZMod.torusSupDist (w o) y' : ℝ))) := by
          rw [← mul_sum, sum_comm]
      _ ≤ 3 * C * ∑ _o : Fin 2, (24 / γF) ^ 3 :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun o _ ↦ hsum (w o)) (by positivity)
      _ = 6 * C * (24 / γF) ^ 3 := by
          rw [Fin.sum_univ_two]
          ring
      _ ≤ hL := hhL
  · have hgj : g j ≤ 3 * C * ∑ o, Real.exp (-(γ * (ZMod.torusSupDist (w o) (π' j) : ℝ))) :=
      (single_le_sum (f := g) (s := univ.filter (fun j' ↦ π' j' = π' j)) (fun j _ ↦ hg j)
        (mem_filter.2 ⟨mem_univ j, rfl⟩)).trans
        (hrow (π' j))
    have hγ0 : 0 ≤ γ := hγF.le.trans hγ
    have hE : ∀ o, Real.exp (-(γ * (ZMod.torusSupDist (w o) (π' j) : ℝ))) ≤
        Real.exp (-(γ * e j)) := fun o ↦
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left (he o j) hγ0))
    have h2 : g j ≤ 6 * C * Real.exp (-(γ * e j)) := by
      refine hgj.trans ?_
      rw [Fin.sum_univ_two]
      have h3 := hE 0
      have h4 := hE 1
      nlinarith
    have he0 : (0 : ℝ) ≤ e j := Nat.cast_nonneg _
    have h5 : Real.exp (-(γ * e j)) * Real.exp (ϑ₀ * e j) ≤ Real.exp (-(γF / 4 * e j)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      nlinarith
    have h6 : 6 * C ≤ hL := le_trans (le_mul_of_one_le_right (by positivity) h24) hhL
    calc g j * Real.exp (ϑ₀ * e j) ≤ 6 * C * Real.exp (-(γ * e j)) * Real.exp (ϑ₀ * e j) :=
          mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      _ = 6 * C * (Real.exp (-(γ * e j)) * Real.exp (ϑ₀ * e j)) := by ring
      _ ≤ 6 * C * Real.exp (-(γF / 4 * e j)) := mul_le_mul_of_nonneg_left h5 (by positivity)
      _ ≤ hL * Real.exp (-(γF / 4 * e j)) := mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le
      _ = Real.exp (-(γF / 4 * e j)) * hL := mul_comm _ _

/-- **The premises `B_hleg` and `B_hfix` of the reference frame from the first line of
eq:interacting-leg-first** (QED3.tex 31a47c5 l.17494 and its weighted row l.17619-17629, with
`h_L = 6 𝒮 = 6 C^F (24/γ^F)³`, l.17438-17442), in the frame's text
(`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`, the binders after `D`):
for a leg substitution `Hf` with coarse sites `π'`, positions `pos` and every field `x ∈ Ω`, every
`t` with `|t_b| ≤ r`, if every coefficient row of a generator summed over a coarse block `y'` is at
most `3 C ∑_o e^{-γ d(pos_o, y')}` (the first line) and the frame's premise `B_heX`
(`e_X(j) ≤ d(pos_o, π'(j))` on the supports) holds, then `B_hleg` and `B_hfix` hold for every
`0 < γ^F ≤ min(γ, 1)`, `0 ≤ ϑ₀ ≤ γ^F/2` and `h_L ≥ 6 C (24/γ^F)³`. -/
theorem referenceTail_hleg_hfix_of_legRows {Ξ Pg C₀ Mg Ng Ig Jg : Type*} [AddCommGroup Mg]
    [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] [Fintype Jg] {N : ℕ} [NeZero N]
    (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng)
    (Hf : Ξ → (C₀ → ℂ) → Mg →ₗ[ℂ] Ng) (Ω : Set Ξ) (r : ℝ) (π' : Jg → Fin 3 → ZMod N)
    (pos : Ig → Fin 2 → Fin 3 → ZMod N) {C γ : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ x ∈ Ω, ∀ t : C₀ → ℂ, (∀ b, ‖t b‖ ≤ r) → ∀ i y',
      ∑ j ∈ univ.filter (fun j ↦ π' j = y'), ‖bN.repr (Hf x t (bM i)) j‖ ≤
        3 * C * ∑ o, Real.exp (-(γ * (ZMod.torusSupDist (pos i o) y' : ℝ))))
    (𝒳 : Ξ → Finset Pg) (supp : Ξ → Pg → Finset Ig) (eX : Ξ → Pg → Jg → ℕ)
    (heX : ∀ x ∈ Ω, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ o j,
      (eX x X j : ℝ) ≤ ZMod.torusSupDist (pos i o) (π' j))
    {γF ϑ₀ hLc : ℝ} (hγF : 0 < γF) (hγF1 : γF ≤ 1) (hγ : γF ≤ γ) (hϑ₀ : 0 ≤ ϑ₀)
    (hϑ : ϑ₀ ≤ γF / 2) (hL : 6 * C * (24 / γF) ^ 3 ≤ hLc) :
    (∀ x ∈ Ω, ∀ t : C₀ → ℂ, (∀ b, ‖t b‖ ≤ r) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
      ∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
    (∀ x ∈ Ω, ∀ t : C₀ → ℂ, (∀ b, ‖t b‖ ≤ r) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j,
      ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤
        Real.exp (-(γF / 4 * eX x X j)) * hLc) := by
  have key : ∀ x ∈ Ω, ∀ t : C₀ → ℂ, (∀ b, ‖t b‖ ≤ r) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X,
      (∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) ∧
      ∀ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤
        Real.exp (-(γF / 4 * eX x X j)) * hLc := fun x hx t ht X hX i hi ↦
    sum_mul_exp_le_and_mul_exp_le_of_sum_fiber_le π' (fun j ↦ ‖bN.repr (Hf x t (bM i)) j‖)
      (fun _ ↦ norm_nonneg _) (pos i) (eX x X) (heX x hx X hX i hi) hC hγF hγF1 hγ hϑ₀ hϑ hL
      (hrow x hx t ht i)
  exact ⟨fun x hx t ht X hX i hi ↦ (key x hx t ht X hX i hi).1,
    fun x hx t ht X hX i hi ↦ (key x hx t ht X hX i hi).2⟩

/-- **The first line of eq:interacting-leg-first at a complex connection, a REDUCTION** (QED3.tex
31a47c5 prop:interacting-local-insertions, l.17494, for barred and unbarred legs, l.17506; proof
l.17610-17618; the long-pair entry l.17398-17404; the barred map l.17431-17434). PREMISES, named
first: at the chamber data of level `k` on `(ℤ/L^k N')³` and a complex link field `B` with
`|Im B| ≤ θ₁`, `3 |q| s_c θ₁ ≤ 1`: the block phases and their inverses at most `3/2`; the block
majorants of `H_k(B)` and `H̄_k(B)` at most `C E`; on the short Hölder pairs (sup distance at most
`L^k`) the block majorants of `δ_{α,B} F_k(B)⁻¹` (spin family `γ`) and of
`δ_{α,-B} F_k(-γᵀ; -B)⁻¹` at most `C E`. The positions: the block of the site for a spinor leg,
of the first point for a short pair, of the two points for a long pair. CONCLUSION: the
coefficient row of every generator of the substitution
`pairMap (ev(H_k(B), δ_{α,B})) (ev(H̄_k(B), δ_{α,-B}))`, summed over a coarse block `y'`, is at
most `(9/2) C ∑_o E(pos_o, y')`. -/
theorem sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le {ρ μ q α : ℝ} (hα0 : 0 ≤ α)
    (L : ℕ) [NeZero L] (hL1 : 1 < L) (k : ℕ) (hk : 1 ≤ k) (N' : ℕ) [NeZero N']
    [NeZero (L ^ k * N')] (sc : ℕ) [LinearOrder (ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))]
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) {θ₁ C : ℝ} (hθ₁ : 0 ≤ θ₁)
    (hC : 0 ≤ C) (hB : ∀ l, |(B l).im| ≤ θ₁) (hq : |q| * (3 * sc * θ₁) ≤ 1)
    {E : (Fin 3 → ZMod N') → (Fin 3 → ZMod N') → ℝ} (hE0 : ∀ y y', 0 ≤ E y y')
    (hψ : ∀ x, ‖(((chamberSitePhase L k q B x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2)
    (hψ' : ∀ x, ‖((chamberSitePhase L k q B x : ℂˣ) : ℂ)‖ ≤ 3 / 2)
    (hH : ∀ y y', blockMajorant
      (fun a : ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) N' a.1.1)
      Prod.fst (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) y y' ≤
      C * E y y')
    (hHb : ∀ y y', blockMajorant
      (fun a : ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) N' a.1.1)
      Prod.fst (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)) y y' ≤
      C * E y y')
    (hδS : ∀ y y', blockMajorant
      (fun x : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N' x.1.1.1.1.1)
      (fun a : ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) N' a.1.1)
      ((chamberPairQuotient L k sc q α B *
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))⁻¹).submatrix
        Subtype.val id) y y' ≤ C * E y y')
    (hδSb : ∀ y y', blockMajorant
      (fun x : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N' x.1.1.1.1.1)
      (fun a : ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2) ↦ torusBlockIndex (L ^ k) N' a.1.1)
      ((chamberPairQuotient L k sc q α (-B) *
        (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N'))
          (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N')
          ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q (-B))
          (chamberSitePhase L k q (-B)))⁻¹).submatrix Subtype.val id) y y' ≤ C * E y y')
    (posL : ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) → Fin 2 → Fin 3 → ZMod N')
    (hpos₁ : ∀ (a : ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2)) o,
      posL (Sum.inl a) o = torusBlockIndex (L ^ k) N' a.1.1)
    (hposs : ∀ r : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2),
      ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k → ∀ o,
        posL (Sum.inr r) o = torusBlockIndex (L ^ k) N' r.1.1.1.1)
    (hposl : ∀ r : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2),
      ¬ ZMod.torusSupDist r.1.1.1.1 r.1.1.2.1 ≤ L ^ k →
        posL (Sum.inr r) 0 = torusBlockIndex (L ^ k) N' r.1.1.1.1 ∧
          posL (Sum.inr r) 1 = torusBlockIndex (L ^ k) N' r.1.1.2.1)
    (i : ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) (y' : Fin 3 → ZMod N') :
    ∑ j ∈ univ.filter
        (fun j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j).1.1 = y'),
      ‖(Pi.basisFun ℂ (((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).repr
        (ExteriorAlgebra.pairMap
          (evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (chamberPairQuotient L k sc q α B))
          (evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
              (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
            (chamberPairQuotient L k sc q α (-B)))
          (Pi.basisFun ℂ (ActivityLeg (L ^ k * N') sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) i)) j‖ ≤
      9 / 2 * C * ∑ o, E (posL (ofLex i).1 o) y' := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1' hk
  have hb0 : 0 ≤ blockPenaltyCoeff (L : ℝ) k :=
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hL1'.le)).trans (sub_le_blockPenaltyCoeff hL1' hk)
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hq' : |q| * ((Fintype.card (Fin 3) : ℕ) * (sc : ℝ) * θ₁) ≤ 1 := by
    rw [Fintype.card_fin]
    exact_mod_cast hq
  have hBn : ∀ l, |((-B) l).im| ≤ θ₁ := fun l ↦ by
    rw [Pi.neg_apply, Complex.neg_im, abs_neg]
    exact hB l
  have hD : ∀ x : HolderPair (L ^ k * N') sc, ¬ ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ L ^ k →
      1 ≤ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α := fun x hx ↦ by
    have h1 : ((L ^ k : ℕ) : ℝ) ≤ max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 :=
      le_max_of_le_left (by exact_mod_cast (not_le.1 hx).le)
    exact Real.one_le_rpow ((one_le_div hLk).2 h1) hα0
  have hsub : ∀ (δ : Matrix (HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2))
      (ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2)) ℂ)
      (M : Matrix (ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2))
        (ChamberSite (L ^ k * N') × (Fin 2 ⊕ Fin 2)) ℂ),
      (δ * M).submatrix (Subtype.val : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} → _) id =
        δ.submatrix Subtype.val id * M := fun δ M ↦ by
    ext a b
    rfl
  have hbar : barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) =
      meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ)
        ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q (-B)) (chamberSitePhase L k q (-B)) := by
    rw [barMeanFieldC_eq_meanFieldC _ _ _ _ _ _ _ _ _ _ sum_smul_bondDirection_standard,
      linkPhaseC_neg, chamberSitePhase_neg]
  have hψb : ∀ x, ‖(((chamberSitePhase L k q (-B) x)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := fun x ↦ by
    rw [chamberSitePhase_neg, Pi.inv_apply, inv_inv]
    exact hψ' x
  have hδH := blockMajorant_mul_meanFieldC_le (ZMod.torusCast (L ^ k * N')) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹ μ
    (linkPhaseC q B) (chamberSitePhase L k q B)
    (fun x : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
      ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N' x.1.1.1.1.1)
    ((chamberPairQuotient L k sc q α B).submatrix Subtype.val id) (K := fun y y' ↦ C * E y y')
    hb0 hb1 (by norm_num) hψ (fun y y' ↦ by rw [← hsub]; exact hδS y y')
  have hδHb := blockMajorant_mul_meanFieldC_le (ZMod.torusCast (L ^ k * N'))
    (fun ν ↦ -(chamberGamma ν)ᵀ) ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N')
    ((L ^ k : ℕ) : ℝ)⁻¹ μ (linkPhaseC q (-B)) (chamberSitePhase L k q (-B))
    (fun x : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
      ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N' x.1.1.1.1.1)
    ((chamberPairQuotient L k sc q α (-B)).submatrix Subtype.val id) (K := fun y y' ↦ C * E y y')
    hb0 hb1 (by norm_num) hψb (fun y y' ↦ by rw [← hsub]; exact hδSb y y')
  have hC0 : 0 ≤ 3 / 2 * C := by positivity
  have hrow : ∀ v y', ∑ e ∈ univ.filter (fun e : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) ↦ e.1 = y'),
      ‖evalMatrix (meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k sc q α B) e v‖ ≤ 9 / 2 * C * ∑ o, E (posL v o) y' := by
    intro v y'
    refine (sum_norm_evalMatrix_holderQuotient_apply_le (s := Fin 2 ⊕ Fin 2)
      (fun x : ChamberSite (L ^ k * N') ↦ torusBlockIndex (L ^ k) N' x.1)
      (Prod.fst : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → Fin 3 → ZMod N')
      (fun x : HolderPair (L ^ k * N') sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ L ^ k)
      (D := fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α)
      (U := fun x ↦ pairTransport q B x.1.1.1 x.1.2.1) hE0 hC0
      (fun y y' ↦ (hH y y').trans (by nlinarith [hE0 y y', hC])) (fun r hr y' ↦ ?_) hD
      (fun x _ ↦ norm_pairTransport_le_three hθ₁ hB x.2.2 hq') posL hpos₁ hposs hposl v
      y').trans (le_of_eq (by ring))
    have h := sum_norm_le_blockMajorant
      (fun x : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N' x.1.1.1.1.1)
      Prod.fst ((chamberPairQuotient L k sc q α B).submatrix Subtype.val id *
        meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (a := ⟨r, hr⟩) rfl y'
    exact (h.trans (hδH _ y')).trans_eq (mul_assoc _ _ _).symm
  have hrowb : ∀ v y', ∑ e ∈ univ.filter (fun e : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) ↦ e.1 = y'),
      ‖evalMatrix (barMeanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (chamberPairQuotient L k sc q α (-B)) e v‖ ≤ 9 / 2 * C * ∑ o, E (posL v o) y' := by
    intro v y'
    refine (sum_norm_evalMatrix_holderQuotient_apply_le (s := Fin 2 ⊕ Fin 2)
      (fun x : ChamberSite (L ^ k * N') ↦ torusBlockIndex (L ^ k) N' x.1)
      (Prod.fst : (Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2) → Fin 3 → ZMod N')
      (fun x : HolderPair (L ^ k * N') sc ↦ x.1.1) (fun x ↦ x.1.2)
      (fun x ↦ ZMod.torusSupDist x.1.1.1 x.1.2.1 ≤ L ^ k)
      (D := fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / (L ^ k : ℕ)) ^ α)
      (U := fun x ↦ pairTransport q (-B) x.1.1.1 x.1.2.1) hE0 hC0
      (fun y y' ↦ (hHb y y').trans (by nlinarith [hE0 y y', hC])) (fun r hr y' ↦ ?_) hD
      (fun x _ ↦ norm_pairTransport_le_three hθ₁ hBn x.2.2 hq') posL hpos₁ hposs hposl v
      y').trans (le_of_eq (by ring))
    have h := sum_norm_le_blockMajorant
      (fun x : {x : HolderPair (L ^ k * N') sc × (Fin 2 ⊕ Fin 2) //
        ZMod.torusSupDist x.1.1.1.1 x.1.1.2.1 ≤ L ^ k} ↦ torusBlockIndex (L ^ k) N' x.1.1.1.1.1)
      Prod.fst ((chamberPairQuotient L k sc q α (-B)).submatrix Subtype.val id *
        meanFieldC (n := 2) (ZMod.torusCast (L ^ k * N')) (fun ν ↦ -(chamberGamma ν)ᵀ)
          ![6, 6 * √2, 6 * √2, 6] ρ (torusBlockIndex (L ^ k) N') ((L ^ k : ℕ) : ℝ)⁻¹
          (blockPenaltyCoeff L k) μ (linkPhaseC q (-B)) (chamberSitePhase L k q (-B)))
      (a := ⟨r, hr⟩) rfl y'
    rw [hbar]
    exact (h.trans (hδHb _ y')).trans_eq (mul_assoc _ _ _).symm
  exact sum_norm_repr_pairMap_basisFun_le _ _ Prod.fst
    (fun v y' ↦ 9 / 2 * C * ∑ o, E (posL v o) y') hrow hrowb i y'

/-- **The imaginary part, the probe charge and the block phases on the polydisc of the marks**
(QED3.tex 31a47c5 eq:interacting-mark-radii l.17919-17934 with `e_* ≤ e √h`; the phase bound
`|φ_A^{±1}| ≤ e^{3 𝔦/2}`, l.17382-17390, `𝔦 = L^k |q| |Im A|_∞`): at a real base `A₀`, the probe
field `𝒞(t) = ∑_c t_c ĉ_c` with the stop clause `L^k |𝒞(t)| ≤ |t| C_β / e`, `|q| ≤ e_*` and
`|t_c| < e_*^{3ε}/(√h C_β)`: `|Im (A₀ + 𝒞(t))| ≤ |t| C_β / (e L^k)` on every link,
`|q| |t| C_β / e ≤ e_*^{3ε}`, and if `e_*^{3ε} ≤ 1/4` the block phases of `A₀ + 𝒞(t)` and their
inverses have modulus at most `3/2`. -/
theorem abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc {L : ℕ} [NeZero L] (hLo : Odd L)
    (k N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {σ : Type*} [Fintype σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ) {q e es h Cβ ε : ℝ}
    (hes0 : 0 < es) (hh : 0 < h) (hCβ : 0 < Cβ) (hesh : es ≤ e * √h) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (h14 : es ^ (3 * ε) ≤ 1 / 4) (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) (hA₀ : ∀ l, (A₀ l).im = 0) :
    (∀ l, |((A₀ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l).im| ≤
      ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ)) ∧ |q| * ‖t‖ * (Cβ / e) ≤ es ^ (3 * ε) ∧
    ∀ x, ‖(((chamberSitePhase L k q (A₀ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        3 / 2 ∧
      ‖((chamberSitePhase L k q (A₀ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) x : ℂˣ) : ℂ)‖ ≤ 3 / 2 := by
  have hLk : (0 : ℝ) < ((L ^ k : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hr : 0 < es ^ (3 * ε) / (√h * Cβ) :=
    div_pos (Real.rpow_pos_of_pos hes0 _) (mul_pos (Real.sqrt_pos.2 hh) hCβ)
  have htn : ‖t‖ < es ^ (3 * ε) / (√h * Cβ) :=
    (pi_norm_lt_iff hr).2 fun c ↦ mem_ball_zero_iff.1 (Set.mem_univ_pi.1 ht c)
  have ht' : ((‖t‖ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)) := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)]
    exact htn
  have hy := abs_mul_norm_mul_div_le_rpow_of_mem_ball hes0 hh hCβ hesh hqe ht'
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg t)] at hy
  have him : ∀ l, |((A₀ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l).im| ≤
      ‖t‖ * (Cβ / e) / ((L ^ k : ℕ) : ℝ) := fun l ↦ by
    rw [Pi.add_apply, Complex.add_im, hA₀ l, zero_add, le_div_iff₀ hLk, mul_comm]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hLk.le).trans (hĉ t l)
  refine ⟨him, hy, fun x ↦ ?_⟩
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have h𝔦0 : 0 ≤ |q| * ‖t‖ * (Cβ / e) :=
    mul_nonneg (mul_nonneg (abs_nonneg q) (norm_nonneg t)) (div_pos hCβ he).le
  have h𝔦 : |q| * ‖t‖ * (Cβ / e) ≤ 1 / 4 := hy.trans h14
  have hLkr : ((L ^ k : ℕ) : ℝ) = (L : ℝ) ^ k := by push_cast; ring
  have hP := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
    hLo h𝔦0 (fun b ↦ (A₀ + ∑ c, t c • (fun l ↦ (ĉ c l : ℂ)))
      (LatticeLink.equivCubicalCell.symm b))
    (fun l ↦ by
      rw [Real.norm_eq_abs, abs_mul, ← hLkr]
      refine (mul_le_mul_of_nonneg_left (him _) (abs_nonneg q)).trans (le_of_eq ?_)
      ring) (x, 1)
  refine ⟨(hP.2.trans_eq ?_).trans (exp_three_mul_div_two_le h𝔦),
    (hP.1.trans_eq ?_).trans (exp_three_mul_div_two_le h𝔦)⟩ <;>
  · congr 1
    push_cast
    ring

end AbelianGauge

/-- info:
'AbelianGauge.sum_norm_repr_pairMap_basisFun_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_repr_pairMap_basisFun_le

/-- info:
'AbelianGauge.sum_norm_evalMatrix_holderQuotient_apply_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_evalMatrix_holderQuotient_apply_le

/-- info:
'AbelianGauge.blockMajorant_mul_meanFieldC_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorant_mul_meanFieldC_le

/-- info:
'AbelianGauge.blockMajorant_barMeanFieldC_le_of_blockMajorantNorm_expWeight_inv'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorant_barMeanFieldC_le_of_blockMajorantNorm_expWeight_inv

/-- info:
'AbelianGauge.sum_mul_exp_le_and_mul_exp_le_of_sum_fiber_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_mul_exp_le_and_mul_exp_le_of_sum_fiber_le

/-- info:
'AbelianGauge.referenceTail_hleg_hfix_of_legRows'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.referenceTail_hleg_hfix_of_legRows

/-- info:
'AbelianGauge.sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.sum_norm_repr_pairMap_evalMatrix_chamberPairQuotient_le

/-- info:
'AbelianGauge.abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.abs_im_le_and_norm_chamberSitePhase_le_of_mem_polydisc

/-- info:
'AbelianGauge.blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.blockMajorantNorm_inv_blockedOperatorC_neg_transpose_le

/-- info:
'AbelianGauge.isUnit_det_blockedOperatorC_neg_transpose'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.isUnit_det_blockedOperatorC_neg_transpose
