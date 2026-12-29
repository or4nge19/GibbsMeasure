/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedSecondActivity
public import GibbsMeasure.Model.ChamberDirac.WeakenedFamiliesGauge

/-!
# Gauge covariance of the fluctuation fields

NLM1 §7, the Hölder rows and the fluctuation fields in the proof of the gauge identity of `E_k^#`
(`eq:rgnl-gauge-symmetry`, QED3.tex:12320–12354 at 31a47c5), at a global real gauge `Λ`.

* `pairTransport_sub_gradient_mul_div`, `pairTransport_neg_sub_gradient_mul_div`: the telescoped
  transport `U_{B - dΛ}(x, x') = U_B(x, x') e^{-iq(Λ(x') - Λ(x))}`
  (`pairTransport_of_eq_sub_gradient`) in the form consumed by the Hölder rows: the phase at the
  second point cancels that from the transport, "leaving exactly `exp(ieΛ(c))`, the phase of the
  first point" (12341–12343).
* `weakenedFluctuationField_sub_gradient`, `barWeakenedFluctuationField_sub_gradient`: at the
  source data of `H_k` (`τ_k`, the coarse transports `e^{iqτB(z', z)}`, QED3.tex:7618–7657),
  entrywise `W^#(B - ∇Λ) = D_u W^#(B) D_legs` and
  `W̄^#(B - ∇Λ) = D_u⁻¹ W̄^#(B) D_legs⁻¹`, `D_u = diag(e^{-iqΛ^u})` on the unit labels (`Λ^u` the
  value of `Λ` at the centre `c_k` of the unit block, QED3.tex:9271) and
  `D_legs = diag(e^{iqΛ(legSite)})` on the activity legs (any phase on the unit labels, whose
  columns vanish): "its composition with `H_k^#` thus gives the same covariance for `W_k^#`"
  (12345–12347). Entrywise, since `DecidableEq` on the legs `FirstLeg` exceeds the instance size
  limit (the carrier binds a `LinearOrder` there); the Hölder columns by
  `Matrix.holderQuotient_mul_apply`.
* `weakenedDiracCell_sub_gradient`: `M_k(X, B - ∇Λ) = D_u⁻¹ M_k(X, B) D_u` (the bilinear of `G₁`).
* `weakenedSharpShift_sub_gradient`, `barWeakenedSharpShift_sub_gradient`: the shifts by `J_k^#`
  and `J̄_k^#` of `G₂`, `G₃` at `(B' - ∇Λ, B - ∇Λ)` are those at `(B', B)` conjugated by the phases
  `φ` of the generators of the first localization (`e^{iqΛ^u}` on the unit labels,
  `e^{iqΛ(legSite)}` on the activity legs), resp. by `φ⁻¹`.
* `Extraction.gaugeSubst_barSign_eq_pairMap`: the real gauge `G_Λ` of the pairs is the diagonal
  substitution `pairMap (diag φ) (diag φ⁻¹)`, `φ = e^{iqΛ(site)}`;
  `ExteriorAlgebra.map_pairMap_diagonal_gaussianForm_of_apply_eq`,
  `ExteriorAlgebra.pairMap_diagonal_comp_pairMap_shiftRows`: it conjugates quadratic forms and
  intertwines the shifts of conjugated rows.
* `firstLegSite`, `map_gaugeSubst_weakenedFirstFamily_sub_gradient`: the first families
  `G₁, G₂, G₃` at `(A - ∇λ, 𝒞 - ∇λ')` are carried by `G_{λ+λ'}` to those at `(A, 𝒞)`, for a gauge
  covariant `𝓔` and a gauge invariant `y` (QED3.tex:12345–12351).

These are reductions, NOT the source statement: the E_k^# gauge identity is owed (Divergences
NLM1-8.1-M′).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac
  AffineSignedPerm
open scoped Kronecker

namespace ExteriorAlgebra

variable {R : Type*} [Field R] {κ : Type*} [Fintype κ] [LinearOrder κ]

/-- **A diagonal substitution conjugates the quadratic form** (home: `Substitution`, after
`map_pairMap_gaussianForm`): `ψ ↦ φ ψ`, `ψ̄ ↦ φ⁻¹ ψ̄` carries `-ψ̄ D₁ ψ` to `-ψ̄ D ψ` when
`D₁ i j = φ i D i j φ j⁻¹`. -/
theorem map_pairMap_diagonal_gaussianForm_of_apply_eq {φ : κ → R} (hφ : ∀ j, φ j ≠ 0)
    {D D₁ : Matrix κ κ R} (hD : ∀ i j, D₁ i j = φ i * D i j * (φ j)⁻¹) :
    map (pairMap (diagonal φ) (diagonal fun j ↦ (φ j)⁻¹)) (gaussianForm D₁) = gaussianForm D := by
  rw [map_pairMap_gaussianForm, diagonal_transpose]
  congr 1
  ext i j
  rw [mul_diagonal, diagonal_mul, hD]
  field_simp [hφ i, hφ j]

/-- **A diagonal substitution intertwines the shifts of conjugated rows** (home:
`RowSubstitution`, after `map_pairMap_comp_map_pairMap_shiftRows`): if
`T₁ j k = φ j T j k φ k⁻¹` and `Tb₁ j k = φ j⁻¹ Tb j k φ k`, then
`D_φ ∘ (shift by T₁, Tb₁) = (shift by T, Tb) ∘ D_φ`, `D_φ = pairMap (diag φ) (diag φ⁻¹)`. -/
theorem pairMap_diagonal_comp_pairMap_shiftRows {φ : κ → R} (hφ : ∀ j, φ j ≠ 0)
    (U : Finset κ) {T T₁ Tb Tb₁ : Matrix κ κ R} (hT : ∀ j k, T₁ j k = φ j * T j k * (φ k)⁻¹)
    (hTb : ∀ j k, Tb₁ j k = (φ j)⁻¹ * Tb j k * φ k) :
    pairMap (diagonal φ) (diagonal fun j ↦ (φ j)⁻¹) ∘ₗ
        pairMap (shiftRows U T₁) (shiftRows U Tb₁) =
      pairMap (shiftRows U T) (shiftRows U Tb) ∘ₗ
        pairMap (diagonal φ) (diagonal fun j ↦ (φ j)⁻¹) := by
  rw [pairMap_comp_pairMap, pairMap_comp_pairMap]
  congr 1 <;> ext k j <;>
    simp only [diagonal_mul, mul_diagonal, shiftRows, Matrix.of_apply, Matrix.one_apply, hT, hTb]
  · rcases eq_or_ne k j with rfl | hkj
    · have := hφ k
      split_ifs <;> field_simp
    · have := hφ k
      simp only [hkj, ite_false, zero_add]
      split_ifs
      · field_simp
      · simp
  · rcases eq_or_ne k j with rfl | hkj
    · have := hφ k
      split_ifs <;> field_simp
    · have := hφ k
      simp only [hkj, ite_false, zero_add]
      split_ifs
      · field_simp
      · simp

end ExteriorAlgebra

namespace AbelianGauge.Extraction

open ExteriorAlgebra in
/-- **The real gauge as a diagonal pair substitution** (home: `ActivityGauge`, after
`map_gaugeSubst_gen`): on the pairs `κ ×ₗ Fin 2` with the bar sign of the second coordinate and a
site map of the first, `G_Λ = pairMap (diag φ) (diag φ⁻¹)`, `φ j = e^{iqΛ(site j)}`. -/
theorem gaugeSubst_barSign_eq_pairMap {κ T : Type*} [Fintype κ] [LinearOrder κ] (q : ℝ)
    (site : κ → T) (Λ : T → ℝ) :
    gaugeSubst q (fun g : κ ×ₗ Fin 2 ↦ barSign (ofLex g).2) (fun g ↦ site (ofLex g).1) Λ =
      pairMap (diagonal fun j ↦ (Circle.exp (q * Λ (site j)) : ℂ))
        (diagonal fun j ↦ ((Circle.exp (q * Λ (site j)) : ℂ))⁻¹) := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  obtain ⟨⟨j, c⟩, rfl⟩ := toLex.surjective g
  simp only [gaugeSubst, monomialSubst, gaugePhase, pairMap, LinearMap.coe_mk, AddHom.coe_mk,
    Equiv.refl_symm, Equiv.refl_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    reindex_apply, submatrix_apply, ofLex_toLex]
  rw [← toLex.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
  fin_cases c
  · simp only [Fin.zero_eta, Fin.isValue, barSign_zero, Units.val_one, Int.cast_one, mul_one,
      Circle.coe_exp, Complex.ofReal_mul, Fin.sum_univ_two, blockDiagonal_apply_eq,
      cons_val_zero, diagonal_apply, ite_mul, zero_mul, ne_eq, zero_ne_one, not_false_eq_true,
      blockDiagonal_apply_ne, add_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring_nf
  · simp only [Fin.mk_one, Fin.isValue, barSign_one, Units.val_neg, Units.val_one,
      Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_neg, mul_one, neg_mul, Circle.coe_exp,
      Complex.ofReal_mul, Fin.sum_univ_two, blockDiagonal_apply_eq, cons_val_one,
      cons_val_fin_one, diagonal_apply, ite_mul, zero_mul, ne_eq, one_ne_zero, not_false_eq_true,
      blockDiagonal_apply_ne, zero_add, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← Complex.exp_neg]
    ring_nf

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- **The transport at a real gauge in the Hölder form** (QED3.tex:12329–12332, 12341–12343):
`U_{B - ∇Λ}(c, c') e^{iqΛ(c')} / e^{iqΛ(c)} = U_B(c, c')` (`pairTransport_of_eq_sub_gradient`). -/
theorem pairTransport_sub_gradient_mul_div (q : ℝ) (B : LatticeLink (ι → ZMod m) ι → ℂ)
    (Λ : (ι → ZMod m) → ℝ) (c c' : ι → ZMod m) :
    pairTransport q (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) c c' *
        (Circle.exp (q * Λ c') : ℂ) / (Circle.exp (q * Λ c) : ℂ) = pairTransport q B c c' := by
  rw [pairTransport_of_eq_sub_gradient q (B := B)
      (B₁ := B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) Λ fun _ _ _ _ ↦ rfl, Circle.coe_exp,
    Circle.coe_exp]
  have key : Complex.exp (Complex.I * q * ((Λ c : ℂ) - Λ c')) * Complex.exp (↑(q * Λ c') *
      Complex.I) = Complex.exp (↑(q * Λ c) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [mul_comm (Complex.exp _) (pairTransport q B c c'), mul_assoc, key, mul_div_assoc,
    div_self (Complex.exp_ne_zero _), mul_one]

/-- **The barred transport at a real gauge in the Hölder form**:
`U_{-(B - ∇Λ)}(c, c') e^{-iqΛ(c')} / e^{-iqΛ(c)} = U_{-B}(c, c')`. -/
theorem pairTransport_neg_sub_gradient_mul_div (q : ℝ) (B : LatticeLink (ι → ZMod m) ι → ℂ)
    (Λ : (ι → ZMod m) → ℝ) (c c' : ι → ZMod m) :
    pairTransport q (-(B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))) c c' *
        (Circle.exp (-(q * Λ c')) : ℂ) / (Circle.exp (-(q * Λ c)) : ℂ) =
      pairTransport q (-B) c c' := by
  have h := pairTransport_sub_gradient_mul_div q (-B) (-Λ) c c'
  have hB : (-B - fun l ↦ (gradient (Pi.single · 1) (-Λ) l : ℂ)) =
      -(B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) := by
    funext l
    simp only [Pi.sub_apply, Pi.neg_apply, map_neg]
    push_cast
    ring
  rw [hB] at h
  simpa only [Pi.neg_apply, mul_neg] using h

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction

variable {L N' K sc : ℕ} (k : ℕ) [NeZero L] [NeZero (L ^ k)] [NeZero (L * N')] [NeZero K]
  {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (m : ℝ) (Γ : Matrix s s ℂ) (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁] (c' : ℝ)
  (B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
  (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) (s'' : (Fin 3 → ZMod K) → ℂ)
  (du : (Fin 3 → ZMod (L * N')) × s → ℂ)

omit [Fintype s] in
/-- **The unitary rows of a real gauge**: `diag(e^{-iqΛ})* = diag(e^{iqΛ})`. -/
theorem conjTranspose_gaugeDiag_circleExp {n : ℕ} {X : Type*} [DecidableEq X] (Λ : X → ℝ) :
    (gaugeDiag (n := n) (s := s) fun x ↦ Circle.exp (-(q * Λ x)))ᴴ =
      diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ) := by
  rw [diagonal_conjTranspose]
  refine congrArg diagonal (funext fun a ↦ ?_)
  rw [Pi.star_apply, RCLike.star_def, ← Circle.coe_inv_eq_conj, ← Circle.exp_neg, neg_neg]

/-- **The fluctuation field at a real gauge** (reduction of "its composition with `H_k^#` thus
gives the same covariance for `W_k^#`", QED3.tex:12345–12347, to the chamber data), entrywise:
`W^#(B - ∇Λ) = D_u W^#(B) D_legs`, `D_u = diag(e^{-iqΛ^u})` on the unit labels and
`D_legs = diag(e^{iqΛ(legSite)})` on the activity legs (`du` on the unit labels, arbitrary: those
columns vanish). The ordinary rows of `H Γ` carry `e^{iqΛ(x)}` (`weakenedMeanField_…`,
`weakenedCovariance_expLinkC_sub_gradient`) and the Hölder rows that of their first point
(`Matrix.holderQuotient_mul_apply`, `pairTransport_sub_gradient_mul_div`). -/
theorem weakenedFluctuationField_sub_gradient (e : (Fin 3 → ZMod (L * N')) × s)
    (g : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    weakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a b'
        α ℓ₁ c' (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'' e g =
      (Circle.exp (-(q * Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ) *
        weakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ c' B s'' e g *
        Sum.elim du (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦
          (Circle.exp (q * Λ (legSite g)) : ℂ)) g := by
  have hu : diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
      Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) *
      diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
        Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    refine congrArg diagonal (funext fun e ↦ ?_)
    rw [← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero, Circle.coe_one]
  have hHΓ : ∀ (H : Matrix (ChamberSite (L ^ k * (L * N')) × s) ((Fin 3 → ZMod (L * N')) × s) ℂ)
      (G : Matrix ((Fin 3 → ZMod (L * N')) × s) ((Fin 3 → ZMod (L * N')) × s) ℂ),
      diagonal (fun a : ChamberSite (L ^ k * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) *
          H * diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
            Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) *
        (diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
            Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ)) * G *
          diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
            Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ))) =
      diagonal (fun a : ChamberSite (L ^ k * (L * N')) × s ↦ (Circle.exp (q * Λ a.1.1) : ℂ)) *
          (H * G) * diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
            Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) := fun H G ↦ by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (diagonal _) (diagonal _), hu, Matrix.one_mul]
  rcases g with u | g
  · simp only [weakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply, mul_zero,
      zero_mul]
  unfold weakenedFluctuationField
  rw [fromCols_apply_inr, fromCols_apply_inr, Sum.elim_inr,
    weakenedMeanField_expLinkC_sub_gradient, weakenedCovariance_expLinkC_sub_gradient,
    conjTranspose_gaugeDiag_circleExp, hHΓ]
  rcases g with ξ | ζ
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl, mul_diagonal, diagonal_mul]
    simp only [legSite, Sum.elim_inl]
    ring
  rw [evalMatrix, evalMatrix, fromCols_apply_inr, fromCols_apply_inr, transpose_apply,
    transpose_apply, holderQuotient_mul_apply, holderQuotient_mul_apply, mul_diagonal,
    mul_diagonal, diagonal_mul, diagonal_mul]
  have hU := pairTransport_sub_gradient_mul_div q B Λ ζ.1.1.1.1 ζ.1.1.2.1
  have hb : (Circle.exp (q * Λ ζ.1.1.1.1) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← hU]
  dsimp only [legSite, Sum.elim_inr]
  field_simp

/-- **The barred fluctuation field at a real gauge** (reduction of "the barred row has the
inverse phases", QED3.tex:12340–12341, for `W̄_k^#`, to the chamber data), entrywise:
`W̄^#(B - ∇Λ) = D_u⁻¹ W̄^#(B) D_legs⁻¹`, `D_u⁻¹ = diag(e^{iqΛ^u})`,
`D_legs⁻¹ = diag(e^{-iqΛ(legSite)})` (`du` arbitrary). -/
theorem barWeakenedFluctuationField_sub_gradient (V V' : Matrix s s ℂ)
    (e : (Fin 3 → ZMod (L * N')) × s)
    (g : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a b'
        α ℓ₁ V V' (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'' e g =
      (Circle.exp (q * Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ) *
        barWeakenedFluctuationField (K := K) (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' B s'' e g *
        Sum.elim du (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦
          (Circle.exp (-(q * Λ (legSite g))) : ℂ)) g := by
  rcases g with u | g
  · simp only [barWeakenedFluctuationField, fromCols_apply_inl, Matrix.zero_apply, mul_zero,
      zero_mul]
  unfold barWeakenedFluctuationField
  rw [fromCols_apply_inr, fromCols_apply_inr, Sum.elim_inr,
    barWeakenedMeanField_expLinkC_sub_gradient]
  rcases g with ξ | ζ
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl, mul_diagonal, diagonal_mul]
    simp only [legSite, Sum.elim_inl]
    ring
  rw [evalMatrix, evalMatrix, fromCols_apply_inr, fromCols_apply_inr, transpose_apply,
    transpose_apply, holderQuotient_mul_apply, holderQuotient_mul_apply, mul_diagonal,
    mul_diagonal, diagonal_mul, diagonal_mul]
  have hU := pairTransport_neg_sub_gradient_mul_div q B Λ ζ.1.1.1.1 ζ.1.1.2.1
  have hb : (Circle.exp (-(q * Λ ζ.1.1.1.1)) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  rw [← hU]
  dsimp only [legSite, Sum.elim_inr]
  field_simp

/-- **The chamber Dirac cells at a real gauge** (reduction of the gauge invariance of the bilinear
with kernel `M_k` in `G₁`, QED3.tex:12348–12349, to the chamber data):
`M(X; B - ∇Λ) = D_u⁻¹ M(X; B) D_u`, `D_u = diag(e^{-iqΛ^u})`
(`weakenedDiracPrimitive_expLinkC_sub_gradient`). -/
theorem weakenedDiracCell_sub_gradient (X : Finset (Fin 3 → ZMod K)) :
    weakenedDiracCell (sc := sc) γ w ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
        b' ℓ₁ (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) X =
      diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ)) *
        weakenedDiracCell (sc := sc) γ w ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * N'))
          m Γ (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N')))
          q a b' ℓ₁ B X *
        diagonal (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (-(q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))))) : ℂ)) :=
  weakenedDiracPrimitive_expLinkC_sub_gradient γ w ρ k ℓ₁ _ sc Γ cubeNeighbours a b' q B Λ X

/-- **The `J_k^#` shift at a real gauge** (reduction of the gauge covariance of the shift
`ψ^# ↦ ψ^# + J_k^# Ψ` in `G₂`, `G₃`, QED3.tex:12333–12347, to the chamber data), entrywise: the
shift matrix at `(B' - ∇Λ, B - ∇Λ)` is that at `(B', B)` conjugated by the phases
`φ = e^{iqΛ^u}` of the unit labels and `e^{iqΛ(legSite)}` of the activity legs,
`J'(i, j) = φ(i) J(i, j) φ(j)⁻¹`. -/
theorem weakenedSharpShift_sub_gradient (B' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N')))
    (Fin 3) → ℂ) (i j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    weakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
        b' α ℓ₁ (B' - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
        (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'' i j =
      (Sum.elim (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ))
          (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦ (Circle.exp (q * Λ (legSite g)) : ℂ))
          i) *
        weakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ B' B s'' i j *
        (Sum.elim (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ))
          (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦ (Circle.exp (q * Λ (legSite g)) : ℂ))
          j)⁻¹ := by
  rcases i with e' | g <;> rcases j with e | g'
  · simp only [weakenedSharpShift, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, zero_mul]
  · simp only [weakenedSharpShift, fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, zero_mul]
  swap
  · simp only [weakenedSharpShift, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
  unfold weakenedSharpShift
  rw [fromBlocks_apply₂₁, fromBlocks_apply₂₁, transpose_apply, transpose_apply, Matrix.sub_apply,
    Matrix.sub_apply, Sum.elim_inl, Sum.elim_inr, weakenedMeanField_expLinkC_sub_gradient,
    weakenedMeanField_expLinkC_sub_gradient, conjTranspose_gaugeDiag_circleExp]
  rcases g with ξ | ζ
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl, evalMatrix_apply_inl, evalMatrix_apply_inl,
      mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul]
    simp only [legSite, Sum.elim_inl, Circle.exp_neg, Circle.coe_inv]
    ring
  simp only [evalMatrix, fromCols_apply_inr, transpose_apply]
  rw [holderQuotient_mul_apply, holderQuotient_mul_apply, holderQuotient_mul_apply,
    holderQuotient_mul_apply]
  simp only [mul_diagonal, diagonal_mul]
  rw [← pairTransport_sub_gradient_mul_div q B' Λ ζ.1.1.1.1 ζ.1.1.2.1,
    ← pairTransport_sub_gradient_mul_div q B Λ ζ.1.1.1.1 ζ.1.1.2.1]
  have hb : (Circle.exp (q * Λ ζ.1.1.1.1) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  dsimp only [legSite, Sum.elim_inr]
  simp only [Circle.exp_neg, Circle.coe_inv]
  field_simp

/-- **The `J̄_k^#` shift at a real gauge** (the barred row has the inverse phases,
QED3.tex:12340–12341), entrywise: `J̄'(i, j) = φ(i)⁻¹ J̄(i, j) φ(j)`. -/
theorem barWeakenedSharpShift_sub_gradient (V V' : Matrix s s ℂ)
    (B' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (i j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    barWeakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast _) L (torusBlockIndex (L ^ k) (L * N'))
        m Γ (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q
        a b' α ℓ₁ V V' (B' - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ))
        (B - fun l ↦ (gradient (Pi.single · 1) Λ l : ℂ)) s'' i j =
      (Sum.elim (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ))
          (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦ (Circle.exp (q * Λ (legSite g)) : ℂ))
          i)⁻¹ *
        barWeakenedSharpShift (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' B' B s'' i j *
        Sum.elim (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ))
          (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦ (Circle.exp (q * Λ (legSite g)) : ℂ))
          j := by
  rcases i with e' | g <;> rcases j with e | g'
  · simp only [barWeakenedSharpShift, fromBlocks_apply₁₁, Matrix.zero_apply, mul_zero, zero_mul]
  · simp only [barWeakenedSharpShift, fromBlocks_apply₁₂, Matrix.zero_apply, mul_zero, zero_mul]
  swap
  · simp only [barWeakenedSharpShift, fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, zero_mul]
  unfold barWeakenedSharpShift
  rw [fromBlocks_apply₂₁, fromBlocks_apply₂₁, transpose_apply, transpose_apply, Matrix.sub_apply,
    Matrix.sub_apply, Sum.elim_inl, Sum.elim_inr, barWeakenedMeanField_expLinkC_sub_gradient,
    barWeakenedMeanField_expLinkC_sub_gradient]
  rcases g with ξ | ζ
  · rw [evalMatrix_apply_inl, evalMatrix_apply_inl, evalMatrix_apply_inl, evalMatrix_apply_inl,
      mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul]
    simp only [legSite, Sum.elim_inl, Circle.exp_neg, Circle.coe_inv]
    field_simp
  simp only [evalMatrix, fromCols_apply_inr, transpose_apply]
  rw [holderQuotient_mul_apply, holderQuotient_mul_apply, holderQuotient_mul_apply,
    holderQuotient_mul_apply]
  simp only [mul_diagonal, diagonal_mul]
  rw [← pairTransport_neg_sub_gradient_mul_div q B' Λ ζ.1.1.1.1 ζ.1.1.2.1,
    ← pairTransport_neg_sub_gradient_mul_div q B Λ ζ.1.1.1.1 ζ.1.1.2.1]
  have hb : (Circle.exp (q * Λ ζ.1.1.1.1) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  dsimp only [legSite, Sum.elim_inr]
  simp only [Circle.exp_neg, Circle.coe_inv]
  field_simp

/-! ### The first families at a real gauge -/

section FirstFamily

variable {K' : ℕ}

omit [NeZero L] [NeZero (L ^ k)] [NeZero (L * N')] [NeZero K] [DecidableEq s] [Fintype s] in
/-- **The photon site of a generator of the first localization**: `Λ^u`'s site, the centre `c_k`
of the unit block (the image of `blockCenter (L^k)`), on a unit label; `legSite` on an activity
leg (QED3.tex:12333–12343, 9271: the unit labels carry `e^{iqΛ^u}`, "the restriction to unit
sites", the legs the phase of their first point). It is the site of the rows of `sub_{Y,B}`
(`gaugeSubst_comp_reconstructionSubstitutionMap_sub_gradient`). -/
def firstLegSite : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) →
    Fin 3 → ZMod (L ^ k * (L * N')) :=
  Sum.elim (fun e ↦ ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1))) legSite

omit [NeZero L] [NeZero (L ^ k)] [NeZero (L * N')] [NeZero K] [DecidableEq s] [Fintype s] in
/-- The phases at `firstLegSite` in the `Sum.elim` form of `weakenedSharpShift_sub_gradient`. -/
theorem coe_circleExp_firstLegSite (Λ : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ)
    (j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    (Circle.exp (q * Λ (firstLegSite k j)) : ℂ) =
      Sum.elim (fun e : (Fin 3 → ZMod (L * N')) × s ↦ (Circle.exp (q *
          Λ (ZMod.torusCast _ (blockCenter (L ^ k) (ZMod.torusLift e.1)))) : ℂ))
          (fun g : ActivityLeg (L ^ k * (L * N')) sc s ↦ (Circle.exp (q * Λ (legSite g)) : ℂ))
          j := by
  rcases j with e | g <;> rfl

open ExteriorAlgebra in
/-- **The first families at a real gauge** (reduction of the gauge invariance of `G₁`, `G₂`,
`G₃` in the proof of `eq:rgnl-gauge-symmetry`, QED3.tex:12345–12351, to the chamber data, NOT the
source statement): at the connections `(A - ∇λ, 𝒞 - ∇λ')`, the real gauge `G_{λ+λ'}` of the
generators of the first localization (sites `firstLegSite`) carries `Gᵢ(σ, X)` to its value at
`(A, 𝒞)`. `G₁`: the cells `M_k` are conjugated by the unit phases
(`weakenedDiracCell_sub_gradient`); `G₂`, `G₃`: the gauge intertwines the shifts by
`J_k^#`, `J̄_k^#` (`weakenedSharpShift_sub_gradient`); the incoming family `𝓔` is gauge covariant
(`hE`, the gauge clause of `𝓔 ∈ K_k^x`, at the four connection pairs `hd`, …, `hdZ₁` of its
domain) and `y(X)` is gauge invariant (`hy`; for the mass form `map_gaugeSubst_diagBilin`). -/
theorem map_gaugeSubst_weakenedFirstFamily_sub_gradient
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))]
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    {near : Finset (Fin 3 → ZMod K) → Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3))}
    {dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ))}
    {E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hE : IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ firstLegSite k (ofLex g).1) near dom E)
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (lam lam' : (Fin 3 → ZMod (L ^ k * (L * N'))) → ℝ) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hy : map (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
      (lam + lam')) (y X) = y X)
    (hd : (A, Cc) ∈ dom)
    (hd₁ : (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ),
      Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) ∈ dom)
    (hdZ : (A + Zf fun i ↦ σ (.inl i), Cc) ∈ dom)
    (hdZ₁ : (A - (fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)) + Zf (fun i ↦ σ (.inl i)),
      Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) ∈ dom) (i : Fin 3) :
    map (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ firstLegSite k (ofLex g).1)
        (lam + lam'))
        (weakenedFirstFamily (sc := sc) γ w ρ (ZMod.torusCast _) L
          (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
            (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
          b' α ℓ₁ V V' Zf (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ))
          (Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) E y i X σ) =
      weakenedFirstFamily (sc := sc) γ w ρ (ZMod.torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ
        (nestedPhaseMap (ZMod.torusCast _) L k ZMod.torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (ZMod.torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' Zf A Cc E y i X σ := by
  have hg : ∀ l, (gradient (Pi.single · 1) (lam + lam') l : ℂ) =
      (gradient (Pi.single · 1) lam l : ℂ) + (gradient (Pi.single · 1) lam' l : ℂ) := fun l ↦ by
    rw [map_add, Pi.add_apply, Complex.ofReal_add]
  have hB : (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)) +
      (Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) =
      A + Cc - fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ) := funext fun l ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, hg]
    ring
  have hBZ : (A - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ)) +
      (Cc - fun l ↦ (gradient (Pi.single · 1) lam' l : ℂ)) + Zf (fun i ↦ σ (.inl i)) =
      A + Cc + Zf (fun i ↦ σ (.inl i)) -
        fun l ↦ (gradient (Pi.single · 1) (lam + lam') l : ℂ) := funext fun l ↦ by
    simp only [Pi.add_apply, Pi.sub_apply, hg]
    ring
  have hφ : ∀ j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')),
      (Circle.exp (q * (lam + lam') (firstLegSite k j)) : ℂ) ≠ 0 := fun _ ↦ Circle.coe_ne_zero _
  have hEZ := hE X lam lam' (A + Zf fun i ↦ σ (.inl i), Cc) hdZ _ hdZ₁
    (fun l _ ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring) fun l _ ↦ rfl
  have hE0 := hE X lam lam' (A, Cc) hd _ hd₁ (fun l _ ↦ rfl) fun l _ ↦ rfl
  rw [gaugeSubst_barSign_eq_pairMap] at hEZ hE0 hy ⊢
  have hcell := weakenedDiracCell_sub_gradient (sc := sc) k γ w ρ m Γ q a b' ℓ₁ (A + Cc)
    (lam + lam') X
  have hcellZ := weakenedDiracCell_sub_gradient (sc := sc) k γ w ρ m Γ q a b' ℓ₁
    (A + Cc + Zf fun i ↦ σ (.inl i)) (lam + lam') X
  fin_cases i
  · simp only [weakenedFirstFamily, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [hBZ, hB, map_sub]
    refine congrArg₂ (· - ·) (map_pairMap_diagonal_gaussianForm_of_apply_eq hφ fun i j ↦ ?_)
      (map_pairMap_diagonal_gaussianForm_of_apply_eq hφ fun i j ↦ ?_) <;>
    rcases i with e' | g <;> rcases j with e | g' <;>
      simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂,
        Matrix.zero_apply, mul_zero, zero_mul, hcell, hcellZ, mul_diagonal, diagonal_mul,
        Circle.exp_neg, Circle.coe_inv] <;> rfl
  · simp only [weakenedFirstFamily, Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [hBZ, hB, map_sub, hE0, ← AlgHom.comp_apply, map_comp_map,
      pairMap_diagonal_comp_pairMap_shiftRows hφ _ (fun j j' ↦ ?_) (fun j j' ↦ ?_), ← map_comp_map,
      AlgHom.comp_apply, hEZ]
    · rw [coe_circleExp_firstLegSite, coe_circleExp_firstLegSite]
      exact weakenedSharpShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ (A + Cc) (lam + lam') _ _ j j'
    · rw [coe_circleExp_firstLegSite, coe_circleExp_firstLegSite]
      exact barWeakenedSharpShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ (A + Cc) (lam + lam') _ _ _
        _ j j'
  · simp only [weakenedFirstFamily, Fin.reduceFinMk, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    rw [hBZ, hB, map_sub, hy, ← AlgHom.comp_apply, map_comp_map,
      pairMap_diagonal_comp_pairMap_shiftRows hφ _ (fun j j' ↦ ?_) (fun j j' ↦ ?_), ← map_comp_map,
      AlgHom.comp_apply, hy]
    · rw [coe_circleExp_firstLegSite, coe_circleExp_firstLegSite]
      exact weakenedSharpShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ (A + Cc) (lam + lam') _ _ j j'
    · rw [coe_circleExp_firstLegSite, coe_circleExp_firstLegSite]
      exact barWeakenedSharpShift_sub_gradient k γ w ρ m Γ q a b' α ℓ₁ (A + Cc) (lam + lam') _ _ _
        _ j j'

end FirstFamily

end AbelianGauge
