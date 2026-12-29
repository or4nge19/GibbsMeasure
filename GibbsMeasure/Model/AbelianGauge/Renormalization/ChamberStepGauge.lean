/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepChangeOfVariables
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedFluctuationGauge

/-!
# The gauge identity of the evaluated interaction at the step

The last part of the change of variables of the step (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10780–10798): under `Ψ ↦ e^{i e_k ω_k} Ψ`,
`Ψ̄ ↦ e^{-i e_k ω_k} Ψ̄` the evaluated interaction `I_k^x[m, 𝓔]` at the photon connection
`𝒜 + 𝒵 - dω_k` becomes the one at `𝒜 + 𝒵`: "the transport identity intertwines the Dirac operator
and every average, so it also holds for `H_k` and `D_k`. Gauge covariance of the activity and
invariance of the mass pairing consequently turn its first connection argument `𝒜 + 𝒵 - dω_k`
into `𝒜 + 𝒵`."

* `AffineSignedPerm.barMeanFieldC_gauge`: `H̄_k' = diag(c) H̄_k diag(κ)⁻¹` (the barred field map
  carries the inverse phases; from `barMeanFieldC_eq_meanFieldC` and `meanFieldC_gauge`).
* `AffineSignedPerm.evalMatrix_gauge`: the evaluation matrix of gauged fields and Hölder quotients
  is the gauged evaluation matrix, `(evalMatrix H' δ') = diag(k) (evalMatrix H δ) diag(g ⊕ g_q)`.
* `AbelianGauge.Extraction.map_pairMap_diagonal_diagBilin`: the mass pairing `⟨ψ̄, A ψ⟩` is fixed by
  a diagonal pair substitution whose barred and unbarred factors are inverse on each site.
* `AffineSignedPerm.map_pairMap_stepInteraction_gauge`: the gauge identity of the evaluated
  interaction for the generic operators of the carrier, given the gauge laws of the link field,
  of the two Hölder quotients and of the activities.
* `AbelianGauge.Extraction.gaugeSubst_barSign_eq_pairMap_of_decidableEq`: the real gauge `G_Λ` as a
  diagonal pair substitution, at any decidable equality of the legs.
* At the chamber data: `AbelianGauge.chamberPairQuotient_sub_gradient`,
  `AbelianGauge.chamberPairQuotient_neg_sub_gradient` (the Hölder quotients carry the phase of the
  first point of their pair), `AbelianGauge.barMeanFieldC_chamber_sub_gradient`
  (`H̄_k(B - ∇ω) = e^{-iqω} H̄_k(B) u`), and
  `AbelianGauge.map_pairMap_chamberStepInteraction_sub_gradient`: if every activity is gauge
  covariant between `(X - ∇ω, C)` and `(X, C)` (`G_ω 𝓔(Y; X - ∇ω, C) = 𝓔(Y; X, C)`, the clause of
  `chamberActivitySpace`), then `I_k^x[m, 𝓔](X - ∇ω, C)` under `Ψ ↦ u Ψ`, `Ψ̄ ↦ u⁻¹ Ψ̄` is
  `I_k^x[m, 𝓔](X, C)`, `u = e^{iqω(c_z)}`.
  Witness of the covariance premise by a non-scalar family (the mass form of the legs):
  `AbelianGauge.map_gaugeSubst_diagBilin_activityLeg`.

## References

* QED3.tex 31a47c5: prop:rg-step-density-identity l.10707–10770, proof l.10780–10798;
  eq:rg-step-interaction-action l.10636–10646; the Hölder quotients l.10622–10629.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AffineSignedPerm

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  {s B : Type*} [Fintype s] [DecidableEq s] [Fintype B] [DecidableEq B]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) (β : X → B) (η b μ : ℝ)
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **Real gauge covariance of the barred field map** (FBM1's `H̄_k = 𝖢⁻¹ H_k(-A) 𝖢` with NLM1's
`H_k(B¹)(x, ·) = e^{i e Λ(x)} H_k(B)(x, ·) e^{-i e Λ^u}`): if the bond phases of `z'` are those of
`z` conjugated by `c` and the phases are `ψ c κ⁻¹`, then `H̄_k' = diag(c) H̄_k diag(κ)⁻¹`, the
inverse phases of `meanFieldC_gauge`. -/
theorem barMeanFieldC_gauge (z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ)
    (c : X → ℂˣ) (κ : B → ℂˣ) (hη : η ≠ 0)
    (h : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1) :
    barMeanFieldC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹) =
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)) *
        barMeanFieldC p γ w ρ β η b μ z ψ *
        diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) := by
  have h' : ∀ x i, bondPhaseC p z'⁻¹ x i =
      ((((c⁻¹) x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z⁻¹ x i *
        ((c⁻¹) (chamberNeighbor p x i).1 : ℂˣ) := by
    intro x i
    rw [bondPhaseC_inv, bondPhaseC_inv, h x i]
    simp only [Pi.inv_apply, inv_inv, Units.val_inv_eq_inv_val, mul_inv]
  have hψ : (fun x ↦ ψ x * c x * (κ (β x))⁻¹)⁻¹ = fun x ↦ ψ⁻¹ x * c⁻¹ x * (κ⁻¹ (β x))⁻¹ := by
    funext x
    simp only [Pi.inv_apply, mul_inv, inv_inv]
  rw [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ z' _ hw,
    barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ z ψ hw, hψ,
    meanFieldC_gauge p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ hw z⁻¹ z'⁻¹ ψ⁻¹ c⁻¹ κ⁻¹ hη h']
  simp only [Pi.inv_apply, inv_inv]

end Gauge

section Evaluation

/-- **The evaluation matrix of gauged fields**: for `H' = diag(g) H diag(k)` and Hölder quotients
`δ' = diag(g_q) δ diag(g')` with `g' g = 1`, `evalMatrix H' δ' = diag(k) (evalMatrix H δ)
diag(g ⊕ g_q)`: each ordinary leg carries the phase of its site, each pair leg that of its pair. -/
theorem evalMatrix_gauge {V C Q : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    [Fintype Q] [DecidableEq Q] (H : Matrix C V ℂ) (δ : Matrix Q C ℂ) (g g' : C → ℂ)
    (hg : ∀ x, g' x * g x = 1) (gq : Q → ℂ) (k : V → ℂ) :
    evalMatrix (diagonal g * H * diagonal k) (diagonal gq * δ * diagonal g') =
      diagonal k * evalMatrix H δ * diagonal (Sum.elim g gq) := by
  ext v j
  rcases j with x | y
  · simp only [evalMatrix_apply_inl, mul_diagonal, diagonal_mul, Sum.elim_inl]
    ring
  · simp only [evalMatrix_apply_inr, mul_diagonal, diagonal_mul, Sum.elim_inr, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    linear_combination (gq y * δ y x * H x v * k v) * hg x

end Evaluation

end AffineSignedPerm

namespace AbelianGauge.Extraction

/-- **The mass pairing is fixed by an inverse diagonal pair substitution**: if the unbarred factor
`φ` and the barred factor `φ'` are inverse on the two legs of each site, `ψ ↦ φ ψ`, `ψ̄ ↦ φ' ψ̄`
fixes `⟨ψ̄, A ψ⟩_X = ν ∑_{x over X} ∑_{β β'} A_{ββ'} ψ̄_β(x) ψ_{β'}(x)` (the "invariance of the mass
pairing" of QED3.tex 31a47c5 l.10795–10797). -/
theorem map_pairMap_diagonal_diagBilin {κ C V s : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq κ] [DecidableEq C] [Fintype V] [Fintype s] (cube : V → C) (ψ ψb : V × s → κ)
    (φ φ' : κ → ℂ) (hφ : ∀ x β β', φ' (ψb (x, β)) * φ (ψ (x, β')) = 1) (ν : ℝ)
    (A : Matrix s s ℂ) (X : Finset C) :
    ExteriorAlgebra.map (ExteriorAlgebra.pairMap (diagonal φ) (diagonal φ'))
        (diagBilin cube (fun a ↦ toLex (ψ a, 0)) (fun a ↦ toLex (ψb a, 1)) ν A X) =
      diagBilin cube (fun a ↦ toLex (ψ a, 0)) (fun a ↦ toLex (ψb a, 1)) ν A X := by
  have h0 : ∀ j, ExteriorAlgebra.map (ExteriorAlgebra.pairMap (diagonal φ) (diagonal φ'))
      (gen (toLex (j, (0 : Fin 2)))) = φ j • gen (toLex (j, (0 : Fin 2))) := fun j ↦ by
    rw [gen, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.pairMap_single_zero, ← map_smul]
    congr 1
    simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h1 : ∀ j, ExteriorAlgebra.map (ExteriorAlgebra.pairMap (diagonal φ) (diagonal φ'))
      (gen (toLex (j, (1 : Fin 2)))) = φ' j • gen (toLex (j, (1 : Fin 2))) := fun j ↦ by
    rw [gen, ExteriorAlgebra.map_apply_ι, ExteriorAlgebra.pairMap_single_one, ← map_smul]
    congr 1
    simp only [diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [diagBilin, map_sum, map_smul, map_mul, h0, h1, smul_mul_smul_comm, hφ, one_smul]

/-- **The real gauge as a diagonal pair substitution at any decidable equality of the legs**
(`gaugeSubst_barSign_eq_pairMap`, whose diagonals read the decidable equality of the order). -/
theorem gaugeSubst_barSign_eq_pairMap_of_decidableEq {κ T : Type*} [Fintype κ] [LinearOrder κ]
    [DecidableEq κ] (q : ℝ) (site : κ → T) (Λ : T → ℝ) :
    gaugeSubst q (fun g : κ ×ₗ Fin 2 ↦ barSign (ofLex g).2) (fun g ↦ site (ofLex g).1) Λ =
      ExteriorAlgebra.pairMap (diagonal fun j ↦ (Circle.exp (q * Λ (site j)) : ℂ))
        (diagonal fun j ↦ ((Circle.exp (q * Λ (site j)) : ℂ))⁻¹) := by
  obtain rfl : ‹DecidableEq κ› = LinearOrder.toDecidableEq := Subsingleton.elim _ _
  exact gaugeSubst_barSign_eq_pairMap q site Λ

end AbelianGauge.Extraction

namespace AffineSignedPerm

section Step

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) [LinearOrder (B × s)] {Q Cb : Type*} [Fintype Q] [DecidableEq Q] [Fintype Cb]
  [DecidableEq Cb] [LinearOrder (((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s))]
  (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)

include hw in
/-- **The gauge identity of the evaluated interaction** (QED3.tex 31a47c5 l.10788–10797), for the
generic operators of the carrier: if the link field `z'` is `z` gauged by `c`, the block phases
are `ψ c κ⁻¹`, the Hölder quotients are gauged by the phases `c_q` of their pairs
(`δ' = diag(c_q)⁻¹ δ diag(c)`, `δ̄' = diag(c_q) δ̄ diag(c)⁻¹`) and every activity is covariant
under the leg phases `c⁻¹ ⊕ c_q⁻¹` (`Φ`), then the evaluated interaction at the gauged data,
substituted by `Ψ ↦ κ⁻¹ Ψ`, `Ψ̄ ↦ κ Ψ̄`, is the evaluated interaction at the original data: `H_k`,
`H̄_k`, the Hölder quotients carry the gauge to the legs (`evalMatrix_gauge`), the mass pairing is
invariant (`map_pairMap_diagonal_diagBilin`) and the activities absorb it. -/
theorem map_pairMap_stepInteraction_gauge (cube : X × SignedPerm (Fin (n + 1)) → Cb) (ν : ℝ)
    (δ δ' δb δb' : Matrix (Q × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ c : X → ℂˣ) (κ : B → ℂˣ) (cq : Q → ℂˣ)
    (hη : η ≠ 0)
    (hz : ∀ x i, bondPhaseC p z' x i =
      (((c x.1)⁻¹ : ℂˣ) : ℂ) * bondPhaseC p z x i * c (chamberNeighbor p x i).1)
    (hδ : δ' = diagonal (fun a : Q × s ↦ (((cq a.1)⁻¹ : ℂˣ) : ℂ)) * δ *
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ)))
    (hδb : δb' = diagonal (fun a : Q × s ↦ (cq a.1 : ℂ)) * δb *
      diagonal (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ)))
    (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 𝓔' : Finset Cb →
      ExteriorAlgebra ℂ ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
    (Φ : ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ((((X × SignedPerm (Fin (n + 1))) × s) ⊕ (Q × s)) ×ₗ Fin 2 → ℂ))
    (hΦ : Φ = ExteriorAlgebra.pairMap
      (diagonal (Sum.elim (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (((c a.1.1)⁻¹ : ℂˣ) : ℂ))
        fun a : Q × s ↦ (((cq a.1)⁻¹ : ℂˣ) : ℂ)))
      (diagonal (Sum.elim (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ))
        fun a : Q × s ↦ (cq a.1 : ℂ))))
    (h𝓔 : ∀ Y ∈ Pol, ExteriorAlgebra.map Φ (𝓔' Y) = 𝓔 Y) :
    ExteriorAlgebra.map (ExteriorAlgebra.pairMap
        (diagonal fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) (diagonal fun a : B × s ↦ (κ a.1 : ℂ)))
        (stepInteraction p γ w ρ β η b μ cube ν δ' δb' z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹) m
          Pol 𝓔') =
      stepInteraction p γ w ρ β η b μ cube ν δ δb z ψ m Pol 𝓔 := by
  have hE : evalMatrix (meanFieldC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹)) δ' =
      diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) * evalMatrix (meanFieldC p γ w ρ β η b μ z ψ) δ *
        diagonal (Sum.elim (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
          (((c a.1.1)⁻¹ : ℂˣ) : ℂ)) fun a : Q × s ↦ (((cq a.1)⁻¹ : ℂˣ) : ℂ)) := by
    rw [meanFieldC_gauge p γ w ρ β η b μ hw z z' ψ c κ hη hz, hδ]
    refine evalMatrix_gauge _ _ _ _ (fun a ↦ ?_) _ _
    simp
  have hEb : evalMatrix (barMeanFieldC p γ w ρ β η b μ z' (fun x ↦ ψ x * c x * (κ (β x))⁻¹))
      δb' = diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
        evalMatrix (barMeanFieldC p γ w ρ β η b μ z ψ) δb *
        diagonal (Sum.elim (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (c a.1.1 : ℂ))
          fun a : Q × s ↦ (cq a.1 : ℂ)) := by
    rw [barMeanFieldC_gauge p γ w ρ β η b μ hw z z' ψ c κ hη hz, hδb]
    refine evalMatrix_gauge _ _ _ _ (fun a ↦ ?_) _ _
    simp
  have hk : diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) *
      diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  have hk' : diagonal (fun a : B × s ↦ (κ a.1 : ℂ)) *
      diagonal (fun a : B × s ↦ (((κ a.1)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext a
    simp
  unfold stepInteraction
  rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, ExteriorAlgebra.pairMap_comp_pairMap, hE,
    hEb]
  simp only [← Matrix.mul_assoc, hk, hk', Matrix.one_mul]
  rw [← ExteriorAlgebra.pairMap_comp_pairMap, ← ExteriorAlgebra.map_comp_map, AlgHom.comp_apply,
    ← hΦ]
  refine congrArg (ExteriorAlgebra.map _) ?_
  rw [map_add, map_neg, map_smul, map_sum, Finset.sum_congr rfl h𝓔, hΦ,
    AbelianGauge.Extraction.map_pairMap_diagonal_diagBilin cube Sum.inl Sum.inl _ _
      (fun x β β' ↦ by simp) ν 1 univ]

end Step

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction

section ChamberStepGauge

/-- **The Hölder quotients of a gauged connection at the chamber data** (QED3.tex 31a47c5
l.10622–10629 with the transport identity l.10783–10787): `δ_{B - ∇ω} = diag(e^{iqω(x)}) δ_B
diag(e^{-iqω})`, `x` the photon site of the first point of each pair. -/
theorem chamberPairQuotient_sub_gradient (L k : ℕ) {T : ℕ} [NeZero T] (sc : ℕ) (q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    chamberPairQuotient L k sc q α (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) =
      diagonal (fun a : HolderPair T sc × (Fin 2 ⊕ Fin 2) ↦
          (Circle.exp (q * ω a.1.1.1.1) : ℂ)) * chamberPairQuotient L k sc q α B *
        diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
          (Circle.exp (-(q * ω a.1.1)) : ℂ)) := by
  have hU : ∀ c c' : Fin 3 → ZMod T,
      pairTransport q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) c c' =
        (Circle.exp (q * ω c) : ℂ) * pairTransport q B c c' *
          (Circle.exp (-(q * ω c')) : ℂ) := by
    intro c c'
    have h0 := Circle.coe_ne_zero (Circle.exp (q * ω c))
    have h1 := Circle.coe_ne_zero (Circle.exp (q * ω c'))
    rw [← pairTransport_sub_gradient_mul_div q B ω c c', Circle.exp_neg, Circle.coe_inv]
    field_simp
  have he : ∀ t : ℝ, (Circle.exp t : ℂ) * (Circle.exp (-t) : ℂ) = 1 := fun t ↦ by
    rw [← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero, Circle.coe_one]
  ext a b
  rw [mul_diagonal, diagonal_mul]
  simp only [chamberPairQuotient, Matrix.holderQuotient_apply_of_scalar]
  split_ifs with h1 h2 h3
  · exact absurd (Prod.mk.inj (h1.symm.trans h2)).1.symm a.1.2.1
  · subst h1
    dsimp only
    rw [hU]
    ring
  · subst h3
    dsimp only
    rw [mul_right_comm, he, one_mul]
  · simp

/-- **The barred Hölder quotients of a gauged connection** (the quotients at `-B`):
`δ_{-(B - ∇ω)} = diag(e^{-iqω(x)}) δ_{-B} diag(e^{iqω})`. -/
theorem chamberPairQuotient_neg_sub_gradient (L k : ℕ) {T : ℕ} [NeZero T] (sc : ℕ) (q α : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    chamberPairQuotient L k sc q α (-(B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) =
      diagonal (fun a : HolderPair T sc × (Fin 2 ⊕ Fin 2) ↦
          (Circle.exp (-(q * ω a.1.1.1.1)) : ℂ)) * chamberPairQuotient L k sc q α (-B) *
        diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦ (Circle.exp (q * ω a.1.1) : ℂ)) := by
  have h := chamberPairQuotient_sub_gradient L k sc q α (-B) (-ω)
  have hB : (-B - fun l ↦ (gradient (Pi.single · 1) (-ω) l : ℂ)) =
      -(B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) := by
    funext l
    simp only [Pi.sub_apply, Pi.neg_apply, map_neg]
    push_cast
    ring
  rw [hB] at h
  simpa only [Pi.neg_apply, mul_neg, neg_neg] using h

/-- **The barred field map of a gauged connection at the chamber data**:
`H̄_k(B - ∇ω) = e^{-iqω} H̄_k(B) u`, `u = e^{iqω(c_z)}` on the unit sites (the inverse phases of
`meanFieldC_chamber_sub_gradient`). -/
theorem barMeanFieldC_chamber_sub_gradient (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ}
    [NeZero T] (hT : T = L ^ k * (L * N)) (ρ η b μ q : ℝ) (hη : η ≠ 0)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ
        (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
        (chamberSitePhase L k q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) =
      diagonal (fun a : ChamberSite T × (Fin 2 ⊕ Fin 2) ↦
          ((Circle.toUnits (Circle.exp (-(q * ω a.1.1))) : ℂˣ) : ℂ)) *
        barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
          (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ (linkPhaseC q B)
          (chamberSitePhase L k q B) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (chamberUnitGaugePhase L k N q ω a.1 : ℂ)) := by
  have h := barMeanFieldC_gauge (ZMod.torusCast T) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) η b μ
    sum_smul_bondDirection_standard (linkPhaseC q B)
    (linkPhaseC q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) (chamberSitePhase L k q B)
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x))))
    (fun z ↦ (chamberUnitGaugePhase L k N q ω z)⁻¹) hη
    (bondPhaseC_linkPhaseC_sub_gradient q B ω)
  simp only [inv_inv] at h
  rw [chamberSitePhase_sub_gradient L k N hT q B ω]
  exact h

/-- **The gauge identity of the evaluated interaction at the step data** (QED3.tex 31a47c5
prop:rg-step-density-identity, proof l.10788–10798: "the transport identity intertwines the Dirac
operator and every average, so it also holds for `H_k` and `D_k`. Gauge covariance of the activity
and invariance of the mass pairing consequently turn its first connection argument `𝒜 + 𝒵 - dω_k`
into `𝒜 + 𝒵`"): if every activity of `Pol` is gauge covariant between `(X - ∇ω, C)` and
`(X, C)` (`G_ω 𝓔(Y; X - ∇ω, C) = 𝓔(Y; X, C)`, the gauge clause of `chamberActivitySpace` at
`λ = ω`, `λ' = 0`), then `I_k^x[m, 𝓔](X - ∇ω, C)` substituted by `Ψ ↦ u Ψ`, `Ψ̄ ↦ u⁻¹ Ψ̄`,
`u = e^{iqω(c_z)}` (`chamberUnitGaugePhase`), is `I_k^x[m, 𝓔](X, C)`, at every mass, character,
charge and Hölder exponent. This is the premise `hV` of
`stepTransform_chamberInputDensity_eq_blockTransform` at one photon coordinate. -/
theorem map_pairMap_chamberStepInteraction_sub_gradient (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * (L * N)) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (X C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod (L ^ k * (L * N))) → ℝ)
    (h𝓔 : ∀ Y ∈ Pol, ExteriorAlgebra.map (gaugeSubst q
        (fun g : ActivityLeg (L ^ k * (L * N)) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) ω)
        (𝓔 Y (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ), C)) = 𝓔 Y (X, C)) :
    ExteriorAlgebra.map (ExteriorAlgebra.pairMap
        (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (chamberUnitGaugePhase L k N q ω a.1 : ℂ))
        (diagonal fun a : (Fin 3 → ZMod (L * N)) × (Fin 2 ⊕ Fin 2) ↦
          (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)))
        (chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔
          (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) C) =
      chamberStepInteraction ρ μk L k (L * N) sc rfl cube q α αχ m Pol 𝓔 X C := by
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ ≠ 0 :=
    inv_ne_zero (Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L)))
  have hc : ∀ t : ℝ, (((Circle.toUnits (Circle.exp (-t)))⁻¹ : ℂˣ) : ℂ) = (Circle.exp t : ℂ) :=
    fun t ↦ by rw [Circle.exp_neg, map_inv, inv_inv, Circle.toUnits_apply, Units.val_mk0]
  have hc' : ∀ t : ℝ, ((Circle.toUnits (Circle.exp (-t)) : ℂˣ) : ℂ) = (Circle.exp (-t) : ℂ) :=
    fun t ↦ by rw [Circle.toUnits_apply, Units.val_mk0]
  have key := map_pairMap_stepInteraction_gauge (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard cube
    (((L ^ k : ℕ) : ℝ)⁻¹ ^ 3 / 48)
    (chamberPairQuotient L k sc q α (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
    (chamberPairQuotient L k sc q α (X + C + chamberSeamField (L ^ k * (L * N)) αχ -
      fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
    (chamberPairQuotient L k sc q α (-(X + C + chamberSeamField (L ^ k * (L * N)) αχ)))
    (chamberPairQuotient L k sc q α (-(X + C + chamberSeamField (L ^ k * (L * N)) αχ -
      fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))))
    (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
    (linkPhaseC q (X + C + chamberSeamField (L ^ k * (L * N)) αχ -
      fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
    (chamberSitePhase L k q (X + C + chamberSeamField (L ^ k * (L * N)) αχ))
    (fun x ↦ Circle.toUnits (Circle.exp (-(q * ω x))))
    (fun z ↦ (chamberUnitGaugePhase L k N q ω z)⁻¹)
    (fun y : HolderPair (L ^ k * (L * N)) sc ↦ Circle.toUnits (Circle.exp (-(q * ω y.1.1.1)))) hη
    (bondPhaseC_linkPhaseC_sub_gradient q _ ω)
    (by rw [chamberPairQuotient_sub_gradient]; simp only [hc, hc'])
    (by rw [chamberPairQuotient_neg_sub_gradient]; simp only [hc, hc'])
    m Pol (fun Y ↦ 𝓔 Y (X, C)) (fun Y ↦ 𝓔 Y (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ), C))
    _ (by
      rw [gaugeSubst_barSign_eq_pairMap_of_decidableEq]
      congr 2 <;> funext j <;> rcases j with a | a <;>
        simp only [Sum.elim_inl, Sum.elim_inr, legSite, hc, hc'] <;>
        simp only [Circle.exp_neg, Circle.coe_inv]) h𝓔
  simp only [inv_inv] at key
  unfold chamberStepInteraction
  rw [sub_add_eq_add_sub X _ C, sub_add_eq_add_sub (X + C) _ (chamberSeamField _ αχ),
    chamberSitePhase_sub_gradient L k N rfl q _ ω]
  exact key

/-- **Witness of the covariance premise by a non-scalar family**: the mass form of the ordinary
legs, `𝓔(Y; ·) = ⟨ψ̄, ψ⟩_Y`, is fixed by every real gauge `G_ω` of the activity legs (so
`map_pairMap_chamberStepInteraction_sub_gradient` applies to it at every `ω`). -/
theorem map_gaugeSubst_diagBilin_activityLeg {T sc : ℕ}
    [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] [NeZero T] {Cb : Type*} [DecidableEq Cb]
    (cube : ChamberSite T → Cb) (q ν : ℝ) (ω : (Fin 3 → ZMod T) → ℝ) (Y : Finset Cb) :
    ExteriorAlgebra.map (gaugeSubst q
        (fun g : ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) ω)
        (diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν 1 Y) =
      diagBilin cube (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1)) ν 1 Y := by
  rw [gaugeSubst_barSign_eq_pairMap_of_decidableEq]
  exact map_pairMap_diagonal_diagBilin cube Sum.inl Sum.inl _ _
    (fun x β β' ↦ by
      simp only [legSite, Sum.elim_inl]
      exact inv_mul_cancel₀ (Circle.coe_ne_zero _)) ν 1 Y

end ChamberStepGauge

end AbelianGauge
