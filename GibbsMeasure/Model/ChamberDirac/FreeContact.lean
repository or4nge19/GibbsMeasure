/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.FreeTorusSchatten
public import GibbsMeasure.Model.ChamberDirac.TerminalDisc
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.MomentumBlock

/-!
# The probe vertices and the cyclic contact traces of the free chamber response

[PR1] §3.2 (eq:response-connection-derivatives, eq:response-cyclic-contact). Along the probe link
field `τ e^{itB}` only the external bonds (type `n + 1`) carry the probe, with the bond charge
`q = ±iB` of `bondChargeC` (`+` forward, `-` backward along the photon link).

* `chamberDiracIterDerivC`, `iterate_deriv_chamberDiracC_mul_exp`: the `j`-th derivative of
  `u ↦ 𝒟[z e^{uc}]` at `t` is `-∑ᵢ` hopping by `(bondPhaseC z · e^{tq} · qʲ) w`, `j ≥ 1`.
* `probeVertex_eq` ([PR1] eq:response-connection-derivatives): the probe vertices of
  `FreeResponse` are, for `j ≥ 1`, `Dⱼ = diag(qʲ) K`, with `K` the external hop of the
  background field (`externalHop`).
* On the torus `(ℤ/N)^(n+1)` with a constant link field `e^{iφ}`, read on the sites with fibre
  `(g, α)`: the external hop is torus invariant (`isTorusInvariant_externalHop_constantLink`), with
  Bloch symbols of norm at most `κ = ∑_g ‖w(g, n + 1)‖` (`l2_opNorm_blochSymbol_externalHop_le`);
  the free propagator `G = 𝒟⁻¹` has Bloch symbols the inverses of the one-site chamber operators at
  `φ + 2πP/N` (`l2_opNorm_blochSymbol_inv_chamberDirac_eq`). Hence the momentum blocks of
  `Yⱼ = G Dⱼ` are dominated by `r(p) κ fⱼ(p - p')`
  (`norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le`), `r(p) = ‖𝒟(φ + 2πp/N)⁻¹‖` and
  `fⱼ = chargeFourier`, the sum over the chamber labels of the normalized Fourier coefficients of
  `qʲ`.
* **The cyclic contact traces** ([PR1] eq:response-cyclic-contact):
  `norm_trace_inv_chamberDirac_mul_probeVertex_le`, `…_two_le` and `…_three_le` bound
  `|Tr Yⱼ|`, `|Tr Yₐ Y_b|` and `|Tr Yₐ Y_b Y_c|` by `|fibre| (∑_p r(p)^l) κ^l` times `fⱼ(0)`,
  `∑_k fₐ(k) f_b(-k)` and `‖fₐ‖₁ ‖f_b‖₁ ‖f_c‖_∞`
  (`Matrix.norm_trace_mul_mul_le_of_norm_momentumBlock_le`).

## References

* [PR1] *Positive probes and free response* (`QED3/Submanuscripts/Positive probes and free
  response (PR1)/PRM1.tex`), §3.2, eq:response-connection-derivatives,
  eq:response-cyclic-contact.
-/

@[expose] public section

noncomputable section

open Finset Matrix Complex

namespace AffineSignedPerm

/-! ### The iterated derivatives along an exponential curve of link fields -/

section IterDeriv

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The iterated derivatives of the chamber matrix along `z e^{uc}`**:
`-∑ᵢ` hopping by `(bondPhaseC z · e^{tq} · qʲ) w`, `q = bondChargeC c`; for `j ≥ 1` it is the
`j`-th derivative at `t` (`iterate_deriv_chamberDiracC_mul_exp`). -/
def chamberDiracIterDerivC (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (j : ℕ) (t : ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  -∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    (bondPhaseC p z x i * cexp (t * bondChargeC p c x i) * bondChargeC p c x i ^ j) •
      bondHopping γ w ρ x.2 i

theorem hasDerivAt_chamberDiracIterDerivC [Finite X] [Finite s]
    (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (j : ℕ) (t : ℂ) :
    HasDerivAt (chamberDiracIterDerivC p γ w ρ z c j)
      (chamberDiracIterDerivC p γ w ρ z c (j + 1) t) t := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite s
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  simp only [chamberDiracIterDerivC, Matrix.neg_apply, Matrix.sum_apply, hoppingMatrix_apply,
    Matrix.smul_apply, smul_eq_mul]
  refine HasDerivAt.neg (HasDerivAt.fun_sum fun i _ ↦ ?_)
  split_ifs
  · set q := bondChargeC p c a.1 i
    have h : HasDerivAt (fun u : ℂ ↦ cexp (u * q)) (cexp (t * q) * q) t :=
      ((hasDerivAt_id' t).mul_const q).cexp.congr_deriv (by ring)
    refine (((h.const_mul (bondPhaseC p z a.1 i)).mul_const (q ^ j)).mul_const _).congr_deriv ?_
    ring
  · exact hasDerivAt_const t 0

/-- `𝒟[z e^{tc}] = M + chamberDiracIterDerivC z c 0 t`. -/
theorem chamberDiracC_mul_exp_eq (M : ℝ) (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (t : ℂ) :
    chamberDiracC p γ w ρ M (fun b ↦ z b * cexp (t * c b)) =
      (M : ℂ) • 1 + chamberDiracIterDerivC p γ w ρ z c 0 t := by
  simp only [chamberDiracC, chamberDiracIterDerivC, bondPhaseC_mul_exp, pow_zero, mul_one,
    sub_eq_add_neg]

open scoped Matrix.Norms.Operator in
/-- **The `j`-th derivative of `u ↦ 𝒟[z e^{uc}]`**, `j ≥ 1`. -/
theorem iterate_deriv_chamberDiracC_mul_exp [Finite X] [Finite s] (M : ℝ)
    (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (j : ℕ) :
    deriv^[j + 1] (fun u ↦ chamberDiracC p γ w ρ M (fun b ↦ z b * cexp (u * c b))) =
      chamberDiracIterDerivC p γ w ρ z c (j + 1) := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite s
  induction j with
  | zero =>
    funext t
    have h : (fun u ↦ chamberDiracC p γ w ρ M (fun b ↦ z b * cexp (u * c b))) =
        fun u ↦ (M : ℂ) • 1 + chamberDiracIterDerivC p γ w ρ z c 0 u :=
      funext fun u ↦ chamberDiracC_mul_exp_eq p γ w ρ M z c u
    rw [Function.iterate_one, h]
    have hd := (hasDerivAt_const t ((M : ℂ) • (1 : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ))).add
        (hasDerivAt_chamberDiracIterDerivC p γ w ρ z c 0 t)
    rw [zero_add] at hd
    exact hd.deriv
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    funext t
    exact (hasDerivAt_chamberDiracIterDerivC p γ w ρ z c (j + 1) t).deriv

/-- **The external hop** of the chamber matrix in the `U(1)` link field `τ`:
`K = -` hopping along the bonds of type `n + 1` by `U(x, x') w(x, x')`. -/
def externalHop (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  -hoppingMatrix (chamberNeighbor p · (Fin.last (n + 1))) fun x ↦
    (bondPhase p τ x (Fin.last (n + 1)) : ℂ) • bondHopping γ w ρ x.2 (Fin.last (n + 1))

omit [DecidableEq X] in
theorem bondChargeC_of_ne (c : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1)) :
    bondChargeC p c x i = 0 := by
  simp [bondChargeC, hi]

/-- **The iterated derivatives at `0` factor through the external hop**: for `j ≥ 1`,
`chamberDiracIterDerivC τ c j 0 = diag(qʲ) K`, `q = bondChargeC c` on the external bonds. -/
theorem chamberDiracIterDerivC_zero_eq [Fintype X] [Fintype s]
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (c : CubicalCell X (Fin (n + 1)) 1 → ℂ) {j : ℕ}
    (hj : j ≠ 0) :
    chamberDiracIterDerivC p γ w ρ (fun b ↦ (τ b : ℂ)) c j 0 =
      diagonal (fun a ↦ bondChargeC p c a.1 (Fin.last (n + 1)) ^ j) *
        externalHop p γ w ρ τ := by
  ext a b
  rw [diagonal_mul, chamberDiracIterDerivC, externalHop, Matrix.neg_apply, Matrix.neg_apply,
    Matrix.sum_apply, Finset.sum_eq_single (Fin.last (n + 1))]
  · simp only [hoppingMatrix_apply, Matrix.smul_apply, smul_eq_mul, zero_mul, Complex.exp_zero,
      mul_one, bondPhaseC_coe]
    split_ifs <;> ring
  · intro i _ hi
    simp [hoppingMatrix_apply, bondChargeC_of_ne p c _ hi, zero_pow hj]
  · simp

end IterDeriv

section ProbeVertex

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
  (B : CubicalCell X (Fin (n + 1)) 1 → ℝ)

/-- **The probe vertices** ([PR1] eq:response-connection-derivatives): for `j ≥ 1`,
`Dⱼ = diag(qʲ) K`, with `q = ±iB` the charge of the external bonds (`bondChargeC` of `iB`) and `K`
the external hop of the background `τ`. -/
theorem probeVertex_eq {j : ℕ} (hj : j ≠ 0) :
    probeVertex p γ w ρ M τ B j =
      diagonal (fun a ↦ bondChargeC p (fun b ↦ (B b : ℂ) * I) a.1 (Fin.last (n + 1)) ^ j) *
        externalHop p γ w ρ τ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have h : (fun t ↦ chamberDiracC p γ w ρ M (probeLink τ B t)) =
      fun u ↦ chamberDiracC p γ w ρ M
        (fun b ↦ (τ b : ℂ) * cexp (u * ((B b : ℂ) * I))) := by
    funext u
    congr 1
    funext b
    simp only [probeLink, mul_assoc]
  rw [probeVertex, h, ← chamberDiracIterDerivC_zero_eq p γ w ρ τ _ hj]
  exact congrFun (iterate_deriv_chamberDiracC_mul_exp p γ w ρ M _ _ j) 0

end ProbeVertex

/-! ### The torus: Bloch symbols and momentum blocks -/

section Torus

variable {n N : ℕ} [NeZero N] {s : Type*} [Fintype s] [DecidableEq s]
  (pM : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype s] [NeZero N] in
/-- The external hop of a constant link field is translation invariant on the photon sites. -/
theorem isTorusInvariant_externalHop_constantLink (φ : Fin (n + 1) → ℝ) :
    ((externalHop pM γ w ρ (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm).IsTorusInvariant := by
  intro x y z ⟨g, i⟩ ⟨h, j⟩
  simp only [submatrix_apply, Equiv.prodAssoc_symm_apply, externalHop, Matrix.neg_apply,
    hoppingMatrix_apply, chamberNeighbor_eq, bondPhase_constantLink, Prod.mk.injEq]
  simp only [add_right_comm x z, add_left_inj]

/-- **The normalized Fourier coefficients of the external bond charges**:
`fⱼ(k) = ∑_g |N^{-(n+1)} ∑_x \bar e_k(x) q(x, g)ʲ|`, `q = bondChargeC` of `iB` on the bond of type
`n + 1` at `(x, g)` (`±iB` of the photon link under it). -/
def chargeFourier (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) (j : ℕ)
    (k : Fin (n + 1) → ZMod N) : ℝ :=
  ∑ g : SignedPerm (Fin (n + 1)), ‖((N : ℂ) ^ (n + 1))⁻¹ * ∑ x, star (ZMod.torusChar N k x) *
    bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last (n + 1)) ^ j‖

theorem chargeFourier_nonneg (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
    (j : ℕ) (k : Fin (n + 1) → ZMod N) : 0 ≤ chargeFourier pM B j k :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

open scoped Matrix.Norms.L2Operator

/-- The bound `κ = ∑_g ‖w(g, n + 1)‖` of the external hopping blocks. -/
def externalHopBound : ℝ :=
  ∑ r : SignedPerm (Fin (n + 1)), ‖bondHopping γ w ρ r (Fin.last (n + 1))‖

omit [Fintype s] in
theorem externalHopBound_nonneg [Fintype s] : 0 ≤ externalHopBound (n := n) γ w ρ :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

omit [NeZero N] in
/-- `‖K‖ ≤ κ`: the external hop moves each site along a bijection, with blocks of norm at most
`κ`. -/
theorem l2_opNorm_externalHop_le {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    ‖externalHop p γ w ρ τ‖ ≤ externalHopBound γ w ρ := by
  rw [externalHop, norm_neg]
  refine l2_opNorm_hoppingMatrix_le (chamberNeighbor_involutive p _).bijective _
    (externalHopBound_nonneg γ w ρ) fun x ↦ ?_
  rw [norm_smul, Circle.norm_coe, one_mul]
  exact single_le_sum (f := fun r ↦ ‖bondHopping γ w ρ r (Fin.last (n + 1))‖)
    (fun _ _ ↦ norm_nonneg _) (mem_univ x.2)

/-- The Bloch symbols of the external hop of a constant link field have norm at most `κ`. -/
theorem l2_opNorm_blochSymbol_externalHop_le (φ : Fin (n + 1) → ℝ)
    (P : Fin (n + 1) → ZMod N) :
    ‖((externalHop pM γ w ρ (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm).blochSymbol P‖ ≤ externalHopBound γ w ρ :=
  ((isTorusInvariant_externalHop_constantLink pM γ w ρ φ).l2_opNorm_blochSymbol_le P).trans
    ((l2_opNorm_submatrix_equiv _ _ _).trans_le (l2_opNorm_externalHop_le γ w ρ pM _))

/-- **The Bloch symbols of the free propagator** have the norms of the inverses of the one-site
chamber operators at `φ + 2πP/N`. -/
theorem l2_opNorm_blochSymbol_inv_chamberDirac_eq
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (mass : ℝ) (φ : Fin (n + 1) → ℝ)
    (hdet : IsUnit (chamberDirac pM γ w ρ mass (constantLink φ)).det)
    (P : Fin (n + 1) → ZMod N) :
    ‖((chamberDirac pM γ w ρ mass (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
      (Equiv.prodAssoc _ _ _).symm)⁻¹.blochSymbol P‖ =
        ‖(chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ mass
          (constantLink (blochMomentum φ P)))⁻¹‖ := by
  have hT := isTorusInvariant_chamberDirac_constantLink pM γ w ρ mass φ
  have hdetT : IsUnit ((chamberDirac pM γ w ρ mass (constantLink φ)).submatrix
      (Equiv.prodAssoc _ _ _).symm (Equiv.prodAssoc _ _ _).symm).det := by
    rwa [det_submatrix_equiv_self]
  rw [hT.blochSymbol_inv hdetT, blochSymbol_chamberDirac_constantLink pM hp, inv_submatrix_equiv,
    l2_opNorm_submatrix_equiv]

/-- The norm `r(P) = ‖𝒟(φ + 2πP/N)⁻¹‖` of the inverse one-site chamber operator at the Bloch
momentum `φ + 2πP/N`. -/
def inverseSymbolNorm (mass : ℝ) (φ : Fin (n + 1) → ℝ) (P : Fin (n + 1) → ZMod N) : ℝ :=
  ‖(chamberDirac (0 : (Fin (n + 1) → ℤ) →+ Unit) γ w ρ mass
    (constantLink (blochMomentum φ P)))⁻¹‖

/-- **The vertex in the momentum basis** ([PR1] §3.2, `‖Dⱼ(p, p')‖ ≤ 6ηʲFⱼ(p - p')`): the
momentum blocks of `Yⱼ = G Dⱼ`, read on the sites with fibre `(g, α)`, are dominated by
`r(p) κ fⱼ(p - p')`. -/
theorem norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (mass : ℝ) (φ : Fin (n + 1) → ℝ)
    (hdet : IsUnit (chamberDirac pM γ w ρ mass (constantLink φ)).det)
    (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) {j : ℕ} (hj : j ≠ 0)
    (P Q : Fin (n + 1) → ZMod N) :
    ‖(((chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
        probeVertex pM γ w ρ mass (constantLink φ) B j).submatrix (Equiv.prodAssoc _ _ _).symm
          (Equiv.prodAssoc _ _ _).symm).momentumBlock P Q‖ ≤
      inverseSymbolNorm γ w ρ mass φ P *
        (externalHopBound γ w ρ * chargeFourier pM B j (P - Q)) := by
  have hT := isTorusInvariant_chamberDirac_constantLink pM γ w ρ mass φ
  have hK := isTorusInvariant_externalHop_constantLink pM γ w ρ φ
  have hY : ((chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
      probeVertex pM γ w ρ mass (constantLink φ) B j).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm =
      ((chamberDirac pM γ w ρ mass (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm)⁻¹ *
      diagonal (fun a : (Fin (n + 1) → ZMod N) × (SignedPerm (Fin (n + 1)) × s) ↦
        bondChargeC pM (fun b ↦ (B b : ℂ) * I) (a.1, a.2.1) (Fin.last (n + 1)) ^ j) *
      (externalHop pM γ w ρ (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
        (Equiv.prodAssoc _ _ _).symm := by
    rw [probeVertex_eq _ _ _ _ _ _ _ hj, ← Matrix.mul_assoc,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _,
      ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _, inv_submatrix_equiv,
      submatrix_diagonal_equiv]
    simp only [Function.comp_def, Equiv.prodAssoc_symm_apply]
  rw [hY]
  have hF : ∀ i : SignedPerm (Fin (n + 1)) × s, ‖((N : ℂ) ^ Fintype.card (Fin (n + 1)))⁻¹ *
      ZMod.blochCoeff (fun a : (Fin (n + 1) → ZMod N) × (SignedPerm (Fin (n + 1)) × s) ↦
        bondChargeC pM (fun b ↦ (B b : ℂ) * I) (a.1, a.2.1) (Fin.last (n + 1)) ^ j) (P - Q) i‖ ≤
      chargeFourier pM B j (P - Q) := fun i ↦ by
    rw [ZMod.blochCoeff_apply, Fintype.card_fin, chargeFourier]
    dsimp only
    exact single_le_sum (f := fun g : SignedPerm (Fin (n + 1)) ↦ ‖((N : ℂ) ^ (n + 1))⁻¹ *
      ∑ x, star (ZMod.torusChar N (P - Q) x) *
        bondChargeC pM (fun b ↦ (B b : ℂ) * I) (x, g) (Fin.last (n + 1)) ^ j‖)
      (fun _ _ ↦ norm_nonneg _) (mem_univ i.1)
  refine (norm_momentumBlock_mul_diagonal_mul_le hT.inv hK _ P Q
    (chargeFourier_nonneg pM B j (P - Q)) hF).trans ?_
  · rw [l2_opNorm_blochSymbol_inv_chamberDirac_eq pM γ w ρ hp mass φ hdet P]
    have hKQ := l2_opNorm_blochSymbol_externalHop_le pM γ w ρ φ Q
    have hr : 0 ≤ inverseSymbolNorm γ w ρ mass φ P := norm_nonneg _
    have hf := chargeFourier_nonneg pM B j (P - Q)
    calc inverseSymbolNorm γ w ρ mass φ P * chargeFourier pM B j (P - Q) *
          ‖((externalHop pM γ w ρ (constantLink φ)).submatrix (Equiv.prodAssoc _ _ _).symm
            (Equiv.prodAssoc _ _ _).symm).blochSymbol Q‖
        ≤ inverseSymbolNorm γ w ρ mass φ P * chargeFourier pM B j (P - Q) *
            externalHopBound γ w ρ :=
          mul_le_mul_of_nonneg_left hKQ (mul_nonneg hr hf)
      _ = _ := by ring

/-! ### The cyclic contact traces -/

/-- **The one-vertex contact trace** ([PR1] eq:response-cyclic-contact, `l = 1`):
`|Tr G Dⱼ| ≤ |fibre| (∑_P r(P)) κ fⱼ(0)`. -/
theorem norm_trace_inv_chamberDirac_mul_probeVertex_le
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (mass : ℝ) (φ : Fin (n + 1) → ℝ)
    (hdet : IsUnit (chamberDirac pM γ w ρ mass (constantLink φ)).det)
    (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) {j : ℕ} (hj : j ≠ 0) :
    ‖((chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
        probeVertex pM γ w ρ mass (constantLink φ) B j).trace‖ ≤
      Fintype.card (SignedPerm (Fin (n + 1)) × s) *
        ((∑ P : Fin (n + 1) → ZMod N, inverseSymbolNorm γ w ρ mass φ P) *
          (externalHopBound γ w ρ * chargeFourier pM B j 0)) := by
  rw [← trace_submatrix_equiv_self _ (Equiv.prodAssoc _ _ _).symm]
  refine norm_trace_le_of_norm_momentumBlock_le fun P : Fin (n + 1) → ZMod N ↦ ?_
  have h := norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B hj P P
  rwa [sub_self] at h

/-- **The two-vertex contact traces** ([PR1] eq:response-cyclic-contact, `l = 2`):
`|Tr G Dₐ G D_b| ≤ |fibre| (∑_P r(P)²) ∑_k κ fₐ(k) κ f_b(-k)`. -/
theorem norm_trace_inv_chamberDirac_mul_probeVertex_two_le
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (mass : ℝ) (φ : Fin (n + 1) → ℝ)
    (hdet : IsUnit (chamberDirac pM γ w ρ mass (constantLink φ)).det)
    (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) {a b : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) :
    ‖((chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
        probeVertex pM γ w ρ mass (constantLink φ) B a *
          (chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
            probeVertex pM γ w ρ mass (constantLink φ) B b).trace‖ ≤
      Fintype.card (SignedPerm (Fin (n + 1)) × s) *
        ((∑ P : Fin (n + 1) → ZMod N, inverseSymbolNorm γ w ρ mass φ P ^ 2) *
          ∑ k, externalHopBound γ w ρ * chargeFourier pM B a k *
            (externalHopBound γ w ρ * chargeFourier pM B b (-k))) := by
  have hκ := externalHopBound_nonneg (n := n) γ w ρ
  rw [Matrix.mul_assoc ((chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ * _),
    ← trace_submatrix_equiv_self _ (Equiv.prodAssoc _ _ _).symm,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _]
  exact norm_trace_mul_le_sum_of_norm_momentumBlock_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ mul_nonneg hκ (chargeFourier_nonneg pM B a k))
    (fun k ↦ mul_nonneg hκ (chargeFourier_nonneg pM B b k))
    (norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B ha)
    (norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B hb)

/-- **The three-vertex contact trace** ([PR1] eq:response-cyclic-contact, `l = 3`): if
`f_c ≤ S`, then `|Tr G Dₐ G D_b G D_c| ≤ |fibre| (∑_P r(P)³) (∑_k κ fₐ(k)) (∑_k κ f_b(k)) κ S`. -/
theorem norm_trace_inv_chamberDirac_mul_probeVertex_three_le
    (hp : ∀ ν, pM (Pi.single ν 1) = Pi.single ν 1) (mass : ℝ) (φ : Fin (n + 1) → ℝ)
    (hdet : IsUnit (chamberDirac pM γ w ρ mass (constantLink φ)).det)
    (B : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) {a b c : ℕ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) {S : ℝ} (hS : ∀ k, chargeFourier pM B c k ≤ S) :
    ‖((chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
        probeVertex pM γ w ρ mass (constantLink φ) B a *
          (chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
            probeVertex pM γ w ρ mass (constantLink φ) B b *
              (chamberDirac pM γ w ρ mass (constantLink φ))⁻¹ *
                probeVertex pM γ w ρ mass (constantLink φ) B c).trace‖ ≤
      Fintype.card (SignedPerm (Fin (n + 1)) × s) *
        ((∑ P : Fin (n + 1) → ZMod N, inverseSymbolNorm γ w ρ mass φ P ^ 3) *
          (∑ k, externalHopBound γ w ρ * chargeFourier pM B a k) *
            (∑ k, externalHopBound γ w ρ * chargeFourier pM B b k) *
              (externalHopBound γ w ρ * S)) := by
  have hκ := externalHopBound_nonneg (n := n) γ w ρ
  have hassoc : ∀ G Da Db Dc : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ,
      G * Da * G * Db * G * Dc = G * Da * (G * Db) * (G * Dc) := fun _ _ _ _ ↦ by
    simp only [Matrix.mul_assoc]
  rw [hassoc, ← trace_submatrix_equiv_self _ (Equiv.prodAssoc _ _ _).symm,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _,
    ← submatrix_mul_equiv _ _ _ (Equiv.prodAssoc _ _ _).symm _]
  exact norm_trace_mul_mul_le_of_norm_momentumBlock_le (fun _ ↦ norm_nonneg _)
    (fun k ↦ mul_nonneg hκ (chargeFourier_nonneg pM B a k))
    (fun k ↦ mul_nonneg hκ (chargeFourier_nonneg pM B b k))
    (fun k ↦ mul_nonneg hκ (chargeFourier_nonneg pM B c k))
    (fun k ↦ mul_le_mul_of_nonneg_left (hS k) hκ)
    (norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B ha)
    (norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B hb)
    (norm_momentumBlock_inv_chamberDirac_mul_probeVertex_le pM γ w ρ hp mass φ hdet B hc)

end Torus

end AffineSignedPerm
