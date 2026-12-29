/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase

/-!
# The operators of the step across the mesh conventions and across the two levels

Ingredients of the proof of eq:rgnl-exact-step and eq:rgnl-integrated-step (QED3.tex 31a47c5
l.12744–12848) at the chamber data, for a positive level `k`. No statement here is one of the
two identities; each is true on its own.

**The mesh convention** (lemma plan L1–L3, lanes/c9det/r5/conventions.md). The step's densities
use the printed operators at mesh `η_k = L^{-k}`: `F_∞ = η_k⁻¹ ∑ Δ_i + μ_k + b_k 𝒬♯𝒬`,
`H_k = b_k F_∞⁻¹ 𝒬♯`, `D_k = b_k - b_k² 𝒬 F_∞⁻¹ 𝒬♯` (l.7663–7668); lane C9's chain uses the
unit-mesh operators with penalty `η_k b_k` and mass `η_k μ_k`.
* `meanFieldC_eq_meanFieldC_one`, `barMeanFieldC_eq_barMeanFieldC_one` (L1):
  `H(η, b, μ) = H(1, η b, η μ)`, and the same for the barred field map;
* `blockedOperatorC_eq_inv_smul`, `coarseOperatorC_eq_inv_smul` (L2): `F_∞(η, b, μ)` and
  `D(η, b, μ)` are `η⁻¹` times the unit-mesh ones;
* `meanFieldC_levelMesh`, `coarseOperatorC_levelMesh` (L3): at `η_k = 1/L^k` and `μ_k = L^k m`
  these are C9's `H(1)` and `L^k D'` at the penalty `a b_k`, `a = 1/L^k`, and the unit-mesh mass
  `m`; `smul_eq_sub_coarseOperatorC_one_iff`: C9's unit-mesh `a ∑ M = a b - D'` is the printed
  `∑_X M_k(X, B) = b_k - D_k(B)` (l.12751).

**The two tori** (the phase identification of the right-hand side). The output of the step lives
on the torus `(ℤ/L L^k N)³` of `Extraction.connectionScale`; the composite of the level-`k`
operators with the one-step average lives on `(ℤ/L^k (L N))³`; `siteCast` relates them.
* `chamberSitePhase_linkCongr`, `coarseOperatorC_linkCongr`, `coarseOperatorC_mul_linkCongr`:
  phases and coarse operators of a relabelled connection, at a rescaled charge;
* `chamberSitePhase_mul`, `linkPhaseC_mul`: `e^{i (c q) τ B} = e^{i q τ (c B)}`;
* `chamberSeamField_smul`, `chamberSeamField_linkCongr`, `chamberPhotonField_linkCongr`;
* at the step data (`smul_stepConnection_eq`, `smul_chamberSeamField_step`,
  `chamberSitePhase_step`, `coarseOperatorC_step`, `coarseOperatorC_step_seam`): the output
  connection `H_{k+1}^ph A' + 𝒞' + A_{χ'}` at `q' = L^{1/2} q`, `α_χ' = L^{-1/2} α_χ` has the
  phases and the coarse operators of the composite `L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ` at `q`
  (l.10444–10454; `q' α_χ' = q α_χ`, l.12767–12768).

**The composite average** (l.10363–10370, l.10280–10282):
`torusBlockIndex_torusBlockIndex_siteCast`, `card_filter_chamberSite_torusBlockIndex`
(`48 L^{3k}` chamber sites per block), `blockAverageUnits_chamberBlockPhase_mul`
(`Q(χ_B) 𝒬_k(ψ_k) = 𝒬_{k+1}(ψ_{k+1})`), `blockLiftUnits_mul_chamberBlockPhase`.

**The operators of two levels** (eq:rg-step-coarse-scaling, l.10467–10472):
`terminalCoarseMaps_coarseOperatorC_chamber` (`D⁰_{k+1} = L⁻¹ D_{k+1}`),
`meanFieldC_mul_terminalFieldMaps_chamber` (`H_k (b_L Γ_k 𝒜♯) = H_{k+1}`), and at the step data
`terminalCoarseMaps_coarseOperatorC_step` (the operator of the output density); the invertibility
domain is witnessed by `isUnit_det_chamberTwoLevel_witness` (scalar operators,
`ChamberDirac.terminalCoarseMaps_smul_one`).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm

namespace AffineSignedPerm

/-! ### The mesh convention -/

section Mesh

/-- The chamber operator at mesh `η` times `η` is the unit-mesh operator with mass `η μ`:
`η (η⁻¹ S + μ) = 1⁻¹ S + η μ`. -/
theorem ofReal_smul_inv_smul_add_smul_one {ι : Type*} [DecidableEq ι] {η : ℝ} (hη : η ≠ 0)
    (μ : ℝ) (S : Matrix ι ι ℂ) :
    (η : ℂ) • ((η : ℂ)⁻¹ • S + (μ : ℂ) • 1) = ((1 : ℝ) : ℂ)⁻¹ • S + ((η * μ : ℝ) : ℂ) • 1 := by
  simp only [smul_add, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hη), one_smul,
    Complex.ofReal_one, inv_one, Complex.ofReal_mul]

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (b μ : ℝ) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (ψ : X → ℂˣ) {η : ℝ}

/-- **(L1) The mean field at mesh `η` is a unit-mesh mean field** (QED3.tex 31a47c5
eq:coarse-dirac-definition l.7663–7668, `H_k = b_k S_k 𝒬_k♯` with `S_k⁻¹ = η_k⁻¹ ∑ Δ_i + μ_k +
b_k 𝒬_k♯𝒬_k`): `H(η, b, μ) = H(1, η b, η μ)` for `η ≠ 0`. -/
theorem meanFieldC_eq_meanFieldC_one (hη : η ≠ 0) :
    meanFieldC p γ w ρ β η b μ z ψ = meanFieldC p γ w ρ β 1 (η * b) (η * μ) z ψ := by
  unfold meanFieldC
  rw [← ofReal_smul_inv_smul_add_smul_one hη, ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ hη]

/-- **(L1) The barred field map at mesh `η`** is the unit-mesh one with penalty `η b` and mass
`η μ`. -/
theorem barMeanFieldC_eq_barMeanFieldC_one (hη : η ≠ 0) :
    barMeanFieldC p γ w ρ β η b μ z ψ = barMeanFieldC p γ w ρ β 1 (η * b) (η * μ) z ψ := by
  unfold barMeanFieldC
  rw [← ofReal_smul_inv_smul_add_smul_one hη, transpose_smul,
    ChamberDirac.terminalFieldMaps_smul _ _ _ _ _ hη]

/-- **(L2) The blocked operator at mesh `η`** is `η⁻¹` times the unit-mesh one:
`F_∞(η, b, μ) = η⁻¹ F_∞(1, η b, η μ)`. -/
theorem blockedOperatorC_eq_inv_smul (hη : η ≠ 0) :
    blockedOperatorC p γ w ρ β η b μ z ψ =
      (η : ℂ)⁻¹ • blockedOperatorC p γ w ρ β 1 (η * b) (η * μ) z ψ := by
  unfold blockedOperatorC
  rw [← ofReal_smul_inv_smul_add_smul_one hη, ChamberDirac.terminalFineMaps_smul, smul_smul,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hη), one_smul]

/-- **(L2) The coarse operator at mesh `η`** is `η⁻¹` times the unit-mesh one (QED3.tex 31a47c5
l.7667, `D_k = b_k - b_k² 𝒬_k S_k 𝒬_k♯`): `D(η, b, μ) = η⁻¹ D(1, η b, η μ)`. -/
theorem coarseOperatorC_eq_inv_smul (hη : η ≠ 0) :
    coarseOperatorC p γ w ρ β η b μ z ψ =
      (η : ℂ)⁻¹ • coarseOperatorC p γ w ρ β 1 (η * b) (η * μ) z ψ := by
  unfold coarseOperatorC
  rw [← ofReal_smul_inv_smul_add_smul_one hη, ChamberDirac.terminalCoarseMaps_smul _ _ _ _ _ hη,
    smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 hη), one_smul]

/-- **(L3) The level-`k` mean field is C9's unit-mesh one**: at the printed mesh
`η_k = L^{-k}`, penalty `b_k` and mass `μ_k = L^k m` (QED3.tex 31a47c5 l.10242, l.10553), the
mean field is the unit-mesh field at the penalty `a b_k`, `a = 1/L^k`, and the mass `m`, the
right side of C9's `weakenedMeanField_one_eq_meanFieldC`. -/
theorem meanFieldC_levelMesh (L k : ℕ) [NeZero L] (bk m : ℝ) :
    meanFieldC p γ w ρ β ((L ^ k : ℕ) : ℝ)⁻¹ bk ((L ^ k : ℕ) * m) z ψ =
      meanFieldC p γ w ρ β 1 (1 / ((L ^ k : ℕ) : ℝ) * bk) m z ψ := by
  have hL : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  rw [meanFieldC_eq_meanFieldC_one p γ w ρ β bk _ z ψ (inv_ne_zero hL), one_div,
    inv_mul_cancel_left₀ hL]

/-- **(L3) The level-`k` coarse operator is `L^k` times C9's unit-mesh one**: at `η_k = L^{-k}`,
`b_k`, `μ_k = L^k m`, `D_k = L^k D(1, a b_k, m)`, `a = 1/L^k` (the operator of C9's
`smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC`). -/
theorem coarseOperatorC_levelMesh (L k : ℕ) [NeZero L] (bk m : ℝ) :
    coarseOperatorC p γ w ρ β ((L ^ k : ℕ) : ℝ)⁻¹ bk ((L ^ k : ℕ) * m) z ψ =
      ((L ^ k : ℕ) : ℂ) • coarseOperatorC p γ w ρ β 1 (1 / ((L ^ k : ℕ) : ℝ) * bk) m z ψ := by
  have hL : ((L ^ k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))
  rw [coarseOperatorC_eq_inv_smul p γ w ρ β bk _ z ψ (inv_ne_zero hL), one_div,
    inv_mul_cancel_left₀ hL, Complex.ofReal_inv, inv_inv, Complex.ofReal_natCast]

/-- **The printed `∑_X M_k(X, B) = b_k - D_k(B)` and the unit-mesh one are the same identity**
(QED3.tex 31a47c5 l.12751, eq:coarse-dirac-definition l.7668, `M_k = b_k - D_k`): for `a ≠ 0` and
any matrix `S`, `a S = a b - D(1, a b, m)` (the form of C9's
`smul_sum_weakenedDiracPrimitive_eq_sub_coarseOperatorC`, `S = ∑_X M(X)`, weakening `a = η_k`)
holds iff `S = b - D(a, b, a⁻¹ m)` (the printed mesh `η_k = a` and mass `μ_k = a⁻¹ m`). The
premise of C9's lemma is the value at `t = 1` of `exists_weakenedFamiliesC_spec`. -/
theorem smul_eq_sub_coarseOperatorC_one_iff {a : ℝ} (ha : a ≠ 0) (m : ℝ)
    (S : Matrix (B × s) (B × s) ℂ) :
    (a : ℂ) • S = ((a * b : ℝ) : ℂ) • 1 - coarseOperatorC p γ w ρ β 1 (a * b) m z ψ ↔
      S = (b : ℂ) • 1 - coarseOperatorC p γ w ρ β a b (a⁻¹ * m) z ψ := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha
  rw [coarseOperatorC_eq_inv_smul p γ w ρ β b _ z ψ ha, mul_inv_cancel_left₀ ha]
  refine Iff.trans ?_ (smul_right_inj ha')
  rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ ha', one_smul, Complex.ofReal_mul]

end Mesh

end AffineSignedPerm

namespace ChamberDirac

/-! ### Scalar operators with a projection penalty (witnesses of the invertibility domain) -/

section Scalar

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Q : Matrix κ ι ℂ} {Q' : Matrix ι κ ℂ} {c b : ℝ}

/-- **A scalar fine operator with a projection penalty is invertible**: for `Q Q' = 1`, `c > 0`
and `b ≥ 0`, `c + b Q'Q` has the right inverse `c⁻¹ (1 - Q'Q) + (c + b)⁻¹ Q'Q`. -/
theorem terminalFineMaps_smul_one_mul (hQ : Q * Q' = 1) (hc : 0 < c) (hb : 0 ≤ b) :
    terminalFineMaps ((c : ℂ) • 1) Q Q' b *
        ((c : ℂ)⁻¹ • (1 - Q' * Q) + ((c + b : ℝ) : ℂ)⁻¹ • (Q' * Q)) = 1 := by
  have hP : Q' * Q * (Q' * Q) = Q' * Q := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQ, Matrix.one_mul]
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hd' : ((c + b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
  have hA : terminalFineMaps ((c : ℂ) • 1) Q Q' b * (1 - Q' * Q) = (c : ℂ) • (1 - Q' * Q) := by
    rw [terminalFineMaps, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hP, sub_self, smul_zero, add_zero]
  have hB : terminalFineMaps ((c : ℂ) • 1) Q Q' b * (Q' * Q) = ((c + b : ℝ) : ℂ) • (Q' * Q) := by
    rw [terminalFineMaps, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, hP,
      ← add_smul, Complex.ofReal_add]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hA, hB, smul_smul, smul_smul,
    inv_mul_cancel₀ hc', inv_mul_cancel₀ hd', one_smul, one_smul, sub_add_cancel]

/-- **A scalar fine operator with a projection penalty is invertible** (determinant form). -/
theorem isUnit_det_terminalFineMaps_smul_one (hQ : Q * Q' = 1) (hc : 0 < c) (hb : 0 ≤ b) :
    IsUnit (terminalFineMaps ((c : ℂ) • 1) Q Q' b).det :=
  Matrix.isUnit_det_of_right_inverse (terminalFineMaps_smul_one_mul hQ hc hb)

/-- **The coarse operator of a scalar fine operator is scalar**: for `Q Q' = 1`, `c > 0`, `b ≥ 0`,
`b - b² Q (c + b Q'Q)⁻¹ Q' = b c / (c + b)`. -/
theorem terminalCoarseMaps_smul_one (hQ : Q * Q' = 1) (hc : 0 < c) (hb : 0 ≤ b) :
    terminalCoarseMaps ((c : ℂ) • 1) Q Q' b = ((b * c / (c + b) : ℝ) : ℂ) • 1 := by
  have hQPQ : Q * (Q' * Q) * Q' = 1 := by rw [← Matrix.mul_assoc, hQ, Matrix.one_mul, hQ]
  have hQ1Q : Q * (1 : Matrix ι ι ℂ) * Q' = 1 := by rw [Matrix.mul_one, hQ]
  have hd : (c : ℂ) + (b : ℂ) ≠ 0 := by exact_mod_cast (show c + b ≠ 0 by linarith)
  rw [terminalCoarseMaps_eq, Matrix.inv_eq_right_inv (terminalFineMaps_smul_one_mul hQ hc hb)]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
    Matrix.sub_mul, hQPQ, hQ1Q, sub_self, smul_zero, zero_add, smul_smul, ← sub_smul]
  congr 1
  push_cast
  field_simp
  ring

end Scalar

end ChamberDirac

namespace AbelianGauge

/-! ### Relabelling the fine torus -/

section Relabel

variable {ι : Type*} {T T' T'' : ℕ}

/-- Reading the links of `(ℤ/T)^ι` on `(ℤ/T)^ι` is the identity. -/
theorem linkCongr_siteCast_rfl (l : LatticeLink (ι → ZMod T) ι) :
    LatticeLink.congr (siteCast (rfl : T = T)) (Equiv.refl ι) l = l := by
  obtain ⟨x, μ⟩ := l
  simp only [LatticeLink.congr_apply, siteCast_rfl, Equiv.refl_apply]

/-- Two relabellings of the torus side compose. -/
theorem siteCast_siteCast (e : T' = T) (h : T = T'') (x : ι → ZMod T') :
    siteCast h (siteCast e x) = siteCast (e.trans h) x := by
  subst e
  subst h
  rw [siteCast_rfl, siteCast_rfl]

end Relabel

section Phase

variable {T T' : ℕ}

/-- **The phases of a relabelled connection**: for `T' = T`, the nested phases of `B` read on
`(ℤ/T')³` are those of `B` at the relabelled site. -/
theorem chamberSitePhase_linkCongr (L j : ℕ) (e : T' = T) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : Fin 3 → ZMod T') :
    chamberSitePhase L j q (fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) x =
      chamberSitePhase L j q B (siteCast e x) := by
  subst e
  have hB : (fun l ↦ B (LatticeLink.congr (siteCast (rfl : T' = T')) (Equiv.refl (Fin 3)) l)) =
      B := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  rw [hB, siteCast_rfl]

/-- **A real factor of the connection is a factor of the charge** (the phases `e^{i e_k η_k τ}`,
QED3.tex 31a47c5 l.7640–7643, depend on `e_k` and the connection through their product):
`e^{i (c q) τ B} = e^{i q τ (c B)}`. -/
theorem chamberSitePhase_mul (L j : ℕ) (c q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberSitePhase L j (c * q) B = chamberSitePhase L j q ((c : ℂ) • B) := by
  funext x
  ext
  have h : (fun b ↦ ((c : ℂ) • B) (LatticeLink.equivCubicalCell.symm b)) =
      (c : ℂ) • fun b ↦ B (LatticeLink.equivCubicalCell.symm b) := rfl
  simp only [chamberSitePhase, coe_expPhaseC]
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- **A real factor of the connection is a factor of the charge** for the link field:
`e^{i (c q) B} = e^{i q (c B)}`. -/
theorem linkPhaseC_mul (c q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    linkPhaseC q ((c : ℂ) • B) = linkPhaseC (c * q) B := by
  funext b
  simp only [linkPhaseC, Pi.smul_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

/-- **The seam is linear in the character**: `A_{c α_χ} = c A_{α_χ}`. -/
theorem chamberSeamField_smul (T : ℕ) (c : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    chamberSeamField T (c • αχ) = (c : ℂ) • chamberSeamField T αχ := by
  funext l
  simp only [chamberSeamField, map_smul, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]

/-- **The seam does not see the relabelling** of the torus side. -/
theorem chamberSeamField_linkCongr (e : T' = T) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (l : LatticeLink (Fin 3 → ZMod T') (Fin 3)) :
    chamberSeamField T αχ (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l) =
      chamberSeamField T' αχ l := by
  subst e
  rw [linkCongr_siteCast_rfl]

/-- **The photon field does not see the relabelling** of the torus side. -/
theorem chamberPhotonField_linkCongr (L : ℕ) [NeZero L] (j N : ℕ) [NeZero N] (e : T' = T)
    (h : T = L ^ j * N) (h' : T' = L ^ j * N) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (l : LatticeLink (Fin 3 → ZMod T') (Fin 3)) :
    chamberPhotonField L j N h A (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l) =
      chamberPhotonField L j N h' A l := by
  subst e
  rw [linkCongr_siteCast_rfl]

variable [NeZero T] [NeZero T'] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The coarse operator of a relabelled torus** (`D_k(B)` does not depend on the name of the
fine side): for `T' = T`, the coarse operator on `(ℤ/T')³` of the relabelled block map, link field
and phases is the one on `(ℤ/T)³`. -/
theorem coarseOperatorC_linkCongr (e : T' = T) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] [Fintype Bc] (β : (Fin 3 → ZMod T) → Bc)
    (η b μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ψ : (Fin 3 → ZMod T) → ℂˣ) :
    coarseOperatorC (n := 2) (ZMod.torusCast T') γ w ρ (fun x ↦ β (siteCast e x)) η b μ
        (linkPhaseC q fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
        (fun x ↦ ψ (siteCast e x)) =
      coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ β η b μ (linkPhaseC q B) ψ := by
  subst e
  have hB : (fun l ↦ B (LatticeLink.congr (siteCast (rfl : T' = T')) (Equiv.refl (Fin 3)) l)) =
      B := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  simp only [siteCast_rfl, hB]

/-- **The coarse operator at a rescaled charge on a relabelled torus**: if the relabelled `B` is
`c B'`, the coarse operator at `(c q, B')` on `(ℤ/T')³` is the one at `(q, B)` on `(ℤ/T)³`
(`e_k η_k L^{-1/2} = e_{k+1} η_{k+1}` "preserves each transport phase", QED3.tex 31a47c5
l.10444–10447). -/
theorem coarseOperatorC_mul_linkCongr (L j : ℕ) (e : T' = T) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ : ℝ) {Bc : Type*} [DecidableEq Bc] [Fintype Bc]
    (β : (Fin 3 → ZMod T) → Bc) (η b μ c q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (B' : LatticeLink (Fin 3 → ZMod T') (Fin 3) → ℂ)
    (hB : (c : ℂ) • B' = fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) :
    coarseOperatorC (n := 2) (ZMod.torusCast T') γ w ρ (fun x ↦ β (siteCast e x)) η b μ
        (linkPhaseC (c * q) B') (chamberSitePhase L j (c * q) B') =
      coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ β η b μ (linkPhaseC q B)
        (chamberSitePhase L j q B) := by
  rw [← linkPhaseC_mul, chamberSitePhase_mul, hB,
    show chamberSitePhase L j q
        (fun l ↦ B (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) =
      fun x ↦ chamberSitePhase L j q B (siteCast e x) from
      funext (chamberSitePhase_linkCongr L j e q B)]
  exact coarseOperatorC_linkCongr e γ w ρ β η b μ q B _

end Phase

/-! ### The phase identification at the step data -/

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The output connection, scaled, is the composite connection** (QED3.tex 31a47c5
l.10444–10447: scaling preserves the nested block centres and `e_k η_k L^{-1/2} =
e_{k+1} η_{k+1}`; l.12767–12768: the character is kept, `q' α_χ' = q α_χ`): on the output torus
`(ℤ/L L^k N)³`, `L^{1/2}` times the level-`(k+1)` total connection `H_{k+1}^ph A' + 𝒞' + A_{χ'}`
at `α_χ' = L^{-1/2} α_χ` is the gauge-free composite `L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ` of the
level-`k` torus `(ℤ/L^k (L N))³` (`chamberStepBlockPhase_eq`), read through `siteCast`. -/
theorem smul_stepConnection_eq (hT' : L * L ^ k * N = L ^ (k + 1) * N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (e : L * L ^ k * N = L ^ k * (L * N))
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • (chamberPhotonField L (k + 1) N hT' A' + C' +
        chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      fun l ↦ ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ)
        (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l) := by
  have hc : (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((L : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.rpow_neg (Nat.cast_nonneg L),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne',
      Complex.ofReal_one]
  funext l
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, Extraction.connectionScale]
  rw [chamberPhotonField_linkCongr L (k + 1) N e h hT', chamberSeamField_linkCongr e,
    chamberSeamField_smul, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply]
  linear_combination (chamberSeamField (L * L ^ k * N) αχ l) * hc

omit [NeZero N] in
/-- **The reference connection, scaled, is the composite reference**: `L^{1/2} A_{χ'}` at
`α_χ' = L^{-1/2} α_χ` on the output torus is `A_χ` of the level-`k` torus read through `siteCast`
(the boundary character of the normalising `det D_{k+1}(0)`, QED3.tex 31a47c5 l.10248–10251,
l.12767–12768). -/
theorem smul_chamberSeamField_step (e : L * L ^ k * N = L ^ k * (L * N))
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
        chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)) =
      fun l ↦ chamberSeamField (L ^ k * (L * N)) αχ
        (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l) := by
  have hc : (((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (((L : ℝ) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.rpow_neg (Nat.cast_nonneg L),
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _).ne',
      Complex.ofReal_one]
  funext l
  rw [chamberSeamField_linkCongr e, chamberSeamField_smul, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, ← mul_assoc, hc, one_mul]

/-- **The phase identification of the right-hand side** (QED3.tex 31a47c5 l.10444–10452,
`𝒬_k^+(B) R_L = R_L 𝒬_{k+1}(B')`: the phases of the outgoing level at `e_{k+1} = L^{1/2} e_k`):
at every depth `j`, the nested phases of the level-`(k+1)` total connection on the output torus,
at the charge `L^{1/2} q` and the character `L^{-1/2} α_χ`, are those of the composite connection
of the level-`k` torus at `q`, at the relabelled site. -/
theorem chamberSitePhase_step (j : ℕ) (hT' : L * L ^ k * N = L ^ (k + 1) * N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (e : L * L ^ k * N = L ^ k * (L * N)) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (x : Fin 3 → ZMod (L * L ^ k * N)) :
    chamberSitePhase L j ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
        chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)) x =
      chamberSitePhase L j q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ) (siteCast e x) := by
  rw [chamberSitePhase_mul, smul_stepConnection_eq L k N hT' h e αχ A' C',
    chamberSitePhase_linkCongr L j e]

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The level-`(k+1)` coarse operator of the output density is the composite one**
(QED3.tex 31a47c5 l.10444–10454, eq:rg-step-fine-scaling: the outgoing operators at `B'` are
those of the composite averages at `B`): `D_{k+1}` on the output torus `(ℤ/L L^k N)³` at the
charge `L^{1/2} q` and the total connection `H_{k+1}^ph A' + 𝒞' + A_{χ'}` (the operator of the
right side of eq:rgnl-exact-step) is `D_{k+1}` on the level-`k` torus at `q` and the composite
connection `L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ`, for any mesh, penalty and mass. -/
theorem coarseOperatorC_step (j : ℕ) (hT' : L * L ^ k * N = L ^ (k + 1) * N)
    (h : L ^ k * (L * N) = L ^ (k + 1) * N) (e : L * L ^ k * N = L ^ k * (L * N))
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ η b μ q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) η b μ
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L j ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) η b μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L j q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)) := by
  rw [show (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h (siteCast e x)) from
    funext fun x ↦ by rw [siteCast_siteCast]]
  exact coarseOperatorC_mul_linkCongr L j e γ w ρ
    (fun y ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h y)) η b μ ((L : ℝ) ^ (1 / 2 : ℝ)) q _ _
    (smul_stepConnection_eq L k N hT' h e αχ A' C')

/-- **The reference operator of the output density is the composite reference**: `D_{k+1}` at
the boundary character `L^{-1/2} α_χ` and the charge `L^{1/2} q` on the output torus is `D_{k+1}`
at `α_χ` and `q` on the level-`k` torus (the normalising `det D_{k+1}(0)` of the right side of
eq:rgnl-exact-step, QED3.tex 31a47c5 l.10653, l.10750). -/
theorem coarseOperatorC_step_seam (j : ℕ) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (e : L * L ^ k * N = L ^ k * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ η b μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) :
    coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) η b μ
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L j ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) =
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) η b μ
        (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L j q (chamberSeamField (L ^ k * (L * N)) αχ)) := by
  rw [show (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast (e.trans h) x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h (siteCast e x)) from
    funext fun x ↦ by rw [siteCast_siteCast]]
  exact coarseOperatorC_mul_linkCongr L j e γ w ρ
    (fun y ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h y)) η b μ ((L : ℝ) ^ (1 / 2 : ℝ)) q _ _
    (smul_chamberSeamField_step L k N e αχ)

end Step

/-! ### The composite block average -/

section Composite

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T]

omit [NeZero T] in
/-- **The blocks compose** (the nesting of the odd blocks, QED3.tex 31a47c5 l.7655): on the
level-`k` torus `T = L^k (L N) = L^{k+1} N`, the unit block of the block of side `L^k` of a site is
its block of side `L^{k+1}`. -/
theorem torusBlockIndex_torusBlockIndex_siteCast (hT : T = L ^ k * (L * N))
    (h : T = L ^ (k + 1) * N) (x : Fin 3 → ZMod T) :
    torusBlockIndex L N (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) =
      torusBlockIndex (L ^ (k + 1)) N (siteCast h x) := by
  have hv : ∀ {M : ℕ} (e : T = M) (μ : Fin 3), (siteCast e x μ).val = (x μ).val := fun e μ ↦ by
    subst e
    rw [siteCast_rfl]
  funext μ
  apply ZMod.val_injective
  rw [val_torusBlockIndex, val_torusBlockIndex, val_torusBlockIndex, hv hT, hv h,
    Nat.div_div_eq_div_mul, pow_succ]

omit [NeZero T] in
/-- **Each block of side `a` holds `a³` photon sites** on a relabelled torus `T = a N'`. -/
theorem card_filter_torusBlockIndex_siteCast {N' : ℕ} [NeZero N'] (a : ℕ) [NeZero a]
    [NeZero T] (hT : T = a * N') (y : Fin 3 → ZMod N') :
    #{x : Fin 3 → ZMod T | torusBlockIndex a N' (siteCast hT x) = y} = a ^ 3 := by
  subst hT
  simp only [siteCast_rfl]
  have h := card_filter_torusCoarse_eq (ι := Fin 3) (L := a) (N' := N') y
  rw [Fintype.card_fin] at h
  exact h

/-- The signed permutations of three letters are `2³ · 3! = 48`. -/
theorem card_signedPerm_fin_three : Fintype.card (SignedPerm (Fin 3)) = 48 := by
  rw [← Nat.card_eq_fintype_card, SignedPerm.card, Nat.card_eq_fintype_card, Fintype.card_fin]
  rfl

/-- **The fibre cardinalities of the chamber block map** (the normalisation `η_k³ · 1/48` of
`𝒬_k`, QED3.tex 31a47c5 l.7649–7650): each block of side `L^k` holds `48 L^{3k}` chamber sites. -/
theorem card_filter_chamberSite_torusBlockIndex (hT : T = L ^ k * (L * N))
    (y : Fin 3 → ZMod (L * N)) :
    #{v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) |
        torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1) = y} = 48 * L ^ (3 * k) := by
  rw [card_filter_chamber_eq (n := 2) (fun x : Fin 3 → ZMod T ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast hT x))
    (card_filter_torusBlockIndex_siteCast (L ^ k) hT) y, card_signedPerm_fin_three]
  ring

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The composite block average** (QED3.tex 31a47c5 l.10363–10367,
`𝒬_k^+(B) = Q(B) 𝒬_k(B)`; l.10280–10282, the entries `L^{-3} U_B(z', z)`; with
`chamberSitePhase_succ`): the one-step average `Q(χ_B)` after the level-`k` average `𝒬_k(ψ_k)` is
the level-`(k+1)` average `𝒬_{k+1}(ψ_{k+1})` of the same connection on the same torus. -/
theorem blockAverageUnits_chamberBlockPhase_mul (hT : T = L ^ k * (L * N))
    (h : T = L ^ (k + 1) * N) (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B) *
        blockAverageUnits (s := s) (fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
          torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1))
          (fun v ↦ chamberSitePhase L k q B v.1) =
      blockAverageUnits (s := s) (fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ (k + 1)) N (siteCast h v.1))
        (fun v ↦ chamberSitePhase L (k + 1) q B v.1) := by
  rw [blockAverageUnits_mul_blockAverageUnits (s := s) (fun v : (Fin 3 → ZMod T) ×
      SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1))
    (fun v ↦ chamberSitePhase L k q B v.1) (card_filter_chamberSite_torusBlockIndex L k N hT)
    (torusBlockIndex L N) (chamberBlockPhase L k N q B)]
  have hβ : (torusBlockIndex L N ∘ fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1)) =
      fun v ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h v.1) :=
    funext fun v ↦ torusBlockIndex_torusBlockIndex_siteCast L k N hT h v.1
  have hψ : (fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
      chamberBlockPhase L k N q B (torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1)) *
        chamberSitePhase L k q B v.1) = fun v ↦ chamberSitePhase L (k + 1) q B v.1 :=
    funext fun v ↦ by rw [chamberSitePhase_succ L k N hT q B v.1, mul_comm]
  rw [hβ, hψ]

/-- **The composite embedding** (QED3.tex 31a47c5 l.10366–10367, `𝒬_k^{+,♯}`; "the corresponding
embedding identity holds", l.10454): `𝒬_k♯(ψ_k) Q♯(χ_B) = 𝒬_{k+1}♯(ψ_{k+1})`. -/
theorem blockLiftUnits_mul_chamberBlockPhase (hT : T = L ^ k * (L * N))
    (h : T = L ^ (k + 1) * N) (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
          torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1))
          (fun v ↦ chamberSitePhase L k q B v.1) *
        blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B) =
      blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
        torusBlockIndex (L ^ (k + 1)) N (siteCast h v.1))
        (fun v ↦ chamberSitePhase L (k + 1) q B v.1) := by
  rw [blockLiftUnits_mul_blockLiftUnits (s := s) (fun v : (Fin 3 → ZMod T) ×
      SignedPerm (Fin 3) ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1))
    (fun v ↦ chamberSitePhase L k q B v.1) (torusBlockIndex L N) (chamberBlockPhase L k N q B)]
  have hβ : (torusBlockIndex L N ∘ fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1)) =
      fun v ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h v.1) :=
    funext fun v ↦ torusBlockIndex_torusBlockIndex_siteCast L k N hT h v.1
  have hψ : (fun v : (Fin 3 → ZMod T) × SignedPerm (Fin 3) ↦
      chamberBlockPhase L k N q B (torusBlockIndex (L ^ k) (L * N) (siteCast hT v.1)) *
        chamberSitePhase L k q B v.1) = fun v ↦ chamberSitePhase L (k + 1) q B v.1 :=
    funext fun v ↦ by rw [chamberSitePhase_succ L k N hT q B v.1, mul_comm]
  rw [hβ, hψ]

end Composite

/-! ### The operators of two levels at the chamber data -/

section TwoLevel

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

omit [NeZero L] in
/-- **The penalties of two levels at the chamber data** (QED3.tex 31a47c5 l.10371, l.10379:
`b̄_k = b_k b_L/(b_k + b_L) = b_{k+1}/L`, `b_L = 1/L`): `L b_k L⁻¹/(b_k + L⁻¹) = b_{k+1}`. -/
theorem mul_blockPenaltyCoeff_div (hL : 1 < L) (hk : 1 ≤ k) :
    (L : ℝ) * (blockPenaltyCoeff L k * (1 / L) / (blockPenaltyCoeff L k + 1 / L)) =
      blockPenaltyCoeff L (k + 1) := by
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  have h := ChamberDirac.blockPenalty_comp hLr hk
  simp only [blockPenaltyCoeff, one_div, inv_pow] at h ⊢
  rw [h, mul_div_cancel₀ _ hL0]

variable {T : ℕ} [NeZero T]

/-- **The coarse operators of two levels at the chamber data** (QED3.tex 31a47c5
eq:rg-step-coarse-scaling l.10467–10469, `D⁰_{k+1}(B) = L⁻¹ D_{k+1}`, with
eq:rg-step-unscaled-coarse l.10416–10418, `D⁰_{k+1} = b_L - b_L² 𝒜_k Γ_k 𝒜_k♯`, `b_L = 1/L`): on
the level-`k` torus `T = L^k (L N)`, the coarse operator of the one-step average `Q(χ_B)` of
`D_k(B)` (mesh `η_k`, penalty `b_k`, mass `μ`, the blocks of side `L^k`, the phases `ψ_k`) is `L⁻¹`
times the level-`(k+1)` coarse operator of the same connection (mesh `η_{k+1}`, penalty
`b_{k+1}`, mass `L μ`, the blocks of side `L^{k+1}`, the phases `ψ_{k+1}`), where `F_∞` and
`K_k = D_k + b_L 𝒜♯𝒜` are invertible (the domain of these identities, l.10341–10345; witness
`isUnit_det_chamberTwoLevel_witness`). -/
theorem terminalCoarseMaps_coarseOperatorC_chamber (hL : 1 < L) (hk : 1 ≤ k)
    (hT : T = L ^ k * (L * N)) (h : T = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
      w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    ChamberDirac.terminalCoarseMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
        (1 / (L : ℝ)) =
      (((L : ℝ) : ℂ))⁻¹ • coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (k + 1) q B) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have hbL : blockPenaltyCoeff (L : ℝ) k + 1 / L ≠ 0 :=
    (add_pos hb (one_div_pos.2 (by linarith))).ne'
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hβ : (torusBlockIndex L N ∘ fun x : Fin 3 → ZMod T ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x) :=
    funext fun x ↦ torusBlockIndex_torusBlockIndex_siteCast L k N hT h x
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ / (L : ℝ) = ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ, mul_inv, div_eq_mul_inv]
  have hψ : (fun x ↦ chamberBlockPhase L k N q B
      (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) * chamberSitePhase L k q B x) =
      chamberSitePhase L (k + 1) q B :=
    funext fun x ↦ by rw [chamberSitePhase_succ L k N hT q B x, mul_comm]
  rw [terminalCoarseMaps_coarseOperatorC hL0 hb.ne' hbL
    (card_filter_torusBlockIndex_siteCast (L ^ k) hT) hπ hF hK, hβ, hη,
    mul_blockPenaltyCoeff_div L k hL hk, hψ]

/-- **The field maps of two levels at the chamber data** (QED3.tex 31a47c5
eq:rg-step-coarse-scaling l.10470–10471, eq:rg-step-induced-fields l.10483–10486:
`b_L H_k(B) Γ_k(B) 𝒜_k♯(B) = H_{k+1}`): the level-`k` mean field at the mean field of the
one-step block integration is the level-`(k+1)` mean field of the same connection on the same
torus, where `F_∞` and `K_k` are invertible. -/
theorem meanFieldC_mul_terminalFieldMaps_chamber (hL : 1 < L) (hk : 1 ≤ k)
    (hT : T = L ^ k * (L * N)) (h : T = L ^ (k + 1) * N) (γ : Fin 3 → Matrix s s ℂ)
    (w : Fin 4 → ℝ) (ρ μ q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B)).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ
      w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
      (1 / (L : ℝ))).det) :
    meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B) *
      ChamberDirac.terminalFieldMaps (coarseOperatorC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ (linkPhaseC q B) (chamberSitePhase L k q B))
        (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B))
        (1 / (L : ℝ)) =
      meanFieldC (n := 2) (ZMod.torusCast T) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ) (linkPhaseC q B)
        (chamberSitePhase L (k + 1) q B) := by
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have hbL : blockPenaltyCoeff (L : ℝ) k + 1 / L ≠ 0 :=
    (add_pos hb (one_div_pos.2 (by linarith))).ne'
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hβ : (torusBlockIndex L N ∘ fun x : Fin 3 → ZMod T ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) =
      fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast h x) :=
    funext fun x ↦ torusBlockIndex_torusBlockIndex_siteCast L k N hT h x
  have hη : ((L ^ k : ℕ) : ℝ)⁻¹ / (L : ℝ) = ((L ^ (k + 1) : ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_pow, Nat.cast_pow, pow_succ, mul_inv, div_eq_mul_inv]
  have hψ : (fun x ↦ chamberBlockPhase L k N q B
      (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) * chamberSitePhase L k q B x) =
      chamberSitePhase L (k + 1) q B :=
    funext fun x ↦ by rw [chamberSitePhase_succ L k N hT q B x, mul_comm]
  rw [meanFieldC_mul_terminalFieldMaps_coarseOperatorC hL0 hb.ne' hbL
    (card_filter_torusBlockIndex_siteCast (L ^ k) hT) hπ hF hK, hβ, hη,
    mul_blockPenaltyCoeff_div L k hL hk, hψ]

/-- **The one-step coarse operator is the output density's operator** (QED3.tex 31a47c5
eq:rg-step-coarse-scaling l.10467–10469 at the data of eq:rgnl-exact-step, l.12702–12706): at
the gauge-free composite connection `𝒯 + A_χ = L^{1/2} H_{k+1}^ph A' + 𝒞'_L + A_χ` of the
level-`k` torus `(ℤ/L^k (L N))³`, the coarse operator of the one-step average `Q(χ)` of `D_k` is
`L⁻¹` times `D_{k+1}` of the output density (`chamberInputDensity` at level `k + 1` on
`(ℤ/L L^k N)³`, charge `L^{1/2} q`, character `L^{-1/2} α_χ`, mass `L μ`), where `F_∞` and `K_k`
are invertible. -/
theorem terminalCoarseMaps_coarseOperatorC_step (hL : 1 < L) (hk : 1 ≤ k)
    (hT' : L * L ^ k * N = L ^ (k + 1) * N) (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (e : L * L ^ k * N = L ^ k * (L * N)) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
    (ρ μ q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ)
    (hF : IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ))).det)
    (hK : IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ w ρ
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) μ
      (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ))
      (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' +
        (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
          chamberSeamField (L ^ k * (L * N)) αχ)))
      (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
        ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)))
      (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
        ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)))
      (1 / (L : ℝ))).det) :
    ChamberDirac.terminalCoarseMaps (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N)))
        γ w ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) μ
        (linkPhaseC q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ))
        (chamberSitePhase L k q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
          (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (blockLiftUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q
          ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) • chamberPhotonField L (k + 1) N h A' +
            (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
              chamberSeamField (L ^ k * (L * N)) αχ)))
        (1 / (L : ℝ)) =
      (((L : ℝ) : ℂ))⁻¹ • coarseOperatorC (n := 2) (ZMod.torusCast (L * L ^ k * N)) γ w ρ
        (fun x ↦ torusBlockIndex (L ^ (k + 1)) N (siteCast hT' x)) ((L ^ (k + 1) : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L (k + 1)) (L * μ)
        (linkPhaseC ((L : ℝ) ^ (1 / 2 : ℝ) * q) (chamberPhotonField L (k + 1) N hT' A' + C' +
          chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ)))
        (chamberSitePhase L (k + 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q)
          (chamberPhotonField L (k + 1) N hT' A' + C' +
            chamberSeamField (L * L ^ k * N) ((L : ℝ) ^ (-(1 / 2) : ℝ) • αχ))) := by
  rw [terminalCoarseMaps_coarseOperatorC_chamber L k N hL hk rfl h γ w ρ μ q _ hF hK,
    coarseOperatorC_step L k N (k + 1) hT' h e γ w ρ _ _ _ q αχ A' C']

/-- **Witness of the invertibility domain of the two-level identities**: at the zero connection,
zero hopping weights (so `F_∞ = 1 + b_k 𝒬♯𝒬`) and unit mass, both `F_∞` and
`K_k = D_k + b_L 𝒜♯𝒜` are invertible, for every `L > 1`, `k ≥ 1`, spin representation and charge
(`D_k = b_k/(1 + b_k)` is scalar, `ChamberDirac.terminalCoarseMaps_smul_one`). -/
theorem isUnit_det_chamberTwoLevel_witness (hL : 1 < L) (hk : 1 ≤ k) (γ : Fin 3 → Matrix s s ℂ)
    (q : ℝ) :
    IsUnit (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) 1
      (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))
      (chamberSitePhase L k q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))).det ∧
    IsUnit (ChamberDirac.terminalFineMaps (coarseOperatorC (n := 2)
      (ZMod.torusCast (L ^ k * (L * N))) γ 0 0
      (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x)) ((L ^ k : ℕ) : ℝ)⁻¹
      (blockPenaltyCoeff L k) 1
      (linkPhaseC q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))
      (chamberSitePhase L k q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)))
      (blockAverageUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)))
      (blockLiftUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)))
      (1 / (L : ℝ))).det := by
  have hLr : (1 : ℝ) < L := by exact_mod_cast hL
  have hb : 0 < blockPenaltyCoeff (L : ℝ) k :=
    lt_of_lt_of_le (sub_pos.2 (inv_lt_one_of_one_lt₀ hLr)) (sub_le_blockPenaltyCoeff hLr hk)
  have h0 : ∀ (z : CubicalCell (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) 1 → ℂ) (i : Fin 4),
      bondDifferenceC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ 0 0 z i = 0 := fun z i ↦ by
    simpa using bondDifferenceC_smul_weights (n := 2) (ZMod.torusCast (L ^ k * (L * N))) γ
      (0 : Fin 4 → ℝ) 0 z 0 i
  have hβ : Function.Surjective fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
      torusBlockIndex (L ^ k) (L * N) (siteCast rfl v.1) := fun y ↦
    ⟨(torusBlockCenter (L ^ k) (L * N) y, 1), by
      simp only [siteCast_rfl]
      exact torusBlockIndex_torusBlockCenter y⟩
  have hQ := blockAverageUnits_mul_blockLiftUnits (s := s) _
    (fun v : (Fin 3 → ZMod (L ^ k * (L * N))) × SignedPerm (Fin 3) ↦
      chamberSitePhase L k q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ) v.1)
    hβ
  have hπ : Function.Surjective (torusBlockIndex L N : (Fin 3 → ZMod (L * N)) → _) :=
    fun z ↦ ⟨torusBlockCenter L N z, torusBlockIndex_torusBlockCenter z⟩
  have hQ₂ := blockAverageUnits_mul_blockLiftUnits (s := s) _
    (chamberBlockPhase L k N q (0 : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ))
    hπ
  constructor
  · unfold blockedOperatorC
    simp only [h0, Finset.sum_const_zero, smul_zero, zero_add]
    exact ChamberDirac.isUnit_det_terminalFineMaps_smul_one hQ one_pos hb.le
  · unfold coarseOperatorC
    simp only [h0, Finset.sum_const_zero, smul_zero, zero_add]
    rw [ChamberDirac.terminalCoarseMaps_smul_one hQ one_pos hb.le]
    exact ChamberDirac.isUnit_det_terminalFineMaps_smul_one hQ₂
      (div_pos (mul_pos hb one_pos) (by linarith)) (one_div_nonneg.2 (Nat.cast_nonneg L))

end TwoLevel

end AbelianGauge
