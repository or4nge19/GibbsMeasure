/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeCellTranslate
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepChangeOfVariables
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepInverseBridge

/-!
# The coarse half `g_D^0` of `ℓ₀` is the same at every even cell

QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18201 ("independent of `c`") for the term
`g_D^0(t)` of `ℓ₀` (the trace-log series of eq:interacting-free-coarse-log, l.18169–18172, at the
seam `A_χ`), proof l.18350–18352 ("the determinant translation and reflection symmetries"). The seam
is fixed by no nontrivial wall map: a translation moves it to a gauge-equivalent seam
(`exists_pullback_seam_eq_add_gradient`). So the series at the cell probe `ĉ_{2c}` is compared with
the one at `ĉ_0` in two moves, each a similarity of the coarse operator, term by term (no
convergence used): the lattice covariance of `D_k` under the translations of the level-`k` blocks
(`submatrix_coarseOperatorC_chamber_connectionAct_blockSymm`) and its gauge covariance
(`coarseOperatorC_chamber_sub_gradient`).

* `Matrix.tsum_trace_log_submatrix`, `Matrix.tsum_trace_log_mul_mul_of_mul_eq_one`: the series is
  invariant under a relabelling and under a similarity.
* `ChamberDirac.submatrix_terminalCoarseMaps`,
  `AffineSignedPerm.submatrix_coarseOperatorC_of_chamberMap`: the coarse operator under a
  relabelling of the sites and the blocks, at host generality.
* `submatrix_coarseOperatorC_chamber_connectionAct_blockSymm`,
  `tsum_trace_log_coarseOperatorC_chamber_connectionAct_blockSymm`: the lattice half at the chamber
  data; `tsum_trace_log_coarseOperatorC_chamber_sub_gradient`: the gauge half;
  `exists_connectionAct_blockSymm_one_sub_gradient_eq_chamberSeamField`: the seam moved back.
* `tsum_trace_log_coarseOperatorC_chamber_twoMulCell`: `g_D^0` at the even cell `2c` equals
  `g_D^0` at the first cell.

Not here: the reflected (odd) cells (no block images in the carrier's frame); the placements.
-/

@[expose] public section

noncomputable section

open Finset Matrix CubicalCochain
open scoped Kronecker

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The trace-log series is invariant under a relabelling**: for an equivalence `f`,
`∑ (-1)^{i+1} tr((E₀⁻¹ (E₁ - E₀))^i) / i` is the same at `E_j(f ·, f ·)` and at `E_j`. -/
theorem tsum_trace_log_submatrix (f : n ≃ n) (E₀ E₁ : Matrix n n ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
        (((E₀.submatrix f f)⁻¹ * (E₁.submatrix f f - E₀.submatrix f f)) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) * ((E₀⁻¹ * (E₁ - E₀)) ^ i).trace / i := by
  have hpow : ∀ (X : Matrix n n ℂ) (i : ℕ), X.submatrix f f ^ i = (X ^ i).submatrix f f := by
    intro X i
    induction i with
    | zero => simp [submatrix_one_equiv]
    | succ i ih => rw [pow_succ, ih, submatrix_mul_equiv, pow_succ]
  have htr : ∀ X : Matrix n n ℂ, (X.submatrix f f).trace = X.trace := fun X ↦ by
    simp only [trace, diag, submatrix_apply]
    exact Equiv.sum_comp f (fun i ↦ X i i)
  have hsub : E₁.submatrix f f - E₀.submatrix f f = (E₁ - E₀).submatrix f f := by
    ext a c
    simp
  congr 1
  funext i
  rw [hsub, inv_submatrix_equiv, submatrix_mul_equiv, hpow, htr]

/-- **The trace-log series is invariant under a similarity**: for `S S' = 1`, the series is the
same at `S D_j S'` and at `D_j`. -/
theorem tsum_trace_log_mul_mul_of_mul_eq_one {S S' : Matrix n n ℂ} (hS : S * S' = 1)
    (D₀ D₁ : Matrix n n ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
        (((S * D₀ * S')⁻¹ * (S * D₁ * S' - S * D₀ * S')) ^ i).trace / i =
      ∑' i : ℕ, (-1) ^ (i + 1) * ((D₀⁻¹ * (D₁ - D₀)) ^ i).trace / i := by
  have hS' : S' * S = 1 := by
    rw [← Matrix.inv_eq_right_inv hS]
    exact Matrix.nonsing_inv_mul S (Matrix.isUnit_det_of_right_inverse hS)
  have hconj : ∀ X Y : Matrix n n ℂ, S * X * S' * (S * Y * S') = S * (X * Y) * S' := by
    intro X Y
    calc S * X * S' * (S * Y * S') = S * X * (S' * S) * Y * S' := by noncomm_ring
      _ = S * (X * Y) * S' := by rw [hS', Matrix.mul_one]; noncomm_ring
  have hinv : (S * D₀ * S')⁻¹ = S * D₀⁻¹ * S' := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_left_inv hS,
      Matrix.inv_eq_right_inv hS, Matrix.mul_assoc]
  have hsub : S * D₁ * S' - S * D₀ * S' = S * (D₁ - D₀) * S' := by noncomm_ring
  have hpow : ∀ (X : Matrix n n ℂ) (i : ℕ), (S * X * S') ^ i = S * X ^ i * S' := by
    intro X i
    induction i with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hS]
    | succ i ih => rw [pow_succ, ih, hconj, ← pow_succ]
  have htr : ∀ X : Matrix n n ℂ, (S * X * S').trace = X.trace := fun X ↦ by
    rw [trace_mul_comm, ← Matrix.mul_assoc, hS', Matrix.one_mul]
  congr 1
  funext i
  rw [hinv, hsub, hconj, hpow, htr]

end Matrix

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- **The coarse terminal operator under relabellings**: for equivalences `e` of the fine and `f`
of the coarse labels, `D(R, Q, Q')(f ·, f ·) = D(R(e ·, e ·), Q(f ·, e ·), Q'(e ·, f ·))`. -/
theorem submatrix_terminalCoarseMaps (R : Matrix ι ι ℂ) (Q : Matrix κ ι ℂ) (Q' : Matrix ι κ ℂ)
    (b : ℝ) (e : ι ≃ ι) (f : κ ≃ κ) :
    (terminalCoarseMaps R Q Q' b).submatrix f f =
      terminalCoarseMaps (R.submatrix e e) (Q.submatrix f e) (Q'.submatrix e f) b := by
  have hF : terminalFineMaps (R.submatrix e e) (Q.submatrix f e) (Q'.submatrix e f) b =
      (terminalFineMaps R Q Q' b).submatrix e e := by
    simp only [terminalFineMaps, submatrix_mul_equiv, submatrix_add, submatrix_smul, Pi.add_apply,
      Pi.smul_apply]
  rw [terminalCoarseMaps_eq, terminalCoarseMaps_eq, hF, inv_submatrix_equiv, submatrix_mul_equiv,
    submatrix_mul_equiv]
  simp only [submatrix_sub, submatrix_smul, submatrix_one_equiv, Pi.sub_apply, Pi.smul_apply]

end ChamberDirac

namespace AffineSignedPerm

open LatticeGauge LatticeGauge.Abelian ChamberDirac

/-- **The coarse operator under a relabelling of the sites and the blocks** (host generality, the
translation case `R = 1` of the lattice covariance): if `φ` commutes with the steps, moves the
blocks by `g_B`, the bond phases of `z'` at the lifted sites are those of `z` and `ψ' ∘ φ = ψ`, then
`D_k(z', ψ')(g_B ·, g_B ·) = D_k(z, ψ)`. -/
theorem submatrix_coarseOperatorC_of_chamberMap {n : ℕ} {X : Type*} [AddCommGroup X]
    [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s] [Fintype s]
    (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    {B : Type*} [DecidableEq B] [Fintype B] (β : X → B) (η b μ : ℝ) {φ : X ≃ X}
    (hφ : ∀ x v, φ (x + p v) = φ x + p v) {gB : B ≃ B} (hβ : ∀ x, β (φ x) = gB (β x))
    {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ x i, bondPhaseC p z' (chamberMap φ 1 x) i = bondPhaseC p z x i) {ψ ψ' : X → ℂˣ}
    (hψ : ∀ x, ψ' (φ x) = ψ x) :
    (coarseOperatorC p γ w ρ β η b μ z' ψ').submatrix (gB.prodCongr (Equiv.refl s))
        (gB.prodCongr (Equiv.refl s)) =
      coarseOperatorC p γ w ρ β η b μ z ψ := by
  have hΔ : ∀ i, (bondDifferenceC p γ w ρ z' i).submatrix
      ((chamberEquiv φ 1).prodCongr (Equiv.refl s)) ((chamberEquiv φ 1).prodCongr (Equiv.refl s)) =
      bondDifferenceC p γ w ρ z i := fun i ↦ by
    rw [submatrix_prodCongr_bondDifferenceC (p := p) (γ := γ) (w := w) (ρ := ρ) (i := i)
      (fun x v ↦ by rw [one_smul]; exact hφ x v) hz (S := 1) (S' := 1)
      (fun r ↦ by rw [one_mul, Matrix.one_mul, Matrix.mul_one]),
      one_kronecker_one, Matrix.one_mul, Matrix.mul_one]
  have hR : ((η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z' i + (μ : ℂ) • 1).submatrix
      ((chamberEquiv φ 1).prodCongr (Equiv.refl s)) ((chamberEquiv φ 1).prodCongr (Equiv.refl s)) =
      (η : ℂ)⁻¹ • ∑ i, bondDifferenceC p γ w ρ z i + (μ : ℂ) • 1 := by
    ext a c
    have h := fun i ↦ congrFun (congrFun (hΔ i) a) c
    simp only [submatrix_apply] at h
    simp only [submatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, h,
      Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq]
  have hQ : (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ' v.1)).submatrix (gB.prodCongr (Equiv.refl s))
      ((chamberEquiv φ 1).prodCongr (Equiv.refl s)) =
      blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) := by
    rw [submatrix_blockAverageUnits (chamberEquiv φ 1) gB
      (β := fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ hβ v.1)]
    congr 1
    funext v
    exact hψ v.1
  have hQ' : (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ' v.1)).submatrix ((chamberEquiv φ 1).prodCongr (Equiv.refl s))
      (gB.prodCongr (Equiv.refl s)) =
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) := by
    rw [submatrix_blockLiftUnits (chamberEquiv φ 1) gB
      (β := fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ hβ v.1)]
    congr 1
    funext v
    exact hψ v.1
  unfold coarseOperatorC
  rw [submatrix_terminalCoarseMaps _ _ _ _ ((chamberEquiv φ 1).prodCongr (Equiv.refl s)), hR, hQ,
    hQ']

end AffineSignedPerm

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction ChamberDirac

section CoarseTranslate

/-- **The coarse operator is covariant under the translations of the level-`k` blocks** (the
lattice half of the `g_D^0` part of QED3.tex 31a47c5 l.18350–18352, at FBM1's chamber data on the
torus `(ℤ/L^k N')³`): for odd `L` and `g = blockSymm (L^k) 1 a` (`x ↦ x + L^k a`),
`D_k(g B)(g_B ·, g_B ·) = D_k(B)` with `g_B = blockSymm 1 1 a` on the blocks, at every mesh,
block coefficient, mass, charge and link field `B`. -/
theorem submatrix_coarseOperatorC_chamber_connectionAct_blockSymm (ρ : ℝ) {L : ℕ} [NeZero L]
    (hL : Odd L) (k : ℕ) {N' : ℕ} [NeZero N'] (η b μ q : ℝ) (a : Fin 3 → ℤ)
    (B : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) :
    (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
        (linkPhaseC q (connectionAct (blockSymm (L ^ k) 1 a) B))
        (chamberSitePhase L k q (connectionAct (blockSymm (L ^ k) 1 a) B))).submatrix
        ((MulAction.toPerm (blockSymm 1 (1 : SignedPerm (Fin 3)) a) :
          Equiv.Perm (Fin 3 → ZMod N')).prodCongr (Equiv.refl _))
        ((MulAction.toPerm (blockSymm 1 (1 : SignedPerm (Fin 3)) a) :
          Equiv.Perm (Fin 3 → ZMod N')).prodCongr (Equiv.refl _)) =
      coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
        (linkPhaseC q B) (chamberSitePhase L k q B) := by
  have hA := pullback_connectionAct_equivCubicalCell (N := L ^ k * N') (blockSymm (L ^ k) 1 a) B
  obtain ⟨hφ, hβ, hz, hψ⟩ := blockSymm_rowData (n := 2) hL q 1 a hA
  exact submatrix_coarseOperatorC_of_chamberMap _ _ _ ρ _ η b μ
    (φ := (MulAction.toPerm (blockSymm (L ^ k) 1 a) : Equiv.Perm (Fin 3 → ZMod (L ^ k * N'))))
    (fun x v ↦ by rw [hφ x v, one_smul])
    (gB := (MulAction.toPerm (blockSymm 1 1 a) : Equiv.Perm (Fin 3 → ZMod N')))
    (fun x ↦ by simp only [siteCast_rfl]; exact hβ x) (fun x i ↦ hz x i) (fun x ↦ hψ x)

/-- **The lattice half of `g_D^0`**: at FBM1's chamber data on `(ℤ/L^k N')³`, odd `L`, the
trace-log series of l.18169–18172 at the background `g C₀` and the field `g X`,
`g = blockSymm (L^k) 1 a`, equals the series at `C₀` and `X`. -/
theorem tsum_trace_log_coarseOperatorC_chamber_connectionAct_blockSymm (ρ : ℝ) {L : ℕ} [NeZero L]
    (hL : Odd L) (k : ℕ) {N' : ℕ} [NeZero N'] (η b μ q : ℝ) (a : Fin 3 → ℤ)
    (C₀ X : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
          (linkPhaseC q (connectionAct (blockSymm (L ^ k) 1 a) C₀))
          (chamberSitePhase L k q (connectionAct (blockSymm (L ^ k) 1 a) C₀)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
          (linkPhaseC q (connectionAct (blockSymm (L ^ k) 1 a) X))
          (chamberSitePhase L k q (connectionAct (blockSymm (L ^ k) 1 a) X)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
          (linkPhaseC q (connectionAct (blockSymm (L ^ k) 1 a) C₀))
          (chamberSitePhase L k q (connectionAct (blockSymm (L ^ k) 1 a) C₀)))) ^ i).trace / i =
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
          (linkPhaseC q C₀) (chamberSitePhase L k q C₀))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
          (linkPhaseC q X) (chamberSitePhase L k q X) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) η b μ
          (linkPhaseC q C₀) (chamberSitePhase L k q C₀))) ^ i).trace / i := by
  rw [← submatrix_coarseOperatorC_chamber_connectionAct_blockSymm ρ hL k η b μ q a C₀,
    ← submatrix_coarseOperatorC_chamber_connectionAct_blockSymm ρ hL k η b μ q a X]
  exact (Matrix.tsum_trace_log_submatrix _ _ _).symm

/-- **The gauge half of `g_D^0`** (QED3.tex 31a47c5 l.10788–10792 at the coarse operator): at
FBM1's chamber data on `(ℤ/L^k (L N))³`, the trace-log series at the background `C₀ - ∇ω` and the
field `X - ∇ω` equals the series at `C₀` and `X`, for every real `ω` and every mesh `η ≠ 0`. -/
theorem tsum_trace_log_coarseOperatorC_chamber_sub_gradient (ρ : ℝ) (L : ℕ) [NeZero L]
    (k N : ℕ) [NeZero N] (η b μ q : ℝ) (hη : η ≠ 0)
    (C₀ X : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod (L ^ k * (L * N))) → ℝ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (C₀ - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
          (chamberSitePhase L k q (C₀ - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
          (chamberSitePhase L k q (X - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (C₀ - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
          (chamberSitePhase L k q (C₀ - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))))) ^ i).trace /
        i =
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q X) (chamberSitePhase L k q X) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q C₀) (chamberSitePhase L k q C₀))) ^ i).trace / i := by
  rw [coarseOperatorC_chamber_sub_gradient L k N rfl ρ η b μ q hη C₀ ω,
    coarseOperatorC_chamber_sub_gradient L k N rfl ρ η b μ q hη X ω]
  refine Matrix.tsum_trace_log_mul_mul_of_mul_eq_one ?_ _ _
  rw [diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext a
  simp

/-- **A translation moves the seam back up to a gradient** (the seam question at the even wall
maps): for every translation `g = blockSymm s 1 a` of `(ℤ/T)³` and every character `α`, there is a
real `ω` with `g (A_χ - ∇ω) = A_χ` (`exists_pullback_seam_eq_add_gradient`: the pullback of the seam
is the seam on a moved wall plus a gradient; a translation keeps the angles). -/
theorem exists_connectionAct_blockSymm_one_sub_gradient_eq_chamberSeamField {T : ℕ} [NeZero T]
    (s : ℕ) (a : Fin 3 → ℤ) (αc : Set.powersetCard (Fin 3) 1 → ℝ) :
    ∃ ω : (Fin 3 → ZMod T) → ℝ, connectionAct (blockSymm s 1 a)
        (chamberSeamField T αc - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) =
      chamberSeamField T αc := by
  obtain ⟨lam, hlam⟩ := exists_pullback_seam_eq_add_gradient (n := 2) (N := T)
    (blockSymm s 1 a) αc
  have hang : pullbackSeamAngle (blockSymm s 1 a) αc = αc := by
    funext I
    obtain ⟨μ, rfl⟩ := Set.powersetCard.ofSingleton.surjective I
    rw [pullbackSeamAngle_ofSingleton, blockSymm_right]
    simp
  refine ⟨-lam, ?_⟩
  have hcochain : (fun b ↦ (chamberSeamField T αc - fun l ↦
      (gradient (Pi.single · 1) (-lam) l : ℂ)) (LatticeLink.equivCubicalCell.symm b)) =
      pullback ((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).toFun
        ((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).dirs
        ((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).sign
        (fun ν ↦ ZMod.torusCast T (Pi.single ν 1)) 1
        (fun b ↦ ((seam (n := fun _ ↦ T) αc b : ℝ) : ℂ)) := by
    funext b
    obtain ⟨⟨x, μ⟩, rfl⟩ := CubicalCell.linkEquiv.surjective b
    rw [hlam x μ, hang]
    have hl : LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (x, μ)) =
        (⟨x, μ⟩ : LatticeLink (Fin 3 → ZMod T) (Fin 3)) := (Equiv.symm_apply_eq _).2 rfl
    rw [hl]
    simp only [Pi.sub_apply, gradient_apply, chamberSeamField, LatticeLink.equivCubicalCell_apply,
      LatticeLink.target, Pi.neg_apply, ZMod.torusCast_single]
    push_cast
    ring
  have hbr := pullback_connectionAct_equivCubicalCell (N := T) (blockSymm s 1 a)
    (chamberSeamField T αc - fun l ↦ (gradient (Pi.single · 1) (-lam) l : ℂ))
  have hinj : Function.Injective (pullback
      ((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).toFun
      ((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).dirs
      ((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).sign
      (fun ν ↦ ZMod.torusCast T (Pi.single ν 1)) 1 :
      (CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) → CubicalCell (Fin 3 → ZMod T) (Fin 3) 1 → ℂ) :=
    (((blockSymm s 1 a).toLatticeIsometry (ZMod.torusCast_single T)).pullbackEquiv ℂ 1).injective
  have h3 := hinj (hbr.trans hcochain)
  funext l
  have h4 := congrFun h3 (LatticeLink.equivCubicalCell l)
  simpa only [Equiv.symm_apply_apply, chamberSeamField] using h4

/-- **The coarse half of `ℓ₀` is the same at every EVEN cell** (QED3.tex 31a47c5
prop:interacting-one-cell l.18200–18201, "independent of `c`", for `g_D^0(t)` of l.18197 at the
seam `A_χ`; proof l.18350–18352), a THEOREM. Weaker than the print, said first: the cells with an
odd index (reflected copies, not block images, `blockSymm_smul_zero_ne_of_dvd`) are not covered;
the placements are not covered. Shown: at FBM1's chamber data on the torus `n = L^k (L N) = L p` of
the level `k`, odd `L`, every mesh `η ≠ 0`, block coefficient, mass, charge, every real character
`α_c` (no condition on it), the probe data `ĉ_c = e · (periodized source of â_c)` with every real
factor `e`, every even cell `2c` and every complex `t`: the trace-log series of l.18169–18172 at
`C₀ = A_χ` and the field `t ĉ_{2c} + A_χ` equals the one at `t ĉ_0 + A_χ`. Route:
`t ĉ_{2c} = g (t ĉ_0)` for the translation `g` of the level-`k` blocks by `c N`
(`cellProbe_two_mul_eq_connectionAct`), `A_χ = g (A_χ - ∇ω)`
(`exists_connectionAct_blockSymm_one_sub_gradient_eq_chamberSeamField`), then the lattice half and
the gauge half. -/
theorem tsum_trace_log_coarseOperatorC_chamber_twoMulCell (ρ : ℝ) {L : ℕ} [NeZero L] (hL : Odd L)
    (k N : ℕ) [NeZero N] (η b μ q : ℝ) (hη : η ≠ 0) (αc : Set.powersetCard (Fin 3) 1 → ℝ)
    {p : ℕ} (hp : L ^ k * (L * N) = L * p) (ηp : ℝ) (v : ProbeSpace)
    (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (e : ℝ)
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ k * (L * N))) (Fin 3) → ℝ)
    (hĉ : ∀ c l, ĉ c l = e * periodizedSource (fun _ ↦ L ^ k * (L * N)) ηp
      (referenceCellForm p ηp v β c) (LatticeLink.equivCubicalCell l))
    (c : Fin 3 → ℕ) (t : ℂ) :
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αc))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αc)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q ((fun l ↦ t * (ĉ (fun i ↦ 2 * c i) l : ℂ)) +
            chamberSeamField (L ^ k * (L * N)) αc))
          (chamberSitePhase L k q ((fun l ↦ t * (ĉ (fun i ↦ 2 * c i) l : ℂ)) +
            chamberSeamField (L ^ k * (L * N)) αc)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αc))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αc)))) ^ i).trace / i =
    ∑' i : ℕ, (-1) ^ (i + 1) *
      (((coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αc))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αc)))⁻¹ *
        (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q ((fun l ↦ t * (ĉ 0 l : ℂ)) + chamberSeamField (L ^ k * (L * N)) αc))
          (chamberSitePhase L k q ((fun l ↦ t * (ĉ 0 l : ℂ)) +
            chamberSeamField (L ^ k * (L * N)) αc)) -
        coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * (L * N))) chamberGamma
          ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) (L * N) (siteCast rfl x))
          η b μ (linkPhaseC q (chamberSeamField (L ^ k * (L * N)) αc))
          (chamberSitePhase L k q (chamberSeamField (L ^ k * (L * N)) αc)))) ^ i).trace / i := by
  have hp' : p = L ^ k * N := by
    apply Nat.eq_of_mul_eq_mul_left (NeZero.pos L)
    rw [← hp]
    ring
  have hprobe : (fun l ↦ t * (ĉ (fun i ↦ 2 * c i) l : ℂ)) =
      connectionAct (blockSymm (L ^ k) 1 (fun i ↦ ((c i * N : ℕ) : ℤ)))
        (fun l ↦ t * (ĉ 0 l : ℂ)) := by
    have e1 : (fun l ↦ t * (ĉ (fun i ↦ 2 * c i) l : ℂ)) = fun l ↦ (t * e) *
        (periodizedSource (fun _ ↦ L ^ k * (L * N)) ηp
          (referenceCellForm p ηp v β (fun i ↦ 2 * c i)) (LatticeLink.equivCubicalCell l) : ℂ) :=
      funext fun l ↦ by rw [hĉ]; push_cast; ring
    have e0 : (fun l ↦ t * (ĉ 0 l : ℂ)) = fun l ↦ (t * e) *
        (periodizedSource (fun _ ↦ L ^ k * (L * N)) ηp
          (referenceCellForm p ηp v β 0) (LatticeLink.equivCubicalCell l) : ℂ) :=
      funext fun l ↦ by rw [hĉ]; push_cast; ring
    have e2 : blockSymm (L ^ k) (1 : SignedPerm (Fin 3)) (fun i ↦ ((c i * N : ℕ) : ℤ)) =
        blockSymm 1 1 (fun i ↦ ((c i * p : ℕ) : ℤ)) := by
      rw [blockSymm_one_eq_blockSymm_one_one]
      congr 1
      funext i
      rw [Pi.smul_apply, smul_eq_mul, hp']
      push_cast
      ring
    rw [e1, e0, e2]
    exact cellProbe_two_mul_eq_connectionAct p ηp v β c (t * e)
  obtain ⟨ω, hω⟩ := exists_connectionAct_blockSymm_one_sub_gradient_eq_chamberSeamField
    (T := L ^ k * (L * N)) (L ^ k) (fun i ↦ ((c i * N : ℕ) : ℤ)) αc
  have h1 := tsum_trace_log_coarseOperatorC_chamber_connectionAct_blockSymm ρ hL k (N' := L * N)
    η b μ q (fun i ↦ ((c i * N : ℕ) : ℤ))
    (chamberSeamField (L ^ k * (L * N)) αc - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))
    ((fun l ↦ t * (ĉ 0 l : ℂ)) +
      (chamberSeamField (L ^ k * (L * N)) αc - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)))
  rw [map_add, hω, ← hprobe, ← add_sub_assoc] at h1
  have h2 := tsum_trace_log_coarseOperatorC_chamber_sub_gradient ρ L k N η b μ q hη
    (chamberSeamField (L ^ k * (L * N)) αc)
    ((fun l ↦ t * (ĉ 0 l : ℂ)) + chamberSeamField (L ^ k * (L * N)) αc) ω
  exact h1.trans h2

end CoarseTranslate

end AbelianGauge
