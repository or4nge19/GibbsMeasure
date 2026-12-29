/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPerturbation
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.ColPerturbation

/-!
# The left walk expansion of a perturbed blocked chamber operator

FBM1 §4.1 (`prop:weakened-polymer-propagators`) for the left and symmetrized families, off the
real `U(1)` connections. The right walks of a perturbation `F'` of the blocked operator `F` are in
`Model/ChamberDirac/BlockedPerturbation`, with local operators on the auxiliary tori whose **rows**
under the cutoff are those of `F'` along the chart. The left walks need local operators whose
**columns** under the cutoff are those of `F'`: `F'_k = R_k + (F'^♯ - R_k) 1_{supp h_k}`
(`perturbedLocalOperatorLeft`, from `Matrix.localOfRefCol`), `R_k` the auxiliary operator of the
corner and `F'^♯` the transport of `F'` along the chart. With FBM1's `4 L ℓ₁ < s` the
columns of `F` under the cutoff are columns of `F_aux = chartBlockedChamberDirac` along the chart
(`exists_cornerChart_col_eq`), so `F'_k - F_aux` is bounded by `‖F' - F‖ + ‖R_k - F_aux‖`
(`Matrix.weightedRowNorm_localOfRefCol_sub_le`; a column split adds row sums, hence the
smallness `4 v C ℓ₁ ≤ 1/2` below).

## Main results

* `perturbedPolymerKernelLeft`: the left polymer propagators
  `S'_L(Z) = ∑_{X_ω = Z} (h S_k ⁅F', h⁆)_{ω_j} ⋯ (h S_k h)_{ω₀}`, `S_k = res F'_k⁻¹ ext`, and
  `perturbedPolymerKernelSym = (S'(Z) + S'_L(Z)) / 2`, FBM1's symmetrized propagators at complex
  data.
* `exists_perturbedPolymerKernelSym_spec`: with the constants of
  `exists_parametrix_blockedChamberDirac`, if `‖F' - F‖ ≤ v` and `‖R_k - F_aux‖ ≤ v` with
  `4 v C ℓ₁ ≤ 1/2`, `F'` has sup range
  `L ℓ₁` and `2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then `F'` is invertible, its right
  and left polymer propagators have `N(S'(Z)), N(S'_L(Z)) ≤ 2^(n+4) r^{K_c} C ℓ₁ / r^{#Z}` and add
  up to `F'⁻¹`, and the weakened right, left and symmetrized families have norm at most
  `2^(n+4) r^{K_c} C ℓ₁` for parameters `|t_□| ≤ r`: FBM1's (weakened-propagator-bound) for
  `S'(s)`, `S'_L(s)` and `S'^{sy}(s)` at complex data. The right family alone is
  `exists_perturbedPolymerKernel_spec`; both are proved here from the same constants.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1, Proposition 4.1, and §6.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

section Defs

variable {N K : ℕ} [NeZero N] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
  (R : (Fin (n + 1) → ZMod K) →
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **The left local operator of a perturbation** `F'` at the corner `k`, on the auxiliary torus,
with the auxiliary operators `R`: the columns of `F'` along the chart over the cutoff `h_k`, and
those of `R k` elsewhere (`Matrix.localOfRefCol`). At FBM1's data it is `R k`, the right local
operator (`perturbedLocalOperatorLeft_chartBlockedChamberDiracC`,
`perturbedLocalOperatorLeft_chartPenalizedOperatorC`). -/
def perturbedLocalOperatorLeft (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  localOfRefCol (chartRows s N (L * ℓ₁) J sc k)
    ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F' *
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix)
    (R k)

/-- **The left local piece** `h_k S_k h_k`, `S_k = res F'_k⁻¹ ext` with the left local operator. -/
def perturbedParametrixPieceLeft (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
    (perturbedLocalOperatorLeft L ℓ₁ J sc R F' k) * cutoffMatrix sc k

/-- **The left defect** `h_k S_k ⁅F', h_k⁆` of a perturbation. -/
def perturbedParametrixDefectLeft (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
    (perturbedLocalOperatorLeft L ℓ₁ J sc R F' k) *
    ⁅F', cutoffMatrix (s := s) (N := N) sc k⁆

/-- **The left polymer propagator** `S'_L(Z)` of a perturbation: the left walks whose support
`X'_{ω₀} ∪ walkSupport X' ω` is `Z` (`Matrix.polymerKernelLeft`). -/
def perturbedPolymerKernelLeft [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernelLeft (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2)
    (perturbedParametrixPieceLeft L ℓ₁ J sc R F')
    (perturbedParametrixDefectLeft L ℓ₁ J sc R F') Z

/-- **The symmetrized polymer propagator** `S'^{sy}(Z) = (S'(Z) + S'_L(Z)) / 2` of a
perturbation (FBM1's `S^{sy}` off the real connections). -/
def perturbedPolymerKernelSym [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (1 / 2 : ℂ) • (perturbedPolymerKernel L ℓ₁ J sc R F' X' Z +
    perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z)

end Defs

/-- **The perturbation transported to the columns of the cutoff**: under the window condition
at the sup range `L ℓ₁` of `F` (FBM1's `M > 4 L`), the columns of `F` under the cutoff are columns
of the auxiliary operator along the chart (`exists_cornerChart_col_eq`), so the columns of the
cutoff of `F'^♯ - F_aux` are bounded by `F' - F` for `F'` of sup range `L ℓ₁`. -/
theorem weightedRowNorm_colRestrict_cornerChart_sub_le {N K : ℕ} [NeZero N]
    {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁] {k : Fin (n + 1) → ZMod K}
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ : IsTorusBlocks (L * ℓ₁) β) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (M : ℝ) (hNK : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hsupp : ∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) :
    weightedRowNorm (expWeight ϑ (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (colRestrict (chartRows s N (L * ℓ₁) J sc k)
        ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F' *
          (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix -
            chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c)) ≤
      weightedRowNorm (expWeight ϑ (fun x x' : ((Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
        (F' - blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
          (blockMean (fun v ↦ β v.1) φL) c) := by
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  have hJJ := Nat.mul_le_mul_left (L * ℓ₁) (Nat.le_add_right J 1)
  refine weightedRowNorm_colRestrict_transport_sub_le _ F' _ _ (fun y hy ↦ ?_) ?_
  · rw [mem_chartRows] at hy
    have hyb : cornerChart (s := s) (N := N) (L * ℓ₁) J sc k y =
        some (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) :=
      chartPEquiv_apply_of_mem hy.1
    obtain ⟨y', hy', hcol⟩ := exists_cornerChart_col_eq γ w ρ hp hβ hβ₁ M hNK
      hE hwin u Γ φ₁' φL c
      (b := chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) hy.2
    obtain rfl : y' = y := (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).inj hy' hyb
    exact ⟨_, hyb, hcol⟩
  · intro x y hy a b hxa hyb hne
    rw [mem_chartRows] at hy
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hxa
    obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hyb
    have hrange : ZMod.torusSupDist
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y).1.1
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x).1.1 ≤ L * ℓ₁ := by
      rw [ZMod.torusSupDist_comm]
      by_cases hF' : F' (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) = 0
      · exact torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u
          (Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
          (fun x ↦ hβ.exists_photonCube hLℓ0 hp x) (fun _ _ h' ↦ hβ.nest hβ₁ h') Γ φ₁' φL c
          (a := chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
          (e := chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y)
          fun h ↦ hne (by rw [Matrix.sub_apply, hF', h, sub_zero])
      · exact hsupp _ _ hF'
    have hd := torusDist_le_torusDist_chartSite (ZMod.torusCast_single N)
      (R := L * ℓ₁) (by omega) hN (by omega)
      (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hy.1 hy.2) hxW
      hrange
    rw [torusDist_comm y.1.1, torusDist_comm (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k y.1.1)]
      at hd
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left hd hϑ

/-- **The walk expansions of a perturbation from local data** (FBM1 Proposition 4.1 off the real
connections, constant-explicit form of `exists_perturbedPolymerKernelSym_spec`): the conclusions
of `exists_perturbedPolymerKernelSym_spec` hold at any constants `(ϑ, C, C_C)` at which the
operators `F_aux = chartBlockedChamberDirac` of the auxiliary tori are invertible with
`‖F_aux⁻¹‖ ≤ 2 C ℓ₁` and the commutators `⁅h_k, F⁆` are at most `C_C / s` (the local conclusions
of `exists_parametrix_blockedChamberDirac`, also exported by
`exists_holderParametrix_blockedChamberDirac`). -/
theorem perturbedPolymerKernelSym_spec_of_local (L : ℕ) [NeZero L] {ϑ C CC : ℝ} (hϑ : 0 < ϑ)
    (hC : 0 ≤ C) (hCC : 0 ≤ CC) {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] {N : ℕ}
    [NeZero N] {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {ℓ₁ : ℕ} [NeZero ℓ₁]
    {β : (Fin (n + 1) → ZMod N) → B} (hβt : IsTorusBlocks (L * ℓ₁) β)
    {β₁ : (Fin (n + 1) → ZMod N) → B₁} (hβ₁t : IsTorusBlocks ℓ₁ β₁) (Γ : Matrix s s ℂ)
    (c : Bool × Bool → ℂ) (m : ℝ) {J sc K : ℕ} [NeZero K] (hNK : sc * K = N) (hK : 2 ≤ K)
    (hsc : 4 * (L * ℓ₁) < sc) (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hwin : 3 * sc + 4 * (L * ℓ₁) + 3 ≤ 4 * (L * ℓ₁ * J))
    {κ' : Type} [Fintype κ'] [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') {Kc : ℕ} (hX' : ∀ k, #(X' k) ≤ Kc) {r : ℝ}
    (hr : 1 ≤ r) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (hloc : ∀ k : Fin (n + 1) → ZMod K, IsUnit (chartBlockedChamberDirac γ w ρ L ℓ₁
          (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (Ring.inverse (chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u
            Γ φ₁' φL c)) : ℝ) ≤ 2 * (C * ℓ₁))
    (hcomm : ∀ k : Fin (n + 1) → ZMod K, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          ⁅cutoffMatrix (s := s) (N := N) sc k,
            blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c⁆ : ℝ) ≤
          CC / sc)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {v : ℝ}
    (hV : (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hR : ∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) ×
            s ↦ torusDist x.1.1 x'.1.1))
          (R k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i) J sc k u Γ φ₁' φL c) :
            ℝ) ≤ v)
    (hsupp : ∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁)
    (hvG : 2 * v * (2 * (C * ℓ₁)) ≤ 1 / 2)
    (hrq : (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2) :
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ J sc R F' k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ J sc R F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤
            2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ J sc R F' k).map (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ J sc R F' X' Z) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ',
          perturbedPolymerKernel L ℓ₁ J sc R F' X' Z =
        Ring.inverse F' ∧
      ∑ Z : Finset κ',
          perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z =
        Ring.inverse F' ∧
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (perturbedPolymerKernel L ℓ₁ J sc R F' X') t) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (perturbedPolymerKernelLeft L ℓ₁ J sc R F' X') t) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (perturbedPolymerKernelSym L ℓ₁ J sc R F' X') t) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) := by
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by omega
  have hR4 : 4 * ((L * ℓ₁ : ℕ) : ℝ) ≤ sc := by exact_mod_cast hsc.le
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set F := blockedChamberDirac γ w ρ p Mm u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
    (blockMean (fun v ↦ β v.1) φL) c with hFdef
  set f : (Fin (n + 1) → ZMod K) → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  set A' := fun k : Fin (n + 1) → ZMod K ↦
    chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c with hA'def
  set π := fun k : Fin (n + 1) → ZMod K ↦ cornerChart (s := s) (N := N) (L * ℓ₁) J sc k with hπdef
  set Sa := fun k : Fin (n + 1) → ZMod K ↦ chartRows s N (L * ℓ₁) J sc k with hSadef
  set ω' := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hω'def
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hJJ := Nat.mul_le_mul_left (L * ℓ₁) (Nat.le_add_right J 1)
  have hSk : ∀ k a, f k a ≠ 0 → ∃ x ∈ Sa k, π k x = some a := fun k a ha ↦
    exists_mem_chartRows_cornerChart_eq_some hNK hE (R := 0) (by omega) ha
  have hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y :=
    fun k x y a b hx hy ↦ expWeight_le_of_cornerChart hϑℓ hx hy
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hV
  have hVF : weightedRowNorm ω (F' - F) ≤ v.toNNReal := by
    rw [Real.le_toNNReal_iff_coe_le hv0]
    exact hV
  have hRk : ∀ k, weightedRowNorm ω' (R k - A' k) ≤ v.toNNReal := fun k ↦
    (Real.le_toNNReal_iff_coe_le hv0).2 (hR k)
  have hVk : ∀ k, weightedRowNorm ω' (localOfRef (Sa k)
      ((π k).toMatrix * F' * (π k).symm.toMatrix) (R k) - A' k) ≤ v.toNNReal := fun k ↦
    weightedRowNorm_localOfRef_sub_le ((weightedRowNorm_rowRestrict_cornerChart_sub_le γ w ρ hp
      hβt hβ₁t Mm hNK hE (by omega) (by omega) u Γ φ₁' φL c hϑℓ F' hsupp).trans hVF) (hRk k)
  have hVkL : ∀ k, weightedRowNorm ω' (localOfRefCol (Sa k)
      ((π k).toMatrix * F' * (π k).symm.toMatrix) (R k) - A' k) ≤ v.toNNReal + v.toNNReal :=
    fun k ↦ weightedRowNorm_localOfRefCol_sub_le ((weightedRowNorm_colRestrict_cornerChart_sub_le
      γ w ρ hp hβt hβ₁t Mm hNK hE hwin u Γ φ₁' φL c hϑℓ F' hsupp).trans hVF) (hRk k)
  have hCℓ : 0 ≤ C * ℓ₁ := mul_nonneg hC (Nat.cast_nonneg _)
  have hRG : ∀ k, weightedRowNorm ω' (Ring.inverse (A' k)) ≤ (2 * (C * ℓ₁)).toNNReal := fun k ↦
    (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hloc k).2
  have hvGL : (v.toNNReal + v.toNNReal) * (2 * (C * ℓ₁)).toNNReal ≤ 1 / 2 := by
    rw [← Real.toNNReal_add hv0 hv0, ← Real.toNNReal_mul (by positivity), ← Real.toNNReal_one,
      ← Real.toNNReal_ofNat 2, ← Real.toNNReal_div zero_le_one]
    exact Real.toNNReal_le_toNNReal (by linarith)
  have hvG' : v.toNNReal * (2 * (C * ℓ₁)).toNNReal ≤ 1 / 2 :=
    le_trans (mul_le_mul_of_nonneg_right le_add_self zero_le) hvGL
  -- the commutators
  have hlieV : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F' - F⁆ ≤ v.toNNReal := fun k ↦ by
    refine (weightedRowNorm_lie_diagonal_le (fun _ x ↦ mul_comm _ x) (ε := 1) fun a b _ ↦ ?_).trans
      ?_
    · rw [← NNReal.coe_le_coe, coe_nnnorm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, NNReal.coe_one, abs_le]
      have h0a := cosCubePartition_nonneg sc k a.1.1
      have h1a := cosCubePartition_le_one sc k a.1.1
      have h0b := cosCubePartition_nonneg sc k b.1.1
      have h1b := cosCubePartition_le_one sc k b.1.1
      simp only [hfdef]
      constructor <;> linarith
    · rw [one_mul]
      exact hVF
  have hcF : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal := fun k ↦
    (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hcomm k)
  have hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F'⁆ ≤ (CC / sc + v).toNNReal :=
    fun k ↦ by
      have hsplit : ⁅cutoffDiagonal (f k), F'⁆ = ⁅cutoffDiagonal (f k), F⁆ +
          ⁅cutoffDiagonal (f k), F' - F⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul]
        abel
      rw [hsplit]
      refine weightedRowNorm_add_le.trans ((add_le_add (hcF k) (hlieV k)).trans (le_of_eq ?_))
      rw [← Real.toNNReal_add (by positivity) hv0]
  have hcL : ∀ k, weightedRowNorm ω ⁅F', cutoffDiagonal (f k)⁆ ≤ (CC / sc + v).toNNReal :=
    fun k ↦ by
      have e : ⁅F', cutoffDiagonal (f k)⁆ = -⁅cutoffDiagonal (f k), F'⁆ := by
        rw [Ring.lie_def, Ring.lie_def, neg_sub]
      rw [e, weightedRowNorm_neg]
      exact hc k
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        ZMod.torusSupDist a.1.1 y ≤ L * ℓ₁ → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hy μ
  have hNP : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, f k a = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    exact ⟨S, hS, fun k hk ↦ hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)⟩
  have hNT : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, ∀ e, ⁅cutoffDiagonal (f k), F'⁆ a e = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    refine ⟨S, hS, fun k hk e ↦ ?_⟩
    rw [cutoffDiagonal, lie_diagonal_apply]
    by_cases hae : F' a e = 0
    · simp [hae]
    · have h1 : f k a = 0 := hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
      have h2 : f k e = 0 := hS0 k hk e.1.1 (hsupp a e hae)
      simp [h1, h2]
  have hsuppω : ∀ ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)),
      #(X' (ω'.2 0) ∪ walkSupport X' ω'.2) ≤ Kc * (ω'.1 + 1) := fun ω' ↦ by
    refine (card_union_le _ _).trans ?_
    have := card_walkSupport_le hX' ω'.2
    have := hX' (ω'.2 0)
    nlinarith
  have hr' : (1 : ℝ≥0) ≤ r.toNNReal := by
    rw [← Real.toNNReal_one]
    exact Real.toNNReal_le_toNNReal hr
  have hr0 : 0 ≤ r := by linarith
  have hcv : 0 ≤ CC / sc + v := by positivity
  have hrq' : r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc + v).toNNReal *
      (2 * (2 * (C * ℓ₁)).toNNReal))) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ hcv, Real.coe_toNNReal _ (by positivity)]
    calc r ^ Kc * (2 ^ (n + 1) * ((CC / sc + v) * (2 * (2 * (C * ℓ₁)))))
        = (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
  have hpq : r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc + v).toNNReal *
      (2 * (2 * (C * ℓ₁)).toNNReal))) < 1 := hrq'.trans_lt (by norm_num)
  obtain ⟨hlocU, -, hPm, hTm⟩ := parametrix_of_localOfRef_chart hωm hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVk hvG' hc hNP hNT
  obtain ⟨hU, hbound, hsum⟩ := polymerKernel_of_localOfRef_chart hωm hω0 hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVk hvG' hc hNP hNT
    (supp := fun ω' ↦ X' (ω'.2 0) ∪ walkSupport X' ω'.2) hsuppω hr' hrq'
  obtain ⟨hlocUL, -, hPmL, hTmL⟩ := parametrixLeft_of_localOfRefCol_chart hωm hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVkL hvGL hcL hNP
  obtain ⟨-, hboundL, hsumL⟩ := polymerKernelLeft_of_localOfRefCol_chart hωm hω0 hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVkL hvGL hcL hNP
    (supp := fun ω' ↦ X' (ω'.2 0) ∪ walkSupport X' ω'.2) hsuppω hr' hrq'
  -- the polymer bound in real form
  have hpoly : ∀ (Z : Finset κ') (X : ℝ≥0),
      X ≤ 2 * r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * (2 * (2 * (C * ℓ₁)).toNNReal)) /
        r.toNNReal ^ #Z → (X : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z := fun Z X hX ↦ by
    refine (NNReal.coe_le_coe.2 hX).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (by positivity)]
    ring
  -- the weakened bound in real form
  have hweak : ∀ X : ℝ≥0,
      X ≤ r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * (2 * (2 * (C * ℓ₁)).toNNReal)) /
        (1 - r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc + v).toNNReal *
          (2 * (2 * (C * ℓ₁)).toNNReal)))) → (X : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) :=
    fun X hX ↦ by
    have hden : (1 : ℝ) / 2 ≤ ((1 - r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) *
        ((CC / sc + v).toNNReal * (2 * (2 * (C * ℓ₁)).toNNReal))) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_sub hpq.le]
      have := NNReal.coe_le_coe.2 hrq'
      push_cast at this ⊢
      linarith
    refine (NNReal.coe_le_coe.2 hX).trans ?_
    rw [NNReal.coe_div, div_le_iff₀ (by linarith)]
    have hnum : ((r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * (2 * (2 * (C * ℓ₁)).toNNReal)) :
        ℝ≥0) : ℝ) = 2 ^ (n + 3) * r ^ Kc * (C * ℓ₁) := by
      push_cast
      rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (by positivity)]
      ring
    rw [hnum]
    calc (2 : ℝ) ^ (n + 3) * r ^ Kc * (C * ℓ₁) = 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) * (1 / 2) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)
  have hP1 : weightedRowNorm ω (∑ k, ((1 : Matrix _ _ ℂ) *
      perturbedParametrixPiece L ℓ₁ J sc R F' k).map (‖·‖)) ≤
      (2 ^ (n + 1) : ℕ) * (2 * (2 * (C * ℓ₁)).toNNReal) := by
    simp only [Matrix.one_mul]
    exact hPm
  have hcvn : 0 ≤ CC / sc + v := by positivity
  refine ⟨hU, fun k ↦ (hlocU k).1, fun k ↦ (hlocUL k).1, ?_, ?_, ?_, ?_,
    fun Z ↦ ⟨hpoly Z _ (hbound Z), hpoly Z _ (hboundL Z)⟩, hsum, hsumL, fun t ht ↦ ?_⟩
  · refine (NNReal.coe_le_coe.2 hPm).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  · refine (NNReal.coe_le_coe.2 hTm).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hcvn, Real.coe_toNNReal _ (by positivity)]
    ring
  · refine (NNReal.coe_le_coe.2 hPmL).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  · refine (NNReal.coe_le_coe.2 hTmL).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hcvn, Real.coe_toNNReal _ (by positivity)]
    ring
  have hs : ∀ a, ‖t a‖₊ ≤ r.toNNReal := fun a ↦ by
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hr0]
    exact ht a
  have hR := hweak _ (weightedRowNorm_weakenedSum_polymerKernel_le hω0 hωm hsuppω 1 _ _ hP1 hTm
    hr' hpq hs)
  have hL := hweak _ (weightedRowNorm_weakenedSum_polymerKernelLeft_le hω0 hωm hsuppω _ _ hPmL
    hTmL hr' hpq hs)
  refine ⟨hR, hL, ?_⟩
  have hsym : weakenedSum (perturbedPolymerKernelSym L ℓ₁ J sc R F' X') t = (1 / 2 : ℂ) •
      (weakenedSum (perturbedPolymerKernel L ℓ₁ J sc R F' X') t +
        weakenedSum (perturbedPolymerKernelLeft L ℓ₁ J sc R F' X') t) := by
    rw [show perturbedPolymerKernelSym L ℓ₁ J sc R F' X' = fun Z ↦
      (1 / 2 : ℂ) • (perturbedPolymerKernel L ℓ₁ J sc R F' X' Z +
        perturbedPolymerKernelLeft L ℓ₁ J sc R F' X' Z) from rfl,
      weakenedSum_smul, weakenedSum_add]
  rw [hsym]
  refine (NNReal.coe_le_coe.2 ((weightedRowNorm_smul_le _ _ _).trans
    (mul_le_mul_of_nonneg_left weightedRowNorm_add_le zero_le))).trans ?_
  push_cast
  have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hR' : (weightedRowNorm ω (weakenedSum (perturbedPolymerKernel L ℓ₁ J sc R F' X') t) : ℝ) ≤
    2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) := hR
  have hL' : (weightedRowNorm ω (weakenedSum (perturbedPolymerKernelLeft L ℓ₁ J sc R F'
      X') t) : ℝ) ≤
    2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) := hL
  rw [h2]
  linarith

/-- **The right, left and symmetrized walk expansions of a perturbation of the blocked chamber
operator** (FBM1 Proposition 4.1 off the real connections). In the setting of
`exists_perturbedPolymerKernel_spec` (with the constants of
`exists_parametrix_blockedChamberDirac`), with FBM1's `4 L ℓ₁ < s` and
`4 v C ℓ₁ ≤ 1/2`: `F'` is invertible, its right and left polymer propagators obey
`N(S'(Z)), N(S'_L(Z)) ≤ 2^(n+4) r^{K_c} C ℓ₁ / r^{#Z}`, both add up to `F'⁻¹`, and for parameters
`|t_□| ≤ r` the weakened right, left and symmetrized families have norm at most
`2^(n+4) r^{K_c} C ℓ₁`. -/
theorem exists_perturbedPolymerKernelSym_spec (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ₁' v : ℂ) -
            (φ₁ v * g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      (∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φL v : ℂ) -
            (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v →
      ∀ (R : (Fin (n + 1) → ZMod K) →
        Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s)
          (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s) ℂ),
      (∀ k, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) (3 * (sc / (L * ℓ₁)) / 2))) ×
            SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
          (R k - chartBlockedChamberDirac γ w ρ L ℓ₁ (m + ρ / 2 * ∑ i, w i)
            (3 * (sc / (L * ℓ₁)) / 2) sc k u Γ φ₁' φL c) : ℝ) ≤ v) →
      (∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) →
      2 * v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k)) ∧
      (∀ k, IsUnit (perturbedLocalOperatorLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map (‖·‖)) : ℝ)
            ≤
              2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPieceLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefectLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map
              (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X' Z) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X' Z) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ',
          perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X' Z =
        Ring.inverse F' ∧
      ∑ Z : Finset κ',
          perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X' Z =
        Ring.inverse F' ∧
      ∀ t : κ' → ℂ, (∀ a, ‖t a‖ ≤ r) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X') t) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (perturbedPolymerKernelLeft L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F'
              X') t) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (weakenedSum (perturbedPolymerKernelSym L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F'
              X') t) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u
      φ₁' φL g δ
    hδ hu hφ₁ hφL hsmall F' v hV R hR hsupp hvG hrq ↦ ?_⟩
  obtain ⟨hloc, hcomm, -, -, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  exact perturbedPolymerKernelSym_spec_of_local γ w ρ L hϑ hC hCC hp hβt hβ₁t Γ c m hNK hK hsc
    ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
    (window_of_four_mul_lt hdvd hodd hsc) X' hX' hr u φ₁' φL
    (fun k ↦ ⟨(hloc k).1, (hloc k).2.1⟩) hcomm F' hV R hR hsupp hvG hrq

end AffineSignedPerm
