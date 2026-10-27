/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.RowPerturbation

/-!
# The walk expansion of a perturbed blocked chamber operator

FBM1 §4.1 (`prop:weakened-polymer-propagators`) at data off the real `U(1)` connections: the walk
expansion of the blocked chamber operator `F` of `Model/ChamberDirac/BlockedParametrix` carries
over to any operator `F'` close to `F` in the weighted row norm and of the same range. This is
the step from the real connections, where `exists_parametrix_blockedChamberDirac` constructs the
local inverses, to complex connections and complex block phases (FBM1's analytic continuation in
the connection), where the chamber Dirac matrix `chamberDiracC` has no pure-gauge local
continuation.

## Main results

* `perturbedLocalOperator`: the local operator `F'_k = F_k + 1_{supp h_k} (F' - F_k)` of `F'` at
  the corner `k`, with `F_k` the pure-gauge local operator of `F` (`localBlockedChamberDirac`)
  as reference (`Matrix.localOfRef`); `perturbedParametrixPiece`,
  `perturbedParametrixDefect` and `perturbedPolymerKernel` are the local pieces
  `h_k F'_k⁻¹ h_k`, the defects `⁅h_k, F'⁆ F'_k⁻¹ h_k` and the polymer propagators `S'(Z)`.
* `exists_perturbedPolymerKernel_spec`: with the constants of
  `exists_parametrix_blockedChamberDirac`, if `‖F' - F‖ ≤ v` with `2 v C ℓ₁ ≤ 1/2`, `F'` has
  range `(n + 1) L ℓ₁`, and `2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then `F'` and its local
  operators are invertible, the majorants of the pieces and of the defects are at most
  `2^(n+3) C ℓ₁` and `2^(n+3) (C_C / s + v) C ℓ₁`, `N(S'(Z)) ≤ 2^(n+4) r^{K_c} C ℓ₁ / r^{#Z}`,
  and `∑_Z S'(Z) = F'⁻¹`.

The rows of `F` and `F_k` agree on the support of `h_k`
(`localBlockedChamberDirac_row_eq`), so `F'_k - F_k` is the restriction of `F' - F` to those rows;
the commutator `⁅h_k, F'⁆ = ⁅h_k, F⁆ + ⁅h_k, F' - F⁆` gains the bound `v` of the second term
(`0 ≤ h_k ≤ 1`). The rest is `Matrix.parametrix_of_rowRestrict` and
`Matrix.polymerKernel_of_rowRestrict`.

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1, Proposition 4.1, and §6
  (the analytic continuation in the connection).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-! ### The local operators of a perturbation -/

section Defs

variable {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B B₁ : Type*}
  [DecidableEq B] [DecidableEq B₁] (β : (Fin (n + 1) → ZMod N) → B)
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) (sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
  (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (Γ : Matrix s s ℂ)
  (φ₁' φ₁ φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
  (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)

/-- **The local operator of a perturbation** `F'` at the corner `k`: the rows of `F'` on the
support of the cutoff `h_k`, and those of the pure-gauge local operator
`F_k = localBlockedChamberDirac` elsewhere (`Matrix.localOfRef`). -/
def perturbedLocalOperator (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  localOfRef ({a | cosCubePartition sc k a.1.1 ≠ 0} : Finset _) F'
    (localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1) (fun v ↦ β₁ v.1) M (nbhdCube sc k) u (g k)
      Γ φ₁' φ₁ φL c)

/-- **The local piece** `h_k F'_k⁻¹ h_k` of the parametrix of a perturbation. -/
def perturbedParametrixPiece (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k *
    Ring.inverse (perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c F' k) *
    cutoffMatrix sc k

/-- **The defect** `⁅h_k, F'⁆ F'_k⁻¹ h_k` of the parametrix of a perturbation. -/
def perturbedParametrixDefect (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  ⁅cutoffMatrix (s := s) (N := N) sc k, F'⁆ *
    Ring.inverse (perturbedLocalOperator γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c F' k) *
    cutoffMatrix sc k

/-- **The polymer propagator** `S'(Z)` of a perturbation: the walks of its parametrix whose
support `X'_{ω₀} ∪ walkSupport X' ω` is `Z` (`Matrix.polymerKernel`). -/
def perturbedPolymerKernel [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (perturbedParametrixPiece γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c F')
    (perturbedParametrixDefect γ w ρ p β β₁ M sc u g Γ φ₁' φ₁ φL c F') Z

end Defs

/-! ### The walk expansion -/

/-- **The walk expansion of a perturbation of the blocked chamber operator** (FBM1 Proposition
4.1 off the real connections). In the setting of `exists_parametrix_blockedChamberDirac` (with
its constants), let `F'` be within `v` of the blocked operator `F` in the weighted row norm and
of range `(n + 1) L ℓ₁`. If `2 v C ℓ₁ ≤ 1/2` and `2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then
`F'` and its local operators are invertible, the majorants of its local pieces and defects are
at most `2^(n+3) C ℓ₁` and
`2^(n+3) (C_C / s + v) C ℓ₁`, its polymer propagators obey
`N(S'(Z)) ≤ 2^(n+4) r^{K_c} C ℓ₁ / r^{#Z}`, and they add up to `F'⁻¹`. -/
theorem exists_perturbedPolymerKernel_spec (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle),
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → 2 ≤ K → 4 * ((n + 1) * (L * ℓ₁)) ≤ sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
        (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, nbhdCube sc k x →
        ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φ₁' v : ℂ) - (φ₁ v * g k v.1 : Circle)‖ ≤ δ) →
      (∀ k (v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))),
        nbhdCube sc k v.1 →
        ‖(φL v : ℂ) - g k v.1‖ ≤ δ) →
      CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (v : ℝ),
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (F' - blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c) : ℝ) ≤ v →
      (∀ x e, F' x e ≠ 0 → torusDist x.1.1 e.1.1 ≤ (n + 1) * (L * ℓ₁)) →
      v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c
        F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c
            F' k).map (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁
            φL c F' k).map (‖·‖)) : ℝ) ≤ 2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c F' X'
            Z) : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ',
          perturbedPolymerKernel γ w ρ p β β₁ (m + ρ / 2 * ∑ i, w i) sc u g Γ φ₁' φ₁ φL c F' X' Z =
        Ring.inverse F' := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hK hsc κ' _ _ X' Kc hX' r hr u φ₁' φL g δ
    hδ hu hφ₁ hφL hsmall F' v hV hsupp hvG hrq ↦ ?_⟩
  obtain ⟨hloc, hcomm, -, -, -⟩ := hcore N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hK hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hLℓ : 1 ≤ L * ℓ₁ := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (NeZero.ne L) (NeZero.ne ℓ₁))
  have hsc0 : 0 < sc := by
    have : 1 ≤ (n + 1) * (L * ℓ₁) := Nat.one_le_iff_ne_zero.2 (mul_ne_zero (by omega) (by omega))
    omega
  set R : ℝ := ((n : ℝ) + 1) * ((L * ℓ₁ : ℕ) : ℝ) with hRdef
  have hR4 : 4 * R ≤ sc := by
    rw [hRdef]
    exact_mod_cast hsc
  have hR1 : (1 : ℝ) ≤ R := by
    rw [hRdef]
    have : (1 : ℝ) ≤ ((L * ℓ₁ : ℕ) : ℝ) := by exact_mod_cast hLℓ
    nlinarith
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
  set Fk := fun k : Fin (n + 1) → ZMod K ↦ localBlockedChamberDirac p γ w ρ (fun v ↦ β v.1)
    (fun v ↦ β₁ v.1) Mm (nbhdCube sc k) u (g k) Γ φ₁' φ₁ φL c with hFkdef
  set f : (Fin (n + 1) → ZMod K) → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  set Sk := fun k : Fin (n + 1) → ZMod K ↦
    univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ f k a ≠ 0
    with hSkdef
  have hcut : ∀ k, cutoffMatrix (s := s) (N := N) sc k = cutoffDiagonal (f k) := fun k ↦ rfl
  -- rows of `F` and `F_k` agree under the cutoff
  have hrow : ∀ k a b, f k a ≠ 0 → F a b = Fk k a b := fun k a b ha ↦
    localBlockedChamberDirac_row_eq p γ w ρ (fun v v' h ↦ hnest _ _ h) Mm Γ φ₁' φ₁ φL c _ u (g k) a
      (lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4
        (by rw [torusDist_self]; linarith))
      (fun μ ↦ lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4 (by
        rw [hp, torusDist_comm]
        have h1 := torusDist_add_single_le (a.1.1 - Pi.single μ 1) μ
        rw [sub_add_cancel] at h1
        linarith))
      (fun v hv ↦ lt_circleDist_of_cosCubePartition_ne_zero hsc0 ha hR4
        (torusDist_le_of_block_eq hp hβ hv.symm)) b
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hV
  have hVk : ∀ k, weightedRowNorm ω (rowRestrict (Sk k) (F' - Fk k)) ≤ v.toNNReal := fun k ↦ by
    have hre : rowRestrict (Sk k) (F' - Fk k) = rowRestrict (Sk k) (F' - F) := by
      ext a b
      simp only [rowRestrict_apply, hSkdef, mem_filter, mem_univ, true_and, Matrix.sub_apply]
      split_ifs with ha
      · rw [hrow k a b ha]
      · rfl
    rw [hre, Real.le_toNNReal_iff_coe_le hv0]
    refine le_trans ?_ hV
    exact_mod_cast weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun a b ↦ by
      simp only [rowRestrict_apply]
      split_ifs <;> simp
  have hCℓ : 0 ≤ C * ℓ₁ := mul_nonneg hC (Nat.cast_nonneg _)
  have hRG : ∀ k, weightedRowNorm ω (Ring.inverse (Fk k)) ≤ (2 * (C * ℓ₁)).toNNReal := fun k ↦
    (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hloc k).2
  have hvG' : v.toNNReal * (2 * (C * ℓ₁)).toNNReal ≤ 1 / 2 := by
    rw [← Real.toNNReal_mul hv0, ← Real.toNNReal_one, ← Real.toNNReal_ofNat 2,
      ← Real.toNNReal_div zero_le_one]
    exact Real.toNNReal_le_toNNReal hvG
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
    · rw [one_mul, Real.le_toNNReal_iff_coe_le hv0]
      exact hV
  have hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F'⁆ ≤ (CC / sc + v).toNNReal :=
    fun k ↦ by
      have hsplit : ⁅cutoffDiagonal (f k), F'⁆ = ⁅cutoffDiagonal (f k), F⁆ +
          ⁅cutoffDiagonal (f k), F' - F⁆ := by
        simp only [Ring.lie_def, mul_sub, sub_mul]
        abel
      rw [hsplit]
      refine weightedRowNorm_add_le.trans ?_
      have h1 : weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal :=
        (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hcomm k)
      refine (add_le_add h1 (hlieV k)).trans (le_of_eq ?_)
      rw [← Real.toNNReal_add (by positivity) hv0]
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        torusDist a.1.1 y ≤ R → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    rw [torusDist_eq_sum_circleDist] at hy
    exact (single_le_sum (f := fun ν ↦ (circleDist (a.1.1 ν - y ν) : ℝ))
      (fun _ _ ↦ by positivity) (mem_univ μ)).trans hy
  have hNP : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, f k a = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    exact ⟨S, hS, fun k hk ↦ hS0 k hk a.1.1 (by rw [torusDist_self]; linarith)⟩
  have hNT : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, ∀ e, ⁅cutoffDiagonal (f k), F'⁆ a e = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    refine ⟨S, hS, fun k hk e ↦ ?_⟩
    rw [cutoffDiagonal, lie_diagonal_apply]
    by_cases hae : F' a e = 0
    · simp [hae]
    · have h1 : f k a = 0 := hS0 k hk a.1.1 (by rw [torusDist_self]; linarith)
      have h2 : f k e = 0 := hS0 k hk e.1.1 (by rw [hRdef]; push_cast; exact hsupp a e hae)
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
  have hrq' : r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc + v).toNNReal *
      (2 * (2 * (C * ℓ₁)).toNNReal))) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    have hr0 : 0 ≤ r := by linarith
    have hcv : 0 ≤ CC / sc + v := by positivity
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ hcv, Real.coe_toNNReal _ (by positivity)]
    calc r ^ Kc * (2 ^ (n + 1) * ((CC / sc + v) * (2 * (2 * (C * ℓ₁)))))
        = (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) := by ring
      _ ≤ 1 / 2 := hrq
  have hSk : ∀ k a, f k a ≠ 0 → a ∈ Sk k := fun k a ha ↦ by simp [hSkdef, ha]
  obtain ⟨hlocU, -, hPm, hTm⟩ := parametrix_of_rowRestrict hω0 hωm hωd f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' Fk (fun k ↦ (hloc k).1) hRG Sk
    hSk hVk hvG' hc hNP hNT
  obtain ⟨hU, -, hbound, hsum⟩ := polymerKernel_of_rowRestrict hω0 hωm hωd f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' Fk (fun k ↦ (hloc k).1) hRG Sk
    hSk hVk hvG' hc hNP hNT (supp := fun ω' ↦ X' (ω'.2 0) ∪ walkSupport X' ω'.2) hsuppω hr' hrq'
  have hr0 : 0 ≤ r := by linarith
  have hcv : 0 ≤ CC / sc + v := by positivity
  refine ⟨hU, fun k ↦ (hlocU k).1, ?_, ?_, fun Z ↦ ?_, hsum⟩
  · refine (NNReal.coe_le_coe.2 hPm).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    ring
  · refine (NNReal.coe_le_coe.2 hTm).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hcv, Real.coe_toNNReal _ (by positivity)]
    ring
  · refine (NNReal.coe_le_coe.2 (hbound Z)).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (by positivity)]
    ring

end AffineSignedPerm
