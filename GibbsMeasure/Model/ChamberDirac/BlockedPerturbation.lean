/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedPolymer

/-!
# The walk expansion of a perturbed blocked chamber operator

FBM1 §4.1 (`prop:weakened-polymer-propagators`) at data off the real `U(1)` connections, with the
local inverses `S_k = res F'_aux⁻¹ ext` of FBM1 §3.3 (`Model/ChamberDirac/BlockedLocalInverse`):
the walk expansion of the blocked chamber operator `F` carries over to any operator `F'` close to
`F` in the weighted row norm and of the same range. This is the step from the real connections,
where `exists_parametrix_blockedChamberDirac` constructs the local inverses, to complex
connections and complex block phases (FBM1's analytic continuation in the connection).

The local operator of `F'` at the corner `k` lives on the auxiliary torus of the corner: it has
the rows of `F'` (transported along the chart) over the cutoff `h_k` and those of an auxiliary
operator `R k` elsewhere (`Matrix.localOfRef`). At FBM1's data `R k` is the operator `F_y(A^W)` of
the folded data, whose rows there are those of `F'`, and the local operator is `R k` itself. The
rows of `F` under the cutoff are rows of the real auxiliary operator `F_aux` along the chart
(`exists_cornerChart_row_eq`), so the transported `F'_k - F_aux` is bounded by `F' - F`
(`Matrix.weightedRowNorm_rowRestrict_transport_sub_le`), and the local operator is within
`max (‖F' - F‖, ‖R k - F_aux‖)` of `F_aux` (`Matrix.weightedRowNorm_localOfRef_sub_le`).

## Main results

* `perturbedLocalOperator`, `perturbedParametrixPiece`, `perturbedParametrixDefect`,
  `perturbedPolymerKernel`: the local operator of `F'` with the auxiliary operators `R` on the
  auxiliary torus, the pieces `h_k S_k h_k`, the defects `⁅h_k, F'⁆ S_k h_k` and the polymer
  propagators `S'(Z)`.
* `exists_perturbedPolymerKernel_spec`: at the constants of
  `exists_parametrix_blockedChamberDirac`, if `‖F' - F‖ ≤ v` and `‖R k - F_aux‖ ≤ v` with
  `2 v C ℓ₁ ≤ 1/2`, `F'` has
  sup range `L ℓ₁`, and `2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then `F'` and its local
  operators are invertible, the majorants of the pieces and of the defects are at most
  `2^(n+3) C ℓ₁` and `2^(n+3) (C_C / s + v) C ℓ₁`, `N(S'(Z)) ≤ 2^(n+4) r^{K_c} C ℓ₁ / r^{#Z}`,
  and `∑_Z S'(Z) = F'⁻¹`.
* `perturbedLocalOperator_eq_of_chart`, `perturbedParametrixPiece_apply_eq_of_chart`,
  `perturbedParametrixDefect_apply_eq_of_chart`: the local operators, pieces and defects do not
  depend on the volume: two tori with corners of one residue mod `L ℓ₁`, the same auxiliary
  operators and data agreeing along the charts give the same entries (the input of CV1
  Proposition 5.2).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3, §4.1, Proposition 4.1, and §6
  (the analytic continuation in the connection).
* CV1: *Cover agreement and common tuning*, Proposition 5.2 (eq:rgcov-local-polymer-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### The local operators of a perturbation -/

section Defs

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The local operator of a perturbation** `F'` at the corner `k`, on the auxiliary torus, with
the auxiliary operators `R`: the rows of `F'` along the chart over the cutoff `h_k`, and those of
`R k` elsewhere. At FBM1's data, `R k = F_y(A^W)` already has the rows of `F'` there and the local
operator is `R k` (`Matrix.localOfRef_eq_self`). -/
def perturbedLocalOperator (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  localOfRef (chartRows s N (L * ℓ₁) J sc k)
    ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F' *
      (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix) (R k)

/-- **The local piece** `h_k S_k h_k`, `S_k = res F'_k⁻¹ ext`. -/
def perturbedParametrixPiece (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
    (perturbedLocalOperator L ℓ₁ J sc R F' k) * cutoffMatrix sc k

/-- **The defect** `⁅h_k, F'⁆ S_k h_k`. -/
def perturbedParametrixDefect (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  ⁅cutoffMatrix (s := s) (N := N) sc k, F'⁆ *
    chartInverse (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k)
    (perturbedLocalOperator L ℓ₁ J sc R F' k) * cutoffMatrix sc k

/-- **The polymer propagator** `S'(Z)`: the walks whose support `X'_{ω₀} ∪ walkSupport X' ω` is
`Z` (`Matrix.polymerKernel`). -/
def perturbedPolymerKernel [NeZero K] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] (J sc : ℕ)
    (R : (Fin (n + 1) → ZMod K) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (perturbedParametrixPiece L ℓ₁ J sc R F') (perturbedParametrixDefect L ℓ₁ J sc R F') Z

end Defs

/-! ### The perturbations along the charts -/

section Transport

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {L ℓ₁ J sc : ℕ} [NeZero L]
  [NeZero ℓ₁] {k : Fin (n + 1) → ZMod K}

/-- **The perturbation transported to the rows of the cutoff** (the step of FBM1 §4.1 from `F` to
`F'`): the rows of `F` under the cutoff are rows of the auxiliary operator along the chart, and
short distances from those rows do not grow along it, so the rows of the cutoff of
`F'^♯ - F_aux` are bounded by `F' - F` for `F'` of sup range `L ℓ₁` (that of `F`). -/
theorem weightedRowNorm_rowRestrict_cornerChart_sub_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {B B₁ : Type*} [DecidableEq B]
    [DecidableEq B₁] {β : (Fin (n + 1) → ZMod N) → B} {β₁ : (Fin (n + 1) → ZMod N) → B₁}
    (hβ : IsTorusBlocks (L * ℓ₁) β) (hβ₁ : IsTorusBlocks ℓ₁ β₁) (M : ℝ) (hNK : sc * K = N)
    (hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N)
    (hNR : 3 * sc + 4 * (L * ℓ₁) + 4 * (L * ℓ₁ * (J + 1)) ≤ 4 * N)
    (hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * J))
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (φ₁' φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) (c : Bool × Bool → ℂ)
    {ϑ : ℝ} (hϑ : 0 ≤ ϑ)
    (F' : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hsupp : ∀ x e, F' x e ≠ 0 → ZMod.torusSupDist x.1.1 e.1.1 ≤ L * ℓ₁) :
    weightedRowNorm (expWeight ϑ (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (rowRestrict (chartRows s N (L * ℓ₁) J sc k)
        ((cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).toMatrix * F' *
          (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).symm.toMatrix -
            chartBlockedChamberDirac γ w ρ L ℓ₁ M J sc k u Γ φ₁' φL c)) ≤
      weightedRowNorm (expWeight ϑ (fun x x' : ((Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
        (F' - blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) (blockMean (fun v ↦ β₁ v.1) φ₁')
          (blockMean (fun v ↦ β v.1) φL) c) := by
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hN : chartWidth (L * ℓ₁) J ≤ N := by have := chartWidth_add_eq (L * ℓ₁) J; omega
  refine weightedRowNorm_rowRestrict_transport_sub_le _ F' _ _ (fun x hx ↦ ?_) ?_
  · rw [mem_chartRows] at hx
    have hxa : cornerChart (s := s) (N := N) (L * ℓ₁) J sc k x =
        some (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) :=
      chartPEquiv_apply_of_mem hx.1
    obtain ⟨x', hx', hrow⟩ := exists_cornerChart_row_eq γ w ρ hp hβ hβ₁ M hNK (J := J)
      hE (R := 0) (by omega) u Γ φ₁' φL c
      (a := chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x) hx.2
    obtain rfl : x' = x := (cornerChart (s := s) (N := N) (L * ℓ₁) J sc k).inj hx' hxa
    exact ⟨_, hxa, hrow⟩
  · intro x hx y a b hxa hyb hne
    rw [mem_chartRows] at hx
    obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hxa
    obtain ⟨hyW, rfl⟩ := chartPEquiv_eq_some_iff.1 hyb
    have hrange : ZMod.torusSupDist
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x).1.1
        (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y).1.1 ≤ L * ℓ₁ := by
      by_cases hF' : F' (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
          (chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y) = 0
      · exact torusSupDist_le_of_blockedChamberDirac_ne_zero hp γ w ρ M u
          (Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
          (fun x ↦ hβ.exists_photonCube hLℓ0 hp x) (fun _ _ h' ↦ hβ.nest hβ₁ h') Γ φ₁' φL c
          (a := chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) x)
          (e := chartIndex (chartSite (ZMod.torusCast N) (L * ℓ₁) J sc k) y)
          fun h ↦ hne (by rw [Matrix.sub_apply, hF', h, sub_zero])
      · exact hsupp _ _ hF'
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_torusDist_chartSite (ZMod.torusCast_single N)
      (R := L * ℓ₁) hwin hN (by omega)
        (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hx.1 hx.2) hyW
        hrange) hϑ

end Transport

/-! ### The walk expansion -/

section Spec

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The walk expansion of a perturbation with the local inverses of FBM1 §3.3** (FBM1
Proposition 4.1 off the real connections). In the setting of `exists_parametrix_blockedChamberDirac`
(aligned blocks, its constants), let `F'` be within `v` of the blocked operator `F` in the
weighted row norm and of sup range `L ℓ₁`, and let the auxiliary operators `R k` be within `v`
of the real ones `F_aux = chartBlockedChamberDirac`. If `2 v C ℓ₁ ≤ 1/2` and
`2^(n+3) r^{K_c} (C_C / s + v) C ℓ₁ ≤ 1/2`, then `F'` and its local operators on the auxiliary
tori are invertible, the majorants of its pieces and defects are at most `2^(n+3) C ℓ₁` and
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
      v * (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + v) * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit F' ∧
      (∀ k, IsUnit (perturbedLocalOperator L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k)) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixPiece L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map
            (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (C * ℓ₁) ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k, (perturbedParametrixDefect L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' k).map
            (‖·‖)) : ℝ) ≤
        2 ^ (n + 3) * (CC / sc + v) * (C * ℓ₁) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X' Z) : ℝ) ≤
        2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z) ∧
      ∑ Z : Finset κ',
          perturbedPolymerKernel L ℓ₁ (3 * (sc / (L * ℓ₁)) / 2) sc R F' X' Z =
        Ring.inverse F' := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hcore⟩ := exists_parametrix_blockedChamberDirac γ w ρ hn
    hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t φ₁ hL₁
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr u
      φ₁' φL g δ
    hδ hu hφ₁ hφL hsmall F' v hV R hR hsupp hvG hrq ↦ ?_⟩
  obtain ⟨hloc, hcomm, -, -, -⟩ := hcore N p hp ℓ₁ β hβt β₁ hβ₁t φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 sc K hNK hdvd hodd hN3 hsc u φ₁' φL g δ hδ hu hφ₁ hφL hsmall
  have hEq := two_mul_mul_three_mul_div_two_add_one hdvd hodd
  -- FBM1's window, as a variable
  generalize hJw : 3 * (sc / (L * ℓ₁)) / 2 = J at *
  have hE : 2 * (L * ℓ₁ * (J + 1)) ≤ N := hEq.trans_le hN3
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  have hLℓ0 : 0 < L * ℓ₁ := Nat.pos_of_ne_zero (NeZero.ne _)
  have hβ := fun x ↦ hβt.exists_photonCube hLℓ0 hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun x x' h ↦ hβt.nest hβ₁t h
  have hwin0 : 3 * sc + 4 * 0 + 3 ≤ 4 * (L * ℓ₁ * J) := by
    rw [← hJw]; exact window_three_mul_div_two hdvd hodd (R := 0) (by omega)
  have hwin : 3 * sc + 3 ≤ 4 * (L * ℓ₁ * J) := by simpa using hwin0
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
  have hcut : ∀ k, cutoffMatrix (s := s) (N := N) sc k = cutoffDiagonal (f k) := fun k ↦ rfl
  set A' := fun k : Fin (n + 1) → ZMod K ↦
    chartBlockedChamberDirac γ w ρ L ℓ₁ Mm J sc k u Γ φ₁' φL c with hA'def
  set π := fun k : Fin (n + 1) → ZMod K ↦ cornerChart (s := s) (N := N) (L * ℓ₁) J sc k with hπdef
  set Sa := fun k : Fin (n + 1) → ZMod K ↦ chartRows (s := s) N (L * ℓ₁) J sc k with hSadef
  set ω' := expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hω'def
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hSk : ∀ k a, f k a ≠ 0 → ∃ x ∈ Sa k, π k x = some a := fun k a ha ↦
    exists_mem_chartRows_cornerChart_eq_some hNK hE (R := 0) hwin0 ha
  have hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y :=
    fun k x y a b hx hy ↦ expWeight_le_of_cornerChart hϑℓ hx hy
  have hv0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hV
  have hVk : ∀ k, weightedRowNorm ω' (localOfRef (Sa k)
      ((π k).toMatrix * F' * (π k).symm.toMatrix) (R k) - A' k) ≤ v.toNNReal := fun k ↦
    weightedRowNorm_localOfRef_sub_le ((weightedRowNorm_rowRestrict_cornerChart_sub_le γ w ρ hp
      hβt hβ₁t Mm hNK hE (by omega) hwin u Γ φ₁' φL c hϑℓ F' hsupp).trans
        ((Real.le_toNNReal_iff_coe_le hv0).2 hV)) ((Real.le_toNNReal_iff_coe_le hv0).2 (hR k))
  have hCℓ : 0 ≤ C * ℓ₁ := mul_nonneg hC (Nat.cast_nonneg _)
  have hRG : ∀ k, weightedRowNorm ω' (Ring.inverse (A' k)) ≤ (2 * (C * ℓ₁)).toNNReal :=
    fun k ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hloc k).2.1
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
  obtain ⟨hlocU, -, hPm, hTm⟩ := parametrix_of_localOfRef_chart hωm hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVk hvG' hc hNP hNT
  obtain ⟨hU, hbound, hsum⟩ := polymerKernel_of_localOfRef_chart hωm hω0 hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F' π hπ R Sa hSk A'
    (fun k ↦ (hloc k).1) hRG hVk hvG' hc hNP hNT
    (supp := fun ω' ↦ X' (ω'.2 0) ∪ walkSupport X' ω'.2) hsuppω hr' hrq'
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

end Spec

/-! ### Volume independence of the local operators of a perturbation -/

section Volume

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {L ℓ₁ J sc : ℕ} [NeZero L] [NeZero ℓ₁]

/-- **The local operator of a perturbation depends only on the data along its chart**: for corners
of one residue mod `L ℓ₁` with the same auxiliary operator (at the real data,
`chartBlockedChamberDirac_eq_of_chart`), if the rows of `F'₁` and `F'₂` over the cutoff agree along
the charts on the window, the two local operators are equal. -/
theorem perturbedLocalOperator_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂} (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁)
    (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂) (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L
      * ℓ₁))
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₁ k₁ = R₂ k₂)
    (hF : ∀ x ∈ chartRows s N₁ (L * ℓ₁) J sc k₁, ∀ y, y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x) (chartIndex (chartSite
          (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x) (chartIndex (chartSite
            (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y)) :
    perturbedLocalOperator L ℓ₁ J sc R₁ F₁ k₁ =
      perturbedLocalOperator L ℓ₁ J sc R₂ F₂ k₂ := by
  have hW : ∀ y : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J),
      y ∈ chartWindow N₁ (L * ℓ₁) J ↔ y ∈ chartWindow N₂ (L * ℓ₁) J :=
    fun y ↦ mem_chartWindow_iff_of_le (by omega) (by omega) y
  have hrows := chartRows_eq_of_mod_eq s (J := J) (N₁ := N₁) (N₂ := N₂) (by omega) (by omega) hk
  unfold perturbedLocalOperator localOfRef
  rw [hR, hrows]
  congr 1
  ext x y
  rw [rowRestrict_apply, rowRestrict_apply]
  split_ifs with hx
  · rw [Matrix.sub_apply, Matrix.sub_apply, cornerChart, cornerChart,
      toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some _ F₁ (chartPEquiv_apply_of_mem
        ((hW _).2 ((mem_chartRows.1 hx).1))),
      toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some _ F₂ (chartPEquiv_apply_of_mem
        (mem_chartRows.1 hx).1),
      mul_toMatrix_symm_chartPEquiv_apply, mul_toMatrix_symm_chartPEquiv_apply]
    by_cases hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hy),
        ite_eq_left_of_eq_true _ _ (eq_true ((hW _).1 hy)), hF x (by rwa [hrows]) y hy]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hy),
        ite_eq_right_of_eq_false _ _ (eq_false (mt (hW _).2 hy))]
  · rfl

/-- **The local pieces do not depend on the volume** (an input of CV1 Proposition 5.2):
under the hypotheses of `perturbedLocalOperator_eq_of_chart`, the entries of `h_k S_k h_k` at two
chamber spinors over the window agree along the two charts. -/
theorem perturbedParametrixPiece_apply_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂} (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁)
    (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂) (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L
      * ℓ₁))
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₁ k₁ = R₂ k₂)
    (hF : ∀ x ∈ chartRows s N₁ (L * ℓ₁) J sc k₁, ∀ y, y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x) (chartIndex (chartSite
          (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x) (chartIndex (chartSite
            (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    perturbedParametrixPiece L ℓ₁ J sc R₁ F₁ k₁ (chartIndex (chartSite
        (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
      perturbedParametrixPiece L ℓ₁ J sc R₂ F₂ k₂ (chartIndex (chartSite
          (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ z : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J),
      z ∈ chartWindow N₁ (L * ℓ₁) J → z ∈ chartWindow N₂ (L * ℓ₁) J :=
    fun z hz ↦ (mem_chartWindow_iff_of_le (by omega) (by omega) z).1 hz
  have hcut : ∀ z, z ∈ chartWindow N₁ (L * ℓ₁) J →
      cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z) = cosCubePartition
          sc k₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ z) := fun z hz ↦ by
    rw [cosCubePartition_chartSite (by omega) hz, cosCubePartition_chartSite (by omega) (hW z hz),
      hoff]
  have hop := perturbedLocalOperator_eq_of_chart h₁ h₂ hk hR hF
  simp only [perturbedParametrixPiece, cutoffMatrix, mul_diagonal, diagonal_mul]
  rw [cornerChart, cornerChart,
    chartInverse_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem hx) (chartPEquiv_apply_of_mem hy),
    chartInverse_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem (hW _ hx))
      (chartPEquiv_apply_of_mem (hW _ hy)), hop]
  simp only [chartIndex]
  rw [hcut _ hx, hcut _ hy]


/-- **The defects do not depend on the volume** (an input of CV1 Proposition 5.2): under
the hypotheses of `perturbedLocalOperator_eq_of_chart`, if the entries of `F'₁` and `F'₂` at all
chamber spinors over the window agree along the charts, so do the entries of
`⁅h_k, F'⁆ S_k h_k` at two chamber spinors over the window. -/
theorem perturbedParametrixDefect_apply_eq_of_chart {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂]
    {k₁ : Fin (n + 1) → ZMod K₁} {k₂ : Fin (n + 1) → ZMod K₂} (h₁ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₁)
    (h₂ : 2 * (L * ℓ₁ * (J + 1)) ≤ N₂) (hk : ∀ ν, sc * (k₁ ν).val % (L * ℓ₁) = sc * (k₂ ν).val % (L
      * ℓ₁))
    {R₁ : (Fin (n + 1) → ZMod K₁) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {R₂ : (Fin (n + 1) → ZMod K₂) →
      Matrix (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₁ : Matrix (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1))) × s) ℂ}
    {F₂ : Matrix (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hR : R₁ k₁ = R₂ k₂)
    (hF : ∀ x y, x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J → y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J →
      F₁ (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x) (chartIndex (chartSite
          (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
        F₂ (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x) (chartIndex (chartSite
            (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y))
    {x y : ((Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) (hy : y.1.1 ∈ chartWindow N₁ (L * ℓ₁) J) :
    perturbedParametrixDefect L ℓ₁ J sc R₁ F₁ k₁ (chartIndex (chartSite
        (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁) y) =
      perturbedParametrixDefect L ℓ₁ J sc R₂ F₂ k₂ (chartIndex (chartSite
          (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂) y) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ z : Fin (n + 1) → ZMod (chartSide (L * ℓ₁) J),
      z ∈ chartWindow N₁ (L * ℓ₁) J ↔ z ∈ chartWindow N₂ (L * ℓ₁) J :=
    fun z ↦ mem_chartWindow_iff_of_le (by omega) (by omega) z
  have hcut : ∀ z, z ∈ chartWindow N₁ (L * ℓ₁) J →
      cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) (L * ℓ₁) J sc k₁ z) = cosCubePartition
          sc k₂ (chartSite (ZMod.torusCast N₂) (L * ℓ₁) J sc k₂ z) := fun z hz ↦ by
    rw [cosCubePartition_chartSite (by omega) hz,
      cosCubePartition_chartSite (by omega) ((hW z).1 hz), hoff]
  have hop := perturbedLocalOperator_eq_of_chart h₁ h₂ hk hR
    fun x' hx' y' hy' ↦ hF x' y' (mem_chartRows.1 hx').1 hy'
  simp only [perturbedParametrixDefect, cutoffMatrix, mul_diagonal]
  rw [cornerChart, cornerChart,
    mul_chartInverse_apply_of_eq_some _ _ _ _ (chartPEquiv_apply_of_mem hy),
    mul_chartInverse_apply_of_eq_some _ _ _ _ (chartPEquiv_apply_of_mem ((hW _).1 hy)), hop]
  simp only [chartIndex] at hcut ⊢
  rw [hcut _ hy]
  congr 1
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [mul_toMatrix_symm_chartPEquiv_apply, mul_toMatrix_symm_chartPEquiv_apply]
  by_cases hz : z.1.1 ∈ chartWindow N₁ (L * ℓ₁) J
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
      ite_eq_left_of_eq_true _ _ (eq_true ((hW _).1 hz)), lie_diagonal_apply, lie_diagonal_apply]
    have := hF x z hx hz
    simp only [chartIndex] at this ⊢
    rw [this, hcut _ hx, hcut _ hz]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
      ite_eq_right_of_eq_false _ _ (eq_false (mt (hW _).2 hz))]

end Volume

end AffineSignedPerm
