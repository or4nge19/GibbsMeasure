/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedParametrix
public import GibbsMeasure.Model.ChamberDirac.TorusChart
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.Chart

/-!
# The local inverses of the blocked chamber operator on the auxiliary torus

FBM1 §3.3 (local-inverse-bounds)–(local-left-identity): the local inverse of a cube is
`S_□(A) = res F_y(A^W)⁻¹ ext`, the inverse of the blocked operator on a torus of fixed side into
which the enlarged cube `W_□` is embedded, at the connection pulled back by the fold of that torus
onto `W_□` (`Model/ChamberDirac/TorusChart`, `Model/ChamberDirac/BlockedLocalInverse`). This file
holds the transport of rows along a chart.

## Main results

* `chartPEquiv e W he`: the chart of a site map `e : Y → X` injective on `W`, on the chamber
  spinors (`PEquiv.ofInjOn`).
* `chamberDirac_row_eq_mul_toMatrix_symm`, `blockMean_row_eq_mul_toMatrix_symm`,
  `penaltyPiece_row_eq_mul_toMatrix_symm`, `blockedChamberDirac_row_eq_mul_toMatrix_symm`: **the
  rows of the operators transport along a chart**: at a site whose neighbours and blocks lie in the
  window and correspond to those of its image, the row of the operator on `Y` is the row of the
  operator on `X` restricted along the chart.
* `toMatrix_chartPEquiv_mul_kronecker_one`, `kronecker_one_mul_toMatrix_symm_chartPEquiv`: a chart
  and its restriction intertwine the spin matrices `1 ⊗ V`.

## References

* FBM1: *Chamber fermion locality and local integration*, §3.3.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix PEquiv
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Charts on the chamber spinors -/

section Transport

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X]
  [DecidableEq Y] {s : Type*} [DecidableEq s]

/-- The chamber spinor over the image of a site. -/
def chartIndex (e : Y → X) (i : (Y × SignedPerm (Fin (n + 1))) × s) :
    (X × SignedPerm (Fin (n + 1))) × s :=
  ((e i.1.1, i.1.2), i.2)

variable [Fintype Y] [Fintype s]

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq s] in
theorem injOn_chartIndex {e : Y → X} {W : Finset Y} (he : Set.InjOn e W) :
    Set.InjOn (chartIndex (n := n) (s := s) e)
      ({i | i.1.1 ∈ W} : Finset ((Y × SignedPerm (Fin (n + 1))) × s)) := by
  intro i hi j hj hij
  simp only [mem_coe, mem_filter, mem_univ, true_and] at hi hj
  simp only [chartIndex, Prod.mk.injEq] at hij
  exact Prod.ext (Prod.ext (he hi hj hij.1.1) hij.1.2) hij.2

/-- **The chart of a site map on the chamber spinors**: `((y, σ), α) ↦ ((e y, σ), α)` over the
window `W`, on which `e` is injective. -/
def chartPEquiv (e : Y → X) (W : Finset Y) (he : Set.InjOn e W) :
    ((Y × SignedPerm (Fin (n + 1))) × s) ≃. ((X × SignedPerm (Fin (n + 1))) × s) :=
  ofInjOn (chartIndex e) {i | i.1.1 ∈ W} (injOn_chartIndex he)

variable {e : Y → X} {W : Finset Y} {he : Set.InjOn e W}

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] in
theorem chartPEquiv_eq_some_iff {i : (Y × SignedPerm (Fin (n + 1))) × s}
    {j : (X × SignedPerm (Fin (n + 1))) × s} :
    chartPEquiv e W he i = some j ↔ i.1.1 ∈ W ∧ chartIndex e i = j := by
  rw [chartPEquiv, ofInjOn_eq_some_iff]
  simp

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] in
theorem chartPEquiv_apply_of_mem {i : (Y × SignedPerm (Fin (n + 1))) × s} (hi : i.1.1 ∈ W) :
    chartPEquiv e W he i = some (chartIndex e i) :=
  chartPEquiv_eq_some_iff.2 ⟨hi, rfl⟩

variable [Fintype X]

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] in
/-- The rows of a matrix restricted along the chart. -/
theorem mul_toMatrix_symm_chartPEquiv_apply (A : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
    ((X × SignedPerm (Fin (n + 1))) × s) ℂ) (a : (X × SignedPerm (Fin (n + 1))) × s)
    (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    (A * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) a j =
      if j.1.1 ∈ W then A a (chartIndex e j) else 0 := by
  rw [mul_toMatrix_symm_apply]
  split_ifs with hj
  · rw [chartPEquiv_apply_of_mem hj]
  · rw [show chartPEquiv e W he j = none from Option.eq_none_iff_forall_ne_some.2 fun b h ↦
      hj (chartPEquiv_eq_some_iff.1 h).1]

omit [AddCommGroup X] [AddCommGroup Y] in
/-- **The chart acts on the sites only**: it intertwines the spin matrices `1 ⊗ V`. -/
theorem toMatrix_chartPEquiv_mul_kronecker_one (V₀ : Matrix s s ℂ) :
    ((chartPEquiv e W he).toMatrix : Matrix _ _ ℂ) *
        ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) =
      ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) (Y × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) *
        (chartPEquiv e W he).toMatrix := by
  set π := chartPEquiv (n := n) (s := s) e W he with hπdef
  have hπ : ∀ x b, π x = some b ↔ x.1.1 ∈ W ∧ chartIndex e x = b := fun x b ↦
    chartPEquiv_eq_some_iff
  ext x b
  rw [PEquiv.toMatrix_mul_apply, PEquiv.mul_toMatrix_apply]
  rcases hxb : π x with - | a <;> rcases hb : π.symm b with - | y
  · rfl
  · obtain ⟨hyW, rfl⟩ := (hπ y b).1 ((PEquiv.eq_some_iff π).1 hb)
    have hxy : x.1 ≠ y.1 := fun h ↦ by
      have hx : x.1.1 ∈ W := h ▸ hyW
      rw [(hπ x _).2 ⟨hx, rfl⟩] at hxb
      exact Option.some_ne_none _ hxb
    simp [kroneckerMap_apply, one_apply_ne hxy]
  · obtain ⟨hxW, rfl⟩ := (hπ x a).1 hxb
    have hab : (chartIndex e x).1 ≠ b.1 := fun h ↦ by
      have hy : π (x.1, b.2) = some b := (hπ _ _).2 ⟨hxW, Prod.ext h rfl⟩
      rw [(PEquiv.eq_some_iff π).2 hy] at hb
      exact Option.some_ne_none _ hb
    simp [kroneckerMap_apply, one_apply_ne hab]
  · obtain ⟨hxW, rfl⟩ := (hπ x a).1 hxb
    obtain ⟨hyW, rfl⟩ := (hπ y b).1 ((PEquiv.eq_some_iff π).1 hb)
    simp only [kroneckerMap_apply, chartIndex]
    by_cases hxy : x.1 = y.1
    · rw [hxy, one_apply_eq, one_apply_eq]
    · have hne : (e x.1.1, x.1.2) ≠ (e y.1.1, y.1.2) := fun h ↦ hxy (Prod.ext
        (he hxW hyW (Prod.mk.inj h).1) (Prod.mk.inj h).2)
      rw [one_apply_ne hxy, one_apply_ne hne]

omit [AddCommGroup X] [AddCommGroup Y] in
/-- The restriction along a chart intertwines the spin matrices `1 ⊗ V`. -/
theorem kronecker_one_mul_toMatrix_symm_chartPEquiv (V₀ : Matrix s s ℂ) :
    ((1 : Matrix (X × SignedPerm (Fin (n + 1))) (X × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) *
        ((chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) =
      (chartPEquiv e W he).symm.toMatrix *
        ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) (Y × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ V₀) := by
  have h := congrArg Matrix.transpose
    (toMatrix_chartPEquiv_mul_kronecker_one (n := n) (he := he) V₀ᵀ)
  rw [transpose_mul, transpose_mul, ← kroneckerMap_transpose, ← kroneckerMap_transpose,
    transpose_one, transpose_one, transpose_transpose, ← PEquiv.toMatrix_symm] at h
  exact h

/-- **The rows of the chamber Dirac matrix transport along a chart**: at a spinor `i` over a site
of the window whose neighbours lie in the window over the neighbours of its image, with the same
bond phases, the row of `𝒟` on `Y` is the row of `𝒟` on `X` restricted along the chart. -/
theorem chamberDirac_row_eq_mul_toMatrix_symm (p : (Fin (n + 1) → ℤ) →+ X)
    (q : (Fin (n + 1) → ℤ) →+ Y) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (u' : CubicalCell Y (Fin (n + 1)) 1 → Circle) {i : (Y × SignedPerm (Fin (n + 1))) × s}
    (hi : i.1.1 ∈ W) (hnb : ∀ t, (chamberNeighbor q i.1 t).1 ∈ W ∧
      e (chamberNeighbor q i.1 t).1 = (chamberNeighbor p (e i.1.1, i.1.2) t).1)
    (hph : ∀ t, bondPhase q u' i.1 t = bondPhase p u (e i.1.1, i.1.2) t)
    (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    chamberDirac q γ w ρ M u' i j = (chamberDirac p γ w ρ M u *
      (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [mul_toMatrix_symm_chartPEquiv_apply]
  by_cases hj : j.1.1 ∈ W
  · simp only [hj, ↓reduceIte]
    rw [chamberDirac_apply, chamberDirac_apply]
    have hdiag : i = j ↔ chartIndex e i = chartIndex e j :=
      ⟨fun h ↦ h ▸ rfl, fun h ↦ injOn_chartIndex he (by simp [hi]) (by simp [hj]) h⟩
    have hnbr : ∀ t, chamberNeighbor q i.1 t = j.1 ↔
        chamberNeighbor p (chartIndex e i).1 t = (chartIndex e j).1 := fun t ↦ by
      simp only [chartIndex, Prod.ext_iff, chamberNeighbor_snd]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨(hnb t).2.symm.trans (congrArg e h1), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨he (hnb t).1 hj ((hnb t).2.trans h1), h2⟩
    congr 1
    · exact if_congr hdiag rfl rfl
    · exact Finset.sum_congr rfl fun t _ ↦ if_congr (hnbr t) (by rw [hph t]; rfl) rfl
  · simp only [hj, ↓reduceIte]
    have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
    have hnbr : ∀ t, chamberNeighbor q i.1 t ≠ j.1 := fun t h ↦ hj (h ▸ (hnb t).1)
    simp [chamberDirac_apply, hij, hnbr]

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] in
/-- **The rows of a block mean with complex phases transport along a chart** (`U(1)` phases:
`blockMean_row_eq_mul_toMatrix_symm`). -/
theorem blockMeanUnits_row_eq_mul_toMatrix_symm {B B' : Type*} [DecidableEq B] [DecidableEq B']
    (β : X → B) (β' : Y → B') (φ : X × SignedPerm (Fin (n + 1)) → ℂˣ)
    (φ' : Y × SignedPerm (Fin (n + 1)) → ℂˣ) {i : (Y × SignedPerm (Fin (n + 1))) × s}
    (hi : i.1.1 ∈ W) (hβ : ∀ y ∈ W, β' i.1.1 = β' y ↔ β (e i.1.1) = β (e y))
    (hβW : ∀ y, β' i.1.1 = β' y → y ∈ W)
    (hcard : #({v | β' v.1 = β' i.1.1} : Finset (Y × SignedPerm (Fin (n + 1)))) =
      #({v | β v.1 = β (e i.1.1)} : Finset (X × SignedPerm (Fin (n + 1)))))
    (hφ : ∀ v : Y × SignedPerm (Fin (n + 1)), v.1 ∈ W → φ' v = φ (e v.1, v.2))
    (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    blockMeanUnits (s := s) (fun v ↦ β' v.1) φ' i j =
      (blockMeanUnits (s := s) (fun v ↦ β v.1) φ *
        (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [mul_toMatrix_symm_chartPEquiv_apply]
  by_cases hj : j.1.1 ∈ W
  · simp only [hj, ↓reduceIte, blockMeanUnits_apply, chartIndex, hβ j.1.1 hj, hφ _ hi, hφ _ hj,
      hcard]
  · simp only [hj, ↓reduceIte]
    rw [blockMeanUnits_apply, ite_eq_right_iff]
    exact fun h ↦ absurd (hβW _ h.1) hj

omit [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] in
/-- **The rows of a block mean transport along a chart**: if the block of the site of `i` lies in
the window, corresponds to the block of its image, has as many chamber sites, and the phases are
pulled back, the row of the block mean on `Y` is the restricted row on `X` (the `U(1)` case of
`blockMeanUnits_row_eq_mul_toMatrix_symm`). -/
theorem blockMean_row_eq_mul_toMatrix_symm {B B' : Type*} [DecidableEq B] [DecidableEq B']
    (β : X → B) (β' : Y → B') (φ : X × SignedPerm (Fin (n + 1)) → Circle)
    (φ' : Y × SignedPerm (Fin (n + 1)) → Circle) {i : (Y × SignedPerm (Fin (n + 1))) × s}
    (hi : i.1.1 ∈ W) (hβ : ∀ y ∈ W, β' i.1.1 = β' y ↔ β (e i.1.1) = β (e y))
    (hβW : ∀ y, β' i.1.1 = β' y → y ∈ W)
    (hcard : #({v | β' v.1 = β' i.1.1} : Finset (Y × SignedPerm (Fin (n + 1)))) =
      #({v | β v.1 = β (e i.1.1)} : Finset (X × SignedPerm (Fin (n + 1)))))
    (hφ : ∀ v : Y × SignedPerm (Fin (n + 1)), v.1 ∈ W → φ' v = φ (e v.1, v.2))
    (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    blockMean (s := s) (fun v ↦ β' v.1) φ' i j = (blockMean (s := s) (fun v ↦ β v.1) φ *
      (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j :=
  blockMeanUnits_row_eq_mul_toMatrix_symm β β' (fun v ↦ Circle.toUnits (φ v))
    (fun v ↦ Circle.toUnits (φ' v)) hi hβ hβW hcard (fun v hv ↦ congrArg Circle.toUnits (hφ v hv)) j

/-- A spin-local factor `c₀ (1 + c (1 ⊗ Γ))` acts within the spinors over one chamber site. -/
theorem smul_one_add_smul_kronecker_mul_apply {V : Type*} [Fintype V] [DecidableEq V]
    (c₀ c : ℂ) (Γ : Matrix s s ℂ) {m : Type*} (Q : Matrix (V × s) m ℂ) (a : V × s) (b : m) :
    ((c₀ • (1 + c • ((1 : Matrix V V ℂ) ⊗ₖ Γ))) * Q : Matrix (V × s) m ℂ) a b =
      ∑ α, c₀ * ((if a.2 = α then 1 else 0) + c * Γ a.2 α) * Q (a.1, α) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a.1]
  · refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp [Matrix.one_apply, Prod.ext_iff]
  · intro v _ hv
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp [Matrix.one_apply, Prod.ext_iff, Ne.symm hv]
  · simp

omit [AddCommGroup X] [AddCommGroup Y] in
/-- **The rows of a penalty piece transport along a chart** if those of the two means do at every
spinor over the chamber site. -/
theorem penaltyPiece_row_eq_mul_toMatrix_symm (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix ((Y × SignedPerm (Fin (n + 1))) × s)
      ((Y × SignedPerm (Fin (n + 1))) × s) ℂ}
    (i : (Y × SignedPerm (Fin (n + 1))) × s)
    (h₁ : ∀ α j, P₁' (i.1, α) j = (P₁ * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ)
      ((e i.1.1, i.1.2), α) j)
    (hL : ∀ α j, P_L' (i.1, α) j = (P_L * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ)
      ((e i.1.1, i.1.2), α) j) (k : Bool × Bool) (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    penaltyPiece ((1 : Matrix _ _ ℂ) ⊗ₖ Γ) P₁' P_L' k i j =
      (penaltyPiece ((1 : Matrix _ _ ℂ) ⊗ₖ Γ) P₁ P_L k *
        (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [penaltyPiece, penaltyPiece, Matrix.mul_assoc, smul_one_add_smul_kronecker_mul_apply,
    smul_one_add_smul_kronecker_mul_apply]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  congr 1
  split_ifs
  · exact hL α j
  · rw [Matrix.sub_apply, h₁, hL, Matrix.sub_mul, Matrix.sub_apply]
    rfl

/-- **The rows of the blocked chamber operator transport along a chart.** -/
theorem blockedChamberDirac_row_eq_mul_toMatrix_symm (p : (Fin (n + 1) → ℤ) →+ X)
    (q : (Fin (n + 1) → ℤ) →+ Y) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (u' : CubicalCell Y (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix ((Y × SignedPerm (Fin (n + 1))) × s)
      ((Y × SignedPerm (Fin (n + 1))) × s) ℂ}
    (c : Bool × Bool → ℂ) {i : (Y × SignedPerm (Fin (n + 1))) × s} (hi : i.1.1 ∈ W)
    (hnb : ∀ t, (chamberNeighbor q i.1 t).1 ∈ W ∧
      e (chamberNeighbor q i.1 t).1 = (chamberNeighbor p (e i.1.1, i.1.2) t).1)
    (hph : ∀ t, bondPhase q u' i.1 t = bondPhase p u (e i.1.1, i.1.2) t)
    (h₁ : ∀ α j, P₁' (i.1, α) j = (P₁ * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ)
      ((e i.1.1, i.1.2), α) j)
    (hL : ∀ α j, P_L' (i.1, α) j = (P_L * (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ)
      ((e i.1.1, i.1.2), α) j) (j : (Y × SignedPerm (Fin (n + 1))) × s) :
    blockedChamberDirac γ w ρ q M u' (1 ⊗ₖ Γ) P₁' P_L' c i j =
      (blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) P₁ P_L c *
        (chartPEquiv e W he).symm.toMatrix : Matrix _ _ ℂ) (chartIndex e i) j := by
  rw [blockedChamberDirac, blockedChamberDirac, Matrix.add_mul, Matrix.add_apply,
    Matrix.add_apply,
    chamberDirac_row_eq_mul_toMatrix_symm (he := he) p q γ w ρ M u u' hi hnb hph j,
    Matrix.sum_mul, Matrix.sum_apply, Matrix.sum_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.smul_apply, Matrix.smul_apply,
    penaltyPiece_row_eq_mul_toMatrix_symm (he := he) Γ i h₁ hL k j]

/-- **The nesting identity forces the fine phases to be constant on the fine blocks**: if
`Π⁰_L Π₁^φ = Π⁰_L` for nested partitions and at least one spin component, then `φ` is constant on
every block of `β₁` (a mean of unit complex numbers has modulus one only if they agree). -/
theorem eq_of_blockMean_one_mul_blockMean_eq [Nonempty s] {V B B₁ : Type*} [Fintype V]
    [DecidableEq B] [DecidableEq B₁] {β : V → B} {β₁ : V → B₁} {φ : V → Circle}
    (hnest : ∀ v v', β₁ v = β₁ v' → β v = β v')
    (hL : blockMean (s := s) β 1 * blockMean β₁ φ = blockMean β 1) {v v' : V}
    (h : β₁ v' = β₁ v) : φ v' = φ v := by
  classical
  obtain ⟨α⟩ := ‹Nonempty s›
  have hE0 : ((#({w | β w = β v} : Finset V) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (card_filter_pos β v).ne'
  have hD0 : ((#({w | β₁ w = β₁ v} : Finset V) : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (card_filter_pos β₁ v).ne'
  have hterm : ∀ x : V × s, blockMean (s := s) β 1 (v, α) x * blockMean β₁ φ x (v, α) =
      if x.2 = α ∧ x.1 ∈ ({w | β₁ w = β₁ v} : Finset V) then
        ((#({w | β w = β v} : Finset V) : ℕ) : ℂ)⁻¹ * (starRingEnd ℂ (φ x.1) * φ v *
          ((#({w | β₁ w = β₁ v} : Finset V) : ℕ) : ℂ)⁻¹) else 0 := fun x ↦ by
    rw [blockMean_apply, blockMean_apply]
    by_cases hx : x.2 = α ∧ x.1 ∈ ({w | β₁ w = β₁ v} : Finset V)
    · have h1 : β₁ x.1 = β₁ v := by simpa using hx.2
      have h2 : #({w | β₁ w = β₁ x.1} : Finset V) = #({w | β₁ w = β₁ v} : Finset V) := by
        rw [h1]
      have h3 : β v = β x.1 ∧ α = x.2 := ⟨(hnest _ _ h1).symm, hx.1.symm⟩
      have h4 : β₁ x.1 = β₁ v ∧ x.2 = α := ⟨h1, hx.1⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true h3), ite_eq_left_of_eq_true _ _ (eq_true h4),
        ite_eq_left_of_eq_true _ _ (eq_true hx), h2]
      simp
    · simp only [hx, ↓reduceIte]
      by_cases h3 : x.2 = α
      · have h4 : ¬ (β₁ x.1 = β₁ v ∧ x.2 = α) := fun h' ↦ hx ⟨h3, by simp [h'.1]⟩
        simp only [h4, ↓reduceIte, mul_zero]
      · have h4 : ¬ (β v = β x.1 ∧ α = x.2) := fun h' ↦ h3 h'.2.symm
        simp only [h4, ↓reduceIte, zero_mul]
  have h1 := congrArg (fun M : Matrix (V × s) (V × s) ℂ ↦ M (v, α) (v, α)) hL
  simp only [Matrix.mul_apply] at h1
  rw [Finset.sum_congr rfl fun x _ ↦ hterm x] at h1
  simp only [Fintype.sum_prod_type, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Finset.sum_ite_mem, Finset.univ_inter, blockMean_apply, and_self, Pi.one_apply,
    Circle.coe_one, map_one, one_mul] at h1
  rw [← Finset.mul_sum, ← Finset.sum_mul] at h1
  have hsum : ∑ w ∈ ({w | β₁ w = β₁ v} : Finset V), starRingEnd ℂ (φ w) * φ v =
      ((#({w | β₁ w = β₁ v} : Finset V) : ℕ) : ℂ) := by
    have h5 := mul_left_cancel₀ (inv_ne_zero hE0) (h1.trans (mul_one _).symm)
    rwa [← div_eq_mul_inv, div_eq_one_iff_eq hD0] at h5
  have hre : ∀ w ∈ ({w | β₁ w = β₁ v} : Finset V), (starRingEnd ℂ (φ w) * φ v).re ≤ 1 :=
    fun w _ ↦ (Complex.re_le_norm _).trans (by simp)
  have hsumre : ∑ w ∈ ({w | β₁ w = β₁ v} : Finset V), (starRingEnd ℂ (φ w) * φ v).re =
      ∑ w ∈ ({w | β₁ w = β₁ v} : Finset V), (1 : ℝ) := by
    rw [← Complex.re_sum, hsum]
    simp
  have h2 := (Finset.sum_eq_sum_iff_of_le hre).1 hsumre v' (by simp [h])
  have hz : starRingEnd ℂ (φ v') * φ v = 1 := by
    apply Complex.ext
    · simpa using h2
    · have h3 := Complex.sq_norm_sub_sq_re (starRingEnd ℂ (φ v') * φ v)
      have hn : ‖starRingEnd ℂ (φ v') * (φ v : ℂ)‖ = 1 := by simp
      rw [hn, h2] at h3
      rw [Complex.one_im]
      exact (pow_eq_zero_iff two_ne_zero).1 (by linarith)
  rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, ← Circle.coe_one, Circle.coe_inj,
    inv_mul_eq_one] at hz
  exact hz

end Transport

/-! ### Congruence of the localized operator -/

section Congr

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [AddCommGroup X] [DecidableEq X] [Fintype X] in
/-- **The localized phases read the window only**: equivalent windows and phases agreeing over the
window give the same localized phases. -/
theorem localPhase_congr_window [Fintype X] {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) {W W' : X → Prop} [DecidablePred W]
    [DecidablePred W'] (hW : ∀ x, W x ↔ W' x) {φ φ' : X × SignedPerm (Fin (n + 1)) → Circle}
    (φ₀ : X × SignedPerm (Fin (n + 1)) → Circle) (g : X → Circle)
    (h : ∀ v, W v.1 → φ v = φ' v) : localPhase β W φ φ₀ g = localPhase β W' φ' φ₀ g := by
  funext v
  unfold localPhase
  by_cases hv : ∀ v', β v' = β v → W v'.1
  · have hv' : ∀ v', β v' = β v → W' v'.1 := fun v' h' ↦ (hW _).1 (hv v' h')
    rw [ite_eq_left_of_eq_true _ _ (eq_true hv), ite_eq_left_of_eq_true _ _ (eq_true hv')]
    exact h v (hv v rfl)
  · have hv' : ¬ ∀ v', β v' = β v → W' v'.1 := fun h' ↦ hv fun v' h'' ↦ (hW _).2 (h' v' h'')
    rw [ite_eq_right_of_eq_false _ _ (eq_false hv), ite_eq_right_of_eq_false _ _ (eq_false hv')]

/-- **The localized operator reads the data on the window only**, for equivalent windows on any
`X`. -/
theorem localBlockedChamberDirac_congr_of_iff {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁]
    (β : X × SignedPerm (Fin (n + 1)) → B) (β₁ : X × SignedPerm (Fin (n + 1)) → B₁) (M : ℝ)
    {W W' : X → Prop} [DecidablePred W] [DecidablePred W'] (hW : ∀ x, W x ↔ W' x)
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle} (hu : ∀ b, W (linkEquiv.symm b).1 → u b = u' b)
    (g : X → Circle) (Γ : Matrix s s ℂ) {φ₁' φ₁'' φL φL' : X × SignedPerm (Fin (n + 1)) → Circle}
    (φ₁ : X × SignedPerm (Fin (n + 1)) → Circle) (h₁ : ∀ v, W v.1 → φ₁' v = φ₁'' v)
    (hL : ∀ v, W v.1 → φL v = φL' v) (c : Bool × Bool → ℂ) :
    localBlockedChamberDirac p γ w ρ β β₁ M W u g Γ φ₁' φ₁ φL c =
      localBlockedChamberDirac p γ w ρ β β₁ M W' u' g Γ φ₁'' φ₁ φL' c := by
  have hlink : localLinkField p W u g = localLinkField p W' u' g := funext fun b ↦ by
    unfold localLinkField
    by_cases hb : W (linkEquiv.symm b).1
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb),
        ite_eq_left_of_eq_true _ _ (eq_true ((hW _).1 hb)), hu b hb]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
        ite_eq_right_of_eq_false _ _ (eq_false (mt (hW _).2 hb))]
  rw [localBlockedChamberDirac, localBlockedChamberDirac, hlink,
    localPhase_congr_window β₁ hW φ₁ g h₁, localPhase_congr_window β hW 1 g hL]

end Congr

/-! ### Pullbacks of matrices along a site map, block by block -/

section Pullback

variable {n : ℕ} {X Y : Type*} {s : Type*} {B : Type*} [DecidableEq B]

/-- **The pullback of a matrix along a site map, block by block** (FBM1 §3.3, the means of the
folded data `A^W`): the entries of `P` at the images under `e` of two chamber spinors whose sites
lie in one block of `β`, and zero across blocks (a masked `Matrix.submatrix`). -/
def blockPullback (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ :=
  of fun i j ↦ if β i.1.1 = β j.1.1 then P.submatrix (chartIndex e) (chartIndex e) i j else 0

theorem blockPullback_apply (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (i j : (Y × SignedPerm (Fin (n + 1))) × s) :
    blockPullback e β P i j =
      if β i.1.1 = β j.1.1 then P (chartIndex e i) (chartIndex e j) else 0 :=
  rfl

theorem blockPullback_sub (e : Y → X) (β : Y → B)
    (P P' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    blockPullback e β (P - P') = blockPullback e β P - blockPullback e β P' := by
  ext i j
  simp only [blockPullback_apply, Matrix.sub_apply]
  split_ifs <;> simp

theorem blockPullback_smul (e : Y → X) (β : Y → B) (c : ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    blockPullback e β (c • P) = c • blockPullback e β P := by
  ext i j
  simp only [blockPullback_apply, Matrix.smul_apply]
  split_ifs <;> simp

/-- A spin matrix `1 ⊗ V` acts within the spinors over one chamber site. -/
theorem kronecker_one_mul_apply {V : Type*} [Fintype V] [DecidableEq V] [Fintype s]
    (V₀ : Matrix s s ℂ) {m : Type*} (Q : Matrix (V × s) m ℂ) (a : V × s) (b : m) :
    (((1 : Matrix V V ℂ) ⊗ₖ V₀) * Q : Matrix (V × s) m ℂ) a b = ∑ α, V₀ a.2 α * Q (a.1, α) b := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single a.1]
  · exact Finset.sum_congr rfl fun α _ ↦ by simp [Matrix.one_apply]
  · intro v _ hv
    exact Finset.sum_eq_zero fun α _ ↦ by simp [Matrix.one_apply, Ne.symm hv]
  · simp

/-- **Spin matrices `1 ⊗ V` commute with block pullbacks.** -/
theorem blockPullback_kronecker_one_mul [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    [Fintype s] (V₀ : Matrix s s ℂ)
    (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    blockPullback e β (((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ V₀) * P) =
      ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ V₀) * blockPullback e β P := by
  ext i j
  rw [kronecker_one_mul_apply, blockPullback_apply]
  split_ifs with h
  · rw [kronecker_one_mul_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [blockPullback_apply, ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · exact (Finset.sum_eq_zero fun α _ ↦ by
      rw [blockPullback_apply, ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero]).symm

/-- A spin matrix `1 ⊗ V` acts on the right within the spinors over one chamber site. -/
theorem mul_kronecker_one_apply {V : Type*} [Fintype V] [DecidableEq V] [Fintype s]
    (V₀ : Matrix s s ℂ) {m : Type*} (Q : Matrix m (V × s) ℂ) (a : m) (b : V × s) :
    (Q * ((1 : Matrix V V ℂ) ⊗ₖ V₀) : Matrix m (V × s) ℂ) a b = ∑ α, Q a (b.1, α) * V₀ α b.2 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single b.1]
  · exact Finset.sum_congr rfl fun α _ ↦ by simp [Matrix.one_apply]
  · intro v _ hv
    exact Finset.sum_eq_zero fun α _ ↦ by simp [Matrix.one_apply, hv]
  · simp

/-- **Block pullbacks commute with spin matrices `1 ⊗ V` on the right.** -/
theorem blockPullback_mul_kronecker_one [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]
    [Fintype s] (V₀ : Matrix s s ℂ)
    (e : Y → X) (β : Y → B)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    blockPullback e β (P * ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ V₀)) =
      blockPullback e β P * ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ V₀) := by
  ext i j
  rw [mul_kronecker_one_apply, blockPullback_apply]
  split_ifs with h
  · rw [mul_kronecker_one_apply]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [blockPullback_apply, ite_eq_left_of_eq_true _ _ (eq_true h)]; rfl
  · exact (Finset.sum_eq_zero fun α _ ↦ by
      rw [blockPullback_apply, ite_eq_right_of_eq_false _ _ (eq_false h), zero_mul]).symm

/-- **Penalty pieces commute with block pullbacks** of the two means. -/
theorem penaltyPiece_blockPullback [DecidableEq X] [DecidableEq Y] [DecidableEq s] [Fintype X]
    [Fintype Y] [Fintype s] (Γ : Matrix s s ℂ)
    (e : Y → X) (β : Y → B)
    (P₁ P_L : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (a : Bool × Bool) :
    penaltyPiece ((1 : Matrix (Y × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ Γ) (blockPullback e β P₁)
        (blockPullback e β P_L) a =
      blockPullback e β
        (penaltyPiece ((1 : Matrix (X × SignedPerm (Fin (n + 1))) _ ℂ) ⊗ₖ Γ) P₁ P_L a) := by
  ext i j
  rw [penaltyPiece, penaltyPiece, smul_one_add_smul_kronecker_mul_apply, blockPullback_apply]
  by_cases hij : β i.1.1 = β j.1.1
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hij), smul_one_add_smul_kronecker_mul_apply]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hb : ∀ P : Matrix ((X × SignedPerm (Fin (n + 1))) × s)
        ((X × SignedPerm (Fin (n + 1))) × s) ℂ,
        blockPullback e β P (i.1, α) j = P (chartIndex e (i.1, α)) (chartIndex e j) := fun P ↦ by
      rw [blockPullback_apply, ite_eq_left_of_eq_true _ _ (eq_true hij)]
    by_cases ha : a.2 = true
    · simp only [ha, ↓reduceIte, hb]
      rfl
    · simp only [ha, Bool.false_eq_true, ↓reduceIte, Matrix.sub_apply, hb]
      rfl
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hij)]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases ha : a.2 <;> simp [ha, blockPullback_apply, hij, Matrix.sub_apply]

/-- **A block pullback does not increase weighted row norms** if the site map is injective on
the blocks and the weights of two spinors of one block are at most those of their images. -/
theorem weightedRowNorm_blockPullback_le [Fintype X] [Fintype Y] [Fintype s] {e : Y → X}
    {β : Y → B} (he : ∀ y y', β y = β y' → e y = e y' → y = y')
    {ω : (X × SignedPerm (Fin (n + 1))) × s → (X × SignedPerm (Fin (n + 1))) × s → ℝ≥0}
    {ω' : (Y × SignedPerm (Fin (n + 1))) × s → (Y × SignedPerm (Fin (n + 1))) × s → ℝ≥0}
    (hω : ∀ i j, β i.1.1 = β j.1.1 → ω' i j ≤ ω (chartIndex e i) (chartIndex e j))
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ) :
    weightedRowNorm ω' (blockPullback e β P) ≤ weightedRowNorm ω P := by
  classical
  rw [weightedRowNorm_le_iff]
  intro i
  have hinj : Set.InjOn (chartIndex (s := s) e)
      (({j | β j.1.1 = β i.1.1} : Finset ((Y × SignedPerm (Fin (n + 1))) × s)) :
        Set ((Y × SignedPerm (Fin (n + 1))) × s)) := by
    intro j hj j' hj' hjj'
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hj hj'
    simp only [chartIndex, Prod.mk.injEq] at hjj'
    obtain ⟨⟨h1, h2⟩, h3⟩ := hjj'
    exact Prod.ext (Prod.ext (he _ _ (hj.trans hj'.symm) h1) h2) h3
  calc ∑ j, ω' i j * ‖blockPullback e β P i j‖₊
      = ∑ j ∈ ({j | β j.1.1 = β i.1.1} : Finset _), ω' i j * ‖blockPullback e β P i j‖₊ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with h
        · rfl
        · rw [blockPullback_apply, ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm h)), nnnorm_zero,
            mul_zero]
    _ ≤ ∑ j ∈ ({j | β j.1.1 = β i.1.1} : Finset _),
        ω (chartIndex e i) (chartIndex e j) * ‖P (chartIndex e i) (chartIndex e j)‖₊ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        simp only [mem_filter, mem_univ, true_and] at hj
        rw [blockPullback_apply, ite_eq_left_of_eq_true _ _ (eq_true hj.symm)]
        exact mul_le_mul_left (hω i j hj.symm) _
    _ = ∑ j' ∈ ({j | β j.1.1 = β i.1.1} : Finset _).image (chartIndex e),
        ω (chartIndex e i) j' * ‖P (chartIndex e i) j'‖₊ :=
      (Finset.sum_image (f := fun j' ↦ ω (chartIndex e i) j' * ‖P (chartIndex e i) j'‖₊) hinj).symm
    _ ≤ ∑ j', ω (chartIndex e i) j' * ‖P (chartIndex e i) j'‖₊ :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ weightedRowNorm ω P := sum_le_weightedRowNorm _

/-- **The block pullback of a block mean is the block mean of the pulled back phases**: if the
blocks `β₁` refine `β`, within a block of `β` the site map carries the blocks of `β₁` to those of
`β'`, and the blocks have as many chamber sites. -/
theorem blockPullback_blockMean [DecidableEq s] [Fintype X] [Fintype Y] {B₁ B' : Type*}
    [DecidableEq B₁] [DecidableEq B'] {e : Y → X} {β : Y → B} {β₁ : Y → B₁} {β' : X → B'}
    (hsub : ∀ y y', β₁ y = β₁ y' → β y = β y')
    (hβ : ∀ y y', β y = β y' → (β₁ y = β₁ y' ↔ β' (e y) = β' (e y')))
    (hcard : ∀ y, #({v | β₁ v.1 = β₁ y} : Finset (Y × SignedPerm (Fin (n + 1)))) =
      #({v | β' v.1 = β' (e y)} : Finset (X × SignedPerm (Fin (n + 1)))))
    (φ : X × SignedPerm (Fin (n + 1)) → Circle) :
    blockPullback e β (blockMean (s := s) (fun v ↦ β' v.1) φ) =
      blockMean (fun v ↦ β₁ v.1) fun v ↦ φ (e v.1, v.2) := by
  ext i j
  rw [blockPullback_apply, blockMean_apply]
  split_ifs with h h'
  · rw [blockMean_apply, ite_eq_left_of_eq_true _ _ (eq_true ⟨(hβ _ _ h).2 h'.1, h'.2⟩), hcard]
    rfl
  · rw [blockMean_apply]
    exact (ite_eq_right_iff.2 fun hc ↦ (h' ⟨(hβ _ _ h).1 hc.1, hc.2⟩).elim).symm
  · rw [blockMean_apply]
    exact (ite_eq_right_iff.2 fun hc ↦ (h (hsub _ _ hc.1)).elim).symm

end Pullback

end AffineSignedPerm
