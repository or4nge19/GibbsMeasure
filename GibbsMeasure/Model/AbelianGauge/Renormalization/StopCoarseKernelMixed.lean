/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopCoarseKernelRows
public import GibbsMeasure.Model.ChamberDirac.TerminalDisc
public import GibbsMeasure.Model.ChamberDirac.BlockMapsSeparated

/-!
# The mixed coarse derivative at two separated marks of the stop

QED3.tex 31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-mixed (l.17481–17488;
proof l.17543–17551, l.17574–17608), for the coarse kernel `K(t) = D_*(𝒜 + 𝒞(t)) - D₀` of
eq:interacting-tree-interaction (l.18499–18506) at two marks `t_c`, `t_{c'}` of the marked field
`𝒞(t) = ∑_c t_c ĉ_c` (l.17155–17158) whose sets `P_c`, `P_{c'}` of unit blocks are disjoint: the
premises `hdA₁` and `hrow₂` of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at
the stop's chamber data. The print's separation `d(P_B, P_{B'}) ≥ M + 2` enters only through the
vanishing of the mixed derivatives of the fine operator and of the block maps (l.17543–17551); for
the photon charges and the nested phases of the stop this needs only `P_c ∩ P_{c'} = ∅`.

* `AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_and_sum_norm_le_of_decay`: the
  mixed derivative of the physical coarse operator along two chamber directions with disjoint
  blocks and its row chain, a REDUCTION on `|S_*|, |H_*| ≤ C E` at the point; the vanishing of
  the mixed derivatives of the fine operator and of the reverse average is
  `ChamberDirac.hasDerivAt_terminalFineMapsDeriv_blockMaps_of_separated` in two coordinates (each
  entry of the chamber Dirac matrix reads one bond, each phase one site).
* `AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`:
  the same at two marks of the stop at a real base, a REDUCTION on the base bound.
* `AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le`: the same
  at two marks of the stop at the seam with the inputs discharged.
* `AbelianGauge.torusBlockIndex_mem_image_torusCoarse_of_ne_zero`: the blocks of both ends of a
  supporting link lie in the set `Q_c` of the supporting bonds (the support hypothesis at
  `P_c = Q_c`).
* `AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_witness`: the
  hypotheses together at two nonzero marks with disjoint blocks.

## References

* QED3.tex 31a47c5: l.17155–17158, l.17347–17349, l.17409–17413, l.17481–17488, l.17543–17551,
  l.17574–17608, l.17919–17935, l.18499–18506.
-/

@[expose] public section

noncomputable section

open Finset Matrix ChamberDirac AffineSignedPerm LatticeGauge LatticeGauge.Abelian CubicalCell
open AbelianGauge.Extraction
open scoped NNReal

universe u

namespace AbelianGauge

/-- **The row chain of the mixed coarse derivative along two chamber directions with disjoint
blocks: a REDUCTION on the decay of the propagator and of the field map at the point** (QED3.tex
31a47c5 prop:interacting-local-insertions, eq:interacting-coarse-mixed, l.17481–17488, proof
l.17543–17551 and l.17574–17608, at `E = e^{-γ d}`). PREMISES, named first: at the point
`(z, ψ)` the physical blocked operator `F` is invertible and `|F⁻¹|, |H| ≤ C E`
(eq:interacting-terminal-input l.17409–17413 at that point, `H = meanFieldC`). At chamber data
with balanced weights, mesh `η > 0`, `0 ≤ b ≤ 1`, a distance `d` on the blocks with `d(y, y) = 0`,
the triangle inequality, at most six neighbours, `d ≤ 1` across a neighbour, `0 ≤ γ ≤ 1`,
`C ≥ 1`, `M ≥ 1`, and for each of the two directions `(c₁, d₁)`, `(c₂, d₂)` the local data of
`blockMajorant_terminalFineMapsDeriv_coarseCurve_le` on a set `P₁`, `P₂` of blocks, with
`P₁ ∩ P₂ = ∅`: along `(u, u') ↦ (z e^{u' c₂} e^{u c₁}, ψ e^{u' d₂} e^{u d₁})` the barred rows of
`∂_u (D_k - D₀)` at `u = 0` have at `u' = 0` the derivative `K̂₂` (the barred rows of a matrix
`K₂`), and a row of `K̂₂` summed over a coarse block `y'` is at most
`C_H² ε₁ ε₂ ∑_{z ∈ P₁, z' ∈ P₂} (E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))`,
`C_H = 203 M C²`, `y` the block of the row. -/
theorem exists_hasDerivAt_deriv_barredRows_coarseOperatorC_and_sum_norm_le_of_decay {n : ℕ}
    {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*} [DecidableEq s]
    [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
    {η b : ℝ} (μ : ℝ) (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hη : 0 < η) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {nbr : B → B → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β (chamberNeighbor p x (Fin.last (n + 1))).1 = β x.1 ∨
        nbr (β x.1) (β (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) {dY : B → B → ℝ} (hd0 : ∀ y, dY y y = 0)
    (hdYtri : ∀ x y z, dY x z ≤ dY x y + dY y z) (hnbrd : ∀ z z', nbr z z' → dY z z' ≤ 1)
    {z c₁ c₂ : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P₁ P₂ : Finset B} (hP : Disjoint P₁ P₂)
    {ε₁ ε₂ θ h 𝔦 γF CF M : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hθ : 0 ≤ θ) (hh : 0 ≤ h)
    (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hcP₁ : ∀ x, bondChargeC p c₁ x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P₁ ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P₁)
    (hcP₂ : ∀ x, bondChargeC p c₂ x (Fin.last (n + 1)) ≠ 0 →
      β x.1 ∈ P₂ ∧ β (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P₂)
    (hcε₁ : ∀ x, ‖bondChargeC p c₁ x (Fin.last (n + 1))‖ ≤ η * ε₁)
    (hcε₂ : ∀ x, ‖bondChargeC p c₂ x (Fin.last (n + 1))‖ ≤ η * ε₂)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X → ℂˣ) {U₁ U₂ : ℂ → X → ℂˣ} (d₁ d₂ : X → ℂ)
    (hU₁ : ∀ r x, (U₁ r x : ℂ) = Complex.exp (r * d₁ x))
    (hU₂ : ∀ r x, (U₂ r x : ℂ) = Complex.exp (r * d₂ x))
    (hd₁ : ∀ x, ‖d₁ x‖ ≤ 3 / 2 * ε₁ * (if β x ∈ P₁ then 1 else 0))
    (hd₂ : ∀ x, ‖d₂ x‖ ≤ 3 / 2 * ε₂ * (if β x ∈ P₂ then 1 else 0))
    (hz₁ : ∀ x, bondChargeC p c₁ x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ θ)
    (hz₂ : ∀ x, bondChargeC p c₂ x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ x, ‖(ψ x : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ x, ‖(((ψ x)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hγ : 0 ≤ γF) (hγ1 : γF ≤ 1) (hC : 1 ≤ CF) (hM : 1 ≤ M)
    (hF : IsUnit (blockedOperatorC p γ w ρ β η b μ z ψ).det)
    (hS : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (blockedOperatorC p γ w ρ β η b μ z ψ)⁻¹ y y' ≤
        CF * Real.exp (-(γF * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      Prod.fst (meanFieldC p γ w ρ β η b μ z ψ) y y' ≤ CF * Real.exp (-(γF * dY y y')))
    (D₀ : Matrix (B × s) (B × s) ℂ) :
    ∃ K₂ : Matrix (B × s) (B × s) ℂ,
      (∀ j j' : (B × s) ×ₗ Fin 2, HasDerivAt (fun u' ↦ deriv (fun u ↦
          if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC p γ w ρ β η b μ
              (fun l ↦ z l * Complex.exp (u' * c₂ l) * Complex.exp (u * c₁ l))
              (ψ * U₂ u' * U₁ u) - D₀) (ofLex j).1 (ofLex j').1 else 0) 0)
        (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0) 0) ∧
      ∀ (j : (B × s) ×ₗ Fin 2) (y' : B),
        ∑ j' ∈ univ.filter (fun j' : (B × s) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
          ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
        (203 * M * CF ^ 2) ^ 2 * ε₁ * ε₂ * ∑ z₁ ∈ P₁, ∑ z₂ ∈ P₂,
          (Real.exp (-(γF * dY (ofLex j).1.1 z₁)) * Real.exp (-(γF * dY z₁ z₂)) *
              Real.exp (-(γF * dY z₂ y')) +
            Real.exp (-(γF * dY (ofLex j).1.1 z₂)) * Real.exp (-(γF * dY z₂ z₁)) *
              Real.exp (-(γF * dY z₁ y'))) := by
  have h32 := ChamberDirac.exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v : X × SignedPerm (Fin (n + 1)), ‖(ψ v.1 : ℂ)‖ ≤ 3 / 2 :=
    fun v ↦ (hψ v.1).trans h32
  have hψ32' : ∀ v : X × SignedPerm (Fin (n + 1)), ‖(((ψ v.1)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 :=
    fun v ↦ (hψ' v.1).trans h32
  have hsepc : ∀ x i, bondChargeC p c₁ x i * bondChargeC p c₂ x i = 0 := by
    intro x i
    by_cases hi : i = Fin.last (n + 1)
    · subst hi
      by_contra hne
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
      exact Finset.disjoint_left.1 hP (hcP₁ x h1).1 (hcP₂ x h2).1
    · have h0 : bondChargeC p c₁ x i = 0 := by
        unfold bondChargeC
        rw [ite_eq_right hi]
      rw [h0, zero_mul]
  have hdP₁ : ∀ x, d₁ x ≠ 0 → β x ∈ P₁ := fun x hx ↦ by
    by_contra hn
    have h1 := hd₁ x
    rw [ite_eq_right hn, mul_zero] at h1
    exact hx (norm_le_zero_iff.1 h1)
  have hdP₂ : ∀ x, d₂ x ≠ 0 → β x ∈ P₂ := fun x hx ↦ by
    by_contra hn
    have h1 := hd₂ x
    rw [ite_eq_right hn, mul_zero] at h1
    exact hx (norm_le_zero_iff.1 h1)
  have hsepd : ∀ v v' : X × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      d₁ v.1 * d₂ v'.1 = 0 := by
    intro v v' hvv
    by_contra hne
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hne
    have h3 := hdP₂ _ h2
    rw [← hvv] at h3
    exact Finset.disjoint_left.1 hP (hdP₁ _ h1) h3
  have hdd : ∀ v : X × SignedPerm (Fin (n + 1)), d₁ v.1 * d₂ v.1 = 0 := fun v ↦ hsepd v v rfl
  have hU₁0 : U₁ 0 = 1 := funext fun x ↦ Units.ext (by
    rw [hU₁, zero_mul, Complex.exp_zero, Pi.one_apply, Units.val_one])
  have hU₂0 : U₂ 0 = 1 := funext fun x ↦ Units.ext (by
    rw [hU₂, zero_mul, Complex.exp_zero, Pi.one_apply, Units.val_one])
  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ → Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ, R = fun u u' ↦ ((η : ℂ)⁻¹) •
        chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
          (fun l ↦ z l * Complex.exp (u' * c₂ l) * Complex.exp (u * c₁ l)) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ → Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ,
      Q = fun u u' ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U₂ u' * U₁ u) v.1) := ⟨_, rfl⟩
  obtain ⟨Q', hQ'⟩ : ∃ Q' : ℂ → ℂ → Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ,
      Q' = fun u u' ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U₂ u' * U₁ u) v.1) := ⟨_, rfl⟩
  have hR0 : ∀ u', R 0 u' = ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
      (fun l ↦ z l * Complex.exp (u' * c₂ l)) := fun u' ↦ by
    rw [hR]
    simp only [zero_mul, Complex.exp_zero, mul_one]
  have hR00 : R 0 0 = ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z := by
    rw [hR0]
    congr 2
    funext l
    simp only [zero_mul, Complex.exp_zero, mul_one]
  have hQ0 : ∀ u', Q 0 u' = blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U₂ u') v.1) := fun u' ↦ by
    rw [hQ]
    simp only [hU₁0, mul_one]
  have hQ'0 : ∀ u', Q' 0 u' = blockLiftUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U₂ u') v.1) := fun u' ↦ by
    rw [hQ']
    simp only [hU₁0, mul_one]
  have hQ00 : Q 0 0 = blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) := by
    rw [hQ0]
    simp only [hU₂0, mul_one]
  have hQ'00 : Q' 0 0 = blockLiftUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) := by
    rw [hQ'0]
    simp only [hU₂0, mul_one]
  have e2 : ((fun v : X × SignedPerm (Fin (n + 1)) ↦ ψ v.1) * fun v ↦ U₂ 0 v.1) =
      fun v ↦ ψ v.1 := funext fun v ↦ by
    simp only [Pi.mul_apply, hU₂0, Pi.one_apply, mul_one]
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℂ → Matrix ((X × SignedPerm (Fin (n + 1))) × s)
      ((X × SignedPerm (Fin (n + 1))) × s) ℂ, R₁ = fun u' ↦ ((η : ℂ)⁻¹) •
        chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (u' * c₂ l)) c₁ := ⟨_, rfl⟩
  obtain ⟨Q₁, hQ₁⟩ : ∃ Q₁ : ℂ → Matrix (B × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ,
      Q₁ = fun u' ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ (ψ * U₂ u') v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
          d₁ a.1.1 := ⟨_, rfl⟩
  obtain ⟨Q'₁, hQ'₁⟩ : ∃ Q'₁ : ℂ → Matrix ((X × SignedPerm (Fin (n + 1))) × s) (B × s) ℂ,
      Q'₁ = fun u' ↦ -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ (ψ * U₂ u') v.1)) := ⟨_, rfl⟩
  have e1' : ∀ u', ((fun v : X × SignedPerm (Fin (n + 1)) ↦ (ψ * U₂ u') v.1) *
      fun v ↦ U₁ 0 v.1) = fun v ↦ (ψ * U₂ u') v.1 := fun u' ↦ funext fun v ↦ by
    simp only [Pi.mul_apply, hU₁0, Pi.one_apply, mul_one]
  have h1R : ∀ u', HasDerivAt (fun u ↦ R u u') (R₁ u') 0 := fun u' ↦ by
    rw [hR, hR₁]
    open scoped Matrix.Norms.Elementwise in
    refine ((hasDerivAt_chamberDiracC_mul_exp p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
      (fun l ↦ z l * Complex.exp (u' * c₂ l)) c₁ 0).const_smul ((η : ℂ)⁻¹)).congr_deriv ?_
    simp only [zero_mul, Complex.exp_zero, mul_one]
  have h1Q : ∀ u', HasDerivAt (fun u ↦ Q u u') (Q₁ u') 0 := fun u' ↦ by
    rw [hQ, hQ₁]
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivAt_blockAverageUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U₂ u') v.1)
      (fun v ↦ d₁ v.1) (u := fun r v ↦ U₁ r v.1) (fun r v ↦ hU₁ r v.1) 0).congr_deriv ?_
    exact congrArg (fun φ ↦ blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) φ *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1) (e1' u')
  have h1Q' : ∀ u', HasDerivAt (fun u ↦ Q' u u') (Q'₁ u') 0 := fun u' ↦ by
    rw [hQ', hQ'₁]
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivAt_blockLiftUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U₂ u') v.1)
      (fun v ↦ d₁ v.1) (u := fun r v ↦ U₁ r v.1) (fun r v ↦ hU₁ r v.1) 0).congr_deriv ?_
    exact congrArg (fun φ ↦ -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      d₁ a.1.1) * blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) φ))
        (e1' u')
  have h2R : HasDerivAt (R 0) (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ z c₂) 0 := by
    rw [show R 0 = fun u' ↦ ((η : ℂ)⁻¹) • chamberDiracC p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
      (fun l ↦ z l * Complex.exp (u' * c₂ l)) from funext hR0]
    open scoped Matrix.Norms.Elementwise in
    refine ((hasDerivAt_chamberDiracC_mul_exp p γ w ρ (ρ / 2 * ∑ i, w i + η * μ) z c₂
      0).const_smul ((η : ℂ)⁻¹)).congr_deriv ?_
    congr 2
    funext l
    simp only [zero_mul, Complex.exp_zero, mul_one]
  have h2Q : HasDerivAt (Q 0)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1) 0 := by
    rw [show Q 0 = fun u' ↦ blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U₂ u') v.1) from funext hQ0]
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivAt_blockAverageUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d₂ v.1)
      (u := fun r v ↦ U₂ r v.1) (fun r v ↦ hU₂ r v.1) 0).congr_deriv ?_
    exact congrArg (fun φ ↦ blockAverageUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) φ *
        diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1) e2
  have h2Q' : HasDerivAt (Q' 0)
      (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1) *
        blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1))) 0 := by
    rw [show Q' 0 = fun u' ↦ blockLiftUnits (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ (ψ * U₂ u') v.1) from funext hQ'0]
    open scoped Matrix.Norms.Elementwise in
    refine (hasDerivAt_blockLiftUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d₂ v.1)
      (u := fun r v ↦ U₂ r v.1) (fun r v ↦ hU₂ r v.1) 0).congr_deriv ?_
    exact congrArg (fun φ ↦ -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      d₂ a.1.1) * blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) φ)) e2
  -- the mixed derivatives vanish (`hasDerivAt_terminalFineMapsDeriv_blockMaps_of_separated` in
  -- the coordinates `v = (u, u')`): every entry of the chamber Dirac matrix reads one bond, whose
  -- charges along `c₁` and `c₂` have zero product, and every phase reads one site
  have hch : ∀ x : X × SignedPerm (Fin (n + 1)), (∀ i, bondChargeC p c₁ x i = 0) ∨
      ∀ i, bondChargeC p c₂ x i = 0 := by
    intro x
    have hoff : ∀ (c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (i : Fin (n + 2)),
        i ≠ Fin.last (n + 1) → bondChargeC p c x i = 0 := fun c i hi ↦ by
      unfold bondChargeC
      rw [ite_eq_right hi]
    rcases mul_eq_zero.1 (hsepc x (Fin.last (n + 1))) with h | h
    · refine Or.inl fun i ↦ ?_
      by_cases hi : i = Fin.last (n + 1)
      · rw [hi]
        exact h
      · exact hoff c₁ i hi
    · refine Or.inr fun i ↦ ?_
      by_cases hi : i = Fin.last (n + 1)
      · rw [hi]
        exact h
      · exact hoff c₂ i hi
  have hbp : ∀ (x : X × SignedPerm (Fin (n + 1))) (u u' : ℂ) (i : Fin (n + 2)),
      bondPhaseC p (fun l ↦ z l * Complex.exp (u' * c₂ l) * Complex.exp (u * c₁ l)) x i =
        bondPhaseC p z x i * Complex.exp (u' * bondChargeC p c₂ x i) *
          Complex.exp (u * bondChargeC p c₁ x i) := fun x u u' i ↦ by
    rw [bondPhaseC_mul_exp p (fun l ↦ z l * Complex.exp (u' * c₂ l)) c₁ u x i,
      bondPhaseC_mul_exp p z c₂ u' x i]
  have h01 : (1 : Fin 2) ∈ ({0}ᶜ : Set (Fin 2)) := Set.mem_compl_singleton_iff.2 (by decide)
  have h10 : (0 : Fin 2) ∈ ({1}ᶜ : Set (Fin 2)) := Set.mem_compl_singleton_iff.2 (by decide)
  have hRs : ∀ a a' : (X × SignedPerm (Fin (n + 1))) × s,
      DependsOn (fun v : Fin 2 → ℂ ↦ R (v 0) (v 1) a a') {0}ᶜ ∨
        DependsOn (fun v : Fin 2 → ℂ ↦ R (v 0) (v 1) a a') {1}ᶜ := by
    intro a a'
    rcases hch a.1 with h | h
    · refine Or.inl fun v v' hvv ↦ ?_
      simp only [hR, Matrix.smul_apply]
      rw [chamberDiracC_row_congr p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (z := fun l ↦ z l * Complex.exp (v 1 * c₂ l) * Complex.exp (v 0 * c₁ l))
        (z' := fun l ↦ z l * Complex.exp (v' 1 * c₂ l) * Complex.exp (v' 0 * c₁ l)) a
        (fun i ↦ by rw [hbp, hbp, h i, hvv 1 h01, mul_zero, mul_zero]) a']
    · refine Or.inr fun v v' hvv ↦ ?_
      simp only [hR, Matrix.smul_apply]
      rw [chamberDiracC_row_congr p γ w ρ (ρ / 2 * ∑ i, w i + η * μ)
        (z := fun l ↦ z l * Complex.exp (v 1 * c₂ l) * Complex.exp (v 0 * c₁ l))
        (z' := fun l ↦ z l * Complex.exp (v' 1 * c₂ l) * Complex.exp (v' 0 * c₁ l)) a
        (fun i ↦ by rw [hbp, hbp, h i, hvv 0 h10, mul_zero, mul_zero]) a']
  have hψs : ∀ v v' : X × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      DependsOn (fun u : Fin 2 → ℂ ↦ (ψ * U₂ (u 1) * U₁ (u 0)) v.1) {0}ᶜ ∨
        DependsOn (fun u : Fin 2 → ℂ ↦ (ψ * U₂ (u 1) * U₁ (u 0)) v'.1) {1}ᶜ := by
    intro v v' hvv
    by_cases h1 : d₁ v.1 = 0
    · have hU : ∀ r, U₁ r v.1 = 1 := fun r ↦ Units.ext (by
        rw [hU₁, h1, mul_zero, Complex.exp_zero, Units.val_one])
      refine Or.inl fun u u' huu ↦ ?_
      simp only [Pi.mul_apply, hU, mul_one, huu 1 h01]
    · have h2 : d₂ v'.1 = 0 := by
        by_contra h2
        have h3 := hdP₂ _ h2
        rw [← hvv] at h3
        exact Finset.disjoint_left.1 hP (hdP₁ _ h1) h3
      have hU : ∀ r, U₂ r v'.1 = 1 := fun r ↦ Units.ext (by
        rw [hU₂, h2, mul_zero, Complex.exp_zero, Units.val_one])
      refine Or.inr fun u u' huu ↦ ?_
      simp only [Pi.mul_apply, hU, mul_one, huu 0 h10]
  have hu0 : ∀ w : ℂ, Function.update (0 : Fin 2 → ℂ) 1 w 0 = 0 := fun w ↦
    Function.update_of_ne (by decide) _ _
  have hu1 : ∀ w : ℂ, Function.update (0 : Fin 2 → ℂ) 1 w 1 = w := fun w ↦
    Function.update_self _ _ _
  have huu0 : ∀ w z' : ℂ, Function.update (Function.update (0 : Fin 2 → ℂ) 1 w) 0 z' 0 = z' :=
    fun w z' ↦ Function.update_self _ _ _
  have huu1 : ∀ w z' : ℂ, Function.update (Function.update (0 : Fin 2 → ℂ) 1 w) 0 z' 1 = w :=
    fun w z' ↦ by rw [Function.update_of_ne (show (1 : Fin 2) ≠ 0 by decide), hu1]
  have H := hasDerivAt_terminalFineMapsDeriv_blockMaps_of_separated (s := s)
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v : Fin 2 → ℂ ↦ R (v 0) (v 1))
    (fun (u : Fin 2 → ℂ) (v : X × SignedPerm (Fin (n + 1))) ↦ (ψ * U₂ (u 1) * U₁ (u 0)) v.1)
    R₁ Q₁ Q'₁
    (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1)
    (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1) *
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1)))
    (t := 0) 0 1 b hRs hψs
    (Filter.Eventually.of_forall fun w ↦ by
      simp only [huu0, huu1, Pi.zero_apply]
      exact h1R w)
    (Filter.Eventually.of_forall fun w ↦ by
      simp only [huu0, huu1, Pi.zero_apply]
      have h := h1Q w
      rw [hQ] at h
      exact h)
    (Filter.Eventually.of_forall fun w ↦ by
      simp only [huu0, huu1, Pi.zero_apply]
      have h := h1Q' w
      rw [hQ'] at h
      exact h)
    (by
      simp only [hu0, hu1, Pi.zero_apply]
      have h := h2Q
      rw [hQ] at h
      exact h)
    (by
      simp only [hu0, hu1, Pi.zero_apply]
      have h := h2Q'
      rw [hQ'] at h
      exact h)
  have h12F : HasDerivAt (fun u' ↦ terminalFineMapsDeriv b (Q 0 u') (Q' 0 u') (R₁ u') (Q₁ u')
      (Q'₁ u')) 0 0 := by
    have h := H.1
    simp only [hu0, hu1, Pi.zero_apply] at h
    rw [hQ, hQ']
    exact h
  have h12Q' : HasDerivAt Q'₁ 0 0 := H.2
  have h12Q : HasDerivAt Q₁ 0 0 := by
    have hQ₁e : Q₁ = fun u' ↦ Q 0 u' * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
        d₁ a.1.1 := funext fun u' ↦ by rw [hQ₁, hQ0]
    rw [hQ₁e]
    open scoped Matrix.Norms.Elementwise in
    refine (h2Q.matrix_mul (hasDerivAt_const (0 : ℂ)
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1))).congr_deriv ?_
    have hz : ∀ a : (X × SignedPerm (Fin (n + 1))) × s, d₂ a.1.1 * d₁ a.1.1 = 0 := fun a ↦ by
      rw [mul_comm]
      exact hdd a.1
    simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc, diagonal_mul_diagonal, hz,
      diagonal_zero]
  have hR₁0 : R₁ 0 = ((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ z c₁ := by
    rw [hR₁]
    simp only [zero_mul, Complex.exp_zero, mul_one]
  have hQ₁0 : Q₁ 0 = blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1 := by
    rw [hQ₁]
    simp only [hU₂0, mul_one]
  have hQ'₁0 : Q'₁ 0 = -((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1) *
      blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (fun v ↦ ψ v.1)) := by
    rw [hQ'₁]
    simp only [hU₂0, mul_one]
  have e := blockedOperatorC_eq_terminalFineMaps p γ w ρ β η b μ hw hη.ne' z ψ
  have hF0 : IsUnit (terminalFineMaps (R 0 0) (Q 0 0) (Q' 0 0) b).det := by
    rw [hR00, hQ00, hQ'00, ← e]
    exact hF
  have hS0 : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (terminalPropagatorMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
        CF * Real.exp (-(γF * dY y y')) := fun y y' ↦ by
    rw [hR00, hQ00, hQ'00]
    have h1 := hS y y'
    rw [e] at h1
    exact h1
  have hH0 : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      Prod.fst (terminalFieldMaps (R 0 0) (Q 0 0) (Q' 0 0) b) y y' ≤
        CF * Real.exp (-(γF * dY y y')) := fun y y' ↦ by
    rw [hR00, hQ00, hQ'00, smul_chamberDiracC_eq_add p γ w ρ hw hη.ne' μ]
    exact hH y y'
  have hdP₁' : ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖d₁ v.1‖ ≤ 3 / 2 * ε₁ * (if β v.1 ∈ P₁ then 1 else 0) := fun v ↦ hd₁ v.1
  have hdP₂' : ∀ v : X × SignedPerm (Fin (n + 1)),
      ‖d₂ v.1‖ ≤ 3 / 2 * ε₂ * (if β v.1 ∈ P₂ then 1 else 0) := fun v ↦ hd₂ v.1
  have hFB : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0)
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ z c₁)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₁ a.1.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1)))) y y' ≤
      ε₁ * ((if y = y' then 15 else 0) + (if nbr y y' then 8 else 0)) *
        (if y ∈ P₁ ∧ y' ∈ P₁ then 1 else 0) := fun y y' ↦ by
    rw [hQ00, hQ'00]
    exact blockMajorant_terminalFineMapsDeriv_coarseCurve_le p γ w ρ β hη hb0 hb1 hnbr hε₁ hθ hh
      hθh h𝔦 hcP₁ hcε₁ hhop hz₁ ψ hψ hψ' d₁ hd₁ y y'
  have hFB' : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
      (fun a ↦ β a.1.1) (terminalFineMapsDeriv b (Q 0 0) (Q' 0 0)
        (((η : ℂ)⁻¹) • chamberDiracDerivC p γ w ρ z c₂)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d₂ a.1.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1)))) y y' ≤
      ε₂ * ((if y = y' then 15 else 0) + (if nbr y y' then 8 else 0)) *
        (if y ∈ P₂ ∧ y' ∈ P₂ then 1 else 0) := fun y y' ↦ by
    rw [hQ00, hQ'00]
    exact blockMajorant_terminalFineMapsDeriv_coarseCurve_le p γ w ρ β hη hb0 hb1 hnbr hε₂ hθ hh
      hθh h𝔦 hcP₂ hcε₂ hhop hz₂ ψ hψ hψ' d₂ hd₂ y y'
  have hQt : ∀ y z', blockMajorant Prod.fst
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) (Q 0 0) y z' ≤
        3 / 2 * (if y = z' then 1 else 0) := fun y z' ↦ by
    rw [hQ00]
    exact blockMajorant_blockAverageUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ ψ v.1) (by norm_num) hψ32 y z'
  have hQB : ∀ (d : X → ℂ) (ε : ℝ) (P : Finset B), 0 ≤ ε →
      (∀ v : X × SignedPerm (Fin (n + 1)), ‖d v.1‖ ≤ 3 / 2 * ε * (if β v.1 ∈ P then 1 else 0)) →
      ∀ y z', blockMajorant Prod.fst (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (fun v ↦ ψ v.1) * diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) y z' ≤
        9 / 4 * ε * (if y = z' ∧ y ∈ P then 1 else 0) := fun d ε P hε hdP y z' ↦ by
    have h' := blockMajorant_blockAverageUnits_mul_diagonal_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d v.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hdP y z' (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if y = z' ∧ y ∈ P then 1 else 0) := h'
      _ = _ := by ring
  have hQ'B : ∀ (d : X → ℂ) (ε : ℝ) (P : Finset B), 0 ≤ ε →
      (∀ v : X × SignedPerm (Fin (n + 1)), ‖d v.1‖ ≤ 3 / 2 * ε * (if β v.1 ∈ P then 1 else 0)) →
      ∀ z' y, blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1)
            (fun v ↦ ψ v.1))) z' y ≤
        9 / 4 * ε * (if z' = y ∧ y ∈ P then 1 else 0) := fun d ε P hε hdP z' y ↦ by
    rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦ ψ v.1) (fun v ↦ d v.1)
      (by norm_num) (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hdP z' y (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if z' = y ∧ z' ∈ P then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : z' = y
          · subst hzy
            ring
          · simp [hzy]
  have hH₁₂ := hasDerivAt_terminalFieldMapsDeriv (R := R) (Q := Q) (Q' := Q') (R₁ := R₁)
    (Q₁ := Q₁) (Q'₁ := Q'₁) (b := b) h2R h2Q h2Q' h12F h12Q' hF0
  have hmat := hasDerivAt_deriv_terminalCoarseMaps (R := R) (Q := Q) (Q' := Q') (R₁ := R₁)
    (Q₁ := Q₁) (Q'₁ := Q'₁) (b := b) h1R h1Q h1Q' h2R h2Q h2Q' h12Q hH₁₂ hF0
  have hK : HasDerivAt
      (fun u' ↦ deriv (fun u ↦ terminalCoarseMaps (R u u') (Q u u') (Q' u u') b) 0)
      (deriv (fun u' ↦ deriv (fun u ↦ terminalCoarseMaps (R u u') (Q u u') (Q' u u') b) 0) 0)
      0 := by
    open scoped Matrix.Norms.Elementwise in
    exact hmat.differentiableAt.hasDerivAt
  refine ⟨deriv (fun u' ↦ deriv (fun u ↦ terminalCoarseMaps (R u u') (Q u u') (Q' u u') b) 0) 0,
    fun j j' ↦ ?_, fun j y' ↦ ?_⟩
  · have hev := eventually_isUnit_det_terminalFineMaps (b := b) h2R h2Q h2Q' hF0
    refine (?_ : HasDerivAt (fun u' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
        deriv (fun u ↦ terminalCoarseMaps (R u u') (Q u u') (Q' u u') b) 0 (ofLex j).1
          (ofLex j').1 else 0) _ 0).congr_of_eventuallyEq ?_
    · split_ifs
      · exact hasDerivAt_pi.1 (hasDerivAt_pi.1 hK (ofLex j).1) (ofLex j').1
      · exact hasDerivAt_const _ _
    · filter_upwards [hev] with u' hu'
      have hD : HasDerivAt (fun u ↦ terminalCoarseMaps (R u u') (Q u u') (Q' u u') b)
          (terminalCoarseMapsDeriv b (R 0 u') (Q 0 u') (Q' 0 u')
            (R₁ u') (Q₁ u') (Q'₁ u')) 0 :=
        hasDerivAt_terminalCoarseMaps (h1R u') (h1Q u') (h1Q' u') hu'
      have hfun : ∀ u, coarseOperatorC p γ w ρ β η b μ
          (fun l ↦ z l * Complex.exp (u' * c₂ l) * Complex.exp (u * c₁ l)) (ψ * U₂ u' * U₁ u) =
          terminalCoarseMaps (R u u') (Q u u') (Q' u u') b := fun u ↦ by
        rw [hR, hQ, hQ']
        exact coarseOperatorC_eq_terminalCoarseMaps p γ w ρ β η b μ hw hη.ne' _ _
      split_ifs with hc
      · have hE : HasDerivAt (fun u ↦ (coarseOperatorC p γ w ρ β η b μ
            (fun l ↦ z l * Complex.exp (u' * c₂ l) * Complex.exp (u * c₁ l))
            (ψ * U₂ u' * U₁ u) - D₀) (ofLex j).1 (ofLex j').1)
            (terminalCoarseMapsDeriv b (R 0 u') (Q 0 u') (Q' 0 u')
              (R₁ u') (Q₁ u') (Q'₁ u') (ofLex j).1 (ofLex j').1) 0 :=
          ((hasDerivAt_pi.1 (hasDerivAt_pi.1 hD (ofLex j).1) (ofLex j').1).sub_const
            (D₀ (ofLex j).1 (ofLex j').1)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun u ↦ by simp only [Matrix.sub_apply, hfun u])
        have hDd : deriv (fun u ↦ terminalCoarseMaps (R u u') (Q u u') (Q' u u') b) 0 =
            terminalCoarseMapsDeriv b (R 0 u') (Q 0 u') (Q' 0 u')
              (R₁ u') (Q₁ u') (Q'₁ u') := by
          open scoped Matrix.Norms.Elementwise in
          exact hD.deriv
        rw [hE.deriv, hDd]
      · exact deriv_const _ _
  · exact sum_norm_barredRows_deriv_deriv_terminalCoarseMaps_le
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β a.1.1) Prod.fst
      (R := R) (Q := Q) (Q' := Q') (R₁ := R₁) (Q₁ := Q₁) (Q'₁ := Q'₁)
      (b := b) dY h1R h1Q h1Q' h2R h2Q h2Q' h12F h12Q h12Q' hF0 hd0 hdYtri hγ hγ1 hnbr6 hnbrd
      hε₁ hε₂ hC hM hb0 hb1 hS0 hH0 (fun y y' ↦ by rw [hR₁0, hQ₁0, hQ'₁0]; exact hFB y y') hFB'
      hQt (fun y z' ↦ by rw [hQ₁0]; exact hQB d₁ ε₁ P₁ hε₁ hdP₁' y z')
      (hQB d₂ ε₂ P₂ hε₂ hdP₂') (fun z' y ↦ by rw [hQ'₁0]; exact hQ'B d₁ ε₁ P₁ hε₁ hdP₁' z' y)
      (hQ'B d₂ ε₂ P₂ hε₂ hdP₂') j y'

end AbelianGauge

namespace AbelianGauge

/-- **The mixed derivative of the coarse kernel of the stop at a real base and its row chain, a
REDUCTION on the base** (QED3.tex 31a47c5 prop:interacting-local-insertions,
eq:interacting-coarse-mixed l.17479–17488, at `K(t) = D_*(A₀ + 𝒞(t)) - D₀` with a real base `A₀`
of `𝒲`, l.17416–17422, eq:interacting-tree-interaction l.18499–18506, along two marks `c ≠ c'` of
`𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, at every `t` of `𝔻(t_x^+)`, l.17919–17935). PREMISE, named
first: `‖F_k(A₀)⁻¹‖_a ≤ 𝒮` in the weight `e^{a d}`, `0 ≤ a ≤ 1`, `𝒮 ≥ 1`, as in
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`. WEAKER THAN THE PRINT,
said first: the decay `E = e^{-a d}` with `C_H = 203 M (3𝒮)²`; `ε_c = L^k |q| M_c`; the sets
`P_c`, `P_{c'}` with the print's defining property are hypotheses on the copies. The print's
separation `d(P_c, P_{c'}) ≥ M + 2` is replaced by the weaker `P_c ∩ P_{c'} = ∅`. Under the
stop clause and `2 g_1 · 1328 𝒮² e_*^{2ε} ≤ 1/2`, for every `t` of the polydisc, marks `c ≠ c'`,
bounds `M_c`, `M_{c'}`, disjoint sets `P_c`, `P_{c'}`, `M ≥ 1` and matrix `D₀`: the
`t_c`-derivative at `t` of the barred rows of `D_*(A₀ + 𝒞(t)) - D₀`, as a function of `t_{c'}`, has
at `t` the derivative given by the barred rows of a matrix `K₂` (`hdA₁`), and a row of it summed
over a coarse block `y'` is at most `C_H² ε_c ε_{c'} ∑_{z ∈ P_c, z' ∈ P_{c'}}
(E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))` (`hrow₂`). Proof: the terminal input at
the base (`terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base`) and the mixed row chain
(`exists_hasDerivAt_deriv_barredRows_coarseOperatorC_and_sum_norm_le_of_decay`). -/
theorem exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hLo : Odd L) (hL : 1 < L) (k : ℕ)
    (hk : 1 ≤ k) (N' : ℕ) [NeZero N'] [NeZero (L ^ k * N')] {μ μm : ℝ} (hμm0 : 0 < μm)
    (hμm : μm ≤ μ) (q : ℝ) (A₀ : LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℂ)
    (hA₀ : ∀ l, (A₀ l).im = 0) {σ : Type*} [Fintype σ] [DecidableEq σ]
    (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
    {e es h Cβ ε a 𝒮 : ℝ} (hes0 : 0 < es) (hes1 : es ≤ 1) (hh : 0 < h) (hCβ : 0 < Cβ)
    (hesh : es ≤ e * √h) (hε : 0 ≤ ε) (hqe : |q| ≤ es)
    (hĉ : ∀ (t : σ → ℂ) l,
      ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e))
    (ha : 0 ≤ a) (ha1 : a ≤ 1) (h𝒮 : 1 ≤ 𝒮)
    (hS : (blockMajorantNorm (expWeight a fun y y' : Fin 3 → ZMod N' ↦
        (ZMod.torusSupDist y y' : ℝ))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (fun v : ((Fin 3 → ZMod (L ^ k * N')) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
        torusBlockIndex (L ^ k) N' (siteCast rfl v.1.1))
      (blockedOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ (linkPhaseC q A₀)
        (chamberSitePhase L k q A₀))⁻¹ : ℝ) ≤ 𝒮)
    (hcond : 2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * es ^ (2 * ε) ≤ 1 / 2)
    (t : σ → ℂ)
    (ht : t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)))
    (c c' : σ) (hcc' : c ≠ c') (Mc Mc' : ℝ) (hMc : ∀ l, |ĉ c l| ≤ Mc)
    (hMc' : ∀ l, |ĉ c' l| ≤ Mc') (P P' : Finset (Fin 3 → ZMod N')) (hPP' : Disjoint P P')
    (hP : ∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P)
    (hP' : ∀ l, ĉ c' l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P' ∧
      torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P')
    (M : ℝ) (hM : 1 ≤ M)
    (D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2))
      ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ) :
      ∃ K₂ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          deriv (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + A₀))
              (chamberSitePhase L k q (∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + A₀)) -
              D₀) (ofLex j).1 (ofLex j').1 else 0) (t c))
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0)
          (t c')) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          (203 * M * (3 * 𝒮) ^ 2) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) *
            ((L : ℝ) ^ k * |q| * Mc') * ∑ z ∈ P, ∑ z' ∈ P',
            (Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z z' : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z' y' : ℝ))) +
              Real.exp (-(a * (ZMod.torusSupDist (ofLex j).1.1 z' : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z' z : ℝ))) *
                Real.exp (-(a * (ZMod.torusSupDist z y' : ℝ)))) := by
  obtain ⟨hFt, -, hSt, hHt⟩ :=
    terminalInput_expWeight_sum_mark_of_mem_polydisc_of_base hρ hρ1 L hLo hL k hk N' hμm0 hμm q
      A₀ hA₀ ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ ha ha1 h𝒮 hS hcond t ht
  obtain ⟨hMt, h𝔦t, -⟩ :=
    insertion_bounds_of_mem_polydisc L k hL ĉ hμm0 hes0 hes1 hh hCβ hesh hε hqe hĉ h𝒮 hcond ht
  have hL1 : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hL0 k
  have hLk1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ hL1.le
  have hMc0 : 0 ≤ Mc := (abs_nonneg _).trans (hMc ⟨0, 0⟩)
  have hη : (0 : ℝ) < ((L ^ k : ℕ) : ℝ)⁻¹ := by positivity
  have hb1 : blockPenaltyCoeff (L : ℝ) k ≤ 1 := blockPenaltyCoeff_le_one hL1 hk
  have hbm : 1 - (L : ℝ)⁻¹ ≤ blockPenaltyCoeff (L : ℝ) k := sub_le_blockPenaltyCoeff hL1 hk
  have hbm0 : 0 < 1 - (L : ℝ)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hL1)
  have hMc0' : 0 ≤ Mc' := (abs_nonneg _).trans (hMc' ⟨0, 0⟩)
  have him : ∀ l, |q * ((∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) l).im| ≤
        |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by
    intro l
    have hA0' : (A₀ l).im = 0 := hA₀ l
    rw [Pi.add_apply, Complex.add_im, hA0', add_zero, abs_mul]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (hMt l)) (abs_nonneg _)
  have hs : 0 < √h := Real.sqrt_pos.2 hh
  have he : 0 < e := pos_of_mul_pos_left (hes0.trans_le hesh) hs.le
  have hqM : |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤ 1 / 4 :=
    calc |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) ≤
          (L : ℝ) ^ k * (|q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) :=
          le_mul_of_one_le_left (by positivity) hLk1
      _ = (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by ring
      _ ≤ 1 / 4 := h𝔦t
  have h𝔦0 : 0 ≤ (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k) := by positivity
  have hψb : ∀ x, ‖(chamberSitePhase L k q (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) x : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) / 2) ∧
      ‖(((chamberSitePhase L k q (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀) x)⁻¹ : ℂˣ) : ℂ)‖ ≤
        Real.exp (3 * ((L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) / 2) := by
    intro x
    have hP' := norm_expPhaseC_nestedPhaseMap_le (ZMod.torusCast (L ^ k * N')) L k
      ZMod.torusLift hLo h𝔦0
      (fun b ↦ (∑ c', t c' • (fun l ↦ (ĉ c' l : ℂ)) + A₀)
        (LatticeLink.equivCubicalCell.symm b))
      (fun l ↦ by
        rw [Real.norm_eq_abs]
        refine (him _).trans (le_of_eq ?_)
        rw [eq_div_iff hLk.ne']
        ring) (x, 1)
    refine ⟨hP'.1.trans_eq ?_, hP'.2.trans_eq ?_⟩ <;> congr 1 <;> push_cast <;> ring
  have hzb : ∀ x, ‖bondPhaseC (ZMod.torusCast (L ^ k * N')) (linkPhaseC q (∑ c', t c' •
      (fun l ↦ (ĉ c' l : ℂ)) + A₀)) x
        (Fin.last 3)‖ ≤ Real.exp (1 / 4) := by
    intro x
    unfold bondPhaseC
    split_ifs
    · exact (norm_exp_I_mul_le_and_inv_le ((him _).trans hqM)).1
    · exact (norm_exp_I_mul_le_and_inv_le ((him _).trans hqM)).2
    · rw [norm_one]
      exact Real.one_le_exp (by norm_num)
  have hhop : ∀ (r : SignedPerm (Fin 3)) (a : Fin 2 ⊕ Fin 2), ∑ a',
      ‖bondHopping chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ r (Fin.last 3) a a'‖ ≤
        3 * (ρ + 1) := fun r a ↦ by
    refine (sum_norm_bondHopping_last_le_of_rows (γ := chamberGamma)
      (fun μ a ↦ (sum_norm_fromBlocks_pauli_apply μ a).le) _ ρ r a).trans (le_of_eq ?_)
    norm_num [Fin.last, abs_of_nonneg hρ]
  have hθh : Real.exp (1 / 4) * (3 * (ρ + 1)) ≤ 8 := by
    have h43 := exp_one_div_four_le
    nlinarith [mul_nonneg (sub_nonneg.2 h43) (by linarith : (0 : ℝ) ≤ 3 * (ρ + 1))]
  have hcb : ∀ (d : σ) (Md : ℝ), (∀ l, |ĉ d l| ≤ Md) → ∀ b,
      ‖Complex.I * q * (ĉ d (LatticeLink.equivCubicalCell.symm b) : ℂ)‖ ≤ |q| * Md :=
    fun d Md hMd b ↦ by
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      exact mul_le_mul_of_nonneg_left (hMd _) (abs_nonneg _)
  have hcε : ∀ (d : σ) (Md : ℝ), (∀ l, |ĉ d l| ≤ Md) → ∀ x,
      ‖bondChargeC (ZMod.torusCast (L ^ k * N'))
        (fun b ↦ Complex.I * q * (ĉ d (LatticeLink.equivCubicalCell.symm b) : ℂ)) x
          (Fin.last 3)‖ ≤ ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Md) := fun d Md hMd x ↦ by
    have hηε : ((L ^ k : ℕ) : ℝ)⁻¹ * ((L : ℝ) ^ k * |q| * Md) = |q| * Md := by
      push_cast
      field_simp
    rw [hηε]
    unfold bondChargeC
    split_ifs with h1 h2
    · exact hcb d Md hMd _
    · rw [norm_neg]
      exact hcb d Md hMd _
    · exact absurd rfl h1
  have hdP : ∀ (d : σ) (Md : ℝ), (∀ l, |ĉ d l| ≤ Md) → ∀ Pd : Finset (Fin 3 → ZMod N'),
      (∀ l, ĉ d l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ Pd ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ Pd) →
      ∀ x : Fin 3 → ZMod (L ^ k * N'), ‖Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
          (fun b ↦ (ĉ d (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1)‖ ≤
        3 / 2 * ((L : ℝ) ^ k * |q| * Md) *
          (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ Pd then 1 else 0) :=
    fun d Md hMd Pd hPd x ↦ by
      have hJ := norm_nestedPhaseMap_le_of_support hLo k N' (ĉ d) hMd
        (fun l hl ↦ (hPd l hl).1) x
      simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul]
      calc _ ≤ |q| * (3 / 2 * ((L : ℝ) ^ k * Md) *
            (if torusBlockIndex (L ^ k) N' (siteCast rfl x) ∈ Pd then 1 else 0)) :=
            mul_le_mul_of_nonneg_left hJ (abs_nonneg _)
        _ = _ := by ring
  have hsum : ∀ (g : σ → ℂ) (d : σ) (a : ℂ),
      ∑ c'', Function.update g d a c'' • (fun l ↦ (ĉ c'' l : ℂ)) =
        ∑ c'', g c'' • (fun l ↦ (ĉ c'' l : ℂ)) + (a - g d) • (fun l ↦ (ĉ d l : ℂ)) := by
    intro g d a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ d), Function.update_self]
    have hS : ∑ x ∈ univ.erase d, Function.update g d a x • (fun l ↦ (ĉ x l : ℂ)) =
        ∑ x ∈ univ.erase d, g x • (fun l ↦ (ĉ x l : ℂ)) :=
      Finset.sum_congr rfl fun x hx ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [hS, sub_smul]
    abel
  have hsplit : ∀ w z : ℂ, ∑ c'', Function.update (Function.update t c' w) c z c'' •
      (fun l ↦ (ĉ c'' l : ℂ)) + A₀ =
      (z - t c) • (fun l ↦ (ĉ c l : ℂ)) + ((w - t c') • (fun l ↦ (ĉ c' l : ℂ)) +
        (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀)) := by
    intro w z
    rw [hsum, hsum, Function.update_of_ne hcc']
    abel
  obtain ⟨K₂, hK₂, hrow₂⟩ :=
    exists_hasDerivAt_deriv_barredRows_coarseOperatorC_and_sum_norm_le_of_decay
    (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
    (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x)) (η := ((L ^ k : ℕ) : ℝ)⁻¹)
    (b := blockPenaltyCoeff L k) μ sum_smul_bondDirection_standard hη (hbm0.le.trans hbm) hb1
    (nbr := fun z z' : Fin 3 → ZMod N' ↦ ∃ ν, z' = z + Pi.single ν 1 ∨ z = z' + Pi.single ν 1)
    (fun x ↦ by
      simpa only [siteCast_rfl] using
        torusBlockIndex_chamberNeighbor_last (fun ν ↦ ZMod.torusCast_single _ ν) x)
    card_filter_faceNeighbour_le (dY := fun y y' ↦ (ZMod.torusSupDist y y' : ℝ))
    (fun y ↦ by rw [ZMod.torusSupDist_self, Nat.cast_zero])
    (fun x y z ↦ by exact_mod_cast ZMod.torusSupDist_triangle x y z)
    (fun z z' hzz ↦ by exact_mod_cast torusSupDist_le_one_of_faceNeighbour hzz)
    (z := linkPhaseC q (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀))
    (c₁ := fun b ↦ Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ))
    (c₂ := fun b ↦ Complex.I * q * (ĉ c' (LatticeLink.equivCubicalCell.symm b) : ℂ))
    hPP' (ε₁ := (L : ℝ) ^ k * |q| * Mc) (ε₂ := (L : ℝ) ^ k * |q| * Mc')
    (θ := Real.exp (1 / 4)) (h := 3 * (ρ + 1))
    (𝔦 := (L : ℝ) ^ k * |q| * (‖t‖ * (Cβ / e) / (L : ℝ) ^ k)) (γF := a)
    (CF := 3 * 𝒮) (M := M) (by positivity) (by positivity)
    (Real.exp_pos _).le (by positivity) hθh h𝔦t
    (fun x hx ↦ bondChargeC_ne_zero_mem_of_support L k N' q (ĉ c) hP x hx)
    (fun x hx ↦ bondChargeC_ne_zero_mem_of_support L k N' q (ĉ c') hP' x hx)
    (hcε c Mc hMc) (hcε c' Mc' hMc') hhop
    (chamberSitePhase L k q (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀))
    (U₁ := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
      (Complex.exp_ne_zero _))
    (U₂ := fun r x ↦ Units.mk0 (Complex.exp (r * (Complex.I * q *
      nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
        (fun b ↦ (ĉ c' (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
      (Complex.exp_ne_zero _))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))
    (fun x ↦ Complex.I * q * nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
      (fun b ↦ (ĉ c' (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (hdP c Mc hMc P hP) (hdP c' Mc' hMc' P' hP')
    (fun x _ ↦ hzb x) (fun x _ ↦ hzb x) (fun x ↦ (hψb x).1) (fun x ↦ (hψb x).2)
    ha ha1 (by linarith) hM hFt
    (fun y y' ↦ (hSt y y').trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
    hHt D₀
  refine ⟨K₂, fun j j' ↦ ?_, hrow₂⟩
  have hlink : ∀ w z : ℂ, linkPhaseC q (∑ c'', Function.update (Function.update t c' w) c z c'' •
      (fun l ↦ (ĉ c'' l : ℂ)) + A₀) =
      fun l ↦ linkPhaseC q (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀) l *
        Complex.exp ((w - t c') *
          (Complex.I * q * (ĉ c' (LatticeLink.equivCubicalCell.symm l) : ℂ))) *
        Complex.exp ((z - t c) *
          (Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm l) : ℂ))) := by
    intro w z
    rw [hsplit w z, linkPhaseC_smul_add, linkPhaseC_smul_add]
  have hsite : ∀ w z : ℂ, chamberSitePhase L k q (∑ c'',
      Function.update (Function.update t c' w) c z c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀) =
      chamberSitePhase L k q (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀) *
      (fun x ↦ Units.mk0 (Complex.exp ((w - t c') * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
          (fun b ↦ (ĉ c' (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
        (Complex.exp_ne_zero _)) *
      (fun x ↦ Units.mk0 (Complex.exp ((z - t c) * (Complex.I * q *
        nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
          (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
        (Complex.exp_ne_zero _)) := by
    intro w z
    rw [hsplit w z, chamberSitePhase_smul_add, chamberSitePhase_smul_add]
  simp only [hlink, hsite]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ → ℂ, G = fun u u' ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
      (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
        (fun l ↦ linkPhaseC q (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀) l *
          Complex.exp (u' * (Complex.I * q * (ĉ c' (LatticeLink.equivCubicalCell.symm l) : ℂ))) *
          Complex.exp (u * (Complex.I * q * (ĉ c (LatticeLink.equivCubicalCell.symm l) : ℂ))))
        (chamberSitePhase L k q (∑ c'', t c'' • (fun l ↦ (ĉ c'' l : ℂ)) + A₀) *
          (fun x ↦ Units.mk0 (Complex.exp (u' * (Complex.I * q *
            nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
              (fun b ↦ (ĉ c' (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
            (Complex.exp_ne_zero _)) *
          (fun x ↦ Units.mk0 (Complex.exp (u * (Complex.I * q *
            nestedPhaseMap (ZMod.torusCast (L ^ k * N')) L k ZMod.torusLift
              (fun b ↦ (ĉ c (LatticeLink.equivCubicalCell.symm b) : ℂ)) (x, 1))))
            (Complex.exp_ne_zero _))) - D₀) (ofLex j).1 (ofLex j').1 else 0 := ⟨_, rfl⟩
  have hK₂' : HasDerivAt (fun u' ↦ deriv (fun u ↦ G u u') 0)
      (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0) 0 := by
    rw [hG]
    exact hK₂ j j'
  have e3 : ∀ w : ℂ, deriv (fun z ↦ G (z - t c) (w - t c')) (t c) =
      deriv (fun u ↦ G u (w - t c')) 0 :=
    fun w ↦ (deriv_comp_sub_const (fun u ↦ G u (w - t c')) (t c) (t c)).trans (by rw [sub_self])
  refine (HasDerivAt.comp_sub_const (f := fun u' ↦ deriv (fun u ↦ G u u') 0) (t c') (t c')
    (by rw [sub_self]; exact hK₂')).congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  refine Eq.trans ?_ (e3 w)
  subst hG
  rfl

/-- **The coarse kernel of the stop at two marks with disjoint blocks: the mixed derivative and
the row chain of eq:interacting-coarse-mixed, the inputs discharged** (QED3.tex 31a47c5
prop:interacting-local-insertions, eq:interacting-coarse-mixed, l.17481–17488, proof
l.17543–17551 and l.17574–17608, at `K(t) = D_*(A_χ + 𝒞(t)) - D₀`,
eq:interacting-tree-interaction l.18499–18506, along the marks `t_c`, `t_{c'}` of
`𝒞(t) = ∑_c t_c ĉ_c`, l.17155–17158, at every `t` of `𝔻(t_x^+)`, l.17919–17935; `P_c`,
`P_{c'}` as in l.17347–17349). WEAKER THAN THE PRINT, said first: as
`exists_hasDerivAt_barredRows_coarseOperatorC_sum_mark_and_rows_le` (the base is the seam;
existential `C^F`, `γ^F` chosen after `ρ`; the decay `E = e^{-(γ^F/2) d}` with
`C_H = 203 M (3𝒮)²` in place of `E = e^{-γ^F d}` with `203 M (C^F)²`; `ε_c = L^k |q| M_c`; the
sets `P_c`, `P_{c'}` with the print's defining property are hypotheses on the copies). The
print's separation `d(P_c, P_{c'}) ≥ M + 2` is replaced by the weaker `P_c ∩ P_{c'} = ∅`. For
`0 < ρ ≤ 1` there are `C^F ≥ 1`, `0 < γ^F ≤ 1` with `1 ≤ 𝒮 = C^F (24/γ^F)³` such that, under the
hypotheses of that theorem, for every `t` of the polydisc, marks `c ≠ c'`, bounds `M_c`,
`M_{c'}`, disjoint sets `P_c`, `P_{c'}`, `M ≥ 1` and matrix `D₀`: the `t_c`-derivative at `t` of
the barred rows of `D_*(A_χ + 𝒞(t)) - D₀`, as a function of `t_{c'}`, has at `t` the derivative
given by the barred rows of a matrix `K₂` (the premise `hdA₁`), and a row of it
summed over a coarse block `y'` is at most `C_H² ε_c ε_{c'} ∑_{z ∈ P_c, z' ∈ P_{c'}}
(E(y, z) E(z, z') E(z', y') + E(y, z') E(z', z) E(z, y'))` (the premise `hrow₂` of
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` at `γ = γ^F/2`, `Q_c = P_c`).
The instance at the seam of
`exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base`. -/
theorem exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ CF ≥ 1, ∃ γF > 0, γF ≤ 1 ∧ 1 ≤ responseScaleConst CF γF ∧
      ∀ (L : ℕ) [NeZero L], Odd L → 1 < L → ∀ k : ℕ, 1 ≤ k → ∀ (N' : ℕ) [NeZero N']
        [NeZero (L ^ k * N')] (μ μm : ℝ), 0 < μm → μm ≤ μ → μ ≤ 1 → ∀ q : ℝ, q ≠ 0 →
      ∀ (σ : Type u) [Fintype σ] [DecidableEq σ]
        (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N')) (Fin 3) → ℝ)
        (e es h Cβ ε : ℝ), 0 < es → es ≤ 1 → 0 < h → 0 < Cβ → es ≤ e * √h → 0 ≤ ε → |q| ≤ es →
      (∀ (t : σ → ℂ) l,
        ((L ^ k : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ * (Cβ / e)) →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * responseScaleConst CF γF ^ 2) *
        es ^ (2 * ε) ≤ 1 / 2 →
      ∀ t ∈ Set.univ.pi fun _ : σ ↦ Metric.ball (0 : ℂ) (es ^ (3 * ε) / (√h * Cβ)),
      ∀ (c c' : σ), c ≠ c' → ∀ (Mc Mc' : ℝ), (∀ l, |ĉ c l| ≤ Mc) → (∀ l, |ĉ c' l| ≤ Mc') →
      ∀ P P' : Finset (Fin 3 → ZMod N'), Disjoint P P' →
      (∀ l, ĉ c l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P) →
      (∀ l, ĉ c' l ≠ 0 → torusBlockIndex (L ^ k) N' (siteCast rfl l.site) ∈ P' ∧
        torusBlockIndex (L ^ k) N' (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P') →
      ∀ M : ℝ, 1 ≤ M →
      ∀ D₀ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
      ∃ K₂ : Matrix ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          deriv (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N')) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N' (siteCast rfl x))
              ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μ
              (linkPhaseC q (∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q))
              (chamberSitePhase L k q (∑ c'', Function.update (Function.update t c' w) c z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)) -
              D₀) (ofLex j).1 (ofLex j').1 else 0) (t c))
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0)
          (t c')) ∧
        ∀ (j : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod N'),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod N') × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          (203 * M * (3 * responseScaleConst CF γF) ^ 2) ^ 2 * ((L : ℝ) ^ k * |q| * Mc) *
            ((L : ℝ) ^ k * |q| * Mc') * ∑ z ∈ P, ∑ z' ∈ P',
            (Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' y' : ℝ))) +
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) := by
  obtain ⟨CF, hCF, γF, hγF, hγF1, h𝒮, hT⟩ :=
    exists_isUnit_and_blockMajorantNorm_inv_blockedOperatorC_chamberSeamField_le hρ
  refine ⟨CF, hCF, γF, hγF, hγF1, h𝒮, fun L _ hLo hL k hk N' _ _ μ μm hμm0 hμm hμ1 q hq σ _ _
    ĉ e es h Cβ ε hes0 hes1 hh hCβ hesh hε hqe hĉ hcond t ht c c' hcc' Mc Mc' hMc hMc' P P' hPP'
    hP hP' M hM D₀ ↦ ?_⟩
  have hS := (hT L hL k hk N' μ (hμm0.trans_le hμm).le hμ1 q hq).2
  exact exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base
    hρ.le hρ1 L hLo hL k hk N' hμm0 hμm q (chamberSeamField (L ^ k * N') fun _ ↦ Real.pi / q)
    (fun l ↦ by simp only [chamberSeamField, Complex.ofReal_im]) ĉ hes0 hes1 hh hCβ hesh hε hqe hĉ
    (by linarith) (by linarith) h𝒮 (by simpa only [siteCast_rfl] using hS) hcond t ht c c' hcc' Mc
    Mc' hMc hMc' P P' hPP' hP hP' M hM D₀

end AbelianGauge

namespace AbelianGauge

/-- **The blocks of the supporting bonds of a copy contain the blocks of both ends of each of its
links** (QED3.tex 31a47c5 l.17347–17349, the print's `P_c`, as the set `Q_c` of
`div_sub_one_le_setTorusSupDist_of_admittedPlacement`): if `ĉ l ≠ 0`, the unit blocks of
`l.site` and of `l.site + e_{l.dir}` lie in the image under `torusCoarse` of the sites `x` with
`ĉ(x, μ) ≠ 0` or `ĉ(x - e_μ, μ) ≠ 0` for some `μ`. This is the support hypothesis of the stop's
coarse-kernel theorems at `P_c = Q_c`. -/
theorem torusBlockIndex_mem_image_torusCoarse_of_ne_zero {t N₁ : ℕ} [NeZero (t * N₁)]
    (ĉ : LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3) → ℝ)
    [DecidablePred fun x : Fin 3 → ZMod (t * N₁) ↦
      ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0]
    (l : LatticeLink (Fin 3 → ZMod (t * N₁)) (Fin 3)) (hl : ĉ l ≠ 0) :
    torusBlockIndex t N₁ (siteCast rfl l.site) ∈
        ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
          ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (EuclideanSpace.torusCoarse t N₁) ∧
      torusBlockIndex t N₁ (siteCast rfl (l.site + Pi.single l.dir 1)) ∈
        ((univ : Finset (Fin 3 → ZMod (t * N₁))).filter fun x ↦
          ∃ μ, ĉ ⟨x, μ⟩ ≠ 0 ∨ ĉ ⟨x - Pi.single μ 1, μ⟩ ≠ 0).image
            (EuclideanSpace.torusCoarse t N₁) := by
  rw [siteCast_rfl, siteCast_rfl]
  refine ⟨Finset.mem_image.2 ⟨l.site, Finset.mem_filter.2 ⟨Finset.mem_univ _, l.dir, Or.inl hl⟩,
    rfl⟩, Finset.mem_image.2 ⟨l.site + Pi.single l.dir 1,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, l.dir, Or.inr ?_⟩, rfl⟩⟩
  rw [add_sub_cancel_right]
  exact hl

end AbelianGauge

namespace AbelianGauge

/-- **Witness at two nonzero marks with disjoint blocks** for
`exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le`: at `ρ = 1`, `L = 3`,
`k = 1`, `N' = 2` (the torus `(ℤ/6)³`), `μ = μ₋ = 1`, two marks `ĉ_0`, `ĉ_1`, the indicators of
the links `⟨0, 0⟩` and `⟨3 e_0, 0⟩`, with `P_0`, `P_1` the unit blocks of the ends of these links
(disjoint), `e = h = 1`, `C_β = 3`, `ε = 1/2`, `q = e_*` of
`sum_mark_polydisc_hypotheses_witness`, `M_c = M_{c'} = 1`, `M = 1` and `D₀ = 0`, every
hypothesis holds; so at every `t` of a polydisc of positive radius the mixed derivative of the
kernel along the two marks exists and has the row chain. -/
theorem exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_witness
    [NeZero (3 ^ 1 * 2)] :
    ∃ 𝒮 ≥ (1 : ℝ), ∃ γF > (0 : ℝ), ∃ q : ℝ, q ≠ 0 ∧
      ∃ ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * 2)) (Fin 3) → ℝ,
        (∃ l, ĉ 0 l ≠ 0) ∧ (∃ l, ĉ 1 l ≠ 0) ∧
      ∃ P P' : Finset (Fin 3 → ZMod 2), Disjoint P P' ∧
      ∃ r > (0 : ℝ), ∀ t : Fin 2 → ℂ, ‖t‖ < r →
      ∃ K₂ : Matrix ((Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) ℂ,
        (∀ j j' : ((Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2, HasDerivAt (fun w ↦
          deriv (fun z ↦ if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then
            (coarseOperatorC (n := 2) (ZMod.torusCast (3 ^ 1 * 2)) chamberGamma
              ![6, 6 * √2, 6 * √2, 6] 1 (fun x ↦ torusBlockIndex (3 ^ 1) 2 (siteCast rfl x))
              ((3 ^ 1 : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff 3 1) 1
              (linkPhaseC q (∑ c'', Function.update (Function.update t 1 w) 0 z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (3 ^ 1 * 2) fun _ ↦ Real.pi / q))
              (chamberSitePhase 3 1 q (∑ c'', Function.update (Function.update t 1 w) 0 z c'' •
                  (fun l ↦ (ĉ c'' l : ℂ)) + chamberSeamField (3 ^ 1 * 2) fun _ ↦ Real.pi / q)) -
              0) (ofLex j).1 (ofLex j').1 else 0) (t 0))
          (if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0)
          (t 1)) ∧
        ∀ (j : ((Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) (y' : Fin 3 → ZMod 2),
          ∑ j' ∈ univ.filter
              (fun j' : ((Fin 3 → ZMod 2) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦ (ofLex j').1.1 = y'),
            ‖if (ofLex j).2 = 1 ∧ (ofLex j').2 = 0 then K₂ (ofLex j).1 (ofLex j').1 else 0‖ ≤
          (203 * 1 * (3 * 𝒮) ^ 2) ^ 2 * ((3 : ℝ) ^ 1 * |q| * 1) * ((3 : ℝ) ^ 1 * |q| * 1) *
            ∑ z ∈ P, ∑ z' ∈ P',
            (Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' y' : ℝ))) +
              Real.exp (-(γF / 2 * (ZMod.torusSupDist (ofLex j).1.1 z' : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z' z : ℝ))) *
                Real.exp (-(γF / 2 * (ZMod.torusSupDist z y' : ℝ)))) := by
  obtain ⟨CF, -, γF, hγF, -, h𝒮, H⟩ :=
    exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le.{0} (ρ := 1) one_pos
      le_rfl
  obtain ⟨es, hes0, hes1, hesh, hqe, hcond, -, -⟩ :=
    sum_mark_polydisc_hypotheses_witness 3 1 2 (by norm_num) (μm := 1) one_pos h𝒮
  have hCβ : (0 : ℝ) < ((3 ^ 1 : ℕ) : ℝ) := by positivity
  obtain ⟨l₀, hl₀⟩ : ∃ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * 2)) (Fin 3), l = ⟨0, 0⟩ :=
    ⟨_, rfl⟩
  obtain ⟨l₁, hl₁⟩ : ∃ l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * 2)) (Fin 3),
      l = ⟨Pi.single 0 3, 0⟩ := ⟨_, rfl⟩
  have hne : l₀ ≠ l₁ := by
    rw [hl₀, hl₁]
    decide
  obtain ⟨ĉ, hĉ⟩ : ∃ ĉ : Fin 2 → LatticeLink (Fin 3 → ZMod (3 ^ 1 * 2)) (Fin 3) → ℝ,
      ĉ = fun c l ↦ if l = ![l₀, l₁] c then 1 else 0 := ⟨_, rfl⟩
  have hĉ0 : ∀ l, ĉ 0 l = if l = l₀ then 1 else 0 := fun l ↦ by
    rw [hĉ]
    rfl
  have hĉ1 : ∀ l, ĉ 1 l = if l = l₁ then 1 else 0 := fun l ↦ by
    rw [hĉ]
    rfl
  have hM0 : ∀ l, |ĉ 0 l| ≤ 1 := fun l ↦ by
    rw [hĉ0]
    split_ifs <;> norm_num
  have hM1 : ∀ l, |ĉ 1 l| ≤ 1 := fun l ↦ by
    rw [hĉ1]
    split_ifs <;> norm_num
  have hstop : ∀ (t : Fin 2 → ℂ) (l : LatticeLink (Fin 3 → ZMod (3 ^ 1 * 2)) (Fin 3)),
      ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by
    intro t l
    have key : ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤ ‖t‖ := by
      rw [Finset.sum_apply, Fin.sum_univ_two]
      simp only [Pi.smul_apply, smul_eq_mul, hĉ0, hĉ1]
      by_cases h0 : l = l₀
      · have h1 : ¬ l = l₁ := fun h ↦ hne (h0.symm.trans h)
        rw [ite_eq_left h0, ite_eq_right h1]
        simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, add_zero]
        exact norm_le_pi_norm t 0
      · by_cases h1 : l = l₁
        · rw [ite_eq_right h0, ite_eq_left h1]
          simp only [Complex.ofReal_one, Complex.ofReal_zero, mul_one, mul_zero, zero_add]
          exact norm_le_pi_norm t 1
        · rw [ite_eq_right h0, ite_eq_right h1]
          simp only [Complex.ofReal_zero, mul_zero, add_zero, norm_zero]
          exact norm_nonneg _
    calc ((3 ^ 1 : ℕ) : ℝ) * ‖(∑ c, t c • (fun l ↦ (ĉ c l : ℂ))) l‖ ≤
        ((3 ^ 1 : ℕ) : ℝ) * ‖t‖ := mul_le_mul_of_nonneg_left key hCβ.le
      _ = ‖t‖ * (((3 ^ 1 : ℕ) : ℝ) / 1) := by ring
  obtain ⟨P, hP⟩ : ∃ P : Finset (Fin 3 → ZMod 2), P =
      {torusBlockIndex (3 ^ 1) 2 (siteCast rfl l₀.site),
        torusBlockIndex (3 ^ 1) 2 (siteCast rfl (l₀.site + Pi.single l₀.dir 1))} := ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P : Finset (Fin 3 → ZMod 2), P =
      {torusBlockIndex (3 ^ 1) 2 (siteCast rfl l₁.site),
        torusBlockIndex (3 ^ 1) 2 (siteCast rfl (l₁.site + Pi.single l₁.dir 1))} := ⟨_, rfl⟩
  have hdisj : Disjoint P P' := by
    rw [hP, hP', hl₀, hl₁]
    simp only [siteCast_rfl]
    decide
  have hs0 : ∀ l, ĉ 0 l ≠ 0 → torusBlockIndex (3 ^ 1) 2 (siteCast rfl l.site) ∈ P ∧
      torusBlockIndex (3 ^ 1) 2 (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P := by
    intro l hl
    have hl' : l = l₀ := by
      by_contra h
      rw [hĉ0, ite_eq_right h] at hl
      exact hl rfl
    rw [hl', hP]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hs1 : ∀ l, ĉ 1 l ≠ 0 → torusBlockIndex (3 ^ 1) 2 (siteCast rfl l.site) ∈ P' ∧
      torusBlockIndex (3 ^ 1) 2 (siteCast rfl (l.site + Pi.single l.dir 1)) ∈ P' := by
    intro l hl
    have hl' : l = l₁ := by
      by_contra h
      rw [hĉ1, ite_eq_right h] at hl
      exact hl rfl
    rw [hl', hP']
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  refine ⟨responseScaleConst CF γF, h𝒮, γF, hγF, es, hes0.ne', ĉ,
    ⟨l₀, by rw [hĉ0, ite_eq_left rfl]; exact one_ne_zero⟩,
    ⟨l₁, by rw [hĉ1, ite_eq_left rfl]; exact one_ne_zero⟩, P, P', hdisj,
    es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ)), by positivity, fun t ht ↦ ?_⟩
  have htm : t ∈ Set.univ.pi fun _ : Fin 2 ↦
      Metric.ball (0 : ℂ) (es ^ (3 * (1 / 2 : ℝ)) / (√1 * ((3 ^ 1 : ℕ) : ℝ))) :=
    Set.mem_univ_pi.2 fun c ↦ mem_ball_zero_iff.2 ((norm_le_pi_norm t c).trans_lt ht)
  exact H 3 ⟨1, by norm_num⟩ (by norm_num) 1 le_rfl 2 1 1 one_pos le_rfl le_rfl es hes0.ne'
    (Fin 2) ĉ 1 es 1 ((3 ^ 1 : ℕ) : ℝ) (1 / 2) hes0 hes1 one_pos hCβ hesh (by norm_num) hqe hstop
    hcond t htm 0 1 (by decide) 1 1 hM0 hM1 P P' hdisj hs0 hs1 1 le_rfl 0

end AbelianGauge

/-- info:
'AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_and_sum_norm_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_and_sum_norm_le_of_decay

/-- info:
'AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le

/-- info:
'AbelianGauge.torusBlockIndex_mem_image_torusCoarse_of_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.torusBlockIndex_mem_image_torusCoarse_of_ne_zero

/-- info:
'AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_witness

/-- info:
'AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_hasDerivAt_deriv_barredRows_coarseOperatorC_sum_mark_and_rows_le_of_base
