/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalInsertion
public import GibbsMeasure.Model.AbelianGauge.ImaginaryShift
public import GibbsMeasure.Model.ChamberDirac.BlockMean

/-!
# Local derivatives of the terminal block operator at complex connections

[TP1] proof of Proposition 7.1 (`prop:interacting-local-insertions`), the local derivatives of the
pieces of the terminal fine operator `F = R + b Q' Q` along a complex direction `B`, which are the
inputs `|F_B| ≤ ε (15 [z = z'] + 8 [z ~ z'])` on `P_B`, `|∂_B Q|, |∂_B Q'| ≤ (9/4) ε` of
`Model/ChamberDirac/TerminalInsertion`.

* `ChamberDirac.blockMajorant_terminalFineMapsDeriv_le`: the derivative
  `F_B = R_B + b (Q'_B Q + Q' Q_B)` of the fine operator has
  `|F_B|(z, z') ≤ ε (15 [z = z'] + 8 [z ~ z'])` on `P_B` when the Dirac derivative is local,
  `|R_B| ≤ 8 ε [z = z' or z ~ z']` on `P_B`, `|Q|, |Q'| ≤ 3/2` and `|Q_B|, |Q'_B| ≤ (9/4) ε` on
  the diagonal (of `P_B`), `0 ≤ b ≤ 1`: the averages contribute `(27/4) b ε ≤ 7 ε` on the
  diagonal.

**The chamber Dirac matrix at complex links.** Along an exponential curve of complex link fields
`z_u = z e^{u c}` (a complex direction `c = i e B`), the bond phases (`bondPhaseC`) are
differentiable with logarithmic derivative the bond charge (`AffineSignedPerm.bondChargeC`: `c` of
the photon link forward, `-c` backward, `0` on the other bonds;
`AffineSignedPerm.hasDerivAt_bondPhaseC_mul_exp`), so the chamber Dirac matrix `chamberDiracC` has
derivative `AffineSignedPerm.chamberDiracDerivC`
(`AffineSignedPerm.hasDerivAt_chamberDiracC_mul_exp`) with block majorant at most `θ ε h` on the
unit blocks of the charged photon bonds (`AffineSignedPerm.blockMajorant_chamberDiracDerivC_le`):
`|c| ≤ ε`, `|z| ≤ θ` on the charged links, `h` the row sums of the photon hop.

**The block maps at complex phases.** A change of the phases of the block average and its reverse
by units `e^{r d}` is a diagonal factor (`AffineSignedPerm.blockAverageUnits_mul`,
`AffineSignedPerm.blockLiftUnits_mul`), whose derivative along `r` is `Q diag(d)` and `-diag(d) Q'`
(`AffineSignedPerm.hasDerivAt_blockAverageUnits_mul_exp`,
`AffineSignedPerm.hasDerivAt_blockLiftUnits_mul_exp`); for phases of modulus at most `c` and
`|d| ≤ δ` on the blocks of `P_B` (zero elsewhere) their block majorants are at most
`c δ [y = y' ∈ P_B]` (`AffineSignedPerm.blockMajorant_blockAverageUnits_mul_diagonal_le`,
`AffineSignedPerm.blockMajorant_diagonal_mul_blockLiftUnits_le`), which is [TP1]'s `(9/4) ε`
for `c ≤ 3/2`, `δ ≤ (3/2) ε`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §7.1, proof of Proposition 7.1.
-/

@[expose] public section

noncomputable section

open Finset Matrix CubicalCell

/-! ### The fine operator derivative from its pieces -/

namespace ChamberDirac

variable {Y ι κ : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype κ]
  (π : ι → Y) (π' : κ → Y)

omit [Fintype Y] in
/-- **The local insertion of the fine operator** ([TP1] proof of Proposition 7.1): if the
derivative of the Dirac part is local, `|R_B|(z, z') ≤ 8 ε [z = z' or z ~ z']` on `P`, and the
block maps and their derivatives are diagonal, `|Q|, |Q'| ≤ 3/2`, `|Q_B|, |Q'_B| ≤ (9/4) ε` on
`P`, then `F_B = R_B + b (Q'_B Q + Q' Q_B)` has
`|F_B|(z, z') ≤ ε (15 [z = z'] + 8 [z ~ z'])` on `P × P` for `0 ≤ b ≤ 1`. -/
theorem blockMajorant_terminalFineMapsDeriv_le [Finite Y] {R₁ : Matrix ι ι ℂ}
    {Q Q₁ : Matrix κ ι ℂ} {Q' Q'₁ : Matrix ι κ ℂ} {b ε : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hε : 0 ≤ ε)
    {nbr : Y → Y → Prop} [DecidableRel nbr] {P : Finset Y}
    (hR₁ : ∀ z z', blockMajorant π π R₁ z z' ≤
      8 * ε * (if (z = z' ∨ nbr z z') ∧ z ∈ P ∧ z' ∈ P then 1 else 0))
    (hQ : ∀ y z, blockMajorant π' π Q y z ≤ 3 / 2 * (if y = z then 1 else 0))
    (hQ' : ∀ z y, blockMajorant π π' Q' z y ≤ 3 / 2 * (if z = y then 1 else 0))
    (hQ₁ : ∀ y z, blockMajorant π' π Q₁ y z ≤ 9 / 4 * ε * (if y = z ∧ y ∈ P then 1 else 0))
    (hQ'₁ : ∀ z y, blockMajorant π π' Q'₁ z y ≤ 9 / 4 * ε * (if z = y ∧ y ∈ P then 1 else 0))
    (z z' : Y) :
    blockMajorant π π (terminalFineMapsDeriv b Q Q' R₁ Q₁ Q'₁) z z' ≤
      ε * ((if z = z' then 15 else 0) + (if nbr z z' then 8 else 0)) *
        (if z ∈ P ∧ z' ∈ P then 1 else 0) := by
  have := Fintype.ofFinite Y
  have hbn : ‖(b : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb0]; exact hb1
  have hprod : ∀ (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) (cA cB : ℝ) (PA PB : Prop)
      [Decidable PA] [Decidable PB],
      0 ≤ cA → 0 ≤ cB →
      (∀ z y, blockMajorant π π' A z y ≤ cA * (if z = y then 1 else 0)) →
      (∀ y z, blockMajorant π' π B y z ≤ cB * (if y = z then 1 else 0)) →
      blockMajorant π π (A * B) z z' ≤ cA * cB * (if z = z' then 1 else 0) := by
    intro A B cA cB _ _ _ _ hcA hcB hA hB
    refine (blockMajorant_mul_le π π' π A B z z').trans ?_
    rw [sum_eq_single z (fun y _ hy ↦ by
      have h1 := hA z y
      rw [ite_eq_right (Ne.symm hy), mul_zero] at h1
      rw [le_antisymm h1 (blockMajorant_nonneg _ _ _ _ _), zero_mul]) (by simp)]
    calc blockMajorant π π' A z z * blockMajorant π' π B z z'
        ≤ (cA * 1) * (cB * (if z = z' then 1 else 0)) := by
          refine mul_le_mul ?_ (hB z z') (blockMajorant_nonneg _ _ _ _ _) (by positivity)
          simpa using hA z z
      _ = cA * cB * (if z = z' then 1 else 0) := by ring
  -- restrict the averages to `P`
  by_cases hzP : z ∈ P
  · have hQ₁' : ∀ y₁ z₁, blockMajorant π' π Q₁ y₁ z₁ ≤
        9 / 4 * ε * (if y₁ = z₁ then 1 else 0) :=
      fun y₁ z₁ ↦ (hQ₁ y₁ z₁).trans (mul_le_mul_of_nonneg_left (by
        by_cases h : y₁ = z₁ <;> simp only [h, true_and, false_and, ite_true, ite_false] <;>
          (try split_ifs) <;> norm_num) (by positivity))
    have hQ'₁' : ∀ z₁ y₁, blockMajorant π π' Q'₁ z₁ y₁ ≤
        9 / 4 * ε * (if z₁ = y₁ then 1 else 0) :=
      fun z₁ y₁ ↦ (hQ'₁ z₁ y₁).trans (mul_le_mul_of_nonneg_left (by
        by_cases h : z₁ = y₁ <;> simp only [h, true_and, false_and, ite_true, ite_false] <;>
          (try split_ifs) <;> norm_num) (by positivity))
    have h1 := hprod Q'₁ Q (9 / 4 * ε) (3 / 2) True True (by positivity) (by norm_num) hQ'₁' hQ
    have h2 := hprod Q' Q₁ (3 / 2) (9 / 4 * ε) True True (by norm_num) (by positivity) hQ' hQ₁'
    have hb : blockMajorant π π ((b : ℂ) • (Q'₁ * Q + Q' * Q₁)) z z' ≤
        27 / 4 * ε * (if z = z' then 1 else 0) := by
      refine (blockMajorant_smul_le _ _ _ _ _ _).trans ((mul_le_of_le_one_left
        (blockMajorant_nonneg _ _ _ _ _) hbn).trans ((blockMajorant_add_le _ _ _ _ _ _).trans ?_))
      calc blockMajorant π π (Q'₁ * Q) z z' + blockMajorant π π (Q' * Q₁) z z'
          ≤ 9 / 4 * ε * (3 / 2) * (if z = z' then 1 else 0) +
              3 / 2 * (9 / 4 * ε) * (if z = z' then 1 else 0) := add_le_add h1 h2
        _ = 27 / 4 * ε * (if z = z' then 1 else 0) := by ring
    refine (blockMajorant_add_le _ _ _ _ _ _).trans ((add_le_add (hR₁ z z') hb).trans ?_)
    by_cases hz'P : z' ∈ P
    · by_cases hzz : z = z'
      · subst hzz
        by_cases hn : nbr z z <;> simp [hzP, hn] <;> nlinarith
      · by_cases hn : nbr z z'
        · simp [hzP, hz'P, hzz, hn]
          linarith
        · simp [hzP, hz'P, hzz, hn]
    · have hzz : z ≠ z' := fun h ↦ hz'P (h ▸ hzP)
      simp [hz'P, hzz]
  · -- off `P` only the averages could contribute, and they vanish there
    have hQ₁0 : ∀ y, blockMajorant π' π Q₁ y z = 0 := fun y ↦ le_antisymm ((hQ₁ y z).trans
      (by rw [ite_eq_right fun h ↦ hzP (by rw [← h.1]; exact h.2), mul_zero]))
      (blockMajorant_nonneg _ _ _ _ _)
    have hQ'₁0 : ∀ y, blockMajorant π π' Q'₁ z y = 0 := fun y ↦ le_antisymm ((hQ'₁ z y).trans
      (by rw [ite_eq_right fun h ↦ hzP (by rw [h.1]; exact h.2), mul_zero]))
      (blockMajorant_nonneg _ _ _ _ _)
    have hR₁0 : blockMajorant π π R₁ z z' = 0 := le_antisymm ((hR₁ z z').trans
      (by simp [hzP])) (blockMajorant_nonneg _ _ _ _ _)
    have h1 : blockMajorant π π (Q'₁ * Q) z z' = 0 := le_antisymm
      ((blockMajorant_mul_le π π' π _ _ z z').trans (by simp [hQ'₁0]))
      (blockMajorant_nonneg _ _ _ _ _)
    have h2 : blockMajorant π π (Q' * Q₁) z z' = 0 := by
      refine le_antisymm ((blockMajorant_mul_le π π' π _ _ z z').trans ?_)
        (blockMajorant_nonneg _ _ _ _ _)
      refine (sum_le_sum fun y _ ↦ ?_).trans (by simp : ∑ _y : Y, (0 : ℝ) ≤ 0)
      by_cases hy : z = y
      · subst hy
        have := le_antisymm ((hQ₁ z z').trans (by simp [hzP])) (blockMajorant_nonneg _ _ _ _ _)
        rw [this, mul_zero]
      · have := le_antisymm ((hQ' z y).trans (by simp [hy])) (blockMajorant_nonneg _ _ _ _ _)
        rw [this, zero_mul]
    refine (blockMajorant_add_le _ _ _ _ _ _).trans ?_
    rw [hR₁0, zero_add]
    refine (blockMajorant_smul_le _ _ _ _ _ _).trans ?_
    refine (mul_le_mul_of_nonneg_left (blockMajorant_add_le _ _ _ _ _ _)
      (norm_nonneg _)).trans ?_
    rw [h1, h2]
    simp [hzP]

end ChamberDirac

/-! ### The chamber Dirac matrix at complex links -/

namespace AffineSignedPerm

section ComplexLinks

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The charge of a bond** in a complex link potential `c`: `c` of the photon link forward, `-c`
of the photon link backward and `0` on the other bonds; the logarithmic derivative of the bond
phase along `z e^{u c}` (`hasDerivAt_bondPhaseC_mul_exp`). -/
def bondChargeC (c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : ℂ :=
  if i = Fin.last (n + 1) then
    if x.2.left (x.2.right 0) = 1 then c (linkEquiv (x.1, x.2.right 0))
    else -c (linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0))
  else 0

/-- **The bond phases along an exponential curve of link fields**:
`∂_u bondPhaseC (z e^{u c}) = bondPhaseC (z e^{u c}) · bondChargeC c`. -/
theorem hasDerivAt_bondPhaseC_mul_exp (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) (t : ℂ) :
    HasDerivAt (fun u ↦ bondPhaseC p (fun b ↦ z b * Complex.exp (u * c b)) x i)
      (bondPhaseC p (fun b ↦ z b * Complex.exp (t * c b)) x i * bondChargeC p c x i) t := by
  by_cases hi : i = Fin.last (n + 1)
  · by_cases hs : x.2.left (x.2.right 0) = 1
    · simp only [bondPhaseC, bondChargeC, hi, hs, ite_true]
      set l := linkEquiv (x.1, x.2.right 0)
      refine ((((hasDerivAt_id t).mul_const (c l)).cexp).const_mul (z l)).congr_deriv ?_
      simp only [id]
      ring
    · simp only [bondPhaseC, bondChargeC, hi, hs, ite_true, ite_false]
      set l := linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)
      have e : ∀ u : ℂ, (z l * Complex.exp (u * c l))⁻¹ = (z l)⁻¹ * Complex.exp (u * (-c l)) :=
        fun u ↦ by rw [mul_inv, ← Complex.exp_neg, mul_neg]
      simp_rw [e]
      refine ((((hasDerivAt_id t).mul_const (-c l)).cexp).const_mul (z l)⁻¹).congr_deriv ?_
      simp only [id]
      ring
  · simp only [bondPhaseC, bondChargeC, hi, ite_false, mul_zero]
    exact hasDerivAt_const t 1

variable [DecidableEq X] {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The derivative of the chamber Dirac matrix** along `z e^{u c}` at a link field `z`:
`-∑ᵢ` hopping by `(bondPhaseC z · bondChargeC c) w`. -/
def chamberDiracDerivC (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  -∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    (bondPhaseC p z x i * bondChargeC p c x i) • bondHopping γ w ρ x.2 i

/-- **The chamber Dirac matrix along an exponential curve of complex link fields**:
`∂_u 𝒟(z e^{u c}) = chamberDiracDerivC (z e^{u c}) c`. -/
theorem hasDerivAt_chamberDiracC_mul_exp [Finite X] [Finite s] (M : ℝ)
    (z c : CubicalCell X (Fin (n + 1)) 1 → ℂ) (t : ℂ) :
    HasDerivAt (fun u ↦ chamberDiracC p γ w ρ M (fun b ↦ z b * Complex.exp (u * c b)))
      (chamberDiracDerivC p γ w ρ (fun b ↦ z b * Complex.exp (t * c b)) c) t := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite s
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  simp only [chamberDiracC, chamberDiracDerivC, Matrix.sub_apply, Matrix.neg_apply,
    Matrix.sum_apply, hoppingMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have h : HasDerivAt (fun u ↦ ∑ i, if chamberNeighbor p a.1 i = b.1 then
      bondPhaseC p (fun b ↦ z b * Complex.exp (u * c b)) a.1 i * bondHopping γ w ρ a.1.2 i a.2 b.2
      else 0)
      (∑ i, if chamberNeighbor p a.1 i = b.1 then
        bondPhaseC p (fun b ↦ z b * Complex.exp (t * c b)) a.1 i * bondChargeC p c a.1 i *
          bondHopping γ w ρ a.1.2 i a.2 b.2 else 0) t :=
    HasDerivAt.fun_sum fun i _ ↦ by
      split_ifs
      · exact (hasDerivAt_bondPhaseC_mul_exp p z c a.1 i t).mul_const _
      · exact hasDerivAt_const t 0
  exact ((hasDerivAt_const t _).sub h).congr_deriv (by rw [zero_sub])

/-- **The block majorant of the chamber Dirac derivative**: for unit blocks `β₁` of the sites in
which a photon bond joins equal or neighbouring blocks, if the charges have `|c| ≤ ε`, vanish
unless both blocks of the bond lie in `P`, the charged phases have `|z| ≤ θ`, and the photon hop
has row sums at most `h`, then `|∂_B 𝒟|(y, y') ≤ θ ε h [y = y' or y ~ y']` on `P × P`. -/
theorem blockMajorant_chamberDiracDerivC_le [Fintype X] [Fintype s] {Y : Type*} [DecidableEq Y]
    (β₁ : X → Y) {nbr : Y → Y → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset Y} {ε θ h : ℝ} (hε : 0 ≤ ε)
    (hθ : 0 ≤ θ) (hh : 0 ≤ h)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p z x (Fin.last (n + 1))‖ ≤ θ)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h) (y y' : Y) :
    blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) (fun a ↦ β₁ a.1.1)
      (chamberDiracDerivC p γ w ρ z c) y y' ≤
      θ * ε * h * (if (y = y' ∨ nbr y y') ∧ y ∈ P ∧ y' ∈ P then 1 else 0) := by
  have hRHS : 0 ≤ θ * ε * h * (if (y = y' ∨ nbr y y') ∧ y ∈ P ∧ y' ∈ P then 1 else 0) := by
    have : (0 : ℝ) ≤ (if (y = y' ∨ nbr y y') ∧ y ∈ P ∧ y' ∈ P then 1 else 0) := by
      split_ifs <;> norm_num
    positivity
  refine blockMajorant_le hRHS fun a ha ↦ ?_
  set N := chamberNeighbor p a.1 (Fin.last (n + 1)) with hN
  -- only the photon bond is charged
  have hrow : ∀ b : (X × SignedPerm (Fin (n + 1))) × s, chamberDiracDerivC p γ w ρ z c a b =
      if N = b.1 then -(bondPhaseC p z a.1 (Fin.last (n + 1)) *
        bondChargeC p c a.1 (Fin.last (n + 1)) *
          bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 b.2) else 0 := fun b ↦ by
    simp only [chamberDiracDerivC, Matrix.neg_apply, Matrix.sum_apply, hoppingMatrix_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [sum_eq_single (Fin.last (n + 1)) (fun i _ hi ↦ by simp [bondChargeC, hi])
      (by simp)]
    split_ifs <;> simp
  by_cases hc : bondChargeC p c a.1 (Fin.last (n + 1)) = 0
  · refine le_trans (le_of_eq (sum_eq_zero fun b _ ↦ ?_)) hRHS
    rw [hrow]
    split_ifs <;> simp [hc]
  obtain ⟨hP1, hP2⟩ := hcP a.1 hc
  by_cases hy' : β₁ N.1 = y'
  · have hind : (if (y = y' ∨ nbr y y') ∧ y ∈ P ∧ y' ∈ P then (1 : ℝ) else 0) = 1 := by
      rw [ite_eq_left]
      rw [← ha, ← hy']
      refine ⟨?_, hP1, hP2⟩
      rcases hnbr a.1 with h' | h'
      · exact Or.inl h'.symm
      · exact Or.inr h'
    rw [hind, mul_one]
    calc ∑ b ∈ univ.filter (fun b : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ b.1.1 = y'),
          ‖chamberDiracDerivC p γ w ρ z c a b‖
        ≤ ∑ b : (X × SignedPerm (Fin (n + 1))) × s, ‖chamberDiracDerivC p γ w ρ z c a b‖ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
      _ = ∑ α', ‖bondPhaseC p z a.1 (Fin.last (n + 1)) *
            bondChargeC p c a.1 (Fin.last (n + 1)) *
              bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 α'‖ := by
          rw [Fintype.sum_prod_type]
          rw [sum_eq_single N (fun x _ hx ↦ by
            refine sum_eq_zero fun α' _ ↦ ?_
            rw [hrow, ite_eq_right (fun h' ↦ hx h'.symm), norm_zero]) (by simp)]
          refine sum_congr rfl fun α' _ ↦ ?_
          rw [hrow, ite_eq_left (by rfl), norm_neg]
      _ ≤ ∑ α', θ * ε * ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 α'‖ :=
          sum_le_sum fun α' _ ↦ by
            rw [norm_mul, norm_mul]
            exact mul_le_mul_of_nonneg_right (mul_le_mul (hz a.1 hc) (hcε a.1) (norm_nonneg _)
              hθ) (norm_nonneg _)
      _ = θ * ε * ∑ α', ‖bondHopping γ w ρ a.1.2 (Fin.last (n + 1)) a.2 α'‖ :=
          (mul_sum _ _ _).symm
      _ ≤ θ * ε * h := mul_le_mul_of_nonneg_left (hhop _ _) (by positivity)
  · refine le_trans (le_of_eq (sum_eq_zero fun b hb ↦ ?_)) hRHS
    rw [hrow, ite_eq_right (fun h' ↦ hy' (by rw [h']; exact (mem_filter.1 hb).2)), norm_zero]

end ComplexLinks

end AffineSignedPerm

/-! ### The block maps at complex phases -/

namespace Matrix

variable {l m : Type*}

/-- **An exponential diagonal on the right along a curve**:
`∂_u (A diag(e^{u d})) = A diag(e^{t d}) diag(d)`. -/
theorem hasDerivAt_mul_diagonal_cexp [Finite l] [Fintype m] [DecidableEq m] (A : Matrix l m ℂ)
    (d : m → ℂ)
    (t : ℂ) :
    HasDerivAt (fun u ↦ A * diagonal fun b ↦ Complex.exp (u * d b))
      (A * diagonal (fun b ↦ Complex.exp (t * d b)) * diagonal d) t := by
  have := Fintype.ofFinite l
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  simp only [mul_diagonal]
  exact ((((hasDerivAt_id t).mul_const (d b)).cexp).const_mul (A a b)).congr_deriv (by
    simp only [id]; ring)

/-- **An exponential diagonal on the left along a curve**:
`∂_u (diag(e^{-u d}) A) = -diag(d) diag(e^{-t d}) A`. -/
theorem hasDerivAt_diagonal_cexp_neg_mul [Fintype l] [DecidableEq l] [Finite m] (d : l → ℂ)
    (A : Matrix l m ℂ) (t : ℂ) :
    HasDerivAt (fun u ↦ (diagonal fun a ↦ Complex.exp (-(u * d a))) * A)
      (-(diagonal d * (diagonal (fun a ↦ Complex.exp (-(t * d a))) * A))) t := by
  have := Fintype.ofFinite m
  refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
  simp only [diagonal_mul, Matrix.neg_apply]
  exact ((((hasDerivAt_id t).mul_const (d a)).neg.cexp).mul_const (A a b)).congr_deriv (by
    simp only [id, Pi.neg_apply]; ring)

end Matrix

namespace AffineSignedPerm

variable {V B s : Type*} [Fintype V] [DecidableEq B] [DecidableEq s] (β : V → B)

/-- **Changing the phases of the block average by units is a diagonal on the right**. -/
theorem blockAverageUnits_mul [DecidableEq V] [Fintype s] (ψ u : V → ℂˣ) :
    blockAverageUnits (s := s) β (ψ * u) =
      blockAverageUnits (s := s) β ψ * diagonal fun b : V × s ↦ (u b.1 : ℂ) := by
  ext a b
  rw [mul_diagonal, blockAverageUnits_apply, blockAverageUnits_apply]
  split_ifs
  · simp only [Pi.mul_apply, Units.val_mul]
    ring
  · rw [zero_mul]

/-- **Changing the phases of the reverse average by units is a diagonal on the left**. -/
theorem blockLiftUnits_mul [DecidableEq V] [Fintype s] (ψ u : V → ℂˣ) :
    blockLiftUnits (s := s) β (ψ * u) =
      (diagonal fun a : V × s ↦ (((u a.1)⁻¹ : ℂˣ) : ℂ)) * blockLiftUnits (s := s) β ψ := by
  ext a b
  rw [diagonal_mul, blockLiftUnits_apply, blockLiftUnits_apply]
  split_ifs
  · simp only [Pi.mul_apply, mul_inv, Units.val_mul]
    ring
  · rw [mul_zero]

variable [Fintype s] [DecidableEq V]

/-- **[TP1] proof of Proposition 7.1, the block average along a complex direction**: with phases
`ψ u_r`, `u_r = e^{r d}`, `∂_r Q = Q diag(d)`. -/
theorem hasDerivAt_blockAverageUnits_mul_exp [Finite B] (ψ : V → ℂˣ) {u : ℂ → V → ℂˣ}
    (d : V → ℂ) (hu : ∀ r v, (u r v : ℂ) = Complex.exp (r * d v)) (t : ℂ) :
    HasDerivAt (fun r ↦ blockAverageUnits (s := s) β (ψ * u r))
      (blockAverageUnits (s := s) β (ψ * u t) * diagonal fun b : V × s ↦ d b.1) t := by
  have e : ∀ r : ℂ, blockAverageUnits (s := s) β (ψ * u r) =
      blockAverageUnits (s := s) β ψ * diagonal fun b : V × s ↦ Complex.exp (r * d b.1) :=
    fun r ↦ by
      rw [blockAverageUnits_mul]
      simp only [hu]
  simp_rw [e]
  exact hasDerivAt_mul_diagonal_cexp _ (fun b : V × s ↦ d b.1) t

/-- **[TP1] proof of Proposition 7.1, the reverse average along a complex direction**: with
phases `ψ u_r`, `u_r = e^{r d}`, `∂_r Q' = -diag(d) Q'`. -/
theorem hasDerivAt_blockLiftUnits_mul_exp [Finite B] (ψ : V → ℂˣ) {u : ℂ → V → ℂˣ}
    (d : V → ℂ) (hu : ∀ r v, (u r v : ℂ) = Complex.exp (r * d v)) (t : ℂ) :
    HasDerivAt (fun r ↦ blockLiftUnits (s := s) β (ψ * u r))
      (-((diagonal fun a : V × s ↦ d a.1) * blockLiftUnits (s := s) β (ψ * u t))) t := by
  have e : ∀ r : ℂ, blockLiftUnits (s := s) β (ψ * u r) =
      (diagonal fun a : V × s ↦ Complex.exp (-(r * d a.1))) * blockLiftUnits (s := s) β ψ :=
    fun r ↦ by
      rw [blockLiftUnits_mul]
      simp only [Units.val_inv_eq_inv_val, hu, Complex.exp_neg]
  simp_rw [e]
  exact hasDerivAt_diagonal_cexp_neg_mul (fun a : V × s ↦ d a.1) _ t

omit [DecidableEq V] in
/-- **The block average with phases of modulus at most `c`** has block majorant at most `c` on the
diagonal. -/
theorem blockMajorant_blockAverageUnits_le [Fintype B] (ψ : V → ℂˣ) {c : ℝ} (hc : 0 ≤ c)
    (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c) (y y' : B) :
    blockMajorant Prod.fst (fun b : V × s ↦ β b.1) (blockAverageUnits (s := s) β ψ) y y' ≤
      c * (if y = y' then 1 else 0) := by
  refine blockMajorant_le (by split_ifs <;> positivity) fun a ha ↦ ?_
  by_cases hy : y = y'
  · rw [ite_eq_left hy, mul_one]
    calc ∑ b ∈ univ.filter (fun b : V × s ↦ β b.1 = y'), ‖blockAverageUnits (s := s) β ψ a b‖
        ≤ ∑ b ∈ univ.filter (fun b : V × s ↦ β b.1 = a.1 ∧ b.2 = a.2),
            c * ((#{v | β v = a.1} : ℕ) : ℝ)⁻¹ := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦
            norm_nonneg _).trans ?_
          rw [← sum_filter_add_sum_filter_not univ (fun b : V × s ↦ β b.1 = a.1 ∧ b.2 = a.2)]
          rw [sum_eq_zero (s := univ.filter fun b : V × s ↦ ¬(β b.1 = a.1 ∧ b.2 = a.2))
            fun b hb ↦ by
              rw [blockAverageUnits_apply, ite_eq_right (mem_filter.1 hb).2, norm_zero],
            add_zero]
          refine sum_le_sum fun b hb ↦ ?_
          rw [blockAverageUnits_apply, ite_eq_left (mem_filter.1 hb).2, norm_mul, norm_inv,
            Complex.norm_natCast]
          exact mul_le_mul_of_nonneg_right (hψ _) (by positivity)
      _ = c * (((#{v | β v = a.1} : ℕ) : ℝ) * ((#{v | β v = a.1} : ℕ) : ℝ)⁻¹) := by
          rw [sum_const, card_filter_fst, nsmul_eq_mul]
          ring
      _ ≤ c := mul_le_of_le_one_right hc (by
          rcases eq_or_ne ((#{v | β v = a.1} : ℕ) : ℝ) 0 with h | h
          · rw [h, zero_mul]
            exact zero_le_one
          · rw [mul_inv_cancel₀ h])
  · rw [ite_eq_right hy, mul_zero]
    refine le_of_eq (sum_eq_zero fun b hb ↦ ?_)
    rw [blockAverageUnits_apply, ite_eq_right (fun h ↦ hy (by rw [← ha, ← h.1,
      (mem_filter.1 hb).2])), norm_zero]

omit [DecidableEq V] in
/-- **The reverse average with inverse phases of modulus at most `c`** has block majorant at most
`c` on the diagonal. -/
theorem blockMajorant_blockLiftUnits_le [Fintype B] (ψ : V → ℂˣ) {c : ℝ} (hc : 0 ≤ c)
    (hψ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c) (y y' : B) :
    blockMajorant (fun a : V × s ↦ β a.1) Prod.fst (blockLiftUnits (s := s) β ψ) y y' ≤
      c * (if y = y' then 1 else 0) := by
  refine blockMajorant_le (by split_ifs <;> positivity) fun a ha ↦ ?_
  by_cases hy : y = y'
  · rw [ite_eq_left hy, mul_one]
    calc ∑ b ∈ univ.filter (fun b : B × s ↦ b.1 = y'), ‖blockLiftUnits (s := s) β ψ a b‖
        ≤ ∑ b, ‖blockLiftUnits (s := s) β ψ a b‖ :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ norm_nonneg _
      _ = ‖blockLiftUnits (s := s) β ψ a (β a.1, a.2)‖ :=
          sum_eq_single _ (fun b _ hb ↦ by
            rw [blockLiftUnits_apply, ite_eq_right (fun h ↦ hb (Prod.ext h.1.symm h.2.symm)),
              norm_zero]) (by simp)
      _ ≤ c := by
          rw [blockLiftUnits_apply, ite_eq_left ⟨rfl, rfl⟩]
          exact hψ _
  · rw [ite_eq_right hy, mul_zero]
    exact le_of_eq (sum_eq_zero fun b hb ↦ by
      rw [blockLiftUnits_apply, ite_eq_right (fun h ↦ hy (by rw [← ha, h.1,
        (mem_filter.1 hb).2])), norm_zero])

/-- **[TP1] proof of Proposition 7.1, the derivative of the block average**: with phases of
modulus at most `c` and a direction `|d v| ≤ δ` on the blocks of `P` (zero elsewhere),
`|Q diag(d)|(y, y') ≤ c δ [y = y' ∈ P]`. -/
theorem blockMajorant_blockAverageUnits_mul_diagonal_le [Fintype B] (ψ : V → ℂˣ) (d : V → ℂ)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c) {P : Finset B}
    (hd : ∀ v, ‖d v‖ ≤ δ * (if β v ∈ P then 1 else 0)) (y y' : B) :
    blockMajorant Prod.fst (fun b : V × s ↦ β b.1)
      (blockAverageUnits (s := s) β ψ * diagonal fun b : V × s ↦ d b.1) y y' ≤
      c * δ * (if y = y' ∧ y ∈ P then 1 else 0) := by
  classical
  have h := blockMajorant_mul_diagonal_le Prod.fst (fun b : V × s ↦ β b.1)
    (blockAverageUnits (s := s) β ψ) (d := fun b : V × s ↦ d b.1)
    (δ := δ * (if y' ∈ P then 1 else 0)) (by positivity) (y := y) (y' := y')
    fun b hb ↦ by rw [← hb]; exact hd b.1
  refine h.trans ?_
  calc δ * (if y' ∈ P then 1 else 0) * blockMajorant Prod.fst (fun b : V × s ↦ β b.1)
        (blockAverageUnits (s := s) β ψ) y y'
      ≤ δ * (if y' ∈ P then 1 else 0) * (c * (if y = y' then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (blockMajorant_blockAverageUnits_le β ψ hc hψ y y')
          (by positivity)
    _ = c * δ * (if y = y' ∧ y ∈ P then 1 else 0) := by
        by_cases hy : y = y'
        · subst hy
          by_cases hP : y ∈ P <;> simp [hP]
          ring
        · simp [hy]

/-- **[TP1] proof of Proposition 7.1, the derivative of the reverse average**: with inverse
phases of modulus at most `c` and a direction `|d v| ≤ δ` on the blocks of `P` (zero elsewhere),
`|diag(d) Q'|(y, y') ≤ c δ [y = y' ∈ P]`. -/
theorem blockMajorant_diagonal_mul_blockLiftUnits_le [Fintype B] (ψ : V → ℂˣ) (d : V → ℂ)
    {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hψ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c) {P : Finset B}
    (hd : ∀ v, ‖d v‖ ≤ δ * (if β v ∈ P then 1 else 0)) (y y' : B) :
    blockMajorant (fun a : V × s ↦ β a.1) Prod.fst
      ((diagonal fun a : V × s ↦ d a.1) * blockLiftUnits (s := s) β ψ) y y' ≤
      c * δ * (if y = y' ∧ y ∈ P then 1 else 0) := by
  classical
  have h := blockMajorant_diagonal_mul_le (fun a : V × s ↦ β a.1) Prod.fst
    (blockLiftUnits (s := s) β ψ) (d := fun a : V × s ↦ d a.1)
    (δ := δ * (if y ∈ P then 1 else 0)) (by positivity) (y := y) (y' := y')
    fun a ha ↦ by rw [← ha]; exact hd a.1
  refine h.trans ?_
  calc δ * (if y ∈ P then 1 else 0) * blockMajorant (fun a : V × s ↦ β a.1) Prod.fst
        (blockLiftUnits (s := s) β ψ) y y'
      ≤ δ * (if y ∈ P then 1 else 0) * (c * (if y = y' then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (blockMajorant_blockLiftUnits_le β ψ hc hψ y y')
          (by positivity)
    _ = c * δ * (if y = y' ∧ y ∈ P then 1 else 0) := by
        by_cases hy : y = y'
        · subst hy
          by_cases hP : y ∈ P <;> simp [hP]
          ring
        · simp [hy]

end AffineSignedPerm

end
