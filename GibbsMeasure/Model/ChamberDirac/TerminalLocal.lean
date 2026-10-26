/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.TerminalEnlarged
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
for `c ≤ 3/2`, `δ ≤ (3/2) ε`; for diagonal weights at most one the same bounds hold in the block
majorant norm (`AffineSignedPerm.blockMajorantNorm_blockAverageUnits_le`,
`AffineSignedPerm.blockMajorantNorm_blockLiftUnits_le`,
`AffineSignedPerm.blockMajorantNorm_blockAverageUnits_mul_diagonal_le`,
`AffineSignedPerm.blockMajorantNorm_neg_diagonal_mul_blockLiftUnits_le`).

**Assembly at a complex connection.** Along the curve
`u ↦ (𝒟(z e^{u c}), Q(ψ e^{u d}), Q♯(ψ e^{u d}))` with photon bonds joining equal or
neighbouring unit blocks, charges `|c| ≤ ε` on the bonds over `P_B`, `|z e^{u c}| ≤ θ` on the
charged bonds, photon hop row sums `≤ h` with `θ h ≤ 8`, phases `|ψ e^{u d}|^{±1} ≤ e^{3𝔦/2}` with
`𝔦 ≤ 1/4` (so at most `3/2`, `ChamberDirac.exp_three_mul_div_two_le`) and `|d| ≤ (3/2) ε` on the
blocks of `P_B`:

* `ChamberDirac.blockMajorant_terminalFineMapsDeriv_chamberDiracC_le`:
  `|F_B|(z, z') ≤ ε (15 [z = z'] + 8 [z ~ z'])` on `P_B × P_B`;
  `ChamberDirac.blockMajorantNorm_terminalFineMapsDeriv_chamberDiracC_le`: `‖F_B‖_w ≤ 146 ε`
  for at most six neighbours and `w ≤ e` across a neighbour;
* `ChamberDirac.blockMajorant_deriv_terminalCoarseMaps_chamberDiracC_le` ([TP1] Proposition 7.1,
  (interacting-coarse-first), first line): given the terminal inputs `|S|, |H| ≤ C E` at the
  point, `|∂_B D|(y, y') ≤ 226 C² ε ∑_{z ∈ P_B} E(y, z) E(z, y')`;
  `ChamberDirac.weightedSchurNorm_deriv_terminalCoarseMaps_chamberDiracC_le`: for
  `E = e^{-g dY}` and `∑_{y'} e^{-(g/2) dY(y, y')} ≤ κ`, `‖∂_B D‖_{g/2} ≤ 226 C² κ² ε` and
  `∑ |∂_B D| ≤ 226 C² κ² ε |P_B|` (the second and third lines, `C_K = 226 𝒮²` for
  `κ ≤ (24/γ^F)³`);
* `ChamberDirac.isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le`
  ([TP1] (interacting-enlarged-inverse)): from `‖S(0)‖_w ≤ 𝒮` and `146 ε 𝒮 ≤ 1/2`, the fine
  operator is invertible with `‖S(T)‖_w ≤ 2 𝒮` for every `T ∈ [0, 1]`;
* `ChamberDirac.blockMajorantNorm_deriv_terminalCoarseMaps_chamberDiracC_le` ([TP1]
  (interacting-enlarged-derivative)): where `‖S‖_w ≤ 2 𝒮`, `‖∂_B D‖_w ≤ C_K' ε` and
  `∑ |∂_B D| ≤ C_K' ε |P_B|`, `C_K' = 1328 𝒮²`;
* `ChamberDirac.blockMajorantNorm_terminalCoarseMaps_chamberDiracC_sub_le` ([TP1] §7.2, the
  segment): the same two bounds for `D(T) - D(0)` from the data at `u = 0`.

The terminal inputs `|S|, |H| ≤ C E` and `‖S(0)‖_w ≤ 𝒮` ([TP1] (interacting-terminal-input)) and
the lattice geometry (neighbours, hop sums, the size of the links on the segment) are hypotheses.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §7.1, Proposition 7.1 and its proof; §7.2.
-/

@[expose] public section

noncomputable section

open Finset Matrix CubicalCell
open scoped NNReal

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

omit [DecidableEq V] in
/-- The block majorant norm of the block average with phases of modulus at most `c`, for
diagonal weights at most one, is at most `c`. -/
theorem blockMajorantNorm_blockAverageUnits_le [Fintype B] {ω : B → B → ℝ≥0}
    (hωd : ∀ y, ω y y ≤ 1) (ψ : V → ℂˣ) {c : ℝ} (hc : 0 ≤ c) (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c) :
    (blockMajorantNorm ω Prod.fst (fun b : V × s ↦ β b.1) (blockAverageUnits (s := s) β ψ) :
      ℝ) ≤ c :=
  blockMajorantNorm_le_of_diag hωd hc (blockMajorant_blockAverageUnits_le β ψ hc hψ)

omit [DecidableEq V] in
/-- The block majorant norm of the reverse average with inverse phases of modulus at most `c`,
for diagonal weights at most one, is at most `c`. -/
theorem blockMajorantNorm_blockLiftUnits_le [Fintype B] {ω : B → B → ℝ≥0}
    (hωd : ∀ y, ω y y ≤ 1) (ψ : V → ℂˣ) {c : ℝ} (hc : 0 ≤ c)
    (hψ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c) :
    (blockMajorantNorm ω (fun a : V × s ↦ β a.1) Prod.fst (blockLiftUnits (s := s) β ψ) : ℝ) ≤
      c :=
  blockMajorantNorm_le_of_diag hωd hc (blockMajorant_blockLiftUnits_le β ψ hc hψ)

/-- The block majorant norm of the derivative `Q diag(d)` of the block average, for phases of
modulus at most `c`, `|d| ≤ δ` on the blocks of `P` and diagonal weights at most one, is at most
`c δ`. -/
theorem blockMajorantNorm_blockAverageUnits_mul_diagonal_le [Fintype B] {ω : B → B → ℝ≥0}
    (hωd : ∀ y, ω y y ≤ 1) (ψ : V → ℂˣ) (d : V → ℂ) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hψ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c) {P : Finset B}
    (hd : ∀ v, ‖d v‖ ≤ δ * (if β v ∈ P then 1 else 0)) :
    (blockMajorantNorm ω Prod.fst (fun b : V × s ↦ β b.1)
      (blockAverageUnits (s := s) β ψ * diagonal fun b : V × s ↦ d b.1) : ℝ) ≤ c * δ :=
  blockMajorantNorm_le_of_diag hωd (mul_nonneg hc hδ) fun y y' ↦
    (blockMajorant_blockAverageUnits_mul_diagonal_le β ψ d hc hδ hψ hd y y').trans
      (mul_le_mul_of_nonneg_left (by split_ifs <;> simp_all) (mul_nonneg hc hδ))

/-- The block majorant norm of the derivative `-diag(d) Q'` of the reverse average, for inverse
phases of modulus at most `c`, `|d| ≤ δ` on the blocks of `P` and diagonal weights at most one, is
at most `c δ`. -/
theorem blockMajorantNorm_neg_diagonal_mul_blockLiftUnits_le [Fintype B] {ω : B → B → ℝ≥0}
    (hωd : ∀ y, ω y y ≤ 1) (ψ : V → ℂˣ) (d : V → ℂ) {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ)
    (hψ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c) {P : Finset B}
    (hd : ∀ v, ‖d v‖ ≤ δ * (if β v ∈ P then 1 else 0)) :
    (blockMajorantNorm ω (fun a : V × s ↦ β a.1) Prod.fst
      (-((diagonal fun a : V × s ↦ d a.1) * blockLiftUnits (s := s) β ψ)) : ℝ) ≤ c * δ := by
  rw [blockMajorantNorm_neg]
  exact blockMajorantNorm_le_of_diag hωd (mul_nonneg hc hδ) fun y y' ↦
    (blockMajorant_diagonal_mul_blockLiftUnits_le β ψ d hc hδ hψ hd y y').trans
      (mul_le_mul_of_nonneg_left (by split_ifs <;> simp_all) (mul_nonneg hc hδ))

end AffineSignedPerm

/-! ### The terminal coarse operator along a complex connection -/

namespace ChamberDirac

/-- **The complex-connection phase factor** ([TP1] (interacting-phase-bounds)): for
`𝔦(A) ≤ 1/4`, `e^{3 𝔦(A)/2} ≤ 3/2`. -/
theorem exp_three_mul_div_two_le {𝔦 : ℝ} (h : 𝔦 ≤ 1 / 4) : Real.exp (3 * 𝔦 / 2) ≤ 3 / 2 := by
  refine (Real.exp_le_exp.2 (show 3 * 𝔦 / 2 ≤ 3 / 8 by linarith)).trans ?_
  have hb := Real.exp_bound' (x := 3 / 8) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  linarith

open AffineSignedPerm

/-- **[TP1] proof of Proposition 7.1, the local insertion at a complex connection**: along the
curve `u ↦ (𝒟(z e^{u c}), Q(ψ e^{u d}), Q♯(ψ e^{u d}))` of the chamber Dirac matrix and the
unit-block maps, at `t`, with charges `|c| ≤ ε` on the photon bonds over `P` (`hcP`, `hcε`), the
photon bond joining equal or neighbouring unit blocks (`hnbr`), `|z e^{tc}| ≤ θ` on the charged
bonds, photon hop row sums `≤ h` with `θ h ≤ 8`, phases `|ψ e^{td}|^{±1} ≤ e^{3𝔦/2}` with
`𝔦 ≤ 1/4`, and phase derivatives `|d| ≤ (3/2) ε` on the blocks of `P`, the derivative
`F_B = R_B + b (Q'_B Q + Q' Q_B)` of the fine operator has
`|F_B|(z, z') ≤ ε (15 [z = z'] + 8 [z ~ z'])` on `P × P`. -/
theorem blockMajorant_terminalFineMapsDeriv_chamberDiracC_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} (t : ℂ) {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (d : X × SignedPerm (Fin (n + 1)) → ℂ)
    (hψ : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    (y y' : B₁) :
    blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) (fun a ↦ β₁ a.1.1)
      (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
        (chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))))
        y y' ≤
      ε * ((if y = y' then 15 else 0) + (if nbr y y' then 8 else 0)) *
        (if y ∈ P ∧ y' ∈ P then 1 else 0) := by
  have h32 := exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ v).trans h32
  have hψ32' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ' v).trans h32
  refine blockMajorant_terminalFineMapsDeriv_le (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
    β₁ a.1.1) Prod.fst hb0 hb1 hε (fun z' z'' ↦ ?_) (fun y z' ↦ ?_) (fun z' y ↦ ?_)
    (fun y z' ↦ ?_) (fun z' y ↦ ?_) y y'
  · refine (blockMajorant_chamberDiracDerivC_le p γ w ρ β₁ hnbr hε hθ hh hcP hcε hz hhop
      z' z'').trans ?_
    have hind : (0 : ℝ) ≤ if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0 := by
      split_ifs <;> norm_num
    calc θ * ε * h * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0)
        = θ * h * (ε * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0)) := by
          ring
      _ ≤ 8 * (ε * (if (z' = z'' ∨ nbr z' z'') ∧ z' ∈ P ∧ z'' ∈ P then 1 else 0)) :=
          mul_le_mul_of_nonneg_right hθh (mul_nonneg hε hind)
      _ = _ := by ring
  · exact blockMajorant_blockAverageUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ * U t) (by norm_num) hψ32 y z'
  · exact blockMajorant_blockLiftUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ * U t) (by norm_num) hψ32' z' y
  · have h' := blockMajorant_blockAverageUnits_mul_diagonal_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
      (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hd y z' (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if y = z' ∧ y ∈ P then 1 else 0) := h'
      _ = _ := by ring
  · rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
      (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hd z' y (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if z' = y ∧ z' ∈ P then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : z' = y
          · subst hzy
            ring
          · simp [hzy]

/-- **[TP1] Proposition 7.1, (interacting-coarse-first), first line, at a complex connection**:
along the curve `u ↦ (𝒟(z e^{u c}), Q(ψ e^{u d}), Q♯(ψ e^{u d}))` with the local hypotheses of
`blockMajorant_terminalFineMapsDeriv_chamberDiracC_le`, if at `t` the fine operator is invertible
and the terminal inputs satisfy `|S|, |H| ≤ C E` (with `E(z, z) = 1`, `E(z', y') ≤ e E(z, y')`
across a neighbour, at most six neighbours), then
`|∂_B D|(y, y') ≤ 226 C² ε ∑_{z ∈ P} E(y, z) E(z, y')`. -/
theorem blockMajorant_deriv_terminalCoarseMaps_chamberDiracC_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} (t : ℂ) {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hψ : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    (M : ℝ) {E : B₁ → B₁ → ℝ} (hE0 : ∀ y y', 0 ≤ E y y') (hEd : ∀ y, E y y = 1)
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' → E z' y' ≤ Real.exp 1 * E z y') {C : ℝ} (hC : 1 ≤ C)
    (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
      b).det)
    (hS : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a ↦ β₁ a.1.1) (terminalPropagatorMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b)
        y y' ≤ C * E y y')
    (hH : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      Prod.fst (terminalFieldMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b)
        y y' ≤ C * E y y')
    (y y' : B₁) :
    blockMajorant Prod.fst Prod.fst (deriv (fun u ↦ terminalCoarseMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u)) b) t)
        y y' ≤ 226 * C ^ 2 * ε * ∑ z ∈ P, E y z * E z y' := by
  have h32 := exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ v).trans h32
  have hψ32' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ' v).trans h32
  refine blockMajorant_deriv_terminalCoarseMaps_le
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) Prod.fst
    (hasDerivAt_chamberDiracC_mul_exp p γ w ρ M z c t)
    (hasDerivAt_blockAverageUnits_mul_exp (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      ψ d hU t)
    (hasDerivAt_blockLiftUnits_mul_exp (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      ψ d hU t) hF hE0 hEd hnbr6 hEn hε hC hb0 hb1 hS hH
    (blockMajorant_terminalFineMapsDeriv_chamberDiracC_le p γ w ρ β₁ hnbr t hε hθ hh hθh h𝔦 hb0
      hb1 hcP hcε hz hhop ψ d hψ hψ' hd)
    (fun y z' ↦ blockMajorant_blockAverageUnits_le (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ * U t) (by norm_num) hψ32 y z') (fun y z' ↦ ?_) (fun z' y ↦ ?_) y y'
  · have h' := blockMajorant_blockAverageUnits_mul_diagonal_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
      (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hd y z' (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if y = z' ∧ y ∈ P then 1 else 0) := h'
      _ = _ := by ring
  · rw [blockMajorant_neg]
    have h' := blockMajorant_diagonal_mul_blockLiftUnits_le
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
      (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hd z' y (s := s)
    calc _ ≤ 3 / 2 * (3 / 2 * ε) * (if z' = y ∧ z' ∈ P then 1 else 0) := h'
      _ = _ := by
          by_cases hzy : z' = y
          · subst hzy
            ring
          · simp [hzy]

/-- **The norm of the local insertion at a complex connection** ([TP1] proof of Proposition 7.1,
`‖F_B‖_γ ≤ 146 ε`): in the setting of `blockMajorant_terminalFineMapsDeriv_chamberDiracC_le`, at
most six neighbours on each side and block weights `w ≤ 1` on the diagonal, `w ≤ e` across a
neighbour, the derivative of the fine operator has `‖F_B‖_w ≤ 146 ε`. Only the weighted phase
bound `b * ‖d‖ ≤ 3 ε / 2` is required; there is no upper bound on the nonnegative penalty.
This follows by moving `b` into the averaging derivatives and using the unit-penalty estimate. -/
theorem blockMajorantNorm_terminalFineMapsDeriv_chamberDiracC_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B₁ → B₁ → ℝ≥0} (hwd : ∀ y, ω y y ≤ 1)
    (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (t : ℂ) (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (d : X × SignedPerm (Fin (n + 1)) → ℂ)
    (hψ : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, b * ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    :
    (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) (terminalFineMapsDeriv b
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
        (chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))))
      : ℝ) ≤ 146 * ε := by
  have hbd (v) : ‖(b : ℂ) * d v‖ ≤
      3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0) := by
    simpa only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb0] using hd v
  have hdiag : (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      (b : ℂ) * d a.1) = (b : ℂ) • diagonal (fun a ↦ d a.1) :=
    diagonal_smul (b : ℂ) _
  have hbound := blockMajorantNorm_le_of_local
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
    hnbr6 hnbr6' hwd hwn hε fun y y' ↦
      (blockMajorant_terminalFineMapsDeriv_chamberDiracC_le p γ w ρ β₁ hnbr t
        hε hθ hh hθh h𝔦 (b := 1) (by norm_num) (by norm_num) hcP hcε hz hhop ψ
        (fun v ↦ (b : ℂ) * d v) hψ hψ' hbd y y').trans
          (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num))
  simpa only [hdiag, Matrix.mul_smul, Matrix.smul_mul, ← smul_neg,
    ← terminalFineMapsDeriv_mul, mul_one] using hbound

/-- **[TP1] (interacting-enlarged-inverse) at a complex connection**: along the segment
`u ∈ [0, 1]` of the curve `u ↦ (𝒟(z e^{u c}), Q(ψ e^{u d}), Q♯(ψ e^{u d}))`, with the local
bond and phase bounds of `blockMajorantNorm_terminalFineMapsDeriv_chamberDiracC_le` on the
whole segment, including `b * ‖d‖ ≤ 3 ε / 2`, if at `u = 0` the fine operator is invertible
with `‖S‖_w ≤ 𝒮` and `146 ε 𝒮 ≤ 1/2`, then at every
`u = T ∈ [0, 1]` it is invertible with `‖S‖_w ≤ 2 𝒮`. -/
theorem isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B₁ → B₁ → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v,
      ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, b * ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    {𝒮 : ℝ≥0} (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0)) b).det)
    (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0)) b) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) {T : ℝ} (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (T * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U T))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U T)) b).det ∧
    blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M (fun l ↦ z l * Complex.exp (T * c l)))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U T))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U T)) b) ≤ 2 * 𝒮 := by
  have hz0 : (fun l ↦ z l * Complex.exp (0 * c l)) = z := funext fun l ↦ by simp
  have h := isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_le_of_segment
    (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) hw1 hwd hw
    (R := fun u ↦ chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
    (Q := fun u ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ * U u))
    (Q' := fun u ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
      (ψ * U u))
    (fun t _ ↦ hasDerivAt_chamberDiracC_mul_exp p γ w ρ M z c t)
    (fun t _ ↦ hasDerivAt_blockAverageUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t)
    (fun t _ ↦ hasDerivAt_blockLiftUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t) hε
    (fun t ht ↦ blockMajorantNorm_terminalFineMapsDeriv_chamberDiracC_le p γ w ρ β₁ hnbr hnbr6
      hnbr6' hwd hwn hε hθ hh hθh h𝔦 hb0 hcP hcε hhop ψ (t : ℂ)
      (hz t (Set.Ico_subset_Icc_self ht)) d (hψ t (Set.Ico_subset_Icc_self ht))
      (hψ' t (Set.Ico_subset_Icc_self ht)) hd)
    (by simpa only [hz0] using hF) (by simpa only [hz0] using hS) hsmall hT
  exact h

/-- **[TP1] Proposition 7.1, (interacting-coarse-first), the norms, at a complex connection**: in
the setting of `blockMajorant_deriv_terminalCoarseMaps_chamberDiracC_le` with the decay profile
`E = e^{-g dY}` of a symmetric `dY ≥ 0` with the triangle inequality and
`∑_{y'} e^{-(g/2) dY(y, y')} ≤ κ`, the derivative of the coarse operator has
`‖∂_B D‖_{g/2} ≤ 226 C² κ² ε` (the block majorant in the Schur norm weighted by `e^{(g/2) dY}`) and
`∑_{y, y'} |∂_B D|(y, y') ≤ 226 C² κ² ε |P_B|`. [TP1]'s `C_K = 226 𝒮²`, `𝒮 = C (24/γ^F)³`, is
this constant for `κ ≤ (24/γ^F)³`. -/
theorem weightedSchurNorm_deriv_terminalCoarseMaps_chamberDiracC_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} (t : ℂ) {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hψ : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    (M : ℝ) {dY : B₁ → B₁ → ℝ} (hd0 : ∀ y y', 0 ≤ dY y y') (hdd : ∀ y, dY y y = 0)
    (hsymm : ∀ y y', dY y y' = dY y' y) (htri : ∀ x y z, dY x z ≤ dY x y + dY y z) {g κ : ℝ}
    (hg : 0 ≤ g) (hκ : ∀ y, ∑ y', Real.exp (-(g / 2 * dY y y')) ≤ κ)
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6)
    (hEn : ∀ z z' y', nbr z z' →
      Real.exp (-(g * dY z' y')) ≤ Real.exp 1 * Real.exp (-(g * dY z y'))) {C : ℝ} (hC : 1 ≤ C)
    (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b).det)
    (hS : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a ↦ β₁ a.1.1) (terminalPropagatorMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U t)) b)
        y y' ≤ C * Real.exp (-(g * dY y y')))
    (hH : ∀ y y', blockMajorant (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      Prod.fst (terminalFieldMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U t)) b)
        y y' ≤ C * Real.exp (-(g * dY y y'))) :
    (weightedSchurNorm (expWeight (g / 2) dY) (of (blockMajorant Prod.fst Prod.fst
      (deriv (fun u ↦ terminalCoarseMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u)) b) t))) : ℝ) ≤ 226 * C ^ 2 * κ ^ 2 * ε ∧
    ∑ y, ∑ y', blockMajorant Prod.fst Prod.fst (deriv (fun u ↦ terminalCoarseMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u)) b) t) y y' ≤
      226 * C ^ 2 * κ ^ 2 * ε * #P := by
  have hpt := blockMajorant_deriv_terminalCoarseMaps_chamberDiracC_le p γ w ρ β₁ hnbr t hε hθ hh
    hθh h𝔦 hb0 hb1 hcP hcε hz hhop ψ d hU hψ hψ' hd M
    (E := fun y y' ↦ Real.exp (-(g * dY y y'))) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun y ↦ by simp [hdd]) hnbr6 hEn hC hF hS hH
  have hK : 0 ≤ 226 * C ^ 2 * ε := by positivity
  have hκ' : ∀ y', ∑ y, Real.exp (-(g / 2 * dY y y')) ≤ κ := fun y' ↦ by
    simpa only [hsymm _ y'] using hκ y'
  constructor
  · have h := weightedSchurNorm_expWeight_le_of_le_chain hsymm htri hg hK hκ
      (O := of (blockMajorant Prod.fst Prod.fst _)) (fun y y' ↦ blockMajorant_nonneg _ _ _ _ _)
      (fun y y' ↦ hpt y y')
    linarith
  · have h := sum_sum_le_of_le_chain hd0 hg hK hκ hκ' (fun y y' ↦ hpt y y')
    linarith

/-- **[TP1] (interacting-enlarged-derivative) at a complex connection**: along the curve
`u ↦ (𝒟(z e^{u c}), Q(ψ e^{u d}), Q♯(ψ e^{u d}))`, with the local hypotheses of
`blockMajorantNorm_terminalFineMapsDeriv_chamberDiracC_le` at `t`, at a point where the fine
operator is invertible with `‖S‖_w ≤ 2 𝒮`, `𝒮 ≥ 1`, for submultiplicative weights at least one,
the derivative of the coarse operator has `‖∂_B D‖_w ≤ 1328 𝒮² ε = C_K' ε` and
`∑_{y, y'} |∂_B D|(y, y') ≤ C_K' ε |P_B|`. -/
theorem blockMajorantNorm_deriv_terminalCoarseMaps_chamberDiracC_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B₁ → B₁ → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    (t : ℂ) (hz : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (hψ : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2)) {𝒮 : ℝ} (h𝒮 : 1 ≤ 𝒮)
    (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b).det)
    (hS : (blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U t)) b) : ℝ) ≤ 2 * 𝒮) :
    (blockMajorantNorm ω Prod.fst Prod.fst (deriv (fun u ↦ terminalCoarseMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u)) b) t) : ℝ) ≤ 1328 * 𝒮 ^ 2 * ε ∧
    ∑ y, ∑ y', blockMajorant Prod.fst Prod.fst (deriv (fun u ↦ terminalCoarseMaps
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
          (ψ * U u)) b) t) y y' ≤
      1328 * 𝒮 ^ 2 * ε * #P := by
  have h32 := exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ v).trans h32
  have hψ32' : ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 := fun v ↦ (hψ' v).trans h32
  have hpt := blockMajorant_terminalFineMapsDeriv_chamberDiracC_le p γ w ρ β₁ hnbr t hε hθ hh
    hθh h𝔦 hb0 hb1 hcP hcε hz hhop ψ d hψ hψ' hd
  have hder := hasDerivAt_terminalCoarseMaps (b := b)
    (hasDerivAt_chamberDiracC_mul_exp p γ w ρ M z c t)
    (hasDerivAt_blockAverageUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t)
    (hasDerivAt_blockLiftUnits_mul_exp (s := s)
      (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t) hF
  have hdt : deriv (fun u ↦ terminalCoarseMaps
      (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U u))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U u)) b) t =
      terminalCoarseMapsDeriv b
        (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
        (chamberDiracDerivC p γ w ρ (fun l ↦ z l * Complex.exp (t * c l)) c)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1)
        (-((diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ d a.1) *
          blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))) := by
    open scoped Matrix.Norms.Elementwise in
    exact hder.deriv
  rw [hdt]
  have hQ := blockMajorantNorm_blockAverageUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) (by norm_num) hψ32 (s := s)
  have hQ' := blockMajorantNorm_blockLiftUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) (by norm_num) hψ32' (s := s)
  have hQ₁ := blockMajorantNorm_blockAverageUnits_mul_diagonal_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) d (by norm_num)
    (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hd (s := s)
  have hQ'₁ := blockMajorantNorm_neg_diagonal_mul_blockLiftUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) d (by norm_num)
    (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hd (s := s)
  have h94 : 3 / 2 * (3 / 2 * ε) = 9 / 4 * ε := by ring
  rw [h94] at hQ₁ hQ'₁
  constructor
  · exact blockMajorantNorm_terminalCoarseMapsDeriv_le
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) Prod.fst hw hb0 hb1 h𝒮 hε hS
      (blockMajorantNorm_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
        hnbr6 hnbr6' hwd hwn hε fun y y' ↦
        (hpt y y').trans (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)))
      hQ hQ' hQ₁ hQ'₁
  · refine sum_sum_blockMajorant_terminalCoarseMapsDeriv_le
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) Prod.fst
      hw1 hw hb0 hb1 h𝒮 hε hS hQ hQ'
      (sum_sum_blockMajorant_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) hnbr6 hε hpt)
      (sum_sum_blockMajorant_le_of_diag fun y z' ↦ ?_)
      (sum_sum_blockMajorant_le_of_diag fun z' y ↦ ?_)
    · rw [← h94]
      exact blockMajorant_blockAverageUnits_mul_diagonal_le
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
        (by positivity : 0 ≤ 3 / 2 * ε) hψ32 hd y z' (s := s)
    · rw [blockMajorant_neg, ← h94]
      exact blockMajorant_diagonal_mul_blockLiftUnits_le
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
        (by positivity : 0 ≤ 3 / 2 * ε) hψ32' hd z' y (s := s)

/-- **[TP1] §7.2, the coarse operator along a segment at complex connections**: along the segment
`u ∈ [0, 1]` of the curve `u ↦ (𝒟(z e^{u c}), Q(ψ e^{u d}), Q♯(ψ e^{u d}))`, with the local
hypotheses of `blockMajorant_terminalFineMapsDeriv_chamberDiracC_le` on the whole segment, if at
`u = 0` the fine operator is invertible with `‖S‖_w ≤ 𝒮`, `𝒮 ≥ 1` and `146 ε 𝒮 ≤ 1/2`, then for
`T ∈ [0, 1]`, `‖D(T) - D(0)‖_w ≤ 1328 𝒮² ε = C_K' ε` and
`∑_{y, y'} |D(T) - D(0)|(y, y') ≤ C_K' ε |P_B|`: the fine operator stays invertible with
`‖S‖_w ≤ 2 𝒮` on the segment
(`isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le`)
and the derivative bounds of `blockMajorantNorm_deriv_terminalCoarseMaps_chamberDiracC_le`
integrate (`blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment`,
`sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment`). -/
theorem blockMajorantNorm_terminalCoarseMaps_chamberDiracC_sub_le
    {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin (n + 1) → ℤ) →+ X) {s : Type*} [DecidableEq s] [Fintype s]
    (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ) {B₁ : Type*}
    [DecidableEq B₁] [Fintype B₁] (β₁ : X → B₁) {nbr : B₁ → B₁ → Prop} [DecidableRel nbr]
    (hnbr : ∀ x : X × SignedPerm (Fin (n + 1)),
      β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 = β₁ x.1 ∨
        nbr (β₁ x.1) (β₁ (chamberNeighbor p x (Fin.last (n + 1))).1))
    (hnbr6 : ∀ z, #{z' | nbr z z'} ≤ 6) (hnbr6' : ∀ z', #{z | nbr z z'} ≤ 6)
    {ω : B₁ → B₁ → ℝ≥0} (hw1 : ∀ y y', 1 ≤ ω y y') (hwd : ∀ y, ω y y ≤ 1)
    (hw : ∀ i j k, ω i k ≤ ω i j * ω j k) (hwn : ∀ z z', nbr z z' → (ω z z' : ℝ) ≤ Real.exp 1)
    {z c : CubicalCell X (Fin (n + 1)) 1 → ℂ} {P : Finset B₁} {ε θ h 𝔦 b : ℝ}
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hh : 0 ≤ h) (hθh : θ * h ≤ 8) (h𝔦 : 𝔦 ≤ 1 / 4)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hcP : ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      β₁ x.1 ∈ P ∧ β₁ (chamberNeighbor p x (Fin.last (n + 1))).1 ∈ P)
    (hcε : ∀ x, ‖bondChargeC p c x (Fin.last (n + 1))‖ ≤ ε)
    (hhop : ∀ (r : SignedPerm (Fin (n + 1))) (α : s),
      ∑ α', ‖bondHopping γ w ρ r (Fin.last (n + 1)) α α'‖ ≤ h)
    (ψ : X × SignedPerm (Fin (n + 1)) → ℂˣ) {U : ℂ → X × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x, bondChargeC p c x (Fin.last (n + 1)) ≠ 0 →
      ‖bondPhaseC p (fun l ↦ z l * Complex.exp (t * c l)) x (Fin.last (n + 1))‖ ≤ θ)
    (d : X × SignedPerm (Fin (n + 1)) → ℂ) (hU : ∀ r v, (U r v : ℂ) = Complex.exp (r * d v))
    (hψ : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hψ' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v,
      ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (3 * 𝔦 / 2))
    (hd : ∀ v, ‖d v‖ ≤ 3 / 2 * ε * (if β₁ v.1 ∈ P then 1 else 0))
    {𝒮 : ℝ≥0} (hF : IsUnit (terminalFineMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0)) b).det)
    (hS : blockMajorantNorm ω (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M z)
      (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0))
      (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U 0)) b) ≤ 𝒮)
    (hsmall : 146 * ε * 𝒮 ≤ 1 / 2) (h𝒮 : 1 ≤ (𝒮 : ℝ)) {T : ℝ}
    (hT : T ∈ Set.Icc (0 : ℝ) 1) :
    (blockMajorantNorm ω Prod.fst Prod.fst
      (terminalCoarseMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (T * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U T))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U T)) b -
      terminalCoarseMaps (chamberDiracC p γ w ρ M z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U 0))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U 0))
          b) : ℝ) ≤
      1328 * (𝒮 : ℝ) ^ 2 * ε ∧
    ∑ y, ∑ y', blockMajorant Prod.fst Prod.fst
      (terminalCoarseMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (T * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U T))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U T)) b -
      terminalCoarseMaps (chamberDiracC p γ w ρ M z)
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U 0))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U 0))
          b) y y' ≤
      1328 * (𝒮 : ℝ) ^ 2 * ε * #P := by
  have h32 := exp_three_mul_div_two_le h𝔦
  have hψ32 : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, ‖((ψ * U t) v : ℂ)‖ ≤ 3 / 2 :=
    fun t ht v ↦ (hψ t ht v).trans h32
  have hψ32' : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, ‖((((ψ * U t) v)⁻¹ : ℂˣ) : ℂ)‖ ≤ 3 / 2 :=
    fun t ht v ↦ (hψ' t ht v).trans h32
  have hinv := fun (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦
    isUnit_det_and_blockMajorantNorm_terminalPropagatorMaps_chamberDiracC_le p γ w ρ M β₁ hnbr
      hnbr6 hnbr6' hw1 hwd hw hwn hε hθ hh hθh h𝔦 hb0 hcP hcε hhop ψ hz d hU hψ hψ'
      (fun v ↦ (mul_le_mul_of_nonneg_right hb1 (norm_nonneg (d v))).trans
        (by simpa only [one_mul] using hd v)) hF hS
      hsmall ht
  have hS2 : ∀ t ∈ Set.Ico (0 : ℝ) 1, (blockMajorantNorm ω
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1)
      (terminalPropagatorMaps (chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (t * c l))
        (blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
        (blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t))
          b) : ℝ) ≤
      2 * 𝒮 := fun t ht ↦ by
    have h := NNReal.coe_le_coe.2 (hinv t (Set.Ico_subset_Icc_self ht)).2
    push_cast at h
    exact h
  have hpt := fun (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) ↦
    blockMajorant_terminalFineMapsDeriv_chamberDiracC_le p γ w ρ β₁ hnbr (t : ℂ) hε hθ hh hθh h𝔦
      hb0 hb1 hcP hcε (hz t (Set.Ico_subset_Icc_self ht)) hhop ψ d
      (hψ t (Set.Ico_subset_Icc_self ht)) (hψ' t (Set.Ico_subset_Icc_self ht)) hd
  have h94 : 3 / 2 * (3 / 2 * ε) = 9 / 4 * ε := by ring
  have hQ := fun (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) ↦ blockMajorantNorm_blockAverageUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) (by norm_num)
    (hψ32 t (Set.Ico_subset_Icc_self ht)) (s := s)
  have hQ' := fun (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) 1) ↦ blockMajorantNorm_blockLiftUnits_le
    (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) (by norm_num)
    (hψ32' t (Set.Ico_subset_Icc_self ht)) (s := s)
  have hz0 : (fun l ↦ z l * Complex.exp (0 * c l)) = z := funext fun l ↦ by simp
  have hR := fun (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦
    hasDerivAt_chamberDiracC_mul_exp p γ w ρ M z c t
  have hQd := fun (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦ hasDerivAt_blockAverageUnits_mul_exp
    (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t
  have hQ'd := fun (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) 1) ↦ hasDerivAt_blockLiftUnits_mul_exp
    (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d hU t
  constructor
  · have h := blockMajorantNorm_terminalCoarseMaps_sub_le_of_segment
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) Prod.fst hw
      (R := fun u ↦ chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
      (Q := fun u ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
      (Q' := fun u ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
      hR hQd hQ'd hb0 hb1 h𝒮 hε (fun t ht ↦ (hinv t ht).1) hS2
      (fun t ht ↦ blockMajorantNorm_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) hnbr6 hnbr6' hwd hwn hε fun y y' ↦
        (hpt t ht y y').trans (mul_le_of_le_one_right (by positivity) (by split_ifs <;> norm_num)))
      hQ hQ'
      (fun t ht ↦ (blockMajorantNorm_blockAverageUnits_mul_diagonal_le
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) d (by norm_num)
        (by positivity : 0 ≤ 3 / 2 * ε) (hψ32 t (Set.Ico_subset_Icc_self ht)) hd (s := s)).trans
        h94.le)
      (fun t ht ↦ (blockMajorantNorm_neg_diagonal_mul_blockLiftUnits_le
        (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) hwd (ψ * U t) d (by norm_num)
        (by positivity : 0 ≤ 3 / 2 * ε) (hψ32' t (Set.Ico_subset_Icc_self ht)) hd (s := s)).trans
        h94.le) hT
    simpa only [hz0] using h
  · have h := sum_sum_blockMajorant_terminalCoarseMaps_sub_le_of_segment
      (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) Prod.fst hw1 hw
      (R := fun u ↦ chamberDiracC p γ w ρ M fun l ↦ z l * Complex.exp (u * c l))
      (Q := fun u ↦ blockAverageUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
      (Q' := fun u ↦ blockLiftUnits (s := s) (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
        (ψ * U u))
      hR hQd hQ'd hb0 hb1 h𝒮 hε (fun t ht ↦ (hinv t ht).1) hS2 hQ hQ'
      (fun t ht ↦ sum_sum_blockMajorant_le_of_local
        (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ β₁ a.1.1) hnbr6 hε (hpt t ht))
      (fun t ht ↦ sum_sum_blockMajorant_le_of_diag fun y z' ↦ by
        rw [← h94]
        exact blockMajorant_blockAverageUnits_mul_diagonal_le
          (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
          (by positivity : 0 ≤ 3 / 2 * ε) (hψ32 t (Set.Ico_subset_Icc_self ht)) hd y z' (s := s))
      (fun t ht ↦ sum_sum_blockMajorant_le_of_diag fun z' y ↦ by
        rw [blockMajorant_neg, ← h94]
        exact blockMajorant_diagonal_mul_blockLiftUnits_le
          (fun v : X × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (ψ * U t) d (by norm_num)
          (by positivity : 0 ≤ 3 / 2 * ε) (hψ32' t (Set.Ico_subset_Icc_self ht)) hd z' y (s := s))
      hT
    simpa only [hz0] using h

end ChamberDirac

end
