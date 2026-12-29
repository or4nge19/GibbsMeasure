/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDensityScaling
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DeterminantFlow

/-!
# The determinant activities accumulated along the flow

QED3.tex 31a47c5 (l.17945–17989) carries the scalar determinant activities of every block
integration to the terminal level: `𝔓_0 = 0`,
`𝔓_{j+1}(Y, C) = ∑_{X̄^L = LY} (𝔓_j(X, C_L) + E_j^det(X, C_L))` (eq:interacting-P-recursion,
l.17957–17962), the iterate from zero of the external scalar map `Extraction.externalStep`
(eq:rgnl-external-scalar-map). This file defines the family and proves its bound.

* `Extraction.accumulatedDeterminant`: the family `𝔓_j` over level-indexed polymer cells `C j`,
  connections `A j`, polymer sets `𝒳 j`, class maps `cls j` (`X ↦` the blocks met by `X`),
  scalings `scale j` (`C ↦ C_L`) and local determinant families `Ed j` (`E_j^d`);
  `accumulatedDeterminant_apply_zero`: it vanishes at the zero connection (l.17963–17964).
* `Extraction.norm_externalStep_le`: one step of the bound. If `‖E^d(X, A)‖ ≤ B e^{-(κ+1) d(X)}`
  on a set `G ∋ 0` containing the domain `𝔛`, `‖𝔓(X, ·)‖ ≤ 2B e^{-κ d(X)}` on `𝔛` along the fibre
  of `Y`, the fibre sum of `e^{-κ d(X)}` is at most `c e^{-Λ d(Y)}`, `κ ≤ Λ`,
  `c e^{-(Λ - κ)} ≤ 1/2` and `d(Y) ≥ 1`, then the next family is at most `2B e^{-κ d(Y)}` at `Y`:
  the recursion `q_{j+1} ≤ (q_j + 2 C_d M³)/2` of l.17979–17981
  (`DeterminantFlow.norm_sum_le_half`).
* `Extraction.norm_accumulatedDeterminant_le`: **reduction of eq:interacting-P-bound**
  (l.17982–17985) to eq:interacting-determinant-input (l.17953–17955) and to the reblocking
  hypotheses at every level.
* `Extraction.norm_externalStep_torus_le`: the step from the torus `(ℤ/L N')³` to `(ℤ/N')³`; the
  carrier's reblocking estimate `Polymer.sum_exp_neg_mul_size_coarse_le` ([RN1,
  eq:polymer-reblock-sum]: `c_rb = c_X K₀`, rate `L(κ - κ₀ - 1)`) and the coarse size bound
  `Polymer.mul_size_coarse_le` discharge the reblocking hypotheses, and `κ₀ ≤ κ` follows from the
  printed `L(κ - κ₀ - 1) ≥ κ`.
* `norm_chamberExternalStep_le`: **reduction of the step of eq:interacting-P-bound at the chamber
  step map** `chamberExternalStep` to eq:interacting-determinant-input for
  `E^d_k = chamberDeterminantTerm` (AUDIT-2 M3; at the chamber term, real characters:
  `exists_chargeCeiling_norm_chamberDeterminantTerm_le`).
* `exists_reblockRate`: the two rate conditions of l.17977–17978 hold at `L = 2`,
  `κ = 4κ₀ + 10` (outside the print's `L`, review RV115 finding 9);
  `exists_reblockRate_of_two_le`: they hold at every `L ≥ 2` with `κ = 3κ₀ + 3L + 2`, which also
  satisfies `κ₀ + 2 ≤ κ`, in particular (`exists_reblockRate_admissible`) at the admissible `L = 13`
  (odd, `L ≥ 13`).
* `Extraction.sum_accumulatedDeterminant`: eq:interacting-P-telescope (l.17998–18000,
  l.18021–18023) at the family, `∑_X 𝔓_k(X, a_k) = ∑_{j < k} ∑_X E_j^det(X, a_j)`, when every
  polymer's class is a polymer of the next level and `a_j = (a_{j+1})_L`.
* `Extraction.div_eq_exp_sum_accumulatedDeterminant_mul`: **reduction of
  eq:interacting-determinant-telescope** (l.17993–17997, proof l.18008–18027) at the family to the
  one-step identities `det D_{j+1} = b^{4n_{j+1}} det D_j / δZ_j` and the normalized quotients
  `δZ_j(a)/δZ_j(0) = exp ∑_X E_j^det(X, a)` below the stop (at `j ≥ 1` the carrier has both at the
  step's operators, `det_coarseOperatorC_succ_eq_div` and route step B4
  `exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift`; at `j = 0` they are owed).

Relation to `R/DeterminantFlow` (review RV115, finding 9): only `DeterminantFlow.norm_sum_le_half`
is consumed (in `Extraction.norm_externalStep_le`). The three inductions of that file,
`DeterminantFlow.norm_le_of_recursion`, `DeterminantFlow.sum_eq_sum_range_sum` and
`DeterminantFlow.div_eq_exp_sum_mul_div`, are redone at the defined family as
`Extraction.norm_accumulatedDeterminant_le`, `Extraction.sum_accumulatedDeterminant` and
`Extraction.div_eq_exp_sum_accumulatedDeterminant_mul`: parallel statements, not consumers.

Not here: analyticity and locality of `𝔓_j` (l.17963–17969); the level family of the reference
torus on which the chamber steps iterate (sides `K'_j = L K'_{j+1}`); the level-zero step
(l.17986–17989).

## References

* QED3.tex 31a47c5: l.17945–18027 (eq:interacting-determinant-input,
  eq:interacting-P-recursion, eq:interacting-P-bound, eq:interacting-determinant-telescope,
  eq:interacting-P-telescope); eq:rgnl-external-scalar-map l.12659–12663.
* [RN1] *Relevant extraction and contraction of local interactions*, App. B
  (eq:polymer-reblock-sum).
-/

@[expose] public section

noncomputable section

open Finset Real

namespace AbelianGauge.Extraction

section Family

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **The determinant activities accumulated along the flow** (QED3.tex 31a47c5 l.17957–17962,
eq:interacting-P-recursion): `𝔓_0 = 0` and
`𝔓_{j+1}(Y, C) = ∑_{X ∈ 𝒳_j, cls_j X = Y} (𝔓_j(X, C_L) + E_j^det(X, C_L))` with
`E_j^det(X, A) = E_j^d(X, A) - E_j^d(X, 0)`: the iterate of `externalStep` from zero. Level `j`
has polymer cells `C j`, connections `A j`, polymers `𝒳 j`, the class map `cls j` (on the torus
`X ↦ X.image (torusCoarse L N')`), the scaling `scale j : A (j + 1) → A j` (`C ↦ C_L`) and the
local determinant family `Ed j` (`E_j^d`).
Label RV115-g: AS PRINTED at host generality. QED3.tex 31a47c5 eq:interacting-P-recursion
l.17957–17962: 𝔓_0 = 0, 𝔓_{j+1} = externalStep(𝔓_j, E_j^d), over level-indexed cells,
connections, polymer sets, class maps and scalings. The printed family on the reference torus is
the instance at the chamber level family, which is OWED; E_0^d is an argument (the print's level
zero has 192 components, l.17986–17989). -/
def accumulatedDeterminant (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) : ∀ j, Finset (C j) → A j → ℂ
  | 0 => fun _ _ ↦ 0
  | j + 1 =>
    externalStep (𝒳 j) (cls j) (scale j) (accumulatedDeterminant 𝒳 cls scale Ed j) (Ed j)

variable (𝒳 : ∀ j, Finset (Finset (C j))) (cls : ∀ j, Finset (C j) → Finset (C (j + 1)))
  (scale : ∀ j, A (j + 1) → A j) (Ed : ∀ j, Finset (C j) → A j → ℂ)

theorem accumulatedDeterminant_zero (X : Finset (C 0)) (c : A 0) :
    accumulatedDeterminant 𝒳 cls scale Ed 0 X c = 0 :=
  rfl

theorem accumulatedDeterminant_succ (j : ℕ) :
    accumulatedDeterminant 𝒳 cls scale Ed (j + 1) =
      externalStep (𝒳 j) (cls j) (scale j) (accumulatedDeterminant 𝒳 cls scale Ed j) (Ed j) :=
  rfl

/-- **`𝔓_j` vanishes at the zero connection** (QED3.tex 31a47c5 l.17963–17964): when every
scaling fixes `0`, `E_j^det(X, 0) = 0` at every step. -/
theorem accumulatedDeterminant_apply_zero (hs : ∀ j, scale j 0 = 0) (j : ℕ) (X : Finset (C j)) :
    accumulatedDeterminant 𝒳 cls scale Ed j X 0 = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [accumulatedDeterminant_succ]
    simp only [externalStep, hs, externalDeterminant, sub_self, add_zero, ih, sum_const_zero]

end Family

section Step

variable {C C' A A' : Type*} [DecidableEq C'] [NormedAddCommGroup A]

/-- **One step of the accumulated bound** (QED3.tex 31a47c5 l.17971–17981): if the local
determinant family obeys `‖E^d(X, A)‖ ≤ B e^{-(κ+1) d(X)}` on a set `G ∋ 0` containing the domain
`𝔛` (eq:interacting-determinant-input with `B = C_d M³`), the scaled connection lies in `𝔛`, the
incoming family obeys `‖𝔓(X, C_L)‖ ≤ 2B e^{-κ d(X)}` on the fibre of `Y`, the fibre sum of
`e^{-κ d(X)}` is at most `c e^{-Λ d(Y)}` (the reblocking estimate), `κ ≤ Λ`,
`c e^{-(Λ - κ)} ≤ 1/2` and `d(Y) ≥ 1`, then `‖𝔓_{j+1}(Y, C)‖ ≤ 2B e^{-κ d(Y)}`: the fibre terms are
at most `4B e^{-κ d(X)}` (`‖E^det‖ ≤ 2B e^{-(κ+1)d} ≤ 2B e^{-κ d}`) and the reblocking halves
them. -/
theorem norm_externalStep_le (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (scale : A' → A) (𝔓 Ed : Finset C → A → ℂ) (d : Finset C → ℝ) {G 𝔛 : Set A}
    {κ Λ c B dY : ℝ} (hB : 0 ≤ B) (hκΛ : κ ≤ Λ) (hc : c * exp (-(Λ - κ)) ≤ 1 / 2)
    (hY1 : 1 ≤ dY) (hG0 : 0 ∈ G) (h𝔛G : 𝔛 ⊆ G) (hd : ∀ X ∈ 𝒳, 0 ≤ d X)
    (hEd : ∀ X ∈ 𝒳, ∀ a ∈ G, ‖Ed X a‖ ≤ B * exp (-((κ + 1) * d X))) {Y : Finset C'}
    (hrb : ∑ X ∈ 𝒳 with cls X = Y, exp (-(κ * d X)) ≤ c * exp (-(Λ * dY))) {a : A'}
    (ha : scale a ∈ 𝔛)
    (h𝔓 : ∀ X ∈ 𝒳, cls X = Y → ‖𝔓 X (scale a)‖ ≤ 2 * B * exp (-(κ * d X))) :
    ‖externalStep 𝒳 cls scale 𝔓 Ed Y a‖ ≤ 2 * B * exp (-(κ * dY)) := by
  have hf : ∀ X ∈ 𝒳.filter (fun X ↦ cls X = Y),
      ‖𝔓 X (scale a) + externalDeterminant Ed X (scale a)‖ ≤ 4 * B * exp (-(κ * d X)) := by
    intro X hX
    obtain ⟨hX𝒳, hXY⟩ := mem_filter.1 hX
    have hdX := hd X hX𝒳
    have hexp : exp (-((κ + 1) * d X)) ≤ exp (-(κ * d X)) := exp_le_exp.2 (by nlinarith)
    have hBexp := mul_le_mul_of_nonneg_left hexp hB
    have hE : ‖externalDeterminant Ed X (scale a)‖ ≤ 2 * B * exp (-(κ * d X)) := by
      calc ‖externalDeterminant Ed X (scale a)‖ ≤ ‖Ed X (scale a)‖ + ‖Ed X 0‖ :=
            norm_sub_le _ _
        _ ≤ B * exp (-((κ + 1) * d X)) + B * exp (-((κ + 1) * d X)) :=
            add_le_add (hEd X hX𝒳 _ (h𝔛G ha)) (hEd X hX𝒳 0 hG0)
        _ ≤ 2 * B * exp (-(κ * d X)) := by linarith
    calc ‖𝔓 X (scale a) + externalDeterminant Ed X (scale a)‖
        ≤ ‖𝔓 X (scale a)‖ + ‖externalDeterminant Ed X (scale a)‖ := norm_add_le _ _
      _ ≤ 2 * B * exp (-(κ * d X)) + 2 * B * exp (-(κ * d X)) :=
          add_le_add (h𝔓 X hX𝒳 hXY) hE
      _ = 4 * B * exp (-(κ * d X)) := by ring
  have h := DeterminantFlow.norm_sum_le_half (𝒳.filter fun X ↦ cls X = Y)
    (fun X ↦ 𝔓 X (scale a) + externalDeterminant Ed X (scale a)) d dY κ Λ c (4 * B)
    (by linarith) hf hrb hκΛ hc hY1
  calc ‖externalStep 𝒳 cls scale 𝔓 Ed Y a‖ ≤ 4 * B / 2 * exp (-(κ * dY)) := h
    _ = 2 * B * exp (-(κ * dY)) := by ring

end Step

section FamilyBound

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **Reduction of eq:interacting-P-bound to eq:interacting-determinant-input** (QED3.tex
31a47c5 l.17953–17985): if at every level `‖E_j^d(X, A)‖ ≤ B e^{-(κ+1) d_j(X)}` on `G_j ∋ 0`
(the input, `B = C_d M³`; at the chamber steps it is owed), `𝔛_j ⊆ G_j`, the scalings map
`𝔛_{j+1}` into `𝔛_j`, the fibre sums of `e^{-κ d_j}` over polymers `Y` with `d_{j+1}(Y) ≥ 1` are
at most `c e^{-Λ d_{j+1}(Y)}` and consist of polymers with `d_j ≥ 1`, `κ ≤ Λ` and
`c e^{-(Λ - κ)} ≤ 1/2`, then `‖𝔓_j(X, C)‖ ≤ 2B e^{-κ d_j(X)}` for every `C ∈ 𝔛_j` and every `X`
with `d_j(X) ≥ 1`. NOT the source statement (the input is a hypothesis; at the torus the reblocking
hypotheses are discharged by `norm_externalStep_torus_le`). -/
theorem norm_accumulatedDeterminant_le (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (d : ∀ j, Finset (C j) → ℝ) (G 𝔛 : ∀ j, Set (A j))
    {κ Λ c B : ℝ} (hB : 0 ≤ B) (hκΛ : κ ≤ Λ) (hc : c * exp (-(Λ - κ)) ≤ 1 / 2)
    (hG0 : ∀ j, (0 : A j) ∈ G j) (h𝔛G : ∀ j, 𝔛 j ⊆ G j)
    (hscale : ∀ j, ∀ a ∈ 𝔛 (j + 1), scale j a ∈ 𝔛 j) (hd : ∀ j, ∀ X ∈ 𝒳 j, 0 ≤ d j X)
    (hEd : ∀ j, ∀ X ∈ 𝒳 j, ∀ a ∈ G j, ‖Ed j X a‖ ≤ B * exp (-((κ + 1) * d j X)))
    (hrb : ∀ j (Y : Finset (C (j + 1))), 1 ≤ d (j + 1) Y →
      ∑ X ∈ 𝒳 j with cls j X = Y, exp (-(κ * d j X)) ≤ c * exp (-(Λ * d (j + 1) Y)))
    (hfib : ∀ j (Y : Finset (C (j + 1))), 1 ≤ d (j + 1) Y → ∀ X ∈ 𝒳 j, cls j X = Y →
      1 ≤ d j X)
    (j : ℕ) (X : Finset (C j)) (a : A j) (ha : a ∈ 𝔛 j) (hX : 1 ≤ d j X) :
    ‖accumulatedDeterminant 𝒳 cls scale Ed j X a‖ ≤ 2 * B * exp (-(κ * d j X)) := by
  induction j with
  | zero =>
    rw [accumulatedDeterminant_zero, norm_zero]
    exact mul_nonneg (by linarith) (exp_pos _).le
  | succ j ih =>
    rw [accumulatedDeterminant_succ]
    exact norm_externalStep_le (𝒳 j) (cls j) (scale j) _ (Ed j) (d j) hB hκΛ hc hX (hG0 j)
      (h𝔛G j) (hd j) (hEd j) (hrb j X hX) (hscale j a ha)
      (fun X' hX' hX'Y ↦ ih X' _ (hscale j a ha) (hfib j X hX X' hX' hX'Y))

end FamilyBound

section Telescope

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]
  (𝒳 : ∀ j, Finset (Finset (C j))) (cls : ∀ j, Finset (C j) → Finset (C (j + 1)))
  (scale : ∀ j, A (j + 1) → A j) (Ed : ∀ j, Finset (C j) → A j → ℂ)

/-- **eq:interacting-P-telescope at the accumulated family** (QED3.tex 31a47c5 l.17998–18000,
proof l.18021–18023: "Summing eq:interacting-P-recursion over `Y` proves the second: each fine
polymer has exactly one reblocked image"): if the class of every polymer of level `j` is a polymer
of level `j + 1` and the connections obey `a_j = (a_{j+1})_L` below `k`, then
`∑_{X ∈ 𝒳_k} 𝔓_k(X, a_k) = ∑_{j < k} ∑_{X ∈ 𝒳_j} E_j^det(X, a_j)`. -/
theorem sum_accumulatedDeterminant (h𝒳 : ∀ j, ∀ X ∈ 𝒳 j, cls j X ∈ 𝒳 (j + 1))
    (a : ∀ j, A j) (k : ℕ) (ha : ∀ j < k, scale j (a (j + 1)) = a j) :
    ∑ X ∈ 𝒳 k, accumulatedDeterminant 𝒳 cls scale Ed k X (a k) =
      ∑ j ∈ range k, ∑ X ∈ 𝒳 j, externalDeterminant (Ed j) X (a j) := by
  induction k with
  | zero => simp only [accumulatedDeterminant_zero, sum_const_zero, range_zero, sum_empty]
  | succ k ih =>
    rw [accumulatedDeterminant_succ,
      sum_externalStep (𝒳 k) (cls k) (scale k) _ (Ed k) (h𝒳 k) (a (k + 1)),
      ha k (Nat.lt_succ_self k), sum_add_distrib,
      ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)), sum_range_succ]

/-- **Reduction of eq:interacting-determinant-telescope at the accumulated family** (QED3.tex
31a47c5 l.17991–18027): let `x_j`, `x⁰_j` be the level-`j` determinants at the connection `a_j`
and at zero (`det D_j(a^{[j]})`, `det D_j(0)`), `z_j`, `z⁰_j` the block determinants
(`δZ_j(a^{[j]})`, `δZ_j(0)`), `b_j` the constants `b^{4 n_j}`. If below `k` the one-step
identities `x_{j+1} = b_{j+1} x_j / z_j`, `x⁰_{j+1} = b_{j+1} x⁰_j / z⁰_j` hold
(eq:rg-step-determinant-normalization, l.18010–18011) with nonzero `x⁰_j`, `z⁰_j`, `b_{j+1}`, and
the normalized quotients are `z_j / z⁰_j = exp ∑_{X ∈ 𝒳_j} E_j^det(X, a_j)`
(eq:local-determinant-quotient), then
`x_0 / x⁰_0 = exp (∑_{X ∈ 𝒳_k} 𝔓_k(X, a_k)) · x_k / x⁰_k`. NOT the source statement: the one-step
identities and the quotients are hypotheses (at `j ≥ 1` the carrier has them at the step's
operators: `det_coarseOperatorC_succ_eq_div`, R/ChamberStepDeterminant, and route step B4,
`exists_chargeCeiling_det_div_det_eq_exp_sum_determinantShift`; at `j = 0` the level-zero
quotient is owed, lane C9-B; the instance on the reference torus's level family is owed). -/
theorem div_eq_exp_sum_accumulatedDeterminant_mul (h𝒳 : ∀ j, ∀ X ∈ 𝒳 j, cls j X ∈ 𝒳 (j + 1))
    (a : ∀ j, A j) (k : ℕ) (ha : ∀ j < k, scale j (a (j + 1)) = a j) (x x₀ z z₀ b : ℕ → ℂ)
    (hx₀ : ∀ j ≤ k, x₀ j ≠ 0) (hz₀ : ∀ j < k, z₀ j ≠ 0) (hb : ∀ j < k, b (j + 1) ≠ 0)
    (hx : ∀ j < k, x (j + 1) = b (j + 1) * x j / z j)
    (hx0 : ∀ j < k, x₀ (j + 1) = b (j + 1) * x₀ j / z₀ j)
    (hz : ∀ j < k, z j / z₀ j =
      Complex.exp (∑ X ∈ 𝒳 j, externalDeterminant (Ed j) X (a j))) :
    x 0 / x₀ 0 =
      Complex.exp (∑ X ∈ 𝒳 k, accumulatedDeterminant 𝒳 cls scale Ed k X (a k)) *
        (x k / x₀ k) := by
  rw [sum_accumulatedDeterminant 𝒳 cls scale Ed h𝒳 a k ha]
  induction k with
  | zero => simp
  | succ k ih =>
    have hk : k < k + 1 := Nat.lt_succ_self k
    rw [ih (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hx₀ j (Nat.le_succ_of_le hj))
      (fun j hj ↦ hz₀ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hb j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hx j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hx0 j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hz j (Nat.lt_succ_of_lt hj)), sum_range_succ, Complex.exp_add,
      hx k hk, hx0 k hk, ← hz k hk]
    have hz' : z k ≠ 0 := by
      intro h0
      have h := hz k hk
      rw [h0, zero_div] at h
      exact Complex.exp_ne_zero _ h.symm
    field_simp [hx₀ k (Nat.le_succ k), hz₀ k hk, hb k hk, hz']

end Telescope

section Torus

open Polymer SimpleGraph EuclideanSpace

variable {A A' : Type*} [NormedAddCommGroup A] {L N' : ℕ} [NeZero L] [NeZero N']

/-- **`κ₀ ≤ κ` from the rate condition** `L(κ - κ₀ - 1) ≥ κ` (QED3.tex 31a47c5 l.17977) at
`L ≥ 1`: otherwise `L(κ - κ₀ - 1) ≤ κ - κ₀ - 1 < κ`. -/
theorem decay₀_le_of_le_mul {κ : ℝ} (hκ : κ ≤ L * (κ - decay₀ - 1)) : decay₀ ≤ κ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have h0 : 0 < decay₀ := by
    rw [decay₀]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  by_contra h
  have h' : κ < decay₀ := not_le.1 h
  have h1 : 0 ≤ ((L : ℝ) - 1) * (decay₀ + 1 - κ) := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- **The step of the accumulated bound on the torus** (QED3.tex 31a47c5 l.17971–17981): for
wall-connected polymers of `(ℤ/L N')³`, classes `X ↦ X̄^L/L = X.image (torusCoarse L N')`, the
printed rate conditions `L(κ - κ₀ - 1) ≥ κ`, `c_rb L³ e^{-[L(κ - κ₀ - 1) - κ]} ≤ 1/2` with
`c_rb = c_X K₀` (`sizeConst * count₀`, [RN1, eq:polymer-reblock-sum]), the determinant input
`‖E^d(X, A)‖ ≤ B e^{-(κ+1) d_M(X)}` on `G ∋ 0`, `𝔛 ⊆ G`, `C_L ∈ 𝔛` and the incoming bound
`‖𝔓(X, C_L)‖ ≤ 2B e^{-κ d_M(X)}` for `d_M(X) ≥ 1`: `‖𝔓⁺(Y, C)‖ ≤ 2B e^{-κ d_M(Y)}` for
`d_M(Y) ≥ 1`. The reblocking estimate is `Polymer.sum_exp_neg_mul_size_coarse_le`; the fibres
have `d_M(X) ≥ L d_M(Y) ≥ 1` (`Polymer.mul_size_coarse_le`). -/
theorem norm_externalStep_torus_le {𝒳 : Finset (Finset (Fin 3 → ZMod (L * N')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * N'))).induce
      (X : Set (Fin 3 → ZMod (L * N')))).Connected)
    (scale : A' → A) (𝔓 Ed : Finset (Fin 3 → ZMod (L * N')) → A → ℂ) {G 𝔛 : Set A}
    {κ B : ℝ} (hB : 0 ≤ B) (hκ : κ ≤ L * (κ - decay₀ - 1))
    (hrate : sizeConst * count₀ * L ^ 3 * exp (-(L * (κ - decay₀ - 1) - κ)) ≤ 1 / 2)
    (hG0 : 0 ∈ G) (h𝔛G : 𝔛 ⊆ G)
    (hEd : ∀ X ∈ 𝒳, ∀ a ∈ G, ‖Ed X a‖ ≤ B * exp (-((κ + 1) * size (L * N') X)))
    {Y : Finset (Fin 3 → ZMod N')} (hY : 1 ≤ size N' Y) {a : A'} (ha : scale a ∈ 𝔛)
    (h𝔓 : ∀ X, 1 ≤ size (L * N') X →
      ‖𝔓 X (scale a)‖ ≤ 2 * B * exp (-(κ * size (L * N') X))) :
    ‖externalStep 𝒳 (fun X ↦ X.image (torusCoarse L N')) scale 𝔓 Ed Y a‖ ≤
      2 * B * exp (-(κ * size N' Y)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hκ₀ := decay₀_le_of_le_mul hκ
  have hfib : ∀ X ∈ 𝒳, X.image (torusCoarse L N') = Y → 1 ≤ size (L * N') X := by
    intro X hX hXY
    have h := mul_size_coarse_le (h𝒳 X hX)
    rw [hXY] at h
    nlinarith [mul_nonneg (sub_nonneg.2 hL1) (sub_nonneg.2 hY)]
  have hrb := sum_exp_neg_mul_size_coarse_le Y
    (𝒳.filter fun X ↦ X.image (torusCoarse L N') = Y)
    (fun X hX ↦ ⟨(mem_filter.1 hX).2, h𝒳 X (mem_filter.1 hX).1⟩) hκ₀
  simp only [neg_mul] at hrb
  exact norm_externalStep_le 𝒳 (fun X ↦ X.image (torusCoarse L N')) scale 𝔓 Ed (size (L * N'))
    (Λ := L * (κ - decay₀ - 1)) (c := sizeConst * count₀ * L ^ 3) (dY := size N' Y) hB hκ
    hrate hY hG0 h𝔛G (fun X _ ↦ size_nonneg X) hEd hrb ha
    (fun X hX hXY ↦ h𝔓 X (hfib X hX hXY))

end Torus

end AbelianGauge.Extraction

namespace AbelianGauge

open Extraction Polymer SimpleGraph EuclideanSpace LatticeGauge

/-- **Reduction of the step of eq:interacting-P-bound at the chamber step map to
eq:interacting-determinant-input** (QED3.tex 31a47c5 l.17953–17981): at level `k`, for
wall-connected polymers `𝒳` of `(ℤ/L K')³`, the printed rate conditions, sets `G ∋ 0`, `𝔛 ⊆ G`
of level-`k` connections, an incoming family `𝔓` with `‖𝔓(X, ·)‖ ≤ 2 C_d M³ e^{-κ d_M(X)}` on `𝔛`
for `d_M(X) ≥ 1`, and the determinant input `‖E^d_k(X, A)‖ ≤ C_d M³ e^{-(κ+1) d_M(X)}` on `G` for
`E^d_k = chamberDeterminantTerm` (AUDIT-2 M3; at the chamber term, real characters:
`exists_chargeCeiling_norm_chamberDeterminantTerm_le`): the external scalar map of the
step obeys `‖𝔓_{k+1}(Y, C)‖ ≤ 2 C_d M³ e^{-κ d_M(Y)}` for `d_M(Y) ≥ 1` whenever `C_L ∈ 𝔛`. NOT the
source statement (the input is a hypothesis). -/
theorem norm_chamberExternalStep_le (ρ : ℝ) {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']
    (k : ℕ) (m q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (𝔓 : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ℂ)
    {G 𝔛 : Set (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)}
    {Cd κ : ℝ} (hCd : 0 ≤ Cd) (hκ : κ ≤ L * (κ - decay₀ - 1))
    (hrate : sizeConst * count₀ * L ^ 3 * Real.exp (-(L * (κ - decay₀ - 1) - κ)) ≤ 1 / 2)
    (hG0 : 0 ∈ G) (h𝔛G : 𝔛 ⊆ G)
    (hEd : ∀ X ∈ 𝒳, ∀ a ∈ G, ‖chamberDeterminantTerm ρ L M K' k m q αχ X a‖ ≤
      Cd * M ^ 3 * Real.exp (-((κ + 1) * size (L * K') X)))
    (h𝔓 : ∀ X, 1 ≤ size (L * K') X → ∀ a ∈ 𝔛,
      ‖𝔓 X a‖ ≤ 2 * (Cd * M ^ 3) * Real.exp (-(κ * size (L * K') X)))
    {Y : Finset (Fin 3 → ZMod K')} (hY : 1 ≤ size K' Y)
    {c : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ}
    (hc : (connectionScale L (L ^ k) (M * K') (c, 0)).1 ∈ 𝔛) :
    ‖chamberExternalStep ρ L M K' k m q αχ 𝒳 𝔓 Y c‖ ≤
      2 * (Cd * M ^ 3) * Real.exp (-(κ * size K' Y)) :=
  norm_externalStep_torus_le h𝒳
    (fun (c' : LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * K'))) (Fin 3) → ℂ) ↦
      (connectionScale L (L ^ k) (M * K') (c', 0)).1)
    𝔓 (chamberDeterminantTerm ρ L M K' k m q αχ) (mul_nonneg hCd (by positivity)) hκ hrate hG0
    h𝔛G hEd hY (a := c) hc (fun X hX ↦ h𝔓 X hX _ hc)

/-- **The rate conditions of the accumulated bound are satisfiable** (QED3.tex 31a47c5
l.17977–17978): at `L = 2` and `κ = 4κ₀ + 10`, `L(κ - κ₀ - 1) ≥ κ` and
`c_rb L³ e^{-[L(κ - κ₀ - 1) - κ]} ≤ 1/2` with `c_rb = c_X K₀`
(`12 e^{-κ₀ - 8} ≤ 12/25`). -/
theorem exists_reblockRate : ∃ (L : ℕ) (κ : ℝ), 1 < L ∧ κ ≤ L * (κ - decay₀ - 1) ∧
    sizeConst * count₀ * (L : ℝ) ^ 3 * Real.exp (-(L * (κ - decay₀ - 1) - κ)) ≤ 1 / 2 := by
  have h0 : 0 < decay₀ := by
    rw [decay₀]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  refine ⟨2, 4 * decay₀ + 10, by norm_num, ?_, ?_⟩
  · push_cast
    linarith
  · have he : Real.exp decay₀ *
        Real.exp (-((2 : ℕ) * (4 * decay₀ + 10 - decay₀ - 1) - (4 * decay₀ + 10))) =
        Real.exp (-decay₀) * Real.exp (-8) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    have h2 : Real.exp (-decay₀) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h4 : (5 : ℝ) ≤ Real.exp 4 := by
      have := Real.add_one_le_exp (4 : ℝ)
      linarith
    have h8 : Real.exp (-8) * (Real.exp 4 * Real.exp 4) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      norm_num
    have hp := Real.exp_pos (-8)
    have h25 : (25 : ℝ) ≤ Real.exp 4 * Real.exp 4 := by nlinarith
    have hm : Real.exp (-8) ≤ 1 / 25 := by nlinarith
    have h : Real.exp decay₀ *
        Real.exp (-((2 : ℕ) * (4 * decay₀ + 10 - decay₀ - 1) - (4 * decay₀ + 10))) ≤ 1 / 25 := by
      rw [he]
      calc Real.exp (-decay₀) * Real.exp (-8) ≤ 1 * (1 / 25) :=
            mul_le_mul h2 hm hp.le (by norm_num)
        _ = 1 / 25 := one_mul _
    rw [sizeConst, count₀]
    have hE := Real.exp_pos decay₀
    have hF := Real.exp_pos (-((2 : ℕ) * (4 * decay₀ + 10 - decay₀ - 1) - (4 * decay₀ + 10)))
    push_cast at h hF ⊢
    nlinarith

/-- **The rate conditions of the accumulated bound hold at every `L ≥ 2`** (QED3.tex 31a47c5
l.17977–17978; review RV115 finding 9): with `κ = 3κ₀ + 3L + 2`, `L(κ - κ₀ - 1) ≥ κ` and
`c_rb L³ e^{-[L(κ - κ₀ - 1) - κ]} ≤ 1/2` (`c_rb = c_X K₀ = (3/2) e^{κ₀}`; the exponent is at least
`κ₀ + 3L` and `L³ ≤ e^{3L - 3}`, so the left side is at most `(3/2) e^{-3}`); the same rate
satisfies `κ₀ + 2 ≤ κ`, the tail condition of the reference frame at its head rate. -/
theorem exists_reblockRate_of_two_le {L : ℕ} (hL : 2 ≤ L) : ∃ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) ∧
    sizeConst * count₀ * (L : ℝ) ^ 3 * Real.exp (-(L * (κ - decay₀ - 1) - κ)) ≤ 1 / 2 ∧
      decay₀ + 2 ≤ κ := by
  have h0 : 0 ≤ decay₀ := by
    rw [decay₀]
    exact mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) ≤ L := by positivity
  have hp : 0 ≤ ((L : ℝ) - 2) * (2 * decay₀ + 3 * L + 1) :=
    mul_nonneg (sub_nonneg.2 hL2) (by positivity)
  refine ⟨3 * decay₀ + 3 * L + 2, by nlinarith, ?_, by linarith⟩
  have hX : -((L : ℝ) * (3 * decay₀ + 3 * L + 2 - decay₀ - 1) - (3 * decay₀ + 3 * L + 2)) ≤
      -(decay₀ + 3 * L) := by nlinarith
  have hLe : (L : ℝ) ≤ Real.exp (L - 1) := by linarith [Real.add_one_le_exp ((L : ℝ) - 1)]
  have hL3 : (L : ℝ) ^ 3 ≤ Real.exp (3 * L - 3) := by
    calc (L : ℝ) ^ 3 ≤ Real.exp (L - 1) ^ 3 := pow_le_pow_left₀ hL0 hLe 3
      _ = Real.exp (3 * L - 3) := by
        rw [← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
  have h4 : (4 : ℝ) ≤ Real.exp 3 := by linarith [Real.add_one_le_exp (3 : ℝ)]
  have hm : Real.exp (-3) * Real.exp 3 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have he3 : Real.exp (-3) ≤ 1 / 4 := by nlinarith [Real.exp_pos (-3)]
  rw [sizeConst, count₀]
  calc 54 * (Real.exp decay₀ / 36) * (L : ℝ) ^ 3 *
        Real.exp (-((L : ℝ) * (3 * decay₀ + 3 * L + 2 - decay₀ - 1) - (3 * decay₀ + 3 * L + 2)))
      ≤ 54 * (Real.exp decay₀ / 36) * Real.exp (3 * L - 3) * Real.exp (-(decay₀ + 3 * L)) := by
        gcongr
    _ = 54 / 36 * Real.exp (decay₀ + (3 * L - 3) + -(decay₀ + 3 * L)) := by
        rw [Real.exp_add, Real.exp_add]
        ring
    _ = 54 / 36 * Real.exp (-3) := by
        congr 2
        ring
    _ ≤ 1 / 2 := by linarith

/-- **The rate conditions at an admissible `L`** (review RV115 finding 9): at `L = 13` (odd and
at least `13`, as the print's blocking factor) with `κ = 3κ₀ + 41`. -/
theorem exists_reblockRate_admissible : ∃ (L : ℕ) (κ : ℝ), Odd L ∧ 13 ≤ L ∧
    κ ≤ L * (κ - decay₀ - 1) ∧
    sizeConst * count₀ * (L : ℝ) ^ 3 * Real.exp (-(L * (κ - decay₀ - 1) - κ)) ≤ 1 / 2 := by
  obtain ⟨κ, h1, h2, -⟩ := exists_reblockRate_of_two_le (L := 13) (by norm_num)
  exact ⟨13, κ, ⟨6, by norm_num⟩, le_rfl, h1, h2⟩

end AbelianGauge
