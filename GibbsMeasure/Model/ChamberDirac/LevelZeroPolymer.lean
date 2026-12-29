/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedLevelZero
public import GibbsMeasure.Model.ChamberDirac.DeterminantGauge
public import GibbsMeasure.Model.ChamberDirac.LocalDeterminantPolymer
public import GibbsMeasure.Mathlib.Analysis.Matrix.Parametrix.RowPerturbation
public import GibbsMeasure.Model.LatticeGauge.LocalGreen

/-!
# The level-zero polymer propagators at nonzero connection

FBM1 §4.1 and §6 at the first level `k = 0`: the polymer propagators `S_{0,y}(Z, A)` of the
level-zero operator `F_y(A) = D_A + b_L Π_L + i y γ₅` at a nonzero connection, with FBM1's
kernel bound `C (1 + |y|)⁻¹ r^{-#Z}`, and the level-zero local determinant terms built from them.

## Main results

* `levelZeroDiracAt`: the level-zero operator at a complex link field `z` (`chamberDiracC`; at a
  `U(1)` link field `levelZeroDiracAt_coe`; `levelZeroDirac` is its zero-field case,
  `levelZeroDiracAt_one`), and its gauge covariance `levelZeroDiracAt_mul_gaugeLinkField` (complex
  block phases `φ : → ℂˣ`, `U(1)` gauge).
* `coe_weightedRowNorm_levelZeroDiracAt_sub_le`: link fields with `z`, `z⁻¹` within `δ` of `1` and
  block phase ratios `φ(v)⁻¹ φ(v')` within `2δ` of `1` change the operator by at most
  `e^α δ |s| c_w + b_L K 2δ` in the weighted row norm.
* `exists_weightedRowNorm_levelZeroDirac_inv_le`: FBM1 (level-zero-kernel) in the weighted row norm
  of rate `a_z/2`: `‖F_y(0)⁻¹‖_w ≤ G₀ (1 + |y|)⁻¹`, uniformly in the torus and `γ₅`
  (`exists_norm_levelZeroDirac_inv_apply_le`, `LatticeGauge.sum_exp_neg_mul_torusDist_le`).
* `levelZeroReference`, `levelZeroLocalOperator`, `levelZeroPiece`, `levelZeroDefect`,
  `levelZeroPolymerKernel`: FBM1 §3.3 at `k = 0`, on the auxiliary torus `(ℤ/chartSide ℓ s)^(n+1)`
  of the corner `k` (`Model/ChamberDirac/BlockedLocalInverse`): the references `R_k = F_y(A^W)`,
  the level-zero operators of that torus at the data pulled back by the fold
  `chartSite ∘ chartFold` (functions of the data alone), the local operators
  `R_k + 1_{rows h_k} (F_y(A)^♯ - R_k)` (`Matrix.localOfRef`), the pieces `h_k S_k h_k` with
  `S_k = res F_k⁻¹ ext` (`Matrix.chartInverse`), the defects and the polymer propagators
  `S_{0,y}(Z, A)` of the walk expansion.
* `levelZeroReference_eq_of_chart`, `levelZeroLocalOperator_eq_of_chart`,
  `levelZeroPiece_apply_eq_of_chart`, `levelZeroDefect_apply_eq_of_chart`: no level-zero local
  operator, piece or defect depends on the volume: two tori with corners of one residue mod `ℓ`
  and data agreeing along the charts give the same entries (the level-zero input of CV1
  Proposition 5.2).
* `levelZeroReference_row_eq`, `levelZeroReference_gaugeLinkField`,
  `weightedRowNorm_rowRestrict_cornerChart_levelZero_sub_le`,
  `weightedRowNorm_levelZeroReference_sub_le`: for aligned blocks, the rows of the reference at
  the interior of the chamber are those of `F_y(A)` along the chart; the reference of a pure gauge
  `g` is `F_y(0)` of the auxiliary torus conjugated by the folded gauge; the transported
  `F_y(A)^♯ - R_k(g)` is bounded by `F_y(A) - diag(g)* F_y(0) diag(g)` on the rows of the cutoff;
  and data within `δ` of `g` on the enlarged cube give a reference within `C_V δ` of `R_k(g)`.
* `exists_levelZeroPolymerKernel_spec`: for aligned blocks of side `ℓ` (`IsTorusBlocks`), complex
  data within `δ` of a pure gauge `g_k` on the enlarged cube of every corner (the link field and its
  inverse within `δ`, the block phase ratios within `2δ`; `C_V δ G₀ ≤ 1/2`), external bond phases
  and block phase ratios at most `c`, and cubes of side `s` with `2^(n+3) r^{K_c} C_C G₀ ≤ s`:
  `F_y(A)` is invertible, the walk series converge absolutely,
  `N(S_{0,y}(Z)) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ r^{-#Z}`, and
  `∑_Z S_{0,y}(Z) = F_y(A)⁻¹`, for every `y`; the local operators are invertible with piece and
  defect majorants at most `2^(n+2) G₀ (1 + |y|)⁻¹` and `1/2`
  (`Matrix.parametrix_of_localOfRef_chart`, the local operators within `C_V δ` of the references
  of the pure gauges `g_k`). The rows
  of `F_y(A)` under the cutoff `h_k` agree with those of the operator of the localized data
  (`chamberDiracC_row_congr`, `blockMeanUnits_row_congr`), which is the gauge transform of a
  level-zero operator within `C_V δ` of the zero field (`levelZeroDiracAt_mul_gaugeLinkField`,
  `coe_weightedRowNorm_levelZeroDiracAt_sub_le`); the commutators `⁅h_k, F_y(A)⁆` do not see
  `i y γ₅` and are at most `C_C / s`.
* `measurable_levelZeroPiece`, `measurable_levelZeroDefect`,
  `mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero`: measurability in `y` and row
  locality.
* `differentiableOn_levelZeroDiracAt_apply`, `differentiableOn_levelZeroPolymerKernel_apply`:
  along a holomorphic curve of nowhere vanishing link fields and unit block phases with invertible
  local operators and uniform majorants, the entries of `F_y` and of every `S_{0,y}(Z)` are
  holomorphic.
* `exists_levelZero_localDeterminantZero`: FBM1 Proposition 6.1 at `k = 0` and nonzero
  complex connection: `exp (∑_Z Ẽ₀(Z)) = det F₀` on four-component spinors with `det γ₅ = 1`, and
  `|Ẽ₀(Z)| ≤ (R + g) #rows(Z) 2^(n+3) r^{K_c} G₀ r^{-#Z} log 2` for entry bounds `R` of
  `F₀ = D_z + b_L Π_L` and `g` of `γ₅` (`exp_sum_localDeterminantZero_eq_det`,
  `norm_localDeterminantZero_le`); along a holomorphic curve of such data every `Ẽ₀(Z, ·)` is
  holomorphic (`differentiableOn_localDeterminantZero`).

The link field and the block phases are abstract complex data (`z : → ℂ`, `φ_L : → ℂˣ`); `U(1)`
data satisfy the hypotheses at `c = 1` (`norm_sub_le_of_coe_levelZeroData`). FBM1's data
`z = e^{iqA}`, `φ_L` at `A ∈ G̃_0` are not instantiated here (the level-zero entry of FBM1
Propositions 6.1–6.2 owes them).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1 (level-zero-kernel), §3.3, §4.1,
  §6.
* CV1: *Cover agreement and common tuning*, Proposition 5.2 (eq:rgcov-local-polymer-kernel).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Complex phase ratios relative to `U(1)` phases -/

/-- A unimodular factor keeps distances: `‖a b⁻¹ - 1‖ = ‖a - b‖` for `b ∈ U(1)`. -/
theorem norm_mul_inv_coe_sub_one (a : ℂ) (b : Circle) : ‖a * (b : ℂ)⁻¹ - 1‖ = ‖a - b‖ := by
  rw [← mul_inv_cancel₀ (Circle.coe_ne_zero b), ← sub_mul, norm_mul, norm_inv, Circle.norm_coe,
    inv_one, mul_one]

/-- `‖(a b⁻¹)⁻¹ - 1‖ = ‖a⁻¹ - b⁻¹‖` for `b ∈ U(1)`. -/
theorem norm_inv_mul_inv_coe_sub_one (a : ℂ) (b : Circle) :
    ‖(a * (b : ℂ)⁻¹)⁻¹ - 1‖ = ‖a⁻¹ - (b : ℂ)⁻¹‖ := by
  rw [mul_inv, inv_inv, ← inv_mul_cancel₀ (Circle.coe_ne_zero b), ← sub_mul, norm_mul,
    Circle.norm_coe, mul_one]

/-- **Phase ratios relative to `U(1)` phases**: for `ψ = φ g⁻¹` and `ψ' = φ' g'⁻¹` with
`g, g' ∈ U(1)`, `‖ψ⁻¹ ψ' - 1‖ = ‖φ⁻¹ φ' - ḡ g'‖`. -/
theorem norm_inv_mul_sub_one_of_mul_toUnits_inv (φ φ' : ℂˣ) (g g' : Circle) :
    ‖(((φ * (Circle.toUnits g)⁻¹)⁻¹ : ℂˣ) : ℂ) * (φ' * (Circle.toUnits g')⁻¹ : ℂˣ) - 1‖ =
      ‖(((φ⁻¹ : ℂˣ)) : ℂ) * φ' - starRingEnd ℂ g * g'‖ := by
  have hg := Circle.coe_ne_zero g
  have hg' := Circle.coe_ne_zero g'
  have h1 : (g : ℂ) * (g : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hg
  have h2 : (g' : ℂ) * (g' : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hg'
  have e : (((φ * (Circle.toUnits g)⁻¹)⁻¹ : ℂˣ) : ℂ) * (φ' * (Circle.toUnits g')⁻¹ : ℂˣ) - 1 =
      ((g : ℂ) * (g' : ℂ)⁻¹) * ((((φ⁻¹ : ℂˣ)) : ℂ) * φ' - starRingEnd ℂ g * g') := by
    rw [← Circle.coe_inv_eq_conj, Circle.coe_inv]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, coe_toUnits]
    linear_combination ((g' : ℂ) * (g' : ℂ)⁻¹) * h1 + h2
  rw [e, norm_mul, norm_mul, norm_inv, Circle.norm_coe, Circle.norm_coe, inv_one, mul_one,
    one_mul]

/-! ### The level-zero operator at a connection -/

section Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The level-zero operator at a connection** (FBM1 (blocked-zero-operator), `k = 0`):
`F_y(A) = D_A + b_L Π_L + i y γ₅`, `D_A` the chamber Dirac matrix of the complex link field
`z = e^{iqA}` (`chamberDiracC`; at a `U(1)` link field `levelZeroDiracAt_coe`). -/
def levelZeroDiracAt (z : CubicalCell X (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  chamberDiracC p γ w ρ M z + (bL : ℂ) • P + ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ)

omit [Fintype X] [Fintype s] in
/-- At a `U(1)` link field the level-zero operator has the chamber Dirac matrix `chamberDirac`
(`chamberDiracC_coe`). -/
theorem levelZeroDiracAt_coe (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    levelZeroDiracAt p γ w ρ M (fun b ↦ (u b : ℂ)) Γ P bL y =
      chamberDirac p γ w ρ M u + (bL : ℂ) • P + ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ) := by
  rw [levelZeroDiracAt, chamberDiracC_coe]

omit [Fintype s] in
/-- At the zero field the level-zero operator is `levelZeroDirac`. -/
theorem levelZeroDiracAt_one (Γ : Matrix s s ℂ)
    (P : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ)
    (bL y : ℝ) :
    levelZeroDiracAt p γ w ρ M (fun _ ↦ 1) Γ P bL y = levelZeroDirac p γ w ρ M Γ P bL y := by
  have h := levelZeroDiracAt_coe p γ w ρ M (fun _ ↦ 1) Γ P bL y
  simp only [Circle.coe_one] at h
  exact h

/-- **Gauge covariance of the level-zero operator**: the link field `z · dg` with block phases
`φ · g` gives the operator conjugated by the site-diagonal unitary `diag(g ∘ π)`
(`chamberDiracC_mul_gaugeLinkField`, `blockMeanUnits_mul_comp_fst`). -/
theorem levelZeroDiracAt_mul_gaugeLinkField {B : Type*} [DecidableEq B]
    (β : X × SignedPerm (Fin (n + 1)) → B) (z : CubicalCell X (Fin (n + 1)) 1 → ℂ)
    (g : X → Circle) (Γ : Matrix s s ℂ) (φ : X × SignedPerm (Fin (n + 1)) → ℂˣ) (bL y : ℝ) :
    levelZeroDiracAt p γ w ρ M (z * fun b ↦ (gaugeLinkField p g b : ℂ)) Γ
        (blockMeanUnits β fun v ↦ φ v * Circle.toUnits (g v.1)) bL y =
      (diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ))ᴴ *
        levelZeroDiracAt p γ w ρ M z Γ (blockMeanUnits β φ) bL y *
          diagonal fun a : (X × SignedPerm (Fin (n + 1))) × s ↦ (g a.1.1 : ℂ) := by
  rw [levelZeroDiracAt, levelZeroDiracAt, chamberDiracC_mul_gaugeLinkField,
    blockMeanUnits_mul_comp_fst]
  conv_lhs => rw [← conj_diagonal_one_kronecker g Γ]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype X] [Fintype s] in
/-- **The level-zero operator is holomorphic** along a holomorphic curve of nowhere vanishing
complex link fields and a holomorphic coarse mean (`differentiableOn_chamberDiracC_apply`). -/
theorem differentiableOn_levelZeroDiracAt_apply {U : Set ℂ}
    {z : ℂ → CubicalCell X (Fin (n + 1)) 1 → ℂ} (hz : ∀ l, DifferentiableOn ℂ (fun t ↦ z t l) U)
    (hz0 : ∀ t ∈ U, ∀ l, z t l ≠ 0) (Γ : Matrix s s ℂ)
    {P : ℂ → Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (hP : ∀ i j, DifferentiableOn ℂ (fun t ↦ P t i j) U) (bL y : ℝ)
    (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ (fun t ↦ levelZeroDiracAt p γ w ρ M (z t) Γ (P t) bL y a b) U := by
  simp only [levelZeroDiracAt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  exact ((differentiableOn_chamberDiracC_apply p γ w ρ M hz hz0 a b).add
    ((differentiableOn_const _).mul (hP a b))).add (differentiableOn_const _)

end Operator

section Torus

variable {n N : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

open scoped Matrix.Norms.L2Operator in
/-- **The level-zero operator near the zero field**: if the link field and its inverse are within
`δ` of `1`, the block phase ratios `φ(v)⁻¹ φ(v')` within `2δ` of `1` and the weight is at most `K`
on the `L`-blocks, the level-zero operator differs from its zero-field value by at most
`e^α δ |s| c_w + b_L K 2δ` in the weighted row norm (`coe_weightedRowNorm_chamberDiracC_sub_le`,
`coe_weightedRowNorm_blockMeanUnits_sub_le`). -/
theorem coe_weightedRowNorm_levelZeroDiracAt_sub_le
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) {α : ℝ} (hα : 0 ≤ α) {B : Type*} [DecidableEq B]
    (β : (Fin (n + 1) → ZMod N) → B) (Γ : Matrix s s ℂ) {bL : ℝ} (hbL : 0 ≤ bL) (y : ℝ)
    {z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hz : ∀ b, ‖z b - 1‖ ≤ δ ∧ ‖(z b)⁻¹ - 1‖ ≤ δ)
    (hφ : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(((φ v)⁻¹ : ℂˣ) : ℂ) * φ v' - 1‖ ≤ 2 * δ) {K : ℝ} (hK : 0 ≤ K)
    (hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ K) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
        (levelZeroDiracAt p γ w ρ M z Γ (blockMeanUnits (fun v ↦ β v.1) φ) bL y -
          levelZeroDirac p γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y) : ℝ) ≤
      Real.exp α * δ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        bL * (K * (2 * δ)) := by
  have heq : levelZeroDiracAt p γ w ρ M z Γ (blockMeanUnits (fun v ↦ β v.1) φ) bL y -
      levelZeroDirac p γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y =
      (chamberDiracC p γ w ρ M z - chamberDiracC p γ w ρ M (fun _ ↦ 1)) +
        (bL : ℂ) • (blockMeanUnits (s := s) (fun v ↦ β v.1) φ -
          blockMeanUnits (fun v ↦ β v.1) 1) := by
    rw [← levelZeroDiracAt_one, blockMean_one, levelZeroDiracAt, levelZeroDiracAt, smul_sub]
    abel
  rw [heq]
  refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
  push_cast
  refine add_le_add ?_ ?_
  · rcases isEmpty_or_nonempty s with hs | hs
    · exact coe_weightedRowNorm_le (by positivity) fun a ↦ isEmptyElim a.2
    have hz' : ∀ x, ‖bondPhaseC p z x (Fin.last (n + 1)) -
        bondPhaseC p (fun _ ↦ 1) x (Fin.last (n + 1))‖ ≤ δ :=
      fun x ↦ norm_bondPhaseC_sub_le p hδ (fun l ↦ by simpa using hz l) x _
    have hhop : ∀ (r : SignedPerm (Fin (n + 1))) (σ : s),
        ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖ ≤
          Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) := fun r σ ↦
      calc ∑ τ, ‖bondHopping γ w ρ r (Fin.last (n + 1)) σ τ‖
          ≤ ∑ _τ : s, (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) :=
            sum_le_sum fun τ _ ↦ (norm_apply_le_l2_opNorm _ _ _).trans
              (l2_opNorm_bondHopping_le hγ hγγ w ρ r _)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    refine (coe_weightedRowNorm_chamberDiracC_sub_le γ w ρ M hp hα hδ hz' hhop).trans
      (le_of_eq ?_)
    ring
  · rw [weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm, Complex.norm_real,
      Real.norm_of_nonneg hbL]
    refine mul_le_mul_of_nonneg_left ?_ hbL
    have hψ : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φ v)⁻¹ : ℂˣ) : ℂ) * φ v' -
          ((((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) v)⁻¹ : ℂˣ) : ℂ) *
            (1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) v'‖ ≤ 2 * δ :=
      fun v v' h ↦ by simpa only [Pi.one_apply, inv_one, Units.val_one, mul_one] using hφ v v' h
    exact coe_weightedRowNorm_blockMeanUnits_sub_le (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 φ (by positivity) hψ
      _ hK hωK

omit [Fintype s] in
/-- **The level-zero operator has sup range `ℓ`**: its nonzero entries join spinors over sites
within `ℓ` in every coordinate, `ℓ ≥ 1` the side of the blocks of `Π_L`. -/
theorem torusSupDist_le_of_levelZeroDiracAt_ne_zero
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
    (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) (Γ : Matrix s s ℂ)
    {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (hβ : ∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
      ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (bL y : ℝ)
    {a e : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : levelZeroDiracAt p γ w ρ M z Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y a e ≠ 0) :
    ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ := by
  have hself : ZMod.torusSupDist a.1.1 a.1.1 ≤ ℓ := by rw [ZMod.torusSupDist_self]; omega
  rw [levelZeroDiracAt, Matrix.add_apply, Matrix.add_apply] at h
  by_cases hD : chamberDiracC p γ w ρ M z a e = 0
  · rw [hD, zero_add] at h
    by_cases hP : blockMeanUnits (s := s) (fun v ↦ β v.1) φL a e = 0
    · rw [Matrix.smul_apply, hP, smul_zero, zero_add, Matrix.smul_apply, kronecker_apply,
        Matrix.one_apply] at h
      by_cases hae : a.1 = e.1
      · rw [← hae]
        exact hself
      · simp [hae] at h
    · rw [blockMeanUnits_apply] at hP
      have hb : β a.1.1 = β e.1.1 := by
        by_contra hne
        exact hP (ite_eq_right fun h' ↦ hne h'.1)
      exact ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp hβ hb ν).le
  · have h1 := torusDist_le_one_of_chamberDiracC_apply_ne_zero γ w ρ M hp hD
    have h2 : (ZMod.torusSupDist a.1.1 e.1.1 : ℝ) ≤ 1 := (torusSupDist_le_torusDist _ _).trans h1
    have h3 : ZMod.torusSupDist a.1.1 e.1.1 ≤ 1 := by exact_mod_cast h2
    omega

variable (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 (level-zero-kernel) in a weighted row norm**: with the weight of rate `a_z / 2`, the
zero-field level-zero inverse has `‖F_y(0)⁻¹‖_w ≤ G₀ (1 + |y|)⁻¹`, uniformly in the torus, the
mass `μ ≥ 0`, `y` and `γ₅`: the kernel bound `C₀₀ (1 + |y|)⁻¹ e^{-a_z d}` summed against
`e^{(a_z/2) d}` (`LatticeGauge.sum_exp_neg_mul_torusDist_le`). -/
theorem exists_weightedRowNorm_levelZeroDirac_inv_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ ℓ) →
      ∀ m : ℝ, 0 ≤ m → ∀ y : ℝ,
      IsUnit (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
          (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
            bL y) ∧
        (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1)) (Ring.inverse (levelZeroDirac p γ w ρ (m + ρ / 2 * ∑ i, w i)
              Γ (blockMean (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1)
                bL y)) : ℝ) ≤ G₀ * (1 + |y|)⁻¹ := by
  obtain ⟨C₀₀, hC₀₀, az, haz, h⟩ := exists_norm_levelZeroDirac_inv_apply_le γ w ρ hγ hγγ hρ hw0
    ℓ hbL
  set κ : ℝ := Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s *
    (2 / (1 - Real.exp (-(az / 2)))) ^ (n + 1) with hκdef
  have hκ0 : 0 ≤ κ := by
    have : Real.exp (-(az / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    have : 0 < 1 - Real.exp (-(az / 2)) := by linarith
    positivity
  refine ⟨C₀₀ * κ, mul_nonneg hC₀₀ hκ0, az / 2, by positivity, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp
    β hβ m hm y ↦ ?_⟩
  obtain ⟨hU, hK⟩ := h Γ hΓ hΓΓ hanti N p hp β hβ m hm y
  refine ⟨hU, ?_⟩
  have hy0 : 0 ≤ C₀₀ * (1 + |y|)⁻¹ := by positivity
  rw [← nonsing_inv_eq_ringInverse]
  have hb := weightedRowNorm_expWeight_le_of_norm_apply_le
    (d := fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) (a := az) (b := az / 2) (c := (C₀₀ * (1 + |y|)⁻¹).toNNReal)
    (κ := κ.toNNReal) (fun x x' ↦ by
      rw [Real.coe_toNNReal _ hy0]
      exact hK x x') fun x ↦ by
      rw [Real.coe_toNNReal _ hκ0, Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hsum := sum_exp_neg_mul_torusDist_le (ι := Fin (n + 1)) x.1.1
        (δ := az / 2) (by positivity)
      rw [Fintype.card_fin] at hsum
      calc ∑ z, ∑ π : SignedPerm (Fin (n + 1)), ∑ σ : s,
            Real.exp (-((az - az / 2) * torusDist x.1.1 (z, π).1))
          = Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s *
              ∑ z, Real.exp (-(az / 2 * torusDist x.1.1 z)) := by
            simp only [sum_const, card_univ, nsmul_eq_mul, Finset.mul_sum]
            refine sum_congr rfl fun z _ ↦ ?_
            ring_nf
        _ ≤ κ := by
            rw [hκdef]
            exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine (NNReal.coe_le_coe.2 hb).trans (le_of_eq ?_)
  push_cast
  rw [Real.coe_toNNReal _ hy0, Real.coe_toNNReal _ hκ0]
  ring

end Torus

/-! ### The level-zero walk expansion -/

section Walk

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (J sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The reference of the corner `k`** (FBM1 §3.3 at `k = 0`, `F_y(A^W)`): the level-zero
operator of the auxiliary torus of the corner, with its aligned blocks of side `ℓ`, at the link
field and the phases of `F_y(A)` pulled back by the fold `chartSite ∘ chartFold`
(`chartFoldLinkField`). Its rows at the interior of the chamber are those of `F_y(A)` along the
chart (`levelZeroReference_row_eq`); it reads the data only over the chamber. -/
def levelZeroReference (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  levelZeroDiracAt (ZMod.torusCast (chartSide ℓ J)) γ w ρ M
    (chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u) Γ
    (blockMeanUnits (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ)
      (fun v ↦ φL (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J v.1), v.2))) bL y

/-- **The level-zero local operator of the corner `k`**, on the auxiliary torus: the rows of
`F_y(A)` along the chart over the cutoff `h_k`, those of the reference elsewhere
(`Matrix.localOfRef`). -/
def levelZeroLocalOperator (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  localOfRef (chartRows s N ℓ J sc k)
    ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix *
      levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y *
        (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix)
    (levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k)

/-- **The level-zero local piece** `h_k S_k h_k`, `S_k = res F_k⁻¹ ext` (`Matrix.chartInverse`). -/
def levelZeroPiece (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  cutoffMatrix sc k * chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
    (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) * cutoffMatrix sc k

/-- **The level-zero defect** `⁅h_k, F_y(A)⁆ S_k h_k`. -/
def levelZeroDefect (y : ℝ) (k : Fin (n + 1) → ZMod K) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  ⁅cutoffMatrix (s := s) (N := N) sc k,
      levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y⁆ *
    chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) * cutoffMatrix sc k

/-- **FBM1's level-zero polymer propagator** `S_{0,y}(Z, A)`: the walks of the level-zero
parametrix whose support `X'_{ω₀} ∪ walkSupport X' ω` is `Z`. -/
def levelZeroPolymerKernel [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') (y : ℝ) :
    Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ :=
  polymerKernel (fun ω : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
      X' (ω.2 0) ∪ walkSupport X' ω.2) 1
    (levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y)
    (levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y) Z

end Walk

/-! ### The rows of the reference along the chart -/

section ChartRows

variable {n N K : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {ℓ J sc : ℕ} [NeZero ℓ]
  {k : Fin (n + 1) → ZMod K}

/-- **The rows at the interior of the chamber are rows of `F_y(A)` along the chart** (FBM1 §3.3
at `k = 0`, the step "the rows at an interior site use only its neighbours and its `L`-block;
these lie in `W_□`"): at a spinor over a site of the chamber whose neighbours lie in the chamber,
the row of the reference is the row of the level-zero operator of the torus restricted along the
chart. The chamber is a union of aligned blocks, where the fold is the identity. -/
theorem levelZeroReference_row_eq {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (M : ℝ) (Γ : Matrix s s ℂ)
    (bL : ℝ) (hE : 2 * (ℓ * (J + 1)) ≤ N)
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    {x : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s}
    (hint : ∀ ν, 1 ≤ (x.1.1 ν).val ∧ (x.1.1 ν).val + 1 < chartWidth ℓ J)
    (j : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k x j =
      (levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y *
        (cornerChart ℓ J sc k).symm.toMatrix : Matrix _ _ ℂ)
        (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x) j := by
  obtain ⟨⟨y₀, σ⟩, α⟩ := x
  dsimp only at hint
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  have hN : chartWidth ℓ J ≤ N := by
    have := chartWidth_add_eq ℓ J; omega
  have hxW : y₀ ∈ chartWindow N ℓ J :=
    (mem_chartWindow_iff hN y₀).2 fun ν ↦ by have := (hint ν).2; omega
  have hD : chamberDiracC (ZMod.torusCast (chartSide ℓ J)) γ w ρ M
      (chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u) ((y₀, σ), α) j =
      (chamberDiracC (ZMod.torusCast N) γ w ρ M u *
        (cornerChart ℓ J sc k).symm.toMatrix : Matrix _ _ ℂ)
        (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) ((y₀, σ), α)) j :=
    chamberDiracC_row_eq_mul_toMatrix_symm _ _ γ w ρ M _ _ hxW
      (fun t ↦ chamberNeighbor_chartSite_of_interior (k := k) hN hint σ t)
      (fun t ↦ bondPhaseC_chartFoldLinkField_of_interior (k := k) hN u hint σ t) j
  have hP := blockMeanUnits_cornerChart_row_eq (k := k) (sc := sc) hβ hℓ dvd_rfl (by omega) φL hxW
    σ α j
  have hK : ((1 : Matrix ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ)
        ((y₀, σ), α) j =
      (((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
          (cornerChart ℓ J sc k).symm.toMatrix : Matrix _ _ ℂ)
        (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) ((y₀, σ), α)) j := by
    rw [cornerChart, mul_toMatrix_symm_chartPEquiv_apply]
    obtain ⟨⟨y', σ'⟩, α'⟩ := j
    simp only [kroneckerMap_apply, chartIndex]
    split_ifs with hj
    · by_cases h : (y₀, σ) = (y', σ')
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        simp
      · rw [one_apply_ne h, one_apply_ne fun h' ↦ h (Prod.ext
          (injOn_chartSite (ZMod.torusCast_single N) hxW hj (Prod.mk.inj h').1)
            (Prod.mk.inj h').2)]
    · rw [one_apply_ne fun h ↦ hj (by rw [← (Prod.mk.inj h).1]; exact hxW), zero_mul]
  simp only [levelZeroReference, levelZeroDiracAt, Matrix.add_mul, Matrix.smul_mul,
    Matrix.add_apply, Matrix.smul_apply]
  rw [hD, hK]
  exact congrArg₂ _ (congrArg₂ _ rfl (congrArg _ hP)) rfl

omit [NeZero N] in
/-- **The reference of a pure gauge** is the zero-field level-zero operator of the auxiliary torus
conjugated by the folded gauge `g ∘ chartSite ∘ chartFold` (`levelZeroDiracAt_mul_gaugeLinkField`,
`chartFoldLinkField_gaugeLinkField`). -/
theorem levelZeroReference_gaugeLinkField (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ)
    (g : (Fin (n + 1) → ZMod N) → Circle) (y : ℝ) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ))
        (fun v ↦ Circle.toUnits (g v.1)) y k =
      (diagonal fun a : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
          (g (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J a.1.1)) : ℂ))ᴴ *
        levelZeroDirac (ZMod.torusCast (chartSide ℓ J)) γ w ρ M Γ
          (blockMean (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ) 1) bL y *
        diagonal fun a : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
          (g (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J a.1.1)) : ℂ) := by
  have h := levelZeroDiracAt_mul_gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) γ w ρ M
    (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
      fun ν ↦ (v.1 ν).val / ℓ) (fun _ ↦ 1)
    (fun z ↦ g (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J z))) Γ 1 bL y
  rw [levelZeroDiracAt_one, ← blockMean_one] at h
  rw [← h]
  simp only [levelZeroReference, ← coe_chartFoldLinkField, chartFoldLinkField_gaugeLinkField]
  congr 2
  · funext b
    simp
  · funext v
    simp

/-- **The perturbation transported to the rows of the cutoff** (FBM1 §4.1 at `k = 0`): on the
rows of the cutoff the reference at data `(u, φ_L)` has the rows of `D = F_y(u, φ_L)` along the
chart (`levelZeroReference_row_eq`), and short distances from those rows do not grow along it, so
for `F` of sup range `ℓ` the rows of the cutoff of `F^♯ - R_k` are bounded by those of
`F - D`. -/
theorem weightedRowNorm_rowRestrict_cornerChart_levelZero_sub_le {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (M : ℝ) (Γ : Matrix s s ℂ)
    (bL : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) (y : ℝ)
    (hNK : sc * K = N) (hE : 2 * (ℓ * (J + 1)) ≤ N)
    (hNR : 3 * sc + 4 * ℓ + 4 * (ℓ * (J + 1)) ≤ 4 * N)
    (hwin : 3 * sc + 3 ≤ 4 * (ℓ * J)) {α : ℝ} (hα : 0 ≤ α)
    (F : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ)
    (hsupp : ∀ a e, F a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ) (k : Fin (n + 1) → ZMod K) :
    weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (rowRestrict (chartRows s N ℓ J sc k)
        ((cornerChart (s := s) (N := N) ℓ J sc k).toMatrix * F *
          (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix -
            levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k)) ≤
      weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
        (rowRestrict ({a | cosCubePartition sc k a.1.1 ≠ 0} : Finset _) (F -
          levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL
            y)) := by
  set D := levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y
    with hDdef
  set S := ({a | cosCubePartition sc k a.1.1 ≠ 0} :
    Finset (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)) with hSdef
  set π := cornerChart (s := s) (N := N) ℓ J sc k with hπdef
  have hN : chartWidth ℓ J ≤ N := by have := chartWidth_add_eq ℓ J; omega
  have hβ' := fun x ↦ hβ.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single N) x
  have hDsupp : ∀ a b, D a b ≠ 0 → ZMod.torusSupDist a.1.1 b.1.1 ≤ ℓ := fun a b h ↦
    torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ M u Γ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ' φL bL y h
  set A := D + rowRestrict S (F - D) with hAdef
  have hAF : rowRestrict (chartRows s N ℓ J sc k) (π.toMatrix * F * π.symm.toMatrix -
      levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k) = rowRestrict (chartRows s N ℓ J sc k)
        (π.toMatrix * A * π.symm.toMatrix - levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k) := by
    ext x z
    rw [rowRestrict_apply, rowRestrict_apply]
    split_ifs with hx
    · have hxa : π x = some (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x) :=
        chartPEquiv_apply_of_mem (mem_chartRows.1 hx).1
      have hxS : chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x ∈ S :=
        Finset.mem_filter.2 ⟨mem_univ _, (mem_chartRows.1 hx).2⟩
      rw [Matrix.sub_apply, Matrix.sub_apply,
        PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some π F hxa,
        PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some π A hxa, Matrix.mul_apply,
        Matrix.mul_apply]
      have hFA : ∀ b, F (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x) b =
          A (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x) b := fun b ↦ by
        rw [hAdef, Matrix.add_apply, rowRestrict_apply,
          ite_eq_left_of_eq_true _ _ (eq_true hxS), Matrix.sub_apply, add_sub_cancel]
      simp only [hFA]
    · rfl
  rw [hAF, show rowRestrict S (F - D) = A - D from (add_sub_cancel_left _ _).symm]
  refine weightedRowNorm_rowRestrict_transport_sub_le π A D _
    (fun x hx ↦ ⟨chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x,
      chartPEquiv_apply_of_mem (mem_chartRows.1 hx).1, fun z ↦ ?_⟩)
    fun x hx z a b hxa hzb hne ↦ ?_
  · rw [mem_chartRows] at hx
    exact levelZeroReference_row_eq γ w ρ hβ M Γ bL hE u φL y
      (interior_of_deep (R := 0) (k := k) (by omega)
        (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hx.1 hx.2)) z
  rw [mem_chartRows] at hx
  obtain ⟨hxW, rfl⟩ := chartPEquiv_eq_some_iff.1 hxa
  obtain ⟨hzW, rfl⟩ := chartPEquiv_eq_some_iff.1 hzb
  have hrange : ZMod.torusSupDist (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x).1.1
      (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z).1.1 ≤ ℓ := by
    by_cases hF0 : F (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) x)
        (chartIndex (chartSite (ZMod.torusCast N) ℓ J sc k) z) = 0
    · refine hDsupp _ _ fun h0 ↦ hne ?_
      rw [hAdef, Matrix.sub_apply, Matrix.add_apply, rowRestrict_apply, Matrix.sub_apply, hF0,
        h0]
      simp
    · exact hsupp _ _ hF0
  rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (torusDist_le_torusDist_chartSite (ZMod.torusCast_single N)
    (R := ℓ) hwin hN (by omega) (deep_of_cosCubePartition_ne_zero
          (Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])) hE hx.1 hx.2) hzW
    hrange) hα

/-- **The reference is near the reference of a pure gauge** (FBM1 §3.3: `A = B + dλ` on `W_□`
gives `A^W = B^W + dλ^W`): if the complex link field and its inverse are within `δ` of the pure
gauge `g` and its inverse on the enlarged cube and the block phase ratios `φ(v)⁻¹ φ(v')` within
`2δ` of `ḡ(v) g(v')` there, the reference differs from the reference of the pure gauge
(`levelZeroReference_gaugeLinkField`) by at most
`e^α δ |s| c_w + b_L K 2δ` in the weighted row norm of the auxiliary torus, `K` a bound of the
weight on its blocks (`coe_weightedRowNorm_levelZeroDiracAt_sub_le` after conjugation by the
folded gauge). -/
theorem weightedRowNorm_levelZeroReference_sub_le {B : Type*}
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (M : ℝ) (Γ : Matrix s s ℂ)
    {bL : ℝ} (hbL : 0 ≤ bL) (y : ℝ) (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hJ₁ : ℓ * J ≤ sc + ℓ * (sc / 2 / ℓ)) (hJ₂ : ℓ * (sc / 2 / ℓ) + ℓ * (J + 1) ≤ 2 * sc)
    (hE : 2 * (ℓ * (J + 1)) ≤ N) {α : ℝ} (hα : 0 ≤ α)
    {K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hωK : ∀ a a' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s,
      (fun ν ↦ (a.1.1 ν).val / ℓ) = (fun ν ↦ (a'.1.1 ν).val / ℓ) → (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ K₀)
    {δ : ℝ} (hδ : 0 ≤ δ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (g : (Fin (n + 1) → ZMod N) → Circle)
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u (linkEquiv (x, μ)) - gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ)
    (hφL : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g v.1) * g v'.1‖ ≤ 2 * δ) :
    (weightedRowNorm (expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1))
      (levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k -
        levelZeroReference γ w ρ ℓ M Γ bL J sc
          (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ))
          (fun v ↦ Circle.toUnits (g v.1)) y k) : ℝ) ≤
      Real.exp α * δ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        bL * (K₀ * (2 * δ)) := by
  classical
  have hℓ : 0 < ℓ := NeZero.pos ℓ
  set F := fun z : Fin (n + 1) → ZMod (chartSide ℓ J) ↦
    chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J z) with hFdef
  set h : (Fin (n + 1) → ZMod (chartSide ℓ J)) → Circle := fun z ↦ g (F z) with hhdef
  -- the folded link field and its inverse are within `δ` of the folded gauge
  have hfg : chartFoldLinkField (ZMod.torusCast N) ℓ J sc k
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ)) =
        fun e ↦ (gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) h e : ℂ) := by
    rw [← coe_chartFoldLinkField, chartFoldLinkField_gaugeLinkField]
  have hu' : ∀ e, ‖chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u e -
        gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) h e‖ ≤ δ ∧
      ‖(chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u e)⁻¹ -
        ((gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) h e : Circle) : ℂ)⁻¹‖ ≤ δ := fun e ↦ by
    have := chartFoldLinkField_near_of_fold (ZMod.torusCast N) ℓ J sc k (z := u)
      (z' := fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ)) hδ
      (fun y μ ↦ hu _ μ (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ y)) e
    rwa [hfg] at this
  -- the folded link field is a field near `1` times the folded gauge
  set v' : CubicalCell (Fin (n + 1) → ZMod (chartSide ℓ J)) (Fin (n + 1)) 1 → ℂ :=
    fun e ↦ chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u e *
      ((gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) h e : Circle) : ℂ)⁻¹ with hv'def
  have hv' : ∀ e, ‖v' e - 1‖ ≤ δ ∧ ‖(v' e)⁻¹ - 1‖ ≤ δ := fun e ↦
    ⟨(norm_mul_inv_coe_sub_one _ _).trans_le (hu' e).1,
      (norm_inv_mul_inv_coe_sub_one _ _).trans_le (hu' e).2⟩
  have hfold : chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u =
      v' * fun e ↦ (gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) h e : ℂ) := by
    funext e
    simp [hv'def]
  -- the folded phases are phases with ratios near `1` times the folded gauge
  set ψ : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) → ℂˣ :=
    fun v ↦ φL (F v.1, v.2) * (Circle.toUnits (h v.1))⁻¹ with hψdef
  have hψ : ∀ v v' : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)),
      (fun ν ↦ (v.1 ν).val / ℓ) = (fun ν ↦ (v'.1 ν).val / ℓ) →
        ‖(((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v' - 1‖ ≤ 2 * δ := fun v v' hvv ↦ by
    rw [hψdef, norm_inv_mul_sub_one_of_mul_toUnits_inv]
    have hb : β (F v'.1) = β (F v.1) :=
      eq_of_val_div_eq_chartFold hβ hℓ dvd_rfl (by omega) fun ν ↦ (congrFun hvv ν).symm
    exact hφL (F v.1, v.2) (F v'.1, v'.2) hb.symm
      (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ v.1)
      (chartSite_chartFold_mem_cubeSites hNK hdvd hJ₁ hJ₂ v'.1)
  have hphase : (fun v : (Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1)) ↦
      φL (F v.1, v.2)) = fun v ↦ ψ v * Circle.toUnits (h v.1) := by
    funext v
    simp [hψdef]
  have hR : levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k =
      (diagonal fun a : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
          (h a.1.1 : ℂ))ᴴ *
        levelZeroDiracAt (ZMod.torusCast (chartSide ℓ J)) γ w ρ M v' Γ
          (blockMeanUnits (fun v ↦ fun ν ↦ (v.1 ν).val / ℓ) ψ) bL y *
        diagonal fun a : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
          (h a.1.1 : ℂ) := by
    rw [← levelZeroDiracAt_mul_gaugeLinkField, ← hfold, levelZeroReference, ← hphase]
  rw [hR, levelZeroReference_gaugeLinkField, ← Matrix.sub_mul, ← Matrix.mul_sub,
    weightedRowNorm_conj_diagonal (fun a ↦ Circle.norm_coe _)]
  exact coe_weightedRowNorm_levelZeroDiracAt_sub_le (ZMod.torusCast_single _) hγ hγγ w ρ M hα
    (fun y ν ↦ (y ν).val / ℓ) Γ hbL y hδ hv' hψ hK₀ hωK

/-- **The local operator is near the reference of a pure gauge** (the perturbation bound of the
level-zero parametrix, FBM1 §4.1 at `k = 0`): if the rows of `F_y(A)` under the cutoff are within
`v` of those of the gauge transformed zero-field operator `diag(g)* F_y(0) diag(g)`, the data are
within `δ` of the pure gauge `g` on the enlarged cube, and
`e^α δ |s| c_w + b_L e^{α (n + 1) ℓ} 2δ ≤ v`, then the local operator of the corner is within `v`
of the reference of the pure gauge on the auxiliary torus
(`weightedRowNorm_rowRestrict_cornerChart_levelZero_sub_le`,
`weightedRowNorm_levelZeroReference_sub_le`, `Matrix.weightedRowNorm_localOfRef_sub_le`). -/
theorem weightedRowNorm_levelZeroLocalOperator_sub_le {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβ : IsTorusBlocks ℓ β) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (M : ℝ) (Γ : Matrix s s ℂ)
    {bL : ℝ} (hbL : 0 ≤ bL) (y : ℝ) (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hJ₁ : ℓ * J ≤ sc + ℓ * (sc / 2 / ℓ)) (hJ₂ : ℓ * (sc / 2 / ℓ) + ℓ * (J + 1) ≤ 2 * sc)
    (hE : 2 * (ℓ * (J + 1)) ≤ N) (hNR : 3 * sc + 4 * ℓ + 4 * (ℓ * (J + 1)) ≤ 4 * N)
    (hwin : 3 * sc + 3 ≤ 4 * (ℓ * J))
    {α : ℝ} (hα : 0 ≤ α) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (g : (Fin (n + 1) → ZMod N) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u (linkEquiv (x, μ)) - gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField (ZMod.torusCast N) g (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ)
    (hφL : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g v.1) * g v'.1‖ ≤ 2 * δ) {v : ℝ≥0}
    (hrow : weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (rowRestrict (univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          cosCubePartition sc k a.1.1 ≠ 0)
        (levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y -
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g a.1.1 : ℂ))ᴴ *
          levelZeroDirac (ZMod.torusCast N) γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y *
            diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (g a.1.1 : ℂ))) ≤ v)
    (hv : Real.exp α * δ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
      bL * (Real.exp (α * ((n + 1) * ℓ)) * (2 * δ)) ≤ v) :
    weightedRowNorm (expWeight α (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) ×
        SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1))
      (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL J sc u φL y k -
        levelZeroReference γ w ρ ℓ M Γ bL J sc
          (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ))
          (fun v ↦ Circle.toUnits (g v.1)) y k) ≤ v := by
  have hℓ0 : 0 < ℓ := NeZero.pos ℓ
  have hβ' := fun x ↦ hβ.exists_photonCube hℓ0 (ZMod.torusCast_single N) x
  have hβa := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide J dvd_rfl : ℓ ∣ chartSide ℓ J)
  have hβa' := fun x ↦ hβa.exists_photonCube hℓ0 (ZMod.torusCast_single (chartSide ℓ J)) x
  refine weightedRowNorm_localOfRef_sub_le ?_ ?_
  · have hD : levelZeroDiracAt (ZMod.torusCast N) γ w ρ M
        (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ)) Γ
        (blockMeanUnits (fun v ↦ β v.1) fun v ↦ Circle.toUnits (g v.1)) bL y =
        (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g a.1.1 : ℂ))ᴴ *
          levelZeroDirac (ZMod.torusCast N) γ w ρ M Γ (blockMean (fun v ↦ β v.1) 1) bL y *
            diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (g a.1.1 : ℂ) := by
      have h := levelZeroDiracAt_mul_gaugeLinkField (ZMod.torusCast N) γ w ρ M
        (fun v ↦ β v.1) (fun _ ↦ 1) g Γ 1 bL y
      rw [levelZeroDiracAt_one, ← blockMean_one] at h
      rw [← h]
      congr 2
      · funext b
        simp
      · funext v
        simp
    have hF : ∀ a e, levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ
        (blockMeanUnits (fun v ↦ β v.1) φL) bL y a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ :=
      fun a e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ M u Γ
        (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ' φL bL y h
    refine (weightedRowNorm_rowRestrict_cornerChart_levelZero_sub_le γ w ρ hβ M Γ bL
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) g b : ℂ)) (fun v ↦ Circle.toUnits (g v.1)) y
      hNK hE hNR hwin hα _ hF k).trans ?_
    rw [hD]
    exact hrow
  · have hω'K : ∀ a a' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s,
        (fun ν ↦ (a.1.1 ν).val / ℓ) = (fun ν ↦ (a'.1.1 ν).val / ℓ) → (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1) a a' : ℝ) ≤ Real.exp (α * ((n + 1) * ℓ)) := fun a a' h ↦ by
      rw [coe_expWeight, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_left
        (torusDist_le_of_block_eq (ZMod.torusCast_single _) hβa' h) hα
    rw [← NNReal.coe_le_coe]
    exact (weightedRowNorm_levelZeroReference_sub_le γ w ρ hβ hγ hγγ M Γ hbL y hNK hdvd hJ₁ hJ₂ hE
      hα
      (Real.exp_pos _).le hω'K hδ u φL g hu hφL).trans hv
end ChartRows

section WalkSpec

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **The commutators of the level-zero operator with the cutoffs** (FBM1 §4.1 at `k = 0`): they
do not see `i y γ₅`, and for external bond phases and block phase ratios at most `c` they are at
most `C_C / s`, `C_C = π (e^α c |s| c_w + b_L c (n + 1) ℓ e^{α (n + 1) ℓ})`. -/
theorem weightedRowNorm_lie_cutoffDiagonal_levelZeroDiracAt_le {N K : ℕ} [NeZero N]
    {p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)}
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (Mm : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (ℓ : ℕ) [NeZero ℓ] {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβT : IsTorusBlocks ℓ β) (Γ : Matrix s s ℂ) {bL : ℝ}
    (hbL : 0 < bL) (y : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ) {c : ℝ}
    (hu : ∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c)
    (hφL : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) {sc : ℕ} (hsc0 : 0 < sc)
    (k : Fin (n + 1) → ZMod K) :
    weightedRowNorm (expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      ⁅cutoffDiagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          cosCubePartition sc k a.1.1,
        levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y⁆ ≤
      (Real.pi * (Real.exp α * c * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        bL * (c * (((n + 1) * ℓ) * Real.exp (α * ((n + 1) * ℓ))))) / sc).toNNReal := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hu (0, 1))
  have hβ := fun x ↦ hβT.exists_photonCube (NeZero.pos ℓ) hp x
  set cw : ℝ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K₀ : ℝ := Real.exp (α * ((n + 1) * ℓ)) with hK₀def
  set ω := expWeight α
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  set R : ℝ := ((n : ℝ) + 1) * ℓ with hRdef
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K₀ := fun a a' h ↦ by
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ h) hα0
  have hK₀0 : 0 ≤ K₀ := (Real.exp_pos _).le
  set CC : ℝ := Real.pi * (Real.exp α * c * (Fintype.card s * cw) +
    bL * (c * (((n + 1) * ℓ) * K₀))) with hCCdef
  set F := levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y with hFdef
  set f : (Fin (n + 1) → ZMod K) → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  change weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal
  have hf₁ : ∀ x y : Fin (n + 1) → ZMod N, torusDist x y ≤ 1 →
      |cosCubePartition sc k x - cosCubePartition sc k y| ≤ Real.pi / sc := fun x y hxy ↦
    (abs_cosCubePartition_sub_le sc k x y).trans (by
      rw [← torusDist_eq_sum_circleDist]
      calc Real.pi / sc * torusDist x y ≤ Real.pi / sc * 1 :=
            mul_le_mul_of_nonneg_left hxy (by positivity)
        _ = _ := mul_one _)
  have hcom : cutoffDiagonal (f k) *
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) =
      ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) * cutoffDiagonal (f k) := by
    ext a b
    simp only [cutoffDiagonal, diagonal_mul, mul_diagonal, hfdef]
    rw [show ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) a b =
        (1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
          ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) a.1 b.1 * Γ a.2 b.2 from
        kronecker_apply _ _ a.1 a.2 b.1 b.2]
    by_cases hab : a.1 = b.1
    · rw [hab]
      ring
    · rw [one_apply_ne hab]
      ring
  have hsplit : ⁅cutoffDiagonal (f k), F⁆ = ⁅cutoffDiagonal (f k), chamberDiracC p γ w ρ Mm u⁆ +
      (bL : ℂ) • ⁅cutoffDiagonal (f k), blockMeanUnits (s := s) (fun v ↦ β v.1) φL⁆ := by
    simp only [hFdef, levelZeroDiracAt, Ring.lie_def, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, hcom, smul_sub]
    abel
  rw [hsplit, Real.le_toNNReal_iff_coe_le (by positivity)]
  refine (NNReal.coe_le_coe.2 weightedRowNorm_add_le).trans ?_
  push_cast
  have h1 := coe_weightedRowNorm_lie_diagonal_chamberDiracC_le hp hγ hγγ w ρ Mm hα0 u hu
    (cosCubePartition sc k) (by positivity) hf₁
  have h2 : (weightedRowNorm ω ⁅cutoffDiagonal (f k), blockMeanUnits (s := s) (fun v ↦ β v.1) φL⁆ :
      ℝ) ≤ Real.pi / sc * R * (c * K₀) := by
    have hlie := weightedRowNorm_lie_diagonal_le (w := ω)
      (d := fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ (f k a : ℂ))
      (A := blockMeanUnits (s := s) (fun v ↦ β v.1) φL) (ε := (Real.pi / sc * R).toNNReal)
      (fun i x ↦ mul_comm _ _) fun i j hij ↦ by
        have hβij : β i.1.1 = β j.1.1 := by
          rw [blockMeanUnits_apply] at hij
          by_contra hne
          exact hij (ite_eq_right fun h ↦ hne h.1)
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (by positivity),
          ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine (abs_cosCubePartition_sub_le sc k _ _).trans ?_
        rw [← torusDist_eq_sum_circleDist]
        exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ hβij) (by positivity)
    have hP := coe_weightedRowNorm_blockMeanUnits_le (s := s) (fun v ↦ β v.1) φL hc0
      (fun v v' h ↦ hφL v v' h) ω hK₀0 fun a a' h ↦ hωK a a' h
    refine (NNReal.coe_le_coe.2 hlie).trans ?_
    push_cast
    rw [Real.coe_toNNReal _ (by positivity)]
    exact mul_le_mul_of_nonneg_left hP (by positivity)
  have h2' : (weightedRowNorm ω ((bL : ℂ) • ⁅cutoffDiagonal (f k),
      blockMeanUnits (s := s) (fun v ↦ β v.1) φL⁆) : ℝ) ≤ bL * (Real.pi / sc * R * (c * K₀)) := by
    rw [weightedRowNorm_smul, NNReal.coe_mul, coe_nnnorm, Complex.norm_real,
      Real.norm_of_nonneg hbL.le]
    exact mul_le_mul_of_nonneg_left h2 hbL.le
  calc _ ≤ Real.exp α * (Real.pi / sc) * c * (Fintype.card s * cw) +
        bL * (Real.pi / sc * R * (c * K₀)) := add_le_add h1 h2'
    _ = CC / sc := by
        rw [hCCdef, hRdef]
        ring

/-- **The rows of `F_y(A)` under the cutoff are near the gauge transformed zero-field operator**
(FBM1 §4.1 at `k = 0`): if the complex link field and its inverse are within `δ` of the pure
gauges `g_k` and their inverses on the enlarged cubes, and the block phase ratios
`φ(v)⁻¹ φ(v')` within `2δ` of `ḡ_k(v) g_k(v')` there, the rows under `h_k` of
`F_y(A) - diag(g_k)* F_y(0) diag(g_k)` are at most `C_V δ`,
`C_V = e^α |s| c_w + b_L e^{α (n + 1) ℓ} 2`: they are rows of the operator of the data localized
to the cube times the pure gauge (`chamberDiracC_row_congr`, `blockMeanUnits_row_congr`), a gauge
transform of a level-zero operator within `C_V δ` of the zero field
(`levelZeroDiracAt_mul_gaugeLinkField`, `coe_weightedRowNorm_levelZeroDiracAt_sub_le`). -/
theorem weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le {N K : ℕ} [NeZero N]
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (Mm : ℝ) {α : ℝ}
    (hα0 : 0 ≤ α) (ℓ : ℕ) [NeZero ℓ] {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} (hβT : IsTorusBlocks ℓ β) (Γ : Matrix s s ℂ) {bL : ℝ}
    (hbL : 0 < bL) (y : ℝ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
    (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) {δ : ℝ} (hδ : 0 ≤ δ)
    {sc : ℕ} (hsc0 : 0 < sc) (hNK : sc * K = N) (hsc : 4 * ℓ < sc)
    (hu : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖u (linkEquiv (x, μ)) - gaugeLinkField (ZMod.torusCast N) (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖(u (linkEquiv (x, μ)))⁻¹ -
          ((gaugeLinkField (ZMod.torusCast N) (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ)
    (hφL : ∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ)
    (k : Fin (n + 1) → ZMod K) :
    weightedRowNorm (expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1))
      (rowRestrict (univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          cosCubePartition sc k a.1.1 ≠ 0)
        (levelZeroDiracAt (ZMod.torusCast N) γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y -
          (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            (g k a.1.1 : ℂ))ᴴ *
          levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y *
            diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
              (g k a.1.1 : ℂ))) ≤
      ((Real.exp α * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) +
        bL * (Real.exp (α * ((n + 1) * ℓ)) * 2)) * δ).toNNReal := by
  classical
  set p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N) := ZMod.torusCast N with hpdef
  have hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1 := ZMod.torusCast_single N
  have hβ := fun x ↦ hβT.exists_photonCube (NeZero.pos ℓ) hp x
  set cw : ℝ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K₀ : ℝ := Real.exp (α * ((n + 1) * ℓ)) with hK₀def
  set ω := expWeight α
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K₀ := fun a a' h ↦ by
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ h) hα0
  have hK₀0 : 0 ≤ K₀ := (Real.exp_pos _).le
  set CV : ℝ := Real.exp α * (Fintype.card s * cw) + bL * (K₀ * 2) with hCVdef
  set F := levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y with hFdef
  set Dk := (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (g k a.1.1 : ℂ))ᴴ *
    levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y *
      diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (g k a.1.1 : ℂ) with hDkdef
  set Sk := univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
    cosCubePartition sc k a.1.1 ≠ 0 with hSkdef
  -- the data relative to the pure gauge, localized to the enlarged cube
  set v' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ := fun b ↦
    if (linkEquiv.symm b).1 ∈ cubeSites sc K (cubeNeighbours k) then
      u b * ((gaugeLinkField p (g k) b : Circle) : ℂ)⁻¹ else 1 with hv'def
  set ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ := fun v ↦
    if ∀ v'' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v''.1 = β v.1 →
      v''.1 ∈ cubeSites sc K (cubeNeighbours k) then
      φL v * (Circle.toUnits (g k v.1))⁻¹ else 1 with hψdef
  -- the rows of `F` agree with those of the localized data under the cutoff
  have hrow : ∀ a b, cosCubePartition sc k a.1.1 ≠ 0 → F a b = levelZeroDiracAt p γ w ρ Mm
      (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) Γ
      (blockMeanUnits (fun v ↦ β v.1) fun v ↦ ψ v * Circle.toUnits (g k v.1)) bL y a b := by
    intro a b ha
    have hWx : a.1.1 ∈ cubeSites sc K (cubeNeighbours k) :=
      mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc0 ha (R := ℓ) (by omega)
        (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)
    have hWe : ∀ μ, (a.1.1 - p (Pi.single μ 1)) ∈ cubeSites sc K (cubeNeighbours k) := fun μ ↦
      mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc0 ha (R := ℓ) (by omega) (by
        rw [hp]
        exact (torusSupDist_sub_single_le a.1.1 μ).trans
          (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)))
    have hWβ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        β v.1 = β a.1.1 → v.1 ∈ cubeSites sc K (cubeNeighbours k) := fun v hv ↦
      mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc0 ha (R := ℓ) (by omega)
        (ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp hβ hv.symm ν).le)
    have hlink : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) → u (linkEquiv (x, μ)) =
        (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) (linkEquiv (x, μ)) := fun x μ hx ↦ by
      simp only [hv'def, Pi.mul_apply, Equiv.symm_apply_apply, hx, ↓reduceIte,
        inv_mul_cancel_right₀ (Circle.coe_ne_zero _)]
    have hph : ∀ i, bondPhaseC p u a.1 i =
        bondPhaseC p (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) a.1 i := fun i ↦ by
      unfold bondPhaseC
      split_ifs
      · exact hlink _ _ hWx
      · rw [hlink _ _ (hWe _)]
      · rfl
    have hφ : ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
        β v.1 = β a.1.1 → φL v = ψ v * Circle.toUnits (g k v.1) := fun v hv ↦ by
      have hin : ∀ v'' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v''.1 = β v.1 →
          v''.1 ∈ cubeSites sc K (cubeNeighbours k) := fun v'' hv'' ↦ hWβ v'' (hv''.trans hv)
      simp only [hψdef, ite_eq_left_of_eq_true _ _ (eq_true hin), inv_mul_cancel_right]
    simp only [hFdef, levelZeroDiracAt, Matrix.add_apply, Matrix.smul_apply]
    rw [chamberDiracC_row_congr p γ w ρ Mm a hph b,
      blockMeanUnits_row_congr (fun v ↦ β v.1) a hφ b]
  change weightedRowNorm ω (rowRestrict Sk (F - Dk)) ≤ (CV * δ).toNNReal
  have hLk : levelZeroDiracAt p γ w ρ Mm (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) Γ
      (blockMeanUnits (fun v ↦ β v.1) fun v ↦ ψ v * Circle.toUnits (g k v.1)) bL y =
      (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (g k a.1.1 : ℂ))ᴴ *
        levelZeroDiracAt p γ w ρ Mm v' Γ (blockMeanUnits (fun v ↦ β v.1) ψ) bL y *
        diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          (g k a.1.1 : ℂ) :=
    levelZeroDiracAt_mul_gaugeLinkField p γ w ρ Mm (fun v ↦ β v.1) v' (g k) Γ ψ bL y
  have hv' : ∀ e, ‖v' e - 1‖ ≤ δ ∧ ‖(v' e)⁻¹ - 1‖ ≤ δ := fun e ↦ by
    simp only [hv'def]
    split_ifs with he
    · have h := hu k (linkEquiv.symm e).1 (linkEquiv.symm e).2 he
      rw [Prod.mk.eta, Equiv.apply_symm_apply] at h
      exact ⟨(norm_mul_inv_coe_sub_one _ _).trans_le h.1,
        (norm_inv_mul_inv_coe_sub_one _ _).trans_le h.2⟩
    · simpa using hδ
  have hψ : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      ‖(((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v' - 1‖ ≤ 2 * δ := fun v v'' hvv ↦ by
    by_cases hin : ∀ w' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β w'.1 = β v.1 →
        w'.1 ∈ cubeSites sc K (cubeNeighbours k)
    · have hin' : ∀ w' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β w'.1 = β v''.1 →
          w'.1 ∈ cubeSites sc K (cubeNeighbours k) := fun w' h ↦ hin w' (h.trans hvv.symm)
      simp only [hψdef, ite_eq_left_of_eq_true _ _ (eq_true hin),
        ite_eq_left_of_eq_true _ _ (eq_true hin')]
      rw [norm_inv_mul_sub_one_of_mul_toUnits_inv]
      exact hφL k v v'' hvv (hin v rfl) (hin v'' hvv.symm)
    · have hin' : ¬ ∀ w' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
          β w'.1 = β v''.1 → w'.1 ∈ cubeSites sc K (cubeNeighbours k) :=
        fun h ↦ hin fun w' hw' ↦ h w' (hw'.trans hvv)
      simp only [hψdef, ite_eq_right_of_eq_false _ _ (eq_false hin),
        ite_eq_right_of_eq_false _ _ (eq_false hin'), inv_one, Units.val_one, mul_one, sub_self,
        norm_zero]
      positivity
  have hclose := coe_weightedRowNorm_levelZeroDiracAt_sub_le hp hγ hγγ w ρ Mm hα0 β Γ hbL.le y
    hδ hv' hψ hK₀0 hωK
  have hre : rowRestrict Sk (F - Dk) = rowRestrict Sk
      (levelZeroDiracAt p γ w ρ Mm (v' * fun b ↦ (gaugeLinkField p (g k) b : ℂ)) Γ
        (blockMeanUnits (fun v ↦ β v.1) fun v ↦ ψ v * Circle.toUnits (g k v.1)) bL y - Dk) := by
    ext a b
    simp only [rowRestrict_apply, hSkdef, mem_filter, mem_univ, true_and, Matrix.sub_apply]
    split_ifs with ha
    · rw [hrow a b ha]
    · rfl
  rw [hre, Real.le_toNNReal_iff_coe_le (by positivity)]
  refine le_trans (NNReal.coe_le_coe.2 (weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun a b ↦ by
    simp only [rowRestrict_apply]
    split_ifs
    · exact le_rfl
    · simp)) ?_
  rw [hLk]
  simp only [hDkdef]
  rw [← Matrix.sub_mul, ← Matrix.mul_sub, weightedRowNorm_conj_diagonal
    (fun a ↦ Circle.norm_coe _)]
  refine hclose.trans (le_of_eq ?_)
  rw [hCVdef]
  ring

/-- **FBM1's level-zero polymer propagators at nonzero connection** (FBM1 §4.1 and
(level-zero-kernel), `k = 0`). There are constants `G₀`, `α > 0`, `C_V`, `C_C` such that, for
every `γ₅` (Hermitian, `γ₅² = 1`, anticommuting with the `γ_μ`), on the torus with `L`-blocks
of side `ℓ` cut into cubes of side `s > 4 ℓ` (FBM1's `M > 4 L`) with `2^(n+3) r^{K_c} C_C G₀ ≤ s`,
for complex data within `δ` of a pure gauge `g_k` on the enlarged
cube of every corner (the link field `z` and `z⁻¹` within `δ` of `dg_k` and its inverse, the block
phase ratios within `2δ` of those of `g_k`) with `C_V δ G₀ ≤ 1/2`, external bond phases and block
phase ratios at most `c` (`C_C` depends on `c`), and every `y`: the level-zero operator
`F_y(A) = D_z + b_L Π_L + i y γ₅` is invertible, the walk series of its polymer propagators
converge absolutely, the propagators have `N(S_{0,y}(Z)) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ r^{-#Z}`
(FBM1's `C_w (1 + y)⁻¹` decay), and they add up to `F_y(A)⁻¹`; the local operators are invertible,
the majorant of the local pieces is at most `2^(n+2) G₀ (1 + |y|)⁻¹` and that of the defects at
most `1/2` (the inputs of `differentiableOn_levelZeroPolymerKernel_apply`). The norm is the row
norm weighted by `e^{α d}`. The hypothesis `hn : 1 ≤ n` holds at the source dimension `n = 2`. -/
theorem exists_levelZeroPolymerKernel_spec (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) → 3 * sc + ℓ ≤ N →
      4 * ℓ < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      ∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c) →
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      ∀ y : ℝ,
      IsUnit (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMeanUnits (fun v ↦ β v.1) φL) bL y) ∧
      (∀ Z : Finset κ', Summable fun ω' : (j : ℕ) × (Fin (j + 1) → (Fin (n + 1) → ZMod K)) ↦
        if X' (ω'.2 0) ∪ walkSupport X' ω'.2 = Z then
          (1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
            (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
            walkProd (levelZeroPiece γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL y)
              (levelZeroDefect γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL y) ω'.2
        else 0) ∧
      (∀ Z : Finset κ', (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z y) : ℝ) ≤
        2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) ∧
      ∑ Z : Finset κ', levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z
          y =
        Ring.inverse (levelZeroDiracAt p γ w ρ (m + ρ / 2 * ∑ i, w i) u Γ
          (blockMeanUnits (fun v ↦ β v.1) φL) bL y) ∧
      (∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperator γ w ρ p β ℓ
        (m + ρ / 2 * ∑ i, w i) Γ bL (3 * (sc / ℓ) / 2) sc u φL y k)) ∧
      (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K,
            (levelZeroPiece γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL y k).map (‖·‖)) :
        ℝ) ≤ 2 ^ (n + 2) * G₀ * (1 + |y|)⁻¹ ∧
      (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (∑ k : Fin (n + 1) → ZMod K,
            (levelZeroDefect γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL y k).map (‖·‖)) :
        ℝ) ≤ 1 / 2 := by
  obtain ⟨G₀, hG₀, α, hα, hinv⟩ := exists_weightedRowNorm_levelZeroDirac_inv_le.{_, 0} γ w ρ hγ hγγ
    hρ hw0 ℓ hbL
  set cw : ℝ := |w (Fin.last (n + 1))| / 2 * (|ρ| + 1) with hcwdef
  set K₀ : ℝ := Real.exp (α * ((n + 1) * ℓ)) with hK₀def
  set CV : ℝ := Real.exp α * (Fintype.card s * cw) + bL * (K₀ * 2) with hCVdef
  set CC : ℝ := Real.pi * (Real.exp α * c * (Fintype.card s * cw) +
    bL * (c * (((n + 1) * ℓ) * K₀))) with hCCdef
  refine ⟨G₀, hG₀, α, hα, CV, by positivity, CC, by positivity, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp
    β hβT m hm sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM u φL g δ hδ hu hφL hcu hcφ
    hsmall y ↦ ?_⟩
  obtain rfl : p = ZMod.torusCast N :=
    AddMonoidHom.ext fun v ↦ (apply_eq_intCast_of_single hp v).trans rfl
  set p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N) := ZMod.torusCast N with hpdef
  have hℓ0 : 0 < ℓ := NeZero.pos ℓ
  have hβ := fun x ↦ hβT.exists_photonCube hℓ0 hp x
  set Mm := m + ρ / 2 * ∑ i, w i with hMm
  set ω := expWeight α
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hα0 : 0 ≤ α := hα.le
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hα0 fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hωd : ∀ i, ω i i ≤ 1 := fun i ↦ by
    rw [← NNReal.coe_le_coe, hωdef, coe_expWeight, torusDist_self, mul_zero, Real.exp_zero]
    rfl
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)
  have hsc0 : 0 < sc := by omega
  have hscR : (0 : ℝ) < sc := by exact_mod_cast hsc0
  have hR4 : 4 * (ℓ : ℝ) ≤ sc := by exact_mod_cast hsc.le
  set F := levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y with hFdef
  set Dk := fun k : Fin (n + 1) → ZMod K ↦
    (diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      (g k a.1.1 : ℂ))ᴴ *
    levelZeroDirac (ZMod.torusCast N) γ w ρ Mm Γ (blockMean (fun v ↦ β v.1) 1) bL y *
      diagonal fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        (g k a.1.1 : ℂ) with hDkdef
  set π := fun k : Fin (n + 1) → ZMod K ↦
    cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k with hπdef
  set Sa := fun k : Fin (n + 1) → ZMod K ↦ chartRows s N ℓ (3 * (sc / ℓ) / 2) sc k with hSadef
  set ω' := expWeight α (fun x x' : ((Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))) ×
    SignedPerm (Fin (n + 1))) × s ↦ torusDist x.1.1 x'.1.1) with hω'def
  have hω'0 : ∀ i j, ω' i j ≠ 0 := expWeight_ne_zero _ _
  have hω'm : ∀ i j k, ω' i k ≤ ω' i j * ω' j k :=
    expWeight_le_mul hα0 fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hK : 2 ≤ K := by have := three_le_of_three_mul_add_le hNK hN3; omega
  set f : (Fin (n + 1) → ZMod K) → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s → ℝ :=
    fun k a ↦ cosCubePartition sc k a.1.1 with hfdef
  set Sk := fun k : Fin (n + 1) → ZMod K ↦
    univ.filter fun a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦ f k a ≠ 0
    with hSkdef
  -- the references on the auxiliary tori
  have hβa := isTorusBlocks_val_div (ι := Fin (n + 1))
    (dvd_chartSide (3 * (sc / ℓ) / 2) dvd_rfl : ℓ ∣ chartSide ℓ (3 * (sc / ℓ) / 2))
  obtain ⟨hU0, hN0⟩ := hinv Γ hΓ hΓΓ hanti (chartSide ℓ (3 * (sc / ℓ) / 2)) (ZMod.torusCast _)
    (ZMod.torusCast_single _) (fun y ν ↦ (y ν).val / ℓ)
    (fun x ↦ hβa.exists_photonCube hℓ0 (ZMod.torusCast_single _) x) m hm y
  have hG0 : 0 ≤ G₀ * (1 + |y|)⁻¹ := by positivity
  have hBU : ∀ k, IsUnit (levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
        (fun v ↦ Circle.toUnits (g k v.1)) y k) := fun k ↦ by
    rw [levelZeroReference_gaugeLinkField]
    exact (isUnit_conj_diagonal_iff (fun x : (Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))) ×
      SignedPerm (Fin (n + 1)) ↦ g k (chartSite (ZMod.torusCast N) ℓ (3 * (sc / ℓ) / 2) sc k
          (chartFold ℓ (3 * (sc / ℓ) / 2) x.1)))
        _).2 hU0
  have hBG : ∀ k, weightedRowNorm ω' (Ring.inverse
      (levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
      (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
        (fun v ↦ Circle.toUnits (g k v.1)) y k)) ≤
        (G₀ * (1 + |y|)⁻¹).toNNReal := fun k ↦ by
      rw [levelZeroReference_gaugeLinkField, ← nonsing_inv_eq_ringInverse,
        inv_conj_diagonal (fun x : (Fin (n + 1) → ZMod (chartSide ℓ (3 * (sc / ℓ) / 2))) ×
          SignedPerm (Fin (n + 1)) ↦
            g k (chartSite (ZMod.torusCast N) ℓ (3 * (sc / ℓ) / 2) sc k
                (chartFold ℓ (3 * (sc / ℓ) / 2) x.1))),
        weightedRowNorm_conj_diagonal (fun a ↦ Circle.norm_coe _), nonsing_inv_eq_ringInverse]
      exact (Real.le_toNNReal_iff_coe_le hG0).2 hN0
  -- the weight on the blocks
  have hωK : ∀ a a' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β a'.1.1 → (ω a a' : ℝ) ≤ K₀ := fun a a' h ↦ by
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_le_of_block_eq hp hβ h) hα0
  have hK₀0 : 0 ≤ K₀ := (Real.exp_pos _).le
  -- the row-restricted perturbations
  have hVD : ∀ k, weightedRowNorm ω (rowRestrict (Sk k) (F - Dk k)) ≤ (CV * δ).toNNReal :=
    weightedRowNorm_rowRestrict_levelZeroDiracAt_sub_le γ w ρ hγ hγγ Mm hα0 ℓ hβT Γ hbL y u φL g
      hδ hsc0 hNK hsc hu hφL
  have hvG : (CV * δ).toNNReal * (G₀ * (1 + |y|)⁻¹).toNNReal ≤ 1 / 2 := by
    rw [← Real.toNNReal_mul (by positivity), ← Real.toNNReal_one, ← Real.toNNReal_ofNat 2,
      ← Real.toNNReal_div zero_le_one]
    refine Real.toNNReal_le_toNNReal ?_
    have hy1 : (1 + |y|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg y])
    calc CV * δ * (G₀ * (1 + |y|)⁻¹) ≤ CV * δ * (G₀ * 1) := by
          gcongr
      _ = CV * δ * G₀ := by ring
      _ ≤ 1 / 2 := hsmall
  -- the commutators
  have hc : ∀ k, weightedRowNorm ω ⁅cutoffDiagonal (f k), F⁆ ≤ (CC / sc).toNNReal := fun k ↦
    weightedRowNorm_lie_cutoffDiagonal_levelZeroDiracAt_le γ w ρ hp hγ hγγ Mm hα0 ℓ hβT Γ hbL y
      u φL hcu hcφ hsc0 k
  -- the range of `F`
  have hsupp : ∀ a e, F a e ≠ 0 → ZMod.torusSupDist a.1.1 e.1.1 ≤ ℓ := fun a e hae ↦
    torusSupDist_le_of_levelZeroDiracAt_ne_zero hp γ w ρ Mm u Γ
      (Nat.one_le_iff_ne_zero.2 (NeZero.ne ℓ)) hβ φL bL y hae
  -- finite overlap
  have hcount : ∀ a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧ ∀ k ∉ S, ∀ y,
        ZMod.torusSupDist a.1.1 y ≤ ℓ → cosCubePartition sc k y = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := exists_card_le_cosCubePartition_eq_zero hNK hsc0 hK a.1.1 hR4
    refine ⟨S, by simpa using hS, fun k hk y hy ↦ hS0 k hk y fun μ ↦ ?_⟩
    exact_mod_cast ZMod.torusSupDist_le_iff.1 hy μ
  have hNP : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, f k a = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    exact ⟨S, hS, fun k hk ↦ hS0 k hk a.1.1 (by rw [ZMod.torusSupDist_self]; exact Nat.zero_le _)⟩
  have hNT : ∀ a, ∃ S : Finset (Fin (n + 1) → ZMod K), S.card ≤ 2 ^ (n + 1) ∧
      ∀ k ∉ S, ∀ e, ⁅cutoffDiagonal (f k), F⁆ a e = 0 := fun a ↦ by
    obtain ⟨S, hS, hS0⟩ := hcount a
    refine ⟨S, hS, fun k hk e ↦ ?_⟩
    rw [cutoffDiagonal, lie_diagonal_apply]
    by_cases hae : F a e = 0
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
  have hy1 : (1 + |y|)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg y])
  have hrq' : r.toNNReal ^ Kc * ((2 ^ (n + 1) : ℕ) * ((CC / sc).toNNReal *
      (2 * (G₀ * (1 + |y|)⁻¹).toNNReal))) ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ (by positivity),
      Real.coe_toNNReal _ hG0]
    have hCC0 : 0 ≤ CC := by positivity
    calc r ^ Kc * (2 ^ (n + 1) * (CC / sc * (2 * (G₀ * (1 + |y|)⁻¹))))
        ≤ r ^ Kc * (2 ^ (n + 1) * (CC / sc * (2 * (G₀ * 1)))) := by gcongr
      _ = (2 ^ (n + 3) * r ^ Kc * CC * G₀) / sc / 2 := by field_simp; ring
      _ ≤ sc / sc / 2 := by gcongr
      _ = 1 / 2 := by rw [div_self hscR.ne']
  -- the charts
  have hS : ∀ k a, f k a ≠ 0 → ∃ x ∈ Sa k, π k x = some a := fun k a ha ↦
    exists_mem_chartRows_cornerChart_eq_some hNK
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
      (R := 0) (window_three_mul_div_two hdvd hodd (R := 0)
        (by have := Nat.pos_of_ne_zero (NeZero.ne ℓ); omega)) ha
  have hπ : ∀ k x y a b, π k x = some a → π k y = some b → ω a b ≤ ω' x y :=
    fun k x y a b hx hy ↦ expWeight_le_of_cornerChart hα0 hx hy
  -- the local operators are within `C_V δ` of the references of the pure gauges
  have hV : ∀ k, weightedRowNorm ω'
      (levelZeroLocalOperator γ w ρ p β ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc u φL y k -
        levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
          (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
            (fun v ↦ Circle.toUnits (g k v.1)) y k) ≤
        (CV * δ).toNNReal := fun k ↦
    weightedRowNorm_levelZeroLocalOperator_sub_le γ w ρ hβT hγ hγγ Mm Γ hbL.le y hNK hdvd
      (chartBounds_three_mul_div_two hdvd hodd).1 (chartBounds_three_mul_div_two hdvd hodd).2
      ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3)
      (by have := two_mul_mul_three_mul_div_two_add_one hdvd hodd; omega)
      (by
        have := window_three_mul_div_two hdvd hodd (R := 0)
          (by have := Nat.pos_of_ne_zero (NeZero.ne ℓ); omega)
        omega) hα0 u φL (g k) hδ
      (hu k) (hφL k) (hVD k)
      (le_of_eq_of_le (by rw [hCVdef, hK₀def, hcwdef]; ring) (Real.le_coe_toNNReal _))
  obtain ⟨hloc, hAS, hPm, hTm⟩ := parametrix_of_localOfRef_chart hωm hωd hω'0 hω'm f
    (fun k a ↦ cosCubePartition_nonneg sc k a.1.1) (fun k a ↦ cosCubePartition_le_one sc k a.1.1)
    (fun a ↦ sum_cosCubePartition_sq_eq_one hNK hsc0 hK a.1.1) F π hπ
    (fun k ↦ levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc u φL y k) Sa hS
    (fun k ↦ levelZeroReference γ w ρ ℓ Mm Γ bL (3 * (sc / ℓ) / 2) sc
        (fun b ↦ (gaugeLinkField (ZMod.torusCast N) (g k) b : ℂ))
      (fun v ↦ Circle.toUnits (g k v.1)) y k) hBU hBG hV hvG hc hNP hNT
  obtain ⟨hU, hsumm, hbound, hsum⟩ := polymerKernel_of_parametrix hω0 hωm hAS hPm hTm
    (supp := fun ω' ↦ X' (ω'.2 0) ∪ walkSupport X' ω'.2) hsuppω hr' hrq'
  refine ⟨hU, hsumm, fun Z ↦ ?_, hsum, fun k ↦ (hloc k).1, ?_, ?_⟩
  · refine (NNReal.coe_le_coe.2 (hbound Z)).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hr0, Real.coe_toNNReal _ hG0]
    ring
  · refine (NNReal.coe_le_coe.2 hPm).trans (le_of_eq ?_)
    push_cast
    rw [Real.coe_toNNReal _ hG0]
    ring
  · have h := (hTm.trans (le_mul_of_one_le_left zero_le (one_le_pow₀ hr'))).trans hrq'
    exact_mod_cast h

end WalkSpec

/-! ### Measurability and locality in the resolvent parameter -/

section MeasurableZero

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (J sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

omit [Fintype s] [NeZero N] in
theorem continuous_levelZeroDiracAt
    (P : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) :
    Continuous fun y ↦ levelZeroDiracAt p γ w ρ M u Γ P bL y := by
  unfold levelZeroDiracAt
  exact continuous_const.add
    ((Complex.continuous_ofReal.mul continuous_const).smul continuous_const)

theorem continuous_levelZeroLocalOperator (k : Fin (n + 1) → ZMod K) :
    Continuous fun y ↦ levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u φL y k := by
  have hR : Continuous fun y ↦ levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k :=
    continuous_levelZeroDiracAt γ w ρ (ZMod.torusCast (chartSide ℓ J)) M Γ bL
      (chartFoldLinkField (ZMod.torusCast N) ℓ J sc k u) _
  have hF : Continuous fun y ↦ (cornerChart (s := s) (N := N) ℓ J sc k).toMatrix *
      levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y *
        (cornerChart (s := s) (N := N) ℓ J sc k).symm.toMatrix :=
    (continuous_const.matrix_mul (continuous_levelZeroDiracAt γ w ρ p M Γ bL u _)).matrix_mul
      continuous_const
  unfold levelZeroLocalOperator localOfRef
  simp only [rowRestrict_eq_diagonal_mul]
  exact hR.add (continuous_const.mul (hF.sub hR))

theorem measurable_levelZeroPiece (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y k := by
  unfold levelZeroPiece chartInverse
  exact (measurable_const.matrix_mul ((measurable_const.matrix_mul
    (continuous_levelZeroLocalOperator γ w ρ p β ℓ M Γ bL _ sc u φL
      k).measurable.matrix_ringInverse).matrix_mul measurable_const)).matrix_mul measurable_const

theorem measurable_levelZeroDefect (k : Fin (n + 1) → ZMod K) :
    Measurable fun y ↦ levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y k := by
  unfold levelZeroDefect chartInverse
  have hF := continuous_levelZeroDiracAt γ w ρ p M Γ bL u (blockMeanUnits (fun v ↦ β v.1) φL)
  have hlie : Continuous fun y ↦ ⁅cutoffMatrix (s := s) (N := N) sc k,
      levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y⁆ := by
    simp only [Ring.lie_def]
    exact (continuous_const.mul hF).sub (hF.mul continuous_const)
  exact (hlie.measurable.matrix_mul ((measurable_const.matrix_mul
    (continuous_levelZeroLocalOperator γ w ρ p β ℓ M Γ bL _ sc u φL
      k).measurable.matrix_ringInverse).matrix_mul measurable_const)).matrix_mul measurable_const

/-- **The level-zero propagators live on their rows**: a nonzero entry of `S_{0,y}(Z)` lies in a
row of `blockedRowSupport sc X' Z`. -/
theorem mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero [NeZero K]
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (y : ℝ) {i j : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (h : levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z y i j ≠ 0) :
    i ∈ blockedRowSupport (s := s) sc X' Z := by
  obtain ⟨k, hk, hc⟩ := (exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
    (sc := sc) (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k))
    (A := levelZeroDiracAt p γ w ρ M u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y) X' Z h).1
  classical
  simp only [blockedRowSupport, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨k, hk, hc⟩

end MeasurableZero

/-! ### Holomorphy in the complex data -/

section HolomorphicZero

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (sc : ℕ) {U : Set ℂ}
  {u : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
  {φL : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}

/-- **The level-zero polymer propagators are holomorphic in the complex data**: along a curve
`t ↦ (z(t), φ_L(t))` of nowhere vanishing link fields and unit block phases with holomorphic
entries on the open set `U`, with invertible local operators and majorants of the local pieces
and defects bounded by `C` and `q < 1` uniformly on `U` (the local conjuncts of
`exists_levelZeroPolymerKernel_spec`), every entry of every `S_{0,y}(Z)(t)` is holomorphic on
`U`. -/
theorem differentiableOn_levelZeroPolymerKernel_apply [NeZero K] (hU : IsOpen U)
    (hu : ∀ l, DifferentiableOn ℂ (fun t ↦ u t l) U) (hu0 : ∀ t ∈ U, ∀ l, u t l ≠ 0)
    (hφL : ∀ v, DifferentiableOn ℂ (fun t ↦ (φL t v : ℂ)) U) (y : ℝ)
    (hloc : ∀ t ∈ U, ∀ k : Fin (n + 1) → ZMod K, IsUnit (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL
      (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k))
    {ω : (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) →
      (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) → ℝ≥0}
    (hω0 : ∀ i j, ω i j ≠ 0) (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {C q : ℝ≥0}
    (hP : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ C)
    (hT : ∀ t ∈ U, weightedRowNorm ω
      (∑ k : Fin (n + 1) → ZMod K,
        (levelZeroDefect γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ q)
    (hq : q < 1) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    DifferentiableOn ℂ
      (fun t ↦ levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc (u t) (φL t) X' Z y a b) U := by
  have hcst : ∀ {l m : Type _} (A : Matrix l m ℂ) i j,
      DifferentiableOn ℂ (fun _ : ℂ ↦ A i j) U := fun A i j ↦ differentiableOn_const _
  have hcst' := @hcst
  -- the operator and the references are holomorphic
  have hF : ∀ i j, DifferentiableOn ℂ (fun t ↦ levelZeroDiracAt p γ w ρ M (u t) Γ
      (blockMeanUnits (fun v ↦ β v.1) (φL t)) bL y i j) U :=
    differentiableOn_levelZeroDiracAt_apply p γ w ρ M hu hu0 Γ
      (fun i j ↦ differentiableOn_blockMeanUnits_apply _ hφL i j) bL y
  have hR : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroReference γ w ρ ℓ M Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k i j) U :=
    fun k ↦ differentiableOn_levelZeroDiracAt_apply (ZMod.torusCast _) γ w ρ M
      (differentiableOn_chartFoldLinkField_apply _ _ _ _ _ hu hu0)
      (fun t ht ↦ chartFoldLinkField_ne_zero _ _ _ _ _ (hu0 t ht)) Γ
      (fun i j ↦ differentiableOn_blockMeanUnits_apply _ (fun _ ↦ hφL _) i j) bL y
  -- the local operators are holomorphic, hence so are their inverses
  have hL : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k i j) U :=
    fun k i j ↦ by
    simp only [levelZeroLocalOperator, localOfRef, Matrix.add_apply, rowRestrict_apply,
      Matrix.sub_apply]
    refine (hR k i j).add ?_
    split_ifs
    · exact (differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst' _) hF i j)
        (hcst' _) i j).sub (hR k i j)
    · exact differentiableOn_const _
  have hG : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦ chartInverse
      (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperator γ w ρ p β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc (u t) (φL t) y k) i j) U :=
    fun k i j ↦ by
    simp only [chartInverse]
    exact differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (hcst _)
      (differentiableOn_ringInverse_apply (hL k) fun t ht ↦ hloc t ht k) i j) (hcst _) i j
  have hPd : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k i j) U :=
    fun k i j ↦ differentiableOn_mul_apply
      (fun i j ↦ differentiableOn_mul_apply (hcst _) (hG k) i j) (hcst _) i j
  have hTd : ∀ (k : Fin (n + 1) → ZMod K) i j, DifferentiableOn ℂ (fun t ↦
      levelZeroDefect γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k i j) U := by
    intro k i j
    refine differentiableOn_mul_apply (fun i j ↦ differentiableOn_mul_apply (fun i j ↦ ?_) (hG k)
      i j) (hcst _) i j
    simp only [Ring.lie_def, Matrix.sub_apply]
    exact (differentiableOn_mul_apply (hcst _) hF i j).sub
      (differentiableOn_mul_apply hF (hcst _) i j)
  have hP1 : ∀ t ∈ U, weightedRowNorm ω (∑ k : Fin (n + 1) → ZMod K,
      ((1 : Matrix (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
        (((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) ℂ) *
      levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y k).map (‖·‖)) ≤ C :=
    fun t ht ↦ by simpa only [Matrix.one_mul] using hP t ht
  exact differentiableOn_polymerKernel_apply (D := fun _ ↦ 1)
    (P := fun t ↦ levelZeroPiece γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y)
    (T := fun t ↦ levelZeroDefect γ w ρ p β ℓ M Γ bL sc (u t) (φL t) y)
    hU hω0 hωm _ (fun i j ↦ differentiableOn_const _) hPd hTd hP1 hT hq Z a b

end HolomorphicZero

/-! ### The level-zero local determinant -/

section DeterminantZero

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Input of `exists_chargeCeiling_levelZero_localDeterminantZero`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 at the first level, at nonzero connection
(data-level;
NOT the source statement): with the level-zero
polymer propagators `S_{0,y}(Z, A)` of `exists_levelZeroPolymerKernel_spec` (same constants,
uniform in `γ₅`, and hypotheses) and `F₀ = D_z + b_L Π_L` at complex data,

* on four-component spinors with `det γ₅ = 1`, `exp (∑_Z Ẽ₀(Z)) = det F₀`
  (determinant-integral-level-zero, `exp_sum_localDeterminantZero_eq_det`);
* for entry bounds `R` of `F₀` and `g` of `γ₅`, `|Ẽ₀(Z)| ≤ (R + g) T_Z log 2` with
  `T_Z = #rows(Z) · 2^(n+3) r^{K_c} G₀ r^{-#Z}` (local-determinant-bound, `k = 0`,
  `norm_localDeterminantZero_le`);
* both integrals defining `Ẽ₀(Z)` converge absolutely: `y⁻¹ Tr [F₀ S_{0,y}(Z)]` is integrable on
  `(1, ∞)` and `Tr [γ₅ S_{0,y}(Z)]` on `(0, 1]` (QED3.tex 31a47c5 l.8281–8282,
  `integrableOn_localDeterminantZero_integrand`, `norm_trace_mul_le_of_sum_le`);
* the propagators keep the bound `N(S_{0,y}(Z)) ≤ 2^(n+3) r^{K_c} G₀ (1 + |y|)⁻¹ r^{-#Z}` of
  `exists_levelZeroPolymerKernel_spec` in the `e^{α d}`-weighted row norm (`α > 0` uniform; FBM1's
  `C_w (1 + y)⁻¹` decay, QED3.tex 31a47c5 l.7536–7538);
* along a holomorphic curve `t ↦ (z(t), φ_L(t))` of nowhere vanishing link fields and unit block
  phases on an open `U`, every point of which satisfies the hypotheses above (for some pure gauge
  `g` and `δ`), every `Ẽ₀(Z, ·)` is holomorphic on `U` (analyticity,
  `differentiableOn_localDeterminantZero`, `differentiableOn_levelZeroPolymerKernel_apply`),

`rows(Z)` the chamber indices under the cutoffs of the corners of `Z` (`blockedRowSupport`). The
hypothesis `hn : 1 ≤ n` holds at the source dimension `n = 2`. -/
theorem exists_levelZero_localDeterminantZero (hn : 1 ≤ n) (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (ℓ : ℕ) [NeZero ℓ] {bL : ℝ} (hbL : 0 < bL) {c : ℝ} (hc : 0 ≤ c) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ α > 0, ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ {B : Type*} [DecidableEq B] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) → ∀ (β : (Fin (n + 1) → ZMod N) → B),
      IsTorusBlocks ℓ β → ∀ m : ℝ, 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → ℓ ∣ sc → Odd (sc / ℓ) → 3 * sc + ℓ ≤ N →
      4 * ℓ < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * CC * G₀ ≤ sc →
      (∀ (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
        (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        ‖u (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
          ‖(u (linkEquiv (x, μ)))⁻¹ -
            ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) →
      (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
          ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) →
      (∀ x, ‖bondPhaseC p u x (Fin.last (n + 1))‖ ≤ c) →
      (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL v)⁻¹ : ℂˣ) : ℂ) * φL v'‖ ≤ c) →
      CV * δ * G₀ ≤ 1 / 2 →
      (Fintype.card s = 4 → Γ.det = 1 →
        Complex.exp (∑ Z : Finset κ', localDeterminantZero
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z)) =
        (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
          (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL).det) ∧
      (∀ R g' : ℝ, 0 ≤ R → 0 ≤ g' →
      (∀ i j, ‖(chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
        (bL : ℂ) • blockMeanUnits (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) i j‖ ≤ R) →
      (∀ i j, ‖((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
        ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) i j‖ ≤ g') →
      ∀ Z : Finset κ', ‖localDeterminantZero
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z)‖ ≤
        (R + g') * (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
          (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z)) * Real.log 2) ∧
      (∀ Z : Finset κ', MeasureTheory.IntegrableOn (fun y : ℝ ↦ (y : ℂ)⁻¹ *
          ((chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) u +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) φL) *
          levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z y).trace)
          (Set.Ioi 1) ∧
        IntervalIntegrable (fun y : ℝ ↦ (((1 : Matrix ((Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1))) ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) *
          levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z y).trace)
          MeasureTheory.volume 0 1) ∧
      ∀ (Z : Finset κ') (y : ℝ), (weightedRowNorm (expWeight α
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc u φL X' Z y) : ℝ) ≤
        2 ^ (n + 3) * r ^ Kc * G₀ * (1 + |y|)⁻¹ / r ^ #Z) ∧
      ∀ U : Set ℂ, IsOpen U →
      ∀ (u : ℂ → CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (φL : ℂ → (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ),
      (∀ l, DifferentiableOn ℂ (fun t ↦ u t l) U) → (∀ t ∈ U, ∀ l, u t l ≠ 0) →
      (∀ v, DifferentiableOn ℂ (fun t ↦ (φL t v : ℂ)) U) →
      (∀ t ∈ U, ∃ (g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle) (δ : ℝ),
        0 ≤ δ ∧
        (∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
          ‖u t (linkEquiv (x, μ)) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ ∧
            ‖(u t (linkEquiv (x, μ)))⁻¹ -
              ((gaugeLinkField p (g k) (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) ∧
        (∀ k, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
          v.1 ∈ cubeSites sc K (cubeNeighbours k) → v'.1 ∈ cubeSites sc K (cubeNeighbours k) →
            ‖(((φL t v)⁻¹ : ℂˣ) : ℂ) * φL t v' - starRingEnd ℂ (g k v.1) * g k v'.1‖ ≤ 2 * δ) ∧
        CV * δ * G₀ ≤ 1 / 2) →
      (∀ t ∈ U, ∀ x, ‖bondPhaseC p (u t) x (Fin.last (n + 1))‖ ≤ c) →
      (∀ t ∈ U, ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
        ‖(((φL t v)⁻¹ : ℂˣ) : ℂ) * φL t v'‖ ≤ c) →
      ∀ Z : Finset κ', DifferentiableOn ℂ (fun t ↦ localDeterminantZero
          (chamberDiracC p γ w ρ (m + ρ / 2 * ∑ i, w i) (u t) +
            (bL : ℂ) • blockMeanUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) (φL t)) (1 ⊗ₖ Γ)
          (levelZeroPolymerKernel γ w ρ p β ℓ (m + ρ / 2 * ∑ i, w i) Γ bL sc (u t) (φL t) X' Z))
        U := by
  obtain ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, hspec⟩ := exists_levelZeroPolymerKernel_spec γ w ρ hn hγ
    hγγ hρ hw0 ℓ hbL hc
  refine ⟨G₀, hG₀, α, hα, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti {B} _ N _ p hp β hβ m hm sc K _
    hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr hM ↦ ⟨fun u φL g δ hδ hu hφL hcu hcφ hsmall ↦ ?_,
      fun U hU u φL hu hu0 hφ hsm hcu hcφ Z ↦ ?_⟩⟩
  · have hy := hspec Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr
      hM u φL g δ hδ hu hφL hcu hcφ hsmall
    set Mm := m + ρ / 2 * ∑ i, w i with hMm
    set F₀ := chamberDiracC p γ w ρ Mm u + (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL
      with hF₀def
    set S := ((1 : Matrix ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)))
      ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) ℂ) ⊗ₖ Γ) with hSdef
    have hFy : ∀ y : ℝ, F₀ + ((y : ℂ) * Complex.I) • S =
        levelZeroDiracAt p γ w ρ Mm u Γ (blockMeanUnits (fun v ↦ β v.1) φL) bL y := fun y ↦ rfl
    set G := fun Z y ↦ levelZeroPolymerKernel γ w ρ p β ℓ Mm Γ bL sc u φL X' Z y with hGdef
    have hGm : ∀ Z, Measurable (G Z) := fun Z ↦
      measurable_polymerKernel _ 1 (measurable_levelZeroPiece γ w ρ p β ℓ Mm Γ bL sc u φL)
        (measurable_levelZeroDefect γ w ρ p β ℓ Mm Γ bL sc u φL) Z fun y ↦ (hy y).2.1 Z
    have hα0 : 0 ≤ α := hα.le
    have hw1 : ∀ i j, 1 ≤ expWeight α
        (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1) i j := fun i j ↦
      one_le_expWeight hα0 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    set T : Finset κ' → ℝ := fun Z ↦ #(blockedRowSupport (s := s) (N := N) sc X' Z) *
      (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z) with hTdef
    have hT : ∀ Z, ∀ y : ℝ, 0 < y → ∑ i, ∑ j, ‖G Z y i j‖ ≤ T Z * (1 + y)⁻¹ := fun Z y hy0 ↦ by
      refine (sum_sum_norm_le_card_mul_weightedRowNorm hw1 _ fun i j h ↦
        mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero γ w ρ p β ℓ Mm Γ bL sc u φL
          X' Z y h).trans ?_
      refine (mul_le_mul_of_nonneg_left ((hy y).2.2.1 Z) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
      rw [abs_of_pos hy0, hTdef]
      ring
    have hU : ∀ y : ℝ, 0 ≤ y → (F₀ + ((y : ℂ) * Complex.I) • S).det ≠ 0 := fun y _ ↦ by
      rw [hFy]
      exact ((isUnit_iff_isUnit_det _).1 (hy y).1).ne_zero
    have hsum : ∀ y : ℝ, 0 < y → ∑ Z ∈ (Finset.univ : Finset (Finset κ')), G Z y =
        (F₀ + ((y : ℂ) * Complex.I) • S)⁻¹ := fun y _ ↦ by
      rw [hFy, nonsing_inv_eq_ringInverse]
      exact (hy y).2.2.2.1
    have hFR : ∀ i j, ‖F₀ i j‖ ≤ ∑ i, ∑ j, ‖F₀ i j‖ := fun i j ↦
      (Finset.single_le_sum (f := fun j ↦ ‖F₀ i j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖F₀ i j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    have hSg : ∀ i j, ‖S i j‖ ≤ ∑ i, ∑ j, ‖S i j‖ := fun i j ↦
      (Finset.single_le_sum (f := fun j ↦ ‖S i j‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i ↦ ∑ j, ‖S i j‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
    have hF0 : 0 ≤ ∑ i, ∑ j, ‖F₀ i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hS0 : 0 ≤ ∑ i, ∑ j, ‖S i j‖ :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨fun hs hΓdet ↦ ?_, fun R g' hR hg' hF hS Z ↦ ?_, fun Z ↦
      ⟨(integrableOn_localDeterminantZero_integrand hFR (hGm Z) (hT Z) hF0).1, ?_⟩,
      fun Z y ↦ (hy y).2.2.1 Z⟩
    · exact exp_sum_localDeterminantZero_eq_det hs hΓΓ hΓdet hU hF0 hS0 hFR hSg
        Finset.univ hsum (fun Z _ ↦ hGm Z) T (fun Z _ ↦ hT Z)
    · exact norm_localDeterminantZero_le hR hg' hF hS (hGm Z) (hT Z)
    · -- the second integrand is dominated by `g T_Z (1 + y)⁻¹` on `(0, 1]`
      refine IntervalIntegrable.mono_fun' (g := fun y ↦ (∑ i, ∑ j, ‖S i j‖) * T Z * (1 + y)⁻¹)
        ((continuousOn_const.mul ((continuousOn_const.add continuousOn_id).inv₀ fun y hy ↦ by
          rw [Set.uIcc_of_le zero_le_one] at hy
          change (1 : ℝ) + y ≠ 0
          linarith [hy.1])).intervalIntegrable)
        (measurable_const.matrix_mul (hGm Z)).matrix_trace.aestronglyMeasurable ?_
      rw [Set.uIoc_of_le zero_le_one]
      exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall
        fun y hy ↦ norm_trace_mul_le_of_sum_le hSg hS0 (hT Z) hy.1)
  · set Mm := m + ρ / 2 * ∑ i, w i with hMm
    have hα0 : 0 ≤ α := hα.le
    set ω := expWeight α
      (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) with hωdef
    have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
    have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
      expWeight_le_mul hα0 fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
    have hw1 : ∀ i j, 1 ≤ ω i j := fun i j ↦
      one_le_expWeight hα0 (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    choose g δ hδ hug hφg hsmg using hsm
    have hy := fun (t : ℂ) (ht : t ∈ U) (y : ℝ) ↦ hspec Γ hΓ hΓΓ hanti N p hp β hβ m hm sc K hNK
      hdvd hodd hN3 hsc κ' X' Kc hX' r hr hM (u t) (φL t) (g t ht) (δ t ht) (hδ t ht) (hug t ht)
      (hφg t ht) (hcu t ht) (hcφ t ht) (hsmg t ht) y
    refine differentiableOn_localDeterminantZero
      (T := #(blockedRowSupport (s := s) (N := N) sc X' Z) * (2 ^ (n + 3) * r ^ Kc * G₀ / r ^ #Z))
      hU _ (fun i j ↦ ?_) (fun y _ i j ↦ ?_) (fun t ht ↦ ?_) (fun t ht y hy0 ↦ ?_)
    · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (differentiableOn_chamberDiracC_apply p γ w ρ Mm hu hu0 i j).add
        ((differentiableOn_const _).mul (differentiableOn_blockMeanUnits_apply _ hφ i j))
    · exact differentiableOn_levelZeroPolymerKernel_apply γ w ρ p β ℓ Mm Γ bL sc hU hu hu0 hφ y
        (fun t ht ↦ (hy t ht y).2.2.2.2.1) hω0 hωm
        (C := (2 ^ (n + 2) * G₀ * (1 + |y|)⁻¹).toNNReal) (q := 1 / 2)
        (fun t ht ↦ (Real.le_toNNReal_iff_coe_le (by positivity)).2 (hy t ht y).2.2.2.2.2.1)
        (fun t ht ↦ by exact_mod_cast (hy t ht y).2.2.2.2.2.2) (by norm_num) X' Z i j
    · exact measurable_polymerKernel _ 1
        (measurable_levelZeroPiece γ w ρ p β ℓ Mm Γ bL sc (u t) (φL t))
        (measurable_levelZeroDefect γ w ρ p β ℓ Mm Γ bL sc (u t) (φL t)) Z fun y ↦ (hy t ht y).2.1 Z
    · refine (sum_sum_norm_le_card_mul_weightedRowNorm hw1 _ fun i j h ↦
        mem_blockedRowSupport_of_levelZeroPolymerKernel_apply_ne_zero γ w ρ p β ℓ Mm Γ bL sc
          (u t) (φL t) X' Z y h).trans ?_
      refine (mul_le_mul_of_nonneg_left ((hy t ht y).2.2.1 Z) (Nat.cast_nonneg _)).trans
        (le_of_eq ?_)
      rw [abs_of_pos hy0]
      ring

end DeterminantZero

/-! ### `U(1)` data -/

section CircleData

variable {n N : ℕ} {B : Type*}

/-- **`U(1)` data satisfy the hypotheses at complex data** (the witness of the hypotheses of
`exists_levelZeroPolymerKernel_spec` and `exists_levelZero_localDeterminantZero` at `c = 1`): a
`U(1)` link field within `δ` of the pure gauge `g` on a set of sites `W` is within `δ` of it with
its inverse there; `U(1)` phases within `δ` of `g` up to block-constant `U(1)` phases have block
ratios within `2δ` of those of `g` on `W`; and the external bond phases and the block phase
ratios have modulus one. -/
theorem norm_sub_le_of_coe_levelZeroData (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (β : (Fin (n + 1) → ZMod N) → B) (W : Set (Fin (n + 1) → ZMod N))
    (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle)
    (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle)
    (g : (Fin (n + 1) → ZMod N) → Circle) {δ : ℝ}
    (hu : ∀ x μ, x ∈ W →
      ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p g (linkEquiv (x, μ))‖ ≤ δ)
    (hφL : ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ W → ‖(φL v : ℂ) - (g v.1 * cL (β v.1) : Circle)‖ ≤ δ) :
    (∀ x μ, x ∈ W →
      ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p g (linkEquiv (x, μ))‖ ≤ δ ∧
        ‖((u (linkEquiv (x, μ)) : ℂ))⁻¹ -
          ((gaugeLinkField p g (linkEquiv (x, μ)) : Circle) : ℂ)⁻¹‖ ≤ δ) ∧
    (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      v.1 ∈ W → v'.1 ∈ W →
        ‖(((Circle.toUnits (φL v))⁻¹ : ℂˣ) : ℂ) * Circle.toUnits (φL v') -
          starRingEnd ℂ (g v.1) * g v'.1‖ ≤ 2 * δ) ∧
    (∀ x, ‖bondPhaseC p (fun b ↦ (u b : ℂ)) x (Fin.last (n + 1))‖ ≤ 1) ∧
    (∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      ‖(((Circle.toUnits (φL v))⁻¹ : ℂˣ) : ℂ) * Circle.toUnits (φL v')‖ ≤ 1) := by
  obtain ⟨cL, hcL⟩ := hφL
  refine ⟨fun x μ hx ↦ ⟨hu x μ hx, ?_⟩, fun v v' hvv hv hv' ↦ ?_, fun x ↦ ?_, fun v v' ↦ ?_⟩
  · rw [← Circle.coe_inv, ← Circle.coe_inv, Circle.coe_inv_eq_conj, Circle.coe_inv_eq_conj,
      ← map_sub, RCLike.norm_conj]
    exact hu x μ hx
  · have hc : starRingEnd ℂ (g v.1) * g v'.1 = starRingEnd ℂ ((g v.1 * cL (β v.1) : Circle) : ℂ) *
        ((g v'.1 * cL (β v'.1) : Circle) : ℂ) := by
      rw [← hvv, Circle.coe_mul, Circle.coe_mul, map_mul]
      have h1 : starRingEnd ℂ (cL (β v.1) : ℂ) * (cL (β v.1) : ℂ) = 1 := by
        rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
      linear_combination (-(starRingEnd ℂ (g v.1 : ℂ) * (g v'.1 : ℂ))) * h1
    rw [coe_toUnits_inv, coe_toUnits, hc]
    have e : ∀ a a' b b' : ℂ, starRingEnd ℂ a * a' - starRingEnd ℂ b * b' =
        starRingEnd ℂ a * (a' - b') + starRingEnd ℂ (a - b) * b' := fun a a' b b' ↦ by
      rw [map_sub]
      ring
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, Circle.norm_coe, Circle.norm_coe,
      one_mul, mul_one, two_mul]
    exact add_le_add (hcL v' hv') (hcL v hv)
  · rw [bondPhaseC_coe, Circle.norm_coe]
  · rw [coe_toUnits_inv, coe_toUnits, norm_mul, RCLike.norm_conj, Circle.norm_coe,
      Circle.norm_coe, one_mul]

end CircleData


/-! ### Volume independence of the level-zero local operators -/

section Volume

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s] {ℓ J sc : ℕ} [NeZero ℓ]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N₁ N₂ K₁ K₂ : ℕ} [NeZero N₁] [NeZero N₂] {k₁ : Fin (n + 1) → ZMod K₁}
  {k₂ : Fin (n + 1) → ZMod K₂}

omit [Fintype s] [NeZero N₁] [NeZero N₂] in
/-- **The reference of a corner reads the data only over its chamber**: two tori of sides
`N₁ ≥ 2 s` (and `N₂`) whose link fields and phases agree along the charts of two corners on the
chamber have the same reference. -/
theorem levelZeroReference_eq_of_chart (h₁ : 2 * (ℓ * (J + 1)) ≤ N₁) (M : ℝ)
    (Γ : Matrix s s ℂ) (bL y : ℝ)
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ z ∈ chartWindow N₁ ℓ J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, μ)))
    (hφL : ∀ z ∈ chartWindow N₁ ℓ J, ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, σ)) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc u₁ φL₁ y k₁ =
      levelZeroReference γ w ρ ℓ M Γ bL J sc u₂ φL₂ y k₂ := by
  have hN : chartWidth ℓ J ≤ N₁ := by
    have := chartWidth_add_eq ℓ J; omega
  have hF : ∀ z, chartFold ℓ J z ∈ chartWindow (n := n) N₁ ℓ J :=
    fun z ↦ chartFold_mem_chartWindow hN z
  rw [levelZeroReference, levelZeroReference,
    chartFoldLinkField_congr fun z μ ↦ hu _ (hF z) μ]
  congr 2
  funext v
  exact hφL _ (hF v.1) v.2

/-- **The level-zero local operator depends only on the data along its chart**: under the
hypotheses of `levelZeroReference_eq_of_chart`, for `2 s ≤ N₁, N₂`, if the rows of the two
operators `F_y(A)` over the cutoff agree along the charts on the window, the two local operators
are equal. -/
theorem levelZeroLocalOperator_eq_of_chart (h₁ : 2 * (ℓ * (J + 1)) ≤ N₁)
    (h₂ : 2 * (ℓ * (J + 1)) ≤ N₂) (hk : ∀ ν, sc * (k₁ ν).val % ℓ = sc * (k₂ ν).val % ℓ) (M : ℝ)
    (Γ : Matrix s s ℂ) (bL y : ℝ)
    {p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₁)}
    {p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₂)} {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ z ∈ chartWindow N₁ ℓ J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, μ)))
    (hφL : ∀ z ∈ chartWindow N₁ ℓ J, ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, σ))
    (hF : ∀ x ∈ chartRows s N₁ ℓ J sc k₁, ∀ z, z.1.1 ∈ chartWindow N₁ ℓ J →
      levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁) bL y
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) z) =
        levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂) bL y
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) z)) :
    levelZeroLocalOperator γ w ρ p₁ β₁ ℓ M Γ bL J sc u₁ φL₁ y k₁ =
      levelZeroLocalOperator γ w ρ p₂ β₂ ℓ M Γ bL J sc u₂ φL₂ y k₂ := by
  have hW : ∀ z : Fin (n + 1) → ZMod (chartSide ℓ J),
      z ∈ chartWindow N₁ ℓ J ↔ z ∈ chartWindow N₂ ℓ J :=
    fun z ↦ mem_chartWindow_iff_of_le (by omega) (by omega) z
  have hrows := chartRows_eq_of_mod_eq s (J := J) (N₁ := N₁) (N₂ := N₂) (by omega) (by omega) hk
  unfold levelZeroLocalOperator localOfRef
  rw [levelZeroReference_eq_of_chart γ w ρ h₁ M Γ bL y hu hφL, hrows]
  congr 1
  ext x z
  rw [rowRestrict_apply, rowRestrict_apply]
  split_ifs with hx
  · rw [Matrix.sub_apply, Matrix.sub_apply, cornerChart, cornerChart,
      PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem
        ((hW _).2 ((mem_chartRows.1 hx).1))),
      PEquiv.toMatrix_mul_mul_toMatrix_symm_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem
        (mem_chartRows.1 hx).1),
      mul_toMatrix_symm_chartPEquiv_apply, mul_toMatrix_symm_chartPEquiv_apply]
    by_cases hz : z.1.1 ∈ chartWindow N₁ ℓ J
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hz),
        ite_eq_left_of_eq_true _ _ (eq_true ((hW _).1 hz)), hF x (by rwa [hrows]) z hz]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hz),
        ite_eq_right_of_eq_false _ _ (eq_false (mt (hW _).2 hz))]
  · rfl

/-- **The level-zero pieces do not depend on the volume** (the level-zero input of CV1
Proposition 5.2): under the hypotheses of `levelZeroLocalOperator_eq_of_chart`, the entries of
`h_k S_k h_k` at two chamber spinors over the window agree along the two charts of their window
`J = ⌊3 (s / ℓ) / 2⌋`. -/
theorem levelZeroPiece_apply_eq_of_chart (hJw : J = 3 * (sc / ℓ) / 2)
    (h₁ : 2 * (ℓ * (J + 1)) ≤ N₁) (h₂ : 2 * (ℓ * (J + 1)) ≤ N₂)
      (hk : ∀ ν, sc * (k₁ ν).val % ℓ = sc * (k₂ ν).val % ℓ)
    (M : ℝ)
    (Γ : Matrix s s ℂ) (bL y : ℝ)
    {p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₁)}
    {p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₂)} {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ z ∈ chartWindow N₁ ℓ J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, μ)))
    (hφL : ∀ z ∈ chartWindow N₁ ℓ J, ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, σ))
    (hF : ∀ x ∈ chartRows s N₁ ℓ J sc k₁, ∀ z, z.1.1 ∈ chartWindow N₁ ℓ J →
      levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁) bL y
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) z) =
        levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂) bL y
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) z))
    {x z : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ ℓ J) (hz : z.1.1 ∈ chartWindow N₁ ℓ J) :
    levelZeroPiece γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ y k₁
        (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) z) =
      levelZeroPiece γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ y k₂
        (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) z) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ t : Fin (n + 1) → ZMod (chartSide ℓ J),
      t ∈ chartWindow N₁ ℓ J → t ∈ chartWindow N₂ ℓ J :=
    fun t ht ↦ (mem_chartWindow_iff_of_le (by omega) (by omega) t).1 ht
  have hcut : ∀ t, t ∈ chartWindow N₁ ℓ J →
      cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ t) =
        cosCubePartition sc k₂ (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ t) := fun t ht ↦ by
    rw [cosCubePartition_chartSite (by omega) ht, cosCubePartition_chartSite (by omega) (hW t ht),
      hoff]
  have hop := levelZeroLocalOperator_eq_of_chart γ w ρ h₁ h₂ hk M Γ bL y hu hφL hF
  subst hJw
  simp only [levelZeroPiece, cutoffMatrix, mul_diagonal, diagonal_mul]
  rw [cornerChart, cornerChart,
    chartInverse_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem hx) (chartPEquiv_apply_of_mem hz),
    chartInverse_apply_of_eq_some _ _ (chartPEquiv_apply_of_mem (hW _ hx))
      (chartPEquiv_apply_of_mem (hW _ hz)), hop]
  simp only [chartIndex]
  rw [hcut _ hx, hcut _ hz]

/-- **The level-zero defects do not depend on the volume** (the level-zero input of CV1
Proposition 5.2): under the hypotheses of `levelZeroLocalOperator_eq_of_chart`, if the entries of
the two operators `F_y(A)` at all chamber spinors over the window agree along the charts, so do
the entries of `⁅h_k, F_y(A)⁆ S_k h_k` at two chamber spinors over the window
`J = ⌊3 (s / ℓ) / 2⌋`. -/
theorem levelZeroDefect_apply_eq_of_chart (hJw : J = 3 * (sc / ℓ) / 2)
    (h₁ : 2 * (ℓ * (J + 1)) ≤ N₁) (h₂ : 2 * (ℓ * (J + 1)) ≤ N₂)
      (hk : ∀ ν, sc * (k₁ ν).val % ℓ = sc * (k₂ ν).val % ℓ)
    (M : ℝ)
    (Γ : Matrix s s ℂ) (bL y : ℝ)
    {p₁ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₁)}
    {p₂ : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N₂)} {B₁ B₂ : Type*} [DecidableEq B₁]
    [DecidableEq B₂] {β₁ : (Fin (n + 1) → ZMod N₁) → B₁} {β₂ : (Fin (n + 1) → ZMod N₂) → B₂}
    {u₁ : CubicalCell (Fin (n + 1) → ZMod N₁) (Fin (n + 1)) 1 → ℂ}
    {u₂ : CubicalCell (Fin (n + 1) → ZMod N₂) (Fin (n + 1)) 1 → ℂ}
    {φL₁ : (Fin (n + 1) → ZMod N₁) × SignedPerm (Fin (n + 1)) → ℂˣ}
    {φL₂ : (Fin (n + 1) → ZMod N₂) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ z ∈ chartWindow N₁ ℓ J, ∀ μ,
      u₁ (linkEquiv (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, μ)) =
        u₂ (linkEquiv (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, μ)))
    (hφL : ∀ z ∈ chartWindow N₁ ℓ J, ∀ σ,
      φL₁ (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ z, σ) =
        φL₂ (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ z, σ))
    (hF : ∀ x z, x.1.1 ∈ chartWindow N₁ ℓ J → z.1.1 ∈ chartWindow N₁ ℓ J →
      levelZeroDiracAt p₁ γ w ρ M u₁ Γ (blockMeanUnits (fun v ↦ β₁ v.1) φL₁) bL y
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) x)
          (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) z) =
        levelZeroDiracAt p₂ γ w ρ M u₂ Γ (blockMeanUnits (fun v ↦ β₂ v.1) φL₂) bL y
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) x)
          (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) z))
    {x z : ((Fin (n + 1) → ZMod (chartSide ℓ J)) × SignedPerm (Fin (n + 1))) × s}
    (hx : x.1.1 ∈ chartWindow N₁ ℓ J) (hz : z.1.1 ∈ chartWindow N₁ ℓ J) :
    levelZeroDefect γ w ρ p₁ β₁ ℓ M Γ bL sc u₁ φL₁ y k₁
        (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) x)
        (chartIndex (chartSite (ZMod.torusCast N₁) ℓ J sc k₁) z) =
      levelZeroDefect γ w ρ p₂ β₂ ℓ M Γ bL sc u₂ φL₂ y k₂
        (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) x)
        (chartIndex (chartSite (ZMod.torusCast N₂) ℓ J sc k₂) z) := by
  have hoff := chartOffset_eq_of_mod_eq (J := J) (sc := sc) hk
  have hW : ∀ t : Fin (n + 1) → ZMod (chartSide ℓ J),
      t ∈ chartWindow N₁ ℓ J ↔ t ∈ chartWindow N₂ ℓ J :=
    fun t ↦ mem_chartWindow_iff_of_le (by omega) (by omega) t
  have hcut : ∀ t, t ∈ chartWindow N₁ ℓ J →
      cosCubePartition sc k₁ (chartSite (ZMod.torusCast N₁) ℓ J sc k₁ t) =
        cosCubePartition sc k₂ (chartSite (ZMod.torusCast N₂) ℓ J sc k₂ t) := fun t ht ↦ by
    rw [cosCubePartition_chartSite (by omega) ht,
      cosCubePartition_chartSite (by omega) ((hW t).1 ht), hoff]
  have hop := levelZeroLocalOperator_eq_of_chart γ w ρ h₁ h₂ hk M Γ bL y hu hφL
    fun x' hx' z' hz' ↦ hF x' z' (mem_chartRows.1 hx').1 hz'
  subst hJw
  simp only [levelZeroDefect, cutoffMatrix, mul_diagonal]
  rw [cornerChart, cornerChart,
    mul_chartInverse_apply_of_eq_some _ _ _ _ (chartPEquiv_apply_of_mem hz),
    mul_chartInverse_apply_of_eq_some _ _ _ _ (chartPEquiv_apply_of_mem ((hW _).1 hz)), hop]
  simp only [chartIndex] at hcut ⊢
  rw [hcut _ hz]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_toMatrix_symm_chartPEquiv_apply, mul_toMatrix_symm_chartPEquiv_apply]
  by_cases ht : t.1.1 ∈ chartWindow N₁ ℓ (3 * (sc / ℓ) / 2)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ht),
      ite_eq_left_of_eq_true _ _ (eq_true ((hW _).1 ht)), lie_diagonal_apply, lie_diagonal_apply]
    have := hF x t hx ht
    simp only [chartIndex] at this ⊢
    rw [this, hcut _ hx, hcut _ ht]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
      ite_eq_right_of_eq_false _ _ (eq_false (mt (hW _).2 ht))]

end Volume

end AffineSignedPerm
