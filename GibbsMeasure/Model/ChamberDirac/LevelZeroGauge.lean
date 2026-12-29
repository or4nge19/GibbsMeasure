/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.LevelZeroPolymer
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain
public import GibbsMeasure.Model.ChamberDirac.WeakenedConnectionLocality

/-!
# Gauge invariance of the level-zero local determinant terms

FBM1 Proposition 6.1 at `k = 0` (QED3.tex 31a47c5 `prop:local-determinant-expansion`
l.8280–8289, "gauge transformations conjugate each product under the trace"): the level-zero term
`Ẽ₀(Z, A) = ∫₁^∞ (dy / y) Tr [F₀ S_{0,y}(Z)] - i ∫₀¹ Tr [γ₅ S_{0,y}(Z)] dy` of a connection `A`
(`localDeterminantZero` of `F₀(A) = D_A + μ + b_L P_L(A)` and the level-zero polymer propagators
`levelZeroPolymerKernel`) is invariant under real gauge transformations `A ↦ A - dλ`.

* `blockMeanUnits_mul_of_block_eq`: block means ignore phases constant on the blocks;
  `levelZeroReference_mul_of_block_eq`, `levelZeroLocalOperator_mul_of_block_eq`,
  `levelZeroPolymerKernel_mul_of_block_eq`: hence so do the level-zero references (on the
  auxiliary torus, through `chart_block_iff_chartFold`), local operators and polymer propagators.
* `levelZeroReference_mul_gaugeLinkField`, `levelZeroLocalOperator_mul_gaugeLinkField`,
  `chartInverse_levelZeroLocalOperator_mul_gaugeLinkField`,
  `levelZeroPolymerKernel_mul_gaugeLinkField`: a gauge `h` of the link field and the phases
  conjugates the references and local operators by the folded gauge `h ∘ chartSite ∘ chartFold`
  and the local inverses and polymer propagators by `diag(h)`.
* `localDeterminantZero_conj`: the level-zero term is unchanged by `F₀ ↦ U' F₀ U`,
  `G ↦ U' G U` when `U U' = 1` and `U' S U = S`.
* `localDeterminantZero_mul_gaugeLinkField`: the level-zero term of gauge-transformed data.
* `localDeterminantZero_levelZero_gauge`: **FBM1 Proposition 6.1 at `k = 0`, gauge invariance
  of `Ẽ₀(Z, ·)` as a function of the connection** — the phases `e^{i q τ A}` of FBM1's level-zero
  `P_L` (`nestedPhaseMap p ℓ 1 lift`) of `A - dλ` are those of `A` times the gauge `e^{-i q λ}` and
  the block-constant phase `e^{i q λ(ctr ·)}` (`nestedPhaseMap_gradient`).
* `levelZeroData_row_congr_of_cutoff`, `levelZeroLocalOperator_congr`,
  `levelZeroPolymerKernel_congr`, `localDeterminantZero_levelZero_congr`: **locality** — with
  `4 ℓ < s`, `Ẽ₀(Z)` reads the link field and the phases only on the enlarged cubes `W_k` of the
  corners with `X'_k ⊆ Z` (the level-zero form of `blockedPropagatorC_congr`).
* `localDeterminantZero_levelZero_congr_of_near`, `localDeterminantZero_levelZero_gauge_of_near`,
  `symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near`: **locality with local gauge
  invariance** of `Ẽ₀(Z, ·)` and `E^d₀(Z, ·)` as functions of the connection: `A' = A - dλ` on the
  links based in the blocks meeting the `W_k` (the `k = 0` form of
  `symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge_of_near`).

Also here (homes of inputs): `det_levelZero_gauge` (a real gauge leaves `det F₀` unchanged).

## References

* FBM1: *Chamber fermion locality and local integration*, §4.1 (Proposition 4.1), §6
  (Proposition 6.1).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Parametrix
open scoped Kronecker

namespace AffineSignedPerm

/-! ### Phases constant on the blocks -/

section BlockConst

/-- **Block means ignore phases constant on the blocks**: `Π(φ c) = Π(φ)` when `c` is constant on
the blocks of `β`. -/
theorem blockMeanUnits_mul_of_block_eq {V B s : Type*} [Fintype V] [DecidableEq B]
    [DecidableEq s] (β : V → B) (φ c : V → ℂˣ) (hc : ∀ v v', β v = β v' → c v = c v') :
    blockMeanUnits (s := s) β (fun v ↦ φ v * c v) = blockMeanUnits β φ := by
  ext a b
  rw [blockMeanUnits_apply, blockMeanUnits_apply]
  split_ifs with hab
  · rw [hc a.1 b.1 hab.1, _root_.mul_inv_rev, Units.val_mul, Units.val_mul]
    have h1 : ((c b.1 : ℂˣ) : ℂ) * (((c b.1)⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv (c b.1)
    linear_combination (((φ a.1)⁻¹ : ℂˣ) : ℂ) * φ b.1 *
      ((#{v | β v = β a.1} : ℕ) : ℂ)⁻¹ * h1
  · rfl

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B : Type*}
  [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ)
  (bL : ℝ) (J sc : ℕ) (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  (c : (Fin (n + 1) → ZMod N) → ℂˣ) (y : ℝ)

omit [Fintype s] [DecidableEq B] in
/-- **The level-zero reference ignores phases constant on the blocks**: for aligned blocks `β`
of side `ℓ` and a window `2 ℓ (J + 1) ≤ N`, the folded blocks of the auxiliary torus lie in
blocks of `β` (`chart_block_iff_chartFold`). -/
theorem levelZeroReference_mul_of_block_eq (hβ : IsTorusBlocks ℓ β)
    (hE : 2 * (ℓ * (J + 1)) ≤ N) (hc : ∀ x x', β x = β x' → c x = c x')
    (k : Fin (n + 1) → ZMod K) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc u (fun v ↦ φL v * c v.1) y k =
      levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k := by
  rw [levelZeroReference, levelZeroReference, blockMeanUnits_mul_of_block_eq]
  rintro v v' hv
  exact hc _ _ ((chart_block_iff_chartFold hβ (NeZero.pos ℓ) dvd_rfl hE
    fun ν ↦ congrFun hv ν).1 hv)

/-- **The level-zero local operators ignore phases constant on the blocks.** -/
theorem levelZeroLocalOperator_mul_of_block_eq (hβ : IsTorusBlocks ℓ β)
    (hE : 2 * (ℓ * (J + 1)) ≤ N) (hc : ∀ x x', β x = β x' → c x = c x')
    (k : Fin (n + 1) → ZMod K) :
    levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u (fun v ↦ φL v * c v.1) y k =
      levelZeroLocalOperator γ w ρ p β ℓ M Γ bL J sc u φL y k := by
  rw [levelZeroLocalOperator, levelZeroLocalOperator,
    levelZeroReference_mul_of_block_eq γ w ρ β ℓ M Γ bL J sc u φL c y hβ hE hc,
    blockMeanUnits_mul_of_block_eq _ _ _ fun v v' hv ↦ hc _ _ hv]

/-- **The level-zero polymer propagators ignore phases constant on the blocks** (FBM1's window
`J = ⌊3 (s / ℓ) / 2⌋`). -/
theorem levelZeroPolymerKernel_mul_of_block_eq [NeZero K] (hβ : IsTorusBlocks ℓ β)
    (hE : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N) (hc : ∀ x x', β x = β x' → c x = c x')
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u (fun v ↦ φL v * c v.1) X' Z y =
      levelZeroPolymerKernel γ w ρ p β ℓ M Γ bL sc u φL X' Z y := by
  have hD := blockMeanUnits_mul_of_block_eq (s := s) (fun v ↦ β v.1) φL (fun v ↦ c v.1)
    fun v v' hv ↦ hc _ _ hv
  have hP : levelZeroPiece (K := K) γ w ρ p β ℓ M Γ bL sc u (fun v ↦ φL v * c v.1) y =
      levelZeroPiece γ w ρ p β ℓ M Γ bL sc u φL y := by
    funext k
    rw [levelZeroPiece, levelZeroPiece,
      levelZeroLocalOperator_mul_of_block_eq γ w ρ p β ℓ M Γ bL _ sc u φL c y hβ hE hc]
  have hT : levelZeroDefect (K := K) γ w ρ p β ℓ M Γ bL sc u (fun v ↦ φL v * c v.1) y =
      levelZeroDefect γ w ρ p β ℓ M Γ bL sc u φL y := by
    funext k
    rw [levelZeroDefect, levelZeroDefect,
      levelZeroLocalOperator_mul_of_block_eq γ w ρ p β ℓ M Γ bL _ sc u φL c y hβ hE hc, hD]
  rw [levelZeroPolymerKernel, levelZeroPolymerKernel, hP, hT]

end BlockConst

/-! ### Gauge covariance of the level-zero walk expansion -/

section Gauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] {B : Type*} [DecidableEq B] (β : (Fin (n + 1) → ZMod N) → B)
  (ℓ : ℕ) [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (J sc : ℕ)
  (u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (φL : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)
  (h : (Fin (n + 1) → ZMod N) → Circle) (y : ℝ)

omit [NeZero N] in
/-- **The reference of a corner is gauge covariant** (FBM1 §3.3 at `k = 0`: the fold of `A + dλ`
is `A^W + dλ^W`): a gauge `h` of the link field and of the phases conjugates the reference by the
folded gauge `h ∘ chartSite ∘ chartFold` (`chartFoldLinkField_gaugeLinkField`,
`levelZeroDiracAt_mul_gaugeLinkField`). -/
theorem levelZeroReference_mul_gaugeLinkField (k : Fin (n + 1) → ZMod K) :
    levelZeroReference γ w ρ ℓ M Γ bL J sc
        (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
        (fun v ↦ φL v * Circle.toUnits (h v.1)) y k =
      (gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) ℓ J sc k ∘ chartFold ℓ J)))ᴴ *
        levelZeroReference γ w ρ ℓ M Γ bL J sc u φL y k *
        gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) ℓ J sc k ∘ chartFold ℓ J)) := by
  rw [levelZeroReference, levelZeroReference, chartFoldLinkField_mul, ← coe_chartFoldLinkField,
    chartFoldLinkField_gaugeLinkField]
  exact levelZeroDiracAt_mul_gaugeLinkField (ZMod.torusCast (chartSide ℓ J)) γ w ρ M _ _
    (fun z ↦ h (chartSite (ZMod.torusCast N) ℓ J sc k (chartFold ℓ J z))) Γ _ bL y

/-- **The level-zero local operator of a corner is gauge covariant**: conjugated by the folded
gauge (`levelZeroReference_mul_gaugeLinkField`; the chart intertwines `diag(h)` with it, the fold
being the identity on the chamber). -/
theorem levelZeroLocalOperator_mul_gaugeLinkField (k : Fin (n + 1) → ZMod K) :
    levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL J sc
        (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
        (fun v ↦ φL v * Circle.toUnits (h v.1)) y k =
      (gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) ℓ J sc k ∘ chartFold ℓ J)))ᴴ *
        levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL J sc u φL y k *
        gaugeDiag (n := n) (s := s)
          (h ∘ (chartSite (ZMod.torusCast N) ℓ J sc k ∘ chartFold ℓ J)) := by
  rw [levelZeroLocalOperator, levelZeroLocalOperator,
    levelZeroDiracAt_mul_gaugeLinkField (ZMod.torusCast N) γ w ρ M (fun v ↦ β v.1) u h Γ φL bL y,
    levelZeroReference_mul_gaugeLinkField, cornerChart_conj_gaugeDiag]
  exact localOfRef_conj_gaugeDiag (h ∘ (chartSite (ZMod.torusCast N) ℓ J sc k ∘ chartFold ℓ J))
    _ _ _

/-- **The level-zero local inverses are gauge covariant**: `S_k` is conjugated by `diag(h)`. -/
theorem chartInverse_levelZeroLocalOperator_mul_gaugeLinkField (k : Fin (n + 1) → ZMod K) :
    chartInverse (cornerChart (s := s) (N := N) ℓ J sc k)
        (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL J sc
          (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
          (fun v ↦ φL v * Circle.toUnits (h v.1)) y k) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * chartInverse (cornerChart (s := s) (N := N) ℓ J sc k)
        (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL J sc u φL y k) *
        gaugeDiag (n := n) (s := s) h := by
  rw [levelZeroLocalOperator_mul_gaugeLinkField]
  unfold chartInverse
  rw [ringInverse_conj_gaugeDiag, cornerChart_symm_conj_gaugeDiag]

/-- **The level-zero polymer propagators are gauge covariant**: a gauge `h` of the link field and
of the phases conjugates `S_{0,y}(Z)` by `diag(h)` (`Matrix.polymerKernel_conj`). -/
theorem levelZeroPolymerKernel_mul_gaugeLinkField [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
        (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
        (fun v ↦ φL v * Circle.toUnits (h v.1)) X' Z y =
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z y *
        gaugeDiag (n := n) (s := s) h := by
  have h1 := gaugeDiag_mul_conjTranspose (n := n) (s := s) h
  have hF := levelZeroDiracAt_mul_gaugeLinkField (ZMod.torusCast N) γ w ρ M (fun v ↦ β v.1) u h
    Γ φL bL y
  have hP : levelZeroPiece (K := K) γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
      (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
      (fun v ↦ φL v * Circle.toUnits (h v.1)) y =
      fun k ↦ (gaugeDiag (n := n) (s := s) h)ᴴ *
        levelZeroPiece γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL y k *
        gaugeDiag (n := n) (s := s) h := by
    funext k
    rw [levelZeroPiece, levelZeroPiece, chartInverse_levelZeroLocalOperator_mul_gaugeLinkField]
    conv_lhs => rw [← cutoffMatrix_conj_gaugeDiag sc h k]
    rw [conj_mul_conj h1, conj_mul_conj h1]
  have hT : levelZeroDefect (K := K) γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
      (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
      (fun v ↦ φL v * Circle.toUnits (h v.1)) y =
      fun k ↦ (gaugeDiag (n := n) (s := s) h)ᴴ *
        levelZeroDefect γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL y k *
        gaugeDiag (n := n) (s := s) h := by
    funext k
    rw [levelZeroDefect, levelZeroDefect, chartInverse_levelZeroLocalOperator_mul_gaugeLinkField,
      hF]
    conv_lhs => rw [← cutoffMatrix_conj_gaugeDiag sc h k]
    rw [Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1, ← Matrix.sub_mul, ← Matrix.mul_sub,
      ← Ring.lie_def, conj_mul_conj h1, conj_mul_conj h1]
  rw [levelZeroPolymerKernel, levelZeroPolymerKernel, hP, hT]
  exact polymerKernel_conj (gaugeDiag_mul_conjTranspose h) (conjTranspose_mul_gaugeDiag h) _ _ _ Z

omit [DecidableEq s] [Fintype s] [NeZero N] [DecidableEq B] in
/-- **The level-zero term is unchanged by a conjugation** `F₀ ↦ U' F₀ U`, `G ↦ U' G U` with
`U U' = 1` that fixes `S` (`U' S U = S`): both traces are invariant. -/
theorem localDeterminantZero_conj {V : Type*} [Fintype V] [DecidableEq V] (F S : Matrix V V ℂ)
    (G : ℝ → Matrix V V ℂ) {U U' : Matrix V V ℂ} (hU : U * U' = 1) (hS : U' * S * U = S) :
    localDeterminantZero (U' * F * U) S (fun y ↦ U' * G y * U) = localDeterminantZero F S G := by
  have h1 : ∀ y, (U' * F * U * (U' * G y * U)).trace = (F * G y).trace := fun y ↦ by
    rw [conj_mul_conj hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  have h2 : ∀ y, (S * (U' * G y * U)).trace = (S * G y).trace := fun y ↦ by
    conv_lhs => rw [← hS]
    rw [conj_mul_conj hU, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  simp only [localDeterminantZero, h1, h2]

/-- **The level-zero term of gauge-transformed data**: a gauge `h` of the link field and of the
phases conjugates `F₀ = D_A + μ + b_L P_L` and `S_{0,y}(Z)` by `diag(h)`, which fixes `1 ⊗ γ₅`
(`conj_diagonal_one_kronecker`), so `Ẽ₀(Z)` is unchanged (`localDeterminantZero_conj`). -/
theorem localDeterminantZero_mul_gaugeLinkField [NeZero K] {κ' : Type*} [DecidableEq κ']
    (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ') :
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M
            (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ)) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (fun v ↦ φL v * Circle.toUnits (h v.1)))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
          (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
          (fun v ↦ φL v * Circle.toUnits (h v.1)) X' Z) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M u +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL)
        (1 ⊗ₖ Γ) (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z) := by
  have hF : chamberDiracC (ZMod.torusCast N) γ w ρ M
        (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ)) +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
          (fun v ↦ φL v * Circle.toUnits (h v.1)) =
      (gaugeDiag (n := n) (s := s) h)ᴴ * (chamberDiracC (ZMod.torusCast N) γ w ρ M u +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL) *
        gaugeDiag (n := n) (s := s) h := by
    rw [chamberDiracC_mul_gaugeLinkField, blockMeanUnits_mul_comp_fst, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hG : levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
      (u * fun b ↦ (gaugeLinkField (ZMod.torusCast N) h b : ℂ))
      (fun v ↦ φL v * Circle.toUnits (h v.1)) X' Z = fun y ↦
      (gaugeDiag (n := n) (s := s) h)ᴴ *
        levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z y *
        gaugeDiag (n := n) (s := s) h :=
    funext fun y ↦ levelZeroPolymerKernel_mul_gaugeLinkField γ w ρ β ℓ M Γ bL sc u φL h y X' Z
  rw [hF, hG]
  exact localDeterminantZero_conj _ _ _ (gaugeDiag_mul_conjTranspose h)
    (conj_diagonal_one_kronecker h Γ)

end Gauge

/-! ### Gauge invariance of `Ẽ₀(Z, ·)` as a function of the connection -/

section Connection

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] [NeZero K] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
  {ℓ : ℕ} [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) (sc : ℕ)

/-- **FBM1 Proposition 6.1 at `k = 0`, gauge invariance of `Ẽ₀(Z, ·)`** (QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8288–8289): for aligned blocks `β` of side `ℓ` whose blocks
are those of `lift` (`hβk`), FBM1's window `2 ℓ (⌊3 (s / ℓ) / 2⌋ + 1) ≤ N`, and a real gauge
`A' = A - dλ` on every link, the level-zero term of the link field `e^{i q A'}` with the phases
`e^{i q τ A'}` of FBM1's level-zero `P_L` (`nestedPhaseMap p ℓ 1 lift`) equals that of `A`. Proof:
`e^{i q A'} = e^{i q A} · d(e^{-i q λ})` and `e^{i q τ A'} = e^{i q τ A} e^{i q λ(ctr ·)}
e^{-i q λ}` (`nestedPhaseMap_gradient`, `ctr` the centre of the `ℓ`-block of `lift`); the gauge
is `localDeterminantZero_mul_gaugeLinkField`, the block-constant phase
`blockMeanUnits_mul_of_block_eq` and `levelZeroPolymerKernel_mul_of_block_eq`. -/
theorem localDeterminantZero_levelZero_gauge (hβ : IsTorusBlocks ℓ β)
    (hE : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N)
    {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, ZMod.torusCast N (lift x) = x)
    (hβk : ∀ x x', β x = β x' → blockIndex ℓ (lift x) = blockIndex ℓ (lift x')) (q : ℝ)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ)) :
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A') +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A'))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A')
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A') X' Z) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A) X' Z) := by
  have hz : expLinkC q A' = expLinkC q A *
      fun l ↦ (gaugeLinkField (ZMod.torusCast N) (fun x ↦ Circle.exp (-(q * lam x))) l : ℂ) := by
    funext l
    simp only [expLinkC, Pi.mul_apply, gaugeLinkField, Circle.coe_mul, Circle.coe_inv,
      Circle.coe_exp, hA]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A' = fun v ↦
      expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A v *
        Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
          (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1)))))) *
        Circle.toUnits (Circle.exp (-(q * lam v.1))) := by
    funext v
    refine Units.ext ?_
    have hτA : nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift A' =
        nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift A - nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift
          (fun l ↦ ((lam ((linkEquiv.symm l).1 +
            ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) := by
      rw [← map_sub]
      congr 1
      funext l
      rw [hA l, Pi.sub_apply]
    rw [Units.val_mul, Units.val_mul, coe_toUnits, coe_toUnits, coe_expPhaseC, coe_expPhaseC, hτA,
      Pi.sub_apply, nestedPhaseMap_gradient (ZMod.torusCast N) ℓ 1 hlift lam v, Circle.coe_exp,
      Circle.coe_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : ∀ x x', β x = β x' →
      Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
        (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift x)))))) =
      Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
        (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift x')))))) := fun x x' hx ↦ by
    rw [pow_one, hβk x x' hx]
  have hK : levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A)
      (fun v ↦ expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A v *
        Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
          (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1))))))) X' Z =
      levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A)
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A) X' Z :=
    funext fun y ↦ levelZeroPolymerKernel_mul_of_block_eq γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc
      (expLinkC q A) _ (fun x ↦ Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
        (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift x))))))) y hβ hE hc X' Z
  rw [hz, hψ, localDeterminantZero_mul_gaugeLinkField γ w ρ β ℓ M Γ bL sc (expLinkC q A) _
      (fun x ↦ Circle.exp (-(q * lam x))) X' Z,
    blockMeanUnits_mul_of_block_eq _ _ _ fun v v' hv ↦ hc _ _ hv, hK]

end Connection

/-! ### Locality of `Ẽ₀(Z, ·)` -/

section Locality

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {N K : ℕ} [NeZero N] {B : Type*} [DecidableEq B] {β : (Fin (n + 1) → ZMod N) → B}
  {ℓ : ℕ} [NeZero ℓ] (M : ℝ) (Γ : Matrix s s ℂ) (bL : ℝ) {sc : ℕ}

omit [Fintype s] [NeZero ℓ] in
/-- **The rows of `F₀ = D_A + μ + b_L P_L` are local**: link fields agreeing on the links based
at the site of `a` and at its backward neighbours, and phases agreeing on the block of `a`, give
the same row (`chamberDiracC_row_congr`, `blockMeanUnits_row_congr`). -/
theorem levelZeroData_row_congr
    {z z' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φ φ' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s)
    (hz : ∀ μ, z (linkEquiv (a.1.1, μ)) = z' (linkEquiv (a.1.1, μ)) ∧
      z (linkEquiv (a.1.1 - ZMod.torusCast N (Pi.single μ 1), μ)) =
        z' (linkEquiv (a.1.1 - ZMod.torusCast N (Pi.single μ 1), μ)))
    (hφ : ∀ v, β v.1 = β a.1.1 → φ v = φ' v)
    (b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (chamberDiracC (ZMod.torusCast N) γ w ρ M z +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φ) a b =
      (chamberDiracC (ZMod.torusCast N) γ w ρ M z' +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φ') a b := by
  have hrow := chamberDiracC_row_congr (ZMod.torusCast N) γ w ρ M (z := z) (z' := z') a
    (fun i ↦ by
      unfold bondPhaseC
      split_ifs
      · exact (hz _).1
      · rw [(hz _).2]
      · rfl) b
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hrow,
    blockMeanUnits_row_congr (fun v ↦ β v.1) a (fun v hv ↦ hφ v hv) b]

omit [Fintype s] in
/-- **The rows of `F₀` near the support of the cutoff `h_k` read the data only on `W_k`**: for a
site `a` within sup distance `ℓ` of a site of the support of `h_k`, with `4 ℓ < s`, its links,
those of its backward neighbours and its block lie in the enlarged cube
`W_k = cubeSites s K □_k^{~1}` (`mem_cubeSites_of_cosCubePartition_ne_zero`). -/
theorem levelZeroData_row_congr_of_cutoff (hNK : sc * K = N) (hsc : 4 * ℓ < sc)
    (hβ : IsTorusBlocks ℓ β) {k : Fin (n + 1) → ZMod K}
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL φL' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ)))
    (hφ : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = φL' v)
    {x₀ : Fin (n + 1) → ZMod N} (hx₀ : cosCubePartition sc k x₀ ≠ 0)
    {a : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (ha : ZMod.torusSupDist x₀ a.1.1 ≤ ℓ)
    (b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) :
    (chamberDiracC (ZMod.torusCast N) γ w ρ M u +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL) a b =
      (chamberDiracC (ZMod.torusCast N) γ w ρ M u' +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL') a b := by
  have hℓ := NeZero.pos ℓ
  have hW : ∀ {x' : Fin (n + 1) → ZMod N}, ZMod.torusSupDist x₀ x' ≤ 2 * ℓ →
      x' ∈ cubeSites sc K (cubeNeighbours k) :=
    fun hxy ↦ mem_cubeSites_of_cosCubePartition_ne_zero hNK (by omega) hx₀ (by omega) hxy
  have hβ' := fun x ↦ hβ.exists_photonCube hℓ (ZMod.torusCast_single N) x
  refine levelZeroData_row_congr γ w ρ M bL a (fun μ ↦ ⟨hu _ μ (hW (by omega)), hu _ μ (hW ?_)⟩)
    (fun v hv ↦ hφ v (hW ?_)) b
  · have h1 : ZMod.torusSupDist a.1.1 (a.1.1 - ZMod.torusCast N (Pi.single μ 1)) ≤ 1 := by
      rw [ZMod.torusCast_single]
      exact torusSupDist_sub_single_le a.1.1 μ
    have := ZMod.torusSupDist_triangle x₀ a.1.1 (a.1.1 - ZMod.torusCast N (Pi.single μ 1))
    omega
  · have h1 : ZMod.torusSupDist a.1.1 v.1 ≤ ℓ := ZMod.torusSupDist_le_iff.2 fun ν ↦
      (circleDist_lt_of_block_eq (β := β) (ZMod.torusCast_single N) hβ' hv.symm ν).le
    have := ZMod.torusSupDist_triangle x₀ a.1.1 v.1
    omega

/-- **The level-zero local operator of a corner reads the data only on its enlarged cube**
(FBM1 Proposition 6.1, "depending only on bonds meeting `X`", at `k = 0`): at FBM1's window
`J = ⌊3 (s / ℓ) / 2⌋` the chart maps the window into `W_k` (`chartSite_chartFold_mem_cubeSites`)
and the rows of the cutoff are rows near its support (`levelZeroData_row_congr_of_cutoff`), so
`levelZeroLocalOperator_eq_of_chart` applies on one torus. -/
theorem levelZeroLocalOperator_congr (hNK : sc * K = N) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ))
    (hN3 : 3 * sc + ℓ ≤ N) (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β) (y : ℝ)
    (k : Fin (n + 1) → ZMod K)
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL φL' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hu : ∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ)))
    (hφ : ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = φL' v) :
    levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y k =
      levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u' φL'
        y k := by
  have hE : 2 * (ℓ * (3 * (sc / ℓ) / 2 + 1)) ≤ N :=
    (two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3
  have hb := chartBounds_three_mul_div_two hdvd hodd
  have hwin : ∀ z ∈ chartWindow N ℓ (3 * (sc / ℓ) / 2),
      chartSite (ZMod.torusCast N) ℓ (3 * (sc / ℓ) / 2) sc k z ∈
        cubeSites sc K (cubeNeighbours k) := fun z hz ↦ by
    have := chartSite_chartFold_mem_cubeSites (k := k) hNK hdvd hb.1 hb.2 z
    rwa [chartFold_of_mem hz] at this
  refine levelZeroLocalOperator_eq_of_chart γ w ρ hE hE (fun _ ↦ rfl) M Γ bL y
    (fun z hz μ ↦ hu _ μ (hwin z hz)) (fun z hz σ ↦ hφ _ (hwin z hz)) fun x hx z _ ↦ ?_
  have hrow := levelZeroData_row_congr_of_cutoff γ w ρ M bL hNK hsc hβ hu hφ
    (mem_chartRows.1 hx).2 (a := chartIndex (chartSite (ZMod.torusCast N) ℓ
      (3 * (sc / ℓ) / 2) sc k) x) ((ZMod.torusSupDist_self _).trans_le (Nat.zero_le _))
    (chartIndex (chartSite (ZMod.torusCast N) ℓ (3 * (sc / ℓ) / 2) sc k) z)
  simp only [levelZeroDiracAt, Matrix.add_apply] at hrow ⊢
  rw [hrow]

/-- **The level-zero polymer propagators read the data only on the enlarged cubes** (FBM1
Proposition 4.1 at `k = 0`): with `4 ℓ < s`, `S_{0,y}(Z)` reads the link field and the phases only
on the cubes `W_k` of the corners `k` with `X'_k ⊆ Z` (`polymerKernel_cutoff_congr`; the defect
commutators by `lie_cutoffMatrix_congr_of_rows` at the sup range `ℓ` of `F_y`). -/
theorem levelZeroPolymerKernel_congr [NeZero K] (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N) (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL φL' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hagree : ∀ k, X' k ⊆ Z →
      (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ))) ∧
      ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = φL' v) (y : ℝ) :
    levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z y =
      levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' X' Z y := by
  have hβ' := fun x ↦ hβ.exists_photonCube (NeZero.pos ℓ) (ZMod.torusCast_single N) x
  have hℓ : 1 ≤ ℓ := NeZero.one_le
  exact polymerKernel_cutoff_congr (sc := sc)
    (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u φL y
        k))
    (G' := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
      (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u' φL' y
        k))
    (A := levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u Γ
      (blockMeanUnits (fun v ↦ β v.1) φL) bL y)
    (A' := levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u' Γ
      (blockMeanUnits (fun v ↦ β v.1) φL') bL y) X' Z fun k hk ↦
    ⟨congrArg _ (levelZeroLocalOperator_congr γ w ρ M Γ bL hNK hdvd hodd hN3 hsc hβ y k
      (hagree k hk).1 (hagree k hk).2),
      (lie_cutoffMatrix_congr_of_rows (R := ℓ)
        (fun d e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ
          M u Γ hℓ hβ' φL bL y h)
        (fun d e h ↦ torusSupDist_le_of_levelZeroDiracAt_ne_zero (ZMod.torusCast_single N) γ w ρ
          M u' Γ hℓ hβ' φL' bL y h) k fun a ⟨b, hb, hab⟩ e ↦ by
          have hrow := levelZeroData_row_congr_of_cutoff γ w ρ M bL hNK hsc hβ
            (hagree k hk).1 (hagree k hk).2 hb (a := a)
            (by rw [ZMod.torusSupDist_comm]; exact hab) e
          simp only [levelZeroDiracAt, Matrix.add_apply] at hrow ⊢
          rw [hrow]).1⟩

/-- **FBM1 Proposition 6.1 at `k = 0`, locality of `Ẽ₀(Z, ·)` in its data**: if the link fields
and the phases agree on the enlarged cubes `W_k` of the corners with `X'_k ⊆ Z`, the level-zero
terms agree. The propagators agree (`levelZeroPolymerKernel_congr`), and a nonzero entry
`S_{0,y}(Z)(b, a)` has `a` in the support of some such cutoff
(`exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero`), where the row of `F₀` agrees
(`levelZeroData_row_congr_of_cutoff`). -/
theorem localDeterminantZero_levelZero_congr [NeZero K] (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N) (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    {u u' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    {φL φL' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ}
    (hagree : ∀ k, X' k ⊆ Z →
      (∀ x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
        u (linkEquiv (x, μ)) = u' (linkEquiv (x, μ))) ∧
      ∀ v, v.1 ∈ cubeSites sc K (cubeNeighbours k) → φL v = φL' v) :
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M u +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL)
        (1 ⊗ₖ Γ) (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M u' +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL')
        (1 ⊗ₖ Γ) (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' X' Z) := by
  have hK : levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u φL X' Z =
      levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' X' Z :=
    funext fun y ↦ levelZeroPolymerKernel_congr γ w ρ M Γ bL hNK hdvd hodd hN3 hsc hβ X' Z
      hagree y
  have htr : ∀ y, ((chamberDiracC (ZMod.torusCast N) γ w ρ M u +
      (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL) *
        levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' X' Z y).trace =
      ((chamberDiracC (ZMod.torusCast N) γ w ρ M u' +
        (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1) φL') *
        levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' X' Z y).trace :=
      fun y ↦ by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h0 : levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc u' φL' X' Z y
      b a = 0
    · rw [h0, mul_zero, mul_zero]
    obtain ⟨-, k, hk, ha⟩ := exists_cosCubePartition_ne_zero_of_polymerKernel_apply_ne_zero
      (sc := sc)
      (G := fun k ↦ chartInverse (cornerChart (s := s) (N := N) ℓ (3 * (sc / ℓ) / 2) sc k)
        (levelZeroLocalOperator γ w ρ (ZMod.torusCast N) β ℓ M Γ bL (3 * (sc / ℓ) / 2) sc u' φL'
          y k))
      (A := levelZeroDiracAt (ZMod.torusCast N) γ w ρ M u' Γ
        (blockMeanUnits (fun v ↦ β v.1) φL') bL y) X' Z h0
    rw [levelZeroData_row_congr_of_cutoff γ w ρ M bL hNK hsc hβ (hagree k hk).1 (hagree k hk).2
      ha (a := a) ((ZMod.torusSupDist_self _).trans_le (Nat.zero_le _)) b]
  rw [← hK]
  simp only [localDeterminantZero, hK, htr]

/-- **FBM1 Proposition 6.1 at `k = 0`, locality of `Ẽ₀(Z, ·)` as a function of the connection**
(QED3.tex 31a47c5 l.8288–8289, "depending only on bonds meeting `X`"): for odd `ℓ`, if `A' = A`
on a set `near` of links containing those based in the blocks of `β` meeting the enlarged cubes
`W_k` of the corners with `X'_k ⊆ Z`, the level-zero terms at `e^{i q A'}` and `e^{i q A}` with
FBM1's phases agree: the phases `τ A (v)` read `A` only on the `ℓ`-block of `lift v`
(`norm_nestedPhaseMap_le_of_blockIndex`; `hβk`: those blocks are blocks of `β`), and
`localDeterminantZero_levelZero_congr`. -/
theorem localDeterminantZero_levelZero_congr_of_near [NeZero K] (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N) (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    (hL : Odd ℓ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ}
    (hβk : ∀ z x, blockIndex ℓ z = blockIndex ℓ (lift x) → β (ZMod.torusCast N z) = β x)
    (q : ℝ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (near : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ,
      (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) → linkEquiv (x, μ) ∈ near)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l ∈ near, A' l = A l) :
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A') +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A'))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A')
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A') X' Z) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A) X' Z) := by
  refine localDeterminantZero_levelZero_congr γ w ρ M Γ bL hNK hdvd hodd hN3 hsc hβ X' Z
    fun k hk ↦ ⟨fun x μ hx ↦ ?_, fun v hv ↦ ?_⟩
  · simp only [expLinkC, hA _ (hnear k hk x μ ⟨x, rfl, hx⟩)]
  · refine Units.ext ?_
    rw [coe_expPhaseC, coe_expPhaseC]
    have h0 := norm_nestedPhaseMap_le_of_blockIndex (ZMod.torusCast N) hL 1 lift (A' - A) v
      (ε := 0) fun z μ hz ↦ by
        rw [Pi.sub_apply, hA _ (hnear k hk _ μ ⟨v.1, (hβk z v.1 (by rwa [pow_one] at hz)).symm,
          hv⟩), sub_self, norm_zero]
    rw [mul_zero, norm_le_zero_iff, map_sub, Pi.sub_apply, sub_eq_zero] at h0
    rw [h0]

/-- **FBM1 Proposition 6.1 at `k = 0`, locality with local gauge invariance of `Ẽ₀(Z, ·)`**
(QED3.tex 31a47c5 l.8288–8289; used at l.8488–8489): if `A' = A - dλ` for a real `λ` on a set
`near` of links containing those based in the blocks of `β` meeting the enlarged cubes `W_k` of the
corners with `X'_k ⊆ Z`, the level-zero terms at `A'` and `A` agree. The global gauge
`A - dλ` leaves `Ẽ₀` unchanged (`localDeterminantZero_levelZero_gauge`) and agrees with `A'` on
`near` (`localDeterminantZero_levelZero_congr_of_near`). -/
theorem localDeterminantZero_levelZero_gauge_of_near [NeZero K] (hNK : sc * K = N) (hdvd : ℓ ∣ sc)
    (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N) (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    (hL : Odd ℓ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ}
    (hlift : ∀ x, ZMod.torusCast N (lift x) = x)
    (hβk₁ : ∀ x x', β x = β x' → blockIndex ℓ (lift x) = blockIndex ℓ (lift x'))
    (hβk : ∀ z x, blockIndex ℓ z = blockIndex ℓ (lift x) → β (ZMod.torusCast N z) = β x)
    (q : ℝ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (near : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ,
      (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) → linkEquiv (x, μ) ∈ near)
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : (∀ l ∈ near, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ))) :
    localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A') +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A'))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A')
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A') X' Z) =
      localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q A)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A) X' Z) := by
  rw [← localDeterminantZero_levelZero_gauge γ w ρ M Γ bL sc hβ
    ((two_mul_mul_three_mul_div_two_add_one hdvd hodd).trans_le hN3) hlift hβk₁ q X' Z lam
    (A := A) (A' := fun l ↦ A l - ((lam ((linkEquiv.symm l).1 +
      ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ))
    fun l ↦ rfl]
  exact localDeterminantZero_levelZero_congr_of_near γ w ρ M Γ bL hNK hdvd hodd hN3 hsc hβ hL hβk
    q X' Z near hnear fun l hl ↦ hA l hl

/-- **`E^d₀ = symmetrizedTerm ∘ Ẽ₀` is locally gauge invariant** (FBM1 Proposition 6.1 at
`k = 0`): under `A' = A - dλ` on `near`, the four arguments `A`, `-A`, `Ā`, `-Ā` move by the local
real gauges `λ`, `-λ`, `λ`, `-λ` (`localDeterminantZero_levelZero_gauge_of_near`). -/
theorem symmetrizedTerm_localDeterminantZero_levelZero_gauge_of_near [NeZero K]
    (hNK : sc * K = N) (hdvd : ℓ ∣ sc) (hodd : Odd (sc / ℓ)) (hN3 : 3 * sc + ℓ ≤ N)
    (hsc : 4 * ℓ < sc) (hβ : IsTorusBlocks ℓ β)
    (hL : Odd ℓ) {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ}
    (hlift : ∀ x, ZMod.torusCast N (lift x) = x)
    (hβk₁ : ∀ x x', β x = β x' → blockIndex ℓ (lift x) = blockIndex ℓ (lift x'))
    (hβk : ∀ z x, blockIndex ℓ z = blockIndex ℓ (lift x) → β (ZMod.torusCast N z) = β x)
    (q : ℝ) {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
    (Z : Finset κ') (near : Set (CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1))
    (hnear : ∀ k, X' k ⊆ Z → ∀ x μ,
      (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) → linkEquiv (x, μ) ∈ near)
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : (∀ l ∈ near, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ))) :
    symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q B)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B) X' Z)) A' =
      symmetrizedTerm (fun B ↦ localDeterminantZero
        (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q B) +
          (bL : ℂ) • blockMeanUnits (s := s) (fun v ↦ β v.1)
            (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B))
        (1 ⊗ₖ Γ)
        (levelZeroPolymerKernel γ w ρ (ZMod.torusCast N) β ℓ M Γ bL sc (expLinkC q B)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) B) X' Z)) A := by
  have hD := fun (lam' : (Fin (n + 1) → ZMod N) → ℝ)
      (a a' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
      (h : ∀ l ∈ near, a' l = a l - ((lam' ((linkEquiv.symm l).1 +
        ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) -
          lam' (linkEquiv.symm l).1 : ℝ) : ℂ)) ↦
    localDeterminantZero_levelZero_gauge_of_near γ w ρ M Γ bL hNK hdvd hodd hN3 hsc hβ hL hlift
      hβk₁ hβk q X' Z near hnear lam' h
  have hs : ∀ l ∈ near, (star A') l = (star A) l - ((lam ((linkEquiv.symm l).1 +
      ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ) :=
    fun l hl ↦ by
      rw [Pi.star_apply, Pi.star_apply, hA l hl, star_sub, Complex.star_def, Complex.conj_ofReal]
  simp only [symmetrizedTerm]
  rw [hD lam A A' hA, hD (-lam) (-A) (-A') (fun l hl ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hA l hl, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring),
    hD lam (star A) (star A') hs, hD (-lam) (-star A) (-star A') (fun l hl ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hs l hl, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring)]

end Locality

section SeamGauge

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **A real gauge leaves the level-zero determinant unchanged**: for blocks `β` whose blocks are
those of `lift` and `A' = A - dλ` on every link, `det F₀(A') = det F₀(A)`, `F₀ = D_A + c Π_L` with
FBM1's phases `e^{i q τ₁ A}` (the determinant form of `localDeterminantZero_levelZero_gauge`). -/
theorem det_levelZero_gauge {N : ℕ} [NeZero N] {B : Type*} [DecidableEq B]
    {β : (Fin (n + 1) → ZMod N) → B} {ℓ : ℕ}
    {lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ} (hlift : ∀ x, ZMod.torusCast N (lift x) = x)
    (hβk : ∀ x x', β x = β x' → blockIndex ℓ (lift x) = blockIndex ℓ (lift x')) (q : ℝ)
    (lam : (Fin (n + 1) → ZMod N) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 +
      ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) - lam (linkEquiv.symm l).1 : ℝ) : ℂ))
    (c : ℂ) :
    (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A') +
        c • blockMeanUnits (s := s) (fun v ↦ β v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A')).det =
      (chamberDiracC (ZMod.torusCast N) γ w ρ M (expLinkC q A) +
        c • blockMeanUnits (s := s) (fun v ↦ β v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A)).det := by
  have hz : expLinkC q A' = expLinkC q A *
      fun l ↦ (gaugeLinkField (ZMod.torusCast N) (fun x ↦ Circle.exp (-(q * lam x))) l : ℂ) := by
    funext l
    simp only [expLinkC, Pi.mul_apply, gaugeLinkField, Circle.coe_mul, Circle.coe_inv,
      Circle.coe_exp, hA]
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hψ : expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A' = fun v ↦
      expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A v *
        Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
          (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1)))))) *
        Circle.toUnits (Circle.exp (-(q * lam v.1))) := by
    funext v
    refine Units.ext ?_
    have hτA : nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift A' =
        nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift A - nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift
          (fun l ↦ ((lam ((linkEquiv.symm l).1 +
            ZMod.torusCast N (Pi.single (linkEquiv.symm l).2 1)) -
              lam (linkEquiv.symm l).1 : ℝ) : ℂ)) := by
      rw [← map_sub]
      congr 1
      funext l
      rw [hA l, Pi.sub_apply]
    rw [Units.val_mul, Units.val_mul, coe_toUnits, coe_toUnits, coe_expPhaseC, coe_expPhaseC, hτA,
      Pi.sub_apply, nestedPhaseMap_gradient (ZMod.torusCast N) ℓ 1 hlift lam v, Circle.coe_exp,
      Circle.coe_exp, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)), β v.1 = β v'.1 →
      Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
        (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1)))))) =
      Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
        (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v'.1)))))) := fun v v' hv ↦ by
    rw [pow_one, hβk v.1 v'.1 hv]
  have hmean : blockMeanUnits (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) (fun v ↦
        expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A v *
          Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
            (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1)))))) *
          Circle.toUnits (Circle.exp (-(q * lam v.1)))) =
      (gaugeDiag (n := n) (s := s) fun x ↦ Circle.exp (-(q * lam x)))ᴴ *
        blockMeanUnits (s := s) (fun v ↦ β v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A) *
        gaugeDiag (n := n) (s := s) fun x ↦ Circle.exp (-(q * lam x)) :=
    (blockMeanUnits_mul_comp_fst (s := s)
      (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
      (fun v ↦ expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A v *
        Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
          (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1)))))))
      (fun x ↦ Circle.exp (-(q * lam x)))).trans (by
        rw [blockMeanUnits_mul_of_block_eq (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
          (expPhaseC q (nestedPhaseMap (ZMod.torusCast N) ℓ 1 lift) A)
          (fun v ↦ Circle.toUnits (Circle.exp (q * lam (ZMod.torusCast N
            (blockCenter (ℓ ^ 1) (blockIndex (ℓ ^ 1) (lift v.1))))))) hc])
  rw [hz, hψ, chamberDiracC_mul_gaugeLinkField, hmean, ← Matrix.smul_mul, ← Matrix.mul_smul,
    ← Matrix.add_mul, ← Matrix.mul_add, det_mul, det_mul, mul_comm, ← mul_assoc, ← det_mul,
    gaugeDiag_mul_conjTranspose, det_one, one_mul]

end SeamGauge

end AffineSignedPerm
