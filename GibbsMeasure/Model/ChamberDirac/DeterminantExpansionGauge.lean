/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.DeterminantExpansion
public import GibbsMeasure.Model.ChamberDirac.NestedPhase
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourLocality
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.TreeLength.TorusCoarse
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The local determinant expansion on locally gauge-trivial connections

FBM1 Proposition 6.1 (`prop:local-determinant-expansion`), the first identity of
eq:local-determinant-quotient, at a complex connection `A = A₀ + A₁` whose real part `A₀` is, on
the enlarged cube of every corner `k` (and the `L`-blocks meeting it), `B₀ + dν_k` with `|B₀| ≤ θ₀`
and a real potential `ν_k`, and whose remainder has `|A₁| ≤ θ₁`: FBM1's model domain `G̃_k`
(`A₀ = B₀ + dλ` on every `11 M` enlargement, `|B₀|, |A₁| < e_k^{-1+ε}`), on the enlarged cubes of
the parametrix (contained in the `11 M` enlargements when `2 s + 2 (n + 1) L ℓ₁ ≤ 11 M`). The
local gauges `ν_k` are independent: their phases `g_k = e^{i q ν_k}` disagree on the overlaps of
the cubes, and the averaging phases `e^{i q τ A₀}`, transported from the centres of the blocks,
pick up the block-constant factors `g_k(centre)⁻¹` (the per-cube corrections of
`isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le`).

The reference data of `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC` are read off the
decomposition: the link field `u = e^{i q A₀}`, the local gauges `g_k = e^{i q ν_k}`, the phases
`φ₁' = φ_L = e^{i q τ A₀}` and the zero-field phase `φ₁ = 1`; the distances to the pure gauges
are `|q| θ₀` for the links and `|q| Λ θ₀` for the phases, i.e. `δ = |q| (ℓ₁ + Λ) θ₀ / ℓ₁` in the
small-field bound (phases within `ℓ₁ δ`), `ε₁ = 2 |q| θ₁` from the complex link field link by link
and
`v₂` of order `|q| θ₁` from the complex penalty pieces. The local determinant terms are functions
of `A` alone: the reference data enter only the hypotheses.

The phase map is FBM1's `τ_k = nestedPhaseMap p L k lift` (sums along the nested centres of
contour averages) for a section `lift` of `p` and odd `L`: complex-linear, real on real
connections (`nestedPhaseMap_ofReal`), sending the gradient of a real potential `f` to its
increment `f(x) - f(ctr x)` from the centre of the block of side `L^k` of `x`
(`nestedPhaseMap_gradient`), and reading a connection only on the links based in that block, with
`|τ_k A (v)| ≤ Λ sup |A|`, `Λ = (n + 1) L^k` (`norm_nestedPhaseMap_le_of_blockIndex`). The
reference phases `e^{i q τ_k A₀}` are compared with the local gauges up to a factor constant on
the `L`-blocks, so the `L`-blocks are the blocks of side `L^k` (`hβctr`, `hβk`); this is the depth
`k` at which `𝒬♯ P 𝒬 = Π_L` carries FBM1's transports `U_A` (see `localDeterminantC`).

## Main results

* `norm_coe_circleExp_sub_circleExp_le`: `|e^{ia} - e^{ib}| ≤ |a - b|`.
* `eq_of_penaltyPiece_blockMeanUnits_ne_zero`: the penalty pieces of block means with complex
  phases live on the `L`-blocks.
* `coe_weightedRowNorm_penaltyPiece_sub_le`: the change of a penalty piece with its means.
* `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge`: invertibility of `F_∞(A)` and
  `δZ(A) = det (b + b_L P) exp (∑_Z Ẽ(Z, A))` at such a connection.

**Witnesses of the hypotheses.**
* The coarse projection: `P = Π_π(1)`
  (`blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits`,
  with `blockMeanUnits_mul_self`, `kronecker_one_mul_blockMeanUnits`).
* The phase map: on the torus `(ℤ/L^k N')^{n+1}` with `p = torusCast`, `lift = torusLift`
  (`ZMod.torusCast_torusLift`) and the blocks `torusCoarse (L^k) N'`: `hβk` is
  `torusCoarse_torusCast_of_blockIndex_eq`, `hβctr` is `blockIndex_torusLift_eq`
  (`im_nestedPhaseMap_ofReal`, `norm_nestedPhaseMap_le_of_block` are the torus forms).
* **A field with large-scale curvature** (`slowField`: `a(x_{μ₀})` on the `μ₁`-links, curvature
  `a(t + 1) - a(t)` on the `(μ₀, μ₁)` plaquettes): with increments `|a(t + 1) - a(t)| ≤ F` it is
  within `θ₀ = F R` of the local gauge `slowGauge c` of every centre `c` on the sites within `R`
  (`abs_slowField_sub_gradient_slowGauge_le`), while no single real gauge brings it below
  `sup |a|` (`abs_le_of_abs_slowField_sub_gradient_le`). For `F R` small and `sup |a|` large the
  local hypotheses hold and the global ones (one gauge, or one reference phase on every cube)
  fail: this is the case the per-cube corrections of
  `isUnit_and_weightedRowNorm_inv_localBlockedChamberDirac_le` admit.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the domain `G̃_k`), §3.3 (the local
  gauges), §6, Proposition 6.1.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCell Complex
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Phases of real connections -/

/-- `|e^{it} - 1| ≤ |t|` on the circle. -/
theorem norm_coe_circleExp_sub_one_le (t : ℝ) : ‖(Circle.exp t : ℂ) - 1‖ ≤ |t| := by
  rw [Circle.coe_exp, mul_comm (t : ℂ) I]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq (Real.norm_eq_abs t)

/-- `|e^{ia} - e^{ib}| ≤ |a - b|` on the circle. -/
theorem norm_coe_circleExp_sub_circleExp_le (a b : ℝ) :
    ‖(Circle.exp a : ℂ) - Circle.exp b‖ ≤ |a - b| := by
  have e : (Circle.exp a : ℂ) - Circle.exp b = ((Circle.exp (a - b) : ℂ) - 1) * Circle.exp b := by
    rw [sub_mul, one_mul, ← Circle.coe_mul, ← Circle.exp_add, sub_add_cancel]
  rw [e, norm_mul, Circle.norm_coe, mul_one]
  exact norm_coe_circleExp_sub_one_le _

/-- `|e^{w} - e^{w'}| ≤ 2 |w - w'|` for `w - w'` of size at most one and `w'` imaginary. -/
theorem norm_exp_sub_exp_le_of_re_eq_zero {w w' : ℂ} (hw' : w'.re = 0) (h : ‖w - w'‖ ≤ 1) :
    ‖Complex.exp w - Complex.exp w'‖ ≤ 2 * ‖w - w'‖ := by
  have e : Complex.exp w - Complex.exp w' = (Complex.exp (w - w') - 1) * Complex.exp w' := by
    rw [sub_mul, one_mul, ← Complex.exp_add, sub_add_cancel]
  rw [e, norm_mul, Complex.norm_exp, hw', Real.exp_zero, mul_one]
  exact Complex.norm_exp_sub_one_le h

/-- **The link field of a nearby complex connection**: if `‖A l - A₀ l‖ ≤ θ₁` and
`|q| θ₁ ≤ 1/2`, then `e^{i q A}` and its inverse are within `2 |q| θ₁` of `e^{i q A₀}` and its
inverse at the link `l`. -/
theorem norm_expLinkC_sub_circleExp_le {L : Type*} (q : ℝ) {A : L → ℂ} {A₀ : L → ℝ} {θ₁ : ℝ}
    {l : L} (hA : ‖A l - A₀ l‖ ≤ θ₁) (hqθ : |q| * θ₁ ≤ 1 / 2) :
    ‖expLinkC q A l - (Circle.exp (q * A₀ l) : ℂ)‖ ≤ 2 * |q| * θ₁ ∧
      ‖(expLinkC q A l)⁻¹ - ((Circle.exp (q * A₀ l) : ℂ))⁻¹‖ ≤ 2 * |q| * θ₁ := by
  have hu : (Circle.exp (q * A₀ l) : ℂ) = Complex.exp (I * q * A₀ l) := by
    rw [Circle.coe_exp]
    congr 1
    push_cast
    ring
  have hnq : ‖I * q * (A l - A₀ l)‖ ≤ |q| * θ₁ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg q)
  rw [expLinkC, hu]
  constructor
  · have hd : I * q * A l - I * q * A₀ l = I * q * (A l - A₀ l) := by ring
    refine (norm_exp_sub_exp_le_of_re_eq_zero (by simp) (by rw [hd]; linarith)).trans ?_
    rw [hd]
    linarith
  · rw [← Complex.exp_neg, ← Complex.exp_neg]
    have hd : -(I * q * A l) - -(I * q * A₀ l) = -(I * q * (A l - A₀ l)) := by ring
    have hn' : ‖-(I * q * (A l - A₀ l))‖ ≤ |q| * θ₁ := by rw [norm_neg]; exact hnq
    refine (norm_exp_sub_exp_le_of_re_eq_zero (by simp) (by rw [hd]; linarith)).trans ?_
    rw [hd]
    linarith

section Gauge

variable {n : ℕ} {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- **The pure gauge of a real potential**: `|e^{i q B} - d e^{i q f}| ≤ |q| |B - df|` on a link. -/
theorem norm_circleExp_sub_gaugeLinkField_le (q : ℝ) (B : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (f : X → ℝ) (x : X) (μ : Fin (n + 1)) :
    ‖(Circle.exp (q * B (linkEquiv (x, μ))) : ℂ) -
        gaugeLinkField p (fun y ↦ Circle.exp (q * f y)) (linkEquiv (x, μ))‖ ≤
      |q| * |B (linkEquiv (x, μ)) - (f (x + p (Pi.single μ 1)) - f x)| := by
  rw [gaugeLinkField_linkEquiv, ← Circle.exp_neg, ← Circle.exp_add]
  refine (norm_coe_circleExp_sub_circleExp_le _ _).trans (le_of_eq ?_)
  rw [← abs_mul]
  congr 1
  ring

end Gauge

/-! ### Penalty pieces of block means with complex phases -/

section Penalty

variable {s : Type*} [DecidableEq s] [Fintype s]

/-- **The penalty lives on the `L`-blocks** at complex phases: a nonzero entry of a penalty piece
of the block means joins two spinors over one `L`-block (`eq_of_penaltyPiece_ne_zero`). -/
theorem eq_of_penaltyPiece_blockMeanUnits_ne_zero {V B B₁ : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq B] [DecidableEq B₁] {β : V → B} {β₁ : V → B₁}
    (hnest : ∀ v v', β₁ v = β₁ v' → β v = β v') (Γ : Matrix s s ℂ) (ψ₁ ψL : V → ℂˣ)
    (k : Bool × Bool) {a b : V × s}
    (h : penaltyPiece ((1 : Matrix V V ℂ) ⊗ₖ Γ) (blockMeanUnits β₁ ψ₁) (blockMeanUnits β ψL) k
      a b ≠ 0) :
    β a.1 = β b.1 :=
  eq_of_penaltyPiece_ne_zero Γ
    (fun a b h ↦ hnest _ _ (by rw [blockMeanUnits_apply] at h; exact (ite_ne_right_iff.1 h).1.1))
    (fun a b h ↦ by rw [blockMeanUnits_apply] at h; exact (ite_ne_right_iff.1 h).1.1) k h

/-- **The change of a penalty piece with its means**: for the spin projections of norm at most
`e` and means changing by at most `d₁`, `d_L`, the piece changes by at most `e (d₁ + d_L)`. -/
theorem coe_weightedRowNorm_penaltyPiece_sub_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ω : ι → ι → ℝ≥0} (hωm : ∀ i j k, ω i k ≤ ω i j * ω j k) {S P₁ P_L P₁' P_L' : Matrix ι ι ℂ}
    {e d₁ dL : ℝ}
    (hS : ∀ σ : ℂ, ‖σ‖ ≤ 1 → (weightedRowNorm ω ((1 / 2 : ℂ) • (1 + σ • S)) : ℝ) ≤ e)
    (h₁ : (weightedRowNorm ω (P₁' - P₁) : ℝ) ≤ d₁) (hL : (weightedRowNorm ω (P_L' - P_L) : ℝ) ≤ dL)
    (a : Bool × Bool) :
    (weightedRowNorm ω (penaltyPiece S P₁' P_L' a - penaltyPiece S P₁ P_L a) : ℝ) ≤
      e * (d₁ + dL) := by
  have hd₁ : 0 ≤ d₁ := (NNReal.coe_nonneg _).trans h₁
  have he : 0 ≤ e := (NNReal.coe_nonneg _).trans (hS 0 (by simp))
  have eq : penaltyPiece S P₁' P_L' a - penaltyPiece S P₁ P_L a =
      ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
        ((if a.2 then P_L' else P₁' - P_L') - (if a.2 then P_L else P₁ - P_L)) := by
    simp only [penaltyPiece, Matrix.mul_sub]
  rw [eq]
  have hY : (weightedRowNorm ω ((if a.2 then P_L' else P₁' - P_L') -
      (if a.2 then P_L else P₁ - P_L)) : ℝ) ≤ d₁ + dL := by
    split_ifs
    · linarith
    · have e2 : P₁' - P_L' - (P₁ - P_L) = (P₁' - P₁) - (P_L' - P_L) := by abel
      rw [e2]
      calc (weightedRowNorm ω ((P₁' - P₁) - (P_L' - P_L)) : ℝ) ≤
            weightedRowNorm ω (P₁' - P₁) + weightedRowNorm ω (P_L' - P_L) := by
            exact_mod_cast weightedRowNorm_sub_le
        _ ≤ d₁ + dL := add_le_add h₁ hL
  have hσ : ‖(if a.1 then (1 : ℂ) else -1)‖ ≤ 1 := by split_ifs <;> simp
  calc (weightedRowNorm ω (((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
        ((if a.2 then P_L' else P₁' - P_L') - (if a.2 then P_L else P₁ - P_L))) : ℝ)
      ≤ weightedRowNorm ω ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) • S)) *
        weightedRowNorm ω ((if a.2 then P_L' else P₁' - P_L') -
          (if a.2 then P_L else P₁ - P_L)) := by
        exact_mod_cast weightedRowNorm_mul_le hωm _ _
    _ ≤ e * (d₁ + dL) := mul_le_mul (hS _ hσ) hY (NNReal.coe_nonneg _) he

end Penalty

/-! ### The expansion at a locally gauge-trivial connection -/

section Main

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 6.1 at a locally gauge-trivial connection**, the first identity of
eq:local-determinant-quotient. In the setting of
`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC` with a coarse projection `P` of means
`𝒬♯ P 𝒬 = Π_L` (FBM1 (block-algebra)) and FBM1's phase map `τ_k` (`nestedPhaseMap p L k lift`, odd
`L`, `lift` a section of `p`, the `L`-blocks the blocks of side `L^k`; `Λ = (n + 1) L^k`, centres
`ctr` of the blocks of side `L^k`), let `A` be a complex connection within `θ₁` of
a real connection `A₀` that is, on the links based in the `L`-blocks meeting the enlarged cube of
each corner `k`, within `θ₀` of the gradient of a real potential `ν_k`. If
`C_V |q| (ℓ₁ + Λ) θ₀ C ≤ 1/2`, `2 |q| Λ θ₁ ≤ 1` and the conditions of the walk expansion
hold for `v₁ = e^{ϑ/ℓ₁} 2 |q| θ₁ h`, `h = |s| (|w_last| / 2) (|ρ| + 1)`, and
`v₂ = (1 + |s|)/2 · 2 e^{ϑ (n + 1) L} 4 |q| Λ θ₁`, then `F_∞(A)` is invertible and
`δZ(A) = det (b + b_L P) exp (∑_Z Ẽ(Z, A))`, the local determinant terms `Ẽ(Z, A)` functions of
`A` alone, and every integral `Ẽ(Z, A)` converges absolutely
(`localDeterminantIntegrandC`). The walk expansion is applied at the reference data
`u = e^{i q A₀}`, `g_k = e^{i q ν_k}`, `φ₁' = φ_L = e^{i q τ_k A₀}`, `φ₁ = 1`; the local gauges
`ν_k` are independent, and the averaging phases differ from `g_k` by the block-constant factors
`g_k(ctr)⁻¹`. The constants are uniform in
`b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] (N : ℕ) [NeZero N]
      (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (P : Matrix (B₁ × s) (B₁ × s) ℂ), P * P = P →
      ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) * P = P * ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) →
      (∀ ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * P * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ),
      (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x')) →
      (∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x) →
      ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) →
      CV * (|q| * ((ℓ₁ + (n + 1) * L ^ k) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * ((n + 1) * L ^ k * θ₁) ≤ 1 →
      (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 *
          (|ρ| + 1)))) + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ k * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) +
          4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ k * θ₁))))))) *
              (C * ℓ₁) ≤
        1 / 2 →
      IsUnit (blockedChamberDiracC γ w ρ p (m + ρ / 2 * ∑ i, w i) (expLinkC q A) (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1)
            (expPhaseC q (nestedPhaseMap p L k lift) A) * P *
              blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
              SignedPerm (Fin (n + 1)) ↦ β₁ v.1) (expPhaseC q (nestedPhaseMap p L k lift) A))
          (fun _ ↦ (((ℓ₁ : ℝ)⁻¹ * b : ℝ) : ℂ))).det ∧
      coarseDetC γ w ρ p (m + ρ / 2 * ∑ i, w i) β₁ Γ P b bL (ℓ₁ : ℝ)⁻¹ q L k lift A =
        ((b : ℂ) • 1 + (bL : ℂ) • P).det * Complex.exp (∑ Z : Finset κ',
          localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
            ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z A) ∧
      ∀ Z : Finset κ', MeasureTheory.IntegrableOn
        (localDeterminantIntegrandC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) P X' Z A) (Set.Ioi 0) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_coarseDetC_eq_mul_exp_sum_localDeterminantC γ w ρ hn hγ hγγ hw hρ hw0 L hb₀ hb₀₁ hbL
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ {B B₁} _ _ _ N _ p hp ℓ₁ _ β hβt β₁ hβ₁t
    hL₁
    Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr P hPP hSP hQPQ q k lift
      hlift hβctr hβk A A₀ ν θ₀ θ₁ hθ₀ hA₀ hA h1 h2 h3 h4 ↦ ?_⟩
  classical
  set τ := nestedPhaseMap p L k lift with hτdef
  set ctr : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N :=
    fun x ↦ p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift x))) with hctrdef
  set Λ : ℝ := (n + 1) * L ^ k with hΛdef
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith [n.cast_nonneg (α := ℝ)])
    (one_le_pow₀ (by exact_mod_cast hL.pos))
  have hctr : ∀ x x', β x = β x' → ctr x = ctr x' := fun x x' h ↦
    congrArg (fun z ↦ p (blockCenter (L ^ k) z)) (hβctr x x' h)
  have hτd : ∀ (f : (Fin (n + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ) := nestedPhaseMap_gradient p L k hlift
  have hτr : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0 := fun A v ↦ by
    rw [hτdef, nestedPhaseMap_ofReal]
    exact Complex.ofReal_im _
  have hτb : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε := fun A v ε hA ↦
    norm_nestedPhaseMap_le_of_blockIndex p hL k lift A v fun z μ hz ↦ hA _ μ (hβk z v.1 hz)
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  have hθ₁ : 0 ≤ θ₁ := (norm_nonneg _).trans (hA (linkEquiv (0, 0)))
  set u : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → Circle :=
    fun l ↦ Circle.exp (q * A₀ l) with hudef
  set g : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → Circle :=
    fun k x ↦ Circle.exp (q * ν k x) with hgdef
  set φ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle :=
    fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re) with hφdef
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  set δ := |q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁ with hδdef
  have hδ : 0 ≤ δ := by positivity
  have hℓδ : (ℓ₁ : ℝ) * δ = |q| * ((ℓ₁ + Λ) * θ₀) := by
    rw [hδdef]
    field_simp
  -- the link field is within `δ` of the local pure gauges
  have hu : ∀ k x μ, x ∈ cubeSites sc K (cubeNeighbours k) →
      ‖(u (linkEquiv (x, μ)) : ℂ) - gaugeLinkField p (g k) (linkEquiv (x, μ))‖ ≤ δ :=
    fun k x μ hx ↦ (norm_circleExp_sub_gaugeLinkField_le p q A₀ (ν k) x μ).trans (by
      rw [hδdef, le_div_iff₀ hℓ₁0, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg q)
      have h := hA₀ k x μ ⟨x, rfl, hx⟩
      nlinarith [abs_nonneg (A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x))])
  -- the averaging phases are within `ℓ₁ δ` of the local gauges times `g_k(ctr)⁻¹`
  have hphase : ∀ k v, v.1 ∈ cubeSites sc K (cubeNeighbours k) →
      ‖(φ v : ℂ) - (g k v.1 * (g k (ctr v.1))⁻¹ : Circle)‖ ≤ ℓ₁ * δ := by
    intro k v hv
    set D : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ := fun l ↦ A₀ l -
      (ν k ((linkEquiv.symm l).1 + p (Pi.single (linkEquiv.symm l).2 1)) -
        ν k (linkEquiv.symm l).1) with hDdef
    have hD : τ (fun l ↦ (D l : ℂ)) v =
        τ (fun l ↦ (A₀ l : ℂ)) v - ((ν k v.1 - ν k (ctr v.1) : ℝ) : ℂ) := by
      rw [← hτd (ν k) v, ← Pi.sub_apply, ← map_sub]
      refine congrArg (fun A ↦ τ A v) (funext fun l ↦ ?_)
      simp only [hDdef, Pi.sub_apply]
      push_cast
      ring
    have hDb : ‖τ (fun l ↦ (D l : ℂ)) v‖ ≤ Λ * θ₀ := hτb _ v θ₀ fun y μ hy ↦ by
      simp only [hDdef, Equiv.symm_apply_apply, Complex.norm_real, Real.norm_eq_abs]
      exact hA₀ k y μ ⟨v.1, hy.symm, hv⟩
    have hre : (τ (fun l ↦ (D l : ℂ)) v).re =
        (τ (fun l ↦ (A₀ l : ℂ)) v).re - (ν k v.1 - ν k (ctr v.1)) := by
      rw [hD, Complex.sub_re, Complex.ofReal_re]
    have hg : g k v.1 * (g k (ctr v.1))⁻¹ = Circle.exp (q * ν k v.1 - q * ν k (ctr v.1)) := by
      rw [Circle.exp_sub, div_eq_mul_inv]
    rw [hg]
    refine (norm_coe_circleExp_sub_circleExp_le _ _).trans ?_
    calc |q * (τ (fun l ↦ (A₀ l : ℂ)) v).re - (q * ν k v.1 - q * ν k (ctr v.1))|
        = |q| * |(τ (fun l ↦ (D l : ℂ)) v).re| := by
          rw [hre, ← abs_mul]
          congr 1
          ring
      _ ≤ |q| * (Λ * θ₀) := mul_le_mul_of_nonneg_left
          ((Complex.abs_re_le_norm _).trans hDb) (abs_nonneg q)
      _ ≤ ℓ₁ * δ := by
          rw [hℓδ]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg q)
  have hφ₁ : ∀ k, ∃ c₁ : B₁ → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) →
        ‖(φ v : ℂ) - ((1 : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → Circle) v *
          g k v.1 * c₁ (β₁ v.1) : Circle)‖ ≤ ℓ₁ * δ := by
    intro k
    refine ⟨fun e ↦ if h : ∃ x, β₁ x = e then (g k (ctr h.choose))⁻¹ else 1, fun v hv ↦ ?_⟩
    dsimp only
    split_ifs with h
    · rw [hctr _ _ (hnest _ _ h.choose_spec), Pi.one_apply, one_mul]
      exact hphase k v hv
    · exact absurd ⟨v.1, rfl⟩ h
  have hφL : ∀ k, ∃ cL : B → Circle, ∀ v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      v.1 ∈ cubeSites sc K (cubeNeighbours k) → ‖(φ v : ℂ) -
          (g k v.1 * cL (β v.1) : Circle)‖ ≤ ℓ₁ * δ := by
    intro k
    refine ⟨fun e ↦ if h : ∃ x, β x = e then (g k (ctr h.choose))⁻¹ else 1, fun v hv ↦ ?_⟩
    dsimp only
    split_ifs with h
    · rw [hctr _ _ h.choose_spec]
      exact hphase k v hv
    · exact absurd ⟨v.1, rfl⟩ h
  -- the complex data at `A`
  set ψ := expPhaseC q τ A with hψdef
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hωdef
  have hℓ : (ℓ₁ : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ₁
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  set K₀ := Real.exp (ϑ * ((n + 1) * L)) with hK₀def
  have hK₀ : 0 ≤ K₀ := (Real.exp_pos _).le
  have hKω : ∀ a b : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s,
      β a.1.1 = β b.1.1 → (ω a b : ℝ) ≤ K₀ := fun a b h ↦ by
    have hd := torusDist_le_of_block_eq hp hβ h
    rw [hωdef, coe_expWeight, hK₀def, Real.exp_le_exp]
    calc ϑ / ℓ₁ * torusDist a.1.1 b.1.1 ≤ ϑ / ℓ₁ * ((n + 1) * ((L * ℓ₁ : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hd hϑℓ
      _ = ϑ * ((n + 1) * L) := by
          push_cast
          field_simp
  have hqθ : |q| * θ₁ ≤ 1 / 2 := by
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hτD : ∀ v, ‖τ A v - τ (fun l ↦ (A₀ l : ℂ)) v‖ ≤ Λ * θ₁ := fun v ↦ by
    rw [← Pi.sub_apply, ← map_sub]
    exact hτb _ v θ₁ fun y μ _ ↦ hA _
  have hreal : ∀ v, τ (fun l ↦ (A₀ l : ℂ)) v = ((τ (fun l ↦ (A₀ l : ℂ)) v).re : ℂ) :=
    fun v ↦ Complex.ext rfl (by rw [hτr A₀ v, Complex.ofReal_im])
  have hφc : ∀ v, (φ v : ℂ) = Complex.exp (I * q * τ (fun l ↦ (A₀ l : ℂ)) v) := fun v ↦ by
    have e := hreal v
    calc (φ v : ℂ) = Complex.exp (((q * (τ (fun l ↦ (A₀ l : ℂ)) v).re : ℝ) : ℂ) * I) :=
          Circle.coe_exp _
      _ = _ := by
          conv_rhs => rw [e]
          congr 1
          push_cast
          ring
  -- the phase ratios of `A` are within `4 |q| Λ θ₁` of those of `A₀`
  have hratio : ∀ v v' : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)),
      ‖(((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v' -
        (((Circle.toUnits (φ v))⁻¹ : ℂˣ) : ℂ) * Circle.toUnits (φ v')‖ ≤
          4 * |q| * (Λ * θ₁) := by
    intro v v'
    have e1 : (((ψ v)⁻¹ : ℂˣ) : ℂ) * ψ v' =
        Complex.exp (I * q * (τ A v' - τ A v)) := by
      rw [Units.val_inv_eq_inv_val, hψdef, coe_expPhaseC, coe_expPhaseC, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1
      ring
    have e2 : (((Circle.toUnits (φ v))⁻¹ : ℂˣ) : ℂ) * Circle.toUnits (φ v') =
        Complex.exp (I * q * (τ (fun l ↦ (A₀ l : ℂ)) v' - τ (fun l ↦ (A₀ l : ℂ)) v)) := by
      rw [Units.val_inv_eq_inv_val, coe_toUnits, coe_toUnits, hφc, hφc, ← Complex.exp_neg,
        ← Complex.exp_add]
      congr 1
      ring
    rw [e1, e2]
    have hw' : (I * q * (τ (fun l ↦ (A₀ l : ℂ)) v' - τ (fun l ↦ (A₀ l : ℂ)) v)).re = 0 := by
      rw [hreal v, hreal v']
      simp
    have hd : I * q * (τ A v' - τ A v) -
        I * q * (τ (fun l ↦ (A₀ l : ℂ)) v' - τ (fun l ↦ (A₀ l : ℂ)) v) =
        I * q * ((τ A v' - τ (fun l ↦ (A₀ l : ℂ)) v') -
          (τ A v - τ (fun l ↦ (A₀ l : ℂ)) v)) := by ring
    have hn : ‖I * q * ((τ A v' - τ (fun l ↦ (A₀ l : ℂ)) v') -
        (τ A v - τ (fun l ↦ (A₀ l : ℂ)) v))‖ ≤ |q| * (2 * (Λ * θ₁)) := by
      rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg q)
      linarith [hτD v, hτD v']
    have hn1 : |q| * (2 * (Λ * θ₁)) ≤ 1 := by linarith
    calc ‖Complex.exp (I * q * (τ A v' - τ A v)) -
          Complex.exp (I * q * (τ (fun l ↦ (A₀ l : ℂ)) v' - τ (fun l ↦ (A₀ l : ℂ)) v))‖
        ≤ 2 * ‖I * q * (τ A v' - τ A v) -
          I * q * (τ (fun l ↦ (A₀ l : ℂ)) v' - τ (fun l ↦ (A₀ l : ℂ)) v)‖ :=
          norm_exp_sub_exp_le_of_re_eq_zero hw' (by rw [hd]; exact hn.trans hn1)
      _ ≤ 2 * (|q| * (2 * (Λ * θ₁))) := by
          rw [hd]
          linarith
      _ = 4 * |q| * (Λ * θ₁) := by ring
  have hδ₂ : 0 ≤ 4 * |q| * (Λ * θ₁) := by positivity
  -- the means at `A` and at `A₀`
  have hQQ : blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
        SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β₁ v.1) ψ :=
    blockLiftUnits_mul_blockAverageUnits _ _
  have hP₁ : (weightedRowNorm ω (blockMeanUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ - blockMean (fun v ↦ β₁ v.1) φ) : ℝ) ≤
        K₀ * (4 * |q| * (Λ * θ₁)) :=
    coe_weightedRowNorm_blockMeanUnits_sub_le _ (fun v ↦ Circle.toUnits (φ v)) ψ hδ₂
      (fun v v' _ ↦ hratio v v') ω hK₀ fun a b h ↦ hKω a b (hnest _ _ h)
  have hPL : (weightedRowNorm ω (blockMeanUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
      SignedPerm (Fin (n + 1)) ↦ β v.1) ψ - blockMean (fun v ↦ β v.1) φ) : ℝ) ≤
        K₀ * (4 * |q| * (Λ * θ₁)) :=
    coe_weightedRowNorm_blockMeanUnits_sub_le _ (fun v ↦ Circle.toUnits (φ v)) ψ hδ₂
      (fun v v' _ ↦ hratio v v') ω hK₀ hKω
  set q₀ : ℝ := ∑ x : Bool × Bool, ∑ i, ∑ j,
    ‖(blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
      β₁ v.1) ψ * penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x *
        blockAverageUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) ×
          SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) i j‖ with hq₀def
  have hq₀ : 0 ≤ q₀ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦
    norm_nonneg _
  obtain ⟨hU, hdet, hint, -⟩ := hspec b hb₀b hbb₁ N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ m hm0 hm1
    sc K
    hNK
    hdvd hodd hN3 hsc κ' X' Kc hX' r hr u φ φ g δ hδ hu hφ₁ hφL
    (by rw [mul_comm C, ← mul_assoc, mul_assoc CV, mul_comm δ, hℓδ]; exact h1) P hPP hSP q k lift
    {A} q₀ hq₀
    (fun A' hA' x i j ↦ by
      rw [Set.mem_singleton_iff.1 hA']
      refine (single_le_sum (f := fun j' ↦ ‖(blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x * blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) i j'‖)
        (fun _ _ ↦ norm_nonneg _) (mem_univ j)).trans ?_
      refine (single_le_sum (f := fun i' ↦ ∑ j', ‖(blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x * blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) i' j'‖)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ i)).trans ?_
      exact single_le_sum (f := fun x' ↦ ∑ i', ∑ j', ‖(blockLiftUnits (s := s)
        (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ *
          penaltyPiece ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) 1 P x' * blockAverageUnits (s := s)
            (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ) i' j'‖)
        (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ norm_nonneg _) (mem_univ x))
    (2 * |q| * θ₁) (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))
    (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 *
      (|ρ| + 1))))) _ (by positivity) (by positivity)
    (fun A' hA' l ↦ by
      rw [Set.mem_singleton_iff.1 hA']
      exact norm_expLinkC_sub_circleExp_le q (hA l) hqθ)
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (fun A' hA' a ↦ by
      rw [Set.mem_singleton_iff.1 hA', hQQ, hQPQ ψ]
      refine (coe_weightedRowNorm_penaltyPiece_sub_le hωm (fun σ hσ ↦
        coe_weightedRowNorm_spinProjection_le hΓ hΓΓ σ hσ) hP₁ hPL a).trans (le_of_eq ?_)
      ring)
    (fun A' hA' a x e hne ↦ by
      rw [Set.mem_singleton_iff.1 hA', hQQ, hQPQ ψ] at hne
      have hb := eq_of_penaltyPiece_blockMeanUnits_ne_zero
        (β := fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1)
        (β₁ := fun v ↦ β₁ v.1) (fun v v' h ↦ hnest _ _ h) Γ ψ ψ a hne
      exact ZMod.torusSupDist_le_iff.2 fun ν ↦ (circleDist_lt_of_block_eq hp hβ hb ν).le)
    h3 h4
  exact ⟨hU A rfl, hdet A rfl, hint A rfl⟩

end Main

/-! ### Witnesses of the hypotheses -/

section Witness

/-- **The coarse mean with trivial phases** is FBM1's `P_L` on the unit blocks: for the coarse
partition `π` of the unit blocks (all of `N₁` sites), `𝒬♯(ψ) Π_π(1) 𝒬(ψ) = Π_{π ∘ β}(ψ)` at every
phase `ψ` (FBM1 (block-algebra), `𝒬_k^♯ P_L 𝒬_k = Π_L`): the hypothesis on `P` of
`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge`. -/
theorem blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits {V B B' s : Type*}
    [Fintype V] [DecidableEq B] [Fintype B] [DecidableEq B'] [Finite B'] [DecidableEq s]
    [Fintype s] (β : V → B) {N₁ : ℕ} (hN : ∀ e, #{v | β v = e} = N₁) (π : B → B')
    (ψ : V → ℂˣ) :
    blockLiftUnits (s := s) β ψ * blockMeanUnits π 1 * blockAverageUnits β ψ =
      blockMeanUnits (π ∘ β) ψ := by
  have := Fintype.ofFinite B'
  rw [← blockLiftUnits_mul_blockAverageUnits π 1]
  simp only [Matrix.mul_assoc]
  rw [blockAverageUnits_mul_blockAverageUnits β ψ hN π 1, ← Matrix.mul_assoc,
    blockLiftUnits_mul_blockLiftUnits β ψ π 1, blockLiftUnits_mul_blockAverageUnits]
  simp only [Pi.one_apply, one_mul]

variable {N : ℕ} [NeZero N]

omit [NeZero N] in
/-- A function on the circle `ℤ/N` with increments at most `F` changes by at most `F |m|` over
`m` steps. -/
theorem abs_sub_le_of_abs_add_one_sub_le {a : ZMod N → ℝ} {F : ℝ}
    (ha : ∀ t, |a (t + 1) - a t| ≤ F) (t : ZMod N) (m : ℤ) :
    |a (t + m) - a t| ≤ F * |(m : ℝ)| := by
  have hnat : ∀ (t : ZMod N) (j : ℕ), |a (t + j) - a t| ≤ F * j := fun t j ↦ by
    induction j with
    | zero => simp
    | succ j ih =>
      have e : a (t + ((j + 1 : ℕ) : ZMod N)) - a t =
          (a (t + j + 1) - a (t + j)) + (a (t + j) - a t) := by
        push_cast
        rw [add_assoc]
        ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      push_cast
      linarith [ha (t + j)]
  rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
  · simpa using hnat t j
  · have h := hnat (t + ((-j : ℤ) : ZMod N)) j
    rw [abs_sub_comm] at h
    push_cast at h ⊢
    simpa [abs_neg] using h

variable {n : ℕ}

/-- **A field with large-scale curvature** on the torus `(ℤ/N)^{n+1}`: the `μ₁`-links carry
`a(x_{μ₀})`, the others `0`. Its curvature on the `(μ₀, μ₁)` plaquettes is the increment of `a`. -/
def slowField (μ₀ μ₁ : Fin (n + 1)) (a : ZMod N → ℝ) :
    CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ :=
  fun l ↦ if (linkEquiv.symm l).2 = μ₁ then a ((linkEquiv.symm l).1 μ₀) else 0

/-- **The local gauge of the slowly varying field** about a site `c`: the potential
`ν(y) = a(c_{μ₀}) (y - c)_{μ₁}` in the coordinates `valMinAbs` about `c`. -/
def slowGauge (μ₀ μ₁ : Fin (n + 1)) (a : ZMod N → ℝ) (c : Fin (n + 1) → ZMod N)
    (y : Fin (n + 1) → ZMod N) : ℝ :=
  a (c μ₀) * ((y μ₁ - c μ₁).valMinAbs : ℝ)

/-- **The slowly varying field is locally pure gauge**: if the increments of `a` are at most `F`,
then on the sites within `R` of `c` in every direction (`2 (R + 1) ≤ N`, no wrapping)
`|slowField - d(slowGauge c)| ≤ F R`. The local gauges of different centres are independent. -/
theorem abs_slowField_sub_gradient_slowGauge_le (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) (μ₀ μ₁ : Fin (n + 1)) {a : ZMod N → ℝ}
    {F : ℝ} (ha : ∀ t, |a (t + 1) - a t| ≤ F) (c : Fin (n + 1) → ZMod N) {R : ℕ}
    (hR : 2 * (R + 1) ≤ N) {x : Fin (n + 1) → ZMod N}
    (hx : ∀ ν, (x ν - c ν).valMinAbs.natAbs ≤ R) (μ : Fin (n + 1)) :
    |slowField μ₀ μ₁ a (linkEquiv (x, μ)) -
        (slowGauge μ₀ μ₁ a c (x + p (Pi.single μ 1)) - slowGauge μ₀ μ₁ a c x)| ≤ F * R := by
  have hF : 0 ≤ F := (abs_nonneg _).trans (ha 0)
  simp only [slowField, slowGauge, Equiv.symm_apply_apply, hp]
  by_cases hμ : μ = μ₁
  · subst hμ
    rw [ite_eq_left rfl, Pi.add_apply, Pi.single_eq_same]
    have hv : (x μ + 1 - c μ).valMinAbs = (x μ - c μ).valMinAbs + 1 := by
      rw [show x μ + 1 - c μ = (x μ - c μ) + 1 by ring, ZMod.valMinAbs_spec]
      refine ⟨by push_cast [ZMod.coe_valMinAbs]; ring, ?_⟩
      have h1 := hx μ
      have h2 := ZMod.valMinAbs_mem_Ioc (x μ - c μ)
      simp only [Set.mem_Ioc] at h2 ⊢
      constructor <;> omega
    rw [hv]
    push_cast
    have e : a (x μ₀) - (a (c μ₀) * ((x μ - c μ).valMinAbs + 1) -
        a (c μ₀) * (x μ - c μ).valMinAbs) = a (c μ₀ + (((x μ₀ - c μ₀).valMinAbs : ℤ) :
          ZMod N)) - a (c μ₀) := by
      rw [ZMod.coe_valMinAbs, add_sub_cancel]
      ring
    rw [e]
    refine (abs_sub_le_of_abs_add_one_sub_le ha _ _).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hF
    rw [← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hx μ₀
  · rw [ite_eq_right hμ, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hμ), add_zero, sub_self,
      sub_zero, abs_zero]
    positivity

/-- **The slowly varying field is not globally small in any gauge**: the sum of
`slowField - dν` along the `μ₁`-cycle through a site `y` is `N a(y_{μ₀})`, so a real gauge `ν`
with `|slowField - dν| ≤ θ` on every link forces `|a| ≤ θ` (`μ₀ ≠ μ₁`). -/
theorem abs_le_of_abs_slowField_sub_gradient_le (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) {μ₀ μ₁ : Fin (n + 1)} (hμ : μ₀ ≠ μ₁)
    (a : ZMod N → ℝ) (ν : (Fin (n + 1) → ZMod N) → ℝ) {θ : ℝ}
    (h : ∀ x μ, |slowField μ₀ μ₁ a (linkEquiv (x, μ)) - (ν (x + p (Pi.single μ 1)) - ν x)| ≤ θ)
    (y : Fin (n + 1) → ZMod N) : |a (y μ₀)| ≤ θ := by
  set f : ZMod N → Fin (n + 1) → ZMod N := fun t ↦ Function.update y μ₁ t with hfdef
  have hf1 : ∀ t, f t + p (Pi.single μ₁ 1) = f (t + 1) := fun t ↦ by
    rw [hp]
    funext σ
    by_cases hσ : σ = μ₁
    · subst hσ
      simp [hfdef]
    · simp [hfdef, Function.update_of_ne hσ, Pi.single_eq_of_ne hσ]
  have hf0 : ∀ t, f t μ₀ = y μ₀ := fun t ↦ by simp [hfdef, Function.update_of_ne hμ]
  have hsum : ∑ t : ZMod N, (ν (f (t + 1)) - ν (f t)) = 0 := by
    rw [sum_sub_distrib, sub_eq_zero]
    exact Fintype.sum_equiv (Equiv.addRight 1) _ _ fun t ↦ rfl
  have hcyc : ∑ t : ZMod N, (slowField μ₀ μ₁ a (linkEquiv (f t, μ₁)) -
      (ν (f t + p (Pi.single μ₁ 1)) - ν (f t))) = N * a (y μ₀) := by
    simp only [hf1, sum_sub_distrib, hsum, sub_zero, slowField, Equiv.symm_apply_apply,
      ↓reduceIte, hf0, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hle : |(N : ℝ) * a (y μ₀)| ≤ N * θ := by
    rw [← hcyc]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t : ZMod N, |slowField μ₀ μ₁ a (linkEquiv (f t, μ₁)) -
          (ν (f t + p (Pi.single μ₁ 1)) - ν (f t))| ≤ ∑ _t : ZMod N, θ :=
          sum_le_sum fun t _ ↦ h _ _
      _ = N * θ := by rw [sum_const, card_univ, ZMod.card, nsmul_eq_mul]
  rw [abs_mul, abs_of_pos hN] at hle
  exact le_of_mul_le_mul_left hle hN

/-! #### FBM1's phase map is a block transport -/

section NestedTransport

open LatticeGauge.Abelian ZMod EuclideanSpace

variable {L k N' : ℕ} [NeZero L] [NeZero N']

omit [NeZero L] [NeZero N'] in
/-- **The nested phases are real** on real connections. -/
theorem im_nestedPhaseMap_ofReal
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℝ)
    (v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) :
    (nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift (fun l ↦ (A l : ℂ)) v).im = 0 := by
  rw [nestedPhaseMap_ofReal]
  exact Complex.ofReal_im _

/-- The sites of `ℤ^{n+1}` in the block of the lift of a torus site reduce into the torus block of
that site. -/
theorem torusCoarse_torusCast_of_blockIndex_eq {x : Fin (n + 1) → ZMod (L ^ k * N')}
    {z : Fin (n + 1) → ℤ} (hz : blockIndex (L ^ k) z = blockIndex (L ^ k) (torusLift x)) :
    torusCoarse (L ^ k) N' (torusCast (L ^ k * N') z) = torusCoarse (L ^ k) N' x := by
  funext i
  have hi := congrFun hz i
  simp only [blockIndex, torusLift_apply] at hi
  have hM : (0 : ℤ) < (L ^ k : ℕ) := by exact_mod_cast pow_pos (NeZero.pos L) k
  have hv := ZMod.val_lt (x i)
  have hb : ((x i).val : ℤ) / (L ^ k : ℕ) < N' := by
    rw [← Int.natCast_div]
    exact_mod_cast Nat.div_lt_of_lt_mul hv
  have hb0 : 0 ≤ ((x i).val : ℤ) / (L ^ k : ℕ) := Int.ediv_nonneg (by positivity) hM.le
  have h1 := Int.ediv_mul_le (z i) hM.ne'
  have h2 := Int.lt_ediv_add_one_mul_self (z i) hM
  rw [hi] at h1 h2
  have hz0 : 0 ≤ z i := le_trans (mul_nonneg hb0 hM.le) h1
  have hzN : z i < ((L ^ k * N' : ℕ) : ℤ) := by
    have : (((x i).val : ℤ) / (L ^ k : ℕ) + 1) * (L ^ k : ℕ) ≤ (N' : ℤ) * (L ^ k : ℕ) :=
      mul_le_mul_of_nonneg_right (by omega) hM.le
    have e : ((L ^ k * N' : ℕ) : ℤ) = (N' : ℤ) * (L ^ k : ℕ) := by push_cast; ring
    rw [e]
    linarith
  have hval : ((torusCast (L ^ k * N') z i).val : ℤ) = z i := by
    rw [torusCast_apply, ZMod.val_intCast, Int.emod_eq_of_lt hz0 hzN]
  simp only [torusCoarse]
  congr 1
  have : ((torusCast (L ^ k * N') z i).val : ℤ) / (L ^ k : ℕ) =
      ((x i).val : ℤ) / (L ^ k : ℕ) := by rw [hval, hi]
  rw [← Int.natCast_div, ← Int.natCast_div] at this
  exact_mod_cast this

/-- **Locality of the nested phases**: if `|A| ≤ ε` on the links based in the torus block of side
`L^k` of `v`, then `|τ_k A (v)| ≤ (n + 1) L^k ε`. -/
theorem norm_nestedPhaseMap_le_of_block (hL : Odd L)
    (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k * N')) (Fin (n + 1)) 1 → ℂ)
    (v : (Fin (n + 1) → ZMod (L ^ k * N')) × SignedPerm (Fin (n + 1))) (ε : ℝ)
    (hA : ∀ y μ, torusCoarse (L ^ k) N' y = torusCoarse (L ^ k) N' v.1 →
      ‖A (linkEquiv (y, μ))‖ ≤ ε) :
    ‖nestedPhaseMap (torusCast (L ^ k * N')) L k torusLift A v‖ ≤ ((n + 1) * L ^ k) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hA v.1 0 rfl)
  rw [nestedPhaseMap_apply]
  refine (norm_complexExtend_nestedContourSumₗ_le_of_block (torusCast (L ^ k * N')) hL k _ hε
    fun z μ hz ↦ hA _ μ (torusCoarse_torusCast_of_blockIndex_eq hz)).trans ?_
  rw [Fintype.card_fin]
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ k := one_le_pow₀ (by exact_mod_cast NeZero.one_le)
  refine mul_le_mul_of_nonneg_right ?_ hε
  push_cast
  nlinarith

end NestedTransport

end Witness

end AffineSignedPerm
