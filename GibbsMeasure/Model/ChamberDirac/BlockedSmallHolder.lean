/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.BlockedHolder
public import GibbsMeasure.Model.ChamberDirac.BlockedSmallField
public import GibbsMeasure.Mathlib.Analysis.Matrix.HolderQuotient
public import GibbsMeasure.Model.ChamberDirac.TorusChart

/-!
# The Hölder quotients of the blocked chamber inverse

Reductions (NOT the source statements: the carrier's `ℓ¹`-weighted pair-row norm and its
existential constants are uncalibrated, neither `N_γ` nor the printed `a'`, `C_V`; Divergences
DEF-W111-SCALE (13)) of FBM1 (zero-row-bounds), second half, and of Proposition 3.2
(`prop:small-connection-inverse`), the Hölder bound, in three dimensions and lattice units at mesh
`1/ℓ₁`. The short pairs cover FBM1's (QED3.tex 31a47c5 l.7131–7137, `0 < d_X < 1`) and in addition
`d_X = 1` and the generic diagonals (a stronger coverage): any family `Q` of pairs of chamber sites
at sup distance at most
`ℓ₁` (one unit block), with the physical separation `d_X(q) = max(d_∞, 1)/ℓ₁`
(`d_X = max(|c - c'|_∞, η_k)`, l.6781, 8563, `η_k = 1/ℓ₁`) and the Hölder quotient
`(δ_U v)(q) = (U q v(snd q) - v(fst q)) / d_X(q)^α` (`Matrix.holderQuotient` with scales
`D = d_X^α`). The row norms are weighted by `exp ((ϑ/ℓ₁) d)` in the `ℓ¹` torus distance `d`.

* `exists_weightedRowNorm_holderQuotient_supDist_mul_blockedChamberDirac_inv_le` (FBM1
  (zero-row-bounds), `N_γ(δ_{α,0} F_y(0)⁻¹) ≤ a'`): at zero field the row norm of `δ_1 F⁻¹`, from
  the first point of the pair, is at most `C ℓ₁`; three one-coordinate steps
  (`torusDist_eq_of_eq_of_ne`) of the pointwise Hölder bound
  `exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder` through the block sources
  (`weightedRowNorm_le_of_norm_mulVec_le`).
* `weightedRowNorm_holderQuotient_mul_le_of_le`: larger scales give smaller quotients.
* `exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small` (a reduction
  of FBM1 (small-row-bounds), the Hölder bound, at `k ≥ 1`; the differences in its docstring):
  for link fields within `δ` and phases within `ℓ₁ δ` of
  the zero field with `C_V δ C ℓ₁ ≤ 1/2`, and pair phases with `|U - 1| ≤ θ d_X^α`, the Hölder
  quotient of the perturbed inverse has row norm at most `(2 + 2 θ e^{3ϑ}) C ℓ₁`
  (`Matrix.weightedRowNorm_holderQuotient_mul_inv_add_le`). The evaluation at the second point
  of a short pair moves the `ℓ¹` weight by at most `3 ℓ₁` (`d ≤ 3 d_∞`), hence `e^{3ϑ}`; FBM1's
  `27 e^γ` (QED3.tex:7199–7200) counts the neighbouring blocks of its block-row norm `N_γ`. The
  rate has `e^{3ϑ} ≤ 32` (`ϑ ≤ log 2`).
* `exists_zeroRowBounds_and_smallRowBounds_blockedChamberDirac` (a reduction of eq:zero-row-bounds
  and Proposition 3.2 at one `a' = C ℓ₁`, NOT the source statement: the carrier's norm and
  existential `C`, not the printed `a'`): the zero-row bounds at `a'`, and `N(F_y(B)⁻¹) ≤ 2 a'`,
  `N(δ_{α,U} F_y(B)⁻¹) ≤ 18 a'` under FBM1's `d_X^{-α} |U - 1| ≤ 1/4` (l.7197): the printed
  factors `2` and `18`, since `2 + 2 · (1/4) · e^{3ϑ} ≤ 18`.

The pair phases enter as arbitrary functions with `|U - 1| ≤ θ d_X^α`. FBM1's bound
`θ = 3 δ e^{3δ}` for its covariant phases `U_B = exp(i e η τB)` (l.7197) is owed
(Divergences DEF-W111-SCALE (13)); NLM1's phases satisfy the premise by
`norm_pairTransport_mul_circleExp_sub_one_le_holderScale` (WeakenedSharpRows).

## References

* FBM1: *Chamber fermion locality and local integration*, §3.1 (zero-row-bounds) and §3.2,
  Proposition 3.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge
open scoped Kronecker NNReal

namespace AffineSignedPerm

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- The physical separation `d_X = max(d_∞, 1)/ℓ₁` of a pair of chamber sites is positive. -/
theorem max_torusSupDist_one_div_pos {N : ℕ} (ℓ₁ : ℕ) [NeZero ℓ₁]
    (x x' : (Fin 3 → ZMod N) × SignedPerm (Fin 3)) :
    0 < max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / ℓ₁ := by
  have : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  exact div_pos (lt_max_of_lt_right one_pos) this

/-- **The `ℓ¹` torus distance of two sites that differ in one coordinate** is the periodic
distance of that coordinate. -/
theorem torusDist_eq_of_eq_of_ne {ι : Type*} [Fintype ι] {n : ℕ} {x y : ι → ZMod n} (i : ι)
    (h : ∀ j, j ≠ i → x j = y j) : torusDist x y = ((x i - y i).valMinAbs.natAbs : ℝ) := by
  rw [torusDist, Finset.sum_eq_single i (fun j _ hj ↦ by simp [h j hj])
    (fun hi ↦ absurd (mem_univ i) hi)]


/-- **Reduction of FBM1 (zero-row-bounds), the Hölder half, on short pairs** (QED3.tex 31a47c5
eq:zero-row-bounds l.7155–7157, `N_γ(δ_{α,0} F_y(0)⁻¹) ≤ a'`; NOT the source statement: the
carrier's `ℓ¹`-weighted pair-row norm and existential constants, uncalibrated to `N_γ` and the
printed `a'`, Divergences DEF-W111-SCALE (13); the pairs, l.7131–7137:
`d_X(x, x̃) = max(|c - c̃|_∞, a)` (l.6781), pairs with `d_X ≤ 1`, the source's `0 < d_X < 1` and in
addition `d_X = 1` and the generic diagonals): in the setting of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` at the zero field, for every family `Q`
of pairs of chamber sites at sup distance at most `ℓ₁`, the Hölder quotient `δ_{α,0} F⁻¹` with
separations `d_X = max(d_∞, 1)/ℓ₁` has row norm weighted by `exp ((ϑ/ℓ₁) d(fst q, x'))` at most
`C ℓ₁`, uniformly in the torus, the mesh, the mass, the penalties and the phases. Proof: three
one-coordinate steps of `ℓ¹` length at most `ℓ₁`
(`exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder`), each of separation at most `d_X`, with
the weight moved by at most `2 a₀ / L` (`abs_sub_le_mul_torusDist_of_step`), and
`weightedRowNorm_le_of_norm_mulVec_le`. -/
theorem exists_weightedRowNorm_holderQuotient_supDist_mul_blockedChamberDirac_inv_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) (1 : Q → ℂ) *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹) : ℝ) ≤
        C * ℓ₁ := by
  obtain ⟨a₀, ha₀, C₀, hC₀, hhol⟩ := exists_norm_blockedChamberDirac_inv_mulVec_sub_le_holder γ w ρ
    hγ hγγ hw hρ hw0 L hb hκ (s := s) hα0 hα1
  set a₁ := min a₀ 1 with ha₁def
  have ha₁0 : 0 < a₁ := lt_min ha₀ one_pos
  have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
  set K := 3 * Real.exp (2 * a₀ / L) * C₀ with hKdef
  have hK : 0 ≤ K := by positivity
  refine ⟨a₁ / (2 * L), by positivity, K * Real.exp (2 * (2 + 1)) * (8 * L / a₁) ^ (2 + 1),
    by positivity, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine
    hcoarse m hm0 hm1 Q _ fst snd hshort ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  set F := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hFdef
  set d := fun q ↦ max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ) with hddef
  have hT : ∀ ψ : (Fin 3 → ZMod N) → ℝ,
      (∀ x μ, |ψ (x + Pi.single μ 1) - ψ x| ≤ a₀ / ((L : ℝ) * ℓ₁)) →
      ∀ (e : B₁) (f : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → ℂ),
      (∀ z, β₁ z.1.1 ≠ e → f z = 0) → ∀ S : ℝ, (∀ z, Real.exp (ψ z.1.1) * ‖f z‖ ≤ S) →
      ∀ r : Q × s,
        ‖((Matrix.holderQuotient (s := s) fst snd (fun q ↦ d q ^ α) (1 : Q → ℂ) * F⁻¹) *ᵥ f) r‖ ≤
        K * ℓ₁ * Real.exp (-ψ (fst r.1).1) * S := by
    intro ψ hψ e f hf S hS r
    have hS0 : 0 ≤ S := (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)).trans (hS (fst r.1, r.2))
    have hdpos : 0 < d r.1 := div_pos (lt_max_of_lt_right one_pos) hℓ₁0
    have hdα : 0 < d r.1 ^ α := Real.rpow_pos_of_pos hdpos α
    set x := fst r.1 with hxdef
    set x' := snd r.1 with hx'def
    have hΔ : ∀ i, ((x.1 i - x'.1 i).valMinAbs.natAbs : ℝ) ≤ ℓ₁ := fun i ↦ by
      exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist x.1 x'.1 i).trans (hshort r.1)
    have hΔd : ∀ i, max ((x.1 i - x'.1 i).valMinAbs.natAbs : ℝ) 1 / ℓ₁ ≤ d r.1 := fun i ↦ by
      change _ ≤ max (ZMod.torusSupDist x.1 x'.1 : ℝ) 1 / ℓ₁
      refine div_le_div_of_nonneg_right (max_le_max ?_ le_rfl) hℓ₁0.le
      exact_mod_cast ZMod.natAbs_valMinAbs_le_torusSupDist x.1 x'.1 i
    let y₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) := (![x'.1 0, x.1 1, x.1 2], x.2)
    let y₂ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) := (![x'.1 0, x'.1 1, x.1 2], x.2)
    have h01 : torusDist x.1 y₁.1 = ((x.1 0 - x'.1 0).valMinAbs.natAbs : ℝ) :=
      torusDist_eq_of_eq_of_ne 0 fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj
    have h12 : torusDist y₁.1 y₂.1 = ((x.1 1 - x'.1 1).valMinAbs.natAbs : ℝ) :=
      torusDist_eq_of_eq_of_ne 1 fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj
    have h23 : torusDist y₂.1 x'.1 = ((x.1 2 - x'.1 2).valMinAbs.natAbs : ℝ) :=
      torusDist_eq_of_eq_of_ne 2 fun j hj ↦ by fin_cases j <;> first | rfl | exact absurd rfl hj
    have hx0 : torusDist x.1 x.1 ≤ 2 * ℓ₁ := by rw [torusDist_self]; positivity
    have hx1 : torusDist x.1 y₁.1 ≤ 2 * ℓ₁ := by rw [h01]; linarith [hΔ 0]
    have hx2 : torusDist x.1 y₂.1 ≤ 2 * ℓ₁ := by
      have := torusDist_triangle x.1 y₁.1 y₂.1
      rw [h01, h12] at this
      linarith [hΔ 0, hΔ 1]
    have hstep : ∀ u u' : (Fin 3 → ZMod N) × SignedPerm (Fin 3), ∀ i : Fin 3,
        torusDist u.1 u'.1 = ((x.1 i - x'.1 i).valMinAbs.natAbs : ℝ) →
        torusDist x.1 u.1 ≤ 2 * ℓ₁ →
        ‖(F⁻¹ *ᵥ f) (u, r.2) - (F⁻¹ *ᵥ f) (u', r.2)‖ ≤
          C₀ * ℓ₁ * d r.1 ^ α * (Real.exp (2 * a₀ / L) * Real.exp (-ψ x.1)) * S := by
      intro u u' i hu hux
      have h := hhol N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1
        ψ hψ e f hf S hS u u' r.2 (by rw [hu]; exact hΔ i)
      refine h.trans ?_
      have hsep : (max (torusDist u.1 u'.1) 1 / ℓ₁) ^ α ≤ d r.1 ^ α := by
        refine Real.rpow_le_rpow (by positivity) ?_ hα0
        rw [hu]
        exact hΔd i
      have hψu : Real.exp (-ψ u.1) ≤ Real.exp (2 * a₀ / L) * Real.exp (-ψ x.1) := by
        rw [← Real.exp_add, Real.exp_le_exp]
        have h1 := abs_sub_le_mul_torusDist_of_step hp hψ x.1 u.1
        have h2 : a₀ / ((L : ℝ) * ℓ₁) * torusDist u.1 x.1 ≤ 2 * a₀ / L := by
          rw [torusDist_comm]
          calc a₀ / ((L : ℝ) * ℓ₁) * torusDist x.1 u.1 ≤ a₀ / ((L : ℝ) * ℓ₁) * (2 * ℓ₁) :=
                mul_le_mul_of_nonneg_left hux (by positivity)
            _ = 2 * a₀ / L := by field_simp
        linarith [(abs_le.1 (h1.trans h2)).1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hsep
        (by positivity)) hψu (Real.exp_pos _).le (by positivity)) hS0
    have hsum : ‖(F⁻¹ *ᵥ f) (x, r.2) - (F⁻¹ *ᵥ f) (x', r.2)‖ ≤
        3 * (C₀ * ℓ₁ * d r.1 ^ α * (Real.exp (2 * a₀ / L) * Real.exp (-ψ x.1)) * S) := by
      have e : (F⁻¹ *ᵥ f) (x, r.2) - (F⁻¹ *ᵥ f) (x', r.2) =
          ((F⁻¹ *ᵥ f) (x, r.2) - (F⁻¹ *ᵥ f) (y₁, r.2)) +
            ((F⁻¹ *ᵥ f) (y₁, r.2) - (F⁻¹ *ᵥ f) (y₂, r.2)) +
            ((F⁻¹ *ᵥ f) (y₂, r.2) - (F⁻¹ *ᵥ f) (x', r.2)) := by ring
      rw [e]
      refine norm_add₃_le.trans ?_
      linarith [hstep x y₁ 0 h01 hx0, hstep y₁ y₂ 1 h12 hx1, hstep y₂ x' 2 h23 hx2]
    rw [← mulVec_mulVec, Matrix.holderQuotient_mulVec_apply, Pi.one_apply, one_mul, norm_div,
      RCLike.norm_ofReal, abs_of_pos hdα, norm_sub_rev, div_le_iff₀ hdα]
    refine hsum.trans (le_of_eq ?_)
    rw [hKdef]
    ring
  have h := weightedRowNorm_le_of_norm_mulVec_le hp L ℓ₁ hβ₁ (fun r : Q × s ↦ (fst r.1).1) _
    ha₀ (by positivity : (0 : ℝ) ≤ K * ℓ₁) hT
  refine h.trans (le_of_eq ?_)
  rw [ha₁def]
  push_cast
  ring

/-- **A larger scale gives a smaller Hölder quotient**: for `0 < D ≤ D'`, the weighted row norm of
`δ_{D'} A` is at most that of `δ_D A`. -/
theorem weightedRowNorm_holderQuotient_mul_le_of_le {Q V n : Type*} [Fintype Q] [Fintype V]
    [DecidableEq V] [Fintype n] (w' : Q × s → n → ℝ≥0) (fst snd : Q → V) {D D' : Q → ℝ}
    (hD : ∀ q, 0 < D q) (hDD' : ∀ q, D q ≤ D' q) (U : Q → ℂ) (A : Matrix (V × s) n ℂ) :
    weightedRowNorm w' (holderQuotient (s := s) fst snd D' U * A) ≤
      weightedRowNorm w' (holderQuotient (s := s) fst snd D U * A) := by
  refine weightedRowNorm_mono (fun _ _ ↦ le_rfl) fun r x ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm, holderQuotient_mul_apply,
    holderQuotient_mul_apply, norm_div, norm_div, RCLike.norm_ofReal, RCLike.norm_ofReal,
    abs_of_pos ((hD r.1).trans_le (hDD' r.1)), abs_of_pos (hD r.1)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (hD r.1) (hDD' r.1)

/-- **Reduction of FBM1 Proposition 3.2, the Hölder bound, at `k ≥ 1`** (QED3.tex 31a47c5
`prop:small-connection-inverse` l.7164–7173, `N_γ(δ_{α,B} F_y(B)⁻¹) ≤ 18 a'`; NOT the source
statement: three dimensions, the depths `k ≥ 1`, the data of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` (abstract blocks, `U(1)` links within
`δ` of one, carrier `C_V`), arbitrary pair phases `|U - 1| ≤ θ d_X^α` in place of FBM1's covariant
phases `U_B`, and the carrier's pair-row norm weighted in the `ℓ¹` distance with the bound
`(2 + 2 θ e^{3ϑ}) C ℓ₁` in place of `N_γ` and `18 a'`; Divergences DEF-W111-SCALE (13),
DEF-HOLDER-L1-SEPARATION). The pairs (sup distance at most `ℓ₁`) cover FBM1's short pairs
(QED3.tex:7131–7137, `0 < d_X < 1`) and in addition `d_X = 1`, with FBM1's separation
`d_X = max(d_∞, 1)/ℓ₁` (l.6781). In the setting of
`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`, for link fields within `δ` and phases
within `ℓ₁ δ` of the zero field with `C_V δ C ℓ₁ ≤ 1/2`, every family `Q` of short pairs and pair
phases `U` with `|U - 1| ≤ θ d_X^α`, the blocked operator `F'` is invertible and the Hölder quotient
`δ_U F'⁻¹` has row norm at most `(2 + 2 θ e^{3ϑ}) C ℓ₁`. The evaluation at the second point moves
the `ℓ¹` weight by `e^{(ϑ/ℓ₁) d} ≤ e^{3ϑ}` (`d ≤ 3 d_∞ ≤ 3 ℓ₁`). -/
theorem exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ > 0, Real.exp (3 * ϑ) ≤ 32 ∧ ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ (U : Q → ℂ) (θ : ℝ≥0),
      (∀ q, ‖U q - 1‖ ≤
        θ * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c).det ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        (2 + 2 * θ * Real.exp (3 * ϑ)) * (C * ℓ₁) := by
  obtain ⟨ϑ₀, hϑ₀, C₀, hC₀, hrow⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  obtain ⟨ϑ₁, hϑ₁, C₁, hC₁, CV, hCV, hsf⟩ :=
    exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small γ w ρ (by norm_num) hγ hγγ hw hρ hw0
      L hb hκ (s := s)
  obtain ⟨ϑ₂, hϑ₂, C₂, hC₂, hhol⟩ :=
    exists_weightedRowNorm_holderQuotient_supDist_mul_blockedChamberDirac_inv_le γ w ρ hγ hγγ hw hρ
      hw0 L hb hκ (s := s) hα0 hα1
  set ϑ := min ϑ₀ (min ϑ₁ (min ϑ₂ (Real.log 2))) with hϑdef
  have hϑ : 0 < ϑ := lt_min hϑ₀ (lt_min hϑ₁ (lt_min hϑ₂ (Real.log_pos one_lt_two)))
  -- `e^{3ϑ} ≤ e^{3 log 2} = 8 ≤ 32` (FBM1's `θ = 1/4` then gives the printed `18`)
  have h32 : Real.exp (3 * ϑ) ≤ 32 := by
    have h1 : ϑ ≤ Real.log 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have he : Real.exp (3 * Real.log 2) = 8 := by
      rw [← Real.log_rpow two_pos, Real.exp_log (by positivity)]; norm_num
    calc Real.exp (3 * ϑ) ≤ Real.exp (3 * Real.log 2) := Real.exp_le_exp.2 (by linarith only [h1])
      _ ≤ 32 := by rw [he]; norm_num
  set C := max C₀ (max C₁ C₂) with hCdef
  refine ⟨ϑ, hϑ, h32, C, le_max_of_le_left hC₀, CV, hCV, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁
    hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall Q _ fst
    snd hshort U θ hU ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hC₀C : C₀ ≤ C := le_max_left _ _
  have hC₁C : C₁ ≤ C := le_max_of_le_right (le_max_left _ _)
  have hC₂C : C₂ ≤ C := le_max_of_le_right (le_max_right _ _)
  have hdist0 : ∀ x y : Fin 3 → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  set F₀ := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c with hF₀def
  set F' := blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
    (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c with hF'def
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1) with hωdef
  set ω' := expWeight (ϑ / ℓ₁)
    (fun (r : Q × s) (x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) ↦
      torusDist (fst r.1).1 x'.1.1) with hω'def
  have hrate : ∀ ϑ', ϑ ≤ ϑ' → ϑ / ℓ₁ ≤ ϑ' / ℓ₁ := fun ϑ' h ↦ div_le_div_of_nonneg_right h hℓ₁0.le
  -- the three inputs in the common weight
  have hF₀ : (weightedRowNorm ω F₀⁻¹ : ℝ) ≤ C * ℓ₁ :=
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le (hrate _ (min_le_left _ _))
      (fun _ _ ↦ hdist0 _ _) _)).trans ((hrow N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk
        hfine hcoarse m hm0 hm1).trans (mul_le_mul_of_nonneg_right hC₀C hℓ₁0.le))
  have hsmall₁ : CV * δ * (C₁ * ℓ₁) ≤ 1 / 2 := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hC₁C hℓ₁0.le) (by positivity)).trans hsmall
  obtain ⟨-, -, hV₁⟩ := hsf N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
    hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hsmall₁
  have hV : (weightedRowNorm ω (F' - F₀) : ℝ) ≤ CV * δ :=
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (hrate _ ((min_le_right _ _).trans (min_le_left _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans hV₁
  have hδ₁ : (weightedRowNorm ω' (holderQuotient (s := s) fst snd
      (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) 1 * F₀⁻¹) : ℝ) ≤
      C * ℓ₁ :=
    (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (hrate _ ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      (fun _ _ ↦ hdist0 _ _) _)).trans
      ((hhol N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 Q fst snd
        hshort).trans (mul_le_mul_of_nonneg_right hC₂C hℓ₁0.le))
  -- the abstract perturbation bound
  have hϑℓ : 0 ≤ ϑ / ℓ₁ := by positivity
  have hω0 : ∀ i j, ω i j ≠ 0 := expWeight_ne_zero _ _
  have hωm : ∀ i j k, ω i k ≤ ω i j * ω j k :=
    expWeight_le_mul hϑℓ fun x y z ↦ torusDist_triangle x.1.1 y.1.1 z.1.1
  have hω'm : ∀ q b c, ω' q c ≤ ω' q b * ω b c := fun q b c ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_expWeight, coe_expWeight, coe_expWeight,
      ← Real.exp_add, Real.exp_le_exp, ← mul_add]
    exact mul_le_mul_of_nonneg_left (torusDist_triangle _ b.1.1 _) hϑℓ
  have hK : ∀ q b, ω' q b ≤ (Real.exp (3 * ϑ)).toNNReal * ω (snd q.1, q.2) b := fun q b ↦ by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, Real.coe_toNNReal _ (Real.exp_pos _).le,
      coe_expWeight, coe_expWeight, ← Real.exp_add, Real.exp_le_exp]
    have h1 := torusDist_triangle (fst q.1).1 (snd q.1).1 b.1.1
    -- `d ≤ 3 d_∞ ≤ 3 ℓ₁` along a short pair
    have h3 : torusDist (fst q.1).1 (snd q.1).1 ≤ 3 * ℓ₁ := by
      rw [torusDist]
      calc ∑ ν, (((fst q.1).1 ν - (snd q.1).1 ν).valMinAbs.natAbs : ℝ)
          ≤ ∑ _ν : Fin 3, (ℓ₁ : ℝ) := Finset.sum_le_sum fun ν _ ↦ by
            exact_mod_cast (ZMod.natAbs_valMinAbs_le_torusSupDist _ _ ν).trans (hshort q.1)
        _ = 3 * ℓ₁ := by simp
    have h2 : ϑ / ℓ₁ * torusDist (fst q.1).1 (snd q.1).1 ≤ 3 * ϑ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hℓ₁0]
      nlinarith [mul_le_mul_of_nonneg_left h3 hϑ.le]
    nlinarith [mul_le_mul_of_nonneg_left h1 hϑℓ]
  have hF₀u : IsUnit F₀.det := by
    obtain ⟨hU₀, -, -⟩ := hsf N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m
      hm0 hm1 (fun _ ↦ 1) φ₁ 1 0 le_rfl (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp)
      (by simp)
    exact (isUnit_iff_isUnit_det _).1 hU₀
  have hVF : weightedRowNorm ω (F' - F₀) * weightedRowNorm ω F₀⁻¹ ≤ 1 / 2 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_mul]
    push_cast
    calc (weightedRowNorm ω (F' - F₀) : ℝ) * weightedRowNorm ω F₀⁻¹ ≤ CV * δ * (C * ℓ₁) :=
          mul_le_mul hV hF₀ (NNReal.coe_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hsmall
  have hdpos : ∀ q, 0 < (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (ℓ₁ : ℝ)) ^ α :=
    fun q ↦ Real.rpow_pos_of_pos (max_torusSupDist_one_div_pos ℓ₁ _ _) α
  obtain ⟨hunit, hN⟩ := weightedRowNorm_holderQuotient_mul_inv_add_le hω0 hωm hω'm hdpos hU hK
    hF₀u hVF
  rw [add_sub_cancel] at hunit hN
  refine ⟨hunit, (NNReal.coe_le_coe.2 hN).trans ?_⟩
  push_cast
  rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
  have hθ := NNReal.coe_nonneg θ
  have hE := (Real.exp_pos (3 * ϑ)).le
  nlinarith [mul_le_mul_of_nonneg_left hF₀ (mul_nonneg (mul_nonneg zero_le_two hθ) hE)]

/-- **Reduction of FBM1 eq:zero-row-bounds and Proposition 3.2 at `k ≥ 1` at one `a'`, with the
printed factors `2` and `18`** (QED3.tex 31a47c5 eq:zero-row-bounds l.7155–7157,
`prop:small-connection-inverse` l.7164–7171; NOT the source statement: the data and the norm of
`exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small`, and `a' = C ℓ₁`
with the carrier's existential `C` in place of the printed `max(C_5, C_00) ∑_n e^{-γ|n|_∞}`
(l.7150–7154); Divergences DEF-W111-SCALE (13)). There are a rate `ϑ`, a constant `C` and a
carrier `C_V` such that, with `a' = C ℓ₁`, at zero field `N(F_y(0)⁻¹) ≤ a'` and
`N(δ_{α,0} F_y(0)⁻¹) ≤ a'` on every family of short pairs, and, for link fields within `δ` and
phases within `ℓ₁ δ` of the zero field with `C_V δ a' ≤ 1/2` (FBM1's `2 C_V a' δ ≤ 1`), the
operator `F_y(B)` is invertible, `N(F_y(B)⁻¹) ≤ 2 a'`, and `N(δ_{α,U} F_y(B)⁻¹) ≤ 18 a'` for pair
phases with FBM1's `d_X^{-α} |U - 1| ≤ 1/4` (l.7197). The `18` is FBM1's count: the evaluation at
the second point of a short pair costs `e^{3ϑ} ≤ 32` here, so `2 + 2 · (1/4) · 32 = 18`; FBM1's
`27 e^γ` (l.7199–7200) gives `2 + 2 · (1/4) · 27 e^γ ≤ 18` iff `e^γ ≤ 32/27`. -/
theorem exists_zeroRowBounds_and_smallRowBounds_blockedChamberDirac
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧ ∃ CV, 0 ≤ CV ∧
      ∀ {B B₁ : Type*} [DecidableEq B] [DecidableEq B₁] (N : ℕ) [NeZero N]
      (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)), (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin 3 → ZMod N) → B),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ (L * ℓ₁)) ∧
        ({x' | β x' = β x} : Finset _) = photonCube p k₀ (L * ℓ₁)) →
      ∀ (β₁ : (Fin 3 → ZMod N) → B₁),
      (∀ x, ∃ k₀, Injective (photonCubeSite p k₀ ℓ₁) ∧
        ({x' | β₁ x' = β₁ x} : Finset _) = photonCube p k₀ ℓ₁) →
      (∀ x x', β₁ x = β₁ x' → β x = β x') →
      ∀ (φ₁ : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle),
      blockMean (s := s) (fun v : (Fin 3 → ZMod N) × SignedPerm (Fin 3) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) φ₁ = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹ : ℝ) ≤ C * ℓ₁ ∧
      (∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
        (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) →
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
            (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
              SignedPerm (Fin 3)) × s).1.1))
            (holderQuotient (s := s) fst snd
              (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α)
                (1 : Q → ℂ) *
                (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1) (1 ⊗ₖ Γ)
                (blockMean (fun v ↦ β₁ v.1) φ₁) (blockMean (fun v ↦ β v.1) 1) c)⁻¹) : ℝ) ≤
          C * ℓ₁) ∧
      ∀ (u : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → Circle)
        (φ₁' φL : (Fin 3 → ZMod N) × SignedPerm (Fin 3) → Circle) (δ : ℝ), 0 ≤ δ →
      (∀ e, ‖(u e : ℂ) - 1‖ ≤ δ) → (∀ v, ‖(φ₁' v : ℂ) - φ₁ v‖ ≤ ℓ₁ * δ) →
      (∀ v, ‖(φL v : ℂ) - 1‖ ≤ ℓ₁ * δ) → CV * δ * (C * ℓ₁) ≤ 1 / 2 →
      IsUnit (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
          (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c).det ∧
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s ↦ torusDist x.1.1 x'.1.1))
          (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
            (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹ : ℝ) ≤
        2 * (C * ℓ₁) ∧
      ∀ (Q : Type*) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod N) × SignedPerm (Fin 3)),
      (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ ℓ₁) → ∀ U : Q → ℂ,
      (∀ q, ‖U q - 1‖ ≤ 1 / 4 * (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) →
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod N) ×
            SignedPerm (Fin 3)) × s).1.1))
          (holderQuotient (s := s) fst snd
            (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α) U *
              (blockedChamberDirac γ w ρ p (m + ρ / 2 * ∑ i, w i) u (1 ⊗ₖ Γ)
              (blockMean (fun v ↦ β₁ v.1) φ₁') (blockMean (fun v ↦ β v.1) φL) c)⁻¹) : ℝ) ≤
        18 * (C * ℓ₁) := by
  obtain ⟨ϑ₀, hϑ₀, C₀, hC₀, hrow⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  obtain ⟨ϑ₁, hϑ₁, C₁, hC₁, CV₁, hCV₁, hsf⟩ :=
    exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small γ w ρ (by norm_num) hγ hγγ hw hρ hw0
      L hb hκ (s := s)
  obtain ⟨ϑ₂, hϑ₂, C₂, hC₂, hhol⟩ :=
    exists_weightedRowNorm_holderQuotient_supDist_mul_blockedChamberDirac_inv_le γ w ρ hγ hγγ hw hρ
      hw0 L hb hκ (s := s) hα0 hα1
  obtain ⟨ϑH, hϑH, h32, CH, hCH, CVH, hCVH, hH⟩ :=
    exists_weightedRowNorm_holderQuotient_mul_blockedChamberDirac_inv_le_of_small γ w ρ hγ hγγ hw
      hρ hw0 L hb hκ (s := s) hα0 hα1
  refine ⟨min (min ϑ₀ ϑ₁) (min ϑ₂ ϑH), lt_min (lt_min hϑ₀ hϑ₁) (lt_min hϑ₂ hϑH),
    max (max C₀ C₁) (max C₂ CH), le_max_of_le_left (le_max_of_le_left hC₀), max CV₁ CVH,
    le_max_of_le_left hCV₁, fun {B B₁} _ _ N _ p hp ℓ₁ _ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c
    hdisk hfine hcoarse m hm0 hm1 ↦ ?_⟩
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ₁)
  have hdist0 : ∀ x y : Fin 3 → ZMod N, 0 ≤ torusDist x y := fun x y ↦
    sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  have hrate : ∀ {ϑ' : ℝ}, min (min ϑ₀ ϑ₁) (min ϑ₂ ϑH) ≤ ϑ' →
      min (min ϑ₀ ϑ₁) (min ϑ₂ ϑH) / ℓ₁ ≤ ϑ' / ℓ₁ := fun h ↦
    div_le_div_of_nonneg_right h hℓ₁0.le
  refine ⟨?_, fun Q _ fst snd hshort ↦ ?_, fun u φ₁' φL δ hδ hu hφ₁ hφL hsmall ↦ ?_⟩
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (hrate ((min_le_left _ _).trans (min_le_left _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans
      ((hrow N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0
        hm1).trans (mul_le_mul_of_nonneg_right ?_ hℓ₁0.le))
    exact le_max_of_le_left (le_max_left _ _)
  · refine (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
      (hrate ((min_le_right _ _).trans (min_le_left _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans
      ((hhol N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 Q fst
        snd hshort).trans (mul_le_mul_of_nonneg_right ?_ hℓ₁0.le))
    exact le_max_of_le_right (le_max_left _ _)
  have hCV₁ : CV₁ * δ * (C₁ * ℓ₁) ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ)
      (mul_le_mul_of_nonneg_right (le_max_of_le_left (le_max_right _ _)) hℓ₁0.le)
      (by positivity) (by positivity)).trans hsmall
  have hCVH : CVH * δ * (CH * ℓ₁) ≤ 1 / 2 :=
    (mul_le_mul (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ)
      (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hℓ₁0.le)
      (by positivity) (by positivity)).trans hsmall
  obtain ⟨hU', hinv, -⟩ := hsf N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse
    m hm0 hm1 u φ₁' φL δ hδ hu hφ₁ hφL hCV₁
  refine ⟨(isUnit_iff_isUnit_det _).1 hU', (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
    (hrate ((min_le_left _ _).trans (min_le_right _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans
    (hinv.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_max_of_le_left (le_max_right _ _)) hℓ₁0.le) zero_le_two)),
    fun Q _ fst snd hshort U hU ↦ ?_⟩
  have hU4 : ∀ q, ‖U q - 1‖ ≤ ((4⁻¹ : ℝ≥0) : ℝ) *
      (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / ℓ₁) ^ α := fun q ↦ by
    rw [NNReal.coe_inv, NNReal.coe_ofNat, ← one_div]
    exact hU q
  have hHq := (hH N p hp ℓ₁ β hβ β₁ hβ₁ hnest φ₁ hL₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 u
    φ₁' φL δ hδ hu hφ₁ hφL hCVH Q fst snd hshort U 4⁻¹ hU4).2
  rw [NNReal.coe_inv, NNReal.coe_ofNat] at hHq
  have hCHC : CH * ℓ₁ ≤ max (max C₀ C₁) (max C₂ CH) * ℓ₁ :=
    mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hℓ₁0.le
  have hCH0 : 0 ≤ CH * ℓ₁ := mul_nonneg hCH hℓ₁0.le
  refine (NNReal.coe_le_coe.2 (weightedRowNorm_expWeight_le_of_le
    (hrate ((min_le_right _ _).trans (min_le_right _ _))) (fun _ _ ↦ hdist0 _ _) _)).trans
    (hHq.trans ?_)
  calc (2 + 2 * 4⁻¹ * Real.exp (3 * ϑH)) * (CH * ℓ₁) ≤ 18 * (CH * ℓ₁) :=
        mul_le_mul_of_nonneg_right (by linarith only [h32]) hCH0
    _ ≤ 18 * (max (max C₀ C₁) (max C₂ CH) * ℓ₁) := mul_le_mul_of_nonneg_left hCHC (by norm_num)

end AffineSignedPerm
