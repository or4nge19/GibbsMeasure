/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionDerivativeBound
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMapTransposeFunctional
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchField
public import GibbsMeasure.Model.LatticeGauge.MultiscaleProfile
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.PiSingle

/-!
# CMP 102b (98) and (97) at the flat background without the factor `n`: the functional form

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277, Proposition 4, (97)–(98) (D.md:155–167). The r15 forms
(`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le`, `…_pow`) pair the kernel of `R′(Z)` with
`H D′(A′) δ` through P6 and `‖tr Y‖ ≤ n ‖Y‖`: their constant is `2 C₁ + n B₆ C₁ a₆`. Here the
derivative of `R′(Z)` is split link by link into a family of functionals
(`ContinuousLinearMap.exists_forall_eq_sum_apply_and_norm_le`) and paired with `H D′(A′) δ` by P6
in functional form (`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le`): no trace of a matrix,
constant `2 C₁ + B₆ C₁ a₆`.

* `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le` (**(98) in functional form**): for every
  finite-dimensional C*-algebra `A`, constants chosen BEFORE the trace `τ`:
  `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖`.
* `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le` (**(98)**, `n × n`
  matrices): the functional bound for every trace and, with the SAME constant, the kernel `f` at
  `τ = n⁻¹ tr` with `‖f(b)‖ ≤ C r² ℓ(b)^{-3}`.
* `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint` (**(97)** for the bonds of
  `Ω_j`, links with EITHER end point in `Ω_j`): `‖f(b)‖ ≤ C L³ r² (L^j)^{-3}`.
* `…_separated`: the three on the separated two-layer sequence.

What remains of `n` in the constants: the constants of the (0.4) chart at `A = Matrix n n ℂ`
(`towerFlatLinearizingMap_spec`), existential after `A`; the radius of that chart is bounded by the
radius of the local logarithm `localLog ℂ A`, a choice of the inverse function theorem.
-/

@[expose] public section

open Finset Metric

namespace LatticeGauge

section Tower

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **A link ending in `Ω_j` starts at scale at least `L^{j-1}`**: for a domain sequence with
`ϱ ≥ 1`, `j ≤ K` and `x + e_μ ∈ Ω_j`, `L^j ≤ L ℓ(x)` (the layers jump by at most one along a
bond, `Multiscale.layer_add_single_le`). -/
theorem Multiscale.pow_le_mul_layerScale_of_add_single_mem {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 1 ≤ ϱ) {x : ι → ZMod (towerSize L N K)} {μ : ι} {j : ℕ} (hjk : j ≤ K)
    (hx : x + Pi.single μ 1 ∈ Ω j) :
    (L : ℝ) ^ j ≤ L * Multiscale.layerScale L K Ω x :=
  (Multiscale.pow_le_layerScale_of_mem NeZero.one_le hjk hx).trans
    (Multiscale.layerScale_le_mul NeZero.one_le
      (Multiscale.layer_add_single_le hΩ.isMultiscaleGeometry hΩ.separated_of_one_le hϱ x μ))

/-- **The scale of a bond of `Ω_j`**: for a domain sequence with `ϱ ≥ 1`, `j ≤ K` and a link with
AT LEAST ONE end point in `Ω_j` (the print's bonds of `Ω_j`, Introduction.md:13),
`ℓ(b)^{-3} ≤ L³ (L^j)^{-3}` (`ℓ(b) = L^{j(b.site)}`, `j(b.site) ≥ j - 1`). -/
theorem Multiscale.inv_layerScale_pow_three_le_of_endpoint {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 1 ≤ ϱ) {j : ℕ} (hjk : j ≤ K) {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) :
    (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ ≤ (L : ℝ) ^ 3 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (NeZero.one_le : 1 ≤ L)
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by linarith) j
  have hs := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
    b.site
  have hle : (L : ℝ) ^ j ≤ L * Multiscale.layerScale L K Ω b.site := by
    rcases hb with hb | hb
    · exact (Multiscale.pow_le_layerScale_of_mem NeZero.one_le hjk hb).trans
        (le_mul_of_one_le_left hs.le hL1)
    · exact Multiscale.pow_le_mul_layerScale_of_add_single_mem hΩ hϱ (x := b.site) (μ := b.dir)
        hjk hb
  rw [le_mul_inv_iff₀ (pow_pos hLj 3), inv_mul_le_iff₀ (pow_pos hs 3)]
  calc ((L : ℝ) ^ j) ^ 3 ≤ ((L : ℝ) * Multiscale.layerScale L K Ω b.site) ^ 3 :=
        pow_le_pow_left₀ hLj.le hle 3
    _ = Multiscale.layerScale L K Ω b.site ^ 3 * (L : ℝ) ^ 3 := by ring

end Tower

section Generic

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open Classical in
/-- **CMP 102b (98) at the flat background in functional form: `|δV/δA′|_(-3) ≤ C₄ ε₃²` link by
link, with constants chosen before the trace** (Proposition 4, D.md:163–167; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN
THE PRINT IN THE CONSTANTS: `a`, `C`, `ϱ₀` depend on `d`, `L` and the algebra `A` (through the
constants of the (0.4) chart, `towerFlatLinearizingMap_spec`, existential after `A`); the
print's on `d` and `L` only. They do NOT depend on the trace `τ` and carry no trace of a matrix
(the r15 form had the factor `n`). `ϱ₀` is the print's `R₁ M₁` of (1) (Introduction.md:11–13).
Statement: there are `a > 0`, `C ≥ 0` and `ϱ₀` such that for every tower with `2 (R + 1) ≤ L N`,
every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every `A′` of the
ball (77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`: hypotheses of the
source; the print's fields take values in `𝔤^c`, here in `A`) and every trace `τ`
(`τ (u v) = τ (v u)`, `τ (u⋆) = τ (u)⋆`), the functional
`V(B) = 𝒜_c(B − H D(B)) − ½ ∑_{p ⊂ Ω₀} τ (curl B(p)²)` (`D` of (0.4), `H` the flat `H`) has at
`A′` a derivative `ℓ` with `‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖` for every link `b` and `u ∈ A`:
the dual `(-3)` norm of `δV/δA′` is at most `‖τ‖ C r²` (`ε₃ ↦ r`, `L^{j(b)} η ↦ ℓ(b)`). Route:
`exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv` (the split), the family of functionals of
`R′(Z)` (`ContinuousLinearMap.exists_forall_eq_sum_apply_and_norm_le`) and P6 in functional form
(`exists_norm_sum_clm_towerFlatVariationalH_fderiv_le`); `C = 2 C₁ + B₆ C₁ a₆`. For `Ω₀` a proper
subset of the torus `H` is that of the torus geometry (Divergences E2-ROUTE). Witness:
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_separated`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_norm_single_le [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B : ScaledSup (layerCurlScaling A L K N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
              (ScaledSup.toFun (B - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a₁, ha₁, C₁, hC₁, ϱ₁, H₁⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv (ι := ι) (A := A) hL
  obtain ⟨a₆, ha₆, B₆, hB₆, ϱ₆, H₆⟩ :=
    exists_norm_sum_clm_towerFlatVariationalH_fderiv_le (ι := ι) (A := A) hL
  refine ⟨min a₁ a₆, lt_min ha₁ ha₆, 2 * C₁ + B₆ * C₁ * a₆, by positivity, max ϱ₁ ϱ₆,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad τ hτ hτs ↦ ?_⟩
  have hA1 : ‖A'‖ < a₁ := hA'.trans_le (min_le_left _ _)
  have hA6 : ‖A'‖ < a₆ := hA'.trans_le (min_le_right _ _)
  obtain ⟨ℓ, hℓ, hform, hbq, hbR⟩ := H₁ ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho'
    A' hA1 r hr hgrad τ hτ hτs
  have hsl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := fun l ↦ by
    have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    positivity
  -- the family of functionals of `R′(Z)`: a family of size `(-3)`
  obtain ⟨φ, hφ, hφb⟩ := ContinuousLinearMap.exists_forall_eq_sum_apply_and_norm_le _
    (fun l ↦ ‖τ‖ * (C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹))
    (fun l ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC₁ (sq_nonneg r)) (hsl l)))
    (fun l u ↦ (hbR l u).trans_eq (mul_assoc _ _ _).symm)
  refine ⟨ℓ, hℓ, fun l u ↦ ?_⟩
  have h1 := hbq l u
  have h2 := hbR l u
  have h3 := H₆ ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A' hA6 ℂ φ
    (‖τ‖ * (C₁ * r ^ 2)) (mul_nonneg (norm_nonneg _) (mul_nonneg hC₁ (sq_nonneg r)))
    (fun l' ↦ (hφb l').trans_eq (mul_assoc _ _ _).symm) l u
  rw [hform, ScaledSup.toFun_ofFun, map_sub, hφ (ScaledSup.toFun (towerFlatVariationalH
    A L K N Ω o (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A'
      (ScaledSup.ofFun _ (Pi.single l u)))))]
  refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans
    (add_le_add h2 h3))).trans ?_)
  have hX : 0 ≤ ‖τ‖ * (B₆ * C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
    mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB₆ hC₁)
      (sq_nonneg r)) (hsl l)) (norm_nonneg u))
  have e : B₆ * (‖τ‖ * (C₁ * r ^ 2)) * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
      ‖u‖ ≤ ‖τ‖ * (B₆ * C₁ * a₆ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
    calc B₆ * (‖τ‖ * (C₁ * r ^ 2)) * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖
        = ‖A'‖ * (‖τ‖ * (B₆ * C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ *
          ‖u‖)) := by ring
      _ ≤ a₆ * (‖τ‖ * (B₆ * C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖)) :=
          mul_le_mul_of_nonneg_right hA6.le hX
      _ = ‖τ‖ * (B₆ * C₁ * a₆ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
          ring
  refine (add_le_add le_rfl (add_le_add le_rfl e)).trans_eq ?_
  ring

open Classical in
/-- **Witness of** `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so plaquettes
leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site of `Ω₀ ∖ Ω₁`; a site
of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_separated [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
        ∀ τ : A →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) → (∀ u, τ (star u) = star (τ u)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L 1 N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            weightedWilsonActionC (Pi.single · 1) τ
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A)
              (ScaledSup.toFun (B - towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
              curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          ∀ (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le (ι := ι) (A := A) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Generic

section Matrix

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

open Classical in
/-- **CMP 102b (98) at the flat background without the factor `n`** (Proposition 4,
D.md:163–167; at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background
form is owed). WEAKER THAN THE PRINT IN THE CONSTANTS: `a`, `C`, `ϱ₀` depend on `d`, `L` and `n`,
but on `n` ONLY through the constants of the (0.4) chart at `A = Matrix n n ℂ`
(`towerFlatLinearizingMap_spec`, existential after the algebra; its radius is bounded by the
radius of the local logarithm `localLog ℂ (Matrix n n ℂ)`, a choice of the inverse function
theorem); no factor `n` enters otherwise (the r15 form
`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le` had `C = 2 C₁ + n B₆ C₁ a₆`); the print's
constants depend on `d` and `L` (its group is fixed: with `n` fixed they are constants of `d` and
`L`, a READING). Statement: there are `a > 0`, `C ≥ 0` and `ϱ₀` such that for every tower with
`2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order and
every `n × n` matrix field `A′` of the ball (77) (hypotheses of the source): (1) for EVERY trace
`τ` (`τ (u v) = τ (v u)`, `τ (u⋆) = τ (u)⋆`) the functional `V_τ` has at `A′` a derivative with
`‖ℓ(δ_b u)‖ ≤ ‖τ‖ C r² ℓ(b)^{-3} ‖u‖` (`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le`);
(2) at `τ = n⁻¹ tr`, with the SAME `C`, `ℓ δ = ∑_b tr (δ(b) f(b))` with
`‖f(b)‖ ≤ C r² ℓ(b)^{-3}` for every link (trace-norm duality and `‖n⁻¹ tr‖ ≤ 1`; Bałaban's
`δV/δA′ = n f`, RV80 §4). Witness:
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le_separated`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        (∀ τ : Matrix n n ℂ →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) →
          (∀ u, τ (star u) = star (τ u)) →
          ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
            HasFDerivAt (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) ↦
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
                (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                  (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
              ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
            ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : Matrix n n ℂ),
              ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
                ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ * ‖u‖)) ∧
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          ∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le (ι := ι) (A := Matrix n n ℂ) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad ↦
    ⟨fun τ hτ hτs ↦ H ϱ hϱ N K Mc Ω hΩ hN o ho ho' A' hA' r hr hgrad τ hτ hτs, ?_⟩⟩
  have hτ : ∀ u v : Matrix n n ℂ, ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (u * v) =
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (v * u) := fun u v ↦ by
    simp only [_root_.smul_apply, traceCLM_apply, Matrix.trace_mul_comm u v]
  obtain ⟨ℓ, hℓ, hb⟩ := H ϱ hϱ N K Mc Ω hΩ hN o ho ho' A' hA' r hr hgrad _ hτ
    inv_card_smul_traceCLM_star
  have hτ1 := norm_inv_card_smul_traceCLM_le_one (n := n)
  have hsl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := fun l ↦ by
    have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    positivity
  obtain ⟨f, hf, hfb⟩ := Matrix.exists_forall_eq_sum_trace_mul_and_norm_le
    (ℓ ∘L ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm :
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) →L[ℂ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)))
    (fun l ↦ C * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹)
    (fun l ↦ mul_nonneg (mul_nonneg hC (sq_nonneg r)) (hsl l))
    (fun l u ↦ (hb l u).trans (mul_le_of_le_one_left (mul_nonneg (mul_nonneg
      (mul_nonneg hC (sq_nonneg r)) (hsl l)) (norm_nonneg u)) hτ1))
  exact ⟨ℓ, f, hℓ, fun δ ↦ hf (ScaledSup.toFun δ), hfb⟩

open Classical in
/-- **CMP 102b (97) at the flat background for the bonds of `Ω_j`: `|δV/δA′| < C₄ ε₃² (L^j η)^{-3}`
on every link with an end point in `Ω_j`** (Proposition 4, D.md:159–161; at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed). WEAKER THAN THE PRINT IN
THE CONSTANTS: those of
`exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le` (`d`, `L`, and `n` only
through the (0.4) chart), with `C L³` in place of the print's `C₄` and `ϱ₀` raised to at least `1`.
The bonds of `Ω_j` are the links with AT LEAST ONE end point in `Ω_j` (Introduction.md:13): for
every `j ≤ K` and every link `b` with `b.site ∈ Ω_j` or `b.target ∈ Ω_j`,
`‖f(b)‖ ≤ C L³ r² (L^j)^{-3}` (`ℓ(b) ≥ L^{j-1}`:
`Multiscale.pow_le_mul_layerScale_of_add_single_mem`; `η = 1`, `ε₃ ↦ r`, the print's strict
`<` read as `≤` with `r ≥ ‖A′‖`). The r15 form
(`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow`) has the base point only and the
factor `n`. Witness: `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint_separated`.
-/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L K Ω x ^ 2)⁻¹) →
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L K N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le (ι := ι) (n := n) hL
  refine ⟨a, ha, C, hC, max ϱ₀ 1, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad ↦ ?_⟩
  obtain ⟨-, ℓ, f, hℓ, hf, hfb⟩ :=
    H ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A' hA' r hr hgrad
  refine ⟨ℓ, f, hℓ, hf, fun j hj b hb ↦ (hfb b).trans ?_⟩
  calc C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹
      ≤ C * r ^ 2 * ((L : ℝ) ^ 3 * (((L : ℝ) ^ j) ^ 3)⁻¹) :=
        mul_le_mul_of_nonneg_left (Multiscale.inv_layerScale_pow_three_le_of_endpoint hΩ
          ((le_max_right _ _).trans hϱ) hj hb) (mul_nonneg hC (sq_nonneg r))
    _ = C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by ring

open Classical in
/-- **Witness of** `exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so plaquettes
leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site of `Ω₀ ∖ Ω₁`; a site
of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le_separated
    [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
        (∀ τ : Matrix n n ℂ →L[ℂ] ℂ, (∀ u v, τ (u * v) = τ (v * u)) →
          (∀ u, τ (star u) = star (τ u)) →
          ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →L[ℂ] ℂ,
            HasFDerivAt (fun B : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) ↦
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
                (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                  (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
              ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then 1 else 0) * (τ (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
            ∀ (b : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : Matrix n n ℂ),
              ‖ℓ (ScaledSup.ofFun _ (Pi.single b u))‖ ≤
                ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ * ‖u‖)) ∧
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          ∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_norm_single_le_and_trace_norm_le (ι := ι)
      (n := n) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

open Classical in
/-- **Witness of** `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the domain sequence of
`towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside `Ω₀`, so plaquettes
leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site of `Ω₀ ∖ Ω₁`; a site
of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint_separated
    [Nonempty ι]
    (hL : 2 ≤ L) :
    ∃ a > 0, ∃ C ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω), ‖A'‖ < a →
        ∀ r : ℝ, ‖A'‖ ≤ r →
        (∀ (x : ι → ZMod (towerSize L N 1)) (μ ν : ι),
          ‖ScaledSup.toFun A' ⟨x + Pi.single μ 1, ν⟩ - ScaledSup.toFun A' ⟨x, ν⟩‖ ≤
            r * (Multiscale.layerScale L 1 Ω x ^ 2)⁻¹) →
        ∃ ℓ : ScaledSup (layerCurlScaling (Matrix n n ℂ) L 1 N Ω) →L[ℂ] ℂ,
        ∃ f : LatticeLink (ι → ZMod (towerSize L N 1)) ι → Matrix n n ℂ,
          HasFDerivAt (fun B ↦ weightedWilsonActionC (Pi.single · 1)
              ((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (fun p ↦ if p.corners (Pi.single · 1) ⊆
                (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
              (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary (Matrix n n ℂ))
              (ScaledSup.toFun (B - towerFlatVariationalH (Matrix n n ℂ) L 1 N Ω o
                (towerFlatLinearizingMap (Matrix n n ℂ) L 1 N Ω o B))) -
            ∑ p, (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then 1 else 0) * (((Fintype.card n : ℂ)⁻¹ • traceCLM n)
              (curlC (Pi.single · 1) (ScaledSup.toFun B) p *
                curlC (Pi.single · 1) (ScaledSup.toFun B) p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ = ∑ b, (ScaledSup.toFun δ b * f b).trace) ∧
          ∀ j ≤ 1, ∀ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι,
            (b.site ∈ Ω j ∨ b.target (Pi.single · 1) ∈ Ω j) →
            ‖f b‖ ≤ C * (L : ℝ) ^ 3 * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_endpoint (ι := ι)
      (n := n) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Matrix

end LatticeGauge
