/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerActionSplitGradient
public import GibbsMeasure.Mathlib.Analysis.Matrix.TraceNormDualField
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.MomentumBlock

/-!
# CMP 102b (98) and (97) at the flat background: the bound of `δV/δA′`

T. Bałaban, CMP 102 (1985) 277, Proposition 4, (97)–(98) (D.md:155–167), at the flat background
(U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. For `n × n` matrix fields,
the normalised trace `τ = n⁻¹ tr` and the plaquettes of the first domain (`c_p = 1_{p ⊂ Ω₀}`), the
functional `V(B) = 𝒜_c(B − H D(B)) − q_c(B)` of `exists_hasFDerivAt_towerFlatAction_sub_trace` has
at every `A′` of the ball (77) a derivative `ℓ δ = ∑_b tr (δ(b) f(b))` (Bałaban's `δV/δA′` is
`n f`) with the per-link field `f` of size `(-3)`: `‖f(b)‖ ≤ C r² ℓ(b)^{-3}` (98), hence
`‖f(b)‖ ≤ C r² (L^j)^{-3}` on `Ω_j` (97).

The route (`exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv`): `ℓ δ = ℓ_q δ − R′(Z) δ +
R′(Z) (H D′(A′) δ)`. The first two pieces are bounded per link; the third pairs the kernel `g` of
`R′(Z)` (`‖g(l)‖ ≤ C r² ℓ(l)^{-3}`, `Matrix.exists_forall_eq_sum_trace_mul_and_norm_le`) with
`H D′(A′) δ` through P6 (`exists_norm_sum_mul_towerFlatVariationalH_fderiv_le`) and the bound
`‖tr Y‖ ≤ n ‖Y‖`: the constant carries the factor `n`. Then `f` is the kernel of `ℓ` and its
operator norm is bounded by trace-norm duality.

## Main statements

* `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le` (**(98)**).
* `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow` (**(97)**).
* `…_separated`: both on the separated two-layer sequence.
-/

@[expose] public section

open Finset Metric

namespace LatticeGauge

namespace Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {k : ℕ}

omit [DecidableEq ι] [NeZero n] in
/-- **The scale of the cell of a site of `Ω j` is at least `L^j`**: for `j ≤ k` and `x ∈ Ω j`,
`L^j ≤ ℓ(x) = L^{j(x)}` (the layer `j(x)` is the largest index `≤ k` of a domain containing
`x`). -/
theorem pow_le_layerScale_of_mem {L : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset (ι → ZMod n)}
    {x : ι → ZMod n} {j : ℕ} (hjk : j ≤ k) (hx : x ∈ Ω j) :
    (L : ℝ) ^ j ≤ layerScale L k Ω x :=
  pow_le_pow_right₀ (by exact_mod_cast hL) (Nat.le_findGreatest hjk hx)

end Multiscale

section Trace

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The normalised trace has norm at most one** for the `L²` operator norm:
`‖n⁻¹ tr X‖ ≤ ‖X‖` (`‖tr X‖ ≤ n ‖X‖`, `Matrix.norm_trace_le_card_mul_l2_opNorm`). -/
theorem norm_inv_card_smul_traceCLM_le_one :
    ‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun X ↦ ?_
  rw [_root_.smul_apply, traceCLM_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_natCast,
    one_mul]
  rcases Nat.eq_zero_or_pos (Fintype.card n) with h0 | hpos
  · rw [h0, Nat.cast_zero, inv_zero, zero_mul]
    exact norm_nonneg X
  · rw [inv_mul_le_iff₀ (by exact_mod_cast hpos)]
    exact Matrix.norm_trace_le_card_mul_l2_opNorm X

omit [DecidableEq n] in
/-- **The normalised trace is a `⋆`-functional**: `n⁻¹ tr (u⋆) = (n⁻¹ tr u)⋆`. -/
theorem inv_card_smul_traceCLM_star (u : Matrix n n ℂ) :
    ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (star u) =
      star (((Fintype.card n : ℂ)⁻¹ • traceCLM n) u) := by
  simp only [_root_.smul_apply, traceCLM_star, smul_eq_mul, star_mul', star_inv₀, star_natCast]

/-- **A trace pairing of matrix fields is the trace of one matrix**:
`‖∑_b tr (w b * g b)‖ ≤ n ‖∑_b g b * w b‖` (cyclicity, then `‖tr Y‖ ≤ n ‖Y‖`). -/
theorem norm_sum_trace_mul_le_card_mul {β : Type*} [Fintype β] (w g : β → Matrix n n ℂ) :
    ‖∑ b, (w b * g b).trace‖ ≤ Fintype.card n * ‖∑ b, g b * w b‖ := by
  rw [show ∑ b, (w b * g b).trace = (∑ b, g b * w b).trace by
    rw [Matrix.trace_sum]
    exact Finset.sum_congr rfl fun b _ ↦ Matrix.trace_mul_comm _ _]
  exact Matrix.norm_trace_le_card_mul_l2_opNorm _

end Trace

section Tower

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L] {n : Type*} [Fintype n]
  [DecidableEq n]

open Classical in
/-- **CMP 102b (98) at the flat background: `|δV/δA′|_(-3) ≤ C₄ ε₃²`** (Proposition 4, D.md:163–167;
at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed).
WEAKER THAN THE PRINT IN THE CONSTANTS: `a`, `C` depend on `d`, `L` and `n` (through the constants
of the (0.4) chart at `A = Matrix n n ℂ`, existential after `n`, and through the factor `n` of the
trace pairing in the P6 step: `C = 2 C₁ + n B₆ C₁ a₆`), the print's on `d` and `L` only (its group
is fixed: with `n` fixed they are constants of `d` and `L`, a READING); `ϱ₀` is the print's
`R₁ M₁` of (1) (Introduction.md:11–13), a standing hypothesis. Statement: there are `a > 0`,
`C ≥ 0` and `ϱ₀` such that for every tower with `2 (R + 1) ≤ L N`, every depth, every domain
sequence with `ϱ ≥ ϱ₀`, every complete axial order and every `n × n` matrix field `A′` of the ball
(77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences at most `r ℓ⁻²`: hypotheses of the source;
the print's fields take values in `𝔤^c`), the functional
`V(B) = 𝒜_c(B − H D(B)) − ½ ∑_{p ⊂ Ω₀} n⁻¹ tr (curl B(p)²)` (`D` the linearising map of (0.4), `H`
the flat `H`) has at `A′` a derivative `ℓ δ = ∑_b tr (δ(b) f(b))` (Bałaban's `δV/δA′ = n f`, RV80
§4) with `‖f(b)‖ ≤ C r² ℓ(b)^{-3}` for every link `b`: the `(-3)` norm of `f` is at most `C r²`,
`ε₃ ↦ r`, `L^{j(b)} η ↦ ℓ(b)`. For `Ω₀` a proper subset of the torus `H` is that of the torus
geometry (Divergences E2-ROUTE). Witness on a domain sequence with a non-vacuous separation and a
proper first domain: `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_separated`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le [Nonempty ι] (hL : 2 ≤ L) :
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
          ∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L K Ω b.site ^ 3)⁻¹ := by
  obtain ⟨a₁, ha₁, C₁, hC₁, ϱ₁, H₁⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv (ι := ι) (A := Matrix n n ℂ) hL
  obtain ⟨a₆, ha₆, B₆, hB₆, ϱ₆, H₆⟩ :=
    exists_norm_sum_mul_towerFlatVariationalH_fderiv_le (ι := ι) (A := Matrix n n ℂ) hL
  refine ⟨min a₁ a₆, lt_min ha₁ ha₆, 2 * C₁ + Fintype.card n * B₆ * C₁ * a₆, by positivity,
    max ϱ₁ ϱ₆, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad ↦ ?_⟩
  have hA1 : ‖A'‖ < a₁ := hA'.trans_le (min_le_left _ _)
  have hA6 : ‖A'‖ < a₆ := hA'.trans_le (min_le_right _ _)
  have hτ : ∀ u v : Matrix n n ℂ, ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (u * v) =
      ((Fintype.card n : ℂ)⁻¹ • traceCLM n) (v * u) := fun u v ↦ by
    simp only [_root_.smul_apply, traceCLM_apply, Matrix.trace_mul_comm u v]
  obtain ⟨ℓ, hℓ, hform, hbq, hbR⟩ := H₁ ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho'
    A' hA1 r hr hgrad _ hτ inv_card_smul_traceCLM_star
  have hτ1 := norm_inv_card_smul_traceCLM_le_one (n := n)
  have hsl : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := fun l ↦ by
    have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    positivity
  -- the kernel `g` of `R′(Z)`: a field of size `(-3)`
  obtain ⟨g, hg, hgb⟩ := Matrix.exists_forall_eq_sum_trace_mul_and_norm_le _
    (fun l ↦ ‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ *
      (C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹))
    (fun l ↦ mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg hC₁ (sq_nonneg r)) (hsl l)))
    (fun l u ↦ (hbR l u).trans_eq (mul_assoc _ _ _).symm)
  -- `ℓ` on one link
  have hlink : ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : Matrix n n ℂ),
      ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
        (2 * C₁ + Fintype.card n * B₆ * C₁ * a₆) * r ^ 2 *
          (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    intro l u
    have h1 := hbq l u
    have h2 := hbR l u
    have h3 := H₆ ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A' hA6 g
      (‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ * (C₁ * r ^ 2))
      (mul_nonneg (norm_nonneg _) (mul_nonneg hC₁ (sq_nonneg r)))
      (fun l' ↦ (hgb l').trans_eq (mul_assoc _ _ _).symm) l u
    have h4 := (norm_sum_trace_mul_le_card_mul _ g).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (Fintype.card n)))
    rw [hform, ScaledSup.toFun_ofFun, map_sub, hg (ScaledSup.toFun (towerFlatVariationalH
      (Matrix n n ℂ) L K N Ω o (fderiv ℂ (towerFlatLinearizingMap (Matrix n n ℂ) L K N Ω o) A'
        (ScaledSup.ofFun _ (Pi.single l u)))))]
    refine (norm_sub_le _ _).trans ((add_le_add h1 ((norm_sub_le _ _).trans
      (add_le_add h2 h4))).trans ?_)
    · have hX : 0 ≤ C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg hC₁ (sq_nonneg r)) (hsl l)) (norm_nonneg u)
      have e1 := mul_le_of_le_one_left hX hτ1
      have hW0 : 0 ≤ B₆ * C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hB₆ hC₁) (sq_nonneg r)) (hsl l))
          (norm_nonneg u)
      have e3 : ‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ * ‖A'‖ ≤ 1 * a₆ :=
        mul_le_mul hτ1 hA6.le (norm_nonneg _) zero_le_one
      have e2 : (Fintype.card n : ℝ) * (B₆ * (‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ *
          (C₁ * r ^ 2)) * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) ≤
          Fintype.card n * B₆ * C₁ * a₆ * r ^ 2 *
            (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
        calc (Fintype.card n : ℝ) * (B₆ * (‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ *
              (C₁ * r ^ 2)) * ‖A'‖ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) =
            (Fintype.card n : ℝ) * ((‖(Fintype.card n : ℂ)⁻¹ • traceCLM n‖ * ‖A'‖) *
              (B₆ * C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖)) := by
              ring
          _ ≤ (Fintype.card n : ℝ) * ((1 * a₆) *
              (B₆ * C₁ * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right e3 hW0) (Nat.cast_nonneg _)
          _ = _ := by ring
      linarith
  obtain ⟨f, hf, hfb⟩ := Matrix.exists_forall_eq_sum_trace_mul_and_norm_le
    (ℓ ∘L ((ScaledSup.equiv (layerCurlScaling (Matrix n n ℂ) L K N Ω)).symm :
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) →L[ℂ]
        ScaledSup (layerCurlScaling (Matrix n n ℂ) L K N Ω)))
    (fun l ↦ (2 * C₁ + Fintype.card n * B₆ * C₁ * a₆) * r ^ 2 *
      (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹)
    (fun l ↦ mul_nonneg (mul_nonneg (by positivity) (sq_nonneg r)) (hsl l))
    (fun l u ↦ hlink l u)
  exact ⟨ℓ, f, hℓ, fun δ ↦ hf (ScaledSup.toFun δ), hfb⟩

open Classical in
/-- **CMP 102b (97) at the flat background: `|δV/δA′| < C₄ ε₃² (L^j η)^{-3}` on `Ω_j`**
(Proposition 4, D.md:159–161; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed), from (98) per link: the constants and the reading of
`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le` (WEAKER THAN THE PRINT IN THE CONSTANTS:
they depend on `d`, `L` and `n`), and for every `j ≤ K` and every link `b` with base point in
`Ω_j`, `‖f(b)‖ ≤ C r² (L^j)^{-3}` (`ℓ(b) ≥ L^j` there, `Multiscale.pow_le_layerScale_of_mem`;
`η = 1`, `ε₃ ↦ r`, the print's strict `<` read as `≤` with `r ≥ ‖A′‖`). READING: the print's bonds
of `Ω_j` have at least one end point in `Ω_j` (Introduction.md:13); here the base point. Witness:
`exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_separated`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow [Nonempty ι] (hL : 2 ≤ L) :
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
          ∀ j ≤ K, ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι, b.site ∈ Ω j →
            ‖f b‖ ≤ C * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a, ha, C, hC, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le (ι := ι) (n := n) hL
  refine ⟨a, ha, C, hC, ϱ₀, fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad ↦ ?_⟩
  obtain ⟨ℓ, f, hℓ, hf, hfb⟩ := H ϱ hϱ N K Mc Ω hΩ hN o ho ho' A' hA' r hr hgrad
  refine ⟨ℓ, f, hℓ, hf, fun j hj b hb ↦ (hfb b).trans ?_⟩
  have hLj : (0 : ℝ) < (L : ℝ) ^ j := pow_pos (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hle := Multiscale.pow_le_layerScale_of_mem (by omega : 1 ≤ L) hj hb
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hLj 3) (pow_le_pow_left₀ hLj.le hle 3))
    (mul_nonneg hC (sq_nonneg r))

open Classical in
/-- **Witness of** `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, so plaquettes leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site
of `Ω₀ ∖ Ω₁`; a site of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_separated
    [Nonempty ι] (hL : 2 ≤ L) :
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
          ∀ b, ‖f b‖ ≤ C * r ^ 2 * (Multiscale.layerScale L 1 Ω b.site ^ 3)⁻¹ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le (ι := ι)
      (n := n) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

open Classical in
/-- **Witness of** `exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, so plaquettes leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site
of `Ω₀ ∖ Ω₁`; a site of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow_separated
    [Nonempty ι] (hL : 2 ≤ L) :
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
          ∀ j ≤ 1, ∀ b : LatticeLink (ι → ZMod (towerSize L N 1)) ι, b.site ∈ Ω j →
            ‖f b‖ ≤ C * r ^ 2 * (((L : ℝ) ^ j) ^ 3)⁻¹ := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_trace_norm_le_pow (ι := ι)
      (n := n) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
