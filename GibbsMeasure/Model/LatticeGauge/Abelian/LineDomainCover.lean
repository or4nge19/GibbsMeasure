/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCube

/-!
# The total-connection domain along the reduction of the torus

QED3.tex 31a47c5 l.12941–12944: "For the inverse domain, pull back its decomposition
`A = A_0 + A_1` and the real gauge on each neighborhood of side `11M < ℓ_1`; its local gradient
identity and all sup bounds remain unchanged." The inverse domain is the total-connection domain
`IsLocallyGaugeBounded` (NLM1's `G̃_k`). Along the reduction `p : (ℤ/nP)^ι → (ℤ/nN)^ι`, `N ∣ P`,
with the `M`-cubes of blocks of the smaller torus aligned (`M ∣ N`), the pullback `B ∘ p` of a
connection in the domain is in the domain with the same constants: `B₀ ∘ p + B₁ ∘ p`, with the
real gauge `ν ∘ p` on every enlarged cube, whose gradient is `(∇ν) ∘ p`.

* `LatticeGauge.Abelian.cubeCentre_torusReduce`: the centre block of an `M`-cube commutes with
  the reduction;
* `LatticeGauge.Abelian.torusReduce_mem_enlargedCube`: the reduction maps an enlarged cube into
  the enlarged cube of the reduced block;
* `LatticeGauge.Abelian.IsLocallyGaugeBounded.comp_torusReduce`: the pullback of the domain;
* `LatticeGauge.Abelian.IsLocallyRegular.comp_torusReduce`: local regularity on `S` pulls back to
  local regularity on the preimage of `S`, with the same bounds;
* `LatticeGauge.Abelian.IsSplitGaugeRegular.comp_torusReduce`: the pullback of the gauge domain
  `R̃_k` (l.12941, "Pullback preserves ... the connection domains").
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

omit [Fintype ι] [LinearOrder ι] in
/-- **The centre block of an `M`-cube commutes with the reduction** `(ℤ/P)^ι → (ℤ/N)^ι` when the
`M`-cubes of the smaller torus are aligned, `M ∣ N ∣ P`. -/
theorem cubeCentre_torusReduce {N P M : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) (hM : M ∣ N)
    (z : ι → ZMod P) :
    cubeCentre M (torusReduce ι h z) = torusReduce ι h (cubeCentre M z) := by
  funext σ
  change ((((torusReduce ι h z σ).val / M * M + (M - 1) / 2 : ℕ)) : ZMod N) =
    ZMod.castHom h (ZMod N) ((((z σ).val / M * M + (M - 1) / 2 : ℕ) : ZMod P))
  rw [val_torusReduce, map_natCast]
  obtain ⟨q, rfl⟩ := hM
  have hM0 : 0 < M := Nat.pos_of_ne_zero (left_ne_zero_of_mul (NeZero.ne (M * q)))
  have key : (z σ).val / M * M =
      (z σ).val % (M * q) / M * M + M * q * ((z σ).val / (M * q)) := by
    conv_lhs => rw [← Nat.mod_add_div (z σ).val (M * q)]
    rw [mul_assoc M q, Nat.add_mul_div_left _ _ hM0]
    ring
  rw [ZMod.natCast_eq_natCast_iff', key,
    show (z σ).val % (M * q) / M * M + M * q * ((z σ).val / (M * q)) + (M - 1) / 2 =
      (z σ).val % (M * q) / M * M + (M - 1) / 2 + M * q * ((z σ).val / (M * q)) by ring,
    Nat.add_mul_mod_self_left]

omit [LinearOrder ι] in
/-- **The reduction maps an enlarged cube into the enlarged cube of the reduced block**: for
`N ∣ P` and `M ∣ N`, a site of `(ℤ/nP)^ι` whose block is within `⌊M / 2⌋ + R` of the centre of
the `M`-cube of `z₀` reduces to a site whose block is within `⌊M / 2⌋ + R` of the centre of the
`M`-cube of the reduced block (block indices and centres commute with the reduction, and the
periodic absolute value does not increase). -/
theorem torusReduce_mem_enlargedCube {n N P M : ℕ} [NeZero n] [NeZero N] [NeZero P]
    (h : N ∣ P) (hM : M ∣ N) {R : ℝ} {z₀ : ι → ZMod P} {y : ι → ZMod (n * P)}
    (hy : y ∈ enlargedCube n P M z₀ R) :
    torusReduce ι (mul_dvd_mul_left n h) y ∈ enlargedCube n N M (torusReduce ι h z₀) R := by
  simp only [enlargedCube, torusBlockBall, Set.mem_ofPred_eq] at hy ⊢
  rw [torusBlockIndex_torusReduce h, cubeCentre_torusReduce h hM]
  refine le_trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun σ ↦ ?_) hy
  refine le_trans ?_ (norm_le_pi_norm (fun σ ↦
    (torusBlockIndex n P y σ - cubeCentre M z₀ σ).valMinAbs) σ)
  rw [torusReduce_apply, torusReduce_apply, ← map_sub]
  have hle := ZMod.natAbs_valMinAbs_castHom_le h (torusBlockIndex n P y σ - cubeCentre M z₀ σ)
  rw [Int.norm_eq_abs, Int.norm_eq_abs, ← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs,
    Int.abs_eq_natAbs]
  exact_mod_cast hle

/-- **The total-connection domain is preserved by the pullback along the reduction of the torus**
(QED3.tex 31a47c5 l.12941–12944, the inverse domain). WHAT OF THE PRINT IT IS (first): the
sentence for NLM1's `G̃_k` (`IsLocallyGaugeBounded`, closed bounds) at any enlargement `R` of the
`M`-cubes, with the alignment `M ∣ N` of the `M`-cubes of blocks of the smaller torus (the print's
`ℓ_i / (LM)` integers, l.12926); the print's `11 M < ℓ_1` is NOT USED (it is needed for a lift of
a local gauge from the cover, not for the pullback). CONCLUSION: if `B` on `(ℤ/nN)^ι` is in the
domain with constants `(M, R, t)`, so is `B ∘ p` on `(ℤ/nP)^ι`, `N ∣ P`, with the same
constants. -/
theorem IsLocallyGaugeBounded.comp_torusReduce {n N P M : ℕ} [NeZero n] [NeZero N] [NeZero P]
    (h : N ∣ P) (hM : M ∣ N) {R t : ℝ} {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hB : IsLocallyGaugeBounded n N M R t B) :
    IsLocallyGaugeBounded n P M R t
      fun l ↦ B ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ := by
  obtain ⟨B₀, B₁, rfl, hre, hB₁, h₀⟩ := hB
  refine ⟨fun l ↦ B₀ ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩,
    fun l ↦ B₁ ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩, rfl, fun l ↦ hre _,
    fun l ↦ hB₁ _, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ (torusReduce ι h z₀)
  refine ⟨fun y ↦ ν (torusReduce ι (mul_dvd_mul_left n h) y), fun y hy μ hyμ ↦ ?_⟩
  have hyμ' := torusReduce_mem_enlargedCube h hM hyμ
  rw [map_add, torusReduce_single] at hyμ'
  have hg : gradient (Pi.single · 1) (fun y ↦ ν (torusReduce ι (mul_dvd_mul_left n h) y))
      ⟨y, μ⟩ = gradient (Pi.single · 1) ν ⟨torusReduce ι (mul_dvd_mul_left n h) y, μ⟩ := by
    simp only [gradient_apply, LatticeLink.target, map_add, torusReduce_single]
  rw [hg]
  exact hν _ (torusReduce_mem_enlargedCube h hM hy) μ hyμ'

/-- **Local regularity is pulled back along the reduction of the torus**: if `B` on `(ℤ/m)^ι` is
locally regular on `S` with the bounds `(θ, t₁, t₂, t₃)` at scale `n`, then `B ∘ p` on
`(ℤ/m')^ι`, `m ∣ m'`, is locally regular on `p⁻¹(S)` with the same bounds: the reduction maps
unit steps to unit steps and integer displacements to the same integer displacements. -/
theorem IsLocallyRegular.comp_torusReduce {m m' n : ℕ} (h : m ∣ m') {S : Set (ι → ZMod m)}
    {θ t₁ t₂ t₃ : ℝ} {B : LatticeLink (ι → ZMod m) ι → ℂ}
    (hB : IsLocallyRegular n S θ t₁ t₂ t₃ B) :
    IsLocallyRegular n (torusReduce ι h ⁻¹' S) θ t₁ t₂ t₃
      fun l ↦ B ⟨torusReduce ι h l.site, l.dir⟩ := by
  have hc : ∀ r : ι → ℤ, torusReduce ι h (fun σ ↦ (r σ : ZMod m')) = fun σ ↦ (r σ : ZMod m) :=
    fun r ↦ funext fun σ ↦ by simp only [torusReduce_apply, map_intCast]
  obtain ⟨h1, h2, h3⟩ := hB
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · simp only [Set.mem_preimage, map_add, torusReduce_single] at hy hyμ
    exact h1 _ hy μ hyμ
  · simp only [Set.mem_preimage, map_add, torusReduce_single] at hy hyα hyμ hyαμ ⊢
    exact h2 _ hy α hyα μ hyμ hyαμ
  · simp only [Set.mem_preimage, map_add, torusReduce_single, hc] at hy hyα hyr hyrα
    simp only [Set.mem_preimage, map_add, torusReduce_single, hc] at hyμ hyαμ hyrμ hyrαμ ⊢
    exact h3 _ r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ

/-- **The gauge domain is preserved by the pullback along the reduction of the torus** (QED3.tex
31a47c5 l.12941, "Pullback preserves the parameter polydisc and the connection domains", the
clause for the first connection domain, NLM1's `R̃_k` as `IsSplitGaugeRegular` with closed
bounds): for `N ∣ P` and `M ∣ N`, if `B` on `(ℤ/nN)^ι` is in the domain with the constants
`(M, R, θ, t₁, t₂, t₃, u₁, u₂, u₃)`, so is `B ∘ p` on `(ℤ/nP)^ι`, with the decomposition
`B₀ ∘ p + B₁ ∘ p` and the real potential `ν ∘ p` on every enlarged cube. -/
theorem IsSplitGaugeRegular.comp_torusReduce {n N P M : ℕ} [NeZero n] [NeZero N] [NeZero P]
    (h : N ∣ P) (hM : M ∣ N) {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hB : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) :
    IsSplitGaugeRegular n P M R θ t₁ t₂ t₃ u₁ u₂ u₃
      fun l ↦ B ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ := by
  obtain ⟨B₀, B₁, rfl, hre, hB₁, h₀⟩ := hB
  refine ⟨fun l ↦ B₀ ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩,
    fun l ↦ B₁ ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩, rfl, fun l ↦ hre _,
    (hB₁.comp_torusReduce (mul_dvd_mul_left n h)).mono (fun _ _ ↦ trivial) le_rfl le_rfl
      le_rfl, fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ (torusReduce ι h z₀)
  refine ⟨fun y ↦ ν (torusReduce ι (mul_dvd_mul_left n h) y), ?_⟩
  have hfun : (fun l : LatticeLink (ι → ZMod (n * P)) ι ↦
      B₀ ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ -
        (gradient (Pi.single · 1) (fun y ↦ ν (torusReduce ι (mul_dvd_mul_left n h) y)) l : ℂ)) =
      fun l ↦ B₀ ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ -
        (gradient (Pi.single · 1) ν ⟨torusReduce ι (mul_dvd_mul_left n h) l.site, l.dir⟩ : ℂ) := by
    funext l
    simp only [gradient_apply, LatticeLink.target, map_add, torusReduce_single]
  exact (congrArg (IsLocallyRegular n (enlargedCube n P M z₀ R) θ u₁ u₂ u₃) hfun).mpr
    ((hν.comp_torusReduce (mul_dvd_mul_left n h)).mono
      (fun _ hy ↦ torusReduce_mem_enlargedCube h hM hy) le_rfl le_rfl le_rfl)

end LatticeGauge.Abelian
