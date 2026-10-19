/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AdaptedTorus
public import GibbsMeasure.Model.LatticeGauge.ReflectionPositivity
import Mathlib.Tactic.Group

/-!
# Diagonal reflection positivity of the Wilson weight

On a torus `ℤᵈ ⧸ Γ` split along `e_τ - e_σ` with period `m > 1` (`LatticeGauge.AdaptedTorus`),
the reflection `Θ U = U ∘ diagLinkRefl` across `x_τ - x_σ = k` permutes the link variables, each
moved link and plaquette lies in exactly one closed half, and the fixed plaquettes outside the
closed half are the `(τ, σ)`-plaquettes at the sites of the two fixed planes. Such a plaquette is
cut: its holonomy is `g U * (g (Θ U))⁻¹` or the inverse for the two-link path `g = diagCutPath`
from `x` through its corner in the open positive half
(`re_trace_squareHolonomy_of_diagRefl_eq_self`). Osterwalder–Seiler
(`integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg`) then gives diagonal reflection positivity
of the Wilson weight for every bounded observable of the closed half, any finite link law,
`β ≥ 0` and unitary `ρ` (`integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_nonneg`).
Unlike the link-plane reflection `gaugeReflAt`, no midpoint split is needed.

Both fixed planes are what the split buys: for `m > 1` a link of the closed half is fixed or its
image is not in it. A link `l ≠ Θ l` with both `l` and `Θ l` in the closed half carries the
observable `F = f (U l) - f (U (Θ l))`, `F ∘ Θ = -F`, against the inequality. The cubic torus
`(ℤ/N)ᵈ` is split along no diagonal (`not_forall_dvd_sub_of_smul_single_mem`). For `m = 1` the
closed half is the whole torus, a link `l ≠ Θ l` joins the two planes, and this observable breaks
the inequality for every `β` and every link law charging a set and its complement
(`exists_re_integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_neg`).
-/

public section

open MeasureTheory Matrix
open scoped ComplexOrder ComplexConjugate

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {k : ℤ} {m : ℕ}

section CutPath

variable {G 𝕜 n : Type*} [Group G] [RCLike 𝕜] [Fintype n] [DecidableEq n]

variable {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ} {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}

/-- The path through the closed positive half of the `(τ, σ)`-plaquette at a site `x` of a fixed
plane: `x → x + e_τ → x + e_τ + e_σ` on `c ≡ 0`, else `x → x + e_σ → x + e_σ + e_τ`. -/
@[expose]
def diagCutPath (τ σ : Fin d) (k : ℤ) {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : G :=
  if diagCoord τ σ k hdvd x = 0 then U ⟨x, τ⟩ * U ⟨x + (Pi.single τ 1 : Fin d → ℤ), σ⟩
  else U ⟨x, σ⟩ * U ⟨x + (Pi.single σ 1 : Fin d → ℤ), τ⟩

theorem measurable_diagCutPath [MeasurableSpace G] [MeasurableMul₂ G] (x : (Fin d → ℤ) ⧸ Γ) :
    Measurable (diagCutPath (G := G) τ σ k hdvd x) := by
  unfold diagCutPath
  split_ifs <;> fun_prop

/-- The cut path at a fixed site runs in the closed positive half. -/
theorem dependsOn_diagCutPath [NeZero m] (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ) {x : (Fin d → ℤ) ⧸ Γ}
    (hx : diagRefl τ σ k hswap x = x) :
    DependsOn (diagCutPath (G := G) τ σ k hdvd x) (diagPosLinks τ σ k hdvd) := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  intro U U' hU
  unfold diagCutPath
  split_ifs with h0
  · have h₁ : (diagCoord τ σ k hdvd (x + (Pi.single τ 1 : Fin d → ℤ))).val ≤ m := by
      rw [diagCoord_add_single_left hτσ, h0, zero_add, ZMod.val_one_eq_one_mod]
      exact (Nat.mod_le _ _).trans (NeZero.one_le)
    have h₂ : (diagCoord τ σ k hdvd (x + (Pi.single τ 1 : Fin d → ℤ) +
        (Pi.single σ 1 : Fin d → ℤ))).val ≤ m := by
      rw [diagCoord_add_single_right hτσ, diagCoord_add_single_left hτσ, h0, add_sub_cancel_right,
        ZMod.val_zero]
      exact Nat.zero_le _
    have h₀ : (diagCoord τ σ k hdvd x).val ≤ m := by
      rw [h0, ZMod.val_zero]
      exact Nat.zero_le _
    rw [hU ⟨x, τ⟩ ⟨h₀, h₁⟩, hU ⟨x + (Pi.single τ 1 : Fin d → ℤ), σ⟩ ⟨h₁, h₂⟩]
  · have hc : diagCoord τ σ k hdvd x = m :=
      ((diagRefl_eq_self_iff hτσ hmem (hdvd := hdvd)).1 hx).resolve_left h0
    have h₀ : (diagCoord τ σ k hdvd x).val ≤ m := by
      rw [hc, ZMod.val_cast_of_lt hm]
    have h₁ : (diagCoord τ σ k hdvd (x + (Pi.single σ 1 : Fin d → ℤ))).val ≤ m := by
      rw [diagCoord_add_single_right hτσ, hc, ZMod.val_sub_one_eq_ite, ZMod.val_cast_of_lt hm]
      split_ifs <;> omega
    have h₂ : (diagCoord τ σ k hdvd (x + (Pi.single σ 1 : Fin d → ℤ) +
        (Pi.single τ 1 : Fin d → ℤ))).val ≤ m := by
      rw [diagCoord_add_single_left hτσ, diagCoord_add_single_right hτσ, sub_add_cancel]
      exact h₀
    rw [hU ⟨x, σ⟩ ⟨h₀, h₁⟩, hU ⟨x + (Pi.single σ 1 : Fin d → ℤ), τ⟩ ⟨h₁, h₂⟩]

/-- **A square across a fixed plane is a Gram term.** At a site fixed by `R`, the
`(τ, σ)`-square has the character of `g U * (g (U ∘ diagLinkRefl))⁻¹` for the cut path
`g = diagCutPath`: `Θ` maps the half path through `x + e_τ` onto the one through `x + e_σ`. -/
theorem re_trace_squareHolonomy_of_diagRefl_eq_self (ρ : G →* unitaryGroup n 𝕜)
    {x : (Fin d → ℤ) ⧸ Γ} (hx : diagRefl τ σ k hswap x = x)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    RCLike.re (trace (ρ (squareHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U x τ σ) :
      Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (diagCutPath τ σ k hdvd x U *
        (diagCutPath τ σ k hdvd x (U ∘ diagLinkRefl τ σ k hswap))⁻¹) : Matrix n n 𝕜)) := by
  have hτ : diagRefl τ σ k hswap (x + (Pi.single τ 1 : Fin d → ℤ)) =
      x + (Pi.single σ 1 : Fin d → ℤ) := by
    rw [diagRefl_add_single, hx, Equiv.swap_apply_left]
  have hσ : diagRefl τ σ k hswap (x + (Pi.single σ 1 : Fin d → ℤ)) =
      x + (Pi.single τ 1 : Fin d → ℤ) := by
    rw [diagRefl_add_single, hx, Equiv.swap_apply_right]
  have key : diagCutPath τ σ k hdvd x U *
      (diagCutPath τ σ k hdvd x (U ∘ diagLinkRefl τ σ k hswap))⁻¹ =
      if diagCoord τ σ k hdvd x = 0 then
        squareHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U x τ σ
      else squareHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U x σ τ := by
    unfold diagCutPath
    split_ifs <;>
      simp only [squareHolonomy, Function.comp_apply, diagLinkRefl_apply, hx, hτ, hσ,
        Equiv.swap_apply_left, Equiv.swap_apply_right] <;>
      group
  rw [key]
  split_ifs
  · rfl
  · rw [squareHolonomy_swap, map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]

end CutPath

/-! ### Reflection positivity -/

section ReflectionPositivity

variable {G 𝕜 n : Type*} [Group G] [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Diagonal reflection positivity of the Wilson weight on a split torus** (Osterwalder–Seiler).
On `ℤᵈ ⧸ Γ`, `Γ` split along `e_τ - e_σ` with period `m > 1`, with
i.i.d. links of any finite law `ν` (Haar measure of a compact group, say),
`0 ≤ ∫ conj (F (U ∘ Θ)) * F U * exp (β * ∑ₚ re tr ρ (U_p))` for `β ≥ 0`, unitary `ρ`, and every
bounded `F` of the links of the closed half `c ∈ {0, …, m}`. `Θ` permutes the link variables
without inverting any; the moved links and plaquettes are each in exactly one closed half, and
the fixed plaquettes not in the closed half are the cut `(τ, σ)`-plaquettes of the two planes, Gram
terms in the cut path. `1 < m` keeps a link from joining the two planes; for `m = 1` the
inequality fails (`exists_re_integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_neg`). -/
theorem integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_nonneg
    [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {ν : Measure G} [IsFiniteMeasure ν] (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) {β : ℝ} (hβ : 0 ≤ β)
    {F : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → 𝕜} (hF : Measurable F)
    (hFP : DependsOn F (diagPosLinks τ σ k hdvd)) {C : ℝ} (hC : ∀ U, ‖F U‖ ≤ C) :
    0 ≤ ∫ U, conj (F (U ∘ diagLinkRefl τ σ k fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ)) *
      F U * Real.exp (β * ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
        RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p) :
          Matrix n n 𝕜))) ∂Measure.pi fun _ ↦ ν := by
  have : NeZero m := ⟨by omega⟩
  have hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ := fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ
  -- the plaquettes of the closed half see only its links
  have hQ : ∀ p ∈ diagPosPlaquettes τ σ k hdvd,
      DependsOn (fun U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G ↦
        plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p)
          (diagPosLinks τ σ k hdvd) := by
    rintro ⟨x, μ₁, μ₂, h⟩ ⟨h₀, h₁, h₂, h₃⟩ U U' hU
    have h₃' : x + (Pi.single μ₂ 1 : Fin d → ℤ) + (Pi.single μ₁ 1 : Fin d → ℤ) ∈
        diagPosHalf τ σ k hdvd := by
      rwa [add_right_comm]
    simp only [plaquetteHolonomy, squareHolonomy, Function.comp_apply]
    rw [hU ⟨x, μ₁⟩ ⟨h₀, h₁⟩, hU ⟨x + (Pi.single μ₁ 1 : Fin d → ℤ), μ₂⟩ ⟨h₁, h₃⟩,
      hU ⟨x + (Pi.single μ₂ 1 : Fin d → ℤ), μ₁⟩ ⟨h₂, h₃'⟩, hU ⟨x, μ₂⟩ ⟨h₀, h₂⟩]
  -- the fixed plaquettes outside the closed half are cut `(τ, σ)`-plaquettes
  have hcut : ∀ p, diagPlaquetteRefl τ σ k hswap p = p → p ∉ diagPosPlaquettes τ σ k hdvd →
      ∀ U, RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p) :
        Matrix n n 𝕜)) =
        RCLike.re (trace (ρ (diagCutPath τ σ k hdvd p.site U *
          (diagCutPath τ σ k hdvd p.site (U ∘ diagLinkRefl τ σ k hswap))⁻¹) : Matrix n n 𝕜)) := by
    rintro ⟨x, μ₁, μ₂, h⟩ hp hQp U
    obtain ⟨hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h₁τ, h₁σ, h₂τ, h₂σ⟩⟩ :=
      (diagPlaquetteRefl_eq_self_iff hτσ h).1 hp
    · exact re_trace_squareHolonomy_of_diagRefl_eq_self ρ hx U
    · simp only [plaquetteHolonomy]
      rw [squareHolonomy_swap, map_inv, UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]
      exact re_trace_squareHolonomy_of_diagRefl_eq_self ρ hx U
    · refine absurd ?_ hQp
      have hc := (diagRefl_eq_self_iff hτσ hmem (hdvd := hdvd)).1 hx
      have hx₀ : x ∈ diagPosHalf τ σ k hdvd := by
        rcases hc with hc | hc <;> simp [diagPosHalf, hc, ZMod.val_cast_of_lt
          (show m < 2 * m by omega)]
      simp only [diagPosPlaquettes, Set.mem_ofPred_eq, diagPosHalf] at hx₀ ⊢
      simp only [diagCoord_add_single_of_ne h₁τ h₁σ, diagCoord_add_single_of_ne h₂τ h₂σ]
      exact ⟨hx₀, hx₀, hx₀, hx₀⟩
  have h := integral_pi_conj_comp_mul_mul_exp_re_trace_nonneg (ν := fun _ ↦ ν)
    (P := diagPosLinks τ σ k hdvd) (diagLinkRefl τ σ k hswap) (fun _ ↦ rfl)
    (fun _ hl ↦ mem_diagPosLinks_iff_diagLinkRefl_not_mem hτσ hm hmem hl) ρ hρ
    (hol := fun (p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)) U ↦
      plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p)
    (fun p ↦ measurable_plaquetteHolonomy _ p)
    (diagPlaquetteRefl τ σ k hswap) (Q := diagPosPlaquettes τ σ k hdvd)
    (fun _ hp ↦ mem_diagPosPlaquettes_iff_diagPlaquetteRefl_not_mem hτσ hm hmem hp) hQ
    (fun p _ U ↦ re_trace_plaquetteHolonomy_diagPlaquetteRefl ρ U p)
    (g := fun p ↦ diagCutPath τ σ k hdvd p.site) (fun _ _ _ ↦ measurable_diagCutPath _)
    (fun p hp _ ↦ dependsOn_diagCutPath hτσ hmem
      ((diagPlaquetteRefl_eq_self_iff hτσ p.dir1_lt_dir2).1 hp).1)
    (fun p hp hQp ↦ hcut p hp hQp) hβ hF hFP hC
  exact h

/-- **`1 < m` is forced.** For `m = 1` every site has `c ∈ {0, 1}`, so the closed half is the
whole torus: the link `l = ⟨0, τ⟩` and its image `Θ l = ⟨R 0, σ⟩ ≠ l` both lie in it, and
`F U = 1_A (U l) - 1_A (U (Θ l))` has `F (U ∘ Θ) = -F U`. The Wilson integral is then
`-∫ ‖F‖² w < 0`, for every `β` and every finite link law charging both `A` and `Aᶜ`. -/
theorem exists_re_integral_conj_comp_diagLinkRefl_mul_mul_exp_re_trace_neg
    [Fintype ((Fin d → ℤ) ⧸ Γ)] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {ν : Measure G} [IsFiniteMeasure ν] (hτσ : τ ≠ σ) (hm : m = 1)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) (ρ : G →* unitaryGroup n 𝕜)
    (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n 𝕜) i j) (β : ℝ) {A : Set G}
    (hA : MeasurableSet A) (hA₀ : ν A ≠ 0) (hA₁ : ν Aᶜ ≠ 0) :
    ∃ F : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → 𝕜, Measurable F ∧
      DependsOn F (diagPosLinks τ σ k hdvd) ∧ (∀ U, ‖F U‖ ≤ 1) ∧
      RCLike.re (∫ U, conj (F (U ∘ diagLinkRefl τ σ k fun _ hγ ↦
        comp_swap_mem_of_dvd hmem hdvd hγ)) * F U *
          Real.exp (β * ∑ p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
            RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U p) :
              Matrix n n 𝕜))) ∂Measure.pi fun _ ↦ ν) < 0 := by
  classical
  subst hm
  have hne : diagLinkRefl τ σ k (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) ⟨0, τ⟩ ≠ ⟨0, τ⟩ :=
    fun h ↦ hτσ (by simpa using (congrArg LatticeLink.dir h).symm)
  have hΘΘ : diagLinkRefl τ σ k (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ)
      (diagLinkRefl τ σ k (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) ⟨0, τ⟩) = ⟨0, τ⟩ := by
    simp
  generalize diagLinkRefl τ σ k (fun _ hγ ↦ comp_swap_mem_of_dvd hmem hdvd hγ) = Θ at hne hΘΘ ⊢
  -- for `m = 1` the closed half is the whole torus
  have hpos (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) : l ∈ diagPosLinks τ σ k hdvd := by
    have h (y : (Fin d → ℤ) ⧸ Γ) : y ∈ diagPosHalf τ σ k hdvd := by
      have := (diagCoord τ σ k hdvd y).val_lt
      simp only [diagPosHalf, Set.mem_ofPred_eq]
      omega
    exact ⟨h _, h _⟩
  let f : G → 𝕜 := A.indicator 1
  have hf : Measurable f := measurable_one.indicator hA
  let F : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → 𝕜 := fun U ↦
    f (U ⟨0, τ⟩) - f (U (Θ ⟨0, τ⟩))
  have hFΘ (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : F (U ∘ Θ) = -F U := by
    simp only [F, Function.comp_apply, hΘΘ]
    ring
  have hFb (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) : ‖F U‖ ≤ 1 := by
    by_cases h₁ : U ⟨0, τ⟩ ∈ A <;> by_cases h₂ : U (Θ ⟨0, τ⟩) ∈ A <;> simp [F, f, h₁, h₂]
  have hFm : Measurable F :=
    (hf.comp (measurable_pi_apply _)).sub (hf.comp (measurable_pi_apply _))
  refine ⟨F, hFm, fun U U' h ↦ by simp only [F, h _ (hpos _)], hFb, ?_⟩
  -- the integral is `-∫ ‖F‖² w` for every positive integrable weight `w`
  have key (w : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ) (hw₀ : ∀ U, 0 < w U)
      (hw : Integrable w (Measure.pi fun _ ↦ ν)) :
      RCLike.re (∫ U, conj (F (U ∘ Θ)) * F U * (w U : 𝕜) ∂Measure.pi fun _ ↦ ν) < 0 := by
    have hint (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
        conj (F (U ∘ Θ)) * F U * (w U : 𝕜) = -((‖F U‖ ^ 2 * w U : ℝ) : 𝕜) := by
      rw [hFΘ, map_neg, neg_mul, RCLike.conj_mul]
      push_cast
      ring
    have hI : Integrable (fun U ↦ ‖F U‖ ^ 2 * w U) (Measure.pi fun _ ↦ ν) :=
      hw.bdd_mul (c := 1) (hFm.norm.pow_const 2).aestronglyMeasurable (ae_of_all _ fun U ↦ by
        rw [norm_pow, norm_norm]
        exact pow_le_one₀ (norm_nonneg _) (hFb U))
    rw [integral_congr_ae (ae_of_all _ hint), integral_neg, integral_ofReal, map_neg,
      RCLike.ofReal_re, neg_lt_zero,
      integral_pos_iff_support_of_nonneg (fun U ↦ by have := hw₀ U; positivity) hI]
    -- `F = 1` on the box `{U l ∈ A, U (Θ l) ∉ A}`, of positive measure
    let s : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → Set G := fun i ↦
      if i = ⟨0, τ⟩ then A else if i = Θ ⟨0, τ⟩ then Aᶜ else .univ
    have hsub : Set.univ.pi s ⊆ Function.support fun U ↦ ‖F U‖ ^ 2 * w U := by
      intro U hU
      have h₁ : U ⟨0, τ⟩ ∈ A := by simpa [s] using hU ⟨0, τ⟩ (Set.mem_univ _)
      have h₂ : U (Θ ⟨0, τ⟩) ∉ A := by simpa [s, hne] using hU (Θ ⟨0, τ⟩) (Set.mem_univ _)
      have hF : F U = 1 := by simp [F, f, h₁, h₂]
      simp [hF, (hw₀ U).ne']
    refine (pos_iff_ne_zero.2 ?_).trans_le (measure_mono hsub)
    rw [Measure.pi_pi, Finset.prod_ne_zero_iff]
    intro i _
    by_cases h₁ : i = ⟨0, τ⟩
    · simpa [s, h₁] using hA₀
    by_cases h₂ : i = Θ ⟨0, τ⟩
    · simpa [s, h₁, h₂, hne] using hA₁
    simpa [s, h₁, h₂] using fun h ↦ hA₀ (measure_mono_null (Set.subset_univ A) h)
  refine key _ (fun _ ↦ Real.exp_pos _) (Integrable.of_bound ?_
    (Real.exp (|β| * ∑ _p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d),
      (Fintype.card n : ℝ))) (ae_of_all _ fun U ↦ ?_))
  · exact (Real.measurable_exp.comp (measurable_const.mul (Finset.measurable_sum _ fun p _ ↦
      RCLike.continuous_re.measurable.comp (Finset.measurable_sum _ fun i _ ↦
        (hρ i i).comp (measurable_plaquetteHolonomy _ p))))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_exp]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun p _ ↦ UnitaryGroup.abs_re_trace_le_card _)) (abs_nonneg β)

end ReflectionPositivity

end LatticeGauge
