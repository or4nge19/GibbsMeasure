/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Anchor
public import Mathlib.Analysis.Analytic.Constructions

/-!
# The boundary terms `V(Y)` of the large-field operation

After the operation `𝐑` of T. Bałaban, CMP 122 (1989) 355, pp. 369–377, every term of the
effective action meeting the large-field region `Z` is expanded through the four representations
(1.51), (1.54), (1.57), (1.58) and localized three times; a term `r` of the expansion has a source
domain `X_r` of level `j_r`, a parent domain `Y_0 ⊇ X_r` of level `k` and paid localization
domains `Y′_2, Y′_3, Y′_4` (marks `q_r = ∑ M^{-d} |Y′_i|`), and the bound (1.66). The terms with
the same final domain `Y` are summed into `V(Y)` (`boundaryResum`), with the bound (1.68).

* `norm_boundaryResum_le`: if every term filed at `Y` has
  `‖F_r‖ ≤ B e^{-a d_j(X_r)} e^{-ρ d_par(r)} e^{-λ q_r}` ((1.66), with (1.7a) of research note
  RS1), the output size is paid, `d_out(Y) ≤ d_par(r) + c_ℓ q_r` (RS1 (1.8a)), the reserve
  `ρ′ c_ℓ ≤ λ / 2` holds (RS1 (1.9)) and the assignment entropy
  `∑_{r ↦ Y} e^{-a d_j(X_r)} e^{-(λ/2) q_r} ≤ E₀` holds, then `‖V(Y)‖ ≤ B E₀ e^{-ρ′ d_out(Y)}`.
* `norm_boundaryResum_le_cmp122b`: the constants of CMP 122b, `ρ = (1 + 3β)κ`, `λ = κ₁ - 1`,
  give (1.68): `‖V(Y)‖ ≤ α e^{-(1 + 2β)κ d_out(Y)}` with `α = B E₀`.
* `norm_boundaryResum_le_relative`: charged to an active anchor `A` (RS1 §5), the bound holds for
  the relative linear size `d_{k,Z}(A ∪ W)` of (1.67); the printed persistence of the bound in the
  completed support itself is false (RS1 §3).
* `norm_boundaryResum_le_card`: the bound (1.69) for a component of `Z̃`, `‖V(Y)‖ ≤ B |Γ|`, when
  the terms are charged to the points `Γ` of the old determining set in `Y` with total norm at
  most `B` per point.
* `boundaryResum_congr`, `analyticOnNhd_boundaryResum`: `V(Y)` reads what its terms read, and is
  analytic where they are.

**Owed** (not proved here): the three localizations producing the terms with the bound (1.66),
the geometric certificate (1.8a) for the source-anchored labels, the assignment entropy `E₀`, and
the per-point bound `B` of (1.69); these are the physical transitions of RS1 §9.3 and the
old-term constructors of RS11 §6.
-/

@[expose] public section

open Real Finset

namespace LatticeGauge.LargeField

variable {I Y E : Type*} [NormedAddCommGroup E] [DecidableEq Y]

/-- **The boundary term of a domain** `V(Y)` (CMP 122b, p. 377): the sum of the localized terms
filed at `Y`. -/
def boundaryResum (s : Finset I) (out : I → Y) (F : I → E) (y : Y) : E :=
  ∑ r ∈ s with out r = y, F r

/-- **The bound of a boundary term** (CMP 122b (1.66)–(1.68), repaired as research note RS1
(1.7a)–(1.9)). -/
theorem norm_boundaryResum_le {s : Finset I} {out : I → Y} {F : I → E} {y : Y}
    {B a ρ ρ' lam cℓ E₀ dout : ℝ} {dX dpar q : I → ℝ} (hB : 0 ≤ B) (hρ' : 0 ≤ ρ')
    (hρρ' : ρ' ≤ ρ) (hres : ρ' * cℓ ≤ lam / 2) (hq : ∀ r ∈ s, out r = y → 0 ≤ q r)
    (hdpar : ∀ r ∈ s, out r = y → 0 ≤ dpar r)
    (hterm : ∀ r ∈ s, out r = y →
      ‖F r‖ ≤ B * exp (-a * dX r) * exp (-ρ * dpar r) * exp (-lam * q r))
    (hgeom : ∀ r ∈ s, out r = y → dout ≤ dpar r + cℓ * q r)
    (hent : ∑ r ∈ s with out r = y, exp (-a * dX r) * exp (-(lam / 2) * q r) ≤ E₀) :
    ‖boundaryResum s out F y‖ ≤ B * E₀ * exp (-ρ' * dout) := by
  have hpt (r : I) (hr : r ∈ s.filter (out · = y)) :
      ‖F r‖ ≤ B * exp (-ρ' * dout) * (exp (-a * dX r) * exp (-(lam / 2) * q r)) := by
    obtain ⟨hrs, hry⟩ := Finset.mem_filter.1 hr
    have h := norm_le_of_connector_half (mul_nonneg hB (exp_pos _).le) hρ' hρρ'
      (hq r hrs hry) (hdpar r hrs hry) hres (hgeom r hrs hry) (hterm r hrs hry)
    calc ‖F r‖ ≤ B * exp (-a * dX r) * exp (-ρ' * dout) * exp (-(lam / 2) * q r) := h
      _ = B * exp (-ρ' * dout) * (exp (-a * dX r) * exp (-(lam / 2) * q r)) := by ring
  calc ‖boundaryResum s out F y‖
      ≤ ∑ r ∈ s with out r = y, ‖F r‖ := norm_sum_le _ _
    _ ≤ ∑ r ∈ s with out r = y,
          B * exp (-ρ' * dout) * (exp (-a * dX r) * exp (-(lam / 2) * q r)) :=
        Finset.sum_le_sum hpt
    _ = B * exp (-ρ' * dout) * ∑ r ∈ s with out r = y,
          exp (-a * dX r) * exp (-(lam / 2) * q r) := by rw [Finset.mul_sum]
    _ ≤ B * exp (-ρ' * dout) * E₀ :=
        mul_le_mul_of_nonneg_left hent (mul_nonneg hB (exp_pos _).le)
    _ = B * E₀ * exp (-ρ' * dout) := by ring

/-- **The bound (1.68) with the constants of CMP 122b**: `ρ = (1 + 3β)κ` and `λ = κ₁ - 1` with the
reserve `(1 + 3β)κ c_ℓ ≤ (κ₁ - 1) / 2` (RS1 (1.9); [CA] I:71856–71883) give
`‖V(Y)‖ ≤ α e^{-(1 + 2β)κ d_out(Y)}`, `α = B E₀`. -/
theorem norm_boundaryResum_le_cmp122b {s : Finset I} {out : I → Y} {F : I → E} {y : Y}
    {B a β κ κ₁ cℓ E₀ dout : ℝ} {dX dpar q : I → ℝ} (hB : 0 ≤ B) (hβ : 0 ≤ β) (hκ : 0 ≤ κ)
    (hdout : 0 ≤ dout) (hres : (1 + 3 * β) * κ * cℓ ≤ (κ₁ - 1) / 2)
    (hq : ∀ r ∈ s, out r = y → 0 ≤ q r) (hdpar : ∀ r ∈ s, out r = y → 0 ≤ dpar r)
    (hterm : ∀ r ∈ s, out r = y → ‖F r‖ ≤ B * exp (-a * dX r) *
      exp (-((1 + 3 * β) * κ) * dpar r) * exp (-(κ₁ - 1) * q r))
    (hgeom : ∀ r ∈ s, out r = y → dout ≤ dpar r + cℓ * q r)
    (hent : ∑ r ∈ s with out r = y, exp (-a * dX r) * exp (-((κ₁ - 1) / 2) * q r) ≤ E₀) :
    ‖boundaryResum s out F y‖ ≤ B * E₀ * exp (-((1 + 2 * β) * κ) * dout) := by
  have hE₀ : 0 ≤ E₀ := le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) hent
  refine (norm_boundaryResum_le hB (by positivity) le_rfl hres hq hdpar hterm hgeom hent).trans ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (mul_nonneg hB hE₀)
  have : (1 + 2 * β) * κ * dout ≤ (1 + 3 * β) * κ * dout := by
    have h1 : (1 + 2 * β) * κ ≤ (1 + 3 * β) * κ := by nlinarith
    exact mul_le_mul_of_nonneg_right h1 hdout
  linarith

/-- **The bound charged to an active anchor** (research note RS1 Theorem 5.1): an output anchor
`A` of linear size `d(A)` and passive pockets `W` give the bound in the relative linear size
`d_W(A ∪ W)` of CMP 122b (1.67). -/
theorem norm_boundaryResum_le_relative {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : Finset I} {out : I → Y} {F : I → E} {y : Y} {A W : Finset (ι → ℤ)}
    (hA : ((SimpleGraph.addCayley (Set.range fun i : ι ↦ Pi.single i (1 : ℤ))).induce
      (A : Set (ι → ℤ))).Connected) {B a ρ ρ' lam cℓ E₀ : ℝ} {dX dpar q : I → ℝ}
    (hB : 0 ≤ B) (hρ' : 0 ≤ ρ') (hρρ' : ρ' ≤ ρ) (hres : ρ' * cℓ ≤ lam / 2)
    (hq : ∀ r ∈ s, out r = y → 0 ≤ q r) (hdpar : ∀ r ∈ s, out r = y → 0 ≤ dpar r)
    (hterm : ∀ r ∈ s, out r = y →
      ‖F r‖ ≤ B * exp (-a * dX r) * exp (-ρ * dpar r) * exp (-lam * q r))
    (hgeom : ∀ r ∈ s, out r = y → (anchorLinearSize A).toReal ≤ dpar r + cℓ * q r)
    (hent : ∑ r ∈ s with out r = y, exp (-a * dX r) * exp (-(lam / 2) * q r) ≤ E₀) :
    ‖boundaryResum s out F y‖ ≤
      B * E₀ * exp (-ρ' * (relativeLinearSize W (A ∪ W)).toReal) := by
  have hE₀ : 0 ≤ E₀ := le_trans (Finset.sum_nonneg fun _ _ ↦ by positivity) hent
  exact le_exp_relativeLinearSize_of_le hA hρ'
    (norm_boundaryResum_le hB hρ' hρρ' hres hq hdpar hterm hgeom hent) (mul_nonneg hB hE₀)

/-- **The bound (1.69) of a component of `Z̃`** (CMP 122b (1.69), generic form): if every term filed
at `y` is charged to a point of the finite set `Γ` (the points of the old determining set in the
component, `Γ = ⋃_j Γ_j⁰ ∩ Y` as a sigma set) and the terms charged to each point have total norm
at most `B`, then `‖V(Y)‖ ≤ B |Γ|`. -/
theorem norm_boundaryResum_le_card {S : Type*} [DecidableEq S] {s : Finset I} {out : I → Y}
    {F : I → E} {y : Y} {Γ : Finset S} {site : I → S} {B : ℝ}
    (hsite : ∀ r ∈ s, out r = y → site r ∈ Γ)
    (hB : ∀ x ∈ Γ, ∑ r ∈ s with out r = y ∧ site r = x, ‖F r‖ ≤ B) :
    ‖boundaryResum s out F y‖ ≤ B * Γ.card := by
  calc ‖boundaryResum s out F y‖
      ≤ ∑ r ∈ s with out r = y, ‖F r‖ := norm_sum_le _ _
    _ = ∑ x ∈ Γ, ∑ r ∈ s with out r = y ∧ site r = x, ‖F r‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := site) fun r hr ↦
          hsite r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.filter_filter]
    _ ≤ ∑ _x ∈ Γ, B := Finset.sum_le_sum hB
    _ = B * Γ.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **A boundary term reads what its terms read.** -/
theorem boundaryResum_congr {s : Finset I} {out : I → Y} {F G : I → E} {y : Y}
    (h : ∀ r ∈ s, out r = y → F r = G r) : boundaryResum s out F y = boundaryResum s out G y :=
  Finset.sum_congr rfl fun r hr ↦ h r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2

/-- **A boundary term is analytic where its terms are.** -/
theorem analyticOnNhd_boundaryResum {Φ : Type*} [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
    [NormedSpace ℂ E] {s : Finset I} {out : I → Y} {F : I → Φ → E} {y : Y} {U : Set Φ}
    (hF : ∀ r ∈ s, out r = y → AnalyticOnNhd ℂ (F r) U) :
    AnalyticOnNhd ℂ (fun φ ↦ boundaryResum s out (fun r ↦ F r φ) y) U := by
  have h := Finset.analyticOnNhd_sum (s.filter (out · = y)) fun r hr ↦
    hF r (Finset.mem_filter.1 hr).1 (Finset.mem_filter.1 hr).2
  refine h.congr' ?_
  filter_upwards with φ
  simp [boundaryResum, Finset.sum_apply]

end LatticeGauge.LargeField
