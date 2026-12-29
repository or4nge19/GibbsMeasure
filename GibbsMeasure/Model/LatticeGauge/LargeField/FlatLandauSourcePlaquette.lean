/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatLandauSourceNewAverage
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Local
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatBasicEstimateSource

/-!
# The curl bound from (1.40), and CMP 99a Proposition 3 on the retained rows, printed hypotheses

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

At the flat background (U₀ = 1). A THEOREM, certified on its statement, its binders and its proof
down to the reduction it applies (label RV137-b). NOT CMP 99a Proposition 3 (PDF p. 87). Hypotheses:
(1.7) and (1.9) of (1.40) for `U₁ = e^{iY}` (the covariant difference in `U₁`), (1.41), the Landau
rows and the constraint of (1.42), at the scale of the base point (weaker than the print's 'at least
one end-point', PDF p. 77); `α₀, α₂ ≤ c₀`, no bound on `α₁`; (1.61) at `α₂′ = L³ abs(m) α₂`
(stronger than the printed (1.61), PDF p. 86). The constraint is at the chart
`structureNewCoordC contourFamily 1`: the new average built on the root average CMP 109 (0.4), its
frames the logarithmic average over the contour family; the print's (1.31) (PDF p. 82) has one
contour per block point. Conclusions: the bounds of (1.62) without the Hölder one, on the matrix
ENTRIES (a norm bound costs `abs(m)`), at the scale of the base point; `D*D`, `Δ` read as `Δ₁`,
`Δ₁ + 𝒟𝒟ᴴ`; the constant `5dLB`, `B` bound after `d`, `L` only, twice the `B` of the reduction, not
shown to be the norm of `G(U₀)`, `H(U₀)`; `c₀`, `C₂` bound after the matrix size (the print: `d`,
`L`). `Ω₀ = T` and the volume condition `2 (R + 1) ≤ L N`: the cube sequence (150) of CMP 102b §F
(PDF p. 301) is not an instance. Witnessed at its own constants at an abelian field without
curvature of depth 1 (`twistField_landau_torus_newAverage_plaquette_witness`).

T. Bałaban, CMP 99 (1985) 75 (CMP 99a), PDF p. 77 ((1.7): "`|U(∂p) − 1| < α₀L^{−2j}` for
`p ∈ Ω_j`"), PDF p. 83 ((1.40): "`U₀, U₁U₀ ∈ 𝔘_k({Ω_j}, α₀)`", (1.41), (1.42)), PDF p. 86 ((1.61):
"`2α₂² + 20dα₀α₂ + 2C₂α₂² ≦ α₀ + α₁`"), PDF p. 87 (Proposition 3). At `U₀ = 1` the hypothesis
(1.40) is the pair of bounds (1.7) and (1.9) for `U₁ = e^{iY}`; the curl of `Y` at a plaquette is
the plaquette variable of `U₁` to first order (CMP 98 (49), `norm_curlC_le_of_eq_exp`). So the curl
premise of the round 31 reduction (the curl part of the norm of the chart, not a printed
hypothesis) is DERIVED from (1.7) and (1.41).

* `norm_curlC_le_of_norm_plaquetteHolonomy_twistField_one_sub_le`: the curl bound
  `‖curl Y(p)‖ ≤ (α₀ + 12 L² α₂²) ℓ(p)⁻²` from (1.7) at `α₀` and (1.41) at `α₂`.
* `exists_pos_smallness_of_plaquette_premises`: the real arithmetic of the smallness conditions.
* `exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette`: the retained
  Proposition 3 on the printed hypotheses (1.40)–(1.42), (1.61), with no curl premise; NOT called
  Proposition 3 (its docstring says first what is weaker).
-/

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

universe u

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The curl bound from the plaquette bound (1.7), at the flat background** (CMP 99a (1.7),
PDF p. 77, for `U₁ ∈ 𝔘_k` of (1.40) at `U₀ = 1` and `U₁ = e^{iY}` of (1.41), PDF p. 83; CMP 98
(49), `norm_curlC_le_of_eq_exp`). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. READ at the scale of the base point of the plaquette and of the
link (the print's bounds are at the deepest `Ω_j` meeting them, stronger as hypotheses). For a
domain sequence separated by `ϱ ≥ 4 L` (so that the four links of `p` have scale at least
`ℓ(p)/L`), a Hermitian field `Y` with `‖Y(l)‖ ≤ α₂ ℓ(l)⁻¹` on every link and `4 L α₂ ≤ 1`, at a
plaquette `p` with `‖U₁(∂p) − 1‖ ≤ α₀ ℓ(p)⁻²`, `U₁ = twistField 1 Y`:
`‖curl Y(p)‖ ≤ (α₀ + 12 L² α₂²) ℓ(p)⁻²`. A THEOREM, in every C⋆-algebra. -/
theorem norm_curlC_le_of_norm_plaquetteHolonomy_twistField_one_sub_le {A : Type*}
    [CStarAlgebra A] {L : ℕ} [NeZero L] {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint A)
    {α₀ α₂ : ℝ} (hα₂ : 0 ≤ α₂) (hs : 4 * (L : ℝ) * α₂ ≤ 1)
    (hY : ∀ l, ‖(Y l : A)‖ ≤ α₂ * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : ‖((plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p : unitary A) : A) - 1‖ ≤
      α₀ * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹) :
    ‖curlC (Pi.single · 1) (fun l ↦ (Y l : A)) p‖ ≤
      (α₀ + 12 * (L : ℝ) ^ 2 * α₂ ^ 2) * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹ := by
  have hL1n : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL1n
  have hpos : ∀ x, 0 < Multiscale.layerScale L K Ω x := fun x ↦ by
    unfold Multiscale.layerScale
    positivity
  have hℓ1 : 1 ≤ Multiscale.layerScale L K Ω p.site := by
    unfold Multiscale.layerScale
    exact one_le_pow₀ hL1
  have hinv1 : (Multiscale.layerScale L K Ω p.site)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hℓ1
  have hlink : ∀ l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p),
      ((twistField 1 Y l : unitary A) : A) = NormedSpace.exp (Complex.I • (Y l : A)) ∧
      ‖(Y l : A)‖ ≤ L * α₂ * (Multiscale.layerScale L K Ω p.site)⁻¹ := by
    intro l hl
    refine ⟨by simp [twistField], ?_⟩
    have hd : Multiscale.layerScale L K Ω p.site ≤ L * Multiscale.layerScale L K Ω l.site := by
      refine Multiscale.layerScale_le_mul_of_torusDist_le_two hL1n
        (fun j _ hj ↦ hΩ.antitone j hj) (fun j _ hj ↦ hΩ.separated j hj) hϱ ?_
      rcases site_mem_of_mem_pathLinks_plaquetteWord hl with h | ⟨κ, h⟩
      · rw [← h]
        exact (Multiscale.torusDist_stencil_le_two p.site p.dir1 p.dir1).1
      · have h' : l.site = p.site + Pi.single κ 1 := by rw [h]; abel
        rw [h']
        exact (Multiscale.torusDist_stencil_le_two p.site κ κ).2.1
    have hinv := Multiscale.inv_le_mul_inv_of_le_mul (hpos p.site) (hpos l.site) hd
    calc ‖(Y l : A)‖ ≤ α₂ * (Multiscale.layerScale L K Ω l.site)⁻¹ := hY l
      _ ≤ α₂ * (L * (Multiscale.layerScale L K Ω p.site)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv hα₂
      _ = L * α₂ * (Multiscale.layerScale L K Ω p.site)⁻¹ := by ring
  have h4 : 4 * (L * α₂ * (Multiscale.layerScale L K Ω p.site)⁻¹) ≤ 1 := by
    have h0 : 0 ≤ 4 * (L : ℝ) * α₂ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hinv1 h0, hs]
  have h := norm_curlC_le_of_eq_exp (Pi.single · 1) (twistField 1 Y) (fun l ↦ (Y l : A)) p
    hlink h4
  have e : 3 / 4 * (4 * (L * α₂ * (Multiscale.layerScale L K Ω p.site)⁻¹)) ^ 2 =
      12 * (L : ℝ) ^ 2 * α₂ ^ 2 * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹ := by
    ring
  rw [e] at h
  calc _ ≤ _ := h
    _ ≤ α₀ * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹ +
        12 * (L : ℝ) ^ 2 * α₂ ^ 2 * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹ := by linarith
    _ = _ := by ring

/-- **The smallness bookkeeping of the retained Proposition 3 on the printed hypotheses** (real
arithmetic; CMP 99a (1.61), (1.63)–(1.64), PDF pp. 86–87). For `d, X ≥ 0`, `L ≥ 1`, `B, C₂ ≥ 0`
and `ρ > 0` there is `c₀ > 0` such that for `0 ≤ α₀, α₂ ≤ c₀` and (1.61) at `X α₂`
(`20 d α₀ (X α₂) + 2 (1 + C₂) (X α₂)² ≤ α₀ + α₁`): `b = α₀ + α₂` satisfies `b ≤ ρ`,
`72 d B (X b) ≤ 1`, `50 d (X b) ≤ 1`; `4 L α₂ ≤ 1`, `12 L² α₂² ≤ α₂`; and there is `0 ≤ E ≤ α₀`
with (1.61) at `X b` and `α₁ + E`. A THEOREM (`E = 20dXα₀² + 2(1 + C₂)X²(α₀² + 2α₀α₂)`). -/
theorem exists_pos_smallness_of_plaquette_premises {d X Lr B C₂ ρ : ℝ} (hd : 0 ≤ d) (hX : 0 ≤ X)
    (hL : 1 ≤ Lr) (hB : 0 ≤ B) (hC₂ : 0 ≤ C₂) (hρ : 0 < ρ) :
    ∃ c₀ > 0, ∀ α₀ α₁ α₂ : ℝ, 0 ≤ α₀ → 0 ≤ α₂ → α₀ ≤ c₀ → α₂ ≤ c₀ →
      20 * d * α₀ * (X * α₂) + 2 * (1 + C₂) * (X * α₂) ^ 2 ≤ α₀ + α₁ →
      α₀ + α₂ ≤ ρ ∧ 72 * d * B * (X * (α₀ + α₂)) ≤ 1 ∧ 50 * d * (X * (α₀ + α₂)) ≤ 1 ∧
      4 * Lr * α₂ ≤ 1 ∧ 12 * Lr ^ 2 * α₂ ^ 2 ≤ α₂ ∧
      ∃ E : ℝ, 0 ≤ E ∧ E ≤ α₀ ∧
        20 * d * α₀ * (X * (α₀ + α₂)) + 2 * (1 + C₂) * (X * (α₀ + α₂)) ^ 2 ≤ α₀ + (α₁ + E) := by
  have p1 : 0 ≤ 144 * d * B * X := by positivity
  have p2 : 0 ≤ 100 * d * X := by positivity
  have p3 : 0 ≤ 12 * Lr ^ 2 := by positivity
  have p4 : 0 ≤ 20 * d * X := by positivity
  have p5 : 0 ≤ 6 * (1 + C₂) * X ^ 2 := by positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 144 * d * B * X + 100 * d * X + 12 * Lr ^ 2 + 20 * d * X +
      6 * (1 + C₂) * X ^ 2 + 1 := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [hD]; linarith
  refine ⟨min (ρ / 2) D⁻¹, lt_min (by positivity) (inv_pos.2 hD0),
    fun α₀ α₁ α₂ hα₀ hα₂ hα₀c hα₂c h161 ↦ ?_⟩
  have hc₀0 : 0 < min (ρ / 2) D⁻¹ := lt_min (by positivity) (inv_pos.2 hD0)
  have hc₀ρ : min (ρ / 2) D⁻¹ ≤ ρ / 2 := min_le_left _ _
  have hc₀D : min (ρ / 2) D⁻¹ * D ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (ρ / 2) D⁻¹) hD0.le
    rwa [inv_mul_cancel₀ hD0.ne'] at h
  have hK : ∀ K' : ℝ, 0 ≤ K' → K' ≤ D → ∀ a : ℝ, a ≤ min (ρ / 2) D⁻¹ → K' * a ≤ 1 :=
    fun K' hK0 hKD a hac ↦ (mul_le_mul_of_nonneg_left hac hK0).trans
      ((mul_le_mul_of_nonneg_right hKD hc₀0.le).trans ((mul_comm D _).le.trans hc₀D))
  have hs0 := hK _ p1 (by rw [hD]; linarith) α₀ hα₀c
  have hs2 := hK _ p1 (by rw [hD]; linarith) α₂ hα₂c
  have ht0 := hK _ p2 (by rw [hD]; linarith) α₀ hα₀c
  have ht2 := hK _ p2 (by rw [hD]; linarith) α₂ hα₂c
  have h12 := hK _ p3 (by rw [hD]; linarith) α₂ hα₂c
  have hF0 := hK (20 * d * X + 6 * (1 + C₂) * X ^ 2) (by linarith) (by rw [hD]; linarith)
    (min (ρ / 2) D⁻¹) le_rfl
  have hLL : Lr ≤ Lr ^ 2 := le_self_pow₀ hL (by norm_num)
  have h4 : 4 * Lr ≤ 12 * Lr ^ 2 := by linarith only [hLL, hL]
  have h4L : 4 * Lr * α₂ ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right h4 hα₂, h12]
  have hsq : 12 * Lr ^ 2 * α₂ ^ 2 ≤ α₂ :=
    calc 12 * Lr ^ 2 * α₂ ^ 2 = α₂ * (12 * Lr ^ 2 * α₂) := by ring
      _ ≤ α₂ * 1 := mul_le_mul_of_nonneg_left h12 hα₂
      _ = α₂ := mul_one _
  have hF : 20 * d * X * α₀ + 2 * (1 + C₂) * X ^ 2 * (α₀ + 2 * α₂) ≤ 1 := by
    have q1 := mul_le_mul_of_nonneg_left hα₀c p4
    have q2 := mul_le_mul_of_nonneg_left
      (show α₀ + 2 * α₂ ≤ 3 * min (ρ / 2) D⁻¹ by linarith only [hα₀c, hα₂c])
      (show (0 : ℝ) ≤ 2 * (1 + C₂) * X ^ 2 by positivity)
    linarith only [q1, q2, hF0]
  refine ⟨by linarith only [hα₀c, hα₂c, hc₀ρ], by linarith only [hs0, hs2],
    by linarith only [ht0, ht2], h4L, hsq,
    20 * d * X * α₀ ^ 2 + 2 * (1 + C₂) * X ^ 2 * (α₀ ^ 2 + 2 * α₀ * α₂), by positivity, ?_,
    by linarith only [h161]⟩
  calc 20 * d * X * α₀ ^ 2 + 2 * (1 + C₂) * X ^ 2 * (α₀ ^ 2 + 2 * α₀ * α₂)
      = α₀ * (20 * d * X * α₀ + 2 * (1 + C₂) * X ^ 2 * (α₀ + 2 * α₂)) := by ring
    _ ≤ α₀ * 1 := mul_le_mul_of_nonneg_left hF hα₀
    _ = α₀ := mul_one _

variable (ι) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
At the average of CMP 109 (0.4), not at the average of CMP 98 at which CMP 99a Theorem 4 is stated.
At the flat background (U₀ = 1). A THEOREM, certified on its statement, its binders and its proof
down to the reduction it applies (label RV137-b). NOT CMP 99a Proposition 3 (PDF p. 87). Hypotheses:
(1.7) and (1.9) of (1.40) for `U₁ = e^{iY}` (the covariant difference in `U₁`), (1.41), the Landau
rows and the constraint of (1.42), at the scale of the base point (weaker than the print's 'at least
one end-point', PDF p. 77); `α₀, α₂ ≤ c₀`, no bound on `α₁`; (1.61) at `α₂′ = L³ abs(m) α₂`
(stronger than the printed (1.61), PDF p. 86). The constraint is at the chart
`structureNewCoordC contourFamily 1`: the new average built on the root average CMP 109 (0.4), its
frames the logarithmic average over the contour family; the print's (1.31) (PDF p. 82) has one
contour per block point. Conclusions: the bounds of (1.62) without the Hölder one, on the matrix
ENTRIES (a norm bound costs `abs(m)`), at the scale of the base point; `D*D`, `Δ` read as `Δ₁`,
`Δ₁ + 𝒟𝒟ᴴ`; the constant `5dLB`, `B` bound after `d`, `L` only, twice the `B` of the reduction, not
shown to be the norm of `G(U₀)`, `H(U₀)`; `c₀`, `C₂` bound after the matrix size (the print: `d`,
`L`). `Ω₀ = T` and the volume condition `2 (R + 1) ≤ L N`: the cube sequence (150) of CMP 102b §F
(PDF p. 301) is not an instance. Witnessed at its own constants at an abelian field without
curvature of depth 1 (`twistField_landau_torus_newAverage_plaquette_witness`). **CMP 99a Proposition
3 on the retained rows ON THE PRINTED HYPOTHESES (1.40)–(1.42), (1.61), with no curl premise**
(C.md:51–67, :145–221, the extract; (1.7), PDF p. 77; (1.40)–(1.42), PDF p. 83; (1.61), PDF p. 86;
Proposition 3, PDF p. 87). NOT CMP 99a Proposition 3, said first: no Hölder conclusion (the bound of
`‖A‖_{1,β}` with `B₂(β₀)` in (1.36)); `B` is not shown to be the norm of `G(U₀)`, `H(U₀)` (it is
twice the `B` of the reduction alongside: the curl part of the norm of the chart costs `E ≤ α₀` in
`α₁`); `c₀` and `C₂` depend on `d`, `L` and the matrix size `m` (the print: `d` and `L`); and the
readings of the reduction alongside — `Δ₁` and `Δ₁ + 𝒟𝒟ᴴ` for `D*D` and `Δ`, a bond and a plaquette
at the scale of its base point, `α₂′ = L³ abs(m) α₂` in (1.61), `Ω₀ = T`, the volume condition
`2 (R + 1) ≤ L N` of the chart, the chart of the carrier's new average built on CMP 109 (0.4) with
the mean over `contourFamily`. The PREMISES, each against the print: from (1.40) (at `U₀ = 1`,
`U₀ ∈ 𝔘_k` and (3.35) are trivial) the plaquette bound (1.7) `‖U₁(∂p) − 1‖ ≤ α₀ ℓ(p)⁻²` and the
bound (1.9) `‖D*∂U₁(l)‖ ≤ α₀ ℓ(l)⁻³` for `U₁ = e^{iY}`; from (1.41) `‖Y(l)‖ ≤ α₂ ℓ(l)⁻¹`; from
(1.42) the Landau rows `ℛ𝒟ᴴA = 0` and the nonlinear constraint
`structureNewCoordC contourFamily 1 (retainedBonds …) Y = B` with `‖B‖ ≤ 2dLα₁`; "`α₀, α₁, α₂`
bounded by a constant" as `α₀, α₂ ≤ c₀` (no bound on `α₁` is asked); (1.61) at `α₂′` and the `C₂` of
the chart. There is NO curl premise: the curl bound of the reduction alongside is derived from (1.7)
and (1.41) (`norm_curlC_le_of_norm_plaquetteHolonomy_twistField_one_sub_le`). There are `B ≥ 0` and
`ϱ₀`, depending on `d` and `L ≥ 2` only, and for every matrix size `m` there are `c₀ > 0` and
`C₂ ≥ 0` (of `d`, `L` and `m`), bound before the separation, the volume, the depth, the domains, the
order, the field and the constants, such that under the premises above:
`abs(A) ≤ 5dLB(α₀ + α₁) ℓ^{-1}`, `abs(∇A) ≤ 5dLB(α₀ + α₁) ℓ^{-2}` and
`abs(Δ₁A), abs((Δ₁ + 𝒟𝒟ᴴ)A) ≤ 5dLB(α₀ + α₁) ℓ^{-3}` entry by entry. A THEOREM (the round 31
reduction applied with `b = α₀ + α₂` and `α₁ + E`). -/
theorem exists_norm_le_card_mul_of_twistField_landau_torus_newAverage_plaquette [Nonempty ι]
    {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ B ϱ₀ : ℝ, 0 ≤ B ∧ ∀ (m : Type u) [Fintype m] [DecidableEq m], ∃ c₀ > 0, ∃ C₂ ≥ 0,
    ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → Ω 0 = univ →
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
      ∀ (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → selfAdjoint (Matrix m m ℂ))
        (A : Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → ℂ)
        (α₀ α₁ α₂ : ℝ)
        (Bd : (j : Fin (K + 1)) → retainedBonds L N K Ω j → Matrix m m ℂ),
        (∀ c, A c = (Y ⟨c.1.1.1, c.1.1.2⟩ : Matrix m m ℂ) c.1.2.1 c.1.2.2) →
        0 ≤ α₀ → 0 ≤ α₁ → 0 ≤ α₂ → α₀ ≤ c₀ → α₂ ≤ c₀ →
        20 * (Fintype.card ι : ℝ) * α₀ * ((L : ℝ) ^ 3 * Fintype.card m * α₂) +
          2 * (1 + C₂) * ((L : ℝ) ^ 3 * Fintype.card m * α₂) ^ 2 ≤ α₀ + α₁ →
        (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          ‖((plaquetteHolonomy (Pi.single · 1) (twistField 1 Y) p : unitary (Matrix m m ℂ)) :
            Matrix m m ℂ) - 1‖ ≤ α₀ * (Multiscale.layerScale L K Ω p.site ^ 2)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖plaquetteDivergence (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1
            (twistField 1 Y) l‖ ≤ α₀ * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹) →
        (∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
          ‖(Y l : Matrix m m ℂ)‖ ≤ α₂ * (Multiscale.layerScale L K Ω l.site)⁻¹) →
        Multiscale.flatLandauCodiff (m × m) o L K Ω *ᵥ A = 0 →
        structureNewCoordC contourFamily
          (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix m m ℂ))
          (retainedBonds L N K Ω) (fun l ↦ (Y l : Matrix m m ℂ)) = Bd →
        (∀ (j : Fin (K + 1)) (c : retainedBonds L N K Ω j),
          ‖Bd j c‖ ≤ 2 * (Fintype.card ι : ℝ) * L * α₁) →
        (∀ x ν i, ‖A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) * (Multiscale.layerScale L K Ω x)⁻¹) ∧
        (∀ x ν μ i, ‖A ⟨((x + Pi.single μ 1, ν), i), Or.inl (mem_univ _)⟩ -
          A ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
            (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
              (Multiscale.layerScale L K Ω x ^ 2)⁻¹) ∧
        (∀ x ν i, ‖(((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (1 : LatticeLink
              (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1)).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)) *ᵥ
              A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
            (Multiscale.layerScale L K Ω x ^ 3)⁻¹) ∧
        (∀ x ν i, ‖((((((1 / 2 : ℝ) : ℂ) • ((Multiscale.covariantCurlMatrix
            (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) (1 : LatticeLink
              (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m))))ᴴ *
            Multiscale.covariantCurlMatrix
              (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) 1))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              Subtype.val +
            (Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _) *
            ((Multiscale.torusDiffMatrix (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
              unitary (EuclideanSpace ℂ (m × m) →L[ℂ] EuclideanSpace ℂ (m × m)))).submatrix
              (Subtype.val :
                Multiscale.BondOn (univ : Finset (ι → ZMod (towerSize L N K))) (m × m) → _)
              (Subtype.val : {x : (ι → ZMod (towerSize L N K)) × (m × m) //
                x.1 ∈ (univ : Finset (ι → ZMod (towerSize L N K)))} → _))ᴴ) *ᵥ
            A) ⟨((x, ν), i), Or.inl (mem_univ _)⟩‖ ≤
          (5 * (Fintype.card ι : ℝ) * L * B * (α₀ + α₁)) *
            (Multiscale.layerScale L K Ω x ^ 3)⁻¹) := by
  obtain ⟨B, ϱ₀, hB, H⟩ := exists_norm_le_card_mul_of_twistField_landau_torus_newAverage ι hL
  refine ⟨2 * B, max ϱ₀ (4 * L), by positivity, fun m _ _ ↦ ?_⟩
  obtain ⟨ρ, hρ, C₂, hC₂, H'⟩ := H m
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  obtain ⟨c₀, hc₀, Hc⟩ := exists_pos_smallness_of_plaquette_premises (Nat.cast_nonneg _)
    (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ 3 * Fintype.card m) hL1 hB hC₂ hρ
      (d := (Fintype.card ι : ℝ))
  have h5 : 0 ≤ 5 * (Fintype.card ι : ℝ) * L * B :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hB
  have h2 : 0 ≤ 2 * (Fintype.card ι : ℝ) * L :=
    mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine ⟨c₀, hc₀, C₂, hC₂,
    fun ϱ hϱ N K Mc _ Ω hΩ h0 hN o ho ho' Y A α₀ α₁ α₂ Bd hA hα₀ hα₁ hα₂ hα₀c hα₂c h161 hplaq
      hdiv hY hlan hQ hBd ↦ ?_⟩
  obtain ⟨hbρ, hs₁, hs₂, h4L, hsq, E, hE0, hEα, h161'⟩ := Hc α₀ α₁ α₂ hα₀ hα₂ hα₀c hα₂c h161
  have hϱ4 : 4 * (L : ℝ) ≤ ϱ := (le_max_right _ _).trans hϱ
  have hpos : ∀ x, 0 ≤ Multiscale.layerScale L K Ω x := fun x ↦
    pow_nonneg (Nat.cast_nonneg _) _
  have hcurl : ∀ p, ‖curlC (Pi.single · 1) (fun l ↦ (Y l : Matrix m m ℂ)) p‖ ≤
      (α₀ + α₂) * (Multiscale.layerScale L K Ω p.site)⁻¹ ^ 2 := fun p ↦ by
    refine (norm_curlC_le_of_norm_plaquetteHolonomy_twistField_one_sub_le hΩ hϱ4 Y hα₂ h4L hY p
      (hplaq p)).trans ?_
    rw [inv_pow]
    exact mul_le_mul_of_nonneg_right (by linarith only [hsq])
      (inv_nonneg.2 (pow_nonneg (hpos _) 2))
  have key := H' ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ h0 hN o ho ho' Y A α₀ (α₁ + E)
    (α₀ + α₂) Bd hA hα₀ (add_nonneg hα₁ hE0) (add_nonneg hα₀ hα₂) hbρ hs₁ hs₂ h161' hdiv
    (fun l ↦ (hY l).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hα₀)
      (inv_nonneg.2 (hpos _))))
    hcurl hlan hQ (fun j c ↦ (hBd j c).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right hE0) h2))
  have hmono : 5 * (Fintype.card ι : ℝ) * L * B * (α₀ + (α₁ + E)) ≤
      5 * (Fintype.card ι : ℝ) * L * (2 * B) * (α₀ + α₁) :=
    (mul_le_mul_of_nonneg_left (show α₀ + (α₁ + E) ≤ 2 * (α₀ + α₁) by
      linarith only [hEα, hα₁]) h5).trans_eq (by ring)
  refine ⟨fun x ν i ↦ (key.1 x ν i).trans
      (mul_le_mul_of_nonneg_right hmono (inv_nonneg.2 (hpos x))),
    fun x ν μ i ↦ (key.2.1 x ν μ i).trans
      (mul_le_mul_of_nonneg_right hmono (inv_nonneg.2 (pow_nonneg (hpos x) 2))),
    fun x ν i ↦ (key.2.2.1 x ν i).trans
      (mul_le_mul_of_nonneg_right hmono (inv_nonneg.2 (pow_nonneg (hpos x) 3))),
    fun x ν i ↦ (key.2.2.2 x ν i).trans
      (mul_le_mul_of_nonneg_right hmono (inv_nonneg.2 (pow_nonneg (hpos x) 3)))⟩

end LatticeGauge
