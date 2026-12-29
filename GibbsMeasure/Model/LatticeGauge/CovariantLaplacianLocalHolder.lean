/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Mathlib.Analysis.Normed.Operator.MassiveLatticeResolventLocal
public import GibbsMeasure.Model.LatticeGauge.TorusCutoffHeat
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Exponential
public import GibbsMeasure.Model.LatticeGauge.LocalCoulombGaugeHolder
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGauge

/-!
# Local Hölder regularity for the covariant Laplace equation with a rough source

On a finite additive group `X` with unit steps `e : ι → X`, let `U` be a gauge field with values in
the unitaries of `𝔼 →L[ℂ] 𝔼`, `𝔼 = EuclideanSpace ℂ κ`, `D` the covariant difference matrix
(`covariantDiffMatrix`), and let `u` solve `D* D u = D* J + f` near the support of a cutoff `χ`, the
source a bounded bond field `J` (no derivative of `J` assumed) and a bounded `f`.

* `latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq`: where the equation
  holds, the flat Laplacian of `u` is a flat divergence plus a source, no difference of `J` or `u`
  outside the divergence (from `euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add`).
* `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff`: the transported difference
  `‖T_w u(x') - u(x)‖` along a word `w` from `x` to `x'` is at most `C |w|^γ + |w| α Uv`, with an
  explicit `C`, from amplitude and link-divergence bounds of `U` and values of `u`, `J`, `f` on a
  patch (`LatticeResolvent.norm_apply_add_sum_sub_le_of_cutoff_eq` at mass `s⁻²` for the flat part,
  `norm_pathHolonomy_sub_one_le` for the transport); its hypotheses hold jointly at every field
  (the first `example`, a degenerate instance).
* `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled`: the same bound at the
  scale `s` (link amplitude `a / s`, link divergence `d b / s²`, cutoff differences `k₁ / s`,
  `k₂ / s²`, `|w| ≤ s`): `s^{-γ} (A_U Uv + A_J s H + 6 s² F) |w|^γ`, with constants in `d`, `γ`,
  `a`, `b`, `k₁`, `k₂` only.
* `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds`: the transported Hölder bound for the
  covariant gradient `D_μ u` from local bounds of `u`, `D u`, `D* D u`, the link amplitude and
  divergence, and the change of `U(·, μ)` along the path
  (`LatticeResolvent.norm_latticeDerivCLM_apply_sub_le_of_cutoff` for the flat part,
  `norm_apply_pathEnd_sub_le` for the coefficient correction); it is a case of
  `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change`, which takes the change of
  the coefficient `U(·, μ)` between the two ends of the path (a Hölder bound) in place of a per-link
  bound.
* `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_scaled`: the gradient bound at the scale
  `s` (link amplitude `a / s`, link divergence `d b / s²`, cutoff differences `k₁ / s`, `k₂ / s²`,
  coefficient change `H_c s^{-1-γ} |w|^γ`, `|w| ≤ s`):
  `s^{1-γ} |w|^γ (C A + 2 a V / s + (a² + H_c) Uv / s²)`, `C = 32 / (1 - γ)`.
* Joint premise witnesses of both bounds at a non-constant cutoff, a ball, any admissible `V`
  and a single-bond `J`, symbolic in the torus side and the scale; on the plateau `u ≡ c`, so
  their conclusions reduce to the transport estimate (`norm_pathHolonomy_sub_one_le`). The ball
  is a proper subset only for `n > 2 (r + R - 1) + O(1)`. The gauge fields are
  `U(y, ν₂) = V(y_{ν₁})` with `V(t₀ + 1) ≠ V(t₀)`; only the `(ν₁, ν₂)` square's curvature is
  compiled (a square with holonomy `≠ 1` is a conjunct of both witnesses). Instances of both
  bounds beyond the transport estimate take `u = g c` with a second profile `g` at an offset
  centre, so the observation points may lie in its transition annulus, and `J = D u`, `f = 0` for
  the value form (compiled lower bound for the value form, regime `b < 1/2`); their conclusions
  follow from covariant telescoping, `|w| sup ‖D u‖ ≤ |w| H` since `J = D u` (second-order
  telescoping for the gradient form): the rough source, localization and the flat Hölder step
  are not exercised. An implicit-solution instance of the value form takes `U = 1`, any bounded
  `J` and `u = R_s D* J` (flat massive resolvent): no bound on `D u` is among its premises; at
  `U = 1` its conclusion is implied by the global flat theorem
  `LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_apply_add_sum_sub_le`;
  it exercises the rough source and the flat Hölder step, not the connection or the localization;
  at `γ = 0`, or when `R^γ ≤ 32 d / (1 - γ)`, the bound `2 sup ‖u‖` already gives its conclusion.
  A localization instance takes the same `u` with `U = 1` on the ball `P` (flat inside `P`) and
  `U` arbitrary outside; `T_w = 1` on the observed words, so its conclusion is the
  implicit-solution instance's and does not depend on `U` (implied by the global flat bound);
  exercised: only the locality of the premises; no instance with the equation false outside `P`
  is compiled. Curved instances of both bounds take the shear field on the ball `P` (arbitrary
  outside `P`; a square with holonomy `≠ 1` is a conjunct) and, for the value form, the covariant
  massive resolvent `u = (R⁻² + D_Uᴴ D_U)⁻¹ D_Uᴴ J` of any bounded `J`; the gradient instance holds
  for every field. No lower bound on `sup ‖u‖` or `sup ‖D_U u‖` is compiled, so neither is shown
  to beat the bound `2 sup ‖u‖` (resp. `2 sup ‖D_U u‖`); the regimes in which they would are
  stated in their docstrings.
  Abelian phases with
  a nonconstant phase satisfy every hypothesis on `V`
  together (`expUnitary_ofReal_smul_one_ne`: distinct scalar phases `0 < |r - s| < 2π` give
  distinct exponential unitaries); and of `LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le`
  at the shear field `B_{ν₂}(y) = φ(y_{ν₁})`.
* `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette`: the scaled bound
  from plaquettes alone (`‖U(∂p) - 1‖ ≤ ε / m²` on a box of side of order `m`), read in the local
  gauge of `exists_local_gauge_holder_of_plaquette_le` (amplitude `C ε / m`, link divergence
  `C ε² / m²`): the equation and the transported difference are gauge covariant
  (`euclideanField_covariantLaplacian_gaugeLink_eq`,
  `norm_pathHolonomy_gaugeLink_apply_gaugeField_sub`); its hypotheses hold jointly at the shear
  fields (an `example`).
* `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette`: the scaled gradient bound from plaquettes
  alone, in the same local gauge at the exponent `γ` (its Hölder link coefficients give the
  coefficient change `H_γ m^{-1-γ} |w|^γ`); `D u`, `D* D u` and the transported difference of any
  site field are gauge covariant (`euclideanField_covariantDiffMatrix_gaugeLink_mulVec`,
  `norm_euclideanField_covariantLaplacian_gaugeLink`, `norm_pathHolonomy_gaugeLink_apply_sub`); its
  hypotheses hold jointly at the shear fields (an `example`).

No smallness of the connection is assumed in the bounds before the plaquette forms: the constants
are explicit in the amplitude, divergence and cutoff bounds. The plaquette forms assume `ε ≤ ε₀`.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {X ι κ : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype ι] [Fintype κ] [DecidableEq κ]

local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The covariant equation in flat divergence form**: at a site `y` where
`(D* D u)(y) = (D* J)(y) + f(y)` (`D` the covariant difference matrix, `u` and `J` read through
`euclideanField`), the flat Laplacian at unit spacing is a flat divergence plus a source,
`Δ u(y) = ∑_μ D_μ^* (J_μ - K_μ)(y) + f(y) + ∑_μ (U(y - e μ, μ)* - 1) J_μ(y - e μ) - Z(y) u(y)`, with
the flux `K_μ` and the zeroth-order term `Z` of
`euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add`. No difference of `J` or `u` appears
outside the divergence. -/
theorem latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (J : (X × ι) × κ → ℂ) (f : X → 𝔼) (y : X)
    (hy : euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y =
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y) :
    LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) y =
      ∑ μ, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 μ
        (fun z ↦ euclideanField J (z, μ) -
          (((U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (z + e μ)) -
            star ((U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v z))) y +
        (f y + ∑ μ, (star (U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField J (y - e μ, μ)) -
          (star (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y) +
            ∑ μ, star ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) * ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1))
            (euclideanField v y)) := by
  have h46 := euclideanField_covariantLaplacian_eq_flat_add_codiff_conn_add e U v y
  rw [hy, euclideanField_conjTranspose_covariantDiffMatrix_mulVec] at h46
  rw [eq_sub_of_add_eq (eq_sub_of_add_eq h46.symm)]
  simp only [LatticeResolvent.latticeDerivCLM_apply, Pi.neg_apply, ← sub_eq_add_neg,
    sub_add_cancel, inv_one, one_smul, sum_sub_distrib, _root_.sub_apply, one_apply_eq_self]
  abel

/-- **Transported Hölder bound for the covariant Laplace equation with a rough divergence source**:
let `(D* D u)(y) = (D* J)(y) + f(y)` wherever `χ(y) ≠ 0`, for a cutoff `χ` with `|χ| ≤ 1`,
`|D_ν χ| ≤ A₁`, `|Δ χ| ≤ A₂` (unit spacing), and a patch `P` containing the support of `χ` and its
neighbours. If `‖u‖ ≤ Uv` on `P`, every link with both ends in `P` is within `α` of `1` and carries
`‖J‖ ≤ H`, and wherever `χ ≠ 0` the link divergence is at most `β` and `‖f‖ ≤ F`, then for a word
`w` from `x` whose links are within `α` of `1`, with `χ = 1` at `x` and at the end `x'` of `w`,
`‖T_w u(x') - u(x)‖ ≤ C |w|^γ + |w| α Uv`, `0 ≤ γ < 1`, `s > 0`, where `T_w` is the transport along
`w` and `C = 32/(1-γ) s^{1-γ} d (M + 2 A₁ Uv) + 6 s^{2-γ} (s⁻² Uv + G + A₂ Uv + d A₁ M)`,
`M = H + 2 α Uv`, `G = F + d α H + (β + d α²) Uv`, `d = #ι`. Only amplitude and link-divergence
bounds of the connection enter (no difference of `U` other than its divergence), and only values of
`u`, `J`, `f` (no difference, curl or Hölder bound of `J`). Proof: the flat divergence form
(`latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq`) with the flux masked
outside the patch, the flat local lemma `LatticeResolvent.norm_apply_add_sum_sub_le_of_cutoff_eq` at
mass `s⁻²`, and `norm_pathHolonomy_sub_one_le` for the transport. -/
theorem norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (J : (X × ι) × κ → ℂ) (f : X → 𝔼) (χ : X → ℝ) (P : Set X)
    {s γ A₁ A₂ α β Uv H F : ℝ} (hs : 0 < s) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hα : 0 ≤ α)
    (hH : 0 ≤ H)
    (heq : ∀ y, χ y ≠ 0 → euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y =
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ ν y, |LatticeResolvent.latticeDerivCLM ℝ e 1 ν χ y| ≤ A₁)
    (hΔχ : ∀ y, |LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y| ≤ A₂)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hu : ∀ y ∈ P, ‖euclideanField v y‖ ≤ Uv)
    (hU : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖(U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hdiv : ∀ y, χ y ≠ 0 → ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ β)
    (hJ : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖euclideanField J (y, ν)‖ ≤ H)
    (hf : ∀ y, χ y ≠ 0 → ‖f y‖ ≤ F) {x : X} {w : List (ι × Bool)}
    (hw : ∀ l ∈ pathLinks e x w, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hx : χ x = 1) (hx' : χ (pathEnd e x w) = 1) :
    ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v (pathEnd e x w)) - euclideanField v x‖ ≤
      (32 / (1 - γ) * s ^ (1 - γ) * (Fintype.card ι * (H + 2 * α * Uv + 2 * A₁ * Uv)) +
        6 * s ^ (2 - γ) * ((s ^ 2)⁻¹ * Uv +
          (F + Fintype.card ι * (α * H) + (β + Fintype.card ι * α ^ 2) * Uv) + A₂ * Uv +
          Fintype.card ι * (A₁ * (H + 2 * α * Uv)))) * (w.length : ℝ) ^ γ +
        w.length * α * Uv := by
  classical
  have hxP : x ∈ P := (hP x (by rw [hx]; exact one_ne_zero)).1
  have hUv : 0 ≤ Uv := (norm_nonneg _).trans (hu x hxP)
  have hF0 : 0 ≤ F := (norm_nonneg _).trans (hf x (by rw [hx]; exact one_ne_zero))
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hdiv x (by rw [hx]; exact one_ne_zero))
  set lw : List X := w.map fun t ↦ if t.2 then e t.1 else -e t.1
  have hend : pathEnd e x w = x + lw.sum := pathEnd_eq_add_sum x w
  have hl : ∀ z ∈ lw, ∃ ν, z = e ν ∨ z = -e ν := by
    intro z hz
    obtain ⟨⟨μ, b⟩, -, rfl⟩ := List.mem_map.1 hz
    cases b
    · exact ⟨μ, Or.inr rfl⟩
    · exact ⟨μ, Or.inl rfl⟩
  have hlen : lw.length = w.length := List.length_map _
  set K : ι → X → 𝔼 := fun μ z ↦ if z ∈ P ∧ z + e μ ∈ P then
    euclideanField J (z, μ) - (((U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (z + e μ)) -
      star ((U ⟨z, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v z)) else 0 with hKdef
  set g : X → 𝔼 := fun y ↦ f y +
    ∑ μ, (star (U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField J (y - e μ, μ)) -
      (star (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y) +
        ∑ μ, star ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) * ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1))
        (euclideanField v y) with hgdef
  have hlap : ∀ y, χ y ≠ 0 → LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) y =
      ∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (K ν) y + g y := by
    intro y hy
    obtain ⟨hyP, hnb⟩ := hP y hy
    rw [latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq e U v J f y
      (heq y hy)]
    congr 1
    refine sum_congr rfl fun μ _ ↦ ?_
    have h1 : y + (-e) μ ∈ P ∧ y + (-e) μ + e μ ∈ P :=
      ⟨(hnb μ).2, by rw [Pi.neg_apply, neg_add_cancel_right]; exact hyP⟩
    have h2 : y ∈ P ∧ y + e μ ∈ P := ⟨hyP, (hnb μ).1⟩
    simp only [LatticeResolvent.latticeDerivCLM_apply, hKdef, ite_eq_left h1, ite_eq_left h2]
  have hKb : ∀ ν, ∀ y ∈ P, ‖K ν y‖ ≤ H + 2 * α * Uv := by
    intro ν y _
    by_cases hc : y ∈ P ∧ y + e ν ∈ P
    · simp only [hKdef, ite_eq_left hc]
      have ha : ‖((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (y + e ν))‖ ≤ α * Uv :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul (hU y ν hc.1 hc.2) (hu _ hc.2) (norm_nonneg _) hα)
      have hb : ‖star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v y)‖ ≤ α * Uv := by
        refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
        rw [_root_.norm_star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1)]
        exact mul_le_mul (hU y ν hc.1 hc.2) (hu _ hc.1) (norm_nonneg _) hα
      calc _ ≤ ‖euclideanField J (y, ν)‖ +
            ‖((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (y + e ν)) -
              star ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v y)‖ := norm_sub_le _ _
        _ ≤ H + (α * Uv + α * Uv) :=
          add_le_add (hJ y ν hc.1 hc.2) ((norm_sub_le _ _).trans (add_le_add ha hb))
        _ = H + 2 * α * Uv := by ring
    · simp only [hKdef, ite_eq_right hc, norm_zero]
      positivity
  have hgb : ∀ y, ‖χ y • g y‖ ≤
      F + Fintype.card ι * (α * H) + (β + Fintype.card ι * α ^ 2) * Uv := by
    intro y
    by_cases hy : χ y = 0
    · rw [hy, zero_smul, norm_zero]
      positivity
    obtain ⟨hyP, hnb⟩ := hP y hy
    have hyP' : ∀ μ, y - e μ ∈ P ∧ y - e μ + e μ ∈ P := fun μ ↦
      ⟨by rw [sub_eq_add_neg]; exact (hnb μ).2, by rw [sub_add_cancel]; exact hyP⟩
    have hB : ∀ μ, ‖(U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α := fun μ ↦
      hU _ μ (hyP' μ).1 (hyP' μ).2
    have hsum : ‖∑ μ, (star (U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField J (y - e μ, μ))‖ ≤ Fintype.card ι * (α * H) := by
      refine (norm_sum_le _ _).trans ?_
      calc _ ≤ ∑ _μ : ι, α * H := sum_le_sum fun μ _ ↦ by
            refine (ContinuousLinearMap.le_opNorm _ _).trans
              (mul_le_mul ?_ (hJ _ μ (hyP' μ).1 (hyP' μ).2) (norm_nonneg _) hα)
            have hs1 := _root_.star_sub (U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) (1 : 𝔼 →L[ℂ] 𝔼)
            have hn := _root_.norm_star ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            rw [hs1, _root_.star_one] at hn
            exact hn.le.trans (hB μ)
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hZ : ‖star (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y) +
        ∑ μ, star ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1) * ((U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)‖ ≤
        β + Fintype.card ι * α ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [_root_.norm_star (divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y)]
        exact hdiv y hy
      · refine (norm_sum_le _ _).trans ?_
        calc _ ≤ ∑ _μ : ι, α ^ 2 := sum_le_sum fun μ _ ↦ by
              rw [CStarRing.norm_star_mul_self (x := (U ⟨y - e μ, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1), sq]
              exact mul_self_le_mul_self (norm_nonneg _) (hB μ)
          _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
    have hgy : ‖g y‖ ≤ F + Fintype.card ι * (α * H) + (β + Fintype.card ι * α ^ 2) * Uv := by
      simp only [hgdef]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (hf y hy) hsum)) ((ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul hZ (hu y hyP) (norm_nonneg _) (by positivity))))
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ y)).trans hgy
  have hx'' : χ (x + lw.sum) = 1 := by rw [← hend]; exact hx'
  have hflat := LatticeResolvent.norm_apply_add_sum_sub_le_of_cutoff_eq (E := 𝔼) e one_pos hs
    hγ0 hγ1 χ P hlap hχ hDχ hΔχ hP hu hKb (by positivity) hgb hl hx hx''
  rw [← hend, hlen, one_mul] at hflat
  have hx'P : pathEnd e x w ∈ P := (hP _ (by rw [hx']; exact one_ne_zero)).1
  have hT : ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ w.length * α :=
    norm_pathHolonomy_sub_one_le hw
  set T : 𝔼 →L[ℂ] 𝔼 := ((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
  have hTu : ‖T (euclideanField v (pathEnd e x w)) -
      euclideanField v (pathEnd e x w)‖ ≤ w.length * α * Uv := by
    have heq' : T (euclideanField v (pathEnd e x w)) -
        euclideanField v (pathEnd e x w) = (T - 1)
          (euclideanField v (pathEnd e x w)) := by
      rw [_root_.sub_apply, one_apply_eq_self]
    rw [heq']
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hT (hu _ hx'P) (norm_nonneg _) (by positivity))
  calc _ ≤ ‖T (euclideanField v (pathEnd e x w)) -
          euclideanField v (pathEnd e x w)‖ +
        ‖euclideanField v (pathEnd e x w) - euclideanField v x‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ w.length * α * Uv + _ := add_le_add hTu hflat
    _ = _ := add_comm _ _

/-- **The hypotheses of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff` hold
jointly at every gauge field and every field `u`**: with the cutoff `χ ≡ 1` on the patch `P = univ`
(`A₁ = A₂ = 0`), the source `J = D u` and `f = 0` (the equation is `D* (D u) = D* (D u)`), `s = 1`,
`γ = 1/2`, and global bounds `Uv`, `α`, `β`, `H` of `u`, of the links' distance from `1`, of the
link divergence and of `D u`. This instance is degenerate: at `s = 1` its conclusion already
follows from the triangle inequality, the cutoff is constant and the masking is void; the
joint premise witness at a non-constant cutoff is the example after
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled`. -/
example (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ) (x : X)
    (w : List (ι × Bool)) {Uv α β H : ℝ} (hα0 : 0 ≤ α) (hH0 : 0 ≤ H)
    (hUv : ∀ y, ‖euclideanField v y‖ ≤ Uv) (hα' : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hβ' : ∀ y, ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ β)
    (hH' : ∀ b, ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) b‖ ≤ H) :
    ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v (pathEnd e x w)) - euclideanField v x‖ ≤
      (32 / (1 - 1 / 2) * 1 ^ (1 - 1 / 2 : ℝ) * (Fintype.card ι * (H + 2 * α * Uv + 2 * 0 * Uv)) +
        6 * 1 ^ (2 - 1 / 2 : ℝ) * ((1 ^ 2)⁻¹ * Uv +
          (0 + Fintype.card ι * (α * H) + (β + Fintype.card ι * α ^ 2) * Uv) + 0 * Uv +
          Fintype.card ι * (0 * (H + 2 * α * Uv)))) * (w.length : ℝ) ^ (1 / 2 : ℝ) +
        w.length * α * Uv :=
  norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff e U v
    (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (fun _ ↦ 0) (fun _ ↦ 1) Set.univ
    one_pos (by norm_num) (by norm_num) hα0 hH0
    (fun y _ ↦ by rw [← Matrix.mulVec_mulVec, add_zero])
    (fun _ ↦ by norm_num)
    (fun ν y ↦ by simp [LatticeResolvent.latticeDerivCLM_apply])
    (fun y ↦ by norm_num [LatticeResolvent.latticeLaplacianCLM_apply])
    (fun _ _ ↦ ⟨Set.mem_univ _, fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩⟩)
    (fun y _ ↦ hUv y) (fun _ _ _ _ ↦ hα' _) (fun y _ ↦ hβ' y) (fun y ν _ _ ↦ hH' (y, ν))
    (fun _ _ ↦ norm_zero.le) (fun l _ ↦ hα' l) rfl rfl

/-- **The transported Hölder bound at the scale `s`**: under the hypotheses of
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff` with link amplitude `a / s`, link
divergence `d b / s²`, cutoff differences `k₁ / s` and `k₂ / s²`, and a word of length `|w| ≤ s`,
`‖T_w u(x') - u(x)‖ ≤ s^{-γ} (A_U Uv + A_J s H + 6 s² F) |w|^γ` with
`A_U = d C (2 a + 2 k₁) + 6 (1 + k₂ + d (b + a²) + 2 d k₁ a) + a`, `A_J = d C + 6 d (a + k₁)`,
`C = 32 / (1 - γ)`, `d = #ι`. The constants depend on `d`, `γ`, `a`, `b`, `k₁`, `k₂` only, not on
`s`, the volume, the fibre or the fields; the transport term `|w| (a / s) Uv` of the unscaled bound
is absorbed by `|w| / s ≤ (|w| / s)^γ`. -/
theorem norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (J : (X × ι) × κ → ℂ) (f : X → 𝔼) (χ : X → ℝ) (P : Set X)
    {s γ k₁ k₂ a b Uv H F : ℝ} (hs : 0 < s) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (ha : 0 ≤ a)
    (hH : 0 ≤ H)
    (heq : ∀ y, χ y ≠ 0 → euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y =
      euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y)
    (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ ν y, |LatticeResolvent.latticeDerivCLM ℝ e 1 ν χ y| ≤ k₁ / s)
    (hΔχ : ∀ y, |LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y| ≤ k₂ / s ^ 2)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hu : ∀ y ∈ P, ‖euclideanField v y‖ ≤ Uv)
    (hU : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖(U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ a / s)
    (hdiv : ∀ y, χ y ≠ 0 →
      ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ Fintype.card ι * b / s ^ 2)
    (hJ : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖euclideanField J (y, ν)‖ ≤ H)
    (hf : ∀ y, χ y ≠ 0 → ‖f y‖ ≤ F) {x : X} {w : List (ι × Bool)}
    (hw : ∀ l ∈ pathLinks e x w, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ a / s) (hws : (w.length : ℝ) ≤ s)
    (hx : χ x = 1) (hx' : χ (pathEnd e x w) = 1) :
    ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v (pathEnd e x w)) - euclideanField v x‖ ≤
      s ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * a + 2 * k₁) +
          6 * (1 + k₂ + Fintype.card ι * (b + a ^ 2) + 2 * Fintype.card ι * k₁ * a) + a) * Uv +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (a + k₁)) * s * H +
        6 * s ^ 2 * F) * (w.length : ℝ) ^ γ := by
  have hxP : x ∈ P := (hP x (by rw [hx]; exact one_ne_zero)).1
  have hUv : 0 ≤ Uv := (norm_nonneg _).trans (hu x hxP)
  have h := norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff e U v J f χ P hs hγ0
    hγ1 (div_nonneg ha hs.le) hH heq hχ hDχ hΔχ hP hu hU hdiv hJ hf hw hx hx'
  refine h.trans ?_
  have hs0 : s ≠ 0 := hs.ne'
  have hγ' : 1 - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  have h1 : s ^ (1 - γ) = s * s ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
  have h2 : s ^ (2 - γ) = s ^ 2 * s ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_two]
  have hw0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have ht0 : 0 ≤ (w.length : ℝ) / s := div_nonneg hw0 hs.le
  have ht1 : (w.length : ℝ) / s ≤ 1 := (div_le_one hs).2 hws
  have hpow : (w.length : ℝ) / s ≤ ((w.length : ℝ) / s) ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 hγ0 hγ1.le
  have hdv : ((w.length : ℝ) / s) ^ γ = s ^ (-γ) * (w.length : ℝ) ^ γ := by
    rw [Real.div_rpow hw0 hs.le, Real.rpow_neg hs.le, div_eq_mul_inv, mul_comm]
  have ht : (w.length : ℝ) * (a / s) * Uv ≤ s ^ (-γ) * a * Uv * (w.length : ℝ) ^ γ := by
    calc (w.length : ℝ) * (a / s) * Uv = a * Uv * ((w.length : ℝ) / s) := by ring
      _ ≤ a * Uv * (s ^ (-γ) * (w.length : ℝ) ^ γ) := by
          rw [← hdv]
          exact mul_le_mul_of_nonneg_left hpow (mul_nonneg ha hUv)
      _ = _ := by ring
  calc _ = s ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * a + 2 * k₁) +
          6 * (1 + k₂ + Fintype.card ι * (b + a ^ 2) + 2 * Fintype.card ι * k₁ * a)) * Uv +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (a + k₁)) * s * H +
        6 * s ^ 2 * F) * (w.length : ℝ) ^ γ + (w.length : ℝ) * (a / s) * Uv := by
        rw [h1, h2]
        field_simp
        ring
    _ ≤ s ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * a + 2 * k₁) +
          6 * (1 + k₂ + Fintype.card ι * (b + a ^ 2) + 2 * Fintype.card ι * k₁ * a)) * Uv +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (a + k₁)) * s * H +
        6 * s ^ 2 * F) * (w.length : ℝ) ^ γ + s ^ (-γ) * a * Uv * (w.length : ℝ) ^ γ :=
        add_le_add_right ht _
    _ = _ := by ring

/-- **A joint premise witness of
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled` at a non-constant cutoff,
a ball, any admissible `V` and a single-bond `J`, symbolic in the torus side `n` and the scale `R`;
on the plateau `u ≡ c`, so the conclusion reduces to the transport estimate**:
on `(ℤ/n)^ι` with the unit steps, `s = R`; the cutoff
`χ = torusCutoff R r x₀` (`k₁ = 1`, `k₂ = 2 d`: `abs_latticeDerivCLM_torusCutoff_le`,
`abs_latticeLaplacianCLM_torusCutoff_le`); the patch `P`, the torus ball of radius
`d (r + R - 1) + 2` around `x₀`, which contains the support of `χ` and its neighbours
(`torusDist_le_of_torusCutoff_ne_zero`, `torusDist_add_single_le`) and is a proper subset only
when `d ⌊n / 2⌋ > d (r + R - 1) + 2`, i.e. for `n > 2 (r + R - 1) + O(1)`; the gauge field
`U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂` (`ν₁ ≠ ν₂`), for any unitary-valued `V` within
`b / R` of `1` with `V(t₀ + 1) ≠ V(t₀)` at some `t₀`, whose link divergence vanishes
(`y - e_{ν₂}` has the coordinate `y_{ν₁}`); the abelian phases `exp (i (b / R²) φ(t))` with
`|φ| ≤ R`, `|φ(t + 1) - φ(t)| ≤ 1`, `φ(t₀ + 1) ≠ φ(t₀)` and `0 < b < π R` satisfy every hypothesis
on `V` of this and the next instance together (the abelian-phase example below; such `φ` exist on
`ℤ/n` for every `n ≥ 2`, the indicator example below); the nonconstant
field `u = χ c`; the rough source `J` equal to `h e_{k₀}` on the single bond `b₀` and to `0`
elsewhere; `f = D* D u - D* J`; and any word of length at most `R` between two points of the
plateau `|y - x₀| + R - 1 ≤ r`. The hypotheses then hold with `a = b`, `Uv = ‖c‖`, `H = h` and
`F = (2 d R⁻² + 2 d (b / R) (b / R + R⁻¹) + 3 d (b / R)²) ‖c‖ + 2 d h`
(`norm_euclideanField_covariantLaplacian_le_of_smul`,
`norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le`). For `h ≤ ‖c‖ / R²` every term of
`A_U Uv + A_J R H + 6 R² F` is `‖c‖` times a factor depending on `d`, `b`, `γ` only, so the right
side is `(|w| / R)^γ` times such a multiple of `‖c‖`. The conclusion is NOT an exercise of the
flat Hölder bound: at both observation points `u = χ c = c`, so the left side is
`‖(T_w - 1) c‖ ≤ (|w| / R) b ‖c‖` (`norm_pathHolonomy_sub_one_le`), the flat bound is evaluated on
a zero difference and `f` absorbs `J`. The second conjunct: the square spanned by `ν₁`, `ν₂` at
every `y` with `y_{ν₁} = t₀` has holonomy `V(t₀ + 1) V(t₀)⁻¹ ≠ 1`, so the instance is curved;
only this square's curvature is compiled (the curvature example below). -/
example {n R r : ℕ} [NeZero n] [DecidableEq ι] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) {b h γ : ℝ} (hb : 0 ≤ b) (hh : 0 ≤ h) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (hV : ∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R)
    {t₀ : ZMod n} (hV₀ : V (t₀ + 1) ≠ V t₀)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (c : κ → ℂ) (b₀ : (ι → ZMod n) × ι) (k₀ : κ)
    (v : (ι → ZMod n) × κ → ℂ) (hv : ∀ p, v p = (torusCutoff R r x₀ p.1 : ℂ) * c p.2)
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwl : (w.length : ℝ) ≤ R) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ ≤
      (R : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * b + 2 * 1) +
          6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (0 + b ^ 2) +
            2 * Fintype.card ι * 1 * b) + b) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (b + 1)) * R * h +
        6 * (R : ℝ) ^ 2 * ((2 * Fintype.card ι / (R : ℝ) ^ 2 + 0 +
          2 * Fintype.card ι * (b / R) * (b / R + (R : ℝ)⁻¹) + 3 * Fintype.card ι * (b / R) ^ 2) *
            ‖(WithLp.toLp 2 c : 𝔼)‖ + Fintype.card ι * (2 * h))) * (w.length : ℝ) ^ γ ∧
      ∀ y : ι → ZMod n, y ν₁ = t₀ →
        squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ ≠ 1 := by
  classical
  refine ⟨?_, fun y hy ↦ ?_⟩
  swap
  · have hsq : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ =
        V (y ν₁ + 1) * (V (y ν₁))⁻¹ := by
      simp [squareHolonomy, hU, hν]
    rw [hsq, Ne, mul_inv_eq_one, hy]
    exact hV₀
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set z : 𝔼 := WithLp.toLp 2 c with hz
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  have hu : ∀ y, euclideanField v y = χ y • z := by
    intro y
    ext k
    simp [euclideanField, hv, hz, hχdef]
  have hun : ∀ y, ‖euclideanField v y‖ ≤ ‖z‖ := fun y ↦ by
    rw [hu, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
  have hUa : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R := by
    intro l
    rw [hU l]
    split_ifs
    · exact hV _
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hb hR0.le
  have hdiv0 : ∀ y, divergence (Pi.single · 1 : ι → ι → ZMod n)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y
    rw [divergence_apply]
    refine sum_eq_zero fun μ _ ↦ sub_eq_zero.2 ?_
    have hUμ : U ⟨y - Pi.single μ 1, μ⟩ = U ⟨y, μ⟩ := by
      rw [hU, hU]
      by_cases hμ : μ = ν₂
      · simp [hμ, Pi.single_eq_of_ne hν]
      · simp [hμ]
    exact congrArg (fun T : unitary (𝔼 →L[ℂ] 𝔼) ↦ (T : 𝔼 →L[ℂ] 𝔼)) hUμ
  have hLu := fun y ↦ norm_euclideanField_covariantLaplacian_le_of_smul
    (Pi.single · 1 : ι → ι → ZMod n) U v χ z hu hχ1
    (fun μ y ↦ abs_torusCutoff_add_single_sub_le hR r x₀ y μ)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) (div_nonneg hb hR0.le) hUa y
    (β := 0) (by rw [hdiv0, norm_zero])
  set J : ((ι → ZMod n) × ι) × κ → ℂ := fun p ↦
    if p.1 = b₀ then (EuclideanSpace.single k₀ (h : ℂ) : 𝔼) p.2 else 0 with hJdef
  have hJf : ∀ q, euclideanField J q =
      if q = b₀ then EuclideanSpace.single k₀ (h : ℂ) else 0 := by
    intro q
    ext k
    by_cases hq : q = b₀ <;> simp [euclideanField, hJdef, hq]
  have hJn : ∀ q, ‖euclideanField J q‖ ≤ h := by
    intro q
    rw [hJf]
    split_ifs
    · simp [abs_of_nonneg hh]
    · rw [norm_zero]
      exact hh
  set f : (ι → ZMod n) → 𝔼 := fun y ↦
    euclideanField (((covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U)ᴴ *
      covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U) *ᵥ v) y -
    euclideanField ((covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
      (fun _ _ ↦ True) U)ᴴ *ᵥ J) y with hfdef
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  exact norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled
    (Pi.single · 1 : ι → ι → ZMod n) U v J f χ P (k₁ := 1) (k₂ := 2 * Fintype.card ι)
    (a := b) (b := 0) hR0 hγ0 hγ1 hb hh (fun y _ ↦ by simp only [hfdef]; abel) hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hun y)
    (fun _ _ _ _ ↦ hUa _) (fun y _ ↦ by rw [hdiv0, norm_zero, mul_zero, zero_div])
    (fun y ν _ _ ↦ hJn _)
    (fun y _ ↦ (norm_sub_le _ _).trans (add_le_add (hLu y)
      (norm_euclideanField_conjTranspose_covariantDiffMatrix_mulVec_le _ U J y
        (fun μ ↦ hJn _) (fun μ ↦ hJn _))))
    (fun l _ ↦ hUa l) hwl (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hx')

/-- **An instance of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled` beyond
the transport estimate (compiled lower bound, regime `b < 1/2`), symbolic in `n` and `R`; its
conclusion follows from covariant telescoping `|w| sup ‖D u‖ ≤ |w| H` since `J = D u`, so the rough
source, localization and the flat Hölder step are not exercised**: the cutoff `χ = torusCutoff R r
x₀`, the ball `P` and the gauge field `U(y, ν₂) = V(y_{ν₁})` of the joint premise witness above, but
the field `u = g c` with a second profile `g = torusCutoff R r' x₁` at any centre `x₁` and radius
`r'` (the `_of_smul` bounds accept any scalar profile with these difference bounds), the source `J =
D u` and `f = 0`: the equation `D* D u = D* J` holds everywhere and the source enters only through
`‖J‖ ≤ (b / R + R⁻¹) ‖c‖` (`norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul`), no
difference of `J`. The observation points range over the whole plateau of `χ`, where `u(x') - u(x) =
(g(x') - g(x)) c`; this is nonzero wherever `g(x') ≠ g(x)` and `c ≠ 0`, which happens on the
transition annulus of `g` (`0 < g < 1`) when it meets that plateau. The second conjunct is the lower
bound `‖T_w u(x') - u(x)‖ ≥ |g(x') - g(x)| ‖c‖ - |w| (b / R) ‖c‖`: whenever `|g(x') - g(x)| > 2 |w|
b / R` the left side exceeds the transport estimate `‖(T_w - 1) u(x')‖ ≤ |w| (b / R) ‖c‖`
(`norm_pathHolonomy_sub_one_le`), so the conclusion does not follow from the transport estimate
alone; it does follow from covariant telescoping along the word, `‖T_w u(x') - u(x)‖ ≤ |w| sup ‖D u‖
≤ |w| H`. The third conjunct is the curvature of the `(ν₁, ν₂)` squares at `y_{ν₁} = t₀`, as above.
-/
example {n R r : ℕ} [NeZero n] [DecidableEq ι] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) {b γ : ℝ} (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (hV : ∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R)
    {t₀ : ZMod n} (hV₀ : V (t₀ + 1) ≠ V t₀)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (c : κ → ℂ) (x₁ : ι → ZMod n) {r' : ℕ} (v : (ι → ZMod n) × κ → ℂ)
    (hv : ∀ p, v p = (torusCutoff R r' x₁ p.1 : ℂ) * c p.2)
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwl : (w.length : ℝ) ≤ R) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ ≤
      (R : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * b + 2 * 1) +
          6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (0 + b ^ 2) +
            2 * Fintype.card ι * 1 * b) + b) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (b + 1)) * R *
          ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
        6 * (R : ℝ) ^ 2 * 0) * (w.length : ℝ) ^ γ ∧
      |torusCutoff R r' x₁ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) -
          torusCutoff R r' x₁ x| * ‖(WithLp.toLp 2 c : 𝔼)‖ -
          w.length * (b / R) * ‖(WithLp.toLp 2 c : 𝔼)‖ ≤
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
          𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
          euclideanField v x‖ ∧
      ∀ y : ι → ZMod n, y ν₁ = t₀ →
        squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ ≠ 1 := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set z : 𝔼 := WithLp.toLp 2 c with hz
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  set g : (ι → ZMod n) → ℝ := torusCutoff R r' x₁ with hgdef
  have hg1 : ∀ y, |g y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r' x₁ y)).trans_le (torusCutoff_le_one hR r' x₁ y)
  have hu : ∀ y, euclideanField v y = g y • z := by
    intro y
    ext k
    simp [euclideanField, hv, hz, hgdef]
  have hun : ∀ y, ‖euclideanField v y‖ ≤ ‖z‖ := fun y ↦ by
    rw [hu, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg1 y)
  have hUa : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R := by
    intro l
    rw [hU l]
    split_ifs
    · exact hV _
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hb hR0.le
  have hdiv0 : ∀ y, divergence (Pi.single · 1 : ι → ι → ZMod n)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y
    rw [divergence_apply]
    refine sum_eq_zero fun μ _ ↦ sub_eq_zero.2 ?_
    have hUμ : U ⟨y - Pi.single μ 1, μ⟩ = U ⟨y, μ⟩ := by
      rw [hU, hU]
      by_cases hμ : μ = ν₂
      · simp [hμ, Pi.single_eq_of_ne hν]
      · simp [hμ]
    exact congrArg (fun T : unitary (𝔼 →L[ℂ] 𝔼) ↦ (T : 𝔼 →L[ℂ] 𝔼)) hUμ
  have hDu : ∀ q : (ι → ZMod n) × ι, ‖euclideanField
      (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U *ᵥ v) q‖ ≤
        (b / R + (R : ℝ)⁻¹) * ‖z‖ := fun q ↦
    norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul _ U v g z hu hg1
      (fun μ y ↦ abs_torusCutoff_add_single_sub_le hR r' x₁ y μ) hUa q.1 q.2
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  refine ⟨norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled
    (Pi.single · 1 : ι → ι → ZMod n) U v
    (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U *ᵥ v)
    (fun _ ↦ 0) χ P (k₁ := 1) (k₂ := 2 * Fintype.card ι)
    (a := b) (b := 0) hR0 hγ0 hγ1 hb (by positivity)
    (fun y _ ↦ by rw [← Matrix.mulVec_mulVec, add_zero]) hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hun y)
    (fun _ _ _ _ ↦ hUa _) (fun y _ ↦ by rw [hdiv0, norm_zero, mul_zero, zero_div])
    (fun y ν _ _ ↦ hDu (y, ν)) (fun _ _ ↦ norm_zero.le)
    (fun l _ ↦ hUa l) hwl (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hx'), ?_,
    fun y hy ↦ ?_⟩
  · set T : 𝔼 →L[ℂ] 𝔼 :=
      ((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) with hTdef
    set x' := pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w with hx'def
    have hT : ‖T - 1‖ ≤ w.length * (b / R) := norm_pathHolonomy_sub_one_le fun l _ ↦ hUa l
    have hsplit : T (euclideanField v x') - euclideanField v x =
        (g x' - g x) • z + (T - 1) (g x' • z) := by
      rw [hu, hu, _root_.sub_apply, one_apply_eq_self, sub_smul]
      abel
    have h1 : ‖(T - 1) (g x' • z)‖ ≤ w.length * (b / R) * ‖z‖ := by
      refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hT ?_ (norm_nonneg _)
        (by positivity))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (hg1 _)
    have h2 : ‖(g x' - g x) • z‖ ≤ ‖T (euclideanField v x') - euclideanField v x‖ +
        ‖(T - 1) (g x' • z)‖ := by
      rw [hsplit]
      calc ‖(g x' - g x) • z‖ = ‖((g x' - g x) • z + (T - 1) (g x' • z)) -
            (T - 1) (g x' • z)‖ := by rw [add_sub_cancel_right]
        _ ≤ _ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs] at h2
    linarith
  · have hsq : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ =
        V (y ν₁ + 1) * (V (y ν₁))⁻¹ := by
      simp [squareHolonomy, hU, hν]
    rw [hsq, Ne, mul_inv_eq_one, hy]
    exact hV₀

/-- **An implicit-solution instance of
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled`, symbolic in `n` and `R`**:
at the trivial field `U = 1` take any bond source `J` with `‖J‖ ≤ H` (no difference, curl or
Hölder bound of `J`) and the solution `u = R_s D* J` of the flat massive equation
`(R⁻² + Δ) u = D* J` (`s = R`, `R_s = (R⁻² + Δ)⁻¹`), so that `D* D u = D* J + f` with
`f = -R⁻² u`. The hypotheses hold with the cutoff `torusCutoff R r x₀`, the ball of radius
`d (r + R - 1) + 2`, `a = b = 0`, `Uv = 6 d R H`
(`LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le`) and
`F = R⁻² Uv`. No bound on `D u` is among the premises, so the conclusion is not a telescoping
estimate from them: it is the local Hölder step itself, read on an implicitly defined solution with
a rough source. At `U = 1` the conclusion is also implied by the global flat bound
`LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_apply_add_sum_sub_le`;
the instance exercises the rough source and the flat Hölder step, neither the connection nor the
localization. At `γ = 0`, or when `R^γ ≤ 32 d / (1 - γ)`, the bound `2 sup ‖u‖ ≤ 2 Uv` already gives
the conclusion: the coefficient of `Uv` is at least `64 d / (1 - γ)`, and `|w| ≥ 1` unless the word
is empty (then the left side vanishes). -/
example {n R r : ℕ} [NeZero n] [DecidableEq ι] (hR : 0 < R) (x₀ : ι → ZMod n) {H γ : ℝ}
    (hH : 0 ≤ H) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (J : ((ι → ZMod n) × ι) × κ → ℂ)
    (hJ : ∀ q, ‖euclideanField J q‖ ≤ H) (v : (ι → ZMod n) × κ → ℂ)
    (hv : ∀ y, euclideanField v y =
      Ring.inverse (((R : ℝ) ^ 2)⁻¹ • (1 : ((ι → ZMod n) → 𝔼) →L[ℝ] ((ι → ZMod n) → 𝔼)) +
        LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1 : ι → ι → ZMod n) 1)
        (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ν
          (fun z ↦ euclideanField J (z, ν))) y)
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwl : (w.length : ℝ) ≤ R) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (1 : LatticeLink (ι → ZMod n) ι →
        unitary (𝔼 →L[ℂ] 𝔼)) x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ ≤
      (R : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * 0 + 2 * 1) +
          6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (0 + 0 ^ 2) +
            2 * Fintype.card ι * 1 * 0) + 0) * (Fintype.card ι * (6 * R) * H) +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (0 + 1)) * R * H +
        6 * (R : ℝ) ^ 2 * (((R : ℝ) ^ 2)⁻¹ * (Fintype.card ι * (6 * R) * H))) *
          (w.length : ℝ) ^ γ := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set e : ι → ι → ZMod n := (Pi.single · 1) with he
  set U1 : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼) := 1 with hU1
  have hU1c : ∀ l, ((U1 l : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := fun l ↦ by
    simp [hU1]
  set F : ι → (ι → ZMod n) → 𝔼 := fun ν z ↦ euclideanField J (z, ν) with hFdef
  set φ : (ι → ZMod n) → 𝔼 := euclideanField v with hφ
  set Rs := Ring.inverse (((R : ℝ) ^ 2)⁻¹ • (1 : ((ι → ZMod n) → 𝔼) →L[ℝ] ((ι → ZMod n) → 𝔼)) +
    LatticeResolvent.latticeLaplacianCLM 𝔼 e 1) with hRs
  have hφeq : φ = Rs (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν)) := funext hv
  have hunit := (LatticeResolvent.isUnit_and_norm_ringInverse_massiveLaplacian_le (E := 𝔼) e
    one_ne_zero hR0).1
  have hres : ((R : ℝ) ^ 2)⁻¹ • φ + LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 φ =
      ∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν) := by
    have h1 := congrArg (fun T : ((ι → ZMod n) → 𝔼) →L[ℝ] ((ι → ZMod n) → 𝔼) ↦
      T (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν))) (Ring.mul_inverse_cancel _ hunit)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1
    rw [hφeq]
    simpa only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self] using h1
  have hFn : ∀ ν, ‖F ν‖ ≤ H := fun ν ↦
    (pi_norm_le_iff_of_nonneg hH).2 fun z ↦ hJ (z, ν)
  have hUv : ∀ y, ‖φ y‖ ≤ Fintype.card ι * (6 * R) * H := fun y ↦
    (norm_le_pi_norm φ y).trans (by
      rw [hφeq]
      exact LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le e
        one_pos hR0 hFn)
  have hlap : ∀ y, euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U1)ᴴ *
      covariantDiffMatrix e (fun _ _ ↦ True) U1) *ᵥ v) y =
        LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 φ y := by
    intro y
    rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
      LatticeResolvent.latticeLaplacianCLM_apply]
    simp only [hU1c, star_one, one_apply_eq_self, one_pow, inv_one, one_smul, sub_eq_add_neg,
      two_smul, hφ]
  have hcod : ∀ y, euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U1)ᴴ *ᵥ J) y =
      (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν)) y := by
    intro y
    rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [LatticeResolvent.latticeDerivCLM_apply]
    simp only [hU1c, star_one, one_apply_eq_self, inv_one, one_smul, hFdef, Pi.neg_apply,
      sub_eq_add_neg]
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  have hdiv0 : ∀ y, divergence e (fun l ↦ (U1 l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y
    rw [divergence_apply]
    exact Finset.sum_eq_zero fun μ _ ↦ by rw [hU1c, hU1c, sub_self]
  have hU0 : ∀ l, ‖(U1 l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ 0 / R := fun l ↦ by
    rw [hU1c, sub_self, norm_zero, zero_div]
  exact norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled e U1 v J
    (fun y ↦ -((R : ℝ) ^ 2)⁻¹ • φ y) χ P (k₁ := 1) (k₂ := 2 * Fintype.card ι)
    (a := 0) (b := 0) hR0 hγ0 hγ1 le_rfl hH
    (fun y _ ↦ by
      rw [hlap, hcod, ← hres, Pi.add_apply, Pi.smul_apply, neg_smul]
      abel)
    hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hUv y)
    (fun _ _ _ _ ↦ hU0 _) (fun y _ ↦ by rw [hdiv0, norm_zero, mul_zero, zero_div])
    (fun y ν _ _ ↦ hJ _)
    (fun y _ ↦ by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hUv y) (by positivity))
    (fun l _ ↦ hU0 l) hwl (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hx')

/-- **Transported Hölder bound for the covariant gradient, coefficient change at the two ends**:
under the hypotheses of `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds`, with the change
of `U(·, μ)` along the path replaced by a bound `Bc` on `‖U(x', μ) - U(x, μ)‖` at its two ends,
`‖T_w (D_μ u)(x') - (D_μ u)(x)‖` is at most
`32/(1-γ) s^{1-γ} |w|^γ ((1 + A₂) Uv / s² + 2 d A₁ V₀ / s + W₀) + |w| (α V + α V₀) + Bc Uv`,
`V₀ = V + α Uv`, `W₀ = W + β Uv + 2 d α V + 3 d α² Uv`, `0 ≤ γ < 1`, `s > 0`, `d = #ι`. The
correction `(U(x', μ) - U(x, μ)) u(x' + e μ)` is bounded at the two ends of the path, so a Hölder
bound on the coefficient enters directly; the rest of the proof is that of the per-link form. -/
theorem norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (χ : X → ℝ) (P : Set X) {s γ A₁ A₂ α β Bc Uv V W : ℝ} (hs : 0 < s) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hα : 0 ≤ α)
    (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ ν y, |LatticeResolvent.latticeDerivCLM ℝ e 1 ν χ y| ≤ A₁ / s)
    (hΔχ : ∀ y, |LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y| ≤ A₂ / s ^ 2)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hu : ∀ y ∈ P, ‖euclideanField v y‖ ≤ Uv)
    (hU : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖(U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hDu : ∀ y ν, y ∈ P → y + e ν ∈ P →
      ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, ν)‖ ≤ V)
    (hdiv : ∀ y, χ y ≠ 0 → ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ β)
    (hW : ∀ y, χ y ≠ 0 → ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y‖ ≤ W)
    (μ : ι) {x : X} {w : List (ι × Bool)}
    (hw : ∀ l ∈ pathLinks e x w, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hcoef : ‖(U ⟨pathEnd e x w, μ⟩ : 𝔼 →L[ℂ] 𝔼) - (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤ Bc)
    (hwP : ∀ l ∈ pathLinks e x w, l.site + e μ ∈ P ∧ l.site + e μ + e l.dir ∈ P)
    (hx : χ x = 1) (hxμ : χ (x + e μ) = 1) (hx' : χ (pathEnd e x w) = 1)
    (hx'μ : χ (pathEnd e x w + e μ) = 1) :
    ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (pathEnd e x w, μ)) -
        euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      32 / (1 - γ) * s ^ (1 - γ) * (w.length : ℝ) ^ γ *
          ((1 + A₂) * Uv / s ^ 2 + 2 * Fintype.card ι * A₁ * (V + α * Uv) / s +
            (W + (β * Uv + 2 * Fintype.card ι * α * V + 3 * Fintype.card ι * α ^ 2 * Uv))) +
        (w.length * (α * V + α * (V + α * Uv)) + Bc * Uv) := by
  classical
  have hdiff := euclideanField_covariantDiffMatrix_mulVec e U v
  have hflat : ∀ y ν, y ∈ P → y + e ν ∈ P →
      ‖euclideanField v (y + e ν) - euclideanField v y‖ ≤ V + α * Uv := by
    intro y ν hy hyν
    have heq : euclideanField v (y + e ν) - euclideanField v y =
        euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, ν) -
          ((U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1) (euclideanField v (y + e ν)) := by
      rw [hdiff, _root_.sub_apply, one_apply_eq_self]
      abel
    rw [heq]
    exact (norm_sub_le _ _).trans (add_le_add (hDu y ν hy hyν)
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hU y ν hy hyν) (hu _ hyν) (norm_nonneg _) hα)))
  have hχx : χ x ≠ 0 := by rw [hx]; exact one_ne_zero
  have hxP := hP x hχx
  have hUv : 0 ≤ Uv := (norm_nonneg _).trans (hu x hxP.1)
  have hV0 : 0 ≤ V := (norm_nonneg _).trans (hDu x μ hxP.1 (hxP.2 μ).1)
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans (hdiv x hχx)
  have hW00 : 0 ≤ W := (norm_nonneg _).trans (hW x hχx)
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hnn : 0 ≤ β * Uv + 2 * Fintype.card ι * α * V + 3 * Fintype.card ι * α ^ 2 * Uv :=
    add_nonneg (add_nonneg (mul_nonneg hβ0 hUv)
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hd) hα) hV0))
      (mul_nonneg (mul_nonneg (mul_nonneg zero_le_three hd) (sq_nonneg α)) hUv)
  have hsuppD : ∀ ν y, LatticeResolvent.latticeDerivCLM ℝ e 1 ν χ y ≠ 0 →
      y ∈ P ∧ y + e ν ∈ P := by
    intro ν y hy
    by_cases h0 : χ y = 0
    · have h1 : χ (y + e ν) ≠ 0 := by
        intro h1
        apply hy
        rw [LatticeResolvent.latticeDerivCLM_apply, h0, h1, sub_zero, smul_zero]
      obtain ⟨hP1, hP2⟩ := hP _ h1
      have h3 := (hP2 ν).2
      rw [add_neg_cancel_right] at h3
      exact ⟨h3, hP1⟩
    · exact ⟨(hP y h0).1, ((hP y h0).2 ν).1⟩
  have hsuppΔ : ∀ y, χ y ≠ 0 ∨ LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y ≠ 0 → y ∈ P := by
    intro y hy
    by_contra hyP
    have h0 : χ y = 0 := by_contra fun h ↦ hyP (hP y h).1
    have h1 : ∀ ν, χ (y + e ν) = 0 := fun ν ↦ by_contra fun h ↦ hyP (by
      simpa only [add_neg_cancel_right] using ((hP _ h).2 ν).2)
    have h2 : ∀ ν, χ (y + -e ν) = 0 := fun ν ↦ by_contra fun h ↦ hyP (by
      simpa only [neg_add_cancel_right] using ((hP _ h).2 ν).1)
    rcases hy with hy | hy
    · exact hy h0
    · apply hy
      rw [LatticeResolvent.latticeLaplacianCLM_apply]
      simp [h0, h1, h2]
  have hΔu : ∀ y, χ y ≠ 0 →
      ‖LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 (euclideanField v) y‖ ≤
        W + (β * Uv + 2 * Fintype.card ι * α * V + 3 * Fintype.card ι * α ^ 2 * Uv) := by
    intro y hy
    obtain ⟨hyP, hnb⟩ := hP y hy
    have hyP' : ∀ ν, y - e ν ∈ P ∧ y - e ν + e ν ∈ P := fun ν ↦
      ⟨by rw [sub_eq_add_neg]; exact (hnb ν).2, by rw [sub_add_cancel]; exact hyP⟩
    have h1 := norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff e U v y
      (α := α) (β := β) (A := Uv) (B := V) hα
      (fun ν ↦ ⟨hU y ν hyP (hnb ν).1, hU _ ν (hyP' ν).1 (hyP' ν).2⟩) (hdiv y hy) (hu y hyP)
      (fun ν ↦ ⟨hu _ (hnb ν).1, hu _ (hyP' ν).1⟩)
      (fun ν ↦ ⟨hDu y ν hyP (hnb ν).1, hDu _ ν (hyP' ν).1 (hyP' ν).2⟩)
    rw [norm_sub_rev] at h1
    exact (norm_le_norm_add_norm_sub' _ _).trans (add_le_add (hW y hy) h1)
  set lw : List X := w.map fun t ↦ if t.2 then e t.1 else -e t.1
  have hend : pathEnd e x w = x + lw.sum := pathEnd_eq_add_sum x w
  have hl : ∀ z ∈ lw, ∃ ν, z = e ν ∨ z = -e ν := by
    intro z hz
    obtain ⟨⟨ν, c⟩, -, rfl⟩ := List.mem_map.1 hz
    cases c
    · exact ⟨ν, Or.inr rfl⟩
    · exact ⟨ν, Or.inl rfl⟩
  have hlen : lw.length = w.length := List.length_map _
  have heng := LatticeResolvent.norm_latticeDerivCLM_apply_sub_le_of_cutoff (E := 𝔼) e
    (U := Uv) (V := V + α * Uv)
    (W := W + (β * Uv + 2 * Fintype.card ι * α * V + 3 * Fintype.card ι * α ^ 2 * Uv)) one_pos hs
    hγ0 hγ1 χ (euclideanField v) hχ hDχ hΔχ hUv (add_nonneg hV0 (mul_nonneg hα hUv))
    (add_nonneg hW00 hnn)
    (fun y hy ↦ hu y (hsuppΔ y hy))
    (fun ν y hy ↦ by
      rw [LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul]
      exact hflat y ν (hsuppD ν y hy).1 (hsuppD ν y hy).2)
    hΔu μ x hl hx hxμ (by rw [← hend]; exact hx') (by rw [← hend]; exact hx'μ)
  rw [← hend, hlen, one_mul] at heng
  have hx'P := hP _ (by rw [hx']; exact one_ne_zero : χ (pathEnd e x w) ≠ 0)
  have h1 : ‖(((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1)
      (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (pathEnd e x w, μ))‖ ≤
        w.length * α * V :=
    (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (norm_pathHolonomy_sub_one_le hw)
      (hDu _ μ hx'P.1 (hx'P.2 μ).1) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hα))
  have hshift : ‖euclideanField v (pathEnd e x w + e μ) - euclideanField v (x + e μ)‖ ≤
      w.length * (V + α * Uv) := by
    refine norm_apply_pathEnd_sub_le (g := fun y ↦ euclideanField v (y + e μ)) fun l hl ↦ ?_
    have h := hflat _ l.dir (hwP l hl).1 (hwP l hl).2
    rwa [add_right_comm l.site (e μ) (e l.dir)] at h
  have h3 : ‖((U ⟨pathEnd e x w, μ⟩ : 𝔼 →L[ℂ] 𝔼) - (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼))
      (euclideanField v (pathEnd e x w + e μ))‖ ≤ Bc * Uv :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hcoef (hu _ (hx'P.2 μ).1) (norm_nonneg _) ((norm_nonneg _).trans hcoef))
  have h4 : ‖((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
      (euclideanField v (pathEnd e x w + e μ) - euclideanField v (x + e μ))‖ ≤
        α * (w.length * (V + α * Uv)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hU x μ hxP.1 (hxP.2 μ).1) hshift (norm_nonneg _) hα)
  have hsplit : ((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (pathEnd e x w, μ)) -
        euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ) =
      (((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1)
        (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (pathEnd e x w, μ)) +
      ((LatticeResolvent.latticeDerivCLM 𝔼 e 1 μ (euclideanField v) (pathEnd e x w) -
          LatticeResolvent.latticeDerivCLM 𝔼 e 1 μ (euclideanField v) x) +
        (((U ⟨pathEnd e x w, μ⟩ : 𝔼 →L[ℂ] 𝔼) - (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼))
            (euclideanField v (pathEnd e x w + e μ)) +
          ((U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) - 1)
            (euclideanField v (pathEnd e x w + e μ) - euclideanField v (x + e μ)))) := by
    rw [hdiff, hdiff, LatticeResolvent.latticeDerivCLM_apply,
      LatticeResolvent.latticeDerivCLM_apply, inv_one, one_smul, one_smul]
    simp only [_root_.sub_apply, one_apply_eq_self, map_sub]
    abel
  rw [hsplit]
  calc _ ≤ w.length * α * V + (32 / (1 - γ) * s ^ (1 - γ) * (w.length : ℝ) ^ γ *
          ((1 + A₂) * Uv / s ^ 2 + 2 * Fintype.card ι * A₁ * (V + α * Uv) / s +
            (W + (β * Uv + 2 * Fintype.card ι * α * V + 3 * Fintype.card ι * α ^ 2 * Uv))) +
          (Bc * Uv + α * (w.length * (V + α * Uv)))) :=
        (norm_add_le _ _).trans (add_le_add h1 ((norm_add_le _ _).trans
          (add_le_add heng ((norm_add_le _ _).trans (add_le_add h3 h4)))))
    _ = _ := by ring

/-- **Transported Hölder bound for the covariant gradient from local bounds**: let `χ` be a
cutoff with `|χ| ≤ 1`, `|D_ν χ| ≤ A₁ / s`, `|Δ χ| ≤ A₂ / s²` (unit spacing), `P` a patch containing
the support of `χ` and its neighbours; on `P` let `‖u‖ ≤ Uv` and let every link with both ends in
`P` be within `α` of `1` and carry `‖D u‖ ≤ V`; wherever `χ ≠ 0` let the link divergence be at most
`β` and `‖D* D u‖ ≤ W`. For a word `w` from `x` to `x'` whose links are within `α` of `1`, along
whose links `U(·, μ)` changes by at most `b`, whose links shifted by `e μ` have both ends in `P`,
and with
`χ = 1` at `x`, `x + e μ`, `x'`, `x' + e μ`: `‖T_w (D_μ u)(x') - (D_μ u)(x)‖` is at most
`32/(1-γ) s^{1-γ} |w|^γ ((1 + A₂) Uv / s² + 2 d A₁ V₀ / s + W₀) + |w| (α V + b Uv + α V₀)`,
`V₀ = V + α Uv`, `W₀ = W + β Uv + 2 d α V + 3 d α² Uv`, `0 ≤ γ < 1`, `s > 0`, `d = #ι`. Proof:
`V₀` and `W₀` bound the flat difference and the flat Laplacian of `u`
(`D u - δ u = (U - 1) u(· + e μ)`,
`norm_euclideanField_covariantLaplacian_sub_le_of_covariantDiff`);
`LatticeResolvent.norm_latticeDerivCLM_apply_sub_le_of_cutoff` bounds the flat part; the correction
`(U(x', μ) - U(x, μ)) u(x' + e μ) + (U(x, μ) - 1) (u(x' + e μ) - u(x + e μ))` is telescoped along
the path (`norm_apply_pathEnd_sub_le`); the transport costs `|w| α V`
(`norm_pathHolonomy_sub_one_le`). It is the case `Bc = |w| b` of
`norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change`. No smallness of the
connection is assumed. -/
theorem norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (χ : X → ℝ) (P : Set X) {s γ A₁ A₂ α β b Uv V W : ℝ} (hs : 0 < s) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hα : 0 ≤ α)
    (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ ν y, |LatticeResolvent.latticeDerivCLM ℝ e 1 ν χ y| ≤ A₁ / s)
    (hΔχ : ∀ y, |LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y| ≤ A₂ / s ^ 2)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hu : ∀ y ∈ P, ‖euclideanField v y‖ ≤ Uv)
    (hU : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖(U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hDu : ∀ y ν, y ∈ P → y + e ν ∈ P →
      ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, ν)‖ ≤ V)
    (hdiv : ∀ y, χ y ≠ 0 → ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ β)
    (hW : ∀ y, χ y ≠ 0 → ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y‖ ≤ W)
    (μ : ι) {x : X} {w : List (ι × Bool)}
    (hw : ∀ l ∈ pathLinks e x w, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ α)
    (hb : ∀ l ∈ pathLinks e x w,
      ‖(U ⟨l.site + e l.dir, μ⟩ : 𝔼 →L[ℂ] 𝔼) - (U ⟨l.site, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤ b)
    (hwP : ∀ l ∈ pathLinks e x w, l.site + e μ ∈ P ∧ l.site + e μ + e l.dir ∈ P)
    (hx : χ x = 1) (hxμ : χ (x + e μ) = 1) (hx' : χ (pathEnd e x w) = 1)
    (hx'μ : χ (pathEnd e x w + e μ) = 1) :
    ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (pathEnd e x w, μ)) -
        euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      32 / (1 - γ) * s ^ (1 - γ) * (w.length : ℝ) ^ γ *
          ((1 + A₂) * Uv / s ^ 2 + 2 * Fintype.card ι * A₁ * (V + α * Uv) / s +
            (W + (β * Uv + 2 * Fintype.card ι * α * V + 3 * Fintype.card ι * α ^ 2 * Uv))) +
        w.length * (α * V + b * Uv + α * (V + α * Uv)) :=
  (norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change e U v χ P hs hγ0 hγ1 hα
    hχ hDχ hΔχ hP hu hU hDu hdiv hW μ hw
    (norm_apply_pathEnd_sub_le (g := fun y ↦ (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼)) hb) hwP hx hxμ hx'
    hx'μ).trans_eq (by ring)

/-- **The transported Hölder bound for the covariant gradient at the scale `s`**: under the
hypotheses of `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change` with link
amplitude `a / s`, link divergence `d b / s²`, cutoff differences `k₁ / s` and `k₂ / s²`, the
coefficient change `‖U(x', μ) - U(x, μ)‖ ≤ H_c s^{-1-γ} |w|^γ` and a word of length `|w| ≤ s`,
`‖T_w (D_μ u)(x') - (D_μ u)(x)‖ ≤ s^{1-γ} |w|^γ (C A + 2 a V / s + (a² + H_c) Uv / s²)` with
`A = W + 2 d (k₁ + a) V / s + (1 + k₂ + 2 d k₁ a + d b + 3 d a²) Uv / s²`, `C = 32 / (1 - γ)`,
`d = #ι`. The constant multiplying `s^{1-γ} |w|^γ` is explicit in `d`, `γ`, `a`, `b`, `k₁`, `k₂`,
`H_c` and the bounds `Uv / s²`, `V / s`, `W`; the linear terms `|w| (…)` of the unscaled bound are
absorbed by `|w| ≤ s^{1-γ} |w|^γ`. -/
theorem norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_scaled
    (e : ι → X) (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) (v : X × κ → ℂ)
    (χ : X → ℝ) (P : Set X) {s γ k₁ k₂ a b Hc Uv V W : ℝ} (hs : 0 < s) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (ha : 0 ≤ a)
    (hχ : ∀ y, |χ y| ≤ 1)
    (hDχ : ∀ ν y, |LatticeResolvent.latticeDerivCLM ℝ e 1 ν χ y| ≤ k₁ / s)
    (hΔχ : ∀ y, |LatticeResolvent.latticeLaplacianCLM ℝ e 1 χ y| ≤ k₂ / s ^ 2)
    (hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + e ν ∈ P ∧ y + -e ν ∈ P)
    (hu : ∀ y ∈ P, ‖euclideanField v y‖ ≤ Uv)
    (hU : ∀ y ν, y ∈ P → y + e ν ∈ P → ‖(U ⟨y, ν⟩ : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ a / s)
    (hDu : ∀ y ν, y ∈ P → y + e ν ∈ P →
      ‖euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (y, ν)‖ ≤ V)
    (hdiv : ∀ y, χ y ≠ 0 →
      ‖divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y‖ ≤ Fintype.card ι * b / s ^ 2)
    (hW : ∀ y, χ y ≠ 0 → ‖euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y‖ ≤ W)
    (μ : ι) {x : X} {w : List (ι × Bool)}
    (hw : ∀ l ∈ pathLinks e x w, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ a / s)
    (hcoef : ‖(U ⟨pathEnd e x w, μ⟩ : 𝔼 →L[ℂ] 𝔼) - (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤
      Hc * s ^ (-1 - γ) * (w.length : ℝ) ^ γ)
    (hwP : ∀ l ∈ pathLinks e x w, l.site + e μ ∈ P ∧ l.site + e μ + e l.dir ∈ P)
    (hws : (w.length : ℝ) ≤ s)
    (hx : χ x = 1) (hxμ : χ (x + e μ) = 1) (hx' : χ (pathEnd e x w) = 1)
    (hx'μ : χ (pathEnd e x w + e μ) = 1) :
    ‖((pathHolonomy e U x w : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (pathEnd e x w, μ)) -
        euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      s ^ (1 - γ) * (w.length : ℝ) ^ γ *
        (32 / (1 - γ) * (W + 2 * Fintype.card ι * (k₁ + a) * V / s +
            (1 + k₂ + 2 * Fintype.card ι * k₁ * a + Fintype.card ι * b +
              3 * Fintype.card ι * a ^ 2) * Uv / s ^ 2) +
          2 * a * V / s + (a ^ 2 + Hc) * Uv / s ^ 2) := by
  have hxP := hP x (by rw [hx]; exact one_ne_zero)
  have hUv : 0 ≤ Uv := (norm_nonneg _).trans (hu x hxP.1)
  have hV : 0 ≤ V := (norm_nonneg _).trans (hDu x μ hxP.1 (hxP.2 μ).1)
  have h := norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change e U v χ P
    (A₁ := k₁) (A₂ := k₂) (β := Fintype.card ι * b / s ^ 2) hs hγ0 hγ1 (div_nonneg ha hs.le)
    hχ hDχ hΔχ hP hu hU hDu hdiv hW μ hw hcoef hwP hx hxμ hx' hx'μ
  refine h.trans ?_
  have hs0 : s ≠ 0 := hs.ne'
  have hγ' : 1 - γ ≠ 0 := (sub_pos.2 hγ1).ne'
  have hw0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have ht0 : 0 ≤ (w.length : ℝ) / s := div_nonneg hw0 hs.le
  have ht1 : (w.length : ℝ) / s ≤ 1 := (div_le_one hs).2 hws
  have hpow : (w.length : ℝ) / s ≤ ((w.length : ℝ) / s) ^ γ := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge' ht0 ht1 hγ0 hγ1.le
  have hdv : ((w.length : ℝ) / s) ^ γ = s ^ (-γ) * (w.length : ℝ) ^ γ := by
    rw [Real.div_rpow hw0 hs.le, Real.rpow_neg hs.le, div_eq_mul_inv, mul_comm]
  have h1 : s ^ (1 - γ) = s * s ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_one]
  have h2 : s ^ (-1 - γ) = s⁻¹ * s ^ (-γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hs, Real.rpow_neg_one]
  have hlin : (w.length : ℝ) ≤ s ^ (1 - γ) * (w.length : ℝ) ^ γ := by
    have h3 := mul_le_mul_of_nonneg_left hpow hs.le
    rw [mul_div_cancel₀ _ hs0, hdv] at h3
    rw [h1, mul_assoc]
    exact h3
  have hY : 0 ≤ 2 * a * V / s + a ^ 2 * Uv / s ^ 2 :=
    add_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two ha) hV) hs.le)
      (div_nonneg (mul_nonneg (sq_nonneg a) hUv) (sq_nonneg s))
  calc _ = 32 / (1 - γ) * s ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (W + 2 * Fintype.card ι * (k₁ + a) * V / s +
            (1 + k₂ + 2 * Fintype.card ι * k₁ * a + Fintype.card ι * b +
              3 * Fintype.card ι * a ^ 2) * Uv / s ^ 2) +
        (w.length : ℝ) * (2 * a * V / s + a ^ 2 * Uv / s ^ 2) +
        s ^ (1 - γ) * (w.length : ℝ) ^ γ * (Hc * Uv / s ^ 2) := by
        rw [h2, h1]
        field_simp
        ring
    _ ≤ 32 / (1 - γ) * s ^ (1 - γ) * (w.length : ℝ) ^ γ *
          (W + 2 * Fintype.card ι * (k₁ + a) * V / s +
            (1 + k₂ + 2 * Fintype.card ι * k₁ * a + Fintype.card ι * b +
              3 * Fintype.card ι * a ^ 2) * Uv / s ^ 2) +
        s ^ (1 - γ) * (w.length : ℝ) ^ γ * (2 * a * V / s + a ^ 2 * Uv / s ^ 2) +
        s ^ (1 - γ) * (w.length : ℝ) ^ γ * (Hc * Uv / s ^ 2) :=
        add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right hlin hY)) le_rfl
    _ = _ := by ring

/-- **A joint premise witness of `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds` at a
non-constant cutoff, a ball and any admissible `V` (no source here), symbolic in `n` and `R`; on
the plateau `u ≡ c`, so `D_μ u = (U - 1) c` at the plateau sites and the conclusion reduces to the
transport estimate and the coefficient-change terms**: the data of the instance after
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled` (the cutoff
`torusCutoff R r x₀`, the ball of radius `d (r + R - 1) + 2`, the gauge field
`U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` otherwise with `‖V - 1‖ ≤ b / R`, the field `u = χ c`), with
consecutive values of `V` within `b / R²` of each other, any direction `μ`, the four sites `x`,
`x + e μ`, `x'`, `x' + e μ` in the plateau and the sites of the word within `r` of `x₀`. The
hypotheses hold with `s = R`, `A₁ = 1`, `A₂ = 2 d`, `α = b / R`, `β = 0`, the coefficient change
`b / R²`, `Uv = ‖c‖`, `V = (b / R + R⁻¹) ‖c‖`
(`norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul`) and
`W = (2 d R⁻² + 2 d (b / R) (b / R + R⁻¹) + 3 d (b / R)²) ‖c‖`
(`norm_euclideanField_covariantLaplacian_le_of_smul`). As in the previous instance, the second
conjunct is a square with holonomy `≠ 1` at every `y` with `y_{ν₁} = t₀` (`V(t₀ + 1) ≠ V(t₀)`),
the only curvature compiled, and the ball is proper only for `n > 2 (r + R - 1) + O(1)`;
abelian phases satisfy the hypotheses on `V` together (the abelian-phase example below). -/
example {n R r : ℕ} [NeZero n] [DecidableEq ι] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) {b γ : ℝ} (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (hV : ∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R)
    {t₀ : ZMod n} (hV₀ : V (t₀ + 1) ≠ V t₀)
    (hVL : ∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - (V t : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (c : κ → ℂ) (v : (ι → ZMod n) × κ → ℂ)
    (hv : ∀ p, v p = (torusCutoff R r x₀ p.1 : ℂ) * c p.2) (μ : ι)
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hxμ : torusDist x₀ (x + Pi.single μ 1) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx'μ : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w + Pi.single μ 1) +
      ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwr : ∀ l ∈ pathLinks (Pi.single · 1 : ι → ι → ZMod n) x w, torusDist x₀ l.site ≤ r) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
          (fun _ _ ↦ True) U *ᵥ v) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
          (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      32 / (1 - γ) * (R : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
          ((1 + 2 * Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ / (R : ℝ) ^ 2 +
            2 * Fintype.card ι * 1 * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
              b / R * ‖(WithLp.toLp 2 c : 𝔼)‖) / R +
            ((2 * Fintype.card ι / (R : ℝ) ^ 2 + 0 +
              2 * Fintype.card ι * (b / R) * (b / R + (R : ℝ)⁻¹) +
                3 * Fintype.card ι * (b / R) ^ 2) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
              (0 * ‖(WithLp.toLp 2 c : 𝔼)‖ +
                2 * Fintype.card ι * (b / R) * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
                3 * Fintype.card ι * (b / R) ^ 2 * ‖(WithLp.toLp 2 c : 𝔼)‖))) +
        w.length * (b / R * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
          b / R ^ 2 * ‖(WithLp.toLp 2 c : 𝔼)‖ +
          b / R * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
            b / R * ‖(WithLp.toLp 2 c : 𝔼)‖)) ∧
      ∀ y : ι → ZMod n, y ν₁ = t₀ →
        squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ ≠ 1 := by
  classical
  refine ⟨?_, fun y hy ↦ ?_⟩
  swap
  · have hsq : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ =
        V (y ν₁ + 1) * (V (y ν₁))⁻¹ := by
      simp [squareHolonomy, hU, hν]
    rw [hsq, Ne, mul_inv_eq_one, hy]
    exact hV₀
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨ν₁⟩)
  set z : 𝔼 := WithLp.toLp 2 c with hz
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  have hu : ∀ y, euclideanField v y = χ y • z := by
    intro y
    ext k
    simp [euclideanField, hv, hz, hχdef]
  have hun : ∀ y, ‖euclideanField v y‖ ≤ ‖z‖ := fun y ↦ by
    rw [hu, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ1 y)
  have hUa : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R := by
    intro l
    rw [hU l]
    split_ifs
    · exact hV _
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hb hR0.le
  have hdiv0 : ∀ y, divergence (Pi.single · 1 : ι → ι → ZMod n)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y
    rw [divergence_apply]
    refine sum_eq_zero fun μ _ ↦ sub_eq_zero.2 ?_
    have hUμ : U ⟨y - Pi.single μ 1, μ⟩ = U ⟨y, μ⟩ := by
      rw [hU, hU]
      by_cases hμ : μ = ν₂
      · simp [hμ, Pi.single_eq_of_ne hν]
      · simp [hμ]
    exact congrArg (fun T : unitary (𝔼 →L[ℂ] 𝔼) ↦ (T : 𝔼 →L[ℂ] 𝔼)) hUμ
  have hDχ' : ∀ μ y, |χ (y + Pi.single μ 1) - χ y| ≤ (R : ℝ)⁻¹ := fun μ y ↦
    abs_torusCutoff_add_single_sub_le hR r x₀ y μ
  have hDu := norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul
    (Pi.single · 1 : ι → ι → ZMod n) U v χ z hu hχ1 hDχ' hUa
  have hLu := fun y ↦ norm_euclideanField_covariantLaplacian_le_of_smul
    (Pi.single · 1 : ι → ι → ZMod n) U v χ z hu hχ1 hDχ'
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) (div_nonneg hb hR0.le) hUa y
    (β := 0) (by rw [hdiv0, norm_zero])
  have hcoef : ∀ y ν', ‖(U ⟨y + Pi.single ν' 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) -
      (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2 := by
    intro y ν'
    rw [hU, hU]
    dsimp only
    split_ifs
    · rw [Pi.add_apply]
      by_cases hd : ν' = ν₁
      · subst hd
        rw [Pi.single_eq_same]
        exact hVL _
      · rw [Pi.single_eq_of_ne (Ne.symm hd), add_zero, sub_self, norm_zero]
        exact div_nonneg hb (by positivity)
    · rw [sub_self, norm_zero]
      exact div_nonneg hb (by positivity)
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  have hrr : (r : ℝ) ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) :=
    (Nat.cast_le.2 (Nat.le_add_right r (R - 1))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hd1)
  have hwP : ∀ l ∈ pathLinks (Pi.single · 1 : ι → ι → ZMod n) x w,
      l.site + Pi.single μ 1 ∈ P ∧ l.site + Pi.single μ 1 + Pi.single l.dir 1 ∈ P := by
    intro l hl
    have h0 := hwr l hl
    have h1 := torusDist_triangle x₀ l.site (l.site + Pi.single μ 1)
    have h2 := torusDist_add_single_le l.site μ
    have h3 := torusDist_triangle x₀ (l.site + Pi.single μ 1)
      (l.site + Pi.single μ 1 + Pi.single l.dir 1)
    have h4 := torusDist_add_single_le (l.site + Pi.single μ 1) l.dir
    exact ⟨show torusDist x₀ _ ≤ _ by linarith, show torusDist x₀ _ ≤ _ by linarith⟩
  exact norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds
    (Pi.single · 1 : ι → ι → ZMod n) U v χ P (s := R) (A₁ := 1) (A₂ := 2 * Fintype.card ι)
    (α := b / R) (β := 0) (b := b / R ^ 2) (Uv := ‖z‖) hR0 hγ0 hγ1 (div_nonneg hb hR0.le) hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hun y)
    (fun _ _ _ _ ↦ hUa _) (fun y ν _ _ ↦ hDu y ν) (fun y _ ↦ by rw [hdiv0, norm_zero])
    (fun y _ ↦ hLu y) μ (fun l _ ↦ hUa l) (fun l _ ↦ hcoef l.site l.dir) hwP
    (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hxμ) (torusCutoff_eq_one hR hx')
    (torusCutoff_eq_one hR hx'μ)

/-- **An instance of `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds` beyond the
transport estimate (a reading: no lower bound is compiled), symbolic in `n` and `R`; its conclusion
follows from second-order covariant telescoping, so the rough source, localization and the flat
Hölder step are not exercised**: the
data of the gradient witness above, but the field `u = g c` with
the second profile `g = torusCutoff R r' x₁` (any centre `x₁`, radius `r'`), while the cutoff stays
`χ = torusCutoff R r x₀`. Then `D_μ u(y) = (U(y, μ) - 1) (g(y + e μ) c) + (g(y + e μ) - g(y)) c`
(`euclideanField_covariantDiffMatrix_mulVec`). On the transition annulus of `g` inside the
plateau of `χ` the flat difference `g(y + e μ) - g(y)` changes along the word wherever the second
differences of `g` do not vanish; there (a reading, no lower bound is compiled) the flat part of
the bound (`LatticeResolvent.norm_latticeDerivCLM_apply_sub_le_of_cutoff`) acts on a nonzero
difference.
The constants are those of the witness above (`g` has the difference bounds of `χ`). -/
example {n R r : ℕ} [NeZero n] [DecidableEq ι] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) {b γ : ℝ} (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (hV : ∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R)
    {t₀ : ZMod n} (hV₀ : V (t₀ + 1) ≠ V t₀)
    (hVL : ∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - (V t : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (c : κ → ℂ) (x₁ : ι → ZMod n) {r' : ℕ} (v : (ι → ZMod n) × κ → ℂ)
    (hv : ∀ p, v p = (torusCutoff R r' x₁ p.1 : ℂ) * c p.2) (μ : ι)
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hxμ : torusDist x₀ (x + Pi.single μ 1) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx'μ : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w + Pi.single μ 1) +
      ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwr : ∀ l ∈ pathLinks (Pi.single · 1 : ι → ι → ZMod n) x w, torusDist x₀ l.site ≤ r) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
          (fun _ _ ↦ True) U *ᵥ v) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
          (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      32 / (1 - γ) * (R : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
          ((1 + 2 * Fintype.card ι) * ‖(WithLp.toLp 2 c : 𝔼)‖ / (R : ℝ) ^ 2 +
            2 * Fintype.card ι * 1 * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
              b / R * ‖(WithLp.toLp 2 c : 𝔼)‖) / R +
            ((2 * Fintype.card ι / (R : ℝ) ^ 2 + 0 +
              2 * Fintype.card ι * (b / R) * (b / R + (R : ℝ)⁻¹) +
                3 * Fintype.card ι * (b / R) ^ 2) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
              (0 * ‖(WithLp.toLp 2 c : 𝔼)‖ +
                2 * Fintype.card ι * (b / R) * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
                3 * Fintype.card ι * (b / R) ^ 2 * ‖(WithLp.toLp 2 c : 𝔼)‖))) +
        w.length * (b / R * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖) +
          b / R ^ 2 * ‖(WithLp.toLp 2 c : 𝔼)‖ +
          b / R * ((b / R + (R : ℝ)⁻¹) * ‖(WithLp.toLp 2 c : 𝔼)‖ +
            b / R * ‖(WithLp.toLp 2 c : 𝔼)‖)) ∧
      ∀ y : ι → ZMod n, y ν₁ = t₀ →
        squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ ≠ 1 := by
  classical
  refine ⟨?_, fun y hy ↦ ?_⟩
  swap
  · have hsq : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U y ν₁ ν₂ =
        V (y ν₁ + 1) * (V (y ν₁))⁻¹ := by
      simp [squareHolonomy, hU, hν]
    rw [hsq, Ne, mul_inv_eq_one, hy]
    exact hV₀
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨ν₁⟩)
  set z : 𝔼 := WithLp.toLp 2 c with hz
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  set g : (ι → ZMod n) → ℝ := torusCutoff R r' x₁ with hgdef
  have hg1 : ∀ y, |g y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r' x₁ y)).trans_le (torusCutoff_le_one hR r' x₁ y)
  have hu : ∀ y, euclideanField v y = g y • z := by
    intro y
    ext k
    simp [euclideanField, hv, hz, hgdef]
  have hun : ∀ y, ‖euclideanField v y‖ ≤ ‖z‖ := fun y ↦ by
    rw [hu, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg1 y)
  have hUa : ∀ l, ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R := by
    intro l
    rw [hU l]
    split_ifs
    · exact hV _
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hb hR0.le
  have hdiv0 : ∀ y, divergence (Pi.single · 1 : ι → ι → ZMod n)
      (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y
    rw [divergence_apply]
    refine sum_eq_zero fun μ _ ↦ sub_eq_zero.2 ?_
    have hUμ : U ⟨y - Pi.single μ 1, μ⟩ = U ⟨y, μ⟩ := by
      rw [hU, hU]
      by_cases hμ : μ = ν₂
      · simp [hμ, Pi.single_eq_of_ne hν]
      · simp [hμ]
    exact congrArg (fun T : unitary (𝔼 →L[ℂ] 𝔼) ↦ (T : 𝔼 →L[ℂ] 𝔼)) hUμ
  have hDg : ∀ μ y, |g (y + Pi.single μ 1) - g y| ≤ (R : ℝ)⁻¹ := fun μ y ↦
    abs_torusCutoff_add_single_sub_le hR r' x₁ y μ
  have hDu := norm_euclideanField_covariantDiffMatrix_mulVec_le_of_smul
    (Pi.single · 1 : ι → ι → ZMod n) U v g z hu hg1 hDg hUa
  have hLu := fun y ↦ norm_euclideanField_covariantLaplacian_le_of_smul
    (Pi.single · 1 : ι → ι → ZMod n) U v g z hu hg1 hDg
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r' x₁ y) (div_nonneg hb hR0.le) hUa y
    (β := 0) (by rw [hdiv0, norm_zero])
  have hcoef : ∀ y ν', ‖(U ⟨y + Pi.single ν' 1, μ⟩ : 𝔼 →L[ℂ] 𝔼) -
      (U ⟨y, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2 := by
    intro y ν'
    rw [hU, hU]
    dsimp only
    split_ifs
    · rw [Pi.add_apply]
      by_cases hd : ν' = ν₁
      · subst hd
        rw [Pi.single_eq_same]
        exact hVL _
      · rw [Pi.single_eq_of_ne (Ne.symm hd), add_zero, sub_self, norm_zero]
        exact div_nonneg hb (by positivity)
    · rw [sub_self, norm_zero]
      exact div_nonneg hb (by positivity)
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  have hrr : (r : ℝ) ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) :=
    (Nat.cast_le.2 (Nat.le_add_right r (R - 1))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hd1)
  have hwP : ∀ l ∈ pathLinks (Pi.single · 1 : ι → ι → ZMod n) x w,
      l.site + Pi.single μ 1 ∈ P ∧ l.site + Pi.single μ 1 + Pi.single l.dir 1 ∈ P := by
    intro l hl
    have h0 := hwr l hl
    have h1 := torusDist_triangle x₀ l.site (l.site + Pi.single μ 1)
    have h2 := torusDist_add_single_le l.site μ
    have h3 := torusDist_triangle x₀ (l.site + Pi.single μ 1)
      (l.site + Pi.single μ 1 + Pi.single l.dir 1)
    have h4 := torusDist_add_single_le (l.site + Pi.single μ 1) l.dir
    exact ⟨show torusDist x₀ _ ≤ _ by linarith, show torusDist x₀ _ ≤ _ by linarith⟩
  exact norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds
    (Pi.single · 1 : ι → ι → ZMod n) U v χ P (s := R) (A₁ := 1) (A₂ := 2 * Fintype.card ι)
    (α := b / R) (β := 0) (b := b / R ^ 2) (Uv := ‖z‖) hR0 hγ0 hγ1 (div_nonneg hb hR0.le) hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hun y)
    (fun _ _ _ _ ↦ hUa _) (fun y ν _ _ ↦ hDu y ν) (fun y _ ↦ by rw [hdiv0, norm_zero])
    (fun y _ ↦ hLu y) μ (fun l _ ↦ hUa l) (fun l _ ↦ hcoef l.site l.dir) hwP
    (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hxμ) (torusCutoff_eq_one hR hx')
    (torusCutoff_eq_one hR hx'μ)

/-- **Distinct scalar phases give distinct exponential unitaries**: in a nontrivial
C⋆-algebra, `exp (i r) • 1 ≠ exp (i s) • 1` for real `r ≠ s` with `|r - s| < 2π`; the generators
are the self-adjoint scalars `(r : ℂ) • 1`, `(s : ℂ) • 1`. -/
theorem expUnitary_ofReal_smul_one_ne {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [ContinuousStar A] [CompleteSpace A] [StarModule ℂ A] [Nontrivial A] {r s : ℝ} (h₀ : r ≠ s)
    (h₁ : |r - s| < 2 * Real.pi) :
    selfAdjoint.expUnitary ⟨(r : ℂ) • (1 : A),
        (show IsSelfAdjoint (r : ℂ) from Complex.conj_ofReal r).smul (IsSelfAdjoint.one A)⟩ ≠
      selfAdjoint.expUnitary ⟨(s : ℂ) • (1 : A),
        (show IsSelfAdjoint (s : ℂ) from Complex.conj_ofReal s).smul (IsSelfAdjoint.one A)⟩ := by
  have hc : ∀ t : ℝ, (Complex.I • ((t : ℂ) • (1 : A))) = algebraMap ℂ A ((t : ℂ) * Complex.I) :=
    fun t ↦ by rw [Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  intro h
  have h' := congrArg (fun u : unitary A ↦ (u : A)) h
  simp only [selfAdjoint.expUnitary_coe] at h'
  change NormedSpace.exp (Complex.I • ((r : ℂ) • (1 : A))) =
    NormedSpace.exp (Complex.I • ((s : ℂ) • (1 : A))) at h'
  rw [hc, hc, ← NormedSpace.algebraMap_exp_comm, ← NormedSpace.algebraMap_exp_comm,
    ← Complex.exp_eq_exp_ℂ] at h'
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 ((algebraMap ℂ A).injective h')
  have hr : r = s + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp only [Int.cast_zero, zero_mul, add_zero] at hr
    exact h₀ hr
  have h2 : 2 * Real.pi ≤ |r - s| := by
    rw [hr, add_sub_cancel_left, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]
      exact_mod_cast Int.one_le_abs hn0
    nlinarith [Real.pi_pos]
  linarith

/-- **The gauge field `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` otherwise, is curved exactly where `V`
changes along `ν₁`**: the holonomy of the square at `x` spanned by `ν₁` then `ν₂` is
`V(x_{ν₁} + 1) V(x_{ν₁})⁻¹`, so it is `1` if and only if `V(x_{ν₁} + 1) = V(x_{ν₁})`. -/
example {n : ℕ} [NeZero n] [DecidableEq ι] {ν₁ ν₂ : ι} (hν : ν₁ ≠ ν₂)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1) (x : ι → ZMod n) :
    squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x ν₁ ν₂ = 1 ↔
      V (x ν₁ + 1) = V (x ν₁) := by
  have h : squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x ν₁ ν₂ =
      V (x ν₁ + 1) * (V (x ν₁))⁻¹ := by
    simp [squareHolonomy, hU, hν]
  rw [h, mul_inv_eq_one]

/-- **Abelian phases**: for `|φ| ≤ R`, `|φ(t + 1) - φ(t)| ≤ 1` and `0 < b < π R`, the unitaries
`V(t) = exp (i (b / R²) φ(t))` are within `b / R` of `1`, consecutive values are within `b / R²` of
each other, and `V(t + 1) ≠ V(t)` wherever `φ(t + 1) ≠ φ(t)` (`κ` nonempty). -/
example {n R : ℕ} [Nonempty κ] (hR : 0 < R) (φ : ZMod n → ℝ) (hφ : ∀ t, |φ t| ≤ R)
    (hφ' : ∀ t, |φ (t + 1) - φ t| ≤ 1) {b : ℝ} (hb : 0 < b) (hbR : b < Real.pi * R)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼))
    (hVφ : ∀ t, V t = selfAdjoint.expUnitary ⟨((b / R ^ 2 * φ t : ℝ) : ℂ) • (1 : 𝔼 →L[ℂ] 𝔼),
      (show IsSelfAdjoint ((b / R ^ 2 * φ t : ℝ) : ℂ) from Complex.conj_ofReal _).smul
        (IsSelfAdjoint.one _)⟩) :
    (∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R) ∧
      (∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - (V t : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2) ∧
      ∀ t, φ (t + 1) ≠ φ t → V (t + 1) ≠ V t := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have h1 : ‖(1 : 𝔼 →L[ℂ] 𝔼)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hbR2 : 0 ≤ b / (R : ℝ) ^ 2 := by positivity
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hVφ]
    refine (Unitary.norm_expUnitary_sub_one_le _).trans ?_
    change ‖((b / R ^ 2 * φ t : ℝ) : ℂ) • (1 : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R
    refine (norm_smul_le ((b / R ^ 2 * φ t : ℝ) : ℂ) (1 : 𝔼 →L[ℂ] 𝔼)).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    have h2 : |b / R ^ 2 * φ t| ≤ b / R := by
      rw [abs_mul, abs_of_nonneg hbR2]
      calc b / (R : ℝ) ^ 2 * |φ t| ≤ b / (R : ℝ) ^ 2 * R :=
            mul_le_mul_of_nonneg_left (hφ _) hbR2
        _ = b / R := by field_simp
    exact (mul_le_mul h2 h1 (norm_nonneg _) (by positivity)).trans_eq (mul_one _)
  · rw [hVφ, hVφ]
    have hs : (((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) - ((b / R ^ 2 * φ t : ℝ) : ℂ)) •
        (1 : 𝔼 →L[ℂ] 𝔼) = ((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) • (1 : 𝔼 →L[ℂ] 𝔼) -
          ((b / R ^ 2 * φ t : ℝ) : ℂ) • (1 : 𝔼 →L[ℂ] 𝔼) :=
      sub_smul (M := 𝔼 →L[ℂ] 𝔼) ((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) ((b / R ^ 2 * φ t : ℝ) : ℂ) 1
    refine (selfAdjoint.norm_expUnitary_sub_expUnitary_le _ _).trans ?_
    calc _ = ‖((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) • (1 : 𝔼 →L[ℂ] 𝔼) -
          ((b / R ^ 2 * φ t : ℝ) : ℂ) • (1 : 𝔼 →L[ℂ] 𝔼)‖ := rfl
      _ = ‖(((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) - ((b / R ^ 2 * φ t : ℝ) : ℂ)) •
          (1 : 𝔼 →L[ℂ] 𝔼)‖ := by rw [hs]
      _ ≤ ‖((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) - ((b / R ^ 2 * φ t : ℝ) : ℂ)‖ *
          ‖(1 : 𝔼 →L[ℂ] 𝔼)‖ :=
        norm_smul_le (((b / R ^ 2 * φ (t + 1) : ℝ) : ℂ) - ((b / R ^ 2 * φ t : ℝ) : ℂ))
          (1 : 𝔼 →L[ℂ] 𝔼)
      _ ≤ b / R ^ 2 * 1 := by
          refine mul_le_mul ?_ h1 (norm_nonneg _) hbR2
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
            abs_of_nonneg hbR2]
          exact (mul_le_mul_of_nonneg_left (hφ' t) hbR2).trans_eq (mul_one _)
      _ = b / R ^ 2 := mul_one _
  · obtain ⟨k⟩ := ‹Nonempty κ›
    have hk : (EuclideanSpace.single k (1 : ℂ) : 𝔼) ≠ 0 := by
      intro h
      have := congrArg (fun z : 𝔼 ↦ z k) h
      simp at this
    have : Nontrivial (𝔼 →L[ℂ] 𝔼) := ⟨⟨1, 0, fun h ↦ hk (by
      simpa using congrArg (fun T : 𝔼 →L[ℂ] 𝔼 ↦ T (EuclideanSpace.single k (1 : ℂ))) h)⟩⟩
    have hne : b / R ^ 2 * φ (t + 1) ≠ b / R ^ 2 * φ t := fun h ↦
      ht (mul_left_cancel₀ (by positivity) h)
    have hlt : |b / R ^ 2 * φ (t + 1) - b / R ^ 2 * φ t| < 2 * Real.pi := by
      rw [← mul_sub, abs_mul, abs_of_nonneg hbR2]
      have hd : |φ (t + 1) - φ t| ≤ 2 * R :=
        (abs_sub (φ (t + 1)) (φ t)).trans (by linarith [hφ (t + 1), hφ t])
      calc b / (R : ℝ) ^ 2 * |φ (t + 1) - φ t| ≤ b / (R : ℝ) ^ 2 * (2 * R) :=
            mul_le_mul_of_nonneg_left hd hbR2
        _ = 2 * (b / R) := by field_simp
        _ < 2 * Real.pi := by
            have : b / R < Real.pi := (div_lt_iff₀ hR0).2 hbR
            linarith
    rw [hVφ, hVφ]
    exact expUnitary_ofReal_smul_one_ne hne hlt

/-- **A nonconstant phase on `ℤ/n`, `n ≥ 2`**: the indicator of `0` satisfies `|φ| ≤ 1`,
`|φ(t + 1) - φ(t)| ≤ 1` and `φ(0 + 1) ≠ φ(0)`. -/
example {n : ℕ} (hn : 1 < n) :
    (∀ t : ZMod n, |(if t = 0 then (1 : ℝ) else 0)| ≤ 1) ∧
      (∀ t : ZMod n, |(if t + 1 = 0 then (1 : ℝ) else 0) - (if t = 0 then 1 else 0)| ≤ 1) ∧
      (if (0 : ZMod n) + 1 = 0 then (1 : ℝ) else 0) ≠ (if (0 : ZMod n) = 0 then 1 else 0) := by
  have h10 : (1 : ZMod n) ≠ 0 := by
    have : Fact (1 < n) := ⟨hn⟩
    exact one_ne_zero
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs <;> simp
  · simp [h10]

/-- **An instance of `LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le` at a nonzero curl,
symbolic in `n` and `R`; its conclusion follows from telescoping, `|l| κ`**: the shear field
`B_{ν₂}(y) = φ(y_{ν₁})`, `B_μ = 0` for `μ ≠ ν₂`
(`ν₁ ≠ ν₂`, `|φ| ≤ a`, `|φ(t + 1) - φ(t)| ≤ q`) on `(ℤ/n)^ι`, with the cutoff `torusCutoff R r x₀`
(`A₁ = R⁻¹`, `A₂ = 2 d / R²`), `s = R`, unit spacing: its divergence vanishes everywhere
(`y - e_{ν₂}` has the coordinate `y_{ν₁}`), its only curl component `D_{ν₁} B_{ν₂}` is
`φ(y_{ν₁} + 1) - φ(y_{ν₁})`, and the bound holds between any two points of the plateau
`|y - x₀| + R - 1 ≤ r`. -/
example {n R r : ℕ} [NeZero n] [DecidableEq ι] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) (φ : ZMod n → ℝ) {a q γ : ℝ} (hφ : ∀ t, |φ t| ≤ a)
    (hφ' : ∀ t, |φ (t + 1) - φ t| ≤ q) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (B : ι → (ι → ZMod n) → ℝ) (hB : ∀ μ y, B μ y = if μ = ν₂ then φ (y ν₁) else 0)
    {x : ι → ZMod n} {l : List (ι → ZMod n)}
    (hl : ∀ v ∈ l, ∃ μ, v = Pi.single μ 1 ∨ v = -Pi.single μ 1)
    (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (x + l.sum) + ((R - 1 : ℕ) : ℝ) ≤ r) :
    ‖B ν₂ (x + l.sum) - B ν₂ x‖ ≤
      (32 / (1 - γ) * (R : ℝ) ^ (1 - γ) * (Fintype.card ι * (q + 2 * (R : ℝ)⁻¹ * a)) +
        6 * (R : ℝ) ^ (2 - γ) * (((R : ℝ) ^ 2)⁻¹ * a + 0 + 2 * Fintype.card ι / (R : ℝ) ^ 2 * a +
          Fintype.card ι * ((R : ℝ)⁻¹ * q))) * (1 * l.length) ^ γ := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hq : 0 ≤ q := (abs_nonneg _).trans (hφ' 0)
  have hdiv : ∀ y, (∑ μ, LatticeResolvent.latticeDerivCLM ℝ (-(Pi.single · 1 : ι → ι → ZMod n)) 1
      μ (B μ)) y = 0 := by
    intro y
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [LatticeResolvent.latticeDerivCLM_apply, hB, hB]
    by_cases hμ : μ = ν₂
    · subst hμ
      simp [Pi.single_eq_of_ne hν]
    · simp [hμ]
  have hcurl : ∀ μ y, ‖(LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 μ
      (B ν₂) - LatticeResolvent.latticeDerivCLM ℝ (Pi.single · 1 : ι → ι → ZMod n) 1 ν₂ (B μ))
        y‖ ≤ q := by
    intro μ y
    rw [Pi.sub_apply, LatticeResolvent.latticeDerivCLM_apply,
      LatticeResolvent.latticeDerivCLM_apply, hB, hB, hB, hB]
    by_cases hμ : μ = ν₁
    · subst hμ
      simp only [ite_true, hν, ite_false, Pi.add_apply, Pi.single_eq_same, sub_self, sub_zero,
        inv_one, one_smul, Real.norm_eq_abs]
      exact hφ' _
    · by_cases hμ2 : μ = ν₂
      · subst hμ2
        simp only [ite_true, Pi.add_apply, Pi.single_eq_of_ne hν, add_zero, sub_self, smul_zero,
          norm_zero]
        exact hq
      · simp only [ite_true, hμ2, ite_false, Pi.add_apply, Pi.single_eq_of_ne (Ne.symm hμ),
          add_zero, sub_self, smul_zero, norm_zero]
        exact hq
  exact LatticeResolvent.norm_apply_add_sum_sub_le_of_curl_le (E := ℝ)
    (Pi.single · 1 : ι → ι → ZMod n) (s := R) (A₁ := (R : ℝ)⁻¹)
    (A₂ := 2 * Fintype.card ι / (R : ℝ) ^ 2) one_pos hR0 hγ0 hγ1 (torusCutoff R r x₀) B ν₂
    Set.univ (fun y _ ↦ ⟨hdiv y, hdiv _⟩)
    (fun y ↦ (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y))
    (fun μ y ↦ abs_latticeDerivCLM_torusCutoff_le hR r x₀ y μ)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y)
    (fun _ _ ↦ ⟨Set.mem_univ _, fun _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩⟩)
    (fun y _ ↦ by simp only [hB, ite_true, Real.norm_eq_abs]; exact hφ _)
    (fun μ y _ ↦ hcurl μ y) hq hl (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hx')

/-! ### Plaquette-only control -/

section Plaquette

variable [LinearOrder ι]

omit [Fintype ι] [DecidableEq κ] in
/-- **The transported difference of a site field is gauge covariant**: for `U^g = gaugeLink g U`
and any site field `φ`, `T^g_w (g φ)(x') - (g φ)(x) = g(x) (T_w φ(x') - φ(x))`, so their norms
agree (`pathHolonomy_gaugeTransform`, `Unitary.norm_map`). -/
theorem norm_pathHolonomy_gaugeLink_apply_sub {n : ℕ}
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (φ : (ι → ZMod n) → 𝔼) (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) x w :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        ((g (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) : 𝔼 →L[ℂ] 𝔼)
          (φ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w))) - (g x : 𝔼 →L[ℂ] 𝔼) (φ x)‖ =
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (φ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) - φ x‖ := by
  rw [gaugeLink, pathHolonomy_gaugeTransform, coe_unitary_mul_apply, coe_unitary_mul_apply,
    coe_unitary_inv_apply_apply, ← map_sub, Unitary.norm_map]

omit [Fintype ι] [DecidableEq κ] in
/-- **The transported difference is gauge covariant**: for `U^g = gaugeLink g U` and the field
`g u`, `T^g_w (g u)(x') - (g u)(x) = g(x) (T_w u(x') - u(x))`, so their norms agree. -/
theorem norm_pathHolonomy_gaugeLink_apply_gaugeField_sub {n : ℕ}
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : (ι → ZMod n) × κ → ℂ) (x : ι → ZMod n) (w : List (ι × Bool)) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) x w :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (gaugeField g v) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField (gaugeField g v) x‖ =
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ := by
  rw [euclideanField_gaugeField, euclideanField_gaugeField]
  exact norm_pathHolonomy_gaugeLink_apply_sub g U (euclideanField v) x w

/-- **The covariant equation is gauge covariant**: with `U^g = gaugeLink g U`, the field `g u`,
the source `g J` (transformed at the initial site of each bond) and `g f`, the equation
`D* D u = D* J + f` at `y` gives the same equation for the transformed data at `y`
(`torusDiffMatrix_gaugeTransform_mulVec`, `conjTranspose_torusDiffMatrix_gaugeTransform_mulVec`). -/
theorem euclideanField_covariantLaplacian_gaugeLink_eq {n : ℕ} [NeZero n]
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
    (y : ι → ZMod n)
    (heq : euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y + f y) :
    euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U))ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U)) *ᵥ
          gaugeField g v) y =
      euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U))ᴴ *ᵥ
          gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) J) y +
        (g y : 𝔼 →L[ℂ] 𝔼) (f y) := by
  have h1 := torusDiffMatrix_gaugeTransform_mulVec g U v
  have h2 := conjTranspose_torusDiffMatrix_gaugeTransform_mulVec g U (torusDiffMatrix U *ᵥ v)
  have h3 := conjTranspose_torusDiffMatrix_gaugeTransform_mulVec g U J
  rw [← Matrix.mulVec_mulVec]
  change euclideanField ((torusDiffMatrix (gaugeLink g U))ᴴ *ᵥ
      (torusDiffMatrix (gaugeLink g U) *ᵥ gaugeField g v)) y =
    euclideanField ((torusDiffMatrix (gaugeLink g U))ᴴ *ᵥ
      gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) J) y + (g y : 𝔼 →L[ℂ] 𝔼) (f y)
  rw [h1, h2, h3, euclideanField_gaugeField, euclideanField_gaugeField, ← map_add]
  congr 1
  rw [Matrix.mulVec_mulVec]
  exact heq

/-- **The covariant difference is gauge covariant at each bond**: for `U^g = gaugeLink g U`,
`(D^g (g u))(y, μ) = g(y) (D u)(y, μ)` (`torusDiffMatrix_gaugeTransform_mulVec`). -/
theorem euclideanField_covariantDiffMatrix_gaugeLink_mulVec {n : ℕ} [NeZero n]
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U) *ᵥ
        gaugeField g v) (y, μ) =
      (g y : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (y, μ)) := by
  have h1 := torusDiffMatrix_gaugeTransform_mulVec g U v
  change euclideanField (torusDiffMatrix (gaugeLink g U) *ᵥ gaugeField g v) (y, μ) = _
  rw [h1, euclideanField_gaugeField]

/-- **The covariant Laplacian is gauge covariant in norm**: for `U^g = gaugeLink g U`,
`‖(D^gᴴ D^g (g u))(y)‖ = ‖(Dᴴ D u)(y)‖` (`torusDiffMatrix_gaugeTransform_mulVec`,
`conjTranspose_torusDiffMatrix_gaugeTransform_mulVec`). -/
theorem norm_euclideanField_covariantLaplacian_gaugeLink {n : ℕ} [NeZero n]
    (g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (v : (ι → ZMod n) × κ → ℂ) (y : ι → ZMod n) :
    ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U))ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U)) *ᵥ
          gaugeField g v) y‖ =
      ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y‖ := by
  have h1 := torusDiffMatrix_gaugeTransform_mulVec g U v
  have h2 := conjTranspose_torusDiffMatrix_gaugeTransform_mulVec g U (torusDiffMatrix U *ᵥ v)
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  change ‖euclideanField ((torusDiffMatrix (gaugeLink g U))ᴴ *ᵥ
      (torusDiffMatrix (gaugeLink g U) *ᵥ gaugeField g v)) y‖ =
    ‖euclideanField ((torusDiffMatrix U)ᴴ *ᵥ (torusDiffMatrix U *ᵥ v)) y‖
  rw [h1, h2, euclideanField_gaugeField, Unitary.norm_map]

/-- **The transported Hölder bound for the covariant Laplace equation from plaquettes alone**: for
an observation radius `R m` there are `ε₀ > 0` and `C`, depending on `d`, `κ` and `R` only, such
that if the plaquettes of the corner box of side `2 (R' + 2) m + 2`, `R' = d (R + 2) + 4`, around
`x₀` are within `ε / m²` of `1` (`ε ≤ ε₀`, `n ≥ 2 (R' + 2) m + 4`), then for every `0 ≤ γ < 1`
and every solution of `D* D u = D* J + f` within `d (R + 2) m` of `x₀` with `‖u‖ ≤ Uv`,
`‖J‖ ≤ H`, `‖f‖ ≤ F` there, and every word `w` of length at most `m` between two sites within `R m`
of `x₀`, `‖T_w u(x') - u(x)‖ ≤ m^{-γ} (A_U Uv + A_J m H + 6 m² F) |w|^γ`, with the constants
`A_U`, `A_J` of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled` at the
link amplitude `a = C ε`, the link divergence parameter `b = C ε²`, `k₁ = 1`, `k₂ = 2 d`. No
regularity of the connection beyond the plaquettes is assumed: the bound is read in the local gauge
`g` of `exists_local_gauge_holder_of_plaquette_le` (amplitude `C ε / m`, link divergence
`C ε² / m²`), and both the equation and the transported difference are gauge covariant
(`euclideanField_covariantLaplacian_gaugeLink_eq`,
`norm_pathHolonomy_gaugeLink_apply_gaugeField_sub`). The constants precede `γ`, `n`, `m`, `x₀`,
the field `U` and the solution. -/
theorem norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette [Nonempty ι]
    (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((Fintype.card ι * (R + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (J : ((ι → ZMod n) × ι) × κ → ℂ) (f : (ι → ZMod n) → 𝔼)
        (Uv H F : ℝ), 0 ≤ H →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m →
        euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y =
        euclideanField ((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *ᵥ J) y +
          f y) →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m + 1 →
        ‖euclideanField v y‖ ≤ Uv) →
      (∀ y ν, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m + 1 →
        ‖euclideanField J (y, ν)‖ ≤ H) →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m → ‖f y‖ ≤ F) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), torusDist x₀ x ≤ R * m →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField v x‖ ≤
          (m : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ε) + 2 * 1) +
              6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ε ^ 2 + (C * ε) ^ 2) +
                2 * Fintype.card ι * 1 * (C * ε)) + C * ε) * Uv +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (C * ε + 1)) * m * H +
            6 * (m : ℝ) ^ 2 * F) * (w.length : ℝ) ^ γ := by
  classical
  obtain ⟨ε₀, hε₀, C, hC, hpkg⟩ :=
    LatticeGauge.exists_local_gauge_holder_of_plaquette_le (𝔼 →L[ℂ] 𝔼) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm hn x₀ U ε hε0 hε hU v J f Uv H F hH heq hu hJ
    hf x w hx hx' hwl ↦ ?_⟩
  obtain ⟨g, hamp, hdivg, -⟩ := hpkg n m hm hn x₀ U ε hε0 hε hU
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hm1]
  have hmpos : 0 < m := hm
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hR' : (((Fintype.card ι * (R + 2) + 4 : ℕ) : ℝ) * m) =
      ((Fintype.card ι * (R + 2) : ℕ) : ℝ) * m + 4 * m := by push_cast; ring
  set K₁ : ℝ := ((Fintype.card ι * (R + 2) : ℕ) : ℝ) * m with hK₁
  have hRK : (R : ℝ) * m ≤ K₁ := by
    rw [hK₁]
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    nlinarith only [hd1, Nat.cast_nonneg (α := ℝ) R]
  set χ : (ι → ZMod n) → ℝ := torusCutoff m (R * m + (m - 1)) x₀ with hχ
  have hsupp : ∀ y, χ y ≠ 0 → torusDist y x₀ ≤ K₁ := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    have hle : R * m + (m - 1) + (m - 1) ≤ (R + 2) * m := by
      have e : (R + 2) * m = R * m + 2 * m := by ring
      rw [e]
      generalize R * m = P
      omega
    have hle' : ((R * m + (m - 1) + (m - 1) : ℕ) : ℝ) ≤ (((R + 2) * m : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [torusDist_comm]
    calc torusDist x₀ y ≤ Fintype.card ι * ((R * m + (m - 1) + (m - 1) : ℕ) : ℝ) := h0
      _ ≤ Fintype.card ι * (((R + 2) * m : ℕ) : ℝ) := by gcongr
      _ = K₁ := by rw [hK₁]; push_cast; ring
  set P : Set (ι → ZMod n) := {y | torusDist y x₀ ≤ K₁ + 1} with hP
  have hstep : ∀ (y : ι → ZMod n) (μ : ι), torusDist (y + Pi.single μ 1) y ≤ 1 ∧
      torusDist (y + -Pi.single μ 1) y ≤ 1 := by
    intro y μ
    refine ⟨?_, ?_⟩
    · rw [torusDist_comm]
      exact torusDist_add_single_le y μ
    · have h2 := torusDist_add_single_le (y + -Pi.single μ 1) μ
      rwa [neg_add_cancel_right] at h2
  have hPχ : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ μ, y + Pi.single μ 1 ∈ P ∧ y + -Pi.single μ 1 ∈ P := by
    intro y hy
    have h0 := hsupp y hy
    refine ⟨show torusDist y x₀ ≤ K₁ + 1 by linarith only [h0], fun μ ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle (y + Pi.single μ 1) y x₀
      change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h0, h1, (hstep y μ).1]
    · have h1 := torusDist_triangle (y + -Pi.single μ 1) y x₀
      change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h0, h1, (hstep y μ).2]
  have hx1 : χ x = 1 := by
    refine torusCutoff_eq_one hmpos ?_
    push_cast
    linarith only [hx]
  have hx1' : χ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) = 1 := by
    refine torusCutoff_eq_one hmpos ?_
    push_cast
    linarith only [hx']
  rw [← norm_pathHolonomy_gaugeLink_apply_gaugeField_sub g U v x w]
  refine norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled
    (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) (gaugeField g v)
    (gaugeField (fun b : (ι → ZMod n) × ι ↦ g b.1) J) (fun y ↦ (g y : 𝔼 →L[ℂ] 𝔼) (f y)) χ P
    (k₁ := 1) (k₂ := 2 * Fintype.card ι) (a := C * ε) (b := C * ε ^ 2) hm0 hγ0 hγ1
    (by positivity) hH
    (fun y hy ↦ euclideanField_covariantLaplacian_gaugeLink_eq g U v J f y (heq y (hsupp y hy)))
    (fun y ↦ (abs_of_nonneg (torusCutoff_nonneg _ _ x₀ y)).trans_le
      (torusCutoff_le_one hmpos _ x₀ y))
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hmpos _ x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hmpos _ x₀ y) hPχ
    (fun y hy ↦ by rw [norm_euclideanField_gaugeField]; exact hu y hy)
    (fun y ν hy _ ↦ hamp ⟨y, ν⟩ (show torusDist y x₀ ≤ _ by
      rw [hR']; linarith only [show torusDist y x₀ ≤ K₁ + 1 from hy, hm1]))
    (fun y hy ↦ (hdivg y (by rw [hR']; linarith only [hsupp y hy, hm1])).trans ?_)
    (fun y ν hy _ ↦ by rw [norm_euclideanField_gaugeField]; exact hJ y ν hy)
    (fun y hy ↦ by rw [Unitary.norm_map]; exact hf y (hsupp y hy))
    (fun l hl ↦ hamp l ?_) hwl hx1 hx1'
  · have h0 : 0 ≤ C * ε ^ 2 / (m : ℝ) ^ 2 := by positivity
    calc C * ε ^ 2 / (m : ℝ) ^ 2 ≤ Fintype.card ι * (C * ε ^ 2 / (m : ℝ) ^ 2) :=
          le_mul_of_one_le_left h0 hd1
      _ = Fintype.card ι * (C * ε ^ 2) / (m : ℝ) ^ 2 := by ring
  · have h4 := LatticeGauge.torusDist_le_of_mem_pathLinks hl
    have ht := torusDist_triangle l.site x x₀
    have hxx : torusDist x x₀ ≤ R * m := by rw [torusDist_comm]; exact hx
    rw [hR']
    linarith only [h4, ht, hxx, hwl, hRK, hm1]

/-- **The hypotheses of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette`
hold jointly at the shear fields**: for `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂`, with
consecutive values of `V` within `ε / m²` of each other, the plaquette premise holds
(`norm_plaquetteHolonomy_sub_one_le_of_shear`); for any field `u` with `‖u‖ ≤ Uv`, the source
`J = D u` with `‖J‖ ≤ H` and `f = 0` the equation `D* D u = D* J` holds everywhere, so the bound
holds with `F = 0`. The field is curved wherever `V(t + 1) ≠ V(t)` (the curvature example above);
abelian phases with a nonconstant phase are such `V` (the abelian-phase example above). This is a
joint premise witness: since `J = D u`, the conclusion also follows from covariant telescoping
`|w| sup ‖D u‖ ≤ |w| H`; the rough source, localization and the flat Hölder step are not
exercised. -/
example [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (ν₁ ν₂ : ι), ν₁ ≠ ν₂ → ∀ (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → (∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - V t‖ ≤ ε / m ^ 2) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (Uv H : ℝ), (∀ y, ‖euclideanField v y‖ ≤ Uv) → 0 ≤ H →
      (∀ q, ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) q‖ ≤
        H) →
      ∀ (x : ι → ZMod n) (w : List (ι × Bool)), torusDist x₀ x ≤ R * m →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
            euclideanField v x‖ ≤
          (m : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * (C * ε) + 2 * 1) +
              6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (C * ε ^ 2 + (C * ε) ^ 2) +
                2 * Fintype.card ι * 1 * (C * ε)) + C * ε) * Uv +
            (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (C * ε + 1)) * m * H +
            6 * (m : ℝ) ^ 2 * 0) * (w.length : ℝ) ^ γ := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ :=
    norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm hn x₀ ν₁ ν₂ hν V ε hε0 hε hV U hU v Uv H hu hH
    hJ x w hx hx' hwl ↦ ?_⟩
  exact h γ hγ0 hγ1 n m hm hn x₀ U ε hε0 hε
    (fun p _ ↦ LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_shear hν V hV U hU p) v
    (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (fun _ ↦ 0) Uv H 0 hH
    (fun y _ ↦ by rw [← Matrix.mulVec_mulVec, add_zero]) (fun y _ ↦ hu y)
    (fun y ν _ ↦ hJ (y, ν)) (fun _ _ ↦ norm_zero.le) x w hx hx' hwl

/-- **The transported Hölder bound for the covariant gradient from plaquettes alone**: for an
observation radius `R m` there are `ε₀ > 0` and `C`, depending on `d`, `κ` and `R` only, such that
if the plaquettes of the corner box of side `2 (R' + 2) m + 2`, `R' = d (R + 2) + 4`, around `x₀`
are within `ε / m²` of `1` (`ε ≤ ε₀`, `n ≥ 2 (R' + 2) m + 4`), then for every `0 ≤ γ < 1`, every
field `u` with `‖u‖ ≤ Uv` and `‖D u‖ ≤ V` within `d (R + 2) m + 1` of `x₀` and `‖D* D u‖ ≤ W`
within `d (R + 2) m`, every direction `μ` and every word `w` of length at most `m` between two
sites within `R m` of `x₀`:
`‖T_w (D_μ u)(x') - (D_μ u)(x)‖ ≤ m^{1-γ} |w|^γ (C_γ A + 2 a V / m + (a² + H_γ) Uv / m²)`, with
`a = C ε`, `A = W + 2 d (1 + a) V / m + (1 + 2 d + 2 d a + d C ε² + 3 d a²) Uv / m²`,
`C_γ = 32 / (1 - γ)`, `H_γ = (2 d C_γ + 6 (1 + 2 d)) a + (d C_γ + 6 d) (ε + 12 a²)`. No
regularity of the connection beyond the plaquettes is assumed: the bound is read in the local gauge
`g` of `exists_local_gauge_holder_of_plaquette_le` at the exponent `γ` (amplitude `C ε / m`, link
divergence `C ε² / m²`, Hölder link coefficients with constant `H_γ`), where
`norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_scaled` applies with the cutoff
`torusCutoff m (R m + m) x₀` (`k₁ = 1`, `k₂ = 2 d`); `u`, `D u`, `D* D u` and the transported
difference of `D_μ u` are gauge covariant (`euclideanField_covariantDiffMatrix_gaugeLink_mulVec`,
`norm_euclideanField_covariantLaplacian_gaugeLink`, `norm_pathHolonomy_gaugeLink_apply_sub`). The
constants precede `γ`, `n`, `m`, `x₀`, the field `U` and `u`. -/
theorem norm_covariantDiff_pathHolonomy_sub_le_of_plaquette [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ →
      (∀ p : LatticePlaquette (ι → ZMod n) ι,
        p.InCornerBox (fun ν ↦ x₀ ν - (((Fintype.card ι * (R + 2) + 4 + 2) * m : ℕ) : ZMod n))
          (2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 2) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
          ε / m ^ 2) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (Uv V W : ℝ),
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m + 1 →
        ‖euclideanField v y‖ ≤ Uv) →
      (∀ y ν, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m + 1 →
        ‖euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (y, ν)‖ ≤
          V) →
      (∀ y, torusDist y x₀ ≤ (Fintype.card ι * (R + 2) : ℕ) * m →
        ‖euclideanField (((covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U)ᴴ *
          covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v) y‖ ≤ W) →
      ∀ (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)), torusDist x₀ x ≤ R * m →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
            euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (x, μ)‖ ≤
          (m : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
            (32 / (1 - γ) * (W + 2 * Fintype.card ι * (1 + C * ε) * V / m +
                (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ε) +
                  Fintype.card ι * (C * ε ^ 2) + 3 * Fintype.card ι * (C * ε) ^ 2) * Uv /
                    (m : ℝ) ^ 2) +
              2 * (C * ε) * V / m +
              ((C * ε) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
                  6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
                (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
                  (ε + 12 * (C * ε) ^ 2))) * Uv / (m : ℝ) ^ 2) := by
  classical
  obtain ⟨ε₀, hε₀, C, hC, hpkg⟩ :=
    LatticeGauge.exists_local_gauge_holder_of_plaquette_le (𝔼 →L[ℂ] 𝔼) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm hn x₀ U ε hε0 hε hU v Uv V W hu hDu hW μ x w
    hx hx' hwl ↦ ?_⟩
  obtain ⟨g, hamp, hdivg, hhol⟩ := hpkg n m hm hn x₀ U ε hε0 hε hU
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith only [hm1]
  have hmpos : 0 < m := hm
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hR' : (((Fintype.card ι * (R + 2) + 4 : ℕ) : ℝ) * m) =
      ((Fintype.card ι * (R + 2) : ℕ) : ℝ) * m + 4 * m := by push_cast; ring
  set K₁ : ℝ := ((Fintype.card ι * (R + 2) : ℕ) : ℝ) * m with hK₁
  have hRK : (R : ℝ) * m + 2 * m ≤ K₁ := by
    rw [hK₁]
    push_cast
    have h0 : (0 : ℝ) ≤ ((R : ℝ) + 2) * m := by positivity
    nlinarith only [hd1, h0]
  set χ : (ι → ZMod n) → ℝ := torusCutoff m (R * m + m) x₀ with hχ
  have hsupp : ∀ y, χ y ≠ 0 → torusDist y x₀ ≤ K₁ := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    have hle : R * m + m + (m - 1) ≤ (R + 2) * m := by
      have e : (R + 2) * m = R * m + 2 * m := by ring
      rw [e]
      generalize R * m = P
      omega
    have hle' : ((R * m + m + (m - 1) : ℕ) : ℝ) ≤ (((R + 2) * m : ℕ) : ℝ) := by
      exact_mod_cast hle
    rw [torusDist_comm]
    calc torusDist x₀ y ≤ Fintype.card ι * ((R * m + m + (m - 1) : ℕ) : ℝ) := h0
      _ ≤ Fintype.card ι * (((R + 2) * m : ℕ) : ℝ) := by gcongr
      _ = K₁ := by rw [hK₁]; push_cast; ring
  set P : Set (ι → ZMod n) := {y | torusDist y x₀ ≤ K₁ + 1} with hP
  have hstep : ∀ (y : ι → ZMod n) (ν : ι), torusDist (y + Pi.single ν 1) y ≤ 1 ∧
      torusDist (y + -Pi.single ν 1) y ≤ 1 := by
    intro y ν
    refine ⟨?_, ?_⟩
    · rw [torusDist_comm]
      exact torusDist_add_single_le y ν
    · have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rwa [neg_add_cancel_right] at h2
  have hstepx : ∀ (y : ι → ZMod n) (ν : ι),
      torusDist (y + Pi.single ν 1) x₀ ≤ torusDist y x₀ + 1 := fun y ν ↦ by
    have h1 := torusDist_triangle (y + Pi.single ν 1) y x₀
    linarith only [h1, (hstep y ν).1]
  have hPχ : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := hsupp y hy
    refine ⟨show torusDist y x₀ ≤ K₁ + 1 by linarith only [h0], fun ν ↦ ⟨?_, ?_⟩⟩
    · change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h0, hstepx y ν]
    · have h1 := torusDist_triangle (y + -Pi.single ν 1) y x₀
      change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h0, h1, (hstep y ν).2]
  have hm1' : ((m - 1 : ℕ) : ℝ) = m - 1 := by rw [Nat.cast_sub hm, Nat.cast_one]
  have hplat : ∀ z, torusDist z x₀ ≤ R * m + 1 → χ z = 1 := by
    intro z hz
    refine torusCutoff_eq_one hmpos ?_
    rw [hm1', torusDist_comm]
    push_cast
    linarith only [hz]
  have hxx : torusDist x x₀ ≤ R * m := by rw [torusDist_comm]; exact hx
  have hxx' : torusDist (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) x₀ ≤ R * m := by
    rw [torusDist_comm]; exact hx'
  have hx1 : χ x = 1 := hplat x (by linarith only [hxx])
  have hxμ1 : χ (x + Pi.single μ 1) = 1 := hplat _ (by linarith only [hxx, hstepx x μ])
  have hx'1 : χ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) = 1 :=
    hplat _ (by linarith only [hxx'])
  have hx'μ1 : χ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w + Pi.single μ 1) = 1 :=
    hplat _ (by linarith only [hxx', hstepx (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) μ])
  have hend := pathEnd_eq_add_sum (e := (Pi.single · 1 : ι → ι → ZMod n)) x w
  have hx'' := hx'
  rw [hend] at hx''
  have hcoef := hhol γ hγ0 hγ1 μ x _ (fun z hz ↦ by
    obtain ⟨⟨ν, c⟩, -, rfl⟩ := List.mem_map.1 hz
    cases c
    · exact ⟨ν, Or.inr rfl⟩
    · exact ⟨ν, Or.inl rfl⟩) hx hx''
  rw [← hend, List.length_map] at hcoef
  have hT : ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
          (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ =
      ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) x w :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U) *ᵥ
          gaugeField g v) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) (gaugeLink g U) *ᵥ
          gaugeField g v) (x, μ)‖ := by
    rw [euclideanField_covariantDiffMatrix_gaugeLink_mulVec,
      euclideanField_covariantDiffMatrix_gaugeLink_mulVec]
    exact (norm_pathHolonomy_gaugeLink_apply_sub g U
      (fun y ↦ euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
        (y, μ)) x w).symm
  rw [hT]
  refine norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_scaled
    (Pi.single · 1 : ι → ι → ZMod n) (gaugeLink g U) (gaugeField g v) χ P
    (k₁ := 1) (k₂ := 2 * Fintype.card ι) (a := C * ε) (b := C * ε ^ 2) hm0 hγ0 hγ1
    (by positivity)
    (fun y ↦ (abs_of_nonneg (torusCutoff_nonneg _ _ x₀ y)).trans_le
      (torusCutoff_le_one hmpos _ x₀ y))
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hmpos _ x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hmpos _ x₀ y) hPχ
    (fun y hy ↦ by rw [norm_euclideanField_gaugeField]; exact hu y hy)
    (fun y ν hy _ ↦ hamp ⟨y, ν⟩ (show torusDist y x₀ ≤ _ by
      rw [hR']; linarith only [show torusDist y x₀ ≤ K₁ + 1 from hy, hm1]))
    (fun y ν hy _ ↦ by
      rw [euclideanField_covariantDiffMatrix_gaugeLink_mulVec, Unitary.norm_map]
      exact hDu y ν hy)
    (fun y hy ↦ (hdivg y (by rw [hR']; linarith only [hsupp y hy, hm1])).trans ?_)
    (fun y hy ↦ by
      rw [norm_euclideanField_covariantLaplacian_gaugeLink]
      exact hW y (hsupp y hy))
    μ (fun l hl ↦ hamp l ?_) hcoef (fun l hl ↦ ?_) hwl hx1 hxμ1 hx'1 hx'μ1
  · have h0 : 0 ≤ C * ε ^ 2 / (m : ℝ) ^ 2 := by positivity
    calc C * ε ^ 2 / (m : ℝ) ^ 2 ≤ Fintype.card ι * (C * ε ^ 2 / (m : ℝ) ^ 2) :=
          le_mul_of_one_le_left h0 hd1
      _ = Fintype.card ι * (C * ε ^ 2) / (m : ℝ) ^ 2 := by ring
  · have h4 := LatticeGauge.torusDist_le_of_mem_pathLinks hl
    have ht := torusDist_triangle l.site x x₀
    rw [hR']
    linarith only [h4, ht, hxx, hwl, hRK, hm1]
  · have h4 := LatticeGauge.torusDist_le_of_mem_pathLinks hl
    have ht := torusDist_triangle l.site x x₀
    have h5 := hstepx l.site μ
    have h6 := hstepx (l.site + Pi.single μ 1) l.dir
    refine ⟨?_, ?_⟩
    · change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h4, ht, hxx, hwl, hRK, h5]
    · change torusDist _ x₀ ≤ K₁ + 1
      linarith only [h4, ht, hxx, hwl, hRK, h5, h6, hm1]

/-- **The hypotheses of `norm_covariantDiff_pathHolonomy_sub_le_of_plaquette` hold jointly at the
shear fields**: for `U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂`, with consecutive values of
`V` within `ε / m²` of each other, the plaquette premise holds
(`norm_plaquetteHolonomy_sub_one_le_of_shear`), and for any field `u` the bounds on `u`, `D u`,
`D* D u` hold with their suprema over the torus. The field is curved wherever `V(t + 1) ≠ V(t)`
(the curvature example above); abelian phases with a nonconstant phase are such `V` (the
abelian-phase example above). This is a joint premise witness: no field `u` is exhibited for which
the conclusion is shown to beat the bound `2 sup ‖D u‖` of the left side. -/
example [Nonempty ι] (R : ℕ) :
    ∃ ε₀ > 0, ∃ C ≥ 0, ∀ γ : ℝ, 0 ≤ γ → γ < 1 → ∀ (n : ℕ) [NeZero n] (m : ℕ), 1 ≤ m →
      2 * ((Fintype.card ι * (R + 2) + 4 + 2) * m) + 4 ≤ n →
      ∀ (x₀ : ι → ZMod n) (ν₁ ν₂ : ι), ν₁ ≠ ν₂ → ∀ (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (ε : ℝ),
      0 ≤ ε → ε ≤ ε₀ → (∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - V t‖ ≤ ε / m ^ 2) →
      ∀ U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼),
      (∀ l, U l = if l.dir = ν₂ then V (l.site ν₁) else 1) →
      ∀ (v : (ι → ZMod n) × κ → ℂ) (μ : ι) (x : ι → ZMod n) (w : List (ι × Bool)),
        torusDist x₀ x ≤ R * m →
        torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) ≤ R * m →
        (w.length : ℝ) ≤ m →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
            𝔼 →L[ℂ] 𝔼)
            (euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
            euclideanField (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)
              (x, μ)‖ ≤
          (m : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
            (32 / (1 - γ) * (‖euclideanField (((covariantDiffMatrix (Pi.single · 1)
                  (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ
                    v)‖ + 2 * Fintype.card ι * (1 + C * ε) * ‖euclideanField
                  (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)‖ / m +
                (1 + 2 * Fintype.card ι + 2 * Fintype.card ι * 1 * (C * ε) +
                  Fintype.card ι * (C * ε ^ 2) + 3 * Fintype.card ι * (C * ε) ^ 2) *
                    ‖euclideanField v‖ / (m : ℝ) ^ 2) +
              2 * (C * ε) * ‖euclideanField
                (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)‖ / m +
              ((C * ε) ^ 2 + ((2 * Fintype.card ι * (32 / (1 - γ)) +
                  6 * (1 + 2 * Fintype.card ι)) * (C * ε) +
                (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι) *
                  (ε + 12 * (C * ε) ^ 2))) * ‖euclideanField v‖ / (m : ℝ) ^ 2) := by
  obtain ⟨ε₀, hε₀, C, hC, h⟩ :=
    norm_covariantDiff_pathHolonomy_sub_le_of_plaquette (κ := κ) (ι := ι) R
  refine ⟨ε₀, hε₀, C, hC, fun γ hγ0 hγ1 n _ m hm hn x₀ ν₁ ν₂ hν V ε hε0 hε hV U hU v μ x w hx hx'
    hwl ↦ ?_⟩
  exact h γ hγ0 hγ1 n m hm hn x₀ U ε hε0 hε
    (fun p _ ↦ LatticeGauge.norm_plaquetteHolonomy_sub_one_le_of_shear hν V hV U hU p) v _ _ _
    (fun y _ ↦ norm_le_pi_norm (euclideanField v) y)
    (fun y ν _ ↦ norm_le_pi_norm (euclideanField
      (covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U *ᵥ v)) (y, ν))
    (fun y _ ↦ norm_le_pi_norm (euclideanField (((covariantDiffMatrix (Pi.single · 1)
      (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix (Pi.single · 1) (fun _ _ ↦ True) U) *ᵥ v)) y)
    μ x w hx hx' hwl

/-- **A localization instance of
`norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled` with an implicit solution,
symbolic in `n` and `R`**: the field `u = R_s D* J` of the implicit-solution instance (flat massive
resolvent, `s = R`, any bond source `J` with `‖J‖ ≤ H`) and any unitary gauge field `U` equal to
`1` on the links with both ends in the ball `P` of radius `d (r + R - 1) + 2` around `x₀` (flat
inside `P`), arbitrary unitaries outside `P`. The hypotheses are read only on `P` and on the support
of the cutoff `torusCutoff R r x₀`, where `D_U* D_U u = D* J - R⁻² u`, and a word of length at most
`R` from a point of the plateau stays in `P` (`LatticeGauge.torusDist_le_of_mem_pathLinks`), so
`T_w = 1` on the observed words: the conclusion is the implicit-solution instance's and does not
depend on `U` (implied by the global flat bound). Exercised: only the locality of the premises; no
instance with the equation false outside `P` is compiled. -/
example [Nonempty ι] {n R r : ℕ} [NeZero n] (hR : 0 < R) (x₀ : ι → ZMod n) {H γ : ℝ}
    (hH : 0 ≤ H) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (J : ((ι → ZMod n) × ι) × κ → ℂ)
    (hJ : ∀ q, ‖euclideanField J q‖ ≤ H) (v : (ι → ZMod n) × κ → ℂ)
    (hv : ∀ y, euclideanField v y =
      Ring.inverse (((R : ℝ) ^ 2)⁻¹ • (1 : ((ι → ZMod n) → 𝔼) →L[ℝ] ((ι → ZMod n) → 𝔼)) +
        LatticeResolvent.latticeLaplacianCLM 𝔼 (Pi.single · 1 : ι → ι → ZMod n) 1)
        (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-(Pi.single · 1 : ι → ι → ZMod n)) 1 ν
          (fun z ↦ euclideanField J (z, ν))) y)
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwl : (w.length : ℝ) ≤ R) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x₀ l.site ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2 →
      torusDist x₀ (l.site + Pi.single l.dir 1) ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2 →
      U l = 1) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼)
        (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ ≤
      (R : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * 0 + 2 * 1) +
          6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (0 + 0 ^ 2) +
            2 * Fintype.card ι * 1 * 0) + 0) * (Fintype.card ι * (6 * R) * H) +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (0 + 1)) * R * H +
        6 * (R : ℝ) ^ 2 * (((R : ℝ) ^ 2)⁻¹ * (Fintype.card ι * (6 * R) * H))) *
          (w.length : ℝ) ^ γ := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  set e : ι → ι → ZMod n := (Pi.single · 1) with he
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hUP : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ P → l.site + e l.dir ∈ P →
      ((U l : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := fun l h1 h2 ↦ by
    rw [hU l h1 h2]
    rfl
  set F : ι → (ι → ZMod n) → 𝔼 := fun ν z ↦ euclideanField J (z, ν) with hFdef
  set φ : (ι → ZMod n) → 𝔼 := euclideanField v with hφ
  set Rs := Ring.inverse (((R : ℝ) ^ 2)⁻¹ • (1 : ((ι → ZMod n) → 𝔼) →L[ℝ] ((ι → ZMod n) → 𝔼)) +
    LatticeResolvent.latticeLaplacianCLM 𝔼 e 1) with hRs
  have hφeq : φ = Rs (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν)) := funext hv
  have hunit := (LatticeResolvent.isUnit_and_norm_ringInverse_massiveLaplacian_le (E := 𝔼) e
    one_ne_zero hR0).1
  have hres : ((R : ℝ) ^ 2)⁻¹ • φ + LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 φ =
      ∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν) := by
    have h1 := congrArg (fun T : ((ι → ZMod n) → 𝔼) →L[ℝ] ((ι → ZMod n) → 𝔼) ↦
      T (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν))) (Ring.mul_inverse_cancel _ hunit)
    simp only [mul_apply_eq_comp, one_apply_eq_self] at h1
    rw [hφeq]
    simpa only [_root_.add_apply, _root_.smul_apply, one_apply_eq_self] using h1
  have hFn : ∀ ν, ‖F ν‖ ≤ H := fun ν ↦
    (pi_norm_le_iff_of_nonneg hH).2 fun z ↦ hJ (z, ν)
  have hUv : ∀ y, ‖φ y‖ ≤ Fintype.card ι * (6 * R) * H := fun y ↦
    (norm_le_pi_norm φ y).trans (by
      rw [hφeq]
      exact LatticeResolvent.norm_ringInverse_massiveLaplacian_sum_latticeDerivCLM_neg_le e
        one_pos hR0 hFn)
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  have hUy : ∀ y, χ y ≠ 0 → ∀ μ, ((U ⟨y, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 ∧
      ((U ⟨y - e μ, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := by
    intro y hy μ
    obtain ⟨hyP, hnb⟩ := hP y hy
    refine ⟨hUP _ hyP (hnb μ).1, hUP _ ?_ ?_⟩
    · simpa [he, sub_eq_add_neg] using (hnb μ).2
    · simpa using hyP
  have hlap : ∀ y, χ y ≠ 0 → euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
      covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v) y =
        LatticeResolvent.latticeLaplacianCLM 𝔼 e 1 φ y := by
    intro y hy
    have hUa : ∀ μ, ((U ⟨y, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := fun μ ↦
      (hUy y hy μ).1
    have hUb : ∀ μ, ((U ⟨y - e μ, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := fun μ ↦
      (hUy y hy μ).2
    rw [euclideanField_conjTranspose_covariantDiffMatrix_mul_self_mulVec,
      LatticeResolvent.latticeLaplacianCLM_apply]
    simp only [hUa, hUb]
    simp only [star_one, one_apply_eq_self, one_pow, inv_one, one_smul, sub_eq_add_neg,
      two_smul, hφ]
  have hcod : ∀ y, χ y ≠ 0 → euclideanField ((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ J) y =
      (∑ ν, LatticeResolvent.latticeDerivCLM 𝔼 (-e) 1 ν (F ν)) y := by
    intro y hy
    have hUb : ∀ μ, ((U ⟨y - e μ, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) = 1 := fun μ ↦
      (hUy y hy μ).2
    rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec, Finset.sum_apply]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [LatticeResolvent.latticeDerivCLM_apply, hUb]
    simp only [star_one, one_apply_eq_self, inv_one, one_smul, hFdef, Pi.neg_apply,
      sub_eq_add_neg]
  have hdiv0 : ∀ y, χ y ≠ 0 → divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y hy
    rw [divergence_apply]
    exact Finset.sum_eq_zero fun μ _ ↦ by rw [(hUy y hy μ).1, (hUy y hy μ).2, sub_self]
  have hU0 : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ P → l.site + e l.dir ∈ P →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ 0 / R := fun l h1 h2 ↦ by
    rw [hUP l h1 h2, sub_self, norm_zero, zero_div]
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  have hrR : (r : ℝ) + 1 ≤ ((r + (R - 1) : ℕ) : ℝ) + 1 := by
    have : r ≤ r + (R - 1) := Nat.le_add_right _ _
    exact_mod_cast Nat.add_le_add_right this 1
  have hball : ∀ z, torusDist x₀ z ≤ (r : ℝ) + 2 → z ∈ P := by
    intro z hz
    change torusDist x₀ z ≤ _
    have h0 : (0 : ℝ) ≤ ((r + (R - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hz, hd1, hrR, h0]
  have hR1 : ((R - 1 : ℕ) : ℝ) = R - 1 := by rw [Nat.cast_sub hR, Nat.cast_one]
  have hpath : ∀ l ∈ pathLinks e x w, l.site ∈ P ∧ l.site + e l.dir ∈ P := by
    intro l hl
    have h4 := LatticeGauge.torusDist_le_of_mem_pathLinks hl
    have ht := torusDist_triangle x₀ x l.site
    have h5 := torusDist_add_single_le l.site l.dir
    have ht2 := torusDist_triangle x₀ l.site (l.site + Pi.single l.dir 1)
    rw [torusDist_comm l.site x] at h4
    have hxr := hx
    rw [hR1] at hxr
    have hx0 : torusDist x₀ l.site ≤ (r : ℝ) + 1 := by linarith only [h4, ht, hxr, hwl]
    exact ⟨hball _ (by linarith only [hx0]), hball _ (by linarith only [hx0, h5, ht2])⟩
  exact norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled e U v J
    (fun y ↦ -((R : ℝ) ^ 2)⁻¹ • φ y) χ P (k₁ := 1) (k₂ := 2 * Fintype.card ι)
    (a := 0) (b := 0) hR0 hγ0 hγ1 le_rfl hH
    (fun y hy ↦ by
      rw [hlap y hy, hcod y hy, ← hres, Pi.add_apply, Pi.smul_apply, neg_smul]
      abel)
    hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hUv y)
    (fun y ν h1 h2 ↦ hU0 ⟨y, ν⟩ h1 h2)
    (fun y hy ↦ by rw [hdiv0 y hy, norm_zero, mul_zero, zero_div])
    (fun y ν _ _ ↦ hJ _)
    (fun y _ ↦ by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (hUv y) (by positivity))
    (fun l hl ↦ hU0 l (hpath l hl).1 (hpath l hl).2) hwl (torusCutoff_eq_one hR hx)
    (torusCutoff_eq_one hR hx')

open scoped ComplexOrder in
/-- **A curved instance of `norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled`
with the implicit covariant resolvent, symbolic in `n` and `R`**: on the links with both ends in
the ball `P` of radius `d (r + R - 1) + 2` around `x₀` the gauge field is the shear field
`U(y, ν₂) = V(y_{ν₁})`, `U(y, μ) = 1` for `μ ≠ ν₂` (`ν₁ ≠ ν₂`, `‖V(t) - 1‖ ≤ b / R`); outside `P`
it is arbitrary. It is curved at `x₀`: `V(x₀_{ν₁} + 1) ≠ V(x₀_{ν₁})`, so the square holonomy at
`x₀` in the plane `(ν₁, ν₂)` is not `1` (the second conjunct). The field is the covariant massive
resolvent `u = (R⁻² + D_Uᴴ D_U)⁻¹ D_Uᴴ J` of an arbitrary bond source `J` with `‖J‖ ≤ H` (the matrix
is positive definite, hence invertible), so `D_Uᴴ D_U u = D_Uᴴ J - R⁻² u` exactly; the hypotheses
hold with `Uv = sup ‖u‖`, `f = -R⁻² u`, `F = R⁻² Uv`, the divergence of `U` vanishing on the
support of the cutoff `torusCutoff R r x₀`, and no bound on `D_U u` among the premises.
REGIME (a reading; no lower bound on `sup ‖u‖` is compiled): the left side is at most
`2 sup ‖u‖ ≤ 2 Uv`, and at `|w| = 1` the conclusion is below `2 Uv` only when
`R^γ > ((A_U + 6) Uv + A_J R H) / (2 Uv)`, `A_U ≥ 64 d / (1 - γ)` the coefficient of `Uv` and
`A_J` that of `R H`; this needs `R^γ > 32 d / (1 - γ)` and `Uv > A_J R^{1 - γ} H / 2`. The instance
is not claimed to reach that regime. -/
example {n R r : ℕ} [NeZero n] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) {b H γ : ℝ} (hb : 0 ≤ b) (hH : 0 ≤ H) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (hV : ∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R)
    (hV₀ : V (x₀ ν₁ + 1) ≠ V (x₀ ν₁))
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x₀ l.site ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2 →
      torusDist x₀ (l.site + Pi.single l.dir 1) ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2 →
      U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (J : ((ι → ZMod n) × ι) × κ → ℂ) (hJ : ∀ q, ‖euclideanField J q‖ ≤ H)
    (v : (ι → ZMod n) × κ → ℂ)
    (hv : v = ((((((R : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) • (1 : Matrix ((ι → ZMod n) × κ)
        ((ι → ZMod n) × κ) ℂ) +
      (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U)ᴴ *
        covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U)⁻¹ *ᵥ
      ((covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U)ᴴ *ᵥ J)))
    {x : ι → ZMod n} {w : List (ι × Bool)} (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwl : (w.length : ℝ) ≤ R) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField v (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w)) -
        euclideanField v x‖ ≤
      (R : ℝ) ^ (-γ) * ((Fintype.card ι * (32 / (1 - γ)) * (2 * b + 2 * 1) +
          6 * (1 + 2 * Fintype.card ι + Fintype.card ι * (0 + b ^ 2) +
            2 * Fintype.card ι * 1 * b) + b) * ‖euclideanField v‖ +
        (Fintype.card ι * (32 / (1 - γ)) + 6 * Fintype.card ι * (b + 1)) * R * H +
        6 * (R : ℝ) ^ 2 * (((R : ℝ) ^ 2)⁻¹ * ‖euclideanField v‖)) * (w.length : ℝ) ^ γ ∧
      squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ ν₁ ν₂ ≠ 1 := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨ν₁⟩)
  set e : ι → ι → ZMod n := (Pi.single · 1) with he
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hrR : (r : ℝ) + 1 ≤ ((r + (R - 1) : ℕ) : ℝ) + 1 := by
    have : r ≤ r + (R - 1) := Nat.le_add_right _ _
    exact_mod_cast Nat.add_le_add_right this 1
  have hball : ∀ z, torusDist x₀ z ≤ (r : ℝ) + 2 → z ∈ P := by
    intro z hz
    change torusDist x₀ z ≤ _
    have h0 : (0 : ℝ) ≤ ((r + (R - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hz, hd1, hrR, h0]
  have hUP : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ P → l.site + e l.dir ∈ P →
      U l = if l.dir = ν₂ then V (l.site ν₁) else 1 := fun l h1 h2 ↦ hU l h1 h2
  have hcurv : squareHolonomy e U x₀ ν₁ ν₂ ≠ 1 := by
    have h1 := torusDist_add_single_le x₀ ν₁
    have h2 := torusDist_add_single_le x₀ ν₂
    have h3 := torusDist_add_single_le (x₀ + Pi.single ν₁ 1) ν₂
    have h4 := torusDist_triangle x₀ (x₀ + Pi.single ν₁ 1) (x₀ + Pi.single ν₁ 1 + Pi.single ν₂ 1)
    have h5 := torusDist_add_single_le (x₀ + Pi.single ν₂ 1) ν₁
    have h6 := torusDist_triangle x₀ (x₀ + Pi.single ν₂ 1) (x₀ + Pi.single ν₂ 1 + Pi.single ν₁ 1)
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hx0 : x₀ ∈ P := hball _ (by rw [torusDist_self]; linarith)
    have hx1 : x₀ + e ν₁ ∈ P := hball _ (by linarith)
    have hx2 : x₀ + e ν₂ ∈ P := hball _ (by linarith)
    have hx12 : x₀ + e ν₁ + e ν₂ ∈ P := hball _ (by linarith)
    have hx21 : x₀ + e ν₂ + e ν₁ ∈ P := hball _ (by linarith)
    have hsq : squareHolonomy e U x₀ ν₁ ν₂ = V (x₀ ν₁ + 1) * (V (x₀ ν₁))⁻¹ := by
      rw [squareHolonomy, hUP ⟨x₀, ν₁⟩ hx0 hx1, hUP ⟨x₀ + e ν₁, ν₂⟩ hx1 hx12,
        hUP ⟨x₀ + e ν₂, ν₁⟩ hx2 hx21, hUP ⟨x₀, ν₂⟩ hx0 hx2]
      simp [he, hν]
    rw [hsq, Ne, mul_inv_eq_one]
    exact hV₀
  refine ⟨?_, hcurv⟩
  set D := covariantDiffMatrix e (fun _ _ ↦ True) U with hD
  set c : ℝ := ((R : ℝ) ^ 2)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  set M : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ := ((c : ℂ) • 1 + Dᴴ * D) with hM
  have hpos : M.PosDef :=
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.2 hc0)).add_posSemidef
      (Matrix.posSemidef_conjTranspose_mul_self D)
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).1 hpos.isUnit
  have hres : M *ᵥ v = Dᴴ *ᵥ J := by
    rw [hv, mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have heqv : (Dᴴ * D) *ᵥ v = Dᴴ *ᵥ J - (c : ℂ) • v := by
    rw [← hres, hM, add_mulVec, smul_mulVec, one_mulVec]
    abel
  set φ : (ι → ZMod n) → 𝔼 := euclideanField v with hφ
  have hUv : ∀ y, ‖φ y‖ ≤ ‖φ‖ := fun y ↦ norm_le_pi_norm φ y
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  have hUa : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ P → l.site + e l.dir ∈ P →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R := by
    intro l h1 h2
    rw [hUP l h1 h2]
    split_ifs
    · exact hV _
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hb hR0.le
  have hdiv0 : ∀ y, χ y ≠ 0 → divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y hy
    obtain ⟨hyP, hnb⟩ := hP y hy
    rw [divergence_apply]
    refine sum_eq_zero fun μ _ ↦ sub_eq_zero.2 ?_
    have hm : y - e μ ∈ P := by simpa [he, sub_eq_add_neg] using (hnb μ).2
    have hm' : y - e μ + e μ ∈ P := by simpa using hyP
    have hUμ : U ⟨y - e μ, μ⟩ = U ⟨y, μ⟩ := by
      rw [hUP ⟨y - e μ, μ⟩ hm hm', hUP ⟨y, μ⟩ hyP (hnb μ).1]
      by_cases hμ : μ = ν₂
      · simp [hμ, he, Pi.single_eq_of_ne hν]
      · simp [hμ]
    exact congrArg (fun T : unitary (𝔼 →L[ℂ] 𝔼) ↦ (T : 𝔼 →L[ℂ] 𝔼)) hUμ
  have hR1 : ((R - 1 : ℕ) : ℝ) = R - 1 := by rw [Nat.cast_sub hR, Nat.cast_one]
  have hpath : ∀ l ∈ pathLinks e x w, l.site ∈ P ∧ l.site + e l.dir ∈ P := by
    intro l hl
    have h4 := LatticeGauge.torusDist_le_of_mem_pathLinks hl
    have ht := torusDist_triangle x₀ x l.site
    have h5 := torusDist_add_single_le l.site l.dir
    have ht2 := torusDist_triangle x₀ l.site (l.site + Pi.single l.dir 1)
    rw [torusDist_comm l.site x] at h4
    have hxr := hx
    rw [hR1] at hxr
    have hx0 : torusDist x₀ l.site ≤ (r : ℝ) + 1 := by linarith only [h4, ht, hxr, hwl]
    exact ⟨hball _ (by linarith only [hx0]), hball _ (by linarith only [hx0, h5, ht2])⟩
  exact norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled e U v J
    (fun y ↦ -c • φ y) χ P (k₁ := 1) (k₂ := 2 * Fintype.card ι)
    (a := b) (b := 0) hR0 hγ0 hγ1 hb hH
    (fun y _ ↦ by
      rw [heqv]
      ext i
      simp [euclideanField, hφ, hD, Complex.real_smul, sub_eq_add_neg])
    hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP (fun y _ ↦ hUv y)
    (fun y ν h1 h2 ↦ hUa ⟨y, ν⟩ h1 h2)
    (fun y hy ↦ by rw [hdiv0 y hy, norm_zero, mul_zero, zero_div])
    (fun y ν _ _ ↦ hJ _)
    (fun y _ ↦ by
      rw [norm_smul, norm_neg, Real.norm_of_nonneg hc0.le]
      exact mul_le_mul_of_nonneg_left (hUv y) hc0.le)
    (fun l hl ↦ hUa l (hpath l hl).1 (hpath l hl).2) hwl (torusCutoff_eq_one hR hx)
    (torusCutoff_eq_one hR hx')

/-- **A curved instance of `norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds`, symbolic in
`n` and `R`**: the gauge field of the curved value instance (the shear field `U(y, ν₂) = V(y_{ν₁})`
on the ball `P`, arbitrary outside `P`, square holonomy `≠ 1` at `x₀` as the second conjunct), with
the coefficient change `‖V(t + 1) - V(t)‖ ≤ b / R²`. The premises of this form are sup bounds of
`u`, `D_U u` and `D_Uᴴ D_U u` (`Uv`, `V`, `W` are those suprema), so the instance holds for EVERY
field `u`, in particular for the covariant massive resolvent of the curved value instance.
REGIME (a reading; no lower bound on `V = sup ‖D_U u‖` is compiled): the left side is at most
`2 V`, and the conclusion is below `2 V` only when, at `|w| = 1`, `R^γ > 32 d / (1 - γ)` and
`32 / (1 - γ) R^{1 - γ} W < 2 V`, i.e. `R W` small against `V` (smooth sources); for the resolvent
of a rough `J`, `W` carries `sup ‖D_Uᴴ J‖`, and the value form is the rough-source endpoint. The
instance is not claimed to reach that regime. -/
example {n R r : ℕ} [NeZero n] (hR : 0 < R) (x₀ : ι → ZMod n) {ν₁ ν₂ : ι}
    (hν : ν₁ ≠ ν₂) {b γ : ℝ} (hb : 0 ≤ b) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (V : ZMod n → unitary (𝔼 →L[ℂ] 𝔼)) (hV : ∀ t, ‖(V t : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R)
    (hV₀ : V (x₀ ν₁ + 1) ≠ V (x₀ ν₁))
    (hVL : ∀ t, ‖(V (t + 1) : 𝔼 →L[ℂ] 𝔼) - (V t : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι,
      torusDist x₀ l.site ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2 →
      torusDist x₀ (l.site + Pi.single l.dir 1) ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2 →
      U l = if l.dir = ν₂ then V (l.site ν₁) else 1)
    (v : (ι → ZMod n) × κ → ℂ)
    (μ : ι) {x : ι → ZMod n} {w : List (ι × Bool)}
    (hx : torusDist x₀ x + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hxμ : torusDist x₀ (x + Pi.single μ 1) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx' : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w) + ((R - 1 : ℕ) : ℝ) ≤ r)
    (hx'μ : torusDist x₀ (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w + Pi.single μ 1) +
      ((R - 1 : ℕ) : ℝ) ≤ r)
    (hwr : ∀ l ∈ pathLinks (Pi.single · 1 : ι → ι → ZMod n) x w, torusDist x₀ l.site ≤ r) :
    ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x w : unitary (𝔼 →L[ℂ] 𝔼)) :
        𝔼 →L[ℂ] 𝔼) (euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
          (fun _ _ ↦ True) U *ᵥ v) (pathEnd (Pi.single · 1 : ι → ι → ZMod n) x w, μ)) -
        euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
          (fun _ _ ↦ True) U *ᵥ v) (x, μ)‖ ≤
      32 / (1 - γ) * (R : ℝ) ^ (1 - γ) * (w.length : ℝ) ^ γ *
          ((1 + 2 * Fintype.card ι) * ‖euclideanField v‖ / (R : ℝ) ^ 2 +
            2 * Fintype.card ι * 1 * (‖euclideanField (covariantDiffMatrix
              (Pi.single · 1 : ι → ι → ZMod n) (fun _ _ ↦ True) U *ᵥ v)‖ +
                b / R * ‖euclideanField v‖) / R +
            (‖euclideanField (((covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
              (fun _ _ ↦ True) U)ᴴ * covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
                (fun _ _ ↦ True) U) *ᵥ v)‖ +
              (0 * ‖euclideanField v‖ + 2 * Fintype.card ι * (b / R) *
                ‖euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
                  (fun _ _ ↦ True) U *ᵥ v)‖ +
                3 * Fintype.card ι * (b / R) ^ 2 * ‖euclideanField v‖))) +
        w.length * (b / R * ‖euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
            (fun _ _ ↦ True) U *ᵥ v)‖ + b / R ^ 2 * ‖euclideanField v‖ +
          b / R * (‖euclideanField (covariantDiffMatrix (Pi.single · 1 : ι → ι → ZMod n)
            (fun _ _ ↦ True) U *ᵥ v)‖ + b / R * ‖euclideanField v‖)) ∧
      squareHolonomy (Pi.single · 1 : ι → ι → ZMod n) U x₀ ν₁ ν₂ ≠ 1 := by
  classical
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨ν₁⟩)
  set e : ι → ι → ZMod n := (Pi.single · 1) with he
  set P : Set (ι → ZMod n) :=
    {y | torusDist x₀ y ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) + 2} with hPdef
  have hrR : (r : ℝ) + 1 ≤ ((r + (R - 1) : ℕ) : ℝ) + 1 := by
    have : r ≤ r + (R - 1) := Nat.le_add_right _ _
    exact_mod_cast Nat.add_le_add_right this 1
  have hball : ∀ z, torusDist x₀ z ≤ (r : ℝ) + 2 → z ∈ P := by
    intro z hz
    change torusDist x₀ z ≤ _
    have h0 : (0 : ℝ) ≤ ((r + (R - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith only [hz, hd1, hrR, h0]
  have hUP : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ P → l.site + e l.dir ∈ P →
      U l = if l.dir = ν₂ then V (l.site ν₁) else 1 := fun l h1 h2 ↦ hU l h1 h2
  have hcurv : squareHolonomy e U x₀ ν₁ ν₂ ≠ 1 := by
    have h1 := torusDist_add_single_le x₀ ν₁
    have h2 := torusDist_add_single_le x₀ ν₂
    have h3 := torusDist_add_single_le (x₀ + Pi.single ν₁ 1) ν₂
    have h4 := torusDist_triangle x₀ (x₀ + Pi.single ν₁ 1) (x₀ + Pi.single ν₁ 1 + Pi.single ν₂ 1)
    have h5 := torusDist_add_single_le (x₀ + Pi.single ν₂ 1) ν₁
    have h6 := torusDist_triangle x₀ (x₀ + Pi.single ν₂ 1) (x₀ + Pi.single ν₂ 1 + Pi.single ν₁ 1)
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have hx0 : x₀ ∈ P := hball _ (by rw [torusDist_self]; linarith)
    have hx1 : x₀ + e ν₁ ∈ P := hball _ (by linarith)
    have hx2 : x₀ + e ν₂ ∈ P := hball _ (by linarith)
    have hx12 : x₀ + e ν₁ + e ν₂ ∈ P := hball _ (by linarith)
    have hx21 : x₀ + e ν₂ + e ν₁ ∈ P := hball _ (by linarith)
    have hsq : squareHolonomy e U x₀ ν₁ ν₂ = V (x₀ ν₁ + 1) * (V (x₀ ν₁))⁻¹ := by
      rw [squareHolonomy, hUP ⟨x₀, ν₁⟩ hx0 hx1, hUP ⟨x₀ + e ν₁, ν₂⟩ hx1 hx12,
        hUP ⟨x₀ + e ν₂, ν₁⟩ hx2 hx21, hUP ⟨x₀, ν₂⟩ hx0 hx2]
      simp [he, hν]
    rw [hsq, Ne, mul_inv_eq_one]
    exact hV₀
  refine ⟨?_, hcurv⟩
  set χ : (ι → ZMod n) → ℝ := torusCutoff R r x₀ with hχdef
  have hχ1 : ∀ y, |χ y| ≤ 1 := fun y ↦
    (abs_of_nonneg (torusCutoff_nonneg R r x₀ y)).trans_le (torusCutoff_le_one hR r x₀ y)
  have hP : ∀ y, χ y ≠ 0 → y ∈ P ∧ ∀ ν, y + Pi.single ν 1 ∈ P ∧ y + -Pi.single ν 1 ∈ P := by
    intro y hy
    have h0 := torusDist_le_of_torusCutoff_ne_zero hy
    refine ⟨show torusDist x₀ y ≤ _ by linarith, fun ν ↦ ⟨?_, ?_⟩⟩
    · have h1 := torusDist_triangle x₀ y (y + Pi.single ν 1)
      have h2 := torusDist_add_single_le y ν
      change torusDist x₀ _ ≤ _
      linarith
    · have h1 := torusDist_triangle x₀ y (y + -Pi.single ν 1)
      have h2 := torusDist_add_single_le (y + -Pi.single ν 1) ν
      rw [neg_add_cancel_right, torusDist_comm] at h2
      change torusDist x₀ _ ≤ _
      linarith
  have hUa : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ P → l.site + e l.dir ∈ P →
      ‖(U l : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ b / R := by
    intro l h1 h2
    rw [hUP l h1 h2]
    split_ifs
    · exact hV _
    · rw [OneMemClass.coe_one, sub_self, norm_zero]
      exact div_nonneg hb hR0.le
  have hdiv0 : ∀ y, χ y ≠ 0 → divergence e (fun l ↦ (U l : 𝔼 →L[ℂ] 𝔼)) y = 0 := by
    intro y hy
    obtain ⟨hyP, hnb⟩ := hP y hy
    rw [divergence_apply]
    refine sum_eq_zero fun μ _ ↦ sub_eq_zero.2 ?_
    have hm : y - e μ ∈ P := by simpa [he, sub_eq_add_neg] using (hnb μ).2
    have hm' : y - e μ + e μ ∈ P := by simpa using hyP
    have hUμ : U ⟨y - e μ, μ⟩ = U ⟨y, μ⟩ := by
      rw [hUP ⟨y - e μ, μ⟩ hm hm', hUP ⟨y, μ⟩ hyP (hnb μ).1]
      by_cases hμ : μ = ν₂
      · simp [hμ, he, Pi.single_eq_of_ne hν]
      · simp [hμ]
    exact congrArg (fun T : unitary (𝔼 →L[ℂ] 𝔼) ↦ (T : 𝔼 →L[ℂ] 𝔼)) hUμ
  have hrr : (r : ℝ) ≤ Fintype.card ι * ((r + (R - 1) : ℕ) : ℝ) :=
    (Nat.cast_le.2 (Nat.le_add_right r (R - 1))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hd1)
  have hlink : ∀ l ∈ pathLinks e x w, l.site ∈ P ∧ l.site + e l.dir ∈ P ∧
      l.site + e μ ∈ P ∧ l.site + e μ + e l.dir ∈ P ∧ l.site + e l.dir + e μ ∈ P := by
    intro l hl
    have h0 := hwr l hl
    have h1 := torusDist_triangle x₀ l.site (l.site + Pi.single μ 1)
    have h2 := torusDist_add_single_le l.site μ
    have h3 := torusDist_triangle x₀ (l.site + Pi.single μ 1)
      (l.site + Pi.single μ 1 + Pi.single l.dir 1)
    have h4 := torusDist_add_single_le (l.site + Pi.single μ 1) l.dir
    have h5 := torusDist_triangle x₀ l.site (l.site + Pi.single l.dir 1)
    have h6 := torusDist_add_single_le l.site l.dir
    have h7 : l.site + e l.dir + e μ = l.site + e μ + e l.dir := add_right_comm _ _ _
    refine ⟨hball _ (by linarith), hball _ (by linarith), hball _ (by linarith),
      hball _ (by linarith), ?_⟩
    rw [h7]
    exact hball _ (by linarith)
  have hcoef : ∀ l ∈ pathLinks e x w, ‖(U ⟨l.site + e l.dir, μ⟩ : 𝔼 →L[ℂ] 𝔼) -
      (U ⟨l.site, μ⟩ : 𝔼 →L[ℂ] 𝔼)‖ ≤ b / R ^ 2 := by
    intro l hl
    obtain ⟨h1, h2, h3, -, h5⟩ := hlink l hl
    rw [hUP ⟨l.site + e l.dir, μ⟩ h2 h5, hUP ⟨l.site, μ⟩ h1 h3]
    dsimp only
    split_ifs
    · rw [Pi.add_apply]
      by_cases hd : l.dir = ν₁
      · simp only [he, hd, Pi.single_eq_same]
        exact hVL _
      · simp only [he, Pi.single_eq_of_ne (Ne.symm hd), add_zero, sub_self, norm_zero]
        exact div_nonneg hb (by positivity)
    · rw [sub_self, norm_zero]
      exact div_nonneg hb (by positivity)
  exact norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds
    e U v χ P (s := R) (A₁ := 1) (A₂ := 2 * Fintype.card ι)
    (α := b / R) (β := 0) (b := b / R ^ 2) (Uv := ‖euclideanField v‖) hR0 hγ0 hγ1
    (div_nonneg hb hR0.le) hχ1
    (fun ν y ↦ (abs_latticeDerivCLM_torusCutoff_le hR r x₀ y ν).trans_eq (one_div _).symm)
    (fun y ↦ abs_latticeLaplacianCLM_torusCutoff_le hR r x₀ y) hP
    (fun y _ ↦ norm_le_pi_norm (euclideanField v) y)
    (fun y ν h1 h2 ↦ hUa ⟨y, ν⟩ h1 h2)
    (fun y ν _ _ ↦ norm_le_pi_norm (euclideanField (covariantDiffMatrix e (fun _ _ ↦ True) U *ᵥ v))
      (y, ν))
    (fun y hy ↦ by rw [hdiv0 y hy, norm_zero])
    (fun y _ ↦ norm_le_pi_norm (euclideanField (((covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *
      covariantDiffMatrix e (fun _ _ ↦ True) U) *ᵥ v)) y) μ
    (fun l hl ↦ hUa l (hlink l hl).1 (hlink l hl).2.1) hcoef
    (fun l hl ↦ ⟨(hlink l hl).2.2.1, (hlink l hl).2.2.2.1⟩)
    (torusCutoff_eq_one hR hx) (torusCutoff_eq_one hR hxμ) (torusCutoff_eq_one hR hx')
    (torusCutoff_eq_one hR hx'μ)

end Plaquette

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.latticeLaplacian_euclideanField_eq_codiff_add_of_covariantLaplacian_eq

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_eq_codiff_scaled

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds

/-- info:
'LatticeGauge.Multiscale.expUnitary_ofReal_smul_one_ne'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.expUnitary_ofReal_smul_one_ne

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_gaugeLink_apply_gaugeField_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_gaugeLink_apply_gaugeField_sub

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantLaplacian_gaugeLink_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantLaplacian_gaugeLink_eq

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_apply_sub_le_of_covariantLaplacian_of_plaquette

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_of_link_change

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_scaled'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_local_bounds_scaled

/-- info:
'LatticeGauge.Multiscale.norm_pathHolonomy_gaugeLink_apply_sub'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_pathHolonomy_gaugeLink_apply_sub

/-- info:
'LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_gaugeLink_mulVec'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.euclideanField_covariantDiffMatrix_gaugeLink_mulVec

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_gaugeLink'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_covariantLaplacian_gaugeLink

/-- info:
'LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_plaquette'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_covariantDiff_pathHolonomy_sub_le_of_plaquette
