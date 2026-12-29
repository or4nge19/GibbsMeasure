/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRestrictedCurlFormPairing
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerCubicGradientDomain
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerQuarticGradient
public import GibbsMeasure.Model.LatticeGauge.HolomorphicActionSplit
public import GibbsMeasure.Model.LatticeGauge.HolomorphicRemainderHessian
public import GibbsMeasure.Mathlib.Analysis.Calculus.FDeriv.CubicPolarization

/-!
# The derivative of `V` of CMP 102b through the split: the three pieces of (98)

T. Bałaban, CMP 102 (1985) 277, (80), (88)–(96) (D.md:38–40, :89–153) at the flat background,
on the plaquettes of the first domain `Ω₀` (F.md:87–93). Write `Z(B) = B − H D(B)`,
`q_c(Z) = ½ ∑_p c_p τ (curl Z(p)²)` with `c_p = 1_{p ⊂ Ω₀}`, `𝒜_c` the holomorphic Wilson action on
the same plaquettes, and `R = q_c − 𝒜_c`. Then `V(B) = 𝒜_c(Z(B)) − q_c(B) = V_q(B) − R(Z(B))` with
`V_q(B) = q_c(Z(B)) − q_c(B)` (the second and third terms of (80)) and `−R = V₀` (the fourth term
of (80), (39)–(40) at `U₀ = 1`), so that the derivative of `V` is
`ℓ_V = ℓ_q − R′(Z) ∘ (1 − H D′(A′))`. By the complex split of the action
(`weightedWilsonActionC_one_eq_sub_cubic_sub_quartic`), `R = 𝒞_P + 𝒬_P` (the cubic part and the
remainder of degree `≥ 4` on `P = P_in(Ω₀)`), so `R′(Z)` on one link is P5c plus P5b. At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

## Main statements

* `hasFDerivAt_sub_comp_linearizingChange`: the chain rule `ℓ_V = ℓ_q − R′(Z) ∘ T (1 − H D′)`.
* `fderiv_sum_sub_weightedWilsonActionC_one_eq_deriv_add_deriv`: `R′(Z) v` is the sum of the
  derivatives along the real line of the cubic part and of the remainder (the split).
* `exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le`: `R′(Z)` on one link is
  at most `‖τ‖ C r² ℓ(l)^{-3} ‖u‖` (P5c and P5b), the field `∇V₀` of size `(-3)`.
* `exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv`: the derivative of `V` through the split,
  `ℓ_V δ = ℓ_q δ − R′(Z) (δ − H D′(A′) δ)`, with the per-link bounds of `ℓ_q` and of `R′(Z)`.
* `…_separated`: the two tower statements on the separated two-layer sequence of
  `towerFlatLinearizingMap_spec_hypotheses_separated` (a site outside `Ω₀`, a site of `Ω₀ ∖ Ω₁`, a
  site of `Ω₁`).
-/

@[expose] public section

open Finset Metric NormedSpace

namespace LatticeGauge

section Chain

/-- **The chain rule of the change of variables `A = A′ − H D(A′)`** (CMP 102b (47), (80)): if
`V_q` has the derivative `ℓ_q` at `B`, `D` is differentiable at `B` and `R` at `T (B − H D(B))`,
then `x ↦ V_q(x) − R(T(x − H D(x)))` has at `B` the derivative
`ℓ_q − R′(T(B − H D(B))) ∘ T ∘ (1 − H D′(B))`. -/
theorem hasFDerivAt_sub_comp_linearizingChange {E Y F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup F]
    [NormedSpace ℂ F] (T : E →L[ℂ] F) (H : Y →L[ℂ] E) {D : E → Y} {B : E}
    (hD : DifferentiableAt ℂ D B) {Vq : E → ℂ} {ℓq : E →L[ℂ] ℂ} (hq : HasFDerivAt Vq ℓq B)
    {R : F → ℂ} (hR : DifferentiableAt ℂ R (T (B - H (D B)))) :
    HasFDerivAt (fun x ↦ Vq x - R (T (x - H (D x))))
      (ℓq - fderiv ℂ R (T (B - H (D B))) ∘L (T ∘L (1 - H ∘L fderiv ℂ D B))) B := by
  have hg : HasFDerivAt (fun x ↦ T (x - H (D x))) (T ∘L (1 - H ∘L fderiv ℂ D B)) B :=
    T.hasFDerivAt.comp B ((hasFDerivAt_id B).sub (H.hasFDerivAt.comp B hD.hasFDerivAt))
  exact hq.sub (hR.hasFDerivAt.comp B hg)

end Chain

section Generic

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι] (e : ι → X)

/-- **The difference of the quadratic form and the holomorphic Wilson action is differentiable**:
for every trace functional `τ`, plaquette weight `c` and background `W`,
`Z ↦ ½ ∑_p c_p τ (curl Z(p)²) − 𝒜(Z)` is complex differentiable (the quadratic form is a sum of
bilinear maps of the curl, `𝒜` is analytic, `analyticAt_weightedWilsonActionC`). -/
theorem differentiableAt_sum_sub_weightedWilsonActionC {Γ : Type*} [Group Γ] [MulAction Γ A]
    [IsScalarTower Γ A A] (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ)
    (W : LatticeLink X ι → Γ) (Z : LatticeLink X ι → A) :
    DifferentiableAt ℂ (fun Z : LatticeLink X ι → A ↦
      ∑ p, c p * (τ (curlC e Z p * curlC e Z p) / 2) - weightedWilsonActionC e τ c W Z) Z := by
  set M : A →L[ℂ] A →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ A A ℂ τ) ∘L ContinuousLinearMap.mul ℂ A with hM
  have hMapp (x y : A) : M x y = τ (x * y) := rfl
  set Lp : LatticePlaquette X ι → (LatticeLink X ι → A) →L[ℂ] A := fun p ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticePlaquette X ι ↦ A) p) ∘L
      (curlCLM (A := A) e) with hLp
  have hLapp (p : LatticePlaquette X ι) (x : LatticeLink X ι → A) : Lp p x = curlC e x p := rfl
  have hq (p : LatticePlaquette X ι) : DifferentiableAt ℂ
      (fun Y : LatticeLink X ι → A ↦ c p * (τ (curlC e Y p * curlC e Y p) / 2)) Z := by
    have h1 := (M.hasFDerivAt_of_bilinear ((Lp p).hasFDerivAt (x := Z))
      ((Lp p).hasFDerivAt (x := Z))).const_mul (c p / 2)
    refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)).differentiableAt
    simp only [hMapp, hLapp]
    ring
  exact (DifferentiableAt.fun_sum fun p _ ↦ hq p).fun_sub
    (analyticAt_weightedWilsonActionC e τ c W Z).differentiableAt

/-- **The derivative of the higher-order part of the action through the split** (CMP 102b (39),
(90), (91)–(96) at `U₀ = 1`; at the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed): for a trace `τ`, a plaquette set `P` with the weight `c = 1_P`,
and complex fields `Z`, `v`, the derivative of `R = q_c − 𝒜_c`,
`q_c(Z) = ½ ∑_p c_p τ (curl Z(p)²)`, `𝒜_c = weightedWilsonActionC e τ c 1`, at `Z` in the direction
`v` is the sum of the derivatives at `t = 0` along the real line `t ↦ Z + t v` of the cubic part
`𝒞_P = ∑_{p ∈ P} ½ (τ ((T₄ − T₃)(y_p)) + τ ((T₄ − T₃)(y′_p)))` and of the remainder of degree
`≥ 4`, `𝒬_P = ∑_{p ∈ P} ½ (τ (R₄(y_p)) + τ (R₄(y′_p)))` — the forms bounded by P5c and P5b. -/
theorem fderiv_sum_sub_weightedWilsonActionC_one_eq_deriv_add_deriv (τ : A →L[ℂ] ℂ)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (P : Finset (LatticePlaquette X ι))
    (c : LatticePlaquette X ι → ℂ) (hc1 : ∀ p ∈ P, c p = 1) (hc0 : ∀ p, p ∉ P → c p = 0)
    (Z v : LatticeLink X ι → A) :
    fderiv ℂ (fun Z : LatticeLink X ι → A ↦ ∑ p, c p * (τ (curlC e Z p * curlC e Z p) / 2) -
        weightedWilsonActionC e τ c (1 : LatticeLink X ι → unitary A) Z) Z v =
      deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (τ (List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
              (Z + t • v) p.site (squareWord p)).map (Complex.I • ·)) -
            List.expProdTaylor 3 ((covPathGens e (1 : LatticeLink X ι → unitary A)
              (Z + t • v) p.site (squareWord p)).map (Complex.I • ·))) +
          τ (List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
              (Z + t • v) p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
            List.expProdTaylor 3 ((covPathGens e (1 : LatticeLink X ι → unitary A)
              (Z + t • v) p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) 0 +
      deriv (fun t : ℝ ↦ ∑ p ∈ P, (2 : ℂ)⁻¹ *
          (τ (((((covPathGens e (1 : LatticeLink X ι → unitary A) (Z + t • v) p.site
              (squareWord p)).map (Complex.I • ·)).map exp).prod -
            List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
              (Z + t • v) p.site (squareWord p)).map (Complex.I • ·))) *
            ((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p : unitary A) : A)) +
          τ ((((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p)⁻¹ : unitary A) : A) *
            ((((covPathGens e (1 : LatticeLink X ι → unitary A) (Z + t • v) p.site
              (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
              List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
                (Z + t • v) p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))))) 0 := by
  have hsum : ∀ F : LatticePlaquette X ι → ℂ, ∑ p, c p * F p = ∑ p ∈ P, F p := fun F ↦ by
    rw [← Finset.sum_subset (Finset.subset_univ P) fun p _ hp ↦ by rw [hc0 p hp, zero_mul]]
    exact Finset.sum_congr rfl fun p hp ↦ by rw [hc1 p hp, one_mul]
  have hR : ∀ Y : LatticeLink X ι → A, ∑ p ∈ P, (2 : ℂ)⁻¹ *
      (τ (((((covPathGens e (1 : LatticeLink X ι → unitary A) Y p.site
          (squareWord p)).map (Complex.I • ·)).map exp).prod -
        List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
          Y p.site (squareWord p)).map (Complex.I • ·))) *
        ((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p : unitary A) : A)) +
      τ ((((plaquetteHolonomy e (1 : LatticeLink X ι → unitary A) p)⁻¹ : unitary A) : A) *
        ((((covPathGens e (1 : LatticeLink X ι → unitary A) Y p.site
          (squareWord p)).reverse.map ((-Complex.I) • ·)).map exp).prod -
          List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
            Y p.site (squareWord p)).reverse.map ((-Complex.I) • ·))))) =
      (∑ p, c p * (τ (curlC e Y p * curlC e Y p) / 2) -
        weightedWilsonActionC e τ c (1 : LatticeLink X ι → unitary A) Y) -
      ∑ p ∈ P, (2 : ℂ)⁻¹ *
        (τ (List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
            Y p.site (squareWord p)).map (Complex.I • ·)) -
          List.expProdTaylor 3 ((covPathGens e (1 : LatticeLink X ι → unitary A)
            Y p.site (squareWord p)).map (Complex.I • ·))) +
        τ (List.expProdTaylor 4 ((covPathGens e (1 : LatticeLink X ι → unitary A)
            Y p.site (squareWord p)).reverse.map ((-Complex.I) • ·)) -
          List.expProdTaylor 3 ((covPathGens e (1 : LatticeLink X ι → unitary A)
            Y p.site (squareWord p)).reverse.map ((-Complex.I) • ·)))) := fun Y ↦ by
    rw [weightedWilsonActionC_one_eq_sub_cubic_sub_quartic e τ hτ c Y]
    simp only [hsum]
    ring
  have h𝒞 := (contDiff_sum_halfSum_flatCubicTerm (k := 1) e (1 : LatticeLink X ι → unitary A) τ
    P).differentiable one_ne_zero Z
  have hRd := differentiableAt_sum_sub_weightedWilsonActionC e τ c
    (1 : LatticeLink X ι → unitary A) Z
  have hRl := hasDerivAt_add_real_smul_of_differentiableAt hRd v
  have h𝒞l := hasDerivAt_add_real_smul_of_differentiableAt h𝒞 v
  simp only [hR]
  rw [h𝒞l.deriv, (hRl.fun_sub h𝒞l).deriv]
  ring

end Generic

section Tower

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open Classical in
/-- **CMP 102b: the field `∇V₀(Z)` of size `(-3)`, per link** ((90), (91)–(96), D.md:107–153; at
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): there
are `a > 0`, `C ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every tower
with `2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial
order, every `A′` of the ball (77) (layered norm `< a`, `‖A′‖ ≤ r`, first differences of `A′` at
most `r ℓ⁻²`: hypotheses of the source) and every trace `τ` with `τ (u*) = τ (u)*`, at
`Z = A′ − H D(A′)` (`D` the linearising map of (0.4), `H` the flat `H`) the derivative of
`R = q_c − 𝒜_c` (`c_p = 1_{p ⊂ Ω₀}`; `−R` is the fourth term `V₀` of (80)) in the direction
`u δ_l` is at most `‖τ‖ C r² ℓ(l)^{-3} ‖u‖`, the print's `O(1) ε₃² (L^j η)^{-3}` with `ε₃ ↦ r`,
`L^j η ↦ ℓ(l)`. By the split (`fderiv_sum_sub_weightedWilsonActionC_one_eq_deriv_add_deriv`) it is
P5c on `P_in(Ω₀)` (`exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain`, `C₁ r²`) plus P5b
at `W = 1` (`exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le`, `C₂ ‖A′‖³ ≤ C₂ a₂ r²`);
`C = C₁ + C₂ a₂`. Witness on a domain sequence with a non-vacuous separation and a proper first
domain: `exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le_separated`. -/
theorem exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le [Nonempty ι]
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
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
          ‖fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) Z)
            (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
              (towerFlatLinearizingMap A L K N Ω o A')))
            (Pi.single l u)‖ ≤
            ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a₁, ha₁, C₁, hC₁, ϱ₁, H₁⟩ :=
    exists_norm_deriv_flatCubic_halfSum_towerFlat_le_of_domain (ι := ι) (A := A) hL
  obtain ⟨a₂, ha₂, C₂, hC₂, ϱ₂, H₂⟩ :=
    exists_norm_deriv_quarticRemainder_halfSum_towerFlat_le (ι := ι) (A := A) hL
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, C₁ + C₂ * a₂, by positivity, max ϱ₁ ϱ₂,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad τ hτ hτs l u ↦ ?_⟩
  have hA1 : ‖A'‖ < a₁ := hA'.trans_le (min_le_left _ _)
  have hA2 : ‖A'‖ < a₂ := hA'.trans_le (min_le_right _ _)
  obtain ⟨P, hP⟩ : ∃ P : Finset (LatticePlaquette (ι → ZMod (towerSize L N K)) ι),
      ∀ p, p ∈ P ↔ p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) :=
    ⟨univ.filter fun p ↦ p.corners (Pi.single · 1) ⊆
      (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))), fun p ↦ by simp⟩
  have hGA := fderiv_sum_sub_weightedWilsonActionC_one_eq_deriv_add_deriv
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ hτ P
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (fun p hp ↦ by rw [hP] at hp; simp [hp]) (fun p hp ↦ by rw [hP] at hp; simp [hp])
    (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
      (towerFlatLinearizingMap A L K N Ω o A'))) (Pi.single l u)
  beta_reduce at hGA
  rw [hGA]
  have h1 := H₁ ϱ ((le_max_left _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A' hA1 r hr hgrad _ rfl
    P hP τ hτ hτs l u
  have h2 := H₂ ϱ ((le_max_right _ _).trans hϱ) N K Mc Ω hΩ hN o ho ho' A' hA2 _ rfl 1 τ P l u
  have hs : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
    have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
      l.site
    positivity
  have hA0 := norm_nonneg A'
  have h3 : ‖A'‖ ^ 3 ≤ a₂ * r ^ 2 := by
    have hsq : ‖A'‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hA0 hr 2
    calc ‖A'‖ ^ 3 = ‖A'‖ * ‖A'‖ ^ 2 := by ring
      _ ≤ a₂ * r ^ 2 := mul_le_mul hA2.le hsq (pow_nonneg hA0 2) ha₂.le
  have key : ‖τ‖ * C₂ * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ≤
      ‖τ‖ * C₂ * (a₂ * r ^ 2) * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (norm_nonneg τ) hC₂)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hs) (norm_nonneg u)
  refine (norm_add_le _ _).trans ((add_le_add h1 (h2.trans key)).trans_eq ?_)
  ring

open Classical in
/-- **CMP 102b: the derivative of `V` through the split, with the per-link bounds of its three
pieces** ((80), (84), (88)–(96), D.md:38–40, :67, :89–153; at the flat background (U₀ = 1), the
§F use of CMP 102b; the regular-background form is owed): there are `a > 0`, `C ≥ 0` and `ϱ₀`,
depending on `d`, `L ≥ 2` and `A` only, such that for every tower with `2 (R + 1) ≤ L N`, every
depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order, every `A′` of the ball
(77) (hypotheses of the source) and every trace `τ` with `τ (u*) = τ (u)*`, the functional
`V(B) = 𝒜_c(B − H D(B)) − q_c(B)` (`c_p = 1_{p ⊂ Ω₀}`, `D` the linearising map of (0.4), `H` the
flat `H`; the `V` of `exists_hasFDerivAt_towerFlatAction_sub_trace` at the trace `τ`) has at `A′`
a derivative `ℓ` with `ℓ δ = V_q′(A′) δ − R′(Z) (δ − H D′(A′) δ)`, `Z = A′ − H D(A′)`, where
`V_q(B) = q_c(Z(B)) − q_c(B)` (the second and third terms of (80)) and `R = q_c − 𝒜_c` (`−R = V₀`,
the fourth term): `ℓ_V = ℓ_q − 𝒞′(Z) ∘ (1 − H D′) − 𝒬′(Z) ∘ (1 − H D′)` by the split. The pieces
are bounded per link: `‖V_q′(A′) (u δ_l)‖ ≤ ‖τ‖ C r² ℓ(l)^{-3} ‖u‖` ((88), (89) at `Δ₁^c`,
`exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap`) and
`‖R′(Z) (u δ_l)‖ ≤ ‖τ‖ C r² ℓ(l)^{-3} ‖u‖` at EVERY link (P5c and P5b,
`exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le`); the third piece
`R′(Z) (H D′(A′) (u δ_l))` is that field of size `(-3)` paired with `H D′(A′) (u δ_l)` (P6).
Witness on a domain sequence with a non-vacuous separation and a proper first domain:
`exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv_separated`. -/
theorem exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv [Nonempty ι]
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
          (∀ δ, ℓ δ =
            fderiv ℂ (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (towerFlatLinearizingMap A L K N Ω o B'))) p *
                  curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (towerFlatLinearizingMap A L K N Ω o B'))) p) / 2) -
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                  curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) A' δ -
            fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                  (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                    then (1 : ℂ) else 0) *
                  (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
                weightedWilsonActionC (Pi.single · 1) τ
                  (fun p ↦ if p.corners (Pi.single · 1) ⊆
                    (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) Z)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A')))
              (ScaledSup.toFun δ - ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ)))) ∧
          (∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖fderiv ℂ (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (towerFlatLinearizingMap A L K N Ω o B'))) p *
                  curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω
                    o (towerFlatLinearizingMap A L K N Ω o B'))) p) / 2) -
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                  curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) A'
              (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                  (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                    then (1 : ℂ) else 0) *
                  (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
                weightedWilsonActionC (Pi.single · 1) τ
                  (fun p ↦ if p.corners (Pi.single · 1) ⊆
                    (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) then 1 else 0)
                  (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) Z)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L K N Ω o
                (towerFlatLinearizingMap A L K N Ω o A')))
              (Pi.single l u)‖ ≤
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a₁, ha₁, C₁, hC₁, ϱ₁, H₁⟩ :=
    exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le (ι := ι) (A := A) hL
  obtain ⟨a₂, ha₂, B₂, hB₂, ϱ₂, H₂⟩ :=
    exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap (ι := ι) (A := A) hL
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₃, -, hspec⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨min a₁ (min a₂ a₃), lt_min ha₁ (lt_min ha₂ ha₃), C₁ + B₂, by positivity,
    max ϱ₁ (max ϱ₂ ϱ₃), fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' r hr hgrad τ hτ hτs ↦ ?_⟩
  have hϱ1 : ϱ₁ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ2 : ϱ₂ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hA1 : ‖A'‖ < a₁ := hA'.trans_le (min_le_left _ _)
  have hA2 : ‖A'‖ < a₂ := hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hA3 : A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a₃ :=
    mem_ball_zero_iff.2 (hA'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hD : DifferentiableAt ℂ (towerFlatLinearizingMap A L K N Ω o) A' :=
    ((hspec ϱ hϱ3 N K Mc Ω hΩ hN o ho ho').1 A' hA3).differentiableAt
  obtain ⟨ℓq, hℓq, -, hbq⟩ := H₂ ϱ hϱ2 N K Mc Ω hΩ hN o ho ho' A' hA2 τ hτ
  have hRd := differentiableAt_sum_sub_weightedWilsonActionC
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    ((ScaledSup.equiv (layerCurlScaling A L K N Ω) : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
      (A' - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A')))
  beta_reduce at hRd
  have hG := hasFDerivAt_sub_comp_linearizingChange
    (ScaledSup.equiv (layerCurlScaling A L K N Ω) : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ]
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → A))
    (towerFlatVariationalH A L K N Ω o) hD hℓq hRd
  refine ⟨_, hG.congr_of_eventuallyEq (Filter.Eventually.of_forall fun B ↦ ?_), fun δ ↦ ?_,
    fun l u ↦ ?_, fun l u ↦ ?_⟩
  · simp only [ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply]
    ring
  · rw [hℓq.fderiv]
    rfl
  · have hs : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
      have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
        l.site
      positivity
    have hsq : ‖A'‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hr 2
    rw [hℓq.fderiv]
    refine (hbq l u).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg τ))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
      (le_add_of_nonneg_left hC₁) hsq (sq_nonneg _) (by positivity)) hs) (norm_nonneg u)
  · have hs : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by
      have := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
        l.site
      positivity
    refine (H₁ ϱ hϱ1 N K Mc Ω hΩ hN o ho ho' A' hA1 r hr hgrad τ hτ hτs l u).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg τ))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right hB₂) (sq_nonneg r)) hs) (norm_nonneg u)

open Classical in
/-- **Witness of** `exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, so plaquettes leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site
of `Ω₀ ∖ Ω₁`; a site of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le_separated
    [Nonempty ι]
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
        ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
          ‖fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
              weightedWilsonActionC (Pi.single · 1) τ
                (fun p ↦ if p.corners (Pi.single · 1) ⊆
                  (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
                (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) Z)
            (ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
              (towerFlatLinearizingMap A L 1 N Ω o A')))
            (Pi.single l u)‖ ≤
            ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_norm_fderiv_sum_sub_weightedWilsonActionC_towerFlat_single_le (ι := ι)
      (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

open Classical in
/-- **Witness of** `exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` its conclusion holds on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, so plaquettes leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site
of `Ω₀ ∖ Ω₁`; a site of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv_separated
    [Nonempty ι]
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
          (∀ δ, ℓ δ =
            fderiv ℂ (fun B' : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L 1 N Ω
                    o (towerFlatLinearizingMap A L 1 N Ω o B'))) p *
                  curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L 1 N Ω
                    o (towerFlatLinearizingMap A L 1 N Ω o B'))) p) / 2) -
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                  curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) A' δ -
            fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                  (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                    then (1 : ℂ) else 0) *
                  (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
                weightedWilsonActionC (Pi.single · 1) τ
                  (fun p ↦ if p.corners (Pi.single · 1) ⊆
                    (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) Z)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o A')))
              (ScaledSup.toFun δ - ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A' δ)))) ∧
          (∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
            ‖fderiv ℂ (fun B' : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L 1 N Ω
                    o (towerFlatLinearizingMap A L 1 N Ω o B'))) p *
                  curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L 1 N Ω
                    o (towerFlatLinearizingMap A L 1 N Ω o B'))) p) / 2) -
              ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                  then (1 : ℂ) else 0) *
                (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                  curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) A'
              (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖)) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
            ‖fderiv ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N 1)) ι → A ↦
                ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
                  (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                    then (1 : ℂ) else 0) *
                  (τ (curlC (Pi.single · 1) Z p * curlC (Pi.single · 1) Z p) / 2) -
                weightedWilsonActionC (Pi.single · 1) τ
                  (fun p ↦ if p.corners (Pi.single · 1) ⊆
                    (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1))) then 1 else 0)
                  (1 : LatticeLink (ι → ZMod (towerSize L N 1)) ι → unitary A) Z)
              (ScaledSup.toFun (A' - towerFlatVariationalH A L 1 N Ω o
                (towerFlatLinearizingMap A L 1 N Ω o A')))
              (Pi.single l u)‖ ≤
              ‖τ‖ * (C * r ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_hasFDerivAt_towerFlatAction_sub_eq_sub_fderiv (ι := ι)
      (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
