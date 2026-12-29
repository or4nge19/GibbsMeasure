/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRestrictedCurlForm
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainActionVariation

/-!
# CMP 102b (88)–(89) at the restricted curl form through the chain rule

T. Bałaban, CMP 102 (1985) 277, (80), (87)–(89) (D.md:38–40, :89–105) on the plaquettes of the
first domain `Ω₀` (F.md:87–93): by the complex split of the action
(`weightedWilsonActionC_one_eq_sub_cubic_sub_quartic`) the functional `V` of the flat background is
`V_q(A′) − 𝒞(Z) − 𝒬(Z)`, `Z = A′ − H D(A′)`, with the quadratic part
`V_q(B) = q_c(B − H D(B)) − q_c(B) = −⟨B, Δ₁^c H D(B)⟩ + ½ ⟨H D(B), Δ₁^c H D(B)⟩`,
`q_c(Z) = ½ ∑_p c_p τ (curl Z(p)²)`, `c_p = 1_{p ⊂ Ω₀}` — the second and third terms of (80). Here
`V_q` is differentiated through the chain rule (the derivative of the quadratic form uses only the
trace property of `τ`) and its derivative at `δ_l u` is bounded by `‖τ‖ B ‖A′‖² ℓ(l)^{-3} ‖u‖`
through P4a and P4c at `Δ₁^c`. At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed.

## Main statements

* `exists_hasFDerivAt_sum_curlC_sq_comp_sub_sub`: the first variation of `q_c(T(B − H D(B))) −
  q_c(T B)` on any normed space, for every `D` differentiable at `B`.
* `exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap` (**(88) and (89) at `Δ₁^c`
  through the chain rule**): the derivative of `V_q` at `A′` is
  `δ ↦ −⟨H D(A′), Δ₁^c δ⟩ − ⟨A′, Δ₁^c H D′(A′) δ⟩ + ⟨H D(A′), Δ₁^c H D′(A′) δ⟩` (plaquette form),
  bounded at `δ_l u` by `‖τ‖ B ‖A′‖² ℓ(l)^{-3} ‖u‖`.
-/

@[expose] public section

open Finset Metric

namespace LatticeGauge

section Generic

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [DecidableEq X] [LinearOrder ι]

/-- The curl of a field supported on one link: `curl (u at l)(p) = ε(l, p) • u`. -/
theorem curl_single_eq_smul {M : Type*} [AddCommGroup M] [Module ℂ M] (e : ι → X)
    (l : LatticeLink X ι) (u : M) (p : LatticePlaquette X ι) :
    curl e (Pi.single l u) p = curl e (Pi.single l (1 : ℂ)) p • u := by
  simp only [curl_apply, add_smul, sub_smul, Pi.single_apply, ite_smul, one_smul, zero_smul]

/-- **The pairing with a field supported on one link** is the incidence sum:
`∑_p c_p τ (curl W(p) * curl (u at l)(p)) = τ ((∑_p (c_p ε(l, p)) • curl W(p)) * u)`. -/
theorem sum_mul_map_curl_mul_curl_single_eq [Fintype X] [Fintype ι] (e : ι → X)
    (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ) (W : LatticeLink X ι → A)
    (l : LatticeLink X ι) (u : A) :
    ∑ p : LatticePlaquette X ι, c p * τ (curl e W p * curl e (Pi.single l u) p) =
      τ ((∑ p : LatticePlaquette X ι, (c p * curl e (Pi.single l (1 : ℂ)) p) • curl e W p) *
        u) := by
  simp only [curl_single_eq_smul e l u, mul_smul_comm, map_smul, smul_eq_mul, Finset.sum_mul,
    smul_mul_assoc, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

omit [DecidableEq X] in
/-- **The derivative of the quadratic part of `V` in plaquette form**: for fields `Z, W, d, W′`,
`∑_p c_p τ (curl (Z − W)(p) * curl (d − W′)(p)) − ∑_p c_p τ (curl Z(p) * curl d(p)) =
−∑_p c_p τ (curl W(p) * curl d(p)) − τ (∑_p c_p • (curl Z(p) * curl W′(p))) +
τ (∑_p c_p • (curl W(p) * curl W′(p)))`. -/
theorem sum_mul_map_curl_sub_mul_curl_sub_eq [Fintype X] [Fintype ι] (e : ι → X)
    (τ : A →L[ℂ] ℂ) (c : LatticePlaquette X ι → ℂ) (Z W d W' : LatticeLink X ι → A) :
    ∑ p : LatticePlaquette X ι, c p * τ (curl e (Z - W) p * curl e (d - W') p) -
        ∑ p : LatticePlaquette X ι, c p * τ (curl e Z p * curl e d p) =
      -∑ p : LatticePlaquette X ι, c p * τ (curl e W p * curl e d p) -
        τ (∑ p : LatticePlaquette X ι, c p • (curl e Z p * curl e W' p)) +
        τ (∑ p : LatticePlaquette X ι, c p • (curl e W p * curl e W' p)) := by
  simp only [map_sub (curl (M := A) e), Pi.sub_apply, sub_mul, mul_sub, map_sub τ, map_sum,
    map_smul, smul_eq_mul, Finset.sum_sub_distrib]
  ring

omit [DecidableEq X] in
/-- **The first variation of the quadratic part of `V`** (CMP 102b (80), second and third terms,
through the change of variables `B ↦ T (B − H D(B))`; at the flat background (U₀ = 1), the §F use
of CMP 102b; the regular-background form is owed): for a trace `τ`, weights `c`, continuous linear
`T`, `H` and every `D` differentiable at `B`, the functional
`q_c(T (B − H D(B))) − q_c(T B)`, `q_c(Z) = ∑_p c_p τ (curl Z(p)²) / 2`, has a derivative `ℓ` at `B`
with `ℓ δ = ∑_p c_p τ (curl (T (B − H D(B)))(p) * curl (T (δ − H D′(B) δ))(p)) −
∑_p c_p τ (curl (T B)(p) * curl (T δ)(p))`. -/
theorem exists_hasFDerivAt_sum_curlC_sq_comp_sub_sub [Fintype X] [Fintype ι] {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (e : ι → X) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (c : LatticePlaquette X ι → ℂ) (T : E →L[ℂ] (LatticeLink X ι → A)) (H : Y →L[ℂ] E)
    {D : E → Y} {B : E} (hD : DifferentiableAt ℂ D B) :
    ∃ ℓ : E →L[ℂ] ℂ, HasFDerivAt (fun B ↦
        ∑ p, c p * (τ (curlC e (T (B - H (D B))) p * curlC e (T (B - H (D B))) p) / 2) -
          ∑ p, c p * (τ (curlC e (T B) p * curlC e (T B) p) / 2)) ℓ B ∧
      ∀ δ, ℓ δ = ∑ p, c p * τ (curlC e (T (B - H (D B))) p *
          curlC e (T (δ - H (fderiv ℂ D B δ))) p) -
        ∑ p, c p * τ (curlC e (T B) p * curlC e (T δ) p) := by
  set M : A →L[ℂ] A →L[ℂ] ℂ :=
    (ContinuousLinearMap.compL ℂ A A ℂ τ) ∘L ContinuousLinearMap.mul ℂ A with hM
  have hMapp (x y : A) : M x y = τ (x * y) := rfl
  set Lp : LatticePlaquette X ι → (LatticeLink X ι → A) →L[ℂ] A := fun p ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticePlaquette X ι ↦ A) p) ∘L
      (curlCLM (A := A) e) with hLp
  have hLapp (p : LatticePlaquette X ι) (x : LatticeLink X ι → A) : Lp p x = curlC e x p := rfl
  have hQ (Z : LatticeLink X ι → A) : HasFDerivAt
      (fun Z ↦ ∑ p, c p * (τ (curlC e Z p * curlC e Z p) / 2))
      (∑ p, (c p / 2) • (M.precompR _ (Lp p Z) (Lp p) + M.precompL _ (Lp p) (Lp p Z))) Z := by
    refine HasFDerivAt.fun_sum (u := Finset.univ) fun p (_ : p ∈ Finset.univ) ↦ ?_
    have h1 := (M.hasFDerivAt_of_bilinear ((Lp p).hasFDerivAt (x := Z))
      ((Lp p).hasFDerivAt (x := Z))).const_mul (c p / 2)
    refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [hMapp, hLapp]
    ring
  have hQval (Z w : LatticeLink X ι → A) :
      (∑ p, (c p / 2) • (M.precompR _ (Lp p Z) (Lp p) + M.precompL _ (Lp p) (Lp p Z))) w =
        ∑ p, c p * τ (curlC e Z p * curlC e w p) := by
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.precompR_apply,
      ContinuousLinearMap.precompL_apply, ContinuousLinearMap.compL_apply, hMapp, hLapp,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [hτ (curlC e w p)]
    ring
  have hg : HasFDerivAt (fun B ↦ T (B - H (D B))) (T ∘L (1 - H ∘L fderiv ℂ D B)) B :=
    T.hasFDerivAt.comp B ((hasFDerivAt_id B).sub (H.hasFDerivAt.comp B hD.hasFDerivAt))
  have h1 := (hQ (T (B - H (D B)))).comp B hg
  have h2 := (hQ (T B)).comp B T.hasFDerivAt
  refine ⟨_, h1.sub h2, fun δ ↦ ?_⟩
  simp only [sub_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self]
  rw [hQval, hQval]

end Generic

section Tower

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

open Classical in
/-- **CMP 102b (88) and (89) at the restricted curl form `Δ₁^c` through the chain rule, with the
bound** ((80), (87)–(89), D.md:38–40, :89–105, on the plaquettes of `Ω₀`, F.md:87–93; at the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed): there are
`a > 0`, `B ≥ 0` and `ϱ₀`, depending on `d`, `L ≥ 2` and `A` only, such that for every tower with
`2 (R + 1) ≤ L N`, every depth, every domain sequence with `ϱ ≥ ϱ₀`, every complete axial order,
every `A′` of the layered ball of radius `a` and every trace `τ`, the quadratic part of `V`,
`V_q(B) = q_c(B − H D(B)) − q_c(B)`, `q_c(Z) = ∑_p c_p τ (curl Z(p)²) / 2`, `c_p = 1_{p ⊂ Ω₀}`
(`D` the linearising map of (0.4), `H` the flat `H`), has at `A′` a derivative `ℓ` with
`ℓ δ = −∑_p c_p τ (curl W₀(p) * curl δ(p)) − τ (∑_p c_p • (curl A′(p) * curl W′(p)))
  + τ (∑_p c_p • (curl W₀(p) * curl W′(p)))`, `W₀ = H D(A′)`, `W′ = H D′(A′) δ` — the trace
pairings `−⟨W₀, Δ₁^c δ⟩ − ⟨A′, Δ₁^c W′⟩ + ⟨W₀, Δ₁^c W′⟩` (`sum_smul_curl_mul_curl_eq`), i.e. the
derivatives of the second and third terms of (80) (lines 1–4 of (88) and (89); READING. Printed
(journal p. 291, read on the scan): no sign between the two terms of (89). Used: their
difference, the sign forced by (87).) — and
`‖ℓ (δ_l u)‖ ≤ ‖τ‖ B ‖A′‖² ℓ(l)^{-3} ‖u‖`, the print's `O(1) ε₃² (L^j η)^{-3}` with
`ε₃ ↦ ‖A′‖`, `L^j η ↦ ℓ(l)`. `B = B₆ + B₅ (1 + a₅)`: P4a at `Δ₁^c` with (55)
(`exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le`, `B₆`) and P4c at
`Δ₁^c` (`exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le`, `B₅`;
its `‖A′‖³` for (89) gives `a₅ ‖A′‖²`). Witness on a domain sequence with a non-vacuous
separation: `exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap_separated`. -/
theorem exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) →
        ∀ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < a →
        ∀ τ : A →L[ℂ] ℂ, (∀ x y, τ (x * y) = τ (y * x)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L K N Ω) ↦
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) *
              (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω o
                  (towerFlatLinearizingMap A L K N Ω o B'))) p *
                curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L K N Ω o
                  (towerFlatLinearizingMap A L K N Ω o B'))) p) / 2) -
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) *
              (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ =
            -∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) *
              τ (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (towerFlatLinearizingMap A L K N Ω o A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun δ) p) -
            τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun A') p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ))) p)) +
            τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
                then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (towerFlatLinearizingMap A L K N Ω o A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ))) p))) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (B * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a₅, ha₅, B₅, hB₅, ϱ₅, H₅⟩ :=
    exists_norm_sum_indicator_smul_curl_mul_curl_fderiv_towerFlatLinearizingMap_le (ι := ι)
      (A := A) hL
  obtain ⟨a₆, ha₆, B₆, hB₆, ϱ₆, H₆⟩ :=
    exists_norm_sum_indicator_mul_curl_single_smul_curl_towerFlatVariationalH_le (ι := ι)
      (A := A) hL
  obtain ⟨a₃, ha₃, K₂, -, R₀, -, ϱ₃, -, hspec⟩ := towerFlatLinearizingMap_spec (ι := ι) A L hL
  refine ⟨min a₅ (min a₆ a₃), lt_min ha₅ (lt_min ha₆ ha₃), B₆ + B₅ * (1 + a₅), by positivity,
    max ϱ₅ (max ϱ₆ ϱ₃), fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' A' hA' τ hτ ↦ ?_⟩
  have hϱ5 : ϱ₅ ≤ ϱ := (le_max_left _ _).trans hϱ
  have hϱ6 : ϱ₆ ≤ ϱ := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ
  have hϱ3 : ϱ₃ ≤ ϱ := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ
  have hA5 : ‖A'‖ < a₅ := hA'.trans_le (min_le_left _ _)
  have hA6 : ‖A'‖ < a₆ := hA'.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hA3 : A' ∈ ball (0 : ScaledSup (layerCurlScaling A L K N Ω)) a₃ :=
    mem_ball_zero_iff.2 (hA'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have hsp := hspec ϱ hϱ3 N K Mc Ω hΩ hN o ho ho'
  have hD : DifferentiableAt ℂ (towerFlatLinearizingMap A L K N Ω o) A' :=
    (hsp.1 A' hA3).differentiableAt
  obtain ⟨ℓ, hℓ, hval⟩ := exists_hasFDerivAt_sum_curlC_sq_comp_sub_sub
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ hτ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (ScaledSup.equiv (layerCurlScaling A L K N Ω) :
      ScaledSup (layerCurlScaling A L K N Ω) →L[ℂ] _)
    (towerFlatVariationalH A L K N Ω o) hD
  have hform : ∀ δ, ℓ δ =
      -∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) *
        τ (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A'))) p *
          curl (Pi.single · 1) (ScaledSup.toFun δ) p) -
      τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) •
        (curl (Pi.single · 1) (ScaledSup.toFun A') p *
          curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ))) p)) +
      τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) •
        (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A'))) p *
          curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (fderiv ℂ (towerFlatLinearizingMap A L K N Ω o) A' δ))) p)) := fun δ ↦ by
    have hv := hval δ
    simp only [ContinuousLinearEquiv.coe_coe, ScaledSup.equiv_apply, ScaledSup.toFun_sub,
      curlC] at hv
    rw [hv]
    exact sum_mul_map_curl_sub_mul_curl_sub_eq _ τ _ _ _ _ _
  refine ⟨ℓ, hℓ, hform, fun l u ↦ ?_⟩
  rw [hform, ScaledSup.toFun_ofFun]
  have hP4a := H₆ ϱ hϱ6 N K Mc Ω hΩ hN o ho ho' A' hA6 l
  have hP4c := H₅ ϱ hϱ5 N K Mc Ω hΩ hN o ho ho' A' hA5 l u
  have h1 := sum_mul_map_curl_mul_curl_single_eq
    (fun μ ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K))) τ
    (fun p ↦ if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
      then (1 : ℂ) else 0)
    (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
      (towerFlatLinearizingMap A L K N Ω o A'))) l u
  beta_reduce at h1
  rw [h1]
  have hℓl := Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) (k := K) (Ω := Ω)
    l.site
  have hs : 0 ≤ (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ := by positivity
  have hA0 := norm_nonneg A'
  have hu := norm_nonneg u
  have ht1 : ‖τ ((∑ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ((if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          then (1 : ℂ) else 0) * curl (Pi.single · 1) (Pi.single l (1 : ℂ)) p) •
          curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L K N Ω o
            (towerFlatLinearizingMap A L K N Ω o A'))) p) * u)‖ ≤
      ‖τ‖ * (B₆ * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
    (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hP4a hu)) (norm_nonneg _))
  have ht2 := (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hP4c.1 (norm_nonneg τ))
  have ht3 := (τ.le_opNorm _).trans (mul_le_mul_of_nonneg_left hP4c.2 (norm_nonneg τ))
  have hcube : B₅ * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ ≤
      B₅ * a₅ * ‖A'‖ ^ 2 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖ := by
    have h3 : ‖A'‖ ^ 3 ≤ a₅ * ‖A'‖ ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hA5.le (pow_nonneg hA0 2)
      calc ‖A'‖ ^ 3 = ‖A'‖ * ‖A'‖ ^ 2 := by ring
        _ ≤ a₅ * ‖A'‖ ^ 2 := h
    have := mul_le_mul_of_nonneg_left h3 hB₅
    calc B₅ * ‖A'‖ ^ 3 * (Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖
        = (B₅ * ‖A'‖ ^ 3) * ((Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) := by ring
      _ ≤ (B₅ * (a₅ * ‖A'‖ ^ 2)) * ((Multiscale.layerScale L K Ω l.site ^ 3)⁻¹ * ‖u‖) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ = _ := by ring
  have ht3' := ht3.trans (mul_le_mul_of_nonneg_left hcube (norm_nonneg τ))
  refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_neg _).trans_le ht1) ht2)) ht3').trans_eq ?_)
  ring

open Classical in
/-- **Witness of** `exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap`
(at the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed):
with its constants, for EVERY `ϱ ≥ ϱ₀` the derivative, its formula and its bound hold on the
domain sequence of `towerFlatLinearizingMap_spec_hypotheses_separated` (depth `1`, a site outside
`Ω₀`, so plaquettes leaving `Ω₀` exist and the restriction `c_p = 1_{p ⊂ Ω₀}` is not void; a site
of `Ω₀ ∖ Ω₁`; a site of `Ω₁`; retained rows of both levels; the guard; a complete axial order). -/
theorem exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap_separated
    [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ a > 0, ∃ B ≥ 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
      ∃ N : ℕ, ∃ _ : NeZero N,
        ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 1)),
          IsDomainSequence L N 1 1 ϱ Ω ∧ 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N ∧
          (∃ x, x ∉ Ω 0) ∧ (∃ x, x ∈ Ω 0 ∧ x ∉ Ω 1) ∧ (∃ y, y ∈ Ω 1) ∧
          (retainedBonds L N 1 Ω 0).Nonempty ∧ (retainedBonds L N 1 Ω 1).Nonempty ∧
          ∃ o : List ι, o.Nodup ∧ (∀ μ, μ ∈ o) ∧
        ∀ A' : ScaledSup (layerCurlScaling A L 1 N Ω), ‖A'‖ < a →
        ∀ τ : A →L[ℂ] ℂ, (∀ x y, τ (x * y) = τ (y * x)) →
        ∃ ℓ : ScaledSup (layerCurlScaling A L 1 N Ω) →L[ℂ] ℂ,
          HasFDerivAt (fun B' : ScaledSup (layerCurlScaling A L 1 N Ω) ↦
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then (1 : ℂ) else 0) *
              (τ (curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L 1 N Ω o
                  (towerFlatLinearizingMap A L 1 N Ω o B'))) p *
                curlC (Pi.single · 1) (ScaledSup.toFun (B' - towerFlatVariationalH A L 1 N Ω o
                  (towerFlatLinearizingMap A L 1 N Ω o B'))) p) / 2) -
            ∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then (1 : ℂ) else 0) *
              (τ (curlC (Pi.single · 1) (ScaledSup.toFun B') p *
                curlC (Pi.single · 1) (ScaledSup.toFun B') p) / 2)) ℓ A' ∧
          (∀ δ, ℓ δ =
            -∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then (1 : ℂ) else 0) *
              τ (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (towerFlatLinearizingMap A L 1 N Ω o A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun δ) p) -
            τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun A') p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A' δ))) p)) +
            τ (∑ p : LatticePlaquette (ι → ZMod (towerSize L N 1)) ι,
              (if p.corners (Pi.single · 1) ⊆ (↑(Ω 0) : Set (ι → ZMod (towerSize L N 1)))
                then (1 : ℂ) else 0) •
              (curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (towerFlatLinearizingMap A L 1 N Ω o A'))) p *
                curl (Pi.single · 1) (ScaledSup.toFun (towerFlatVariationalH A L 1 N Ω o
                  (fderiv ℂ (towerFlatLinearizingMap A L 1 N Ω o) A' δ))) p))) ∧
          ∀ (l : LatticeLink (ι → ZMod (towerSize L N 1)) ι) (u : A),
            ‖ℓ (ScaledSup.ofFun _ (Pi.single l u))‖ ≤
              ‖τ‖ * (B * ‖A'‖ ^ 2 * (Multiscale.layerScale L 1 Ω l.site ^ 3)⁻¹ * ‖u‖) := by
  obtain ⟨a, ha, B, hB, ϱ₀, H⟩ :=
    exists_hasFDerivAt_restrictedCurlForm_towerFlatLinearizingMap (ι := ι)
      (A := A) hL
  refine ⟨a, ha, B, hB, ϱ₀, fun ϱ hϱ ↦ ?_⟩
  obtain ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho'⟩ :=
    towerFlatLinearizingMap_spec_hypotheses_separated (ι := ι) (by omega : 1 ≤ L) ϱ
  exact ⟨N, hN0, Ω, hΩ, hNg, hx, hz, hy, hr0, hr1, o, ho, ho', H ϱ hϱ N 1 1 Ω hΩ hNg o ho ho'⟩

end Tower

end LatticeGauge
