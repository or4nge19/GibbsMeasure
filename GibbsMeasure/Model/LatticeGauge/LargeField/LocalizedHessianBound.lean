/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LocalizedHessian
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainEntropy
public import GibbsMeasure.Mathlib.Analysis.Analytic.HessianBound
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Cauchy bounds and exchange for the localised Hessian

The local second variation of YM3_main.tex @5d883a6, II-56-15 (L42730–42747),
inherits the Cauchy bound and exchange symmetry from its actual trivial-pair reading.
The colour average and response directions are retained exactly.

* `abs_localizedHessianOfPointed_le`, `abs_localizedHessianOfPointed_le_of_seminorm`: Cauchy's
  bound on a norm ball and on the ball of any seminorm of `𝔙(X)` (the source's usable norm
  `‖·‖_X` of II-17-20 carries gradient terms, so its ball is not a norm ball);
* `localizedHessianOfPointed_comm`: exchange of the two bonds;
* `abs_localizedHessianOfPointed_le_cubeDist`: from the core estimate on the `p_X`-balls
  (eq:coefficient-common-size, in any size `s(X)` of the domains) and the cube-distance decay of
  the response directions, `|Q(X, z, x, y)| ≤ 4 𝒜 C_𝖧² r⁻² e^{-κ s(X)} e^{-δ (ρ_x + ρ_y)}`;
* `hessianDecay_localizedHessianOfPointed`: in Bałaban's linear size the family decays
  (`HessianDecay`, constant `4 𝒜 C_𝖧² r⁻² e^{6 m M d}`);
* `abs_pointedKernel_localizedHessianOfPointed_le`: in the source's edge size `d_j`
  (`latticeEdgeSize`) the domain series of the pointed kernel converges absolutely and
  `|Π(x, y, z)| ≤ 4 𝒜 C_𝖧² r⁻² e^{6 m M d} C_E e^{-m (|x - z|₁ + |y - z|₁)}` as soon as
  `κ/2 ≥ log (2 (2d)² 2^{2ᵈ})` (`log 18432` at `d = 3`, implied by the source's
  `κ ≥ κ_am = 4 log 9216 + 9`), by the source-rate domain sum (II-18-29);
* `abs_couplingIncrement_localizedHessianOfPointed_le`:
  `|∑_u Π((u, μ), (0, ν)) u_μ u_ν| ≤ C_am r⁻² 𝒜` with the explicit
  `coefficientAmplitudeConstant` — the reduction of the coefficient bound of II-56-86
  (eq:coefficient-amplitude, II-56-18) to those two estimates, at the source's rate.

Not proved here (YM3-STEP-PROGRAMME): the core estimate of the actual companion on the usable
ball (II-17-20, II-144-27) and the decay II-56-6 of the actual free response.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable (ι : Type*) [Fintype ι] in
/-- **The amplitude constant** `C_am` of II-56-86 (eq:coefficient-amplitude, L42752–42760) for
the route through the source-rate domain sum:
`4 C_𝖧² e^{6 m M d} C_E K_d S_{m/2} (64/m²) S_{m/4}`, `C_E = 2^{d + 2ᵈ + 1}` (II-18-29),
`S_a = ∑_{w ∈ ℤ^d} e^{-a |w|₁}`, `d = #ι`; it depends only on `C_𝖧`, the rate `m`, `M` and `d`
(the source: on `C_𝖧, δ_𝖧, κ, M`). -/
noncomputable def coefficientAmplitudeConstant (M : ℕ) (CH m : ℝ) : ℝ :=
  4 * CH ^ 2 * Real.exp (2 * m * (3 * M * Fintype.card ι)) *
    (2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι)) * domainCountConst ι *
    (∑' w : ι → ℤ, Real.exp (-(m / 2) * oneNorm w)) *
      (64 / m ^ 2 * ∑' w : ι → ℤ, Real.exp (-(m / 4) * oneNorm w))

/-- The amplitude constant is nonnegative. -/
theorem coefficientAmplitudeConstant_nonneg (ι : Type*) [Fintype ι] [Nonempty ι] (M : ℕ)
    (CH m : ℝ) : 0 ≤ coefficientAmplitudeConstant ι M CH m := by
  have h₁ : 0 ≤ ∑' w : ι → ℤ, Real.exp (-(m / 2) * oneNorm w) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have h₂ : 0 ≤ ∑' w : ι → ℤ, Real.exp (-(m / 4) * oneNorm w) :=
    tsum_nonneg fun _ ↦ (Real.exp_pos _).le
  have hK := domainCountConst_nonneg (ι := ι)
  unfold coefficientAmplitudeConstant
  positivity

end LatticeGauge

namespace LatticeGauge.LargeField

variable {ι n κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  [Fintype κ] {L M j : ℕ}
  {E : Finset (ι → ℤ) → (ι → ℤ) → Pair ι n (ι → ℤ) → ℂ}
  {H : (LatticeLink (ι → ℤ) ι → tracelessSubmodule n) → Form ι n (ι → ℤ)}
  {b : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n)}
  {X : Finset (ι → ℤ)} {z : ι → ℤ}

/-- Cauchy's bound for the actual colour-averaged localised Hessian. The radius and
the direction norms refer to the existing incident-pair space; no uniform source
radius or free-response bound is inferred from finite-dimensionality. -/
theorem abs_localizedHessianOfPointed_le {R A : ℝ} (hR : 0 < R)
    (hf : AnalyticOnNhd ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) (Metric.ball 0 R))
    (hA : ∀ v ∈ Metric.ball (0 : IncidentPairSpace (ι := ι) n L M j X) R,
      ‖E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)‖ ≤ A)
    (c c' : LatticeLink (ι → ℤ) ι) :
    |localizedHessianOfPointed L M j E H b X z c c'| ≤
      (Fintype.card κ : ℝ)⁻¹ * ∑ a, (4 * A / R ^ 2) *
        ‖responsePair L M j X H (Pi.single c (colourVector b a))‖ *
        ‖responsePair L M j X H (Pi.single c' (colourVector b a))‖ := by
  have hA0 : 0 ≤ A := nonneg_of_forall_mem_ball_zero hR hA
  have hd := norm_fderiv_fderiv_zero_le hR hf hA
  unfold localizedHessianOfPointed
  split
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card κ : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun a _ ↦ (Complex.abs_re_le_norm _).trans ?_
    exact ContinuousLinearMap.le_of_opNorm₂_le_of_le _ hd le_rfl le_rfl
  · simp only [abs_zero]
    positivity

/-- Exchange of the two bonds follows from Schwarz symmetry of the reading,
with the original colour average and localisation support unchanged. -/
theorem localizedHessianOfPointed_comm
    (hf : AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) 0)
    (c c' : LatticeLink (ι → ℤ) ι) :
    localizedHessianOfPointed L M j E H b X z c c' =
      localizedHessianOfPointed L M j E H b X z c' c := by
  have hs := hf.contDiffAt.isSymmSndFDerivAt_of_omega
  unfold localizedHessianOfPointed
  split
  · congr 1
    exact Finset.sum_congr rfl fun a _ ↦ congrArg Complex.re (hs _ _)
  · rfl

/-- **Cauchy's bound for the localised Hessian on a seminorm ball** (the proof of II-56-86,
L42730–42760): if the reading `v ↦ Ê(X, P[v], z - h_M)` is analytic and bounded by `A` on
`{v | p v < R}` for a seminorm `p` of `𝔙(X)` (in the source, the usable norm
`‖v‖_X = max {sup |A|, sup |∇^ξ A|, sup |𝐉|}` of II-17-20 at the radius `r₀`), then
`|Q(X, z, c, c')| ≤ (#κ)⁻¹ ∑_a 4 A R⁻² p(𝔥_X(t_a δ_c)) p(𝔥_X(t_a δ_{c'}))`. -/
theorem abs_localizedHessianOfPointed_le_of_seminorm
    (p : Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X)) {R A : ℝ} (hR : 0 < R)
    (hf : ∀ v, p v < R → AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
      E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) v)
    (hA : ∀ v, p v < R →
      ‖E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)‖ ≤ A)
    (c c' : LatticeLink (ι → ℤ) ι) :
    |localizedHessianOfPointed L M j E H b X z c c'| ≤
      (Fintype.card κ : ℝ)⁻¹ * ∑ a, 4 * A / R ^ 2 *
        p (responsePair L M j X H (Pi.single c (colourVector b a))) *
        p (responsePair L M j X H (Pi.single c' (colourVector b a))) := by
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (by simpa using hR))
  have hnn : 0 ≤ ∑ a, 4 * A / R ^ 2 *
      p (responsePair L M j X H (Pi.single c (colourVector b a))) *
      p (responsePair L M j X H (Pi.single c' (colourVector b a))) :=
    Finset.sum_nonneg fun a _ ↦
      mul_nonneg (mul_nonneg (by positivity) (apply_nonneg _ _)) (apply_nonneg _ _)
  unfold localizedHessianOfPointed
  split
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card κ : ℝ)⁻¹)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun a _ ↦ (Complex.abs_re_le_norm _).trans ?_
    exact norm_fderiv_fderiv_zero_apply_apply_le_mul_seminorm p hR hf hA _ _
  · rw [abs_zero]
    exact mul_nonneg (by positivity) hnn

/-- **The localised Hessian in the distances to the domain** (the Cauchy step of II-56-86,
L42730–42760, L42962–42970): if on every wall-connected domain `X ∋ cubeOf M z` the reading is
analytic and bounded by `𝒜 e^{-κ s(X)}` on the `p_X`-ball of radius `r`
(eq:coefficient-common-size, II-17-20; `s` a size of the domains: the source's edge size `d_j`, or
Bałaban's linear size) and the response directions decay,
`p_X(𝔥_X(t_a δ_c)) ≤ C_𝖧 e^{-δ cubeDist(c, X)}`, then
`|Q(X, z, x, y)| ≤ 4 𝒜 C_𝖧² r⁻² e^{-κ s(X)} e^{-δ (cubeDist(x, X) + cubeDist(y, X))}`. -/
theorem abs_localizedHessianOfPointed_le_cubeDist
    (p : (X : Finset (ι → ℤ)) → Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X))
    (s : Finset (ι → ℤ) → ℝ) {r 𝒜 κa CH δ : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜)
    (hf : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) v)
    (hA : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → ‖E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)‖ ≤
        𝒜 * Real.exp (-κa * s X))
    (hH : ∀ (X : Finset (ι → ℤ)) (c : LatticeLink (ι → ℤ) ι) (a : κ),
      p X (responsePair L M j X H (Pi.single c (colourVector b a))) ≤
        CH * Real.exp (-δ * cubeDist M c X))
    (X : Finset (ι → ℤ)) (z : ι → ℤ) (x y : LatticeLink (ι → ℤ) ι) :
    |localizedHessianOfPointed L M j E H b X z x y| ≤
      4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (-κa * s X) *
        Real.exp (-δ * (cubeDist M x X + cubeDist M y X)) := by
  by_cases hz : cubeOf M z ∈ X ∧
    ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected
  · refine (abs_localizedHessianOfPointed_le_of_seminorm (p X) hr (hf X z hz.1 hz.2)
      (hA X z hz.1 hz.2) x y).trans ?_
    set c₀ := 4 * (𝒜 * Real.exp (-κa * s X)) / r ^ 2 with hc₀
    set e := c₀ * (CH * Real.exp (-δ * cubeDist M x X)) * (CH * Real.exp (-δ * cubeDist M y X))
      with he
    have hc : 0 ≤ c₀ := by positivity
    have hterm : ∀ a, c₀ * p X (responsePair L M j X H (Pi.single x (colourVector b a))) *
        p X (responsePair L M j X H (Pi.single y (colourVector b a))) ≤ e := fun a ↦ by
      have h1 := hH X x a
      have h2 := hH X y a
      have hx0 := apply_nonneg (p X) (responsePair L M j X H (Pi.single x (colourVector b a)))
      have hy0 := apply_nonneg (p X) (responsePair L M j X H (Pi.single y (colourVector b a)))
      calc c₀ * p X (responsePair L M j X H (Pi.single x (colourVector b a))) *
            p X (responsePair L M j X H (Pi.single y (colourVector b a))) =
          c₀ * (p X (responsePair L M j X H (Pi.single x (colourVector b a))) *
            p X (responsePair L M j X H (Pi.single y (colourVector b a)))) := mul_assoc _ _ _
        _ ≤ c₀ * ((CH * Real.exp (-δ * cubeDist M x X)) *
            (CH * Real.exp (-δ * cubeDist M y X))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 hy0 (hx0.trans h1)) hc
        _ = e := by rw [he]; ring
    have htarget : e = 4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (-κa * s X) *
        Real.exp (-δ * (cubeDist M x X + cubeDist M y X)) := by
      rw [he, hc₀, mul_add, Real.exp_add]
      ring
    have he0 : 0 ≤ e := by rw [htarget]; positivity
    calc (Fintype.card κ : ℝ)⁻¹ * ∑ a, c₀ *
          p X (responsePair L M j X H (Pi.single x (colourVector b a))) *
          p X (responsePair L M j X H (Pi.single y (colourVector b a)))
        ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _a : κ, e :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ hterm a) (by positivity)
      _ = (Fintype.card κ : ℝ)⁻¹ * (Fintype.card κ : ℝ) * e := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
      _ ≤ e := by
          rcases eq_or_ne (Fintype.card κ : ℝ) 0 with h0 | h0
          · rw [h0, inv_zero, zero_mul, zero_mul]
            exact he0
          · rw [inv_mul_cancel₀ h0, one_mul]
      _ = _ := htarget
  · rw [localizedHessianOfPointed_of_not hz, abs_zero]
    positivity

/-- **Decay of the localised Hessian in Bałaban's linear size** (`HessianDecay`, the amplitude
bound of II-56-86 before summation, with `d(X) = latticeLinearSize X`): under the estimates of
`abs_localizedHessianOfPointed_le_cubeDist` at `s = latticeLinearSize`,
`HessianDecay Q (4 𝒜 C_𝖧² r⁻² e^{6 m M d}) (κ/2) m` for `0 ≤ m ≤ δ/M`, `m M d ≤ κ/4`,
`d = #ι`. -/
theorem hessianDecay_localizedHessianOfPointed (hM : 0 < M)
    (p : (X : Finset (ι → ℤ)) → Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X))
    {r 𝒜 κa CH δ m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜) (hm : 0 ≤ m) (hmδ : m ≤ δ / M)
    (hmA : m * (M * Fintype.card ι) ≤ κa / 4)
    (hf : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) v)
    (hA : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → ‖E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)‖ ≤
        𝒜 * Real.exp (-κa * latticeLinearSize X))
    (hH : ∀ (X : Finset (ι → ℤ)) (c : LatticeLink (ι → ℤ) ι) (a : κ),
      p X (responsePair L M j X H (Pi.single c (colourVector b a))) ≤
        CH * Real.exp (-δ * cubeDist M c X)) :
    HessianDecay (localizedHessianOfPointed L M j E H b)
      (4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (2 * m * (3 * M * Fintype.card ι))) (κa / 2) m :=
  HessianDecay.of_cubeDist hM (by positivity) hm hmδ hmA
    (abs_localizedHessianOfPointed_le_cubeDist p latticeLinearSize hr h𝒜 hf hA hH)
    fun _ _ x y h ↦ localizedHessianOfPointed_of_not h x y

/-- **The pointed kernel of the localised Hessian at the source's rate** (II-56-86: the series
(II-56-15) converges absolutely; L42996–43020): under the core estimate in the source's edge size
`d_j` (eq:coefficient-common-size, `latticeEdgeSize`) on the `p_X`-balls of radius `r` and the
cube-distance decay of the response directions, for `0 ≤ m ≤ δ/M`, `m M d ≤ κ/4` and
`κ/2 ≥ log (2 (2d)² 2^{2ᵈ})` (II-18-29; `log 18432` at `d = 3`), the domain series of
`Π(x, y, z)` converges absolutely and
`|Π(x, y, z)| ≤ 4 𝒜 C_𝖧² r⁻² e^{6 m M d} C_E e^{-m (|x - z|₁ + |y - z|₁)}`,
`C_E = 2^{d + 2ᵈ + 1}`. -/
theorem abs_pointedKernel_localizedHessianOfPointed_le (hM : 0 < M)
    (p : (X : Finset (ι → ℤ)) → Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X))
    {r 𝒜 κa CH δ m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜) (hm : 0 ≤ m) (hmδ : m ≤ δ / M)
    (hmA : m * (M * Fintype.card ι) ≤ κa / 4)
    (hκ : Real.log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ κa / 2)
    (hf : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) v)
    (hA : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → ‖E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)‖ ≤
        𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hH : ∀ (X : Finset (ι → ℤ)) (c : LatticeLink (ι → ℤ) ι) (a : κ),
      p X (responsePair L M j X H (Pi.single c (colourVector b a))) ≤
        CH * Real.exp (-δ * cubeDist M c X))
    (x y : LatticeLink (ι → ℤ) ι) (z : ι → ℤ) :
    Summable (fun X : CubeDomain (cubeOf M z) ↦ localizedHessianOfPointed L M j E H b X z x y) ∧
      |pointedKernel M (localizedHessianOfPointed L M j E H b) x y z| ≤
        4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (2 * m * (3 * M * Fintype.card ι)) *
          (2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι)) *
          Real.exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) := by
  set Q := localizedHessianOfPointed L M j E H b with hQ
  set C₀ := 4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (2 * m * (3 * M * Fintype.card ι)) *
    Real.exp (-m * (oneNorm (x.site - z) + oneNorm (y.site - z))) with hC₀
  have hC₀0 : 0 ≤ C₀ := by positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hmM : m * M ≤ δ := by rwa [le_div_iff₀ hMr] at hmδ
  have hbound : ∀ X : CubeDomain (cubeOf M z), |Q X z x y| ≤
      C₀ * Real.exp (-(κa / 2) * latticeEdgeSize (X : Finset (ι → ℤ))) := fun X ↦ by
    refine (abs_localizedHessianOfPointed_le_cubeDist p latticeEdgeSize hr h𝒜 hf hA hH
      X z x y).trans ?_
    have hx := oneNorm_sub_le_cubeDist_latticeEdgeSize hM X.2.2 X.2.1 x
    have hy := oneNorm_sub_le_cubeDist_latticeEdgeSize hM X.2.2 X.2.1 y
    set D := latticeEdgeSize (X : Finset (ι → ℤ))
    set a := cubeDist M x X
    set a' := cubeDist M y X
    have hD : 0 ≤ D := latticeEdgeSize_nonneg _
    have ha : 0 ≤ a := cubeDist_nonneg M x X
    have ha' : 0 ≤ a' := cubeDist_nonneg M y X
    set Md : ℝ := M * Fintype.card ι
    have h1 : m * oneNorm (x.site - z) ≤ m * (M * a + Md * D + 3 * M * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hx hm
    have h2 : m * oneNorm (y.site - z) ≤ m * (M * a' + Md * D + 3 * M * Fintype.card ι) :=
      mul_le_mul_of_nonneg_left hy hm
    have h3 : m * M * a ≤ δ * a := mul_le_mul_of_nonneg_right hmM ha
    have h4 : m * M * a' ≤ δ * a' := mul_le_mul_of_nonneg_right hmM ha'
    have h5 : m * Md * D ≤ κa / 4 * D := mul_le_mul_of_nonneg_right hmA hD
    have key : -κa * D + -δ * (a + a') ≤ 2 * m * (3 * M * Fintype.card ι) +
        -m * (oneNorm (x.site - z) + oneNorm (y.site - z)) + -(κa / 2) * D := by
      have e1 : m * (M * a + Md * D + 3 * M * Fintype.card ι) =
          m * M * a + m * Md * D + 3 * (m * Md) := by ring
      have e2 : m * (M * a' + Md * D + 3 * M * Fintype.card ι) =
          m * M * a' + m * Md * D + 3 * (m * Md) := by ring
      have e3 : 2 * m * (3 * M * Fintype.card ι) = 6 * (m * Md) := by ring
      rw [e1] at h1
      rw [e2] at h2
      rw [e3]
      nlinarith
    calc 4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (-κa * D) * Real.exp (-δ * (a + a'))
        = 4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (-κa * D + -δ * (a + a')) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ 4 * 𝒜 * CH ^ 2 / r ^ 2 * Real.exp (2 * m * (3 * M * Fintype.card ι) +
            -m * (oneNorm (x.site - z) + oneNorm (y.site - z)) + -(κa / 2) * D) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) (by positivity)
      _ = C₀ * Real.exp (-(κa / 2) * D) := by
          rw [hC₀, Real.exp_add, Real.exp_add]
          ring
  have hsum := summable_exp_neg_mul_latticeEdgeSize (cubeOf M z) hκ
  have habs : Summable fun X : CubeDomain (cubeOf M z) ↦ |Q X z x y| :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound (hsum.mul_left C₀)
  refine ⟨habs.of_abs, ?_⟩
  calc |pointedKernel M Q x y z|
      ≤ ∑' X : CubeDomain (cubeOf M z), |Q X z x y| := by
        change |∑' X : CubeDomain (cubeOf M z), Q X z x y| ≤ _
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm
          (f := fun X : CubeDomain (cubeOf M z) ↦ Q X z x y)
          (by simpa only [Real.norm_eq_abs] using habs)
    _ ≤ ∑' X : CubeDomain (cubeOf M z),
          C₀ * Real.exp (-(κa / 2) * latticeEdgeSize (X : Finset (ι → ℤ))) :=
        habs.tsum_le_tsum hbound (hsum.mul_left C₀)
    _ = C₀ * ∑' X : CubeDomain (cubeOf M z),
          Real.exp (-(κa / 2) * latticeEdgeSize (X : Finset (ι → ℤ))) := tsum_mul_left
    _ ≤ C₀ * (2 * (2 ^ Fintype.card ι * 2 ^ 2 ^ Fintype.card ι)) :=
        mul_le_mul_of_nonneg_left (tsum_exp_neg_mul_latticeEdgeSize_le _ hκ) hC₀0
    _ = _ := by rw [hC₀]; ring

/-- **The coupling increment of the localised Hessian at the source's rate** (II-56-86, II-56-18,
eq:coefficient-amplitude, L42752–42760, L42786–42792): under the core estimate in the edge size
`d_j` and the response decay of `abs_pointedKernel_localizedHessianOfPointed_le`, with
`κ/2 ≥ log (2 (2d)² 2^{2ᵈ})` (implied at `d = 3` by the source's `κ ≥ κ_am = 4 log 9216 + 9`),
`|∑_u Π((u, μ), (0, ν)) u_μ u_ν| ≤ C_am r⁻² 𝒜`, `C_am = coefficientAmplitudeConstant ι M C_𝖧 m`.
Reduction of the coefficient bound of II-56-86 to those two estimates. -/
theorem abs_couplingIncrement_localizedHessianOfPointed_le [Nonempty ι] (hM : 0 < M)
    (p : (X : Finset (ι → ℤ)) → Seminorm ℂ (IncidentPairSpace (ι := ι) n L M j X))
    {r 𝒜 κa CH δ m : ℝ} (hr : 0 < r) (h𝒜 : 0 ≤ 𝒜) (hm : 0 < m) (hmδ : m ≤ δ / M)
    (hmA : m * (M * Fintype.card ι) ≤ κa / 4)
    (hκ : Real.log (2 * ((2 * Fintype.card ι) ^ 2 * 2 ^ 2 ^ Fintype.card ι)) ≤ κa / 2)
    (hf : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → AnalyticAt ℂ (fun v : IncidentPairSpace (ι := ι) n L M j X ↦
        E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)) v)
    (hA : ∀ (X : Finset (ι → ℤ)) (z : ι → ℤ), cubeOf M z ∈ X →
      ((SimpleGraph.cubeWallGraph ι ℤ).induce (X : Set (ι → ℤ))).Connected →
      ∀ v, p X v < r → ‖E X (z - fun _ ↦ ((M / 2 : ℕ) : ℤ)) (trivialPairChart L M j X v)‖ ≤
        𝒜 * Real.exp (-κa * latticeEdgeSize X))
    (hH : ∀ (X : Finset (ι → ℤ)) (c : LatticeLink (ι → ℤ) ι) (a : κ),
      p X (responsePair L M j X H (Pi.single c (colourVector b a))) ≤
        CH * Real.exp (-δ * cubeDist M c X))
    (μ ν : ι) :
    |couplingIncrement M (localizedHessianOfPointed L M j E H b) μ ν| ≤
      coefficientAmplitudeConstant ι M CH m / r ^ 2 * 𝒜 := by
  refine (abs_couplingIncrement_le_of_abs_pointedKernel_le hm (fun x y z ↦
    (abs_pointedKernel_localizedHessianOfPointed_le hM p hr h𝒜 hm.le hmδ hmA hκ hf hA hH
      x y z).2) μ ν).trans_eq ?_
  unfold coefficientAmplitudeConstant
  ring

end LatticeGauge.LargeField
