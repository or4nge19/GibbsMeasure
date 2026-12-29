/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.Reblocking
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerContraction
public import GibbsMeasure.Model.AbelianGauge.Renormalization.AdjustedKernel
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ScaledDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityCharge

/-!
# The contraction of the normalized activity

A reduction of [RN1, prop:rg-activity-contraction]: for an activity `𝓔` of the level-`k` space with
`‖𝓔‖ ≤ B`, the normalized activity `E = (R𝓔)^{nat}` (`adjustFamily` of `remainderFamily` at the
zero connection) is reblocked and scaled to `𝓛 E`, and `‖𝓛 E‖ ≤ 61 c_rb L^{-1/4+3ε/2} B`.

* `adjustFamily_remainderFamily_of_notMem`, `weightedCoeffNorm_adjustFamily_remainderFamily_le`
  ([RN1, eq:rg-adjusted-polymer-bound]): `N(X) ≤ 20 B e^{-κ d(X)}` on every polymer, and
  `N(X) ≤ B e^{-κ d(X)}` off the small polymers, where both operations are the identity.
* `weightedCoeffNorm_map_adjustFamily_remainderFamily_le` ([RN1,
  eq:rg-small-polymer-contraction] for `E = (R𝓔)^{nat}`): the premises of
  `weightedCoeffNorm_map_le_of_smallPolymer_scaled` are discharged from the input activity. The
  activity space, the gauge requirement and `N(X)` pass through extraction and adjustment; the
  vanishing vacuum and ordinary quadratic kernels at the zero connection are
  `constCoeff_and_coeffRestrict_adjustFamily_remainderFamily`, with charge balance from the gauge
  requirement and the ordinary legs over `X` from locality; the evenness of the vacuum kernel
  comes from the charge conjugation `𝓔(X; -ζ) = C 𝓔(X; ζ)` of the input.
* The connection scaling `connectionScale` and `connectionScale_mem` (the scaled level-`k+1`
  domain in the level-`k` domain) are in `ScaledDomain`.
  `weightedCoeffNorm_ι_monomialSubst_scaling`: the generator scaling `S_L` (`L⁻¹`, `L^{-1-α}`)
  between the level weights satisfies the premise `hf` with equality.
* `activityNorm_reblockFamily_adjustFamily_remainderFamily_le` (reduction of [RN1,
  prop:rg-activity-contraction], eq:rg-contraction-norm): the reblock sums of
  `activityNorm_reblockFamily_le_contraction` with both premises discharged. Its instance at the
  carrier objects is `activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le`
  (NormalizedContraction).
* `le_window_of_le_contraction` ([RN1, eq:rg-contraction-window]): for the weights
  `w_j = e_j^{1/4-7ε}`, `e_{k+1} = L^{1/2} e_k`, the relative factor is
  `c_fl L^{-3/8+11ε/2}`; `rpow_contraction_le` is the second inequality of eq:rg-contraction-norm.
* Covariance of `𝓛` ([RN1, proof of prop:rg-activity-contraction], last paragraph):
  `reblockFamily_comp` (restriction to a sub-connection, the zero external argument with
  `connectionScale_fst_zero`), `reblockFamily_equiv` (lattice covariance: a polymer bijection
  compatible with the classes, a fine representative of the connection action, and intertwined
  generator actions), `IsGaugeCovariant.reblockFamily` (real gauges: a fine representative
  `λ ↦ λ_L` of the coarse gauges and `G_λ S_L = S_L G_{λ_L}`), `IsChargeConjugate.reblockFamily`
  (an odd connection scaling, `connectionScale_neg`, and `S_L Cg = Cg' S_L`). On the native tori
  `connectionScale_gradient` gives the fine representative `λ_L = L^{1/2} λ ∘ siteCast⁻¹` and
  `gaugeSubst_rescale` the intertwining with the coarse charge `L^{1/2} q`.

The chain images `img` of the adjustment, the polymer geometry `near`, `legs` of the small
polymers and the generator scaling `f` are parameters with their defining properties as
hypotheses ([RN1, §3.2, App. B, eq:rg-degree-scaling]). The shortest face chain images
(`Renormalization/ShortestChainImage`) and `weightedCoeffNorm_ι_monomialSubst_scaling` discharge
the properties of `img` and `f` from those of the transports and the weights;
`Renormalization/NormalizedContraction` discharges all of them at the chamber generators.

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §6 (prop:rg-activity-contraction, eq:rg-contraction-norm, eq:rg-contraction-window,
  eq:rg-adjusted-polymer-bound, eq:rg-small-polymer-contraction), §4
  (eq:rg-connection-scaling).
-/

@[expose] public section

noncomputable section

open Set Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer
  EuclideanSpace

namespace AbelianGauge.Extraction

variable {M : ℕ}

/-! ### The adjusted polymer bound -/

section Adjusted

variable {G C V s D : Type*} [Fintype G] [LinearOrder G] [DecidableEq C] [Fintype V]
  [Fintype s] {cube : V → C} {ψ ψb : V × s → G}

/-- **Off the small polymers the normalized activity is the activity** ([RN1, proof of
prop:rg-activity-contraction]: for a large polymer both operations leave the activity
unchanged). -/
theorem adjustFamily_remainderFamily_of_notMem (P : Finset G → Prop) [DecidablePred P]
    {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ} {img : Finset C → D → G → G → ℂ}
    {ζ₀ : D} (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)) {X : Finset C} (hX : X ∉ 𝒮)
    (ζ : D) : adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ = E X ζ := by
  simp only [adjustFamily, hX, ↓reduceIte, remainderFamily, remainder]

/-- **The vacuum kernel of the normalized activity** changes with the connection like that of
the activity: extraction subtracts a connection-independent element and the adjustment keeps
the constant coefficient. -/
theorem constCoeff_adjustFamily_remainderFamily_sub (P : Finset G → Prop) [DecidablePred P]
    (hP : ¬ P ∅) {𝒮 : Finset (Finset C)} {ν : ℝ} {σ : Finset C → V → ℂ}
    {img : Finset C → D → G → G → ℂ} {ζ₀ : D} (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ))
    (X : Finset C) (ζ ζ' : D) :
    constCoeff (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ) -
        constCoeff (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ') =
      constCoeff (E X ζ) - constCoeff (E X ζ') := by
  by_cases hX : X ∈ 𝒮
  · simp only [adjustFamily, hX, ↓reduceIte, constCoeff_adjust _ _ hP, remainderFamily]
    rw [← map_sub, remainder_sub_remainder, map_sub]
  · rw [adjustFamily_remainderFamily_of_notMem P E hX,
      adjustFamily_remainderFamily_of_notMem P E hX]

/-- **The adjusted polymer bound** ([RN1, eq:rg-adjusted-polymer-bound]): if `‖𝓔‖ ≤ B`, the
normalized activity `E = (R𝓔)^{nat}` has `N(X) ≤ 20 B e^{-κ d(X)}` on every polymer and
`N(X) ≤ B e^{-κ d(X)}` off the small polymers. -/
theorem weightedCoeffNorm_adjustFamily_remainderFamily_le (P : Finset G → Prop)
    [DecidablePred P] (hψ : Function.Injective ψ) (hψb : Function.Injective ψb)
    (hdisj : ∀ a b, ψb a ≠ ψ b) {w : G → ℝ} (hw : 0 ≤ w) {h : ℝ} (hψw : ∀ a, w (ψ a) = h)
    (hψbw : ∀ a, w (ψb a) = h) {𝒮 : Finset (Finset C)} {ν : ℝ} (hν : 0 < ν)
    (σ : Finset C → V → ℂ) (hσ : ∀ X v, ‖σ X v‖ = 1)
    (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty) {κ : ℝ} (d : Finset C → ℝ) {dom : Set D}
    {ζ₀ : D} (hζ₀ : ζ₀ ∈ dom) {img : Finset C → D → G → G → ℂ}
    (himg : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) w (ι ℂ (img X ζ g)) ≤
      Real.exp 1 * (1 + 1 / 30) * w g)
    (hp : ∀ S, P S → S.card ≤ 2) {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : activityNorm w κ d dom E ≤ ENNReal.ofReal B) (X : Finset C) :
    (∀ ζ ∈ dom, weightedCoeffNorm (Pi.basisFun ℂ G) w
        (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ) ≤
          20 * B * Real.exp (-κ * d X)) ∧
      (X ∉ 𝒮 → ∀ ζ ∈ dom, weightedCoeffNorm (Pi.basisFun ℂ G) w
        (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E) X ζ) ≤
          B * Real.exp (-κ * d X)) := by
  have h20 : activityNorm w κ d dom
      (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ ζ₀ E)) ≤
        ENNReal.ofReal (20 * B) := by
    refine (activityNorm_adjustFamily_remainderFamily_le P hψ hψb hdisj hw hψw hψbw hν σ hσ hne
      d hζ₀ himg hp E).trans ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    exact mul_le_mul_right hB 20
  refine ⟨(activityNorm_le_iff (by positivity)).1 h20 X, fun hX ζ hζ ↦ ?_⟩
  rw [adjustFamily_remainderFamily_of_notMem P E hX]
  exact (activityNorm_le_iff hB0).1 hB X ζ hζ

end Adjusted

/-! ### The contraction of a small polymer of the normalized activity -/

section Small

variable {ι C G V s : Type*} [Fintype ι] [LinearOrder ι] [Fintype G] [LinearOrder G]
  [DecidableEq C] [Fintype V] [Fintype s] {n N L M : ℕ} [NeZero n] [NeZero N] {ε α e : ℝ}

/-- **The contraction of a small polymer of `(R𝓔)^{nat}`** ([RN1,
eq:rg-small-polymer-contraction], with eq:rg-adjusted-polymer-bound): the premises of
`weightedCoeffNorm_map_le_of_smallPolymer_scaled` for `E = (R𝓔)^{nat}`, discharged from the
input activity `𝓔`.

* The parameters are those of `exists_smallPolymerRepresentative_premises`, on the level-`k`
  domain `dom = R̃_k × 𝔛_k` at the coupling `e`.
* Generators: `ψ`, `ψ̄` are the ordinary generators (injective, disjoint, `τ = false` exactly on
  them, weight `h`, bar signs `±1` at the photon site `pos` of their chamber site).
* Extraction: signs `σ = ±1`, site measure `ν > 0`, sites over every small polymer.
* Input activity: `𝓔` lies in the activity space over `dom`, is gauge covariant at the charge
  `e`, has `‖𝓔‖ ≤ B`, and satisfies charge conjugation `𝓔(X; -ζ) = C 𝓔(X; ζ)` on the small
  polymers; the ordinary legs admissible for a small `X` are those over `X`.
* Chain images `img`: analytic, local, inflating by at most `e (1 + 1/30)`, gauge covariant, and
  at the zero connection with the pair legs projected away the transported averages.
* The small polymer `X` has the geometry `hnear`, `hlegs` around a centre `c`.

Then for every substitution `f` scaling ordinary generators by `L^{-9/8}` and pair generators by
`L^{-1-α-1/8+ε/2}`, `‖f E(X; 𝒜_L, 𝒞_L)‖ ≤ 3 L^{-13/4+3ε/2} · 20 B e^{-κ d(X)}`. -/
theorem weightedCoeffNorm_map_adjustFamily_remainderFamily_le (hι : Fintype.card ι = 3)
    (hn : Odd n) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε ≤ α) (hα1 : α ≤ 1)
    (he : 0 < e) (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1) (hM : 0 < M) (hN : 13 * L ^ 2 * M ≤ N)
    {R₀ : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀) (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ N)
    {dom : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    (hdom : dom = connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
    {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : AL ∈ gaugeDomain n N M R₀ α ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε))
      ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
      ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)))
    (hC : CL ∈ differenceDomain n ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε))
      ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε)))
    {cube : V → C} {ψ ψb : V × s → G} (hψi : Function.Injective ψ)
    (hψbi : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G → Bool)
    (hτψ : ∀ a, τ (ψ a) = false) (hτψb : ∀ a, τ (ψb a) = false)
    (hτ : ∀ g, τ g = false → (∃ a, ψ a = g) ∨ ∃ a, ψb a = g)
    {w : G → NNReal} {h : ℝ} (hψw : ∀ a, (w (ψ a) : ℝ) = h) (hψbw : ∀ a, (w (ψb a) : ℝ) = h)
    {sgn : G → ℤˣ} {site : G → ι → ZMod (n * N)} (pos : V → ι → ZMod (n * N))
    (hψs : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψbs : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1)
    {𝒮 : Finset (Finset C)} {ν : ℝ} (hν : 0 < ν) {σ : Finset C → V → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1) (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty)
    {κ : ℝ} {d : Finset C → ℝ}
    {U : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    {legs : Finset C → Set G} {near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)}
    {𝓔 : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (h𝓔 : 𝓔 ∈ activitySpace w κ d U dom legs rd) (hDU : dom ⊆ U)
    (hG : 𝓔 ∈ gaugeCovariant (Pi.single · 1) e sgn site near dom) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : activityNorm (fun g ↦ (w g : ℝ)) κ d dom 𝓔 ≤ ENNReal.ofReal B)
    (Cc : (G → ℂ) →ₗ[ℂ] G → ℂ) (hCc : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, 𝓔 X (-ζ) = map Cc (𝓔 X ζ))
    (hlegsψ : ∀ X ∈ 𝒮, ∀ a, (ψ a ∈ legs X ↔ a.1 ∈ sitesOver cube X) ∧
      (ψb a ∈ legs X ↔ a.1 ∈ sitesOver cube X))
    {img : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → G → G → ℂ}
    (han : ∀ X ∈ 𝒮, ∀ g g', DifferentiableOn ℂ (fun ζ ↦ img X ζ g g') U)
    (hloc : ∀ X ∈ 𝒮, ∀ ζ, ∀ g ∈ legs X, ∀ g', img X ζ g g' ≠ 0 → g' ∈ legs X)
    (hnorm : ∀ X ∈ 𝒮, ∀ ζ ∈ dom, ∀ g, weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ))
      (ExteriorAlgebra.ι ℂ (img X ζ g)) ≤ Real.exp 1 * (1 + 1 / 30) * w g)
    (hgauge : ∀ X ∈ 𝒮, ∀ lam lam' : (ι → ZMod (n * N)) → ℝ, ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient (Pi.single · 1) lam l : ℂ)) →
      (∀ l ∈ near X, p₁.2 l = p.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) → ∀ g,
      gaugeSubst e sgn site (lam + lam') (img X p₁ g) =
        gaugePhase e sgn site (lam + lam') g • img X p g)
    (av avb : Finset C → s → G → ℂ)
    (himg : ∀ X ∈ 𝒮, ∀ v ∈ sitesOver cube X, ∀ β,
      ordinaryProj τ (img X 0 (ψ (v, β))) = σ X v • av X β)
    (himgb : ∀ X ∈ 𝒮, ∀ v ∈ sitesOver cube X, ∀ β,
      ordinaryProj τ (img X 0 (ψb (v, β))) = σ X v • avb X β)
    {X : Finset C} (hX : X ∈ 𝒮) (c : ι → ZMod (n * N))
    (hnear : ∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M))
    (hlegs : ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ n * (9 * L * M))
    {J : Type*} [Fintype J] [LinearOrder J] {w' : J → ℝ} (hw' : 0 ≤ w')
    {f : (G → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ g,
      weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤
      (if τ g then (L : ℝ) ^ (-1 - α - 1 / 8 + ε / 2) else (L : ℝ) ^ (-9 / 8 : ℝ)) * w g) :
    weightedCoeffNorm (Pi.basisFun ℂ J) w'
        (map f (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false) 𝒮 img
          (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) X (AL, CL))) ≤
      3 * (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * (20 * B * Real.exp (-κ * d X)) := by
  set P : Finset G → Prop := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false with hP
  have hPE : ¬ P ∅ := by simp [hP]
  have hPc : ∀ S, P S → S.card ≤ 2 := fun S hS ↦ hS.1.le
  have hw : (0 : G → ℝ) ≤ fun g ↦ (w g : ℝ) := fun g ↦ (w g).2
  have h0 : (0 : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ)) ∈ dom := by
    rw [hdom]
    exact zero_mem_connectionDomain n N (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
      (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _) (Real.rpow_pos_of_pos he _)
  have hσn : ∀ X v, ‖σ X v‖ = 1 := fun X v ↦ by rcases hσ X v with h | h <;> simp [h]
  have hσ2 : ∀ v, σ X v ^ 2 = 1 := fun v ↦ by rcases hσ X v with h | h <;> simp [h]
  have hlegs' : ∀ Y ∈ 𝒮, ∀ x ∈ sitesOver cube Y, ∀ β, ψ (x, β) ∈ legs Y ∧ ψb (x, β) ∈ legs Y :=
    fun Y hY x hx β ↦ ⟨((hlegsψ Y hY (x, β)).1).2 hx, ((hlegsψ Y hY (x, β)).2).2 hx⟩
  have hGc := mem_gaugeCovariant.1 hG
  -- the normalized activity in the activity space, gauge covariant, with `N(X) ≤ 20 B e^{-κ d}`
  have hR := remainderFamily_mem_activitySpace hψi hψbi hdisj hψw hψbw hν σ hσn hne d hlegs' h0
    h𝓔
  have hEmem := adjustFamily_mem_activitySpace P
    (activitySpace_mono_read (rd' := fun _ _ _ ↦ False) (fun _ _ _ h ↦ h.elim) hR) han hloc hnorm
    hPc fun _ _ _ _ h ↦ h.elim
  have hEG : adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) ∈
      gaugeCovariant (Pi.single · 1) e sgn site near dom :=
    (hGc.remainderFamily pos hψs hψbs 𝒮 ν σ 0).adjustFamily P hgauge
  have hNx := (weightedCoeffNorm_adjustFamily_remainderFamily_le P hψi hψbi hdisj hw hψw hψbw hν
    σ hσn hne d h0 hnorm hPc hB0 hB X).1
  -- the normalization at the zero connection
  have hloc0 : ∀ S, (Pi.basisFun ℂ G).ExteriorAlgebra.repr (𝓔 X 0) S ≠ 0 → ∀ a,
      ψ a ∈ S ∨ ψb a ∈ S → a.1 ∈ sitesOver cube X := by
    intro S hS a ha
    have hsub : (S : Set G) ⊆ legs X := by
      by_contra hc
      exact hS (h𝓔.1.2.repr_eq_zero X 0 hc)
    rcases ha with ha | ha
    · exact ((hlegsψ X hX a).1).1 (hsub ha)
    · exact ((hlegsψ X hX a).2).1 (hsub ha)
  have hbal0 : ∀ a a', (Pi.basisFun ℂ G).ExteriorAlgebra.repr (𝓔 X 0) {ψ a, ψ a'} = 0 ∧
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (𝓔 X 0) {ψb a, ψb a'} = 0 := by
    intro a a'
    refine ⟨hGc.repr_eq_zero_of_sum_ne_zero he.ne' X h0 ?_,
      hGc.repr_eq_zero_of_sum_ne_zero he.ne' X h0 ?_⟩
    · by_cases haa : a = a'
      · subst haa
        simp [(hψs a).1]
      · rw [sum_pair (hψi.ne haa), (hψs a).1, (hψs a').1]
        decide
    · by_cases haa : a = a'
      · subst haa
        simp [(hψbs a).1]
      · rw [sum_pair (hψbi.ne haa), (hψbs a).1, (hψbs a').1]
        decide
  obtain ⟨h00, h0p⟩ := constCoeff_and_coeffRestrict_adjustFamily_remainderFamily hψi hψbi hdisj
    τ hτψ hτψb hτ hν.ne' σ hX hX (hne X hX) hσ2 hloc0 hbal0 (av X) (avb X) (himg X hX)
    (himgb X hX)
  -- the vacuum kernel is even
  have hCg : ∀ ζ ∈ dom, (Pi.basisFun ℂ G).ExteriorAlgebra.repr
      (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) X (-ζ)) ∅ =
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr
          (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔) X ζ) ∅ := by
    intro ζ hζ
    rw [← constCoeff_apply, ← constCoeff_apply, ← sub_eq_zero,
      constCoeff_adjustFamily_remainderFamily_sub P hPE 𝓔 X, hCc X hX ζ hζ, sub_eq_zero,
      constCoeff_apply, constCoeff_apply, repr_empty_eq_algebraMapInv,
      repr_empty_eq_algebraMapInv, algebraMapInv_map]
  subst hdom
  exact weightedCoeffNorm_map_le_of_smallPolymer_scaled hι hn hε hεbar hα hα1 he hL h160 h9 hM
    hN hR₀ hR₀N hA hC hEmem hDU hEG τ hNx h00 h0p hCg c hnear hlegs hw' hf

end Small

/-! ### The connection scaling -/

section Scale

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The block scaling of the generators** ([RN1, eq:rg-leg-scaling, eq:rg-degree-scaling]):
the substitution `S_L` sending an ordinary generator to `L⁻¹` and a pair generator to `L^{-1-α}`
times its coarse generator `σ g`, between the level-`k` weights `h_k = (e^{-1/4}, e^{-1/4+ε})`
and the level-`k+1` weights at `e_{k+1} = L^{1/2} e`, scales the generator norms by `L^{-9/8}`
and `L^{-1-α-1/8+ε/2}`: the premise `hf` of
`activityNorm_reblockFamily_adjustFamily_remainderFamily_le`. -/
theorem weightedCoeffNorm_ι_monomialSubst_scaling {G J : Type*} [Finite G] [LinearOrder G]
    [Fintype J] [LinearOrder J] (σ : G ≃ J) (τ : G → Bool) {L e α ε : ℝ} (hL : 0 < L)
    (he : 0 < e) {w : G → ℝ} (hw : ∀ g, w g = if τ g then e ^ (-1 / 4 + ε) else e ^ (-1 / 4 : ℝ))
    {w' : J → ℝ} (hw' : ∀ g, w' (σ g) = if τ g then (L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε) else
      (L ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ)) (g : G) :
    weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (monomialSubst σ
        (fun g ↦ ((if τ g then L ^ (-1 - α) else L ^ (-1 : ℝ) : ℝ) : ℂ)) (Pi.basisFun ℂ G g))) =
      (if τ g then L ^ (-1 - α - 1 / 8 + ε / 2) else L ^ (-9 / 8 : ℝ)) * w g := by
  have := Fintype.ofFinite G
  rw [monomialSubst_basisFun, map_smul, weightedCoeffNorm_smul, weightedCoeffNorm_ι_basis, hw',
    hw, Complex.norm_real, Real.norm_eq_abs]
  split_ifs
  · rw [abs_of_nonneg (Real.rpow_nonneg hL.le _), scalingFactor_pair hL he]
  · rw [abs_of_nonneg (Real.rpow_nonneg hL.le _), scalingFactor_ordinary hL he]

end Scale

/-! ### The contraction -/

section Contraction

variable {ι C V s G : Type*} [Fintype ι] [LinearOrder ι] [Fintype G] [LinearOrder G]
  [Fintype V] [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero Nu] [NeZero Nc]
  {ε α e : ℝ}

/-- **The contraction of the normalized activity** (reduction of [RN1,
prop:rg-activity-contraction], eq:rg-contraction-norm, to the properties of `img`, `f`, `near`
and `legs`): `‖𝓛 (R𝓔)^{nat}‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} B`, `c_fl = 61 c_rb`, `c_rb = c_X K₀`,
for an input activity with `‖𝓔‖_k ≤ B`. The instance at the carrier objects is
`activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le` (NormalizedContraction).

The fine polymers are wall-connected sets `𝒳` of cubes of `(ℤ/L N_c)³`, the small ones `𝒮`
(extraction and adjustment act there), the large ones with `d_M(X) ≥ L`; the class of `X` is the
set of blocks of side `L` it meets. The fine fields live on `(ℤ/n (L N_u))^ι` in the level-`k`
domain, the coarse ones on `(ℤ/L n N_u)^ι` in the level-`k+1` domain, and `𝓛` scales them by
`connectionScale`. The hypotheses on the parameters, the generators, the input activity, the
chain images and the scaling `f` are those of
`weightedCoeffNorm_map_adjustFamily_remainderFamily_le`; every small polymer has the geometry
`hnear`, `hlegs` around some centre; `κ - 1 ≥ κ₀` and `L (κ - κ₀ - 2) ≥ κ` are the rate
conditions of eq:rg-contraction-polymer-parameters. -/
theorem activityNorm_reblockFamily_adjustFamily_remainderFamily_le (hι : Fintype.card ι = 3)
    (hn : Odd n) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε ≤ α) (hα1 : α ≤ 1)
    (he : 0 < e) (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1) (hM : 0 < M) (hN : 13 * L ^ 2 * M ≤ L * Nu)
    {R₀ R' : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀)
    (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ ((L * Nu : ℕ) : ℝ))
    (hR' : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R')
    (hNu : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ Nu)
    {𝒳 𝒮 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    (hlargeL : ∀ X ∈ 𝒳, X ∉ 𝒮 → (L : ℝ) ≤ size (L * Nc) X)
    {κ : ℝ} (hκ : decay₀ + 1 ≤ κ) (hLκ : κ ≤ L * (κ - decay₀ - 2))
    {cube : V → Fin 3 → ZMod (L * Nc)} {ψ ψb : V × s → G} (hψi : Function.Injective ψ)
    (hψbi : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b) (τ : G → Bool)
    (hτψ : ∀ a, τ (ψ a) = false) (hτψb : ∀ a, τ (ψb a) = false)
    (hτ : ∀ g, τ g = false → (∃ a, ψ a = g) ∨ ∃ a, ψb a = g)
    {w : G → NNReal} {h : ℝ} (hψw : ∀ a, (w (ψ a) : ℝ) = h) (hψbw : ∀ a, (w (ψb a) : ℝ) = h)
    {sgn : G → ℤˣ} {site : G → ι → ZMod (n * (L * Nu))} (pos : V → ι → ZMod (n * (L * Nu)))
    (hψs : ∀ a, sgn (ψ a) = 1 ∧ site (ψ a) = pos a.1)
    (hψbs : ∀ a, sgn (ψb a) = -1 ∧ site (ψb a) = pos a.1)
    {ν : ℝ} (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → V → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1) (hne : ∀ X ∈ 𝒮, (sitesOver cube X).Nonempty)
    {U : Set ((LatticeLink (ι → ZMod (n * (L * Nu))) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * (L * Nu))) ι → ℂ))}
    {legs : Finset (Fin 3 → ZMod (L * Nc)) → Set G}
    {near : Finset (Fin 3 → ZMod (L * Nc)) → Set (LatticeLink (ι → ZMod (n * (L * Nu))) ι)}
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (ι → ZMod (n * (L * Nu))) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * (L * Nu))) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (h𝓔 : 𝓔 ∈ activitySpace w κ (size (L * Nc)) U (connectionDomain n (L * Nu) M R₀ α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))) legs rd)
    (hDU : connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hG : 𝓔 ∈ gaugeCovariant (Pi.single · 1) e sgn site near (connectionDomain n (L * Nu) M R₀ α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))))
    {B : ℝ} (hB0 : 0 ≤ B)
    (hB : activityNorm (fun g ↦ (w g : ℝ)) κ (size (L * Nc)) (connectionDomain n (L * Nu) M R₀ α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))) 𝓔 ≤ ENNReal.ofReal B)
    (Cc : (G → ℂ) →ₗ[ℂ] G → ℂ)
    (hCc : ∀ X ∈ 𝒮, ∀ ζ ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
      (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      𝓔 X (-ζ) = map Cc (𝓔 X ζ))
    (hlegsψ : ∀ X ∈ 𝒮, ∀ a, (ψ a ∈ legs X ↔ a.1 ∈ sitesOver cube X) ∧
      (ψb a ∈ legs X ↔ a.1 ∈ sitesOver cube X))
    {img : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (ι → ZMod (n * (L * Nu))) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * (L * Nu))) ι → ℂ) → G → G → ℂ}
    (han : ∀ X ∈ 𝒮, ∀ g g', DifferentiableOn ℂ (fun ζ ↦ img X ζ g g') U)
    (hloc : ∀ X ∈ 𝒮, ∀ ζ, ∀ g ∈ legs X, ∀ g', img X ζ g g' ≠ 0 → g' ∈ legs X)
    (hnorm : ∀ X ∈ 𝒮, ∀ ζ ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
      (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)), ∀ g,
      weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ))
        (ExteriorAlgebra.ι ℂ (img X ζ g)) ≤
        Real.exp 1 * (1 + 1 / 30) * w g)
    (hgauge : ∀ X ∈ 𝒮, ∀ lam lam' : (ι → ZMod (n * (L * Nu))) → ℝ,
      ∀ p ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ p₁ ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient (Pi.single · 1) lam l : ℂ)) →
      (∀ l ∈ near X, p₁.2 l = p.2 l - (gradient (Pi.single · 1) lam' l : ℂ)) → ∀ g,
      gaugeSubst e sgn site (lam + lam') (img X p₁ g) =
        gaugePhase e sgn site (lam + lam') g • img X p g)
    (av avb : Finset (Fin 3 → ZMod (L * Nc)) → s → G → ℂ)
    (himg : ∀ X ∈ 𝒮, ∀ v ∈ sitesOver cube X, ∀ β,
      ordinaryProj τ (img X 0 (ψ (v, β))) = σ X v • av X β)
    (himgb : ∀ X ∈ 𝒮, ∀ v ∈ sitesOver cube X, ∀ β,
      ordinaryProj τ (img X 0 (ψb (v, β))) = σ X v • avb X β)
    (hgeom : ∀ X ∈ 𝒮, ∃ c : ι → ZMod (n * (L * Nu)),
      (∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M)) ∧
        ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ n * (9 * L * M))
    {J : Type*} [Fintype J] [LinearOrder J] {w' : J → ℝ} (hw' : 0 ≤ w')
    {f : (G → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ g,
      weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤
      (if τ g then (L : ℝ) ^ (-1 - α - 1 / 8 + ε / 2) else (L : ℝ) ^ (-9 / 8 : ℝ)) * w g) :
    activityNorm w' κ (size Nc) (connectionDomain (L * n) Nu M R' α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
        (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L Nc)) f (connectionScale L n Nu)
          (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false) 𝒮 img
            (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔))) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * B) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hR₀0 : 0 ≤ R₀ := by
    have : (0 : ℝ) ≤ 4 * L * M := by positivity
    linarith
  have hw : (0 : G → ℝ) ≤ fun g ↦ (w g : ℝ) := fun g ↦ (w g).2
  have hσn : ∀ X v, ‖σ X v‖ = 1 := fun X v ↦ by rcases hσ X v with h | h <;> simp [h]
  have h0 := zero_mem_connectionDomain (ι := ι) n (L * Nu) (M := M) (R := R₀) (θ := α)
    (Real.rpow_pos_of_pos he (-3 / 4 + ε)) (Real.rpow_pos_of_pos he (-3 / 4 + 2 * ε))
    (Real.rpow_pos_of_pos he (-3 / 4 + 3 * ε)) (Real.rpow_pos_of_pos he (-1 + 2 * ε))
    (Real.rpow_pos_of_pos he (-1 + 3 * ε))
  -- the scaling of the generators inflates none
  have hf1 : ∀ g, weightedCoeffNorm (Pi.basisFun ℂ J) w'
      (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤ w g := by
    intro g
    refine (hf g).trans (mul_le_of_le_one_left (w g).2 ?_)
    split_ifs
    · exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
    · exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num)
  refine activityNorm_reblockFamily_le_contraction h𝒳 hw' hf1
    (fun ζ hζ ↦ (connectionScale_mem he (by linarith) (by linarith) hM hR₀0 hR' hNu hζ).2)
    hB0 hε.le hL hκ hLκ (fun X _ hX ζ hζ ↦ ?_) hlargeL (fun X _ hX ζ hζ ↦ ?_)
  · obtain ⟨c, hnear, hlegs⟩ := hgeom X hX
    obtain ⟨hA, hC⟩ := (connectionScale_mem he (by linarith) (by linarith) hM hR₀0 hR' hNu
      hζ).1
    exact weightedCoeffNorm_map_adjustFamily_remainderFamily_le hι hn hε hεbar hα hα1 he hL h160
      h9 hM hN hR₀ hR₀N rfl hA hC hψi hψbi hdisj τ hτψ hτψb hτ hψw hψbw pos hψs hψbs hν hσ hne h𝓔
      hDU hG hB0 hB Cc hCc hlegsψ han hloc hnorm hgauge av avb himg himgb hX c hnear hlegs hw' hf
  · exact (weightedCoeffNorm_adjustFamily_remainderFamily_le _ hψi hψbi hdisj hw hψw hψbw hν σ hσn
      hne _ h0 hnorm (fun S hS ↦ hS.1.le) hB0 hB X).2 hX ζ hζ

end Contraction

/-! ### The relative estimate -/

/-- **The second inequality of eq:rg-contraction-norm**: `L^{-1/4+3ε/2} ≤ L^{-1/4+2ε}`. -/
theorem rpow_contraction_le {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 ≤ ε) :
    L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) ≤ L ^ (-(1 / 4 : ℝ) + 2 * ε) :=
  Real.rpow_le_rpow_of_exponent_le hL (by linarith)

/-- **The relative contraction** ([RN1, eq:rg-contraction-window]): for the weights
`w_j = e_j^{1/4-7ε}` with `e_{k+1} = L^{1/2} e_k`, a contraction
`‖𝓛 E‖_{k+1} ≤ c L^{-1/4+3ε/2} ‖𝓔‖_k` with `‖𝓔‖_k ≤ w_k r` gives
`‖𝓛 E‖_{k+1} ≤ w_{k+1} c L^{-3/8+11ε/2} r`. -/
theorem le_window_of_le_contraction {x : ENNReal} {c L e ε r : ℝ} (hc : 0 ≤ c) (hL : 1 ≤ L)
    (he : 0 < e) (hε : 0 ≤ ε) (hr : 0 ≤ r)
    (hx : x ≤ ENNReal.ofReal (c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * (e ^ (1 / 4 - 7 * ε) * r))) :
    x ≤ ENNReal.ofReal ((L ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε) *
      (c * L ^ (-(3 / 8 : ℝ) + 11 * ε / 2) * r)) := by
  refine hx.trans (ENNReal.ofReal_le_ofReal ?_)
  have hL0 : 0 < L := by linarith
  have hw : (L ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε) =
      L ^ (1 / 8 - 7 * ε / 2) * e ^ (1 / 4 - 7 * ε) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hL0.le _) he.le, ← Real.rpow_mul hL0.le]
    ring_nf
  have hp : L ^ (1 / 8 - 7 * ε / 2) * L ^ (-(3 / 8 : ℝ) + 11 * ε / 2) =
      L ^ (-(1 / 4 : ℝ) + 2 * ε) := by
    rw [← Real.rpow_add hL0]
    ring_nf
  have hq := rpow_contraction_le hL hε
  have he' : 0 ≤ e ^ (1 / 4 - 7 * ε) := Real.rpow_nonneg he.le _
  calc c * L ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * (e ^ (1 / 4 - 7 * ε) * r)
      ≤ c * L ^ (-(1 / 4 : ℝ) + 2 * ε) * (e ^ (1 / 4 - 7 * ε) * r) := by
        gcongr
    _ = (L ^ (1 / 2 : ℝ) * e) ^ (1 / 4 - 7 * ε) * (c * L ^ (-(3 / 8 : ℝ) + 11 * ε / 2) * r) := by
        rw [hw, ← hp]
        ring

/-! ### Covariance of the reblocked family -/

section Covariance

variable {C C' D D' G J : Type*} [DecidableEq C'] [Fintype G] [LinearOrder G] [Fintype J]
  [LinearOrder J]

omit [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **Reblocking commutes with restriction** ([RN1, proof of prop:rg-activity-contraction]):
if the scaling intertwines the restrictions, `scale ∘ r' = r ∘ scale` (the zero external argument
with `0_L = 0`), reblocking the restricted family is restricting the reblocked family. -/
theorem reblockFamily_comp (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ))
    (r : D → D) (r' : D' → D') (h : ∀ ζ, scale (r' ζ) = r (scale ζ)) (Y : Finset C') (ζ : D') :
    reblockFamily 𝒳 cls f scale (fun X ζ ↦ E X (r ζ)) Y ζ =
      reblockFamily 𝒳 cls f scale E Y (r' ζ) := by
  simp only [reblockFamily, h]

omit [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **Lattice covariance of the reblocked family** ([RN1, proof of
prop:rg-activity-contraction]): let a coarse symmetry act on coarse polymers by an injective
`φ'`, on coarse fields by `g'`, on coarse generators by `a'`, and have a fine representative
acting on fine polymers by a bijection `φ` compatible with the classes and preserving `𝒳`, on
fine fields by `g` with `(g' ζ)_L = g ζ_L`, and on fine generators by `a` with `S_L a = a' S_L`.
If the fine family is covariant, `E(φ X; g ζ) = a E(X; ζ)` on the fine domain, so is the
reblocked family. -/
theorem reblockFamily_equiv (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D) (E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ))
    (φ : Finset C ≃ Finset C) {φ' : Finset C' → Finset C'} (hφ' : Function.Injective φ')
    (h𝒳 : ∀ X, φ X ∈ 𝒳 ↔ X ∈ 𝒳) (hcls : ∀ X, cls (φ X) = φ' (cls X)) (g : D → D)
    (g' : D' → D') (hg : ∀ ζ, scale (g' ζ) = g (scale ζ)) (a : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    (a' : (J → ℂ) →ₗ[ℂ] (J → ℂ)) (ha : f ∘ₗ a = a' ∘ₗ f) {dom : Set D} {dom' : Set D'}
    (hdom : ∀ ζ ∈ dom', scale ζ ∈ dom)
    (hE : ∀ X ∈ 𝒳, ∀ ζ ∈ dom, E (φ X) (g ζ) = map a (E X ζ)) (Y : Finset C') {ζ : D'}
    (hζ : ζ ∈ dom') :
    reblockFamily 𝒳 cls f scale E (φ' Y) (g' ζ) = map a' (reblockFamily 𝒳 cls f scale E Y ζ) := by
  simp only [reblockFamily, hg, map_sum]
  refine (Finset.sum_equiv φ (fun X ↦ ?_) (fun X hX ↦ ?_)).symm
  · simp only [mem_filter, h𝒳, hcls, hφ'.eq_iff]
  · rw [hE X (mem_filter.1 hX).1 _ (hdom ζ hζ), ← AlgHom.comp_apply, map_comp_map, ← ha,
      ← map_comp_map, AlgHom.comp_apply]

omit [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **Charge conjugation of the reblocked family** ([RN1, proof of prop:rg-activity-contraction]:
charge conjugation commutes with the real scaling factors): if the fine family is charge
conjugate for `Cg = map cg` on `dom`, the connection scaling is odd and maps `dom'` into `dom`,
and the generator scaling intertwines the charge conjugations, `f ∘ cg = cg' ∘ f`, then the
reblocked family is charge conjugate for `map cg'` on `dom'`. -/
theorem IsChargeConjugate.reblockFamily [AddCommGroup D] [AddCommGroup D']
    {cg : (G → ℂ) →ₗ[ℂ] (G → ℂ)} {cg' : (J → ℂ) →ₗ[ℂ] (J → ℂ)} {dom : Set D} {dom' : Set D'}
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsChargeConjugate cg dom E)
    (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    {scale : D' → D} (hneg : ∀ ζ, scale (-ζ) = -scale ζ) (hdom : ∀ ζ ∈ dom', scale ζ ∈ dom)
    (hf : f ∘ₗ cg = cg' ∘ₗ f) :
    IsChargeConjugate cg' dom' (reblockFamily 𝒳 cls f scale E) := by
  intro Y ζ hζ
  simp only [Extraction.reblockFamily, map_sum, hneg]
  refine sum_congr rfl fun X _ ↦ ?_
  rw [← AlgHom.comp_apply, map_comp_map, ← hf, ← map_comp_map, AlgHom.comp_apply,
    hE X _ (hdom ζ hζ)]

omit [DecidableEq C'] [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **The connection scaling is odd**: `(-ζ)_L = -ζ_L`, the premise `hneg` of
`IsChargeConjugate.reblockFamily`. -/
theorem connectionScale_neg {ι : Type*} [LinearOrder ι] (L n N' : ℕ)
    (ζ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) ×
      (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ)) :
    connectionScale L n N' (-ζ) = -connectionScale L n N' ζ := by
  simp only [connectionScale, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, mul_neg, Prod.neg_mk]
  rfl

variable {T T' ι ι' : Type*} [AddCommGroup T] [AddCommGroup T']

omit [Fintype G] [LinearOrder G] [Fintype J] [LinearOrder J] in
/-- **Gauge covariance of the reblocked family** ([RN1, proof of prop:rg-activity-contraction]):
let `λ ↦ λ_L` (`Λ`, additive) give the fine representative of a coarse real gauge, so that a
coarse gauge transformation near the class `Y` of a fine polymer `X` scales to the fine gauge
transformation by `λ_L` near `X` (`hgrad`), and let the scaling intertwine the gauge
automorphisms, `S_L G_{λ_L} = G_λ S_L` (`hf`). Then the gauge covariance of the fine family passes
to the reblocked family. -/
theorem IsGaugeCovariant.reblockFamily {e : ι → T} {e' : ι' → T'} {q q' : ℝ} {sgn : G → ℤˣ}
    {sgn' : J → ℤˣ} {site : G → T} {site' : J → T'} {near : Finset C → Set (LatticeLink T ι)}
    {near' : Finset C' → Set (LatticeLink T' ι')}
    {dom : Set ((LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ))}
    {dom' : Set ((LatticeLink T' ι' → ℂ) × (LatticeLink T' ι' → ℂ))}
    {E : Finset C → (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : IsGaugeCovariant e q sgn site near dom E) (𝒳 : Finset (Finset C))
    (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    {scale : (LatticeLink T' ι' → ℂ) × (LatticeLink T' ι' → ℂ) →
      (LatticeLink T ι → ℂ) × (LatticeLink T ι → ℂ)}
    (hdom : ∀ ζ ∈ dom', scale ζ ∈ dom) (Λ : (T' → ℝ) →+ (T → ℝ))
    (hgrad : ∀ X ∈ 𝒳, ∀ (lam lam' : T' → ℝ) (p p₁ : (LatticeLink T' ι' → ℂ) ×
      (LatticeLink T' ι' → ℂ)),
      (∀ l ∈ near' (cls X), p₁.1 l = p.1 l - (gradient e' lam l : ℂ)) →
      (∀ l ∈ near' (cls X), p₁.2 l = p.2 l - (gradient e' lam' l : ℂ)) →
      (∀ l ∈ near X, (scale p₁).1 l = (scale p).1 l - (gradient e (Λ lam) l : ℂ)) ∧
        ∀ l ∈ near X, (scale p₁).2 l = (scale p).2 l - (gradient e (Λ lam') l : ℂ))
    (hf : ∀ lam, f ∘ₗ gaugeSubst q sgn site (Λ lam) = gaugeSubst q' sgn' site' lam ∘ₗ f) :
    IsGaugeCovariant e' q' sgn' site' near' dom' (reblockFamily 𝒳 cls f scale E) := by
  intro Y lam lam' p hp p₁ hp₁ h₁ h₂
  simp only [Extraction.reblockFamily, map_sum]
  refine sum_congr rfl fun X hX ↦ ?_
  obtain ⟨hX𝒳, rfl⟩ := mem_filter.1 hX
  obtain ⟨h₁', h₂'⟩ := hgrad X hX𝒳 lam lam' p p₁ h₁ h₂
  rw [← AlgHom.comp_apply, map_comp_map, ← hf, ← map_comp_map, AlgHom.comp_apply, map_add,
    hE X (Λ lam) (Λ lam') _ (hdom p hp) _ (hdom p₁ hp₁) h₁' h₂']

omit [Fintype G] [LinearOrder G] in
/-- **Gauge phases under the change of scale**: the gauge `c λ ∘ s⁻¹` at the charge `q` has the
phases of `λ` at the charge `c q` and the sites `s⁻¹ ∘ site`. With `c = L^{1/2}`,
`s = siteCast`, this is `G_{λ_L} = G_λ` for `e_{k+1} = L^{1/2} e_k` (the witness of `hf` of
`IsGaugeCovariant.reblockFamily` for the identity substitution). -/
theorem gaugeSubst_rescale {T T' : Type*} (q c : ℝ) (sgn : G → ℤˣ) (site : G → T)
    (s : T' ≃ T) (lam : T' → ℝ) :
    gaugeSubst q sgn site (c • (lam ∘ s.symm)) = gaugeSubst (c * q) sgn (s.symm ∘ site) lam := by
  simp only [gaugeSubst]
  congr 1
  funext g
  simp only [gaugePhase, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
  push_cast
  ring_nf

/-- **Gauge transformations under the connection scaling** ([RN1, proof of
prop:rg-activity-contraction]: every fine bond near `X` scales to a bond near `Y`): if
`A₁ = A - ∇λ` at the coarse link read at the fine link `l`, then
`(A₁)_L = A_L - ∇λ_L` at `l`, with `λ_L = L^{1/2} λ ∘ siteCast⁻¹`. -/
theorem connectionScale_gradient {ι : Type*} [LinearOrder ι] {L n N' : ℕ}
    (ζ ζ₁ : (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ) ×
      (LatticeLink (ι → ZMod (L * n * N')) ι → ℂ))
    (lam : (ι → ZMod (L * n * N')) → ℝ) (l : LatticeLink (ι → ZMod (n * (L * N'))) ι)
    (h₁ : ζ₁.1 ((LatticeLink.congr (siteCast (by ring)) (Equiv.refl ι)).symm l) =
      ζ.1 ((LatticeLink.congr (siteCast (by ring)) (Equiv.refl ι)).symm l) -
        (gradient (Pi.single · 1) lam
          ((LatticeLink.congr (siteCast (by ring)) (Equiv.refl ι)).symm l) : ℂ)) :
    (connectionScale L n N' ζ₁).1 l = (connectionScale L n N' ζ).1 l -
      (gradient (Pi.single · 1) (((L : ℝ) ^ (1 / 2 : ℝ)) •
        (lam ∘ (siteCast (by ring : L * n * N' = n * (L * N'))).symm)) l : ℂ) := by
  simp only [connectionScale, h₁, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul,
    gradient_comp_siteCast_symm]
  push_cast
  ring

end Covariance

end AbelianGauge.Extraction
