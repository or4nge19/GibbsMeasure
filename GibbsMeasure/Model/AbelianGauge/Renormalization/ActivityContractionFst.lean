/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerContractionFst
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityContraction

/-!
# The contraction of the normalized activity on the one-connection space

[RN1, prop:rg-activity-contraction] (QED3.tex 31a47c5 l.10013–10038, eq:rg-contraction-norm) is
printed for `𝓔 ∈ K_k^{x,ℂ}`; the flow uses it on the one-connection spaces `K_k`
(eq:rgfl-window-estimates l.13552–13579), through "Restriction to the zero external argument
commutes with the map" (l.10034–10035), "the spaces `K_k^ℂ, K_k` without the second connection
argument have the same definitions" (l.8673–8678) and "These are the corresponding maps proved
earlier" (l.13546). Those sentences cover the restrictions of pair activities only. READING:
the contraction on `K_k` is the pair proof at one connection. This file is its norm half in
the generic form of ActivityContraction, under the gauge requirement at zero second gauge
(`IsGaugeCovariantFst`), which the first-connection lift of a member of `K_k` has (OWED: the lift
lemma; compiled as `IsGaugeCovariantSingle.isGaugeCovariantFst_extendFamily_fst`,
ChamberContractionFst, not yet reviewed):

* `weightedCoeffNorm_map_adjustFamily_remainderFamily_le_fst`: the small polymers at `(𝒜_L, 0)`;
* `activityNorm_reblockFamily_adjustFamily_remainderFamily_apply_zero_le`: the one-connection
  family `Y, 𝒜 ↦ 𝓛 (R𝓔)^{nat}(Y; 𝒜, 0)` on `R̃_{k+1}` has `‖·‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} B`,
  `c_fl = 61 c_rb`, the printed constant.

The instance at the chamber objects and the clauses of `K_{k+1}` (holomorphy, locality, gauge,
charge, lattice, balance) are not stated here.

## References

* RN1 (*The renormalization step*), now §RG of `QED3.tex` (31a47c5),
  prop:rg-activity-contraction and its proof; §RGFL, eq:rgfl-window-estimates.
-/

@[expose] public section

noncomputable section

open Set Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer
  EuclideanSpace

namespace AbelianGauge.Extraction

variable {M : ℕ}

section Small

variable {ι C G V s : Type*} [Fintype ι] [LinearOrder ι] [Fintype G] [LinearOrder G]
  [DecidableEq C] [Fintype V] [Fintype s] {n N L M : ℕ} [NeZero n] [NeZero N] {ε α e : ℝ}

/-- **The contraction of a small polymer of `(R𝓔)^{nat}` at `𝒞_L = 0`**
(`weightedCoeffNorm_map_adjustFamily_remainderFamily_le` under the gauge requirement at zero second
gauge, `IsGaugeCovariantFst`, for the input activity and for the chain images; [RN1,
eq:rg-small-polymer-contraction] with eq:rg-adjusted-polymer-bound, at one connection): for the
scaled pair `(𝒜_L, 0)` of a small polymer `X` with the geometry `hnear`, `hlegs`, and every
substitution `f` scaling ordinary generators by `L^{-9/8}` and pair generators by
`L^{-1-α-1/8+ε/2}`, `‖f E(X; 𝒜_L, 0)‖ ≤ 3 L^{-13/4+3ε/2} · 20 B e^{-κ d(X)}`,
`E = (R𝓔)^{nat}`. The proof is the pair proof: balance at the zero connection and preservation by
the extraction and the adjustment hold at zero second gauge
(`IsGaugeCovariantFst.repr_eq_zero_of_sum_ne_zero`, `.remainderFamily`, `.adjustFamily`), and the
small-polymer estimate is `weightedCoeffNorm_map_le_of_smallPolymer_scaled_fst`. -/
theorem weightedCoeffNorm_map_adjustFamily_remainderFamily_le_fst (hι : Fintype.card ι = 3)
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
      ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε))) (hCL : CL = 0)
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
    (hG : IsGaugeCovariantFst (Pi.single · 1) e sgn site near dom 𝓔) {B : ℝ} (hB0 : 0 ≤ B)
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
    (hgauge : ∀ X ∈ 𝒮, ∀ lam : (ι → ZMod (n * N)) → ℝ, ∀ p ∈ dom, ∀ p₁ ∈ dom,
      (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient (Pi.single · 1) lam l : ℂ)) →
      (∀ l ∈ near X, p₁.2 l = p.2 l) → ∀ g,
      gaugeSubst e sgn site lam (img X p₁ g) = gaugePhase e sgn site lam g • img X p g)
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
  -- the normalized activity in the activity space, gauge covariant, with `N(X) ≤ 20 B e^{-κ d}`
  have hR := remainderFamily_mem_activitySpace hψi hψbi hdisj hψw hψbw hν σ hσn hne d hlegs' h0
    h𝓔
  have hEmem := adjustFamily_mem_activitySpace P
    (activitySpace_mono_read (rd' := fun _ _ _ ↦ False) (fun _ _ _ h ↦ h.elim) hR) han hloc hnorm
    hPc fun _ _ _ _ h ↦ h.elim
  have hEG : IsGaugeCovariantFst (Pi.single · 1) e sgn site near dom
      (adjustFamily P 𝒮 img (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔)) :=
    (hG.remainderFamily pos hψs hψbs 𝒮 ν σ 0).adjustFamily P hgauge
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
    refine ⟨hG.repr_eq_zero_of_sum_ne_zero he.ne' X h0 ?_,
      hG.repr_eq_zero_of_sum_ne_zero he.ne' X h0 ?_⟩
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
  exact weightedCoeffNorm_map_le_of_smallPolymer_scaled_fst hι hn hε hεbar hα hα1 he hL h160 h9
    hM hN hR₀ hR₀N hA hC hCL hEmem hDU hEG τ hNx h00 h0p hCg c hnear hlegs hw' hf

end Small

section Contraction

variable {ι C V s G : Type*} [Fintype ι] [LinearOrder ι] [Fintype G] [LinearOrder G]
  [Fintype V] [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero Nu] [NeZero Nc]
  {ε α e : ℝ}

/-- **The contraction of the normalized activity on the one-connection space** (the one-connection
twin of `activityNorm_reblockFamily_adjustFamily_remainderFamily_le`; [RN1,
prop:rg-activity-contraction], eq:rg-contraction-norm, QED3.tex 31a47c5 l.10013–10033, at one
connection: READING, the print states it on `K_k^{x,ℂ}` and passes to `K_k` through
l.10034–10035, l.8673–8678, l.13546): under the hypotheses of the pair statement with the gauge
requirement at zero second gauge (`IsGaugeCovariantFst`) for the input activity and for the chain
images, the one-connection family `Y, 𝒜 ↦ 𝓛 (R𝓔)^{nat}(Y; 𝒜, 0)` on the next gauge domain
`R̃_{k+1}` has `‖·‖_{k+1} ≤ c_fl L^{-1/4+3ε/2} B`, `c_fl = 61 c_rb`, for `‖𝓔‖_k ≤ B`. The proof is
the pair proof on the slice `𝒞 = 0` (`activityNorm_reblockFamily_le_contraction` with the scaling
`𝒜 ↦ (𝒜, 0)_L`, `connectionScale_fst_zero`).

Label RV118-d. "READING / OPEN (ruling 36 item 3); GENERIC FORM, NORM HALF ONLY. QED3.tex 31a47c5
eq:rg-contraction-norm l.10025–10030, first inequality, at one connection: for a pair family with
the gauge requirement at zero second gauge, the family Y, 𝒜 ↦ 𝓛(R𝓔)^nat(Y; 𝒜, 0) on R̃_{k+1} has
norm at most c_fl L^{−1/4+3ε/2} B, c_fl = 61 c_X K_pol (l.10029, l.21803–21804). The print states
the proposition on K_k^{x,ℂ} only. NOT HERE: the chamber objects (generators, chain images, small
polymers, the passage from the radius L M to 4 L M + 7), the lift lemma, the clauses of K_{k+1}
(holomorphy, locality, gauge, charge, lattice, balance, reality), linearity,
eq:rg-contraction-window. WITNESS: every compiled instance satisfies the full pair clause, where
the bound follows from the pair statement by restriction; the instance that is new, the
first-connection lift of a member of K_k, is OWED."

NOT COUNTED as the contraction on `K_k`: the norm half only, in generic form (the label's
NOT HERE list is not stated). -/
theorem activityNorm_reblockFamily_adjustFamily_remainderFamily_apply_zero_le
    (hι : Fintype.card ι = 3)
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
    (hG : IsGaugeCovariantFst (Pi.single · 1) e sgn site near (connectionDomain n (L * Nu) M R₀ α
      (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε))
      (e ^ (-1 + 3 * ε))) 𝓔)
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
    (hgauge : ∀ X ∈ 𝒮, ∀ lam : (ι → ZMod (n * (L * Nu))) → ℝ,
      ∀ p ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      ∀ p₁ ∈ connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      (∀ l ∈ near X, p₁.1 l = p.1 l - (gradient (Pi.single · 1) lam l : ℂ)) →
      (∀ l ∈ near X, p₁.2 l = p.2 l) → ∀ g,
      gaugeSubst e sgn site lam (img X p₁ g) = gaugePhase e sgn site lam g • img X p g)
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
    activityNorm w' κ (size Nc) (gaugeDomain (L * n) Nu M R' α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε)))
        (fun Y A ↦ reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L Nc)) f (connectionScale L n Nu)
          (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false) 𝒮 img
            (remainderFamily cube ψ ψb 𝒮 ν σ 0 𝓔)) Y (A, 0)) ≤
      ENNReal.ofReal (61 * (sizeConst * count₀) * (L : ℝ) ^ (-(1 / 4 : ℝ) + 3 * ε / 2) * B) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hR₀0 : 0 ≤ R₀ := by
    have : (0 : ℝ) ≤ 4 * L * M := by positivity
    linarith
  have hw : (0 : G → ℝ) ≤ fun g ↦ (w g : ℝ) := fun g ↦ (w g).2
  have hσn : ∀ X v, ‖σ X v‖ = 1 := fun X v ↦ by rcases hσ X v with h | h <;> simp [h]
  have hLe : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
    mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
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
  -- the pairs `(A, 0)` of the next domain
  have hz : ∀ A ∈ gaugeDomain (ι := ι) (L * n) Nu M R' α
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
      (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε)),
      ((A, 0) : (LatticeLink (ι → ZMod (L * n * Nu)) ι → ℂ) ×
        (LatticeLink (ι → ZMod (L * n * Nu)) ι → ℂ)) ∈ connectionDomain (L * n) Nu M R' α
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε)) (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)) :=
    fun A hA ↦ ⟨hA, (zero_mem_connectionDomain (ι := ι) (L * n) Nu (M := M) (R := R') (θ := α)
      (Real.rpow_pos_of_pos hLe (-3 / 4 + ε)) (Real.rpow_pos_of_pos hLe (-3 / 4 + 2 * ε))
      (Real.rpow_pos_of_pos hLe (-3 / 4 + 3 * ε)) (Real.rpow_pos_of_pos hLe (-1 + 2 * ε))
      (Real.rpow_pos_of_pos hLe (-1 + 3 * ε))).2⟩
  refine activityNorm_reblockFamily_le_contraction (scale := fun A ↦ connectionScale L n Nu (A, 0))
    h𝒳 hw' hf1
    (fun A hA ↦ (connectionScale_mem he (by linarith) (by linarith) hM hR₀0 hR' hNu (hz A hA)).2)
    hB0 hε.le hL hκ hLκ (fun X _ hX A hA ↦ ?_) hlargeL (fun X _ hX ζ hζ ↦ ?_)
  · obtain ⟨c, hnear, hlegs⟩ := hgeom X hX
    obtain ⟨hA', hC⟩ := (connectionScale_mem he (by linarith) (by linarith) hM hR₀0 hR' hNu
      (hz A hA)).1
    exact weightedCoeffNorm_map_adjustFamily_remainderFamily_le_fst hι hn hε hεbar hα hα1 he hL
      h160 h9 hM hN hR₀ hR₀N rfl hA' hC (congrArg Prod.snd (connectionScale_fst_zero L n Nu (A, 0)))
      hψi hψbi hdisj τ hτψ hτψb hτ hψw hψbw pos hψs hψbs hν hσ hne h𝓔
      hDU hG hB0 hB Cc hCc hlegsψ han hloc hnorm hgauge av avb himg himgb hX c hnear hlegs hw' hf
  · exact (weightedCoeffNorm_adjustFamily_remainderFamily_le _ hψi hψbi hdisj hw hψw hψbw hν σ hσn
      hne _ h0 hnorm (fun S hS ↦ hS.1.le) hB0 hB X).2 hX ζ hζ

end Contraction

end AbelianGauge.Extraction
