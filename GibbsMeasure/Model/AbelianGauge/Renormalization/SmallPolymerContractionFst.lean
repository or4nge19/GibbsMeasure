/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ActivityGaugeFst
public import GibbsMeasure.Model.AbelianGauge.Renormalization.SmallPolymerContraction

/-!
# The contraction of a small polymer at one connection

The per-polymer estimate in the proof of [RN1, prop:rg-activity-contraction] (QED3.tex 31a47c5
l.10040–10140) under the gauge requirement at zero second gauge (`IsGaugeCovariantFst`), the
hypothesis of the one-connection twin of the proposition (the print states it on `K_k^{x,ℂ}` and
passes to `K_k` through l.10034–10035, l.8673–8678, l.13546; READING: the pair proof read at one
connection). Each statement is the pair statement of SmallPolymerContraction, ActivityGauge with
`IsGaugeCovariant` replaced by `IsGaugeCovariantFst`; the only place where the pair proof moves the
second connection, the constant `𝒦₂` of the representative `𝒞^b`, is taken zero (`K₂ᴿ = K₂ᴵ = 0`),
which `exists_smallPolymerRepresentative_premises` supplies at `𝒞_L = 0`.

* `norm_repr_le_of_mem_activitySpace_fst`, `repr_empty_eq_of_mem_activitySpace_fst`: RNM1
  Proposition 5.2 on `R̃_k × 𝔛_k`;
* `weightedCoeffNorm_map_le_of_smallPolymer_fst`: the Cauchy gains of a small polymer;
* `weightedCoeffNorm_map_le_of_smallPolymer_scaled_fst`: with Proposition 5.1 at the scaled pair
  `(𝒜_L, 0)`, `‖f E(X; 𝒜_L, 0)‖ ≤ 3 L^{-13/4+3ε/2} N` (eq:rg-small-polymer-contraction).

## References

* RN1 (*The renormalization step*), now §RG of `QED3.tex` (31a47c5),
  prop:rg-small-polymer-kernel-comparison, prop:rg-activity-contraction and its proof.
-/

@[expose] public section

noncomputable section

open Set Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian Metric

namespace AbelianGauge.Extraction

variable {M : ℕ}

section Polymer

variable {C G ι : Type*} [Fintype G] [LinearOrder G] [Fintype ι] [LinearOrder ι]
  {n N : ℕ} [NeZero n] [NeZero N]

/-- **RNM1 Proposition 5.2 on the connection domain at zero second gauge**
(`norm_repr_le_of_mem_activitySpace` under `IsGaugeCovariantFst`, with `K₂ᴿ = K₂ᴵ = 0` and the
second connection `𝒞_L = 𝒞^b` on the bonds read near `X`): for `E` in the activity space over
`R̃_k × 𝔛_k`, `|E_S(X; 𝒜_L, 𝒞_L)| ≤ e^{2 #S} |E_S(X; 𝒜^b, 𝒞^b)|`. -/
theorem norm_repr_le_of_mem_activitySpace_fst (hn : Odd n)
    {R θ θ₁ θ₂ θ₃ t₁ t₂ s₁ s₂ a₂ a₃ c₂ κ : ℝ}
    (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N) {w : G → NNReal} {d : Finset C → ℝ}
    {U : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    {legs : Finset C → Set G} {q : ℝ} {sgn : G → ℤˣ} {site : G → ι → ZMod (n * N)}
    {near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)}
    {E : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (hE : E ∈ activitySpace w κ d U (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) legs rd)
    (hDU : connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ ⊆ U)
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near
      (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) E)
    {X : Finset C} {c : ι → ZMod (n * N)} {r : ℕ} (hr : 2 * (r + 1) ≤ n * N)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsLocallyGaugeRegular n N M R θ s₁ a₂ a₃ Ab) (hC : IsDifferenceBounded n s₂ c₂ Cb)
    (ha₂ : a₂ < θ₂) (ha₃ : a₃ < θ₃) (hc₂ : c₂ < t₂)
    {K : Fin 4 → ι → ℝ} (hK2 : K 2 = 0) (hK3 : K 3 = 0)
    (hK₁ : ∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) < θ₁ - s₁)
    (hK₂ : ∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) < t₁ - s₂)
    (hleg₁ : ∀ g ∈ legs X, |q * legReading K c (site g) 1| ≤ 1)
    (hleg₃ : ∀ g ∈ legs X, |q * legReading K c (site g) 3| ≤ 1)
    {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {lam : (ι → ZMod (n * N)) → ℝ}
    (hL : (AL, CL) ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) = CL l) (S : Finset G) :
    ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) S‖ ≤
      Real.exp (2 * S.card) * ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) S‖ := by
  have hline : ∀ z ∈ univ.pi kernelComparisonDomain,
      shiftLine Ab Cb K z ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := fun z hz ↦
    shiftLine_mem_connectionDomain hn hR hA hC ha₂ ha₃ hc₂ hK₁ hK₂ hz
  have hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈
        connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
    rw [← shiftLine_one_I]
    exact hline _ one_I_mem_kernelComparisonDomain
  exact IsGaugeCovariantFst.norm_repr_le_of_gauge (mem_activitySpace.1 hE).1.1
    (mem_activitySpace.1 hE).1.2 hG hK2 hK3 hr hnear (fun z hz ↦ hDU (hline z hz))
    (fun x hx ↦ hline _ fun j _ ↦ ofReal_mem_kernelComparisonDomain j (x j) (hx j)) hleg₁ hleg₃
    hL hK h₁ h₂ S

/-- **The vacuum kernels are equal on `R̃_k × 𝔛_k` at zero second gauge**
(`repr_empty_eq_of_mem_activitySpace` under `IsGaugeCovariantFst`, `K₂ᴿ = K₂ᴵ = 0`, `𝒞_L = 𝒞^b`
near `X`): `E_∅(X; 𝒜_L, 𝒞_L) = E_∅(X; 𝒜^b, 𝒞^b)`. -/
theorem repr_empty_eq_of_mem_activitySpace_fst (hn : Odd n)
    {R θ θ₁ θ₂ θ₃ t₁ t₂ s₁ s₂ a₂ a₃ c₂ κ : ℝ}
    (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N) {w : G → NNReal} {d : Finset C → ℝ}
    {U : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    {legs : Finset C → Set G} {q : ℝ} {sgn : G → ℤˣ} {site : G → ι → ZMod (n * N)}
    {near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)}
    {E : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (hE : E ∈ activitySpace w κ d U (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) legs rd)
    (hDU : connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ ⊆ U)
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near
      (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) E)
    {X : Finset C} {c : ι → ZMod (n * N)} {r : ℕ} (hr : 2 * (r + 1) ≤ n * N)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsLocallyGaugeRegular n N M R θ s₁ a₂ a₃ Ab) (hC : IsDifferenceBounded n s₂ c₂ Cb)
    (ha₂ : a₂ < θ₂) (ha₃ : a₃ < θ₃) (hc₂ : c₂ < t₂)
    {K : Fin 4 → ι → ℝ} (hK2 : K 2 = 0) (hK3 : K 3 = 0)
    (hK₁ : ∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) < θ₁ - s₁)
    (hK₂ : ∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) < t₁ - s₂)
    {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {lam : (ι → ZMod (n * N)) → ℝ}
    (hL : (AL, CL) ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) = CL l) :
    (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (Ab, Cb)) ∅ := by
  have hline : ∀ z ∈ univ.pi kernelComparisonDomain,
      shiftLine Ab Cb K z ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := fun z hz ↦
    shiftLine_mem_connectionDomain hn hR hA hC ha₂ ha₃ hc₂ hK₁ hK₂ hz
  have hK : ((fun l ↦ Ab l + (K 0 l.dir + Complex.I * K 1 l.dir)),
      fun l ↦ Cb l + (K 2 l.dir + Complex.I * K 3 l.dir)) ∈
        connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
    rw [← shiftLine_one_I]
    exact hline _ one_I_mem_kernelComparisonDomain
  exact IsGaugeCovariantFst.repr_empty_eq_of_gauge (mem_activitySpace.1 hE).1.1 hG hK2 hK3 hr hnear
    (fun z hz ↦ hDU (hline z hz))
    (fun x hx ↦ hline _ fun j _ ↦ ofReal_mem_kernelComparisonDomain j (x j) (hx j)) hL hK h₁ h₂

/-- **The contraction of a small polymer at zero second gauge**
(`weightedCoeffNorm_map_le_of_smallPolymer` under `IsGaugeCovariantFst`, with `K₂ᴿ = K₂ᴵ = 0` and
`𝒞_L = 𝒞^b` near `X`; [RN1, proof of prop:rg-activity-contraction], eq:rg-vacuum-cauchy-gain,
eq:rg-quadratic-cauchy-gain, eq:rg-small-polymer-contraction): for every substitution `f` scaling
ordinary generators by `L^{-9/8}` and pair generators by `L^{-1-α-1/8+ε/2}`,
`‖f E(X; 𝒜_L, 𝒞_L)‖ ≤ N / R_d² + L^{-9/4} e⁴ (2 N / R_d) + L^{-13/4+3ε/2} N`. The proof is that
of the pair statement: the gauge requirement enters only at `λ' = 0`. -/
theorem weightedCoeffNorm_map_le_of_smallPolymer_fst (hn : Odd n)
    {R θ θ₁ θ₂ θ₃ t₁ t₂ s₁ s₂ a₂ a₃ c₂ κ : ℝ} (hR : 2 * ((M / 2 : ℕ) + R + 1) ≤ N)
    {w : G → NNReal}
    {d : Finset C → ℝ}
    {U : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    {legs : Finset C → Set G} {q : ℝ} (hq : q ≠ 0) {sgn : G → ℤˣ}
    {site : G → ι → ZMod (n * N)} {near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)}
    {E : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (hE : E ∈ activitySpace w κ d U (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) legs rd)
    (hDU : connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ ⊆ U)
    (hG : IsGaugeCovariantFst (Pi.single · 1) q sgn site near
      (connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) E)
    (τ : G → Bool) {X : Finset C} {Nx : ℝ}
    (hN : ∀ ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂,
      weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ)) (E X ζ) ≤ Nx)
    (h00 : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X 0) ∅ = 0)
    (h0p : coeffRestrict (Pi.basisFun ℂ G) (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false)
      (E X 0) = 0)
    (hCg : ∀ ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂,
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (-ζ)) ∅ =
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) ∅)
    {c : ι → ZMod (n * N)} {r : ℕ} (hr : 2 * (r + 1) ≤ n * N)
    (hnear : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ r)
    {Ab Cb : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsLocallyGaugeRegular n N M R θ s₁ a₂ a₃ Ab) (hC : IsDifferenceBounded n s₂ c₂ Cb)
    (ha₂ : a₂ < θ₂) (ha₃ : a₃ < θ₃) (hc₂ : c₂ < t₂)
    {K : Fin 4 → ι → ℝ} (hK2 : K 2 = 0) (hK3 : K 3 = 0)
    (hK₁ : ∀ μ, (n : ℝ) * (2 * (|K 0 μ| + |K 1 μ|)) < θ₁ - s₁)
    (hK₂ : ∀ μ, (n : ℝ) * (2 * (|K 2 μ| + |K 3 μ|)) < t₁ - s₂)
    (hleg₁ : ∀ g ∈ legs X, |q * legReading K c (site g) 1| ≤ 1)
    (hleg₃ : ∀ g ∈ legs X, |q * legReading K c (site g) 3| ≤ 1)
    {Rd : ℝ} (hRd : 1 < Rd)
    (hdisk : ∀ t : ℂ, ‖t‖ < Rd → (t • Ab, t • Cb) ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂)
    {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ} {lam : (ι → ZMod (n * N)) → ℝ}
    (hL : (AL, CL) ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂)
    (h₁ : ∀ l ∈ near X, Ab l + (K 0 l.dir + Complex.I * K 1 l.dir) =
      AL l - (gradient (Pi.single · 1) lam l : ℂ))
    (h₂ : ∀ l ∈ near X, Cb l + (K 2 l.dir + Complex.I * K 3 l.dir) = CL l)
    {J : Type*} [Fintype J] [LinearOrder J] {w' : J → ℝ} (hw' : 0 ≤ w')
    {f : (G → ℂ) →ₗ[ℂ] (J → ℂ)} {L α ε : ℝ} (hL1 : 1 ≤ L) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 200)
    (hα : 1 - ε ≤ α)
    (hf : ∀ g,
      weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤
      (if τ g then L ^ (-1 - α - 1 / 8 + ε / 2) else L ^ (-9 / 8 : ℝ)) * w g) :
    weightedCoeffNorm (Pi.basisFun ℂ J) w' (map f (E X (AL, CL))) ≤
      Nx / Rd ^ 2 + L ^ (-9 / 4 : ℝ) * (Real.exp 4 * (2 * Nx / Rd)) +
        L ^ (-(13 / 4 - 3 * ε / 2)) * Nx := by
  set dom := connectionDomain (ι := ι) n N M R θ θ₁ θ₂ θ₃ t₁ t₂ with hdom
  set P : Finset G → Prop := fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false with hP
  set F : ℂ → ExteriorAlgebra ℂ (G → ℂ) := fun t ↦ E X (t • Ab, t • Cb) with hFdef
  have hL0 : 0 < L := by linarith
  have hw : (0 : G → ℝ) ≤ fun g ↦ (w g : ℝ) := fun g ↦ (w g).2
  have hmaps : ∀ t ∈ ball (0 : ℂ) Rd, (t • Ab, t • Cb) ∈ dom := fun t ht ↦
    hdisk t (mem_ball_zero_iff.1 ht)
  have hF : ∀ S, DifferentiableOn ℂ
      (fun t ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (F t) S) (ball 0 Rd) := by
    intro S
    have hlin : Differentiable ℂ (fun t : ℂ ↦ (t • Ab, t • Cb)) :=
      (differentiable_id.smul_const Ab).prodMk (differentiable_id.smul_const Cb)
    exact ((mem_activitySpace.1 hE).1.1 X S).comp hlin.differentiableOn
      (fun t ht ↦ hDU (hmaps t ht))
  have hK : ∀ t ∈ ball (0 : ℂ) Rd,
      weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ)) (F t) ≤ Nx := fun t ht ↦
    hN _ (hmaps t ht)
  have hF0 : F 0 = E X 0 := by simp only [hFdef, zero_smul, Prod.mk_zero_zero]
  have hF1 : F 1 = E X (Ab, Cb) := by simp only [hFdef, one_smul]
  have heven : ∀ t ∈ ball (0 : ℂ) Rd, (Pi.basisFun ℂ G).ExteriorAlgebra.repr (F (-t)) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (F t) ∅ := by
    intro t ht
    have h := hCg _ (hmaps t ht)
    simpa only [hFdef, neg_smul, Prod.neg_mk] using h
  have hx0 : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) ∅ =
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (F 1) ∅ := by
    rw [hF1]
    exact repr_empty_eq_of_mem_activitySpace_fst hn hR hE hDU hG hr hnear hA hC ha₂ ha₃ hc₂ hK2 hK3
      hK₁ hK₂
      hL h₁ h₂
  have hxp : ∀ S, P S → ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (AL, CL)) S‖ ≤
      Real.exp 4 * ‖(Pi.basisFun ℂ G).ExteriorAlgebra.repr (F 1) S‖ := by
    intro S hS
    have h := norm_repr_le_of_mem_activitySpace_fst hn hR hE hDU hG hr hnear hA hC ha₂ ha₃ hc₂
      hK2 hK3 hK₁
      hK₂ hleg₁ hleg₃ hL h₁ h₂ S
    rw [hS.1] at h
    rw [hF1]
    convert h using 3
    norm_num
  have hcard (S : Finset G) : (S.filter (τ · = false)).card + (S.filter (τ · = true)).card =
      S.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := S) (fun g ↦ τ g = false)]
    congr 2
    exact Finset.filter_congr fun g _ ↦ by simp
  refine weightedCoeffNorm_map_le_of_cauchyGain (Pi.basisFun ℂ G) hw hw'
    (v := fun g ↦ (if τ g then L ^ (-1 - α - 1 / 8 + ε / 2) else L ^ (-9 / 8 : ℝ)) * w g)
    (fun g ↦ hf g) P (by simp [hP]) hRd hF hK (hF0 ▸ h00) heven (hF0 ▸ h0p) hx0
    (Real.exp_pos 4).le hxp (hN _ hL) (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _)
    (fun S hS ↦ ?_) (fun S hS0 hSP hS ↦ ?_)
  · rw [prod_mul_distrib, prod_congr rfl fun g hg ↦
      (show (if τ g = true then L ^ (-1 - α - 1 / 8 + ε / 2) else L ^ (-9 / 8 : ℝ)) =
        L ^ (-9 / 8 : ℝ) by simp [hS.2 g hg]),
      prod_const, hS.1, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
    norm_num
  · rw [prod_mul_distrib, prod_scalingFactor_eq τ hL0 α ε S]
    refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg ?_))
      (prod_nonneg fun g _ ↦ (w g).2)
    have hbal : ∑ g ∈ S, (sgn g : ℤ) = 0 := by
      by_contra hne
      exact hS ((hG.repr_eq_zero_of_sum_ne_zero hq X hL hne))
    have hev := even_card_of_sum_units_eq_zero sgn hbal
    rw [← hcard S] at hev
    refine le_scalingExponent hε hε' hα hev ?_ fun h2 ↦ hSP ⟨?_, fun g hg ↦ ?_⟩
    · rw [hcard S]
      exact fun h ↦ hS0 (Finset.card_eq_zero.1 h)
    · rw [← hcard S, h2.1, h2.2]
    · by_contra hτ
      have hmem : g ∈ S.filter (τ · = true) := mem_filter.2 ⟨hg, by simpa using hτ⟩
      rw [Finset.card_eq_zero.1 h2.2] at hmem
      exact absurd hmem (Finset.notMem_empty g)

end Polymer

section Scaled

variable {ι C G : Type*} [Fintype G] [LinearOrder G] [Fintype ι] [LinearOrder ι]
  {n N L M : ℕ} [NeZero n] [NeZero N] {ε α e : ℝ}

/-- **Proposition 5.1 feeding the contraction of a small polymer at `𝒞_L = 0`**
(`weightedCoeffNorm_map_le_of_smallPolymer_scaled` under `IsGaugeCovariantFst`; [RN1,
eq:rg-small-polymer-contraction] at one connection): for the scaled pair `(𝒜_L, 0)` the
representative of `exists_smallPolymerRepresentative_premises` has `𝒞^b = 0`, `K₂ᴿ = K₂ᴵ = 0` and
the external gauge `λ' = 0`, so the gauge requirement at zero second gauge suffices:
`‖f E(X; 𝒜_L, 0)‖ ≤ 3 L^{-13/4+3ε/2} N`. -/
theorem weightedCoeffNorm_map_le_of_smallPolymer_scaled_fst (hι : Fintype.card ι = 3)
    (hn : Odd n) (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε ≤ α) (hα1 : α ≤ 1)
    (he : 0 < e) (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400))
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1) (hM : 0 < M) (hN : 13 * L ^ 2 * M ≤ N)
    {R₀ : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀) (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ N)
    {AL CL : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : AL ∈ gaugeDomain n N M R₀ α ((L : ℝ) ^ (-7 / 8 + ε / 2) * e ^ (-3 / 4 + ε))
      ((L : ℝ) ^ (-15 / 8 + ε) * e ^ (-3 / 4 + 2 * ε))
      ((L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * e ^ (-3 / 4 + 3 * ε)))
    (hC : CL ∈ differenceDomain n ((L : ℝ) ^ (-1 + ε) * e ^ (-1 + 2 * ε))
      ((L : ℝ) ^ (-2 + 3 * ε / 2) * e ^ (-1 + 3 * ε))) (hCL : CL = 0)
    {w : G → NNReal} {κ : ℝ} {d : Finset C → ℝ}
    {U : Set ((LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ))}
    {legs : Finset C → Set G} {sgn : G → ℤˣ} {site : G → ι → ZMod (n * N)}
    {near : Finset C → Set (LatticeLink (ι → ZMod (n * N)) ι)}
    {E : Finset C → (LatticeLink (ι → ZMod (n * N)) ι → ℂ) ×
      (LatticeLink (ι → ZMod (n * N)) ι → ℂ) → ExteriorAlgebra ℂ (G → ℂ)}
    {rd} (hE : E ∈ activitySpace w κ d U (connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε))
      (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) legs
      rd)
    (hDU : connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hG : IsGaugeCovariantFst (Pi.single · 1) e sgn site near
      (connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) E)
    (τ : G → Bool) {X : Finset C} {Nx : ℝ}
    (hNx : ∀ ζ ∈ connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      weightedCoeffNorm (Pi.basisFun ℂ G) (fun g ↦ (w g : ℝ)) (E X ζ) ≤ Nx)
    (h00 : (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X 0) ∅ = 0)
    (h0p : coeffRestrict (Pi.basisFun ℂ G) (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, τ g = false)
      (E X 0) = 0)
    (hCg : ∀ ζ ∈ connectionDomain n N M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)),
      (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X (-ζ)) ∅ =
        (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) ∅)
    (c : ι → ZMod (n * N))
    (hnear : ∀ l ∈ near X, ∀ σ, |((torusOffset c l.site σ : ℤ) : ℝ)| + 1 ≤ n * (2 * L * M))
    (hlegs : ∀ g ∈ legs X, ∑ σ, |((torusOffset c (site g) σ : ℤ) : ℝ)| ≤ n * (9 * L * M))
    {J : Type*} [Fintype J] [LinearOrder J] {w' : J → ℝ} (hw' : 0 ≤ w')
    {f : (G → ℂ) →ₗ[ℂ] (J → ℂ)}
    (hf : ∀ g,
      weightedCoeffNorm (Pi.basisFun ℂ J) w' (ExteriorAlgebra.ι ℂ (f (Pi.basisFun ℂ G g))) ≤
      (if τ g then (L : ℝ) ^ (-1 - α - 1 / 8 + ε / 2) else (L : ℝ) ^ (-9 / 8 : ℝ)) * w g) :
    weightedCoeffNorm (Pi.basisFun ℂ J) w' (map f (E X (AL, CL))) ≤
      3 * (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * Nx := by
  have hL1 : (1 : ℝ) ≤ L := by linarith [le_of_le_rpow_large hL]
  have hL0 : (0 : ℝ) < L := by linarith
  have hθ₁ : 0 < e ^ (-3 / 4 + ε) := Real.rpow_pos_of_pos he _
  have hθ₂ : 0 < e ^ (-3 / 4 + 2 * ε) := Real.rpow_pos_of_pos he _
  have hθ₃ : 0 < e ^ (-3 / 4 + 3 * ε) := Real.rpow_pos_of_pos he _
  obtain ⟨hLdom, Ab, Cb, K, lam, hAb, hCb, hK₁, hK₂, hleg₁, hleg₃, h₁, h₂, hdisk, hz⟩ :=
    exists_smallPolymerRepresentative_premises hι hε hεbar (by linarith) hα1 he hL h160 h9 hM hN
      hR₀ hA hC c X near legs site hnear hlegs
  obtain ⟨-, hK2, hK3⟩ := hz hCL
  -- the printed global bounds lie below the thresholds of `R̃_k`, `𝔛_k`
  have hΛ := rpow_le_of_le_rpow_large hL hεbar (x := -15 / 8 + 3 * ε / 2) (by linarith)
  have hlt (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1382) {θ : ℝ} (hθ : 0 < θ) :
      a * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) * θ < θ := by
    have h1 : a * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) < 1 :=
      calc a * (L : ℝ) ^ (-15 / 8 + 3 * ε / 2) ≤ a * (1 / 2400) :=
            mul_le_mul_of_nonneg_left hΛ ha0
        _ < 1 := by linarith
    nlinarith
  have hd₂ : 0 < e ^ (-1 + 3 * ε) := Real.rpow_pos_of_pos he _
  have hc₂ : (L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 3 * ε) / 2 < e ^ (-1 + 3 * ε) := by
    have h7 := rpow_le_of_le_rpow_large hL hεbar (x := -7 / 4) (by linarith)
    have : (L : ℝ) ^ (-7 / 4 : ℝ) * e ^ (-1 + 3 * ε) ≤ 1 / 2400 * e ^ (-1 + 3 * ε) :=
      mul_le_mul_of_nonneg_right h7 hd₂.le
    linarith
  have hnN : 2 * ((n * (2 * L * M) : ℕ) + 1) ≤ n * N := by
    have hn1 : 1 ≤ n := NeZero.one_le
    have hL1' : 1 ≤ L := by exact_mod_cast hL1
    have hLL : L ≤ L ^ 2 := by nlinarith
    have : 13 * L * M ≤ N := le_trans (Nat.mul_le_mul_right _ (by nlinarith)) hN
    nlinarith
  have hnear' : ∀ l ∈ near X, ∀ σ, |torusOffset c l.site σ| ≤ ((n * (2 * L * M) : ℕ) : ℤ) := by
    intro l hl σ
    have h := hnear l hl σ
    have h' : ((|torusOffset c l.site σ| : ℤ) : ℝ) ≤ ((n * (2 * L * M) : ℕ) : ℝ) := by
      push_cast at h ⊢
      linarith
    exact_mod_cast h'
  have hNx0 : 0 ≤ Nx := (weightedCoeffNorm_nonneg (fun g ↦ (w g).2) _).trans (hNx _ hLdom)
  have h := weightedCoeffNorm_map_le_of_smallPolymer_fst hn hR₀N (he.ne') hE hDU hG τ hNx h00 h0p
    hCg
    hnN hnear' (hAb R₀) hCb (hlt 137 (by norm_num) (by norm_num) hθ₂)
    (hlt 1382 (by norm_num) le_rfl hθ₃) hc₂ hK2 hK3 hK₁ hK₂
    (fun g hg ↦ by simpa [legReading] using hleg₁ g hg)
    (fun g hg ↦ by simpa [legReading] using hleg₃ g hg)
    (Rd := 3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ))
    (by nlinarith [Real.one_le_rpow hL1 (show (0 : ℝ) ≤ 7 / 4 by norm_num)])
    (fun t ht ↦ globalDomain_subset_connectionDomain n N hθ₁ hθ₂ hθ₃ (hdisk t ht.le)) hLdom h₁ h₂
    hw'
    hL1 hε.le hεbar hα hf
  refine h.trans ?_
  have hg := smallPolymer_gain_le hL hε.le hεbar
  calc Nx / (3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ)) ^ 2 +
        (L : ℝ) ^ (-9 / 4 : ℝ) * (Real.exp 4 * (2 * Nx / (3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ)))) +
        (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * Nx
      = (1 / (3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ)) ^ 2 +
          (L : ℝ) ^ (-9 / 4 : ℝ) * (Real.exp 4 * (2 / (3 / 2 * (L : ℝ) ^ (7 / 4 : ℝ)))) +
          (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2))) * Nx := by ring
    _ ≤ 3 * (L : ℝ) ^ (-(13 / 4 - 3 * ε / 2)) * Nx := mul_le_mul_of_nonneg_right hg hNx0

end Scaled

end AbelianGauge.Extraction
