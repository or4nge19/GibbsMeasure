/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ScaledCorrection
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.GaussianScalarPart

/-!
# The connected logarithm is not constant along a line of couplings

**The scalar part of [NL1, Proposition 6.1]** (prop:rgnl-cluster-logarithm, eq:rgnl-log-identity)
at its hypotheses, `H_cl = 36 c_X² K₀² e^{1/4-5ε}`, `c_S e^{1/4-5ε} ≤ 1`, `κ ≥ 7κ₀ + 7`
(`algebraMapInv_val_fieldGaussianIntegral_exp_sum_of_smallCharge`): the augmentation `ε` is a
continuous algebra map, so `ε ∫ dμ_I dμ̂ exp ∑ₜ V t = exp ε ∑_X E^#(X)`.

**Nonconstancy of `ε ∑_X E^#(X)` along a line of couplings**
(`exists_algebraMapInv_val_sum_fluctuationLogarithm_ne`; the route of record NV0 Q6 step 2 for the
nonvanishing of the level-zero scaled correction, review RV84 F1 (c), RV87 F3): if the local
terms `V c` satisfy the hypotheses of Proposition 6.1 for every `c` in an infinite set `S`, are
affine in `c`, have `ε ∑ₜ V 0 t = 0`, and their slope has the Gaussian form `-ψ̄ G ψ`,
`det G ≠ 0`, as its integration-generator part, then `c ↦ ε ∑_X E^#(X; V c)` is not constant on
`S`. The proof: Proposition 6.1 and `exp` turn it into `c ↦ ε ℐ exp ∑ₜ V c t`, a polynomial of
degree `#modes` with top coefficient `(∏ ν⁻¹) det G ≠ 0`
(`ExteriorAlgebra.WeightedEven.exists_algebraMapInv_val_fieldGaussianIntegral_exp_ne`). Exact: no
perturbation theory, and no value of `c` is singled out.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), §6
  (Proposition 6.1).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory SimpleGraph ExteriorAlgebra ExteriorAlgebra.WeightedEven EuclideanSpace

namespace AbelianGauge

open Polymer

section Logarithm

variable {Q N J Lb T : Type*} [Fintype Q] [LinearOrder Q] [AddCommGroup N] [Module ℂ N]
  [Fintype J] [LinearOrder J] (b₂ : Module.Basis J ℂ N) (w : J → ℝ) (wW : ℝ)
  [Fact (∀ q, 0 < Sum.elim (fun _ ↦ wW) w (ofLex q : (Q ×ₗ Fin 2) ⊕ J))]
  {Ω : Lb → Type*} [∀ l, TopologicalSpace (Ω l)] (ν : Q → ℂˣ) [Fact (∀ j, 0 < w j)]
  [Fintype Lb] [∀ l, CompactSpace (Ω l)] [∀ l, MeasurableSpace (Ω l)] [∀ l, BorelSpace (Ω l)]
  [∀ l, SecondCountableTopology (Ω l)] (μ : ∀ l, Measure (Ω l))
  [∀ l, IsProbabilityMeasure (μ l)] {n : ℕ} [NeZero n] [Fintype T]

/-- **The scalar part of [NL1, Proposition 6.1]** (eq:rgnl-log-identity under `ε`) at its
hypotheses (those of `fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge`
at `c_X = 54`, `κ₀ = 54 log 72`, `K₀ = e^{κ₀}/36`):
`ε ∫ dμ_I dμ̂ exp ∑ₜ V t = exp (ε ∑_{X ⊆ ⋃Λ} E^#(X))`. -/
theorem algebraMapInv_val_fieldGaussianIntegral_exp_sum_of_smallCharge (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod n)
    (lblk : Lb → Fin 3 → ZMod n) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V : T → C((∀ l, Ω l), WeightedEven (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    (hV : ∀ t, V t ∈ fieldLocal b₂ w wW blk lblk (sup t)) {κ e ε : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hVb : ∀ t, ‖V t‖ ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size n (sup t)))
    {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected) :
    algebraMapInv (val b₂ w (fieldGaussianIntegral b₂ w wW ν μ (NormedSpace.exp (∑ t, V t)))) =
      Complex.exp (algebraMapInv (val b₂ w (∑ X ∈ (Λ.biUnion id).powerset,
        fluctuationLogarithm b₂ w wW ν μ sup V Λ X))) := by
  rw [(fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_smallCharge b₂ w wW ν μ
    hwW hν blk lblk hsupc hsupi hV (c_X := sizeConst) (κ₀ := decay₀) (K₀ := count₀) rfl rfl rfl
    hκ he rfl hcS hVb hΛ).1, algebraMapInv_val_exp]

/-- **The connected logarithm is not constant along a line of couplings** (route of record NV0
Q6 step 2). Let `V c` (`c ∈ ℂ`) be local terms that satisfy the hypotheses of
[NL1, Proposition 6.1] (as in `fieldGaussianIntegral_exp_sum_eq_exp_sum_fluctuationLogarithm_of_
smallCharge`) for every `c` in an infinite set `S ∋ c₀`, are affine in `c` (`haff`), have
`ε ∑ₜ V 0 t = 0` (`hq`), and whose slope has integration-generator part
`fst_* ∑ₜ (V 1 t - V 0 t) = -ψ̄ G ψ` with `det G ≠ 0` (`hD`), on at least one mode. Then some
`c ∈ S` has `ε ∑_{X ⊆ ⋃Λ} E^#(X; V c) ≠ ε ∑_{X ⊆ ⋃Λ} E^#(X; V c₀)`. -/
theorem exists_algebraMapInv_val_sum_fluctuationLogarithm_ne [Nonempty Q] (hwW : 0 ≤ wW)
    (hν : ∀ t, ‖(((ν t)⁻¹ : ℂˣ) : ℂ)‖ ≤ wW ^ 2) (blk : Q → Fin 3 → ZMod n)
    (lblk : Lb → Fin 3 → ZMod n) {sup : T → Finset (Fin 3 → ZMod n)}
    (hsupc : ∀ t, ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (sup t : Set (Fin 3 → ZMod n))).Connected) (hsupi : Function.Injective sup)
    {V : ℂ → T → C((∀ l, Ω l), WeightedEven
      (((Pi.basisFun ℂ (Q ×ₗ Fin 2)).prod b₂).reindex toLex)
      (fun q ↦ Sum.elim (fun _ ↦ wW) w (ofLex q)))}
    {S : Set ℂ} (hS : S.Infinite) {c₀ : ℂ} (hc₀ : c₀ ∈ S)
    (hV : ∀ c ∈ S, ∀ t, V c t ∈ fieldLocal b₂ w wW blk lblk (sup t)) {κ e ε : ℝ}
    (hκ : 7 * decay₀ + 7 ≤ κ) (he : 0 ≤ e)
    (hcS : 10 ^ 5 * sizeConst ^ 5 * count₀ ^ 5 * Real.exp (6 * κ) * e ^ (1 / 4 - 5 * ε) ≤ 1)
    (hVb : ∀ c ∈ S, ∀ t, ‖V c t‖ ≤ 36 * sizeConst ^ 2 * count₀ ^ 2 * e ^ (1 / 4 - 5 * ε) *
      Real.exp (-(κ - 2 * decay₀ - 2) * size n (sup t)))
    {Λ : Finset (Finset (Fin 3 → ZMod n))}
    (hΛ : ∀ Y, Y ∈ Λ ↔ ((cubeWallGraph (Fin 3) (ZMod n)).induce
      (Y : Set (Fin 3 → ZMod n))).Connected)
    (G : Matrix Q Q ℂ) (hG : G.det ≠ 0)
    (haff : ∀ c t Φ, val _ _ (V c t Φ) =
      val _ _ (V 0 t Φ) + c • (val _ _ (V 1 t Φ) - val _ _ (V 0 t Φ)))
    (hq : ∀ Φ, algebraMapInv (∑ t, val _ _ (V 0 t Φ)) = 0)
    (hD : ∀ Φ, map (LinearMap.fst ℂ (Q ×ₗ Fin 2 → ℂ) N)
      (∑ t, (val _ _ (V 1 t Φ) - val _ _ (V 0 t Φ))) = gaussianForm G) :
    ∃ c ∈ S, algebraMapInv (val b₂ w (∑ X ∈ (Λ.biUnion id).powerset,
        fluctuationLogarithm b₂ w wW ν μ sup (V c) Λ X)) ≠
      algebraMapInv (val b₂ w (∑ X ∈ (Λ.biUnion id).powerset,
        fluctuationLogarithm b₂ w wW ν μ sup (V c₀) Λ X)) := by
  obtain ⟨c, hc, hne⟩ :=
    exists_algebraMapInv_val_fieldGaussianIntegral_exp_ne b₂ w wW ν μ G hG haff hq hD hS c₀
  refine ⟨c, hc, fun h ↦ hne ?_⟩
  rw [algebraMapInv_val_fieldGaussianIntegral_exp_sum_of_smallCharge b₂ w wW ν μ hwW hν blk lblk
      hsupc hsupi (hV c hc) hκ he hcS (hVb c hc) hΛ,
    algebraMapInv_val_fieldGaussianIntegral_exp_sum_of_smallCharge b₂ w wW ν μ hwW hν blk lblk
      hsupc hsupi (hV c₀ hc₀) hκ he hcS (hVb c₀ hc₀) hΛ, h]

end Logarithm

end AbelianGauge
