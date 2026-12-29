/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleHessianCorrectionOnEntry

/-!
# The Hessian of a set of plaquettes beyond the full curl, away from the boundary

For a set `P` of plaquettes each square outside which has a link based outside `S`, the rows of
`E_P = H_P - ½ Cᴴ C` at the bonds based more than `2` from `Sᶜ` are those of `Δ'_P`: the squares
outside `P` do not reach them. There `E_P` is small with the plaquettes of `P` (T. Bałaban,
CMP 102 (1985), 277, (5)), and it maps a field decaying like `N ℓ² e^{-r D}` to one bounded by
`c_E N e^{-r D}`, `c_E` linear in the plaquette bound.

* `curl_sub_curlOn_apply_eq_zero_of_far`: the curl of the squares outside `P` vanishes there;
* `norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far`: the sup form of
  `E_P` at such a row;
* `norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay`: its decay map.
-/

@[expose] public section

open Finset Matrix
open scoped ComplexOrder

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : ℕ} [NeZero n]

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => SimpleGraph.addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-- **The curl of the squares outside `P` vanishes away from `Sᶜ`**: if every plaquette outside
`P` has a link based outside `S`, the rows of `Cᴴ C - C_Pᴴ C_P` at the bonds based more than `2`
from `Sᶜ` are `0`. -/
theorem curl_sub_curlOn_apply_eq_zero_of_far {S : Finset (ι → ZMod n)}
    {P : Finset (LatticePlaquette (ι → ZMod n) ι)}
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    (U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))
    {r : ((ι → ZMod n) × ι) × κ} (hr : ∀ z ∉ S, 2 < torusDist z r.1.1)
    (r' : ((ι → ZMod n) × ι) × κ) :
    ((covariantCurlMatrix (Pi.single · 1) U)ᴴ * covariantCurlMatrix (Pi.single · 1) U -
      (covariantCurlMatrixOn (Pi.single · 1) P U)ᴴ * covariantCurlMatrixOn (Pi.single · 1) P U)
        r r' = 0 := by
  by_contra hX
  have h0 := layer_eq_zero_of_curl_sub_curlOn_apply_ne_zero (k := 1)
    (Ω := fun _ ↦ ({r.1.1} : Finset (ι → ZMod n))) (fun j hj hjk ↦ absurd hjk (by omega))
    (fun z hz y hy ↦ by rw [mem_singleton.1 hy]; exact hr z hz) hP U hX
  have h1 : layer 1 (fun _ ↦ ({r.1.1} : Finset (ι → ZMod n))) r.1.1 = 1 :=
    Nat.findGreatest_eq (mem_singleton_self r.1.1)
  exact one_ne_zero (h1.symm.trans h0)

section Defect

variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →ₚ[ℂ] ℂ) (htr : ∀ x y, τ (x * y) = τ (y * x))
  (hb : ∀ c c', Complex.reCLM.comp (ContinuousLinearMap.restrictScalars ℝ
    (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ)) ((b c : A) * b c') =
      if c = c' then 1 else 0)
  (W : LatticeLink (ι → ZMod n) ι → unitary A)

/-- The real part of the trace. -/
local notation "τᵣ" => Complex.reCLM.comp
  (ContinuousLinearMap.restrictScalars ℝ (PositiveContinuousLinearMap.ofClass τ : A →L[ℂ] ℂ))

/-- The colour field `Ad W` in the coordinates of `b`. -/
local notation "𝒰" W =>
  fun l ↦ selfAdjoint.adjointColour b τᵣ (fun x y ↦ congrArg Complex.re (htr x y)) hb (W l)

/-- **The sup form of `E_P = H_P - ½ Cᴴ C` away from `Sᶜ`**: if every plaquette outside `P` has
a link based outside `S` and `‖W(∂p) - 1‖ ≤ κ₁ ℓ(p)⁻²` on `P`, then at a bond `x` based more than
`2` from `Sᶜ`, `‖(E_P v)(x)‖ ≤ e_P ℓ(x)⁻² sup_{d(x, y) ≤ 2} ‖v(y)‖`, with
`e_P = 4 (d - 1) L² (1 + L²) κ₁ · #κ · d · e 4^d 2^d` linear in `κ₁`. -/
theorem norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) {S : Finset (ι → ZMod n)}
    (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁) (hL : 1 ≤ L) (hΩ : ∀ j, 1 ≤ j → j < k → Ω (j + 1) ⊆ Ω j)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (x : (ι → ZMod n) × ι)
    (hx : ∀ z ∉ S, 2 < torusDist z x.1) :
    ‖euclideanField ((torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ v) x‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) / layerScale L k Ω x.1 ^ 2 *
        ⨆ y : {y : (ι → ZMod n) × ι // torusDist x.1 y.1 ≤ 2}, ‖euclideanField v y.1‖ := by
  have hx1 : 1 ≤ layerScale L k Ω x.1 := one_le_layerScale hL x.1
  have hk : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ :=
    mul_nonneg (by positivity) hκ₁
  have hc : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ /
      layerScale L k Ω x.1 ^ 2 :=
    div_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)
  have hent (y : (ι → ZMod n) × ι) (i j : κ) :
      ‖(torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) (x, i) (y, j)‖ ≤
        4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ /
          layerScale L k Ω x.1 ^ 2 := by
    by_cases hy : torusDist x.1 y.1 ≤ 2
    · have e : (torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
            ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
              covariantCurlMatrix (Pi.single · 1) (𝒰 W))) (x, i) (y, j) =
          hessianCurlDefectOn b τ htr hb W P (x, i) (y, j) - ((1 / 2 : ℝ) : ℂ) *
            (((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
                covariantCurlMatrix (Pi.single · 1) (𝒰 W) -
              (covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W))ᴴ *
                covariantCurlMatrixOn (Pi.single · 1) P (𝒰 W)) (x, i) (y, j)) := by
        simp only [hessianCurlDefectOn, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [e, curl_sub_curlOn_apply_eq_zero_of_far hP (𝒰 W) (r := (x, i)) hx (y, j), mul_zero,
        sub_zero]
      have h1 := norm_hessianCurlDefectOn_apply_le_of_plaquette b τ htr hb W L k Ω P hκ₁ hL hΩ
        hsep hϱ hW (x, i) (y, j)
      have h2 : 1 / layerScale L k Ω y.1 ^ 2 ≤ (L : ℝ) ^ 2 * 1 / layerScale L k Ω x.1 ^ 2 :=
        div_layerScale_sq_le_of_torusDist_le hL hΩ hsep (r := 2) (by norm_num)
          (by linarith only [hϱ]) (hy.trans (by linarith only [hx1])) zero_le_one
      calc _ ≤ _ := h1
        _ ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * κ₁ *
              (1 / layerScale L k Ω x.1 ^ 2 + (L : ℝ) ^ 2 * 1 / layerScale L k Ω x.1 ^ 2) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h2) hk
        _ = _ := by ring
    · rw [torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist b τ htr hb W P (x, i)
        (y, j) (not_le.1 hy), norm_zero]
      exact hc
  refine (norm_euclideanField_mulVec_le_iSup_of_local _ v x (ρ := 2) (by norm_num) hc
    (fun y hy i j ↦ torusHessianMatrixOn_sub_curl_apply_eq_zero_of_two_lt_torusDist b τ htr hb W
      P (x, i) (y, j) hy) hent (fun y ↦ torusDist x.1 y.1 ≤ 2) fun _ hy ↦ hy).trans
    (le_of_eq ?_)
  ring

/-- **The decay map of `E_P` away from `Sᶜ`**: under the hypotheses of
`norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far` on a multiscale
geometry, a field with `‖g(z, μ)‖ ≤ N ℓ(z)² e^{-r D(r(z), c)}` has
`‖(E_P g)(x, ν)‖ ≤ e_P L² e^{r (2 d + 2 L)} N e^{-r D(r(x), c)}` at every site `x` more than `2`
from `Sᶜ`. -/
theorem norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay {L k : ℕ}
    {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod n)} (P : Finset (LatticePlaquette (ι → ZMod n) ι))
    (hP : ∀ p ∉ P, ∃ l ∈ pathLinks (Pi.single · 1) p.site (squareWord p), l.site ∉ S)
    {κ₁ ϱ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
      ((𝕋).dist x y : ℝ))
    (hϱ : 4 * (L : ℝ) ≤ ϱ)
    (hW : ∀ p ∈ P, ‖((plaquetteHolonomy (Pi.single · 1) W p : unitary A) : A) - 1‖ ≤
      κ₁ / layerScale L k Ω p.site ^ 2)
    {r : ℝ} (hr : 0 ≤ r) {c : ι → ZMod n} {g : ((ι → ZMod n) × ι) × κ → ℂ} {N : ℝ}
    (hN : 0 ≤ N)
    (hg : ∀ z μ, ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
      Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)))
    (x : ι → ZMod n) (hx : ∀ z ∉ S, 2 < torusDist z x) (ν : ι) :
    ‖euclideanField ((torusHessianMatrixOn b τᵣ P W - ((1 / 2 : ℝ) : ℂ) •
        ((covariantCurlMatrix (Pi.single · 1) (𝒰 W))ᴴ *
          covariantCurlMatrix (Pi.single · 1) (𝒰 W))) *ᵥ g) (x, ν)‖ ≤
      4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
          (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
            2 ^ Fintype.card ι))) * (L : ℝ) ^ 2 *
        Real.exp (r * (2 * Fintype.card ι + 2 * L)) * N *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hL0' : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hx0 : 0 < layerScale L k Ω x := layerScale_pos hgeom.one_le x
  have hDt : ∀ p q s, layerDist 𝕋 (L : ℝ) k Ω p s ≤
      layerDist 𝕋 (L : ℝ) k Ω p q + layerDist 𝕋 (L : ℝ) k Ω q s := fun p q s ↦
    layerDist_triangle torus_connected hL0' p q s
  have hcorner (z : ι → ZMod n) :
      layerDist 𝕋 (L : ℝ) k Ω z (layerCorner L k Ω z) ≤ Fintype.card ι := by
    rw [layerDist_comm hL0']
    exact layerDist_layerCorner_le hgeom.one_le hgeom.nested hgeom.block z
  have hsup : ⨆ y : {y : (ι → ZMod n) × ι // torusDist x y.1 ≤ 2}, ‖euclideanField g y.1‖ ≤
      N * ((L : ℝ) ^ 2 * layerScale L k Ω x ^ 2) *
        (Real.exp (r * (2 * Fintype.card ι + 2 * L)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c))) := by
    refine Real.iSup_le (fun y ↦ ?_) (by positivity)
    obtain ⟨⟨z, μ⟩, hz⟩ := y
    have hz' : torusDist x z ≤ 2 * (L : ℝ) ^ layer k Ω x :=
      hz.trans (by linarith only [one_le_pow₀ (n := layer k Ω x) hL1])
    obtain ⟨-, hlay, hD⟩ := local_layers_radius hgeom.one_le hgeom.nested hsep (r₀ := 2)
      zero_le_two (by linarith only [hϱ]) hz'
    have hℓ : layerScale L k Ω z ≤ L * layerScale L k Ω x := by
      rw [layerScale, layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hlay
    have hsq : layerScale L k Ω z ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω x ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (layerScale_pos hgeom.one_le z).le hℓ 2
    have hDz : layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) (layerCorner L k Ω z) ≤
        2 * Fintype.card ι + 2 * L := by
      have h1 := hDt (layerCorner L k Ω x) x (layerCorner L k Ω z)
      have h2 := hDt x z (layerCorner L k Ω z)
      have h3 := layerDist_layerCorner_le (n := n) hgeom.one_le hgeom.nested hgeom.block x
      have h4 := hcorner z
      linarith only [h1, h2, h3, h4, hD]
    have hexp : Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) ≤
        Real.exp (r * (2 * Fintype.card ι + 2 * L)) *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω x) c)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_left (hDt (layerCorner L k Ω x) (layerCorner L k Ω z) c) hr
      have h2 := mul_le_mul_of_nonneg_left hDz hr
      rw [mul_add] at h1
      linarith only [h1, h2]
    calc ‖euclideanField g (z, μ)‖ ≤ N * layerScale L k Ω z ^ 2 *
          Real.exp (-(r * layerDist 𝕋 (L : ℝ) k Ω (layerCorner L k Ω z) c)) := hg z μ
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hsq hN) hexp (Real.exp_pos _).le
          (by positivity)
  have hK : 0 ≤ 4 * ((Fintype.card ι - 1 : ℕ) : ℝ) * (L : ℝ) ^ 2 * (1 + (L : ℝ) ^ 2) * κ₁ *
      (Fintype.card κ * (Fintype.card ι * (Real.exp 1 * 4 ^ Fintype.card ι *
        2 ^ Fintype.card ι))) / layerScale L k Ω x ^ 2 :=
    div_nonneg (mul_nonneg (mul_nonneg (by positivity) hκ₁) (by positivity)) (by positivity)
  refine (norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far b τ htr hb W L
    k Ω P hP hκ₁ hgeom.one_le hgeom.nested hsep hϱ hW g (x, ν) hx).trans
    ((mul_le_mul_of_nonneg_left hsup hK).trans (le_of_eq ?_))
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  ring

end Defect

/-- info:
'LatticeGauge.Multiscale.curl_sub_curlOn_apply_eq_zero_of_far'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.curl_sub_curlOn_apply_eq_zero_of_far

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_iSup_of_far

/-- info:
'LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.norm_euclideanField_torusHessianMatrixOn_sub_curl_mulVec_le_of_decay

end LatticeGauge.Multiscale
