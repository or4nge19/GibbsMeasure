/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeDefectValueCurved

/-!
# The contraction `Θ` at the Hessian minus a Hermitian second jet

With `A = D G′ R`, `𝒲 = H D G′ R` and `Θ_H = 𝒲ᴴ A - 𝒲ᴴ G 𝒲`, the contraction at `H - Ξ`,
`Ξ` Hermitian, is `Θ_H - Aᴴ Ξ A + 𝒲ᴴ G Ξ A + Aᴴ Ξ G 𝒲 - Aᴴ Ξ G Ξ A`.

* `Multiscale.gaugeDefect_sub_sub_eq_add_of_isHermitian`: that identity, for abstract matrices.
* `Multiscale.norm_euclideanField_gaugeDefect_sub_sub_le`: the weighted sup bound of `Θ_{H - Ξ} u`
  from the bounds of `Θ_H u` and of the five factors.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]

/-- **The contraction at `H - Ξ`**: for a Hermitian `Ξ`, `Θ_{H - Ξ} u` is `Θ_H u - Aᴴ Ξ A u +
𝒲ᴴ G Ξ A u + Aᴴ Ξ G 𝒲 u - Aᴴ Ξ G Ξ A u`, `A u = D G′ R u`, `𝒲 u = H D G′ R u`,
`Aᴴ v = R G′ Dᴴ v`, `𝒲ᴴ v = R G′ (H D)ᴴ v`. -/
theorem gaugeDefect_sub_sub_eq_add_of_isHermitian
    (Rl : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Gi : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hΞ : Ξ.IsHermitian)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (u : (ι → ZMod n) × κ → ℂ) :
    (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (((Hs - Ξ) * D)ᴴ *ᵥ (D *ᵥ (Gi *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (((Hs - Ξ) * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((Hs - Ξ) * D) *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) =
      (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (Gi *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) -
      (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ (D *ᵥ (Gi *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩))))) y.1)
          ⟨w, mem_univ _⟩) +
      (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (Ξ *ᵥ (D *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩))) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) +
      (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩))) y.1) ⟨w, mem_univ _⟩) -
      (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (Dᴴ *ᵥ (Ξ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (Ξ *ᵥ (D *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩))) j.1)
            ⟨l', Or.inl (mem_univ _)⟩))) y.1) ⟨w, mem_univ _⟩) := by
  have hc : ∀ x, ((Hs - Ξ) * D)ᴴ *ᵥ x = (Hs * D)ᴴ *ᵥ x - Dᴴ *ᵥ (Ξ *ᵥ x) := fun x ↦ by
    rw [Matrix.sub_mul, conjTranspose_sub, sub_mulVec, conjTranspose_mul Ξ D, hΞ.eq,
      mulVec_mulVec]
  have hd : ∀ g, ((Hs - Ξ) * D) *ᵥ g = (Hs * D) *ᵥ g - Ξ *ᵥ (D *ᵥ g) := fun g ↦ by
    rw [Matrix.sub_mul, sub_mulVec, mulVec_mulVec]
  have hR : ∀ A B : (ι → ZMod n) × κ → ℂ, (Rl *ᵥ fun y ↦ (A - B) y.1) =
      (Rl *ᵥ fun y ↦ A y.1) - (Rl *ᵥ fun y ↦ B y.1) := fun A B ↦
    mulVec_sub Rl (fun y ↦ A y.1) (fun y ↦ B y.1)
  have hT : ∀ x₁ x₂ : ((ι → ZMod n) × ι) × κ → ℂ,
      (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ (x₁ - x₂) j.1) =
        (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ x₁ j.1) -
          (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ x₂ j.1) := fun x₁ x₂ ↦
    mulVec_sub Gt (fun j ↦ x₁ j.1) (fun j ↦ x₂ j.1)
  have hB : ∀ F G : BondOn (univ : Finset (ι → ZMod n)) κ → ℂ,
      (fun l' : ((ι → ZMod n) × ι) × κ ↦ (F - G) ⟨l', Or.inl (mem_univ _)⟩) =
        (fun l' : ((ι → ZMod n) × ι) × κ ↦ F ⟨l', Or.inl (mem_univ _)⟩) -
          (fun l' : ((ι → ZMod n) × ι) × κ ↦ G ⟨l', Or.inl (mem_univ _)⟩) := fun _ _ ↦ rfl
  simp only [hc, hd, mulVec_sub, hR, hT, hB]
  funext w
  simp only [Pi.sub_apply, Pi.add_apply]
  abel

/-- **The contraction at `H - Ξ` in weighted sup norms, from its factors**: for a Hermitian `Ξ`,
if `‖(Θ_H u)(z)‖ ≤ θ_H M w(z)`, `A u` and `𝒲 u` are at most `c_A M w↑` and `c_𝒲 M w↓`, and `Ξ`,
`G`, `Aᴴ`, `𝒲ᴴ` send `w↑ → w↓`, `w↓ → w↑`, `w↓ → w`, `w↑ → w` with the norms `c_Ξ`, `c_G`,
`c_Aᴴ`, `c_𝒲ᴴ` (link fields read at the base site), then
`‖(Θ_{H - Ξ} u)(z)‖ ≤ (θ_H + c_Aᴴ c_Ξ c_A + c_𝒲ᴴ c_G c_Ξ c_A + c_Aᴴ c_Ξ c_G c_𝒲 +
c_Aᴴ c_Ξ c_G c_Ξ c_A) M w(z)` (`gaugeDefect_sub_sub_eq_add_of_isHermitian`). -/
theorem norm_euclideanField_gaugeDefect_sub_sub_le
    (Rl : Matrix {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} ℂ)
    (Gi : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Hs Ξ : Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) (hΞ : Ξ.IsHermitian)
    (D : Matrix (((ι → ZMod n) × ι) × κ) ((ι → ZMod n) × κ) ℂ)
    (Gt : Matrix (BondOn (univ : Finset (ι → ZMod n)) κ) (BondOn (univ : Finset (ι → ZMod n)) κ)
      ℂ)
    (u : (ι → ZMod n) × κ → ℂ) (wt wu wd : (ι → ZMod n) → ℝ)
    {M θH cA cW cX cT cAh cWh : ℝ} (hM : 0 ≤ M) (hcA : 0 ≤ cA) (hcW : 0 ≤ cW) (hcX : 0 ≤ cX)
    (hcT : 0 ≤ cT)
    (hΘ : ∀ z, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ (D *ᵥ (Gi *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            ((Hs * D) *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤ θH * M * wt z)
    (hA : ∀ l : (ι → ZMod n) × ι, ‖euclideanField (D *ᵥ (Gi *ᵥ
      fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) l‖ ≤ cA * M * wu l.1)
    (hW : ∀ l : (ι → ZMod n) × ι, ‖euclideanField ((Hs * D) *ᵥ (Gi *ᵥ
      fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) l‖ ≤ cW * M * wd l.1)
    (hX : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField v l‖ ≤ B * wu l.1) →
      ∀ l : (ι → ZMod n) × ι, ‖euclideanField (Ξ *ᵥ v) l‖ ≤ cX * B * wd l.1)
    (hT : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField v l‖ ≤ B * wd l.1) →
      ∀ l : (ι → ZMod n) × ι, ‖euclideanField (fun l' : ((ι → ZMod n) × ι) × κ ↦
        (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦ v j.1)
          ⟨l', Or.inl (mem_univ _)⟩) l‖ ≤ cT * B * wu l.1)
    (hAh : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField v l‖ ≤ B * wd l.1) →
      ∀ z, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (Dᴴ *ᵥ v)) y.1) ⟨w, mem_univ _⟩) z‖ ≤ cAh * B * wt z)
    (hWh : ∀ (v : ((ι → ZMod n) × ι) × κ → ℂ) (B : ℝ), 0 ≤ B →
      (∀ l : (ι → ZMod n) × ι, ‖euclideanField v l‖ ≤ B * wu l.1) →
      ∀ z, ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ ((Hs * D)ᴴ *ᵥ v)) y.1) ⟨w, mem_univ _⟩) z‖ ≤ cWh * B * wt z)
    (z : ι → ZMod n) :
    ‖euclideanField (fun w : (ι → ZMod n) × κ ↦
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (((Hs - Ξ) * D)ᴴ *ᵥ (D *ᵥ (Gi *ᵥ
          fun q : (ι → ZMod n) × κ ↦ (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)))) y.1)
          ⟨w, mem_univ _⟩ -
        (Rl *ᵥ fun y ↦ (Gi *ᵥ (((Hs - Ξ) * D)ᴴ *ᵥ
          fun l' ↦ (Gt *ᵥ fun j : BondOn (univ : Finset (ι → ZMod n)) κ ↦
            (((Hs - Ξ) * D) *ᵥ (Gi *ᵥ fun q : (ι → ZMod n) × κ ↦
              (Rl *ᵥ fun y ↦ u y.1) ⟨q, mem_univ _⟩)) j.1)
            ⟨l', Or.inl (mem_univ _)⟩)) y.1) ⟨w, mem_univ _⟩) z‖ ≤
      (θH + cAh * (cX * cA) + cWh * (cT * (cX * cA)) + cAh * (cX * (cT * cW)) +
        cAh * (cX * (cT * (cX * cA)))) * M * wt z := by
  have key : ∀ f₁ f₂ f₃ f₄ f₅ : (ι → ZMod n) × κ → ℂ,
      ‖euclideanField (f₁ - f₂ + f₃ + f₄ - f₅) z‖ ≤ ‖euclideanField f₁ z‖ +
        ‖euclideanField f₂ z‖ + ‖euclideanField f₃ z‖ + ‖euclideanField f₄ z‖ +
          ‖euclideanField f₅ z‖ := fun f₁ f₂ f₃ f₄ f₅ ↦ by
    have e : euclideanField (f₁ - f₂ + f₃ + f₄ - f₅) z = euclideanField f₁ z -
        euclideanField f₂ z + euclideanField f₃ z + euclideanField f₄ z - euclideanField f₅ z := by
      ext i
      simp [euclideanField]
    rw [e]
    have t1 := norm_sub_le (euclideanField f₁ z - euclideanField f₂ z + euclideanField f₃ z +
      euclideanField f₄ z) (euclideanField f₅ z)
    have t2 := norm_add_le (euclideanField f₁ z - euclideanField f₂ z + euclideanField f₃ z)
      (euclideanField f₄ z)
    have t3 := norm_add_le (euclideanField f₁ z - euclideanField f₂ z) (euclideanField f₃ z)
    have t4 := norm_sub_le (euclideanField f₁ z) (euclideanField f₂ z)
    linarith
  have hAM : 0 ≤ cA * M := mul_nonneg hcA hM
  have hXA := hX _ _ hAM hA
  have hXAM : 0 ≤ cX * (cA * M) := mul_nonneg hcX hAM
  have hTXA := hT _ _ hXAM hXA
  have hTXAM : 0 ≤ cT * (cX * (cA * M)) := mul_nonneg hcT hXAM
  have hTW := hT _ _ (mul_nonneg hcW hM) hW
  have hTWM : 0 ≤ cT * (cW * M) := mul_nonneg hcT (mul_nonneg hcW hM)
  have h1 := hΘ z
  have h2 := hAh _ _ hXAM hXA z
  have h3 := hWh _ _ hTXAM hTXA z
  have h4 := hAh _ _ (mul_nonneg hcX hTWM) (hX _ _ hTWM hTW) z
  have h5 := hAh _ _ (mul_nonneg hcX hTXAM) (hX _ _ hTXAM hTXA) z
  rw [gaugeDefect_sub_sub_eq_add_of_isHermitian Rl Gi Hs Ξ hΞ D Gt u]
  refine (key _ _ _ _ _).trans ?_
  calc _ ≤ θH * M * wt z + cAh * (cX * (cA * M)) * wt z + cWh * (cT * (cX * (cA * M))) * wt z +
        cAh * (cX * (cT * (cW * M))) * wt z + cAh * (cX * (cT * (cX * (cA * M)))) * wt z :=
        add_le_add (add_le_add (add_le_add (add_le_add h1 h2) h3) h4) h5
    _ = _ := by ring

end LatticeGauge.Multiscale

/-- info: 'LatticeGauge.Multiscale.gaugeDefect_sub_sub_eq_add_of_isHermitian' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.gaugeDefect_sub_sub_eq_add_of_isHermitian

/-- info: 'LatticeGauge.Multiscale.norm_euclideanField_gaugeDefect_sub_sub_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_euclideanField_gaugeDefect_sub_sub_le
