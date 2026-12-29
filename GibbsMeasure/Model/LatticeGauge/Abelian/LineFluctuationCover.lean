/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.MulVecFiber
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineSliceDeckCover

/-!
# The weakened fluctuation field under finite torus covers

The weakened fluctuation field `𝒵(s, s') = H(s) C C^{1/2}(s')` (`weakenedFluctuation`; QED3.tex
31a47c5 eq:photon-weakened-definitions l.6052–6058 with the coordinate map `C` of
eq:photon-central-bond-elimination l.5457–5463 and the basis `E`) of the cover `(ℤ/L P)^ι` at the
pulled-back parameters `p^* s`, `p^* s'` (l.12953) acts on pulled-back fluctuation coordinates
through the composite of the periodic images of its two weakened factors (l.12959–12967 at the
character `χ = 1`), at EVERY pair of parameters, for odd sides `n ≠ 1` of the row smoothing; at
full strength it is the smaller torus's field (l.12977–12978).

* `sliceCoordinate_mul_sliceBasis_mulVec_comp_sliceIndexReduce`,
  `sliceCoordinate_mul_sliceBasis_map_mulVec_comp_sliceIndexReduce`: `C E` on covers;
* `weakenedFluctuation_mulVec_comp_sliceIndexReduce`: `𝒵(p^* s, p^* s')` on pullbacks;
* `weakenedFluctuation_one_mulVec_comp_sliceIndexReduce`: full strength.

The level-zero branch `n = 1` (the diagonal family `H_0(s) = weakenedDiagonal`) is not stated
here. Away from full strength the composite of the periodic images is NOT SHOWN EQUAL to the
smaller torus's own `𝒵(s, s')` (the print claims equality only at full strength,
l.12977–12978); not shown different either.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ]

section Coordinates

/-- **The coordinate map after the basis commutes with the pullbacks** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = C`, read in the fluctuation coordinates of
l.6339–6342): `(C E)_P (ζ ∘ sliceIndexReduce) = ((C E)_N ζ) ∘ π`, `π` the reduction of the unit
links. WEAKER THAN THE PRINT: nothing. STRONGER: every `N ∣ P`. -/
theorem sliceCoordinate_mul_sliceBasis_mulVec_comp_sliceIndexReduce (hL : Odd L) (h : N ∣ P)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℝ) :
    (sliceCoordinate ι L P * sliceBasis P b) *ᵥ (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ ((sliceCoordinate ι L N * sliceBasis N b) *ᵥ ζ)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := by
  simp only [← mulVec_mulVec]
  rw [sliceBasis_mulVec_comp_sliceIndexReduce hL h b ζ]
  have hC := (isWeightedImage_sliceCoordinate (ι := ι) hL h).mulVec (sliceBasis N b *ᵥ ζ)
  simp only [Pi.one_apply, one_mul] at hC
  exact hC

/-- **The complex coordinate map after the basis commutes with the pullbacks**: the entries of
`(C E)` are real, so the identity of
`sliceCoordinate_mul_sliceBasis_mulVec_comp_sliceIndexReduce` holds for complex coordinates. -/
theorem sliceCoordinate_mul_sliceBasis_map_mulVec_comp_sliceIndexReduce (hL : Odd L)
    (h : N ∣ P) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (w : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) :
    (sliceCoordinate ι L P * sliceBasis P b).map ((↑) : ℝ → ℂ) *ᵥ
        (fun Υ ↦ w (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ ((sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ w)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :=
  map_mulVec_comp_of_mulVec_comp Complex.ofRealHom
    (fun l : LatticeLink (ι → ZMod (L * P)) ι ↦
      (⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
    (sliceIndexReduce κ hL h)
    (sliceCoordinate_mul_sliceBasis_mulVec_comp_sliceIndexReduce hL h b) w

end Coordinates

section Field

variable [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁'] [NeZero K₂']

/-- **The weakened fluctuation field at pulled-back parameters acts on pulled-back coordinates
through the periodic images of its factors** (QED3.tex 31a47c5 l.12953–12967 at
`O = 𝒵(s, s') = H_k^ph(s) C C_k^{1/2}(s')`, eq:photon-weakened-definitions l.6052–6058): on the
cover `(ℤ/L P)^ι`, at `p^* s = s ∘ torusReduce` on the cubes of half-side `n M` and `p^* s'` on
the cubes of half-side `L M'`,
`𝒵(p^* s, p^* s') (ζ ∘ sliceIndexReduce) = (H̃(s) (C E)_N C̃(s') ζ) ∘ π`,
`H̃(s) = periodize σ₁ π 1 H(p^* s)`, `C̃(s') = periodize σ₂ (sliceIndexReduce) 1 C^{1/2}(p^* s')`
at any sections `σ₁`, `σ₂`, `π` the reduction of the fine links. WEAKER THAN THE PRINT, first:
odd row side `n ≠ 1` only (the level-zero branch, `H_0(s) = weakenedDiagonal`, is not stated);
odd `n`, `M`, `K₁'`, `L`, `M'`, `K₂'` are the odd tori of l.12926. STRONGER: every `K₁ ∣ K₁'`,
`K₂ ∣ K₂'`. NOT SHOWN EQUAL to the smaller torus's own `𝒵(s, s')` away from full strength (the
print claims equality only at full strength, l.12977–12978); not shown different either. -/
theorem weakenedFluctuation_mulVec_comp_sliceIndexReduce (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N)
    (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M) (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') (h : N ∣ P) (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (s : (ι → ZMod K₁) → ℂ) (s' : (ι → ZMod K₂) → ℂ)
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ)
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) :
    weakenedFluctuation n L M K₁' M' K₂' k b (fun x ↦ s (torusReduce ι hK₁ x))
        (fun x ↦ s' (torusReduce ι hK₂ x)) *ᵥ (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ ((periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) *ᵥ ζ)
        ⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) l.site, l.dir⟩ := by
  have hC := weakenedSliceCovarianceRoot_mulVec_comp_sliceIndexReduce hN₂ hP₂ hL hM' hK₂' hK₂ h
    k b s' σ₂ hσ₂ ζ
  have hE := sliceCoordinate_mul_sliceBasis_map_mulVec_comp_sliceIndexReduce hL h b
    (periodize σ₂ (sliceIndexReduce κ hL h) 1
      (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x))) *ᵥ ζ)
  have hH := weakenedLineMinimizer_mulVec_comp_torusReduce hN₁ hP₁ hn hM hK₁' hK₁
    (mul_dvd_mul_left L h) s σ₁ hσ₁
    ((sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *ᵥ
      (periodize σ₂ (sliceIndexReduce κ hL h) 1
        (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x))) *ᵥ ζ))
  simp only [weakenedFluctuation, hn1, ↓reduceIte, ← mulVec_mulVec]
  rw [hC, hE, hH]

omit [DecidableEq κ] in
/-- **At full strength the weakened fluctuation field of the cover acts on pulled-back
coordinates through the smaller torus's field** (QED3.tex 31a47c5 l.12977–12978, "At full
strength its operators are the exact smaller-torus operators"; eq:photon-weakened-definitions
l.6065): `𝒵_P(1, 1) (ζ ∘ sliceIndexReduce) = (𝒵_N(1, 1) ζ) ∘ π`. WEAKER THAN THE PRINT, first: odd
row side `n ≠ 1` only; the parameter cubes are at least two per direction (`2 ≤ n M`,
`2 ≤ K₁`, `2 ≤ K₁'`); odd `n`, `M`, `K₁'`, `L`, `M'`, `K₂'` are the odd tori of l.12926. -/
theorem weakenedFluctuation_one_mulVec_comp_sliceIndexReduce (hn1 : n ≠ 1)
    (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (h2 : 2 ≤ n * M) (hK₁2 : 2 ≤ K₁)
    (hK₁'2 : 2 ≤ K₁') (hn : Odd n) (hM : Odd M) (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁')
    (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂')
    (hK₂ : K₂ ∣ K₂') (h : N ∣ P) [NeZero K₁] [NeZero K₂] (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (ζ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ) :
    weakenedFluctuation n L M K₁' M' K₂' k b 1 1 *ᵥ (fun Υ ↦ ζ (sliceIndexReduce κ hL h Υ)) =
      fun l ↦ (weakenedFluctuation n L M K₁ M' K₂ k b 1 1 *ᵥ ζ)
        ⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) l.site, l.dir⟩ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : (ι → ZMod (n * (L * N))) → (ι → ZMod (n * (L * P))),
      ∀ x, torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (g x) = x :=
    ⟨Function.surjInv (torusReduce_surjective (mul_dvd_mul_left n (mul_dvd_mul_left L h))),
      Function.surjInv_eq _⟩
  have hs₂ := sliceIndexReduce_surjective (ι := ι) (κ := κ) hL h
  have hZ := weakenedFluctuation_mulVec_comp_sliceIndexReduce hn1 hN₁ hP₁ hn hM hK₁' hK₁ hN₂ hP₂
    hL hM' hK₂' hK₂ h k b 1 1 (fun l ↦ ⟨g l.site, l.dir⟩)
    (fun l ↦ LatticeLink.ext (hg l.site) rfl) (Function.surjInv hs₂) (Function.surjInv_eq hs₂) ζ
  have e₁ : (fun x : ι → ZMod K₁' ↦ (1 : (ι → ZMod K₁) → ℂ) (torusReduce ι hK₁ x)) = 1 := rfl
  have e₂ : (fun x : ι → ZMod K₂' ↦ (1 : (ι → ZMod K₂) → ℂ) (torusReduce ι hK₂ x)) = 1 := rfl
  rw [e₁, e₂, periodize_weakenedLineMinimizer_one hN₁ hP₁ h2 hK₁2 hK₁'2 (mul_dvd_mul_left L h)
      (fun l ↦ ⟨g l.site, l.dir⟩) (fun l ↦ LatticeLink.ext (hg l.site) rfl),
    periodize_weakenedSliceCovarianceRoot_one (K := K₂) hL h k b (Function.surjInv hs₂)
      (Function.surjInv_eq hs₂)] at hZ
  rw [hZ]
  simp only [weakenedFluctuation, hn1, ↓reduceIte]

end Field

end LatticeGauge.Abelian
