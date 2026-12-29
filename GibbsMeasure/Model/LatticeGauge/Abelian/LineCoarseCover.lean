/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImage
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineCoarseForm
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandauCover

/-!
# The coarse form of the straight-line minimiser under finite torus covers

For `N ∣ P` let `π ⟨x, μ⟩ = ⟨torusReduce x, μ⟩` reduce the links of the coarse torus `(ℤ/P)^ι` to
those of `(ℤ/N)^ι`. The coarse form `Δ_k = (curl H_k)ᵀ curl H_k` of the `k`-step straight-line
minimiser (`lineCoarseForm`; QED3.tex 31a47c5 eq:photon-coarse-form l.4351–4353) commutes with
the pullback along `π`: eq:photon-exact-cover-consistency (l.6349–6354) at `O = Δ_k`, also in the
carrier's cover form `Matrix.IsWeightedImage π 1 Δ_k^P Δ_k^N` (`isWeightedImage_lineCoarseForm`).
The print obtains it as a product of operators that commute with the pullback (l.6366). Here it
follows from the Euler multiplier `⟨curl H_k B, curl A⟩ = ⟨Δ_k B, Q_k A⟩`
(`sum_curl_mul_curl_lineLandauMinimizer`) tested at `A = H_k e`, with `Q_k H_k = 1`, the pullback
of `H_k` (`lineLandauMinimizer_comp_torusReduce`) and the fibre sums of the curl and of `Q_k`.
`Δ_k` is symmetric (`transpose_lineCoarseForm`), so the identity for its transpose is the same.

* `sum_link_comp_map_mul_eq_sum_mul_fiberSum`: pairing a pulled-back link field is pairing with
  the fibre sum.
* `lineCoarseForm_mulVec_comp_torusReduce`: `Δ_k^P (B ∘ π) = (Δ_k^N B) ∘ π`.
* `isWeightedImage_lineCoarseForm`: the same as a weighted image of weight `1`.

## References

* QED3.tex 31a47c5: l.4300–4366 (averages, minimiser, coarse form), l.6335–6368
  (subsec:photon-cover-consistency).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

section Pairing

variable {X X' : Type*} [Fintype X] [Fintype X'] [DecidableEq X]

/-- **Pairing a pulled-back link field is pairing with the fibre sum**: for a map `φ` of the
sites, `∑_{l'} F ⟨φ l'.site, l'.dir⟩ G l' = ∑_l F l ∑_{φ x' = l.site} G ⟨x', l.dir⟩`. -/
theorem sum_link_comp_map_mul_eq_sum_mul_fiberSum (φ : X' → X) (F : LatticeLink X ι → ℝ)
    (G : LatticeLink X' ι → ℝ) :
    ∑ l', F ⟨φ l'.site, l'.dir⟩ * G l' =
      ∑ l, F l * ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), G ⟨x', l.dir⟩ := by
  rw [← sum_fiberwise univ fun l' : LatticeLink X' ι ↦ (⟨φ l'.site, l'.dir⟩ : LatticeLink X ι)]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [mul_sum]
  refine sum_nbij' (fun l' ↦ l'.site) (fun x' ↦ ⟨x', l.dir⟩) (fun l' hl ↦ ?_) (fun x' hx ↦ ?_)
    (fun l' hl ↦ ?_) (fun _ _ ↦ rfl) (fun l' hl ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hl ⊢
    rw [← hl]
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact LatticeLink.ext hx rfl
  · obtain rfl := (mem_filter.1 hl).2
    rfl
  · obtain rfl := (mem_filter.1 hl).2
    rfl

end Pairing

section CoarseForm

variable {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

/-- **The coarse form commutes with the pullback along a cover of the tori** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6354 at `O = Δ_k`, eq:photon-coarse-form l.4351–4353).
WEAKER THAN THE PRINT: nothing for this operator (the printed normalisation of `Δ_k` is a scalar
factor of the carrier's `lineCoarseForm`, which commutes with the pullback). STRONGER: every
`N ∣ P` (the print takes `P = J N` with `J` odd) and every finite ordered set of directions.
Proof: for every `e`, `⟨Δ_k^P (B ∘ π), e⟩ = ⟨curl H_k^P (B ∘ π), curl H_k^P e⟩` (Euler multiplier
at `H_k^P e`, `Q_k H_k = 1`); `H_k^P (B ∘ π) = (H_k^N B) ∘ π_k`, and the pairing of a pullback is
the pairing with the fibre sum, which commutes with the curl and with `Q_k`. -/
theorem lineCoarseForm_mulVec_comp_torusReduce (h : N ∣ P) (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineCoarseForm L P k *ᵥ (fun c ↦ B ⟨torusReduce ι h c.site, c.dir⟩) =
      fun c ↦ (lineCoarseForm L N k *ᵥ B) ⟨torusReduce ι h c.site, c.dir⟩ := by
  have he : ∀ μ, torusReduce ι (towerSize_dvd_towerSize h k)
      (Pi.single μ (1 : ZMod (towerSize L P k))) = Pi.single μ 1 :=
    fun μ ↦ torusReduce_single _ μ
  have key : ∀ e : LatticeLink (ι → ZMod P) ι → ℝ,
      (lineCoarseForm L P k *ᵥ fun c ↦ B ⟨torusReduce ι h c.site, c.dir⟩) ⬝ᵥ e =
        ∑ l', (lineCoarseForm L N k *ᵥ B) ⟨torusReduce ι h l'.site, l'.dir⟩ * e l' := by
    intro e
    have G0 : ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L P k
          (fun c ↦ B ⟨torusReduce ι h c.site, c.dir⟩)) p *
          curl (Pi.single · 1) (lineLandauMinimizer L P k e) p =
        ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k B) p *
          curl (Pi.single · 1) (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦
            torusReduce ι (towerSize_dvd_towerSize h k) x' = l.site),
              lineLandauMinimizer L P k e ⟨x', l.dir⟩) p := by
      rw [lineLandauMinimizer_comp_torusReduce h k B]
      simp only [curl_comp_map he, curl_fiberSum he]
      exact sum_comp_map_mul_eq_sum_mul_fiberSum _ _
    have h3 : iterLineAverage L N k (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦
        torusReduce ι (towerSize_dvd_towerSize h k) x' = l.site),
          lineLandauMinimizer L P k e ⟨x', l.dir⟩) =
        fun c ↦ ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = c.site), e ⟨z', c.dir⟩ := by
      funext c
      rw [iterLineAverage_fiberSum h k _ c, iterLineAverage_lineLandauMinimizer]
    rw [sum_curl_mul_curl_lineLandauMinimizer, sum_curl_mul_curl_lineLandauMinimizer,
      iterLineAverage_lineLandauMinimizer, h3] at G0
    rw [G0, sum_link_comp_map_mul_eq_sum_mul_fiberSum (ι := ι) (torusReduce ι h)
      (lineCoarseForm L N k *ᵥ B) e]
    simp only [dotProduct]
  funext c
  have hc := key (Pi.single c 1)
  rw [dotProduct_single, mul_one] at hc
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true] at hc
  exact hc

/-- **The coarse form on a cover is the weighted image of weight `1` of the coarse form**
(eq:photon-exact-cover-consistency l.6349–6354 at `O = Δ_k`, in the cover form of
`Matrix.IsWeightedImage`): `lineCoarseForm_mulVec_comp_torusReduce` for every coarse field. -/
theorem isWeightedImage_lineCoarseForm (h : N ∣ P) (k : ℕ) :
    IsWeightedImage (fun c : LatticeLink (ι → ZMod P) ι ↦
      (⟨torusReduce ι h c.site, c.dir⟩ : LatticeLink (ι → ZMod N) ι)) 1
      (lineCoarseForm L P k) (lineCoarseForm L N k) :=
  IsWeightedImage.of_mulVec fun ψ ↦ by
    simp only [Pi.one_apply, one_mul]
    exact lineCoarseForm_mulVec_comp_torusReduce h k ψ

end CoarseForm

end LatticeGauge.Abelian
