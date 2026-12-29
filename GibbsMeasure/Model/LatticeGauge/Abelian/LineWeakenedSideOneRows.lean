/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedSideOne
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedRows

/-!
# The rows of the weakened photon field at side one in the parameters

QED3.tex 31a47c5 eq:rgnl-restricted-photon (l.11620–11633) at level zero (l.11646–11653): at side
`1` the weakened fluctuation field is `H_0(s₀) T (C E) C^{1/2}(s)`, `H_0` the diagonal family and
`T` the relabelling of the torus (`weakenedFluctuation_one_side`). The side-one congruence
`weakenedFluctuation_one_apply_congr` keeps the agreement of the root rows read by the row as a
premise; here that premise is discharged from the component of the root parameters:

* `weakenedFluctuation_one_apply_congr_of_params`: the row `l` of the side-one field is the same at
  `(s₀, s)` and at `(s₀', s')` when `s₀ = s₀'` on the parameter cubes containing `l`, `s = s'` on a
  set `Y` of root cubes containing every root cube linked to it and active, and every active root
  cube containing a site of the `L`-block of an end of the relabelled link lies in `Y` (the side-one
  twin of `weakenedFluctuation_apply_congr_of_params`, which asks `n ≠ 1`).
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N M K M' K' : ℕ} [NeZero L] [NeZero N]
  [NeZero K] [NeZero K'] {κ : Type*} [Fintype κ]

/-- **The rows of the weakened fluctuation field at side one only read the parameters of their
link and of their root component** (NLM1 eq:rgnl-restricted-photon, QED3.tex 31a47c5
l.11620–11633, at level zero l.11646–11653): at side `1`, let `s₀ = s₀'` on the parameter cubes
containing the link `l` (the diagonal entry of `H_0`), let the root parameters `s`, `s'` agree on a
set `Y` containing every root cube linked to it and active under `s` or `s'`, and let every root
cube active under `s` or `s'` that contains a site in the `L`-block of an end of the relabelled
link `l̄ = (l mod L N, l.dir)` lie in `Y`. Then the row `l` of `𝒵(s₀, s)` is the row `l` of
`𝒵(s₀', s')`: the coordinate map reads only points in the `L`-blocks of the ends of `l̄`
(`torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero`), so the root rows it reads
agree (`weakenedSliceCovarianceRoot_apply_congr`), which is the premise of
`weakenedFluctuation_one_apply_congr`. -/
theorem weakenedFluctuation_one_apply_congr_of_params (hL : Odd L) (hN : M' * K' = N)
    (hM' : 0 < M') (k : ℕ) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    {s₀ s₀' : (ι → ZMod K) → ℂ} {s s' : (ι → ZMod K') → ℂ} {Y : Finset (ι → ZMod K')}
    (hY : ∀ c ∈ Y, ∀ c', (paramLinkGraph ι (L * N) (L * M') K').Adj c c' →
      s c' ≠ 0 ∨ s' c' ≠ 0 → c' ∈ Y) (hs : ∀ c ∈ Y, s c = s' c)
    (l : LatticeLink (ι → ZMod (1 * (L * N))) ι)
    (hl : ∀ c ∈ linkParams (1 * M) K l, s₀ c = s₀' c)
    (hbr : ∀ x : ι → ZMod (L * N),
      (torusBlockIndex L N x = torusBlockIndex L N
          (fun σ ↦ ZMod.ringEquivCongr (one_mul (L * N)) (l.site σ)) ∨
        torusBlockIndex L N x = torusBlockIndex L N
          ((fun σ ↦ ZMod.ringEquivCongr (one_mul (L * N)) (l.site σ)) + Pi.single l.dir 1)) →
      ∀ c, InParamCube (L * M') c x → s c ≠ 0 ∨ s' c ≠ 0 → c ∈ Y)
    (Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    weakenedFluctuation (N := N) 1 L M K M' K' k b s₀ s l Υ' =
      weakenedFluctuation (N := N) 1 L M K M' K' k b s₀' s' l Υ' :=
  weakenedFluctuation_one_apply_congr k b l hl (fun _ hΥ Υ'' ↦
    weakenedSliceCovarianceRoot_apply_congr hL hN hM' k b hY hs
      (fun c _ hx hcx hact ↦ hbr _
        (torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero hL b hΥ hx) c hcx hact)
      Υ'') Υ'

end LatticeGauge.Abelian
