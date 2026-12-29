/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.AccumulatedDeterminantFlowLocal
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberDeterminantTermLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLattice
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLatticeSign
public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry

/-!
# Lattice covariance of the accumulated determinant activities

QED3.tex 31a47c5 prop:interacting-one-cell l.18200–18202: `ℓ₀` "is independent of `c` and of the
admitted placement"; proof l.18350–18352: "Cell and placement independence follows in the same way
from the determinant translation and reflection symmetries". The wall maps carrying the first cell
to the cell `c` act per coordinate by a translation through `2 i ℓ_c` or by the reflection
`y_μ ↦ (2i + 2) ℓ_c - y_μ` (l.17149–17153); the local determinant terms are "covariant under the
lattice step group" (prop:local-determinant-expansion, l.8295–8296).

* `Extraction.accumulatedDeterminant_finsetCongr_of_le`,
  `Extraction.sum_accumulatedDeterminant_finsetCongr_of_le`: at host generality (any level-indexed
  cells and connections), level-wise bijections of the cells and maps of the connections that
  preserve the polymer sets and commute with the class maps, the scalings and the local terms below
  a level `k` leave `𝔓_j` covariant for `j ≤ k`, and the polymer sum at the level `k` invariant.
* `map_siteCast_finsetCongr`, `connectionScale_fst_connectionAct_linkCongr`: the identification
  of equal tori and the scaling commute with a lattice symmetry.
* `accumulatedDeterminant_flow_succ_finsetCongr_blockSymm`,
  `sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm`: at the level family of the flow,
  every fine symmetry that is a block symmetry of every level below the top one, with coordinate
  signs only (`r.right = 1`: translations and coordinate reflections, the form of the wall maps),
  leaves the determinant part `∑_X 𝔓_{k+1}(X, ·)` of `ℓ₀` invariant.

Not here: that the probe of the cell `c` is the image of the probe of the first cell under its wall
map (the covariance of the periodized source under `wallForm`), the same covariance for the
coarse operator of `g_D^0`, and the admitted placements (fine translations, not block symmetries).
-/

@[expose] public section

noncomputable section

open Finset SimpleGraph EuclideanSpace CubicalCochain

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

namespace Extraction

variable {C A : ℕ → Type*} [∀ j, DecidableEq (C j)] [∀ j, NormedAddCommGroup (A j)]

/-- **The accumulated activities are covariant under level-wise symmetries** (QED3.tex 31a47c5
l.18350–18352 with l.8295–8296, at host generality of eq:interacting-P-recursion l.17957–17962):
for bijections `σ_j` of the cells and maps `act_j` of the connections with, at every level
`j < k`, `σ_j` preserving the polymers `𝒳_j`, `cls_j (σ_j X) = σ_{j+1} (cls_j X)`,
`scale_j ∘ act_{j+1} = act_j ∘ scale_j`, `act_j 0 = 0` and `E_j^d(σ_j X, act_j a) = E_j^d(X, a)`:
`𝔓_j(σ_j X, act_j c) = 𝔓_j(X, c)` for every `j ≤ k`. -/
theorem accumulatedDeterminant_finsetCongr_of_le (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (σ : ∀ j, C j ≃ C j) (act : ∀ j, A j → A j) (k : ℕ)
    (h𝒳 : ∀ j < k, ∀ X, (σ j).finsetCongr X ∈ 𝒳 j ↔ X ∈ 𝒳 j)
    (hcls : ∀ j < k, ∀ X, cls j ((σ j).finsetCongr X) = (σ (j + 1)).finsetCongr (cls j X))
    (hs : ∀ j < k, ∀ c, scale j (act (j + 1) c) = act j (scale j c))
    (h0 : ∀ j < k, act j 0 = 0)
    (hE : ∀ j < k, ∀ X a, Ed j ((σ j).finsetCongr X) (act j a) = Ed j X a) :
    ∀ j ≤ k, ∀ X c, accumulatedDeterminant 𝒳 cls scale Ed j ((σ j).finsetCongr X) (act j c) =
      accumulatedDeterminant 𝒳 cls scale Ed j X c := by
  intro j
  induction j with
  | zero => exact fun _ _ _ ↦ rfl
  | succ j ih =>
    intro hj Y c
    have hjk : j < k := hj
    simp only [accumulatedDeterminant_succ, externalStep, externalDeterminant]
    rw [hs j hjk c]
    symm
    refine Finset.sum_equiv (σ j).finsetCongr (fun X ↦ ?_) (fun X _ ↦ ?_)
    · simp only [Finset.mem_filter, h𝒳 j hjk, hcls j hjk, Equiv.apply_eq_iff_eq]
    · have h0' : Ed j ((σ j).finsetCongr X) 0 = Ed j X 0 := by
        simpa only [h0 j hjk] using hE j hjk X 0
      rw [ih hjk.le X (scale j c), hE j hjk X (scale j c), h0']

/-- **The polymer sum of the accumulated activities is invariant under level-wise symmetries**
(QED3.tex 31a47c5 l.18350–18352, host generality): under the hypotheses of
`accumulatedDeterminant_finsetCongr_of_le` and `σ_k` preserving `𝒳_k`,
`∑_{X ∈ 𝒳_k} 𝔓_k(X, act_k c) = ∑_{X ∈ 𝒳_k} 𝔓_k(X, c)`. -/
theorem sum_accumulatedDeterminant_finsetCongr_of_le (𝒳 : ∀ j, Finset (Finset (C j)))
    (cls : ∀ j, Finset (C j) → Finset (C (j + 1))) (scale : ∀ j, A (j + 1) → A j)
    (Ed : ∀ j, Finset (C j) → A j → ℂ) (σ : ∀ j, C j ≃ C j) (act : ∀ j, A j → A j) (k : ℕ)
    (h𝒳 : ∀ j < k, ∀ X, (σ j).finsetCongr X ∈ 𝒳 j ↔ X ∈ 𝒳 j)
    (hcls : ∀ j < k, ∀ X, cls j ((σ j).finsetCongr X) = (σ (j + 1)).finsetCongr (cls j X))
    (hs : ∀ j < k, ∀ c, scale j (act (j + 1) c) = act j (scale j c))
    (h0 : ∀ j < k, act j 0 = 0)
    (hE : ∀ j < k, ∀ X a, Ed j ((σ j).finsetCongr X) (act j a) = Ed j X a)
    (h𝒳k : ∀ X, (σ k).finsetCongr X ∈ 𝒳 k ↔ X ∈ 𝒳 k) (c : A k) :
    ∑ X ∈ 𝒳 k, accumulatedDeterminant 𝒳 cls scale Ed k X (act k c) =
      ∑ X ∈ 𝒳 k, accumulatedDeterminant 𝒳 cls scale Ed k X c := by
  symm
  refine Finset.sum_equiv (σ k).finsetCongr (fun X ↦ (h𝒳k X).symm) (fun X _ ↦ ?_)
  exact (accumulatedDeterminant_finsetCongr_of_le 𝒳 cls scale Ed σ act k h𝒳 hcls hs h0 hE k
    le_rfl X c).symm

/-- The identification of equal tori commutes with the action of a lattice symmetry on sets of
cubes. -/
theorem map_siteCast_finsetCongr {M M' : ℕ} (h : M = M') (g : AffineSignedPerm (Fin 3))
    (Y : Finset (Fin 3 → ZMod M)) :
    ((MulAction.toPerm g).finsetCongr Y).map (siteCast h).toEmbedding =
      (MulAction.toPerm g).finsetCongr (Y.map (siteCast h).toEmbedding) := by
  simp only [Equiv.finsetCongr_apply, Finset.map_map]
  congr 1
  exact Function.Embedding.ext fun x ↦ siteCast_smul h g x

/-- **The connection scaling commutes with a lattice symmetry read through the identification of
the tori** (the first component of `connectionScale_connectionPairAct`, with the reading of the
output torus of a step as the next level's torus): `(g c)_L = g (c_L)`. -/
theorem connectionScale_fst_connectionAct_linkCongr (L n N' : ℕ) {M' : ℕ} (h : L * n * N' = M')
    (g : AffineSignedPerm (Fin 3)) (c : LatticeLink (Fin 3 → ZMod M') (Fin 3) → ℂ) :
    (connectionScale L n N' ((fun l ↦ connectionAct g c
        (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)), 0)).1 =
      connectionAct g (connectionScale L n N' ((fun l ↦
        c (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3)) l)), 0)).1 := by
  subst h
  simp only [linkCongr_siteCast_rfl]
  have key := congrArg Prod.fst (connectionScale_connectionPairAct L n N' g (c, 0))
  simpa only [connectionPairAct, LinearMap.prodMap_apply, map_zero] using key

/-- The lattice symmetries preserve the wall-connected polymers
(`connected_induce_finsetCongr_toPerm`). -/
theorem finsetCongr_toPerm_mem_connectedPolymers_iff {K : ℕ} [NeZero K]
    (g : AffineSignedPerm (Fin 3)) (Y : Finset (Fin 3 → ZMod K)) :
    (MulAction.toPerm g).finsetCongr Y ∈ connectedPolymers K ↔ Y ∈ connectedPolymers K := by
  rw [mem_connectedPolymers, mem_connectedPolymers]
  exact connected_induce_finsetCongr_toPerm g Y

end Extraction

section FlowCovariance

/-- **The accumulated activities of the flow are covariant under the block symmetries with
coordinate signs** (QED3.tex 31a47c5 l.18350–18352, "Cell … independence follows … from the
determinant translation and reflection symmetries", for the term `∑_X 𝔓_*(X, ·)` of `ℓ₀`; the
wall maps l.17149–17153; `E_j^d` covariant, l.8295–8296), a THEOREM. What it is, said first: the
covariance of `𝔓_{k+1}` under one fine symmetry `g = blockSymm (L L^k M) r b_{k+1}` that moves
the cubes of every level `j ≤ k + 1` by `x ↦ r x + b_j` (the offsets obey
`b_j = L b_{j+1} + c₀ - r c₀`, `c₀ = (⌊L/2⌋, …)`, so that `g = blockSymm (L L^j M) r b_{j+1}` at
every level `j ≤ k`, `blockSymm_mul_eq`), with `r.right = 1` (translations and coordinate
reflections: the form of the wall maps, which move the cubes of the top level). NOT stated here:
the cell copy of the probe as the image of the first cell's probe under its wall map, the coarse
operator's covariance (the `g_D^0` half), the placements (fine translations, not block maps). On
the sides `K'_j = chamberFlowSide L m T K j` with the window `L ∣ M`, `M / L` odd, `4 L < M`, odd
`L ≥ 5` (`M = L^m`), the level conditions `j + 1 ≤ K`, `m + 2 ≤ T + (K - (j + 1))` for `j ≤ k`,
real characters with `χ² = 1` at the levels `j ≤ k`, every mass family and every polymer `X` and
connection `A` of the level `k + 1`: `𝔓_{k+1}(r X + b_{k+1}, g A) = 𝔓_{k+1}(X, A)`. -/
theorem accumulatedDeterminant_flow_succ_finsetCongr_blockSymm {ρ : ℝ} (L m T K : ℕ) [NeZero L]
    (hL : Odd L) (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L)) (h4 : 4 * L < L ^ m)
    (k : ℕ) (hlev : ∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ j < k + 1, ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1) (b : ℕ → Fin 3 → ℤ)
    (hb : ∀ j ≤ k, b j = (L : ℤ) • b (j + 1) + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)))
    (X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k + 1))))
    (A : LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
      (Fin 3) → ℂ) :
    accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        (k + 1) ((MulAction.toPerm (blockSymm 1 r (b (k + 1)))).finsetCongr X)
        (connectionAct (blockSymm (L * L ^ k * L ^ m) r (b (k + 1))) A) =
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        (k + 1) X A := by
  have hside : ∀ j < k + 1, chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) :=
    fun j hj ↦ chamberFlowSide_eq_mul_succ (hlev j hj).1 (hlev j hj).2
  have hK13 : ∀ j < k + 1, 13 ≤ chamberFlowSide L m T K j := by
    intro j hj
    have h1 := (hlev j hj).1
    have h2 := (hlev j hj).2
    unfold chamberFlowSide
    calc 13 ≤ L ^ 2 := by nlinarith
      _ ≤ L ^ (T + (K - j) - m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hodd : ∀ j : ℕ, Odd (L * L ^ j * L ^ m) := fun j ↦ (hL.mul hL.pow).mul hL.pow
  have hgj : ∀ d j, j + d = k →
      blockSymm (L * L ^ j * L ^ m) r (b (j + 1)) =
        blockSymm (L * L ^ k * L ^ m) r (b (k + 1)) := by
    intro d
    induction d with
    | zero =>
      intro j hj
      obtain rfl : j = k := by omega
      rfl
    | succ d ih =>
      intro j hj
      rw [hb (j + 1) (by omega), ← blockSymm_mul_eq (hodd j) hL r (b (j + 1 + 1)),
        show L * (L * L ^ j * L ^ m) = L * L ^ (j + 1) * L ^ m by ring]
      exact ih (j + 1) (by omega)
  have hσ : ∀ j ≤ k, blockSymm 1 r (b j) = blockSymm L r (b (j + 1)) := fun j hj ↦ by
    rw [hb j hj]
    exact blockSymm_one_fineTranslation L r (b (j + 1))
  refine Extraction.accumulatedDeterminant_finsetCongr_of_le
    (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
    (A := fun j ↦ LatticeLink
      (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
    _ _ _ _ (fun j ↦ (MulAction.toPerm (blockSymm 1 r (b j)) :
      Equiv.Perm (Fin 3 → ZMod (L * chamberFlowSide L m T K j))))
    (fun j ↦ ⇑(connectionAct (N := L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))
      (blockSymm (L * L ^ k * L ^ m) r (b (k + 1)))))
    (k + 1) ?h𝒳 ?hcls ?hs ?h0 ?hE (k + 1) le_rfl X A
  case h𝒳 =>
    intro j _ Y
    exact Extraction.finsetCongr_toPerm_mem_connectedPolymers_iff _ Y
  case hcls =>
    intro j hj Y
    simp only [dite_eq_left (hside j hj)]
    rw [hσ j (by omega), image_torusCoarse_finsetCongr hL r (b (j + 1)) Y,
      map_siteCast_finsetCongr]
  case hs =>
    intro j hj c
    simp only [dite_eq_left (hside j hj)]
    exact connectionScale_fst_connectionAct_linkCongr L (L ^ j)
      (L ^ m * chamberFlowSide L m T K j) _ _ c
  case h0 =>
    exact fun j _ ↦ map_zero _
  case hE =>
    intro j hj Y a
    rw [hσ j (by omega), ← hgj (k - j) j (by omega)]
    have h3 : 3 * L ^ m + L ≤ L * (L ^ m * chamberFlowSide L m T K j) :=
      three_mul_add_le_mul_mul_of_thirteen_le (by omega)
        (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (NeZero.ne L))) (hK13 j hj)
    exact chamberDeterminantTerm_connectionAct_blockSymm (ρ := ρ) hL hLM hoddM h4 h3 j (mj j)
      (ej j) (hχ j hj) r (fun μ ↦ by rw [hr, Equiv.Perm.one_apply]) (b (j + 1)) Y a

/-- **The determinant part of `ℓ₀` is invariant under the block symmetries with coordinate
signs** (QED3.tex 31a47c5 l.18350–18352, for `∑_X 𝔓_*(X, ·)` of l.18197), a THEOREM, in the
frame of `accumulatedDeterminant_flow_succ_finsetCongr_blockSymm`, said first (with its list of
what is NOT stated: the probe of the cell `c` as the image of the first cell's probe, the `g_D^0`
half, the placements): `∑_{X ∈ 𝒫_{k+1}} 𝔓_{k+1}(X, g A) = ∑_{X ∈ 𝒫_{k+1}} 𝔓_{k+1}(X, A)` for
`g = blockSymm (L L^k M) r b_{k+1}` and every connection `A` of the level `k + 1`. -/
theorem sum_accumulatedDeterminant_flow_succ_connectionAct_blockSymm {ρ : ℝ} (L m T K : ℕ)
    [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) (hLM : L ∣ L ^ m) (hoddM : Odd (L ^ m / L))
    (h4 : 4 * L < L ^ m)
    (k : ℕ) (hlev : ∀ j, j < k + 1 → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) (mj ej : ℕ → ℝ)
    (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (hχ : ∀ j < k + 1, ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1)
    (r : SignedPerm (Fin 3)) (hr : r.right = 1) (b : ℕ → Fin 3 → ℤ)
    (hb : ∀ j ≤ k, b j = (L : ℤ) • b (j + 1) + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)))
    (A : LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (L ^ m * chamberFlowSide L m T K (k + 1)))))
      (Fin 3) → ℂ) :
    ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        (k + 1) X (connectionAct (blockSymm (L * L ^ k * L ^ m) r (b (k + 1))) A) =
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k + 1)),
      accumulatedDeterminant
        (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j))
        (A := fun j ↦ LatticeLink
          (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) → ℂ)
        (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j))
        (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding
          else ∅)
        (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
          (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j)
            ((fun l : LatticeLink
                (Fin 3 → ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦
              c (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h))
                (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
        (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j)
          (ej j) (αχ j))
        (k + 1) X A := by
  symm
  refine Finset.sum_equiv (MulAction.toPerm (blockSymm 1 r (b (k + 1)))).finsetCongr
    (fun X ↦ (Extraction.finsetCongr_toPerm_mem_connectedPolymers_iff _ X).symm) (fun X _ ↦ ?_)
  exact (accumulatedDeterminant_flow_succ_finsetCongr_blockSymm (ρ := ρ) L m T K hL hL5 hLM
    hoddM h4 k hlev mj ej αχ hχ r hr b hb X A).symm

end FlowCovariance

end AbelianGauge
