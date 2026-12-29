/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityLocality

/-!
# The shift `J_k^#` of the first localization in the fermion parameters

NLM1 prop:rgnl-finite-locality (QED3.tex 31a47c5 l.11637–11645, l.11657–11661): "For a chamber
site `x = (c, g)` at distance at most `1` from `Y'_1`, the fermion row is zero unless every
parameter cube meeting `K_c` is present […] The row of `H_k(s'', B)`, and its barred counterpart,
then has columns in that component" and "the preceding row argument applies to every row used in
`J_k^#`". The rows of `J_k^#(B', B; s'')` at a leg admissible for `Y` read the fermion parameters
`s''` only on `Y` when `Y` is closed under wall-adjacent cubes active under either parameter vector
(the activity-free row congruences `AffineSignedPerm.weakenedMeanField_row_congr`,
`AffineSignedPerm.barWeakenedMeanField_row_congr`).

* `weakenedSharpShift_apply_congr_of_params`, `barWeakenedSharpShift_apply_congr_of_params`: the
  rows of `J_k^#`, `J̄_k^#` at an admissible leg, at the source data, in the parameters.
* `map_pairMap_shiftRows_weakenedSharpShift_congr_of_params`: the shift of an element with legs
  admissible for `Y`, in the connections and the parameters jointly.
* `map_pairMap_shiftRows_weakenedFirstFamily_congr_of_weakeningCells`: under the locality premises
  of the face-adjacent supplier, at `Yc = X ∪ {c | π_k-parameter c ∈ Y}` (no activity form of the
  rows is needed: the cubes of `X` outside `Y` are inactive under both parameter vectors).

## References

* NLM1 (*The nonlinear renormalization step*), §5.2, prop:rgnl-finite-locality.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction AffineSignedPerm EuclideanSpace ZMod ExteriorAlgebra

section SourceParams

variable {L k N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **The rows of `J_k^#` at the legs admissible for `Y` read the fermion parameters only on `Y`,
at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11637–11645 and
l.11657–11661): if `Y` is closed under wall-adjacent cubes active under `t` or `t'` and `t = t'`
on `Y`, the row of `J_k^#(B', B; t)` at a leg admissible for `Y` is that of `J_k^#(B', B; t')`
(the columns of the evaluations at an admissible leg read rows of `H_k` at sites attached to `Y`,
`evalMatrix_holderQuotient_apply_congr_of_isActivityLeg`, and those rows are congruent,
`weakenedMeanField_row_congr`, with the sup range `L ℓ` of the penalized operator). -/
theorem weakenedSharpShift_apply_congr_of_params (hn : sc * K = L ^ k * (L * N'))
    (hR : 2 * (L * L ^ k) ≤ sc) {t t' : (Fin 3 → ZMod K) → ℂ} {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ →
      t c₁ ≠ 0 ∨ t' c₁ ≠ 0 → c₁ ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    (B' B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    {ξ : ActivityLeg (L ^ k * (L * N')) sc s} (hξ : IsActivityLeg (torusCast _) sc K Y ξ)
    (j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ B' B t (Sum.inr ξ) j =
      weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ B' B t' (Sum.inr ξ) j := by
  have hp : ∀ μ : Fin 3, torusCast (L ^ k * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    torusCast_single _
  have h2 : 2 ≤ sc :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne (L * L ^ k)))) hR
  have hrow : ∀ B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ,
      ∀ x : ChamberSite (L ^ k * (L * N')) × s,
      (∀ c, cosCubePartition sc c x.1.1 ≠ 0 → (cubeNeighbours c ∩ Y).Nonempty) →
      weakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N'))
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift)
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) t x =
        weakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N'))
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift)
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) t' x :=
    fun B₀ x hx ↦ weakenedMeanField_row_congr γ w ρ (torusCast _) L ℓ₁
      (torusBlockIndex (L ^ k) (L * N')) (m + ρ / 2 * ∑ i, w i) Γ (torusBlockIndex L N') _ a b'
      _ _ hn (by omega)
      (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ _ Γ _ _ _ h) hR Y t t'
      hY htt' x hx
  rcases j with e | j
  · simp only [weakenedSharpShift, fromBlocks_apply₂₁, transpose_apply, Matrix.sub_apply]
    rw [evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ (hrow B') _ q
        (fun _ _ ↦ rfl) e,
      evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ (hrow B) _ q
        (fun _ _ ↦ rfl) e]
  · simp only [weakenedSharpShift, fromBlocks_apply₂₂, Matrix.zero_apply]

/-- **The rows of `J̄_k^#` at the legs admissible for `Y` read the fermion parameters only on `Y`,
at the source data** (NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11641–11645: "The row of
`H_k(s'', B)`, and its barred counterpart"): as `weakenedSharpShift_apply_congr_of_params`, with
the rows of `H̄_k = (1 ⊗ V') H_k(-B) (1 ⊗ V)` (`barWeakenedMeanField_row_congr`) and the transports
of `-B'`, `-B`. -/
theorem barWeakenedSharpShift_apply_congr_of_params (hn : sc * K = L ^ k * (L * N'))
    (hR : 2 * (L * L ^ k) ≤ sc) {t t' : (Fin 3 → ZMod K) → ℂ} {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ →
      t c₁ ≠ 0 ∨ t' c₁ ≠ 0 → c₁ ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c) (V V' : Matrix s s ℂ)
    (B' B : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    {ξ : ActivityLeg (L ^ k * (L * N')) sc s} (hξ : IsActivityLeg (torusCast _) sc K Y ξ)
    (j : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) :
    barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' B' B t (Sum.inr ξ) j =
      barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
        (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
        (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a
        b' α ℓ₁ V V' B' B t' (Sum.inr ξ) j := by
  have hp : ∀ μ : Fin 3, torusCast (L ^ k * (L * N')) (Pi.single μ 1) = Pi.single μ 1 :=
    torusCast_single _
  have h2 : 2 ≤ sc :=
    le_trans (Nat.mul_le_mul_left 2 (Nat.one_le_iff_ne_zero.2 (NeZero.ne (L * L ^ k)))) hR
  have hrow : ∀ B₀ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ,
      ∀ x : ChamberSite (L ^ k * (L * N')) × s,
      (∀ c, cosCubePartition sc c x.1.1 ≠ 0 → (cubeNeighbours c ∩ Y).Nonempty) →
      barWeakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N'))
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift)
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) V V' t x =
        barWeakenedMeanField γ w ρ (torusCast _) L ℓ₁ (torusBlockIndex (L ^ k) (L * N'))
          (m + ρ / 2 * ∑ i, w i) sc Γ cubeNeighbours (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) a b'
          (expLinkC q fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c))
          (expPhaseC q (nestedPhaseMap (torusCast _) L k torusLift)
            fun c ↦ B₀ (LatticeLink.equivCubicalCell.symm c)) V V' t' x :=
    fun B₀ x hx ↦ barWeakenedMeanField_row_congr γ w ρ (torusCast _) L ℓ₁
      (torusBlockIndex (L ^ k) (L * N')) (m + ρ / 2 * ∑ i, w i) Γ (torusBlockIndex L N') _ a b'
      _ _ V V' hn (by omega)
      (fun _ _ h ↦ torusSupDist_le_of_penalizedOperatorC_torusBlocks γ w ρ _ Γ _ _ _ h) hR Y t t'
      hY htt' x hx
  rcases j with e | j
  · simp only [barWeakenedSharpShift, fromBlocks_apply₂₁, transpose_apply, Matrix.sub_apply]
    rw [evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ (hrow B') _ q
        (B₁ := -B') (B₂ := -B') (fun _ _ ↦ rfl) e,
      evalMatrix_holderQuotient_apply_congr_of_isActivityLeg hp hn h2 hξ (hrow B) _ q
        (B₁ := -B) (B₂ := -B) (fun _ _ ↦ rfl) e]
  · simp only [barWeakenedSharpShift, fromBlocks_apply₂₂, Matrix.zero_apply]

/-- **The `J_k^#` shift of an element with legs admissible for `Y` reads the connections only on
the bonds meeting `Y` and the fermion parameters only on `Y`, at the source data** (NLM1
prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11637–11645 and l.11657–11661; the shift
`ψ^# ↦ ψ^# + J_k^# Ψ` of `G₂`, `G₃`): if `Y` is closed under wall-adjacent cubes active under `t`
or `t'`, `t = t'` on `Y`, and the connections agree on the bonds meeting `Y`, the shifts at
`(B₁', B₁; t)` and `(B₂', B₂; t')` agree on the subalgebra of the unit labels and the legs
admissible for `Y` (`map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds` for the connections,
then the rows in the parameters, `weakenedSharpShift_apply_congr_of_params`,
`barWeakenedSharpShift_apply_congr_of_params`). -/
theorem map_pairMap_shiftRows_weakenedSharpShift_congr_of_params
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))] (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {t t' : (Fin 3 → ZMod K) → ℂ}
    {Y : Finset (Fin 3 → ZMod K)}
    (hY : ∀ c₀ ∈ Y, ∀ c₁, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj c₀ c₁ →
      t c₁ ≠ 0 ∨ t' c₁ ≠ 0 → c₁ ∈ Y) (htt' : ∀ c ∈ Y, t c = t' c)
    {B₁' B₂' : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB' : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁' l = B₂' l)
    {B₁ B₂ : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ}
    (hB : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        B₁ l = B₂ l) (V V' : Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K Y ξ})) :
    ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ B₁' B₁ t))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' B₁' B₁ t))) x =
      ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ B₂' B₂ t'))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' B₂' B₂ t'))) x := by
  rw [map_pairMap_shiftRows_weakenedSharpShift_congr_of_bonds γ w ρ m Γ q a b' α ℓ₁ hL hn hR hk
    hdvd hodd (fun c₀ hc₀ c₁ hadj ht ↦ hY c₀ hc₀ c₁ hadj (Or.inl ht)) hB' hB V V' hx]
  refine map_congr_of_mem_supportAlg (fun v hv ↦ pairMap_congr_of_mem_supportSpan ?_ ?_ hv) hx
  · rintro j (⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩) i
    · have hu : (Sum.inl u : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) ∉
          activityLegSet := by simp [activityLegSet]
      simp only [shiftRows, Matrix.of_apply, hu, ↓reduceIte]
    · simp only [shiftRows, Matrix.of_apply,
        weakenedSharpShift_apply_congr_of_params γ w ρ m Γ q a b' α ℓ₁ hn hR hY htt' B₂' B₂ hξ i]
  · rintro j (⟨u, rfl⟩ | ⟨ξ, hξ, rfl⟩) i
    · have hu : (Sum.inl u : FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N'))) ∉
          activityLegSet := by simp [activityLegSet]
      simp only [shiftRows, Matrix.of_apply, hu, ↓reduceIte]
    · simp only [shiftRows, Matrix.of_apply,
        barWeakenedSharpShift_apply_congr_of_params γ w ρ m Γ q a b' α ℓ₁ hn hR hY htt' V V' B₂'
          B₂ hξ i]

/-- **The `J_k^#` shift of the first families in the weakening parameters** (NLM1
prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11637–11645 and l.11676–11680: "the substitution by
`J_k^# Ψ` introduces `Ψ` only in `Y'_1`"), under the locality premises of the face-adjacent
supplier of the first localization
(`Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`): let the parameters `t`, `t'`
agree on a set `Y` closed under stepping to active parameters whose cells meet or are
wall-adjacent to a cell of a member, and containing the active parameters attached to `X`. Put
`Yc = X ∪ {c | π_k-parameter c ∈ Y}`: a cube of `X` whose fermion parameter is not in `Y` is
inactive under both vectors, so their fermion parts agree on `Yc`, and `Yc` is closed under
wall-adjacent active cubes. If the photon fields `Zf` at the photon parameters of `t`, `t'` agree
on the bonds meeting `Yc`, the shift `ψ^# ↦ ψ^# + J_k^#(A + 𝒞 + Zf, A + 𝒞; s'') Ψ` of an element
with legs admissible for `X` is the same at `t` and `t'`. -/
theorem map_pairMap_shiftRows_weakenedFirstFamily_congr_of_weakeningCells
    [LinearOrder (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')))] (hL : Odd L)
    (hn : sc * K = L ^ k * (L * N')) (hR : 2 * (L * L ^ k) ≤ sc) (hk : L * L ^ k ∣ sc)
    (hdvd : L * ℓ₁ ∣ sc) (hodd : Odd (sc / (L * ℓ₁))) {K' : ℕ} {X : Finset (Fin 3 → ZMod K)}
    {Y : Finset (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K))}
    {t t' : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ}
    (hc : ∀ q ∈ Y, ∀ q', (∃ u ∈ Polymer.weakeningCells L q, ∃ v ∈ Polymer.weakeningCells L q',
      u = v ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj u v) →
        t q' ≠ 0 ∨ t' q' ≠ 0 → q' ∈ Y)
    (ha : ∀ q ∈ Y, t q = t' q)
    (hat : ∀ q, t q ≠ 0 ∨ t' q ≠ 0 → (∃ u ∈ Polymer.weakeningCells L q, ∃ x ∈ X,
      u = x ∨ (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj u x) → q ∈ Y)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y) ∨
        cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y)) →
        Zf (fun i ↦ t (.inl i)) l = Zf (fun i ↦ t' (.inl i)) l)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) (V V' : Matrix s s ℂ)
    {x : ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ})) :
    ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ (A + Cc + Zf fun i ↦ t (.inl i)) (A + Cc) fun c ↦ t (.inr c)))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' (A + Cc + Zf fun i ↦ t (.inl i)) (A + Cc) fun c ↦ t (.inr c)))) x =
      ExteriorAlgebra.map (pairMap (shiftRows activityLegSet
          (weakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ (A + Cc + Zf fun i ↦ t' (.inl i)) (A + Cc) fun c ↦ t' (.inr c)))
        (shiftRows activityLegSet
          (barWeakenedSharpShift (K := K) (sc := sc) γ w ρ (torusCast _) L
            (torusBlockIndex (L ^ k) (L * N')) m Γ (nestedPhaseMap (torusCast _) L k torusLift)
            (torusBlockIndex L N') (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N')))
            q a b' α ℓ₁ V V' (A + Cc + Zf fun i ↦ t' (.inl i)) (A + Cc)
            fun c ↦ t' (.inr c)))) x := by
  classical
  have hmem : ∀ c, c ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y) ↔ c ∈ X ∨ Sum.inr c ∈ Y := by
    simp
  have hcell : ∀ c : Fin 3 → ZMod K, c ∈ Polymer.weakeningCells L
      (Sum.inr c : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) :=
    fun c ↦ show c ∈ ({c} : Finset (Fin 3 → ZMod K)) from mem_singleton_self c
  refine map_pairMap_shiftRows_weakenedSharpShift_congr_of_params γ w ρ m Γ q a b' α ℓ₁ hL hn hR
    hk hdvd hodd (Y := X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y)) ?_ ?_ ?_ (fun _ _ ↦ rfl) V V'
    (supportAlg_mono (Set.union_subset_union_right _ (Set.image_mono fun _ hξ ↦
      IsActivityLeg.mono subset_union_left hξ)) hx)
  · intro c₀ hc₀ c₁ hadj hact
    rw [hmem] at hc₀ ⊢
    right
    rcases hc₀ with hc₀ | hc₀
    · exact hat _ hact ⟨c₁, hcell c₁, c₀, hc₀, Or.inr hadj.symm⟩
    · exact hc _ hc₀ _ ⟨c₀, hcell c₀, c₁, hcell c₁, Or.inr hadj⟩ hact
  · intro c hc₀
    by_cases hY : Sum.inr c ∈ Y
    · exact ha _ hY
    · rcases (hmem c).1 hc₀ with hcX | hcY
      · have h0 : ¬ (t (Sum.inr c) ≠ 0 ∨ t' (Sum.inr c) ≠ 0) :=
          fun hact ↦ hY (hat _ hact ⟨c, hcell c, c, hcX, Or.inl rfl⟩)
        obtain ⟨h1, h2⟩ := not_or.1 h0
        rw [not_not.1 h1, not_not.1 h2]
      · exact absurd hcY hY
  · intro l hl
    simp only [Pi.add_apply, hZ l hl]

end SourceParams

end AbelianGauge
