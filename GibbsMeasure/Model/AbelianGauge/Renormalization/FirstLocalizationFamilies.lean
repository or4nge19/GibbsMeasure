/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationShift
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FirstLocalizationPhoton
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBlockPhase

/-!
# The first families in the weakening parameters

NLM1 prop:rgnl-finite-locality (QED3.tex 31a47c5 l.11676–11680): "For `G_1` at `k ≥ 1`, the
kernel `M_k(X, ·)` has both indices in `X` and depends on the connection only on bonds meeting
`X`. For `G_2, G_3`, the incoming activity or mass form has ordinary legs in `X` and admissible
pair legs; the substitution by `J_k^# Ψ` introduces `Ψ` only in `Y'_1`." This file proves the
locality premise of the face-adjacent supplier of the first localization
(`Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`) for the families `G₁` and `G₃`,
given that the photon fields agree on the bonds meeting `X ∪ {c | π_k-parameter c ∈ Y}`, and for
`G₂` given in addition that the incoming activity takes the same value at the two shifted
connections.

* `weakenedFirstFamily_congr_of_weakeningCells_of_ne_one`: `G₁`, `G₃` at the source data.
* `weakenedFirstFamily_one_congr_of_weakeningCells`: `G₂` at the source data, from the value of
  the incoming activity at the two shifted connections.
* `interpolate_weakenedFirstFamily_chamber_eq_zero_of_ne_one`: the component restriction `h𝒴` of
  the first localization at the chain for `G₁` and `G₃` (`i ≠ 1`), a theorem.

## References

* NLM1 (*The nonlinear renormalization step*), §5.2, prop:rgnl-finite-locality.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction AffineSignedPerm EuclideanSpace ZMod ExteriorAlgebra Localization

section SourceFamilies

variable {L k N' K sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ) (Γ : Matrix s s ℂ)
  (q a b' α : ℝ) (ℓ₁ : ℕ) [NeZero ℓ₁]

/-- **`G₁` and `G₃` read the weakening parameters only on the attached set** (NLM1
prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11676–11680, at the source data): under the
locality premises of the face-adjacent supplier of the first localization at `(Y, t, t')`, if the
photon fields at the photon parameters of `t` and `t'` agree on the bonds meeting
`X ∪ {c | π_k-parameter c ∈ Y}` and the mass form `y X` has legs admissible for `X`, then
`Gᵢ(X, t) = Gᵢ(X, t')` for `i ≠ 1`: the cell `M_k(X, ·)` reads the connection on the bonds meeting
`X` (`weakenedDiracPrimitive_congr_of_bonds`), and the shift of `y X` is that at `t'`
(`map_pairMap_shiftRows_weakenedFirstFamily_congr_of_weakeningCells`). -/
theorem weakenedFirstFamily_congr_of_weakeningCells_of_ne_one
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
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y) ∨
        cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y)) →
        Zf (fun i ↦ t (.inl i)) l = Zf (fun i ↦ t' (.inl i)) l)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (hy : y X ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ})) {i : Fin 3} (hi : i ≠ 1) :
    weakenedFirstFamily (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf A Cc E y
        i X t =
      weakenedFirstFamily (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf A Cc E y
        i X t' := by
  have hXc : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X) →
        (A + Cc + Zf fun i ↦ t (.inl i)) l = (A + Cc + Zf fun i ↦ t' (.inl i)) l :=
    fun l hl ↦ by
      simp only [Pi.add_apply,
        hZ l (hl.imp (fun h ↦ mem_union_left _ h) fun h ↦ mem_union_left _ h)]
  have hM :
      weakenedDiracCell (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' ℓ₁
        (A + Cc + Zf fun i ↦ t (.inl i)) X =
      weakenedDiracCell (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m Γ
          (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
          (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' ℓ₁
        (A + Cc + Zf fun i ↦ t' (.inl i)) X := by
    have hA : ∀ y μ, (cubeIndex sc K y ∈ X ∨ cubeIndex sc K (y + Pi.single μ 1) ∈ X) →
        (A + Cc + Zf fun i ↦ t (.inl i)) (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) =
          (A + Cc + Zf fun i ↦ t' (.inl i))
            (LatticeLink.equivCubicalCell.symm (linkEquiv (y, μ))) := fun y μ hy ↦ by
      rw [LatticeLink.equivCubicalCell_symm_linkEquiv]
      exact hXc ⟨y, μ⟩ hy
    exact weakenedDiracPrimitive_congr_of_bonds γ w ρ ℓ₁ (m + ρ / 2 * ∑ i, w i) Γ q hL hn hR hk
      hdvd hodd a b'
      (A₁ := fun c ↦ (A + Cc + Zf fun i ↦ t (.inl i)) (LatticeLink.equivCubicalCell.symm c))
      (A₂ := fun c ↦ (A + Cc + Zf fun i ↦ t' (.inl i)) (LatticeLink.equivCubicalCell.symm c)) hA
  fin_cases i
  · simp only [weakenedFirstFamily, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [hM]
  · exact absurd rfl hi
  · simp only [weakenedFirstFamily, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons]
    rw [map_pairMap_shiftRows_weakenedFirstFamily_congr_of_weakeningCells γ w ρ m Γ q a b' α ℓ₁ hL
      hn hR hk hdvd hodd hc ha hat Zf hZ A Cc V V' hy]

/-- **`G₂` reads the weakening parameters only on the attached set, given the value of the incoming
activity at the two shifted connections** (NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5
l.11678–11680, at the source data): under the premises of
`weakenedFirstFamily_congr_of_weakeningCells_of_ne_one`, if `E X (A + Zf(t), 𝒞) = E X (A + Zf(t'),
𝒞)` and this element has legs admissible for `X`, then `G₂(X, t) = G₂(X, t')`. A REDUCTION: the
value condition is the locality of the incoming activity in the connection together with the
membership of both shifted pairs in its domain (the activity is extended by zero off the domain);
it is not proved here. -/
theorem weakenedFirstFamily_one_congr_of_weakeningCells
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
    (V V' : Matrix s s ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (hZ : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y) ∨
        cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ X ∪ univ.filter (fun c ↦ Sum.inr c ∈ Y)) →
        Zf (fun i ↦ t (.inl i)) l = Zf (fun i ↦ t' (.inl i)) l)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * N'))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod K) →
      ExteriorAlgebra ℂ (FirstLeg (L ^ k * (L * N')) sc s (Fin 3 → ZMod (L * N')) ×ₗ Fin 2 → ℂ))
    (hE : E X (A + Zf fun i ↦ t (.inl i), Cc) = E X (A + Zf fun i ↦ t' (.inl i), Cc))
    (hEs : E X (A + Zf fun i ↦ t' (.inl i), Cc) ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (torusCast _) sc K X ξ})) :
    weakenedFirstFamily (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf A Cc E y
        1 X t =
      weakenedFirstFamily (sc := sc) γ w ρ (torusCast _) L (torusBlockIndex (L ^ k) (L * N')) m
        Γ (nestedPhaseMap (torusCast _) L k torusLift) (torusBlockIndex L N')
        (expPhaseC q (coarseTransportMap (torusCast _) L k (L * N'))) q a b' α ℓ₁ V V' Zf A Cc E y
        1 X t' := by
  simp only [weakenedFirstFamily, Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [hE, map_pairMap_shiftRows_weakenedFirstFamily_congr_of_weakeningCells γ w ρ m Γ q a b' α ℓ₁ hL
    hn hR hk hdvd hodd hc ha hat Zf hZ A Cc V V' hEs]

end SourceFamilies

/-- **The component restriction `h𝒴` of the first localization at the chain, for `G₁` and `G₃`**
(NLM1 prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11593 with the proof l.11602–11692, at a
level `k ≥ 1`, `L > 1` odd, `L ∣ M`, `M/L` odd, `4 L < M`): for every photon basis `bE`, box point
`z`, connections `A`, `𝒞`, activity `E`, mass form `y` with legs admissible for `X`, every
connected `X` and every `P` with `Y'(X, P) = X ∪ ⋃_{q ∈ P} N q` not connected, the interpolated
term of `G₁` and of `G₃` vanishes. Proof: the face-adjacent supplier
(`Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj`) with its locality premise from
`weakenedFirstFamily_congr_of_weakeningCells_of_ne_one`, the photon field in the parameters
(`weakenedBasisFluctuation_apply_congr_of_weakeningCells`, on the bonds meeting `X` and the
fermion cubes of `Y`). `G₂` is not covered here. -/
theorem interpolate_weakenedFirstFamily_chamber_eq_zero_of_ne_one {L : ℕ} [NeZero L] (hL : Odd L)
    (hL1 : 1 < L) {k : ℕ} (hk : 1 ≤ k) {M K' : ℕ} [NeZero M] [NeZero K'] (hLM : L ∣ M)
    (hML : 4 * L < M) (hodd : Odd (M / L))
    [LinearOrder (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))))] (ρ m₀ q α : ℝ) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (z : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') → ℝ)
    (A Cc : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ)
    (E : Finset (Fin 3 → ZMod (L * K')) →
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (M * K')))) (Fin 3) → ℂ) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    (y : Finset (Fin 3 → ZMod (L * K')) → ExteriorAlgebra ℂ
      (FirstLeg (L ^ k * (L * (M * K'))) (L ^ k * M) (Fin 2 ⊕ Fin 2)
      (Fin 3 → ZMod (L * (M * K'))) ×ₗ Fin 2 → ℂ))
    {X : Finset (Fin 3 → ZMod (L * K'))}
    (hy : y X ∈ supportAlg ℂ (Set.range Sum.inl ∪
      Sum.inr '' {ξ | IsActivityLeg (ZMod.torusCast (L ^ k * (L * (M * K')))) (L ^ k * M) (L * K') X
        ξ}))
    (hX : X ∈ connectedPolymers (L * K'))
    {P : Finset (((Fin 3 → ZMod (L * K')) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod (L * K')))}
    (hXP : X ∪ P.biUnion (Polymer.weakeningCells L) ∉ connectedPolymers (L * K'))
    {i : Fin 3} (hi : i ≠ 1) :
    interpolate ({c | Polymer.weakeningCells L c ⊆ X} : Finset _) P
      (weakenedFirstFamily chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
        (ZMod.torusCast (L ^ k * (L * (M * K')))) L (torusBlockIndex (L ^ k) (L * (M * K'))) m₀
        chamberGammaFive
        (nestedPhaseMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k ZMod.torusLift)
        (torusBlockIndex L (M * K'))
        (expPhaseC q
          (coarseTransportMap (ZMod.torusCast (L ^ k * (L * (M * K')))) L k (L * (M * K')))) q
        (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k) α (L ^ k)
        (Complex.I • chamberGamma 1) (-(Complex.I • chamberGamma 1))
        (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) A Cc E y i X) = 0 := by
  have hn : L ^ k * M * (L * K') = L ^ k * (L * (M * K')) := by ring
  have hR : 2 * (L * L ^ k) ≤ L ^ k * M := by
    rw [show 2 * (L * L ^ k) = L ^ k * (2 * L) by ring]
    exact Nat.mul_le_mul_left _ (by omega)
  have hk' : L * L ^ k ∣ L ^ k * M := by
    rw [mul_comm L (L ^ k)]
    exact Nat.mul_dvd_mul_left _ hLM
  have hodd' : Odd (L ^ k * M / (L * L ^ k)) := by
    rwa [mul_comm L (L ^ k), Nat.mul_div_mul_left _ _ (pow_pos (NeZero.pos L) k)]
  refine Polymer.interpolate_weakeningCells_eq_zero_of_not_connected_adj
    (mem_connectedPolymers.1 hX) (fun h ↦ hXP (mem_connectedPolymers.2 h))
    fun Y t t' hc ha hat ↦ ?_
  refine weakenedFirstFamily_congr_of_weakeningCells_of_ne_one chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ m₀ chamberGammaFive q (1 / ((L ^ k : ℕ) : ℝ)) (blockPenaltyCoeff L k)
    α (L ^ k) hL hn hR hk' hk' hodd' hc ha hat _ _
    (weakenedBasisFluctuation (L ^ k) L M (L * K') M K' k bE z) (fun l hl ↦ ?_) A Cc E y hy hi
  refine weakenedBasisFluctuation_apply_congr_of_weakeningCells hL hL1 hk hLM bE z hc ha hat
    (fun d hd ↦ ?_) l hl
  rcases mem_union.1 hd with hd | hd
  · exact Or.inl hd
  · exact Or.inr ⟨Sum.inr d, (mem_filter.1 hd).2,
      show d ∈ ({d} : Finset (Fin 3 → ZMod (L * K'))) from mem_singleton_self d⟩

end AbelianGauge
