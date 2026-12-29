/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairOutputActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FamilyTrajectoryOutputActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairIntegratedStepExternal

/-!
# The output activity of the step is the next activity of the trajectory at an external connection

QED3.tex 31a47c5 thm:term-density, proof l.14174–14186, at the external field of l.14051–14055
(`a^{[j]} ∈ 𝔛_j` for every level): the density that the integrated step outputs at `(A', 𝒞')`,
`𝒞' ∈ 𝔛_{j+2}`, is the density of level `j + 2` of the pair trajectory at the transported pair,
with the trajectory's activity and an external family of the same sum at the two connections.

* `AbelianGauge.chamberTerminalDensity_castSide_of_external`: the side change of the step output
  at an external connection and its transport.
* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_stepActivityOf_eq_of_external`.
* `AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_of_external`.

## References

* QED3.tex 31a47c5: l.12651–12653, l.12709–12715, l.13377, l.13536–13540, l.14051–14055,
  l.14174–14186.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace
  Filter Topology

namespace AbelianGauge

open Extraction Polymer

/-- **The side change of the step output at an external connection** (QED3.tex 31a47c5
l.14182–14186 with l.13420–13421, at the external field of l.14051–14055): for equal torus data
`n = n'`, `N = N'`, `K = K'`, `e = e'`, the integrated density on the side `N'` at the activity
`chamberRealActivitySpace.castSide … F`, the field `linkTransport A` and an external connection
`𝒞'` of the torus `n' N'` whose transport to the torus `n N` is `𝒞`, with an external family `𝔓'`
such that `∑_{X ∈ 𝒫'} 𝔓'(X, 𝒞') = ∑_{X ∈ 𝒫} 𝔓(X, 𝒞)`, equals the density on the side `N` at `F`,
`A` and `𝒞`. GENERALISATION of `chamberTerminalDensity_castSide` (the zero external connection). -/
theorem chamberTerminalDensity_castSide_of_external (ρ μk : ℝ) (L k : ℕ) [NeZero L]
    {n N M K n' N' K' : ℕ} [NeZero n] [NeZero N] [NeZero K] [NeZero n'] [NeZero N'] [NeZero K']
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] {e e' ε α κ R₀ : ℝ}
    [Fact (∀ g : ActivityLeg (n * N) (n * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    [Fact (∀ g : ActivityLeg (n' * N') (n' * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
      0 < (activityLegWeight (e' ^ (-1 / 4 : ℝ)) (e' ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal)]
    (hn : n = n') (hN : N = N') (hK : K = K') (he : e = e') (hT : n * N = L ^ k * N)
    (hT' : n' * N' = L ^ k * N') (hnN : n * N = n' * N')
    (F : chamberRealActivitySpace n N M K e ε α κ R₀)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓 : Finset (Fin 3 → ZMod K) → (LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ) → ℂ)
    (𝔓' : Finset (Fin 3 → ZMod K') → (LatticeLink (Fin 3 → ZMod (n' * N')) (Fin 3) → ℂ) → ℂ)
    (C : LatticeLink (Fin 3 → ZMod (n * N)) (Fin 3) → ℂ)
    (C' : LatticeLink (Fin 3 → ZMod (n' * N')) (Fin 3) → ℂ)
    (hC : ∀ l, C' (LatticeLink.congr (siteCast (ι := Fin 3) hnN) (Equiv.refl (Fin 3)) l) =
      C l)
    (h𝔓 : ∑ X ∈ connectedPolymers K', 𝔓' X C' = ∑ X ∈ connectedPolymers K, 𝔓 X C)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    chamberTerminalDensity ρ μk L k N' (n' * M) hT' (fun x ↦ cubeIndex (n' * M) K' x.1) e' α αχ
        εv m (connectedPolymers K') 𝔓'
        (extendFamily _ (chamberRealActivitySpace.castSide hn hN hK he F).1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace _)) (linkTransport hN A) C' =
      chamberTerminalDensity ρ μk L k N (n * M) hT (fun x ↦ cubeIndex (n * M) K x.1) e α αχ εv m
        (connectedPolymers K) 𝔓 (extendFamily _ F.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A C := by
  subst hn hN hK he
  have hCC : C' = C := by
    funext l
    have hl : LatticeLink.congr (siteCast (ι := Fin 3) hnN) (Equiv.refl (Fin 3)) l = l := by
      rw [LatticeLink.congr_apply, Equiv.refl_apply,
        show siteCast (ι := Fin 3) hnN l.site = l.site from siteCast_rfl l.site]
    rw [← hC l, hl]
  subst hCC
  exact chamberTerminalDensity_congr_of_apply_eq ρ μk L k N (n * M) hT _ e α αχ εv m _ 𝔓' 𝔓 _ _
    _ _ A _ h𝔓 fun _ ↦ rfl

/-- The family twin of `exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_of_external`,
said first: its statement with a sequence `Z` of photon fluctuation families (one per level) in the
place of the torus's own `weakenedBasisFluctuation`, bound after the hypotheses on the scales with
the PREMISE that its member at each level `i < k_*` is a weakened photon fluctuation family at the
radii of the step (polydisc `M^{1/54}`, box `v̂_{K-i}^{p₀}`, charge `e_i`) when the level data are
non-degenerate; the trajectory objects at `Z` (`chamberFlowPairActivityOf`,
`chamberFlowPairProducedOf`, `chamberFlowPairVacuumOf`, `chamberActivityLogarithmOf` at `Z (j +
1)`). The print's lines are those of that statement (QED3.tex 31a47c5; the family:
eq:rgnl-weakened-photon l.11271–11276). Statement and proof are those of the statement that follows
under that substitution, with the family pieces in the place of the native ones
(`exists_chargeCeiling_chamberFlowPairActivityOf_eq_castSide_of_rate`,
`pairStepSum_eq_stepActivity_of_family`); the statement that follows is its instance at the torus's
own sequence (`chamberFlowPairActivityOf_weakenedBasisFluctuation`), the premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. NARROWER THAN
THE PRINT: the photon fluctuation family only. -/
theorem exists_chargeCeiling_chamberTerminalDensity_stepActivityOf_eq_of_external
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ (Z : ∀ j : ℕ,
          ((Fin 3 → ZMod (L ^ m * chamberFlowSide L m T K j)) × κb ⊕
              NoncentralFace (Fin 3) L (L ^ m * chamberFlowSide L m T K j) → ℝ) →
            ((Fin 3 → ZMod (L * chamberFlowSide L m T K j)) ⊕
              (Fin 3 → ZMod (chamberFlowSide L m T K j)) → ℂ) →
            LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j))))
              (Fin 3) → ℂ),
      (∀ i < stopLevel L m r T K vK, 1 < L ∧ 0 < depthLogCharge L vK (K - i) ∧ i + 1 ≤ K ∧
          m + 2 ≤ T + (K - (i + 1)) →
        IsWeakenedFluctuationFamily L i (L ^ m) (chamberFlowSide L m T K i) bE
          (((L ^ m : ℕ) : ℝ) ^ (1 / 54 : ℝ)) (depthLogCharge L vK (K - i) ^ p0)
          (Real.exp (-depthLogCharge L vK (K - i))) ε α (Z i)) →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
      ∀ (m₀ : ℝ), m₀ = depthMass L mbar K →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        αχ = (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) →
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ (j + 1))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 3 * ε)) →
      ∀ C₂ : LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ,
        (∀ l, C₂ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ (j + 1) *
            (L ^ m * chamberFlowSide L m T K (j + 1)) =
              L ^ (j + 1 + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) by
            rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)) (Equiv.refl (Fin 3)) l) =
          C' l) →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓' X C₂ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)), 𝔓 X C' →
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
      ∀ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) (Z (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K -
                  (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
                (j + 1)).1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1) * L ^ m)
          (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithmOf ![6, 6 * √2, 6 * √2, 6] ρ L α (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) (Z (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K -
                  (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ
                (j + 1)).1.1))
          h𝓔p A' C' =
        chamberTerminalDensity ρ μk L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') C₂ := by
  intro κd hκd1 hκd2 ε hε hεbar hα
  refine (exists_chargeCeiling_chamberFlowPairActivityOf_eq_castSide_of_rate hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα).mono fun m hm p0 ↦ ?_
  obtain ⟨ē, hē, H⟩ := hm p0
  refine ⟨ē, hē, fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ hμ j hj h ↦ ?_⟩
  obtain ⟨F, hF, hcast⟩ := (H r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop Z hZ μ
    hμ).2.2 j hj h
  intro m₀ hm₀ αχ hαχ μk αχ' εv ms 𝔓 𝔓' C' hC' C₂ hC h𝔓 A' hA' h𝓔p
  subst hm₀ hαχ
  have hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
  have he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
  have hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
  have hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
  have hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
  have hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
  have hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
  have hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
  have hpos : (0 : ℝ) < (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) :=
    mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.2 (NeZero.pos L)) _) (Real.exp_pos _)
  have hdom := Set.mk_mem_prod (prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq L
    (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1)) (L ^ m) (L * L ^ (j + 1)) (by ring) hpos
    (Real.rpow_pos_of_pos hpos (-1 + 2 * ε)) (Real.rpow_pos_of_pos hpos (-1 + 3 * ε)) hA').1 hC'
  have hside := chamberTerminalDensity_castSide_of_external ρ μk L (j + 1 + 1)
    (pow_succ' L (j + 1)).symm
    (show L ^ m * chamberFlowSide L m T K (j + 1) =
        L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1)) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    (chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2)
    (show (L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1))) =
        Real.exp (-depthLogCharge L vK (K - (j + 1 + 1))) by
      have hs : K - (j + 1) = K - (j + 1 + 1) + 1 := by omega
      rw [hs, ← exp_neg_depthLogCharge_succ_mul_sqrt (NeZero.pos L) (K - (j + 1 + 1)),
        Real.sqrt_eq_rpow, mul_comm])
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring) rfl
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
        L ^ (j + 1 + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) by
      rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)
    F αχ' εv ms 𝔓 𝔓' C' C₂ hC h𝔓 A'
  refine (chamberTerminalDensity_congr_of_apply_eq ρ μk L (j + 1 + 1)
    (L ^ m * chamberFlowSide L m T K (j + 1)) (L * L ^ (j + 1) * L ^ m)
    (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
      L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
    (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
    ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
    (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓 𝔓 _ (extendFamily _ F.1.1) h𝓔p
    (extendFamily_mem_even_of_mem_chamberActivitySpace
      (chamberRealActivitySpace.val_mem_chamberActivitySpace F)) A' C' rfl fun X ↦ ?_).trans
    (hside.symm.trans ?_)
  · exact ((extendFamily_apply_of_mem F.1.1 hdom).trans
      ((congrFun (congrFun hF X) ⟨_, hdom⟩).trans ((restrictFamily_apply _ _ X ⟨_, hdom⟩).trans
        (pairStepSum_eq_stepActivity_of_family ρ L α (L ^ m) (j + 1)
          (chamberFlowSide L m T K (j + 1)) (Z (j + 1))
          (hd := fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset)
          (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1))))
          (depthLogCharge L vK (K - (j + 1)) ^ p0) (μ (j + 1))
          (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar p0 Z μ (j + 1)).1.1 X _)))).symm
  · exact congrArg (fun x : chamberFlowPairSpace L m T K vK ε α κd (j + 1 + 1) ↦
      chamberTerminalDensity ρ μk L (j + 1 + 1)
        (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
          y.1)
        (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
        (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓' (extendFamily _ x.1.1)
        (extendFamily_mem_even_of_mem_chamberActivitySpace
          (chamberRealActivitySpace.val_mem_chamberActivitySpace x))
        (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') C₂)
      hcast.symm

/-- WEAKER than the print, said first: only the activity part of "Its coupling maps are the actual
trajectory maps" (l.14185–14186) is stated, as in
`exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_chamberFlowPairActivity_of_rate`: the
reference mass `μ_k`, the output character `α_χ'`, the vacuum `ε^v` and the mass `m_s` are free and
the same on both sides; the external families are two families, `𝔓` on the output side of the step
and `𝔓'` on the native side of level `j + 2`, tied only by the hypothesis that their sums agree at
the two connections; the print's external field `a^{[j+2]}` is not an object here: the statement is
for every `𝒞' ∈ 𝔛_{j+2}` of the output torus of the step and every connection `𝒞₂` of the native
torus whose transport is `𝒞'`. The frame is that of
`exists_chargeCeiling_chamberFlowPairActivity_eq_castSide_of_rate` (an existential threshold on
`m`, a ceiling `ē` asked of `e_{k_*}`, the hypotheses of prop:rgfl-scales); `4 ^ 8 ≤ L` and
`2400 ≤ L ^ (1/8 - 3/400)` are binders, and they follow from the print's condition
`c_fl L^{-3/8+6/200} ≤ 1/16` (l.13377) (`four_pow_le_and_le_rpow_of_flowParameter`).
GENERALISATION of that statement: every `𝒞' ∈ 𝔛_{j+2}` in place of the zero external connection.

**The output density of the step at an external connection is the next density of the pair
trajectory** (QED3.tex 31a47c5 thm:term-density, proof l.14182–14186, along eq:rgfl-slot-recursion
l.13536–13540 and eq:rgnl-full-step l.12651–12653, at the external field of l.14051–14055): for
every level `j + 1 < k_*`, every background `A' ∈ Dom_{j+2}` and every external connection
`𝒞' ∈ 𝔛_{j+2}` of the output torus of the step, the density of level `j + 2` on the output side,
with the activity `stepActivity` of `𝓔_{j+1}`, at `(A', 𝒞')` equals the density of level `j + 2`
on its native side, with the activity `𝓔_{j+2}` of the pair trajectory, at `linkTransport A'` and
`𝒞₂`. Proof: as at the zero connection, with the pair `(H A', 𝒞')` in `R̃_{j+2} × 𝔛_{j+2}` (a
product: `prod_zero_mem_connectionDomain_of_mem_chamberPhotonDomain_of_eq` for the first factor)
and `chamberTerminalDensity_castSide_of_external`.
Lean proof: the instance of the family twin above at the torus's own sequence of photon
families, its premise by
`exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation`. -/
theorem exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_of_external
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 200 → 1 - ε < α →
      ∀ᶠ m in atTop, ∀ p0 : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (r T K : ℕ) (vK mbar : ℝ), 1 ≤ vK → 2 ≤ r →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ μ : ℕ → ℝ, (∀ i < stopLevel L m r T K vK,
        |μ i| ≤ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      ∀ j, j + 1 < stopLevel L m r T K vK →
      ∀ h : 1 < L ∧ 0 < depthLogCharge L vK (K - (j + 1)) ∧ j + 1 + 1 ≤ K ∧
        m + 2 ≤ T + (K - (j + 1 + 1)),
    haveI hp : Fact (0 < depthLogCharge L vK (K - (j + 1)) ^ p0) := ⟨Real.rpow_pos_of_pos h.2.1 _⟩
    haveI he : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) := Real.exp_pos _
    haveI hw : 0 < reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
        Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (mul_pos (reconstructionRowConstant_pos L (sub_pos.2 (inv_lt_one_of_one_lt₀
        (by exact_mod_cast h.1)))) (Real.rpow_pos_of_pos he _)) four_pos
    haveI hw₁ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hw₂ : 0 < Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4 :=
      div_pos (Real.rpow_pos_of_pos he _) four_pos
    haveI hl : Fact (∀ g, 0 < legWeight (N := L ^ (j + 1) * (L * (L ^ m *
        chamberFlowSide L m T K (j + 1)))) (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4) g) :=
      ⟨legWeight_pos hw hw₁ hw₂⟩
    haveI hl' : Fact (∀ g, 0 < Sum.elim (fun _ ↦ (1 : ℝ)) (legWeight
        (N := L ^ (j + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (sc := L ^ (j + 1) * L ^ m) (s := Fin 2 ⊕ Fin 2)
        (B₁ := Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
        (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) *
          Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 : ℝ) / 4)
        (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 / 4 + ε) / 4))
        (ofLex g : (((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) ×
          (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _)) :=
      ⟨fun g ↦ by
        rcases ofLex g with _ | b
        · exact one_pos
        · exact legWeight_pos hw hw₁ hw₂ b⟩
    haveI hf : Fact (∀ g : ActivityLeg (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)))
        (L * L ^ (j + 1) * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2,
        0 < (activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) *
          Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^
            (-1 / 4 + ε)) (ofLex g).1).toNNReal) :=
      fact_activityLegWeight_pos (mul_pos (Real.rpow_pos_of_pos
        (Nat.cast_pos.2 (NeZero.pos L)) _) he)
    haveI hf' := chamberFlowSpace.fact_weight_pos L m T K vK ε (j + 1)
      ∀ (m₀ : ℝ), m₀ = depthMass L mbar K →
      ∀ (αχ : Set.powersetCard (Fin 3) 1 → ℝ),
        αχ = (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (j + 1)))) →
      ∀ (μk : ℝ) (αχ' : Set.powersetCard (Fin 3) 1 → ℝ) (εv ms : ℂ)
        (𝔓 : Finset (Fin 3 → ZMod (chamberFlowSide L m T K (j + 1))) →
          (LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1))))
            (Fin 3) → ℂ) → ℂ)
        (𝔓' : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (j + 1 + 1))) →
          (LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
            (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ) → ℂ),
      ∀ C' : LatticeLink (Fin 3 → ZMod (L * L ^ (j + 1) *
          (L ^ m * chamberFlowSide L m T K (j + 1)))) (Fin 3) → ℂ,
        C' ∈ differenceDomain (ι := Fin 3) (L * L ^ (j + 1))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 2 * ε))
          (((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 + 3 * ε)) →
      ∀ C₂ : LatticeLink (Fin 3 → ZMod (L ^ (j + 1 + 1) *
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))))) (Fin 3) → ℂ,
        (∀ l, C₂ (LatticeLink.congr (siteCast (ι := Fin 3) (show L * L ^ (j + 1) *
            (L ^ m * chamberFlowSide L m T K (j + 1)) =
              L ^ (j + 1 + 1) * (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) by
            rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring)) (Equiv.refl (Fin 3)) l) =
          C' l) →
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1)), 𝔓' X C₂ =
        ∑ X ∈ connectedPolymers (chamberFlowSide L m T K (j + 1)), 𝔓 X C' →
      ∀ A' ∈ chamberPhotonDomain L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1)) (by ring) (L ^ m)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε α,
    haveI : DecidablePred fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
        (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m))
        (Fin 2 ⊕ Fin 2) ×ₗ Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false :=
      fun _ ↦ @instDecidableAnd _ _ inferInstance Finset.decidableDforallFinset
      ∀ h𝓔p : ∀ Y ζ,
        stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                (j + 1)).1.1) Y ζ ∈
          CliffordAlgebra.even (0 : QuadraticForm ℂ _),
      chamberTerminalDensity ρ μk L (j + 1 + 1) (L ^ m * chamberFlowSide L m T K (j + 1))
          (L * L ^ (j + 1) * L ^ m)
          (show L * L ^ (j + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) =
            L ^ (j + 1 + 1) * (L ^ m * chamberFlowSide L m T K (j + 1)) by ring)
          (fun x ↦ cubeIndex (L * L ^ (j + 1) * L ^ m) (chamberFlowSide L m T K (j + 1)) x.1)
          ((L : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-depthLogCharge L vK (K - (j + 1)))) α αχ' εv ms
          (connectedPolymers (chamberFlowSide L m T K (j + 1))) 𝔓
          (stepActivity (fun x : ChamberSite (L ^ (j + 1) * (L * ((L ^ m) *
            (chamberFlowSide L m T K (j + 1))))) ↦
            cubeIndex (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1))) x.1)
          (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
          (fun S : Finset (ActivityLeg (L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))))) (L ^ (j + 1) * (L ^ m)) (Fin 2 ⊕ Fin 2) ×ₗ
            Fin 2) ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
          (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (fun X ↦ X.image (torusCoarse
              L (chamberFlowSide L m T K (j + 1))))
          (chamberLegScaling (show L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) = L * L ^ (j + 1) * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1))) by ring)
            (show L ^ (j + 1) * (L ^ m) ≤ L * L ^ (j + 1) * (L ^ m) by
              rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ (NeZero.pos L)) (L : ℝ) α)
          (connectionScale L (L ^ (j + 1)) ((L ^ m) * (chamberFlowSide L m T K (j + 1))))
              (smallPolymers (L * (chamberFlowSide L m T K (j + 1))) L)
          (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (polymerLiftSign (L ^ (j + 1) * (L ^ m)) (L *
              (chamberFlowSide L m T K (j + 1))))
          (fun X ζ ↦ chamberChainImg (show L ^ (j + 1) * (L ^ m) * (L *
              (chamberFlowSide L m T K (j + 1))) = L ^ (j + 1) * (L * ((L ^ m) *
              (chamberFlowSide L m T K (j + 1)))) by ring)
            (L ^ (j + 1)) (Real.exp (-depthLogCharge L vK (K - (j + 1)))) α (polymerLiftSign
                (L ^ (j + 1) * (L ^ m)) (L * (chamberFlowSide L m T K (j + 1)))) X ζ)
          (chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K (j + 1)) (j + 1) m₀ (Real.exp
              (-depthLogCharge L vK (K - (j + 1)))) αχ)
          (fun X ζ ↦ chamberActivityLogarithm ![6, 6 * √2, 6 * √2, 6] ρ L α bE (L ^ m) (j + 1)
              (chamberFlowSide L m T K (j + 1)) m₀ (Real.exp (-depthLogCharge L vK (K - (j + 1))))
              αχ
            (((L ^ (j + 1) : ℕ) : ℝ)⁻¹ ^ 3 / 48) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) (depthLogCharge L vK (K - (j + 1)) ^ p0) 1
            (legWeight (reconstructionRowConstant L (1 - (L : ℝ)⁻¹) * (Real.exp (-depthLogCharge L
                vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4)
              ((Real.exp (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 : ℝ) / 4) ((Real.exp
                  (-depthLogCharge L vK (K - (j + 1)))) ^ (-1 / 4 + ε) / 4))
            (nestedPhaseMap (ZMod.torusCast _) L (j + 1) ZMod.torusLift)
            (coarseTransportMap (ZMod.torusCast _) L (j + 1) (L * ((L ^ m) *
                (chamberFlowSide L m T K (j + 1)))))
            (connectedPolymers (L * (chamberFlowSide L m T K (j + 1)))) (connectedPolymers (L *
                (chamberFlowSide L m T K (j + 1)))) ((μ (j + 1)) : ℂ)
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1)).1.1 X ζ)
                (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ
                (j + 1)).1.1))
          h𝓔p A' C' =
        chamberTerminalDensity ρ μk L (j + 1 + 1)
          (L * (L ^ m * chamberFlowSide L m T K (j + 1 + 1))) (L ^ (j + 1 + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (j + 1 + 1) * L ^ m) (L * chamberFlowSide L m T K (j + 1 + 1))
            x.1)
          (Real.exp (-depthLogCharge L vK (K - (j + 1 + 1)))) α αχ' εv ms
          (connectedPolymers (L * chamberFlowSide L m T K (j + 1 + 1))) 𝔓'
          (extendFamily _
            (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar p0 μ (j + 1 + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
          (linkTransport (by rw [chamberFlowSide_eq_mul_succ h.2.2.1 h.2.2.2]; ring) A') C₂ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  intro κd hκd1 hκd2 ε hε hεbar hα
  filter_upwards
    [exists_chargeCeiling_chamberTerminalDensity_stepActivityOf_eq_of_external
      hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hεbar hα,
    exists_chargeCeiling_forall_isWeakenedFluctuationFamily_weakenedBasisFluctuation hL
      (le_trans (by norm_num) hL8) hα0 hα1 bE hε] with m HF HZ
  intro p0
  refine (HF p0).elim fun ē₁ H1 ↦ (HZ p0).elim fun ē₂ H2 ↦ ⟨min ē₁ ē₂, lt_min H1.1 H2.1,
    fun r T K vK mbar hvK hr hscale h31 hT hK hmbar hstop μ hμ j hj
    h ↦ ?_⟩
  have key := H1.2 r T K vK mbar hvK hr hscale h31 hT hK hmbar (hstop.trans (min_le_left _ _))
    (fun i ↦ weakenedBasisFluctuation (L ^ i) L (L ^ m) (L * chamberFlowSide L m T K i) (L ^ m)
      (chamberFlowSide L m T K i) i bE)
    (fun i hi hdat ↦ H2.2 T K vK i ((exp_neg_depthLogCharge_le_of_le_stopLevel hL1.le hi.le).trans
      (hstop.trans (min_le_right _ _))) hdat.2.1.le)
    μ hμ j hj h
  rw [chamberFlowPairActivityOf_weakenedBasisFluctuation,
    chamberFlowPairActivityOf_weakenedBasisFluctuation] at key
  dsimp only [chamberActivityLogarithmOf_weakenedBasisFluctuation] at key
  exact key

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_stepActivityOf_eq_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_stepActivityOf_eq_of_external

/-- info:
'AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_of_external'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_chargeCeiling_chamberTerminalDensity_stepActivity_eq_of_external


end AbelianGauge
