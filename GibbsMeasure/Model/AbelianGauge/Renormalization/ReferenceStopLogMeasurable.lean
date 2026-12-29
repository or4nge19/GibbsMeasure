/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.StopTreeLogMeasurable
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowProjectedFamily
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair

/-!
# The logarithm of the tree representation is measurable in the field at the leaf's data

The reference frame at the top tuned pair asks of its logarithm `G` of the stop's terminal ratio
the measurability `∀ t, Measurable fun x ↦ G t x` in the field `x = (θ, A)` (its premise P4, used
to integrate over `Ω_sf`). For the logarithm of the tree representation
`G(t; x) = ∑_X 𝔓_*(X, 𝒞(t)) + W(t; x) - W(0; x)` (QED3.tex 31a47c5 l.18991–18995, the `hrep` of the
frame) at the leaf's objects - the stop level `k = k₀ + 1`, the field `P θ A = A + c_θ(θ)`, the
produced masses of the top tuned pair at the projected photon family, the pair activity at that
family, the tree logarithm `W` at `D_*(H^ph(P θ A) + A_χ)⁻¹` - this is
`measurable_add_treeLog_sub_leafData`: measurable for every mark, every copy family, every
determinant part `D` (constant in `x`) and every datum, with no hypothesis.

* `AbelianGauge.measurable_add_treeLog_sub_leafData`.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace

namespace AbelianGauge

open AffineSignedPerm Extraction Polymer

/-- **The premise P4 of the reference frame at the leaf's data, for the logarithm of the tree
representation** (QED3.tex 31a47c5 l.18991–18995 with l.18499–18513 and l.18801; the frame's
premise `∀ t, Measurable fun x ↦ G t x`): at the stop level `k = k₀ + 1` of the leaf's trajectory
(any `L`, `m`, `T_r`, `K`, `v_K`, `m̄`, basis `bE`, charges `q`, characters `α_χ`, cell set `F` and
copies `ĉ`), with the field `P θ A = A + θ_{dir}/(e_k L(L^m s_k))`, the produced masses `μ_s` of the
top tuned pair at the projected photon family, the marks `𝒞(t) = ∑_u t_u ĉ_u`, the coarse operator
`D_*(x, C)` at `H_k^ph(P θ A) + C + A_χ`, the evaluated interaction `I(x, t)` of the pair activity,
`V_+` and the tree logarithm `W(x, t) = V_0 + ∑_{n ≥ 0} T_{n+1}(V_+, …)/(n+1)!` at
`D_*(x, 𝒞(0))⁻¹` (the objects of the premise `hrep` of the frame, written as in the join's named
premise N5): for every `D` and every mark `t`, `x ↦ D t + W(x, t) - W(x, 0)` is measurable. A
THEOREM with no hypothesis (the activity's coefficients are continuous on the open connection
domain, `isOpen_connectionDomain`, and zero outside it). -/
theorem measurable_add_treeLog_sub_leafData {ρ : ℝ} (L : ℕ) [NeZero L] (hL : Odd L)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m Tr K : ℕ) (vK mbar : ℝ) (k₀ : ℕ) (q : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m *
      chamberFlowSide L m Tr K (k₀ + 1))))) (Fin 3) → ℝ) :
    let k : ℕ := k₀ + 1
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m Tr K k) : ℕ) : ℝ))
    let μs : ℕ → ℝ := fun i ↦
      (chamberFlowPairProducedOf ρ L m Tr K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) mbar
        ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
        (chamberTunedFlowPair L m (Tr + 1) K vK orderedEpsilon (399 / 400) (7 * decay₀ + 7) ρ bE
          mbar ((9 : ℕ) : ℝ) 2).1 i).1
    let mtc : ℂ := ((μs (k₀ + 1) : ℝ) : ℂ)
    let Cf : (↥F → ℂ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) := fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k)))) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2))
          ((Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun x C ↦ coarseOperatorC (n := 2)
        (ZMod.torusCast (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k)
          (L * (L ^ m * chamberFlowSide L m Tr K k)) (siteCast rfl y)) ((L ^ k : ℕ) : ℝ)⁻¹
        (blockPenaltyCoeff L k) ((L : ℝ) ^ k * depthMass L mbar K)
        (linkPhaseC (q k) (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl
          (P x.1 x.2) + C + chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
            (αχ k)))
        (chamberSitePhase L k (q k) (chamberPhotonField L k (L * (L ^ m *
          chamberFlowSide L m Tr K k)) rfl (P x.1 x.2) + C +
            chamberSeamField (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))) (αχ k)))
    let Iw : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ chamberStepInteraction ρ ((L : ℝ) ^ k * depthMass L mbar K) L k
        (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m) rfl
        (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
        (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
        (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1)
        (chamberPhotonField L k (L * (L ^ m * chamberFlowSide L m Tr K k)) rfl (P x.1 x.2))
        (Cf t)
    let Vp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ExteriorAlgebra ℂ ((((Fin 3 → ZMod (L * (L ^ m *
          chamberFlowSide L m Tr K k))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) → ℂ) :=
      fun x t ↦ ExteriorAlgebra.gaussianForm (Dop x (Cf t) - Dop x (Cf 0)) + Iw x t -
        algebraMap ℂ _ (ExteriorAlgebra.algebraMapInv (Iw x t))
    let W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ := fun x t ↦ ExteriorAlgebra.algebraMapInv (Iw x t) +
      ∑' n, ExteriorAlgebra.connectedTree (Dop x (Cf 0))⁻¹ (fun σ ↦ σ.equivFin.symm)
        (fun _ : Fin (n + 1) ↦ Vp x t) / ((n + 1).factorial : ℂ)
    ∀ (D : (↥F → ℂ) → ℂ) (t : ↥F → ℂ), Measurable fun x ↦ D t + W x t - W x 0 := by
  intro k P μs mtc Cf Dop Iw Vp W D t
  have hP : Continuous fun x : (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m Tr K k))) (Fin 3) → ℝ) ↦ P x.1 x.2 := by
    refine continuous_snd.add (continuous_pi fun l ↦ ?_)
    exact ((continuous_apply l.dir).comp continuous_fst).div_const _
  have h𝓔 : ∀ (X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m Tr K k)))
      (C : LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k))))
        (Fin 3) → ℂ)
      (S : Finset (ActivityLeg (L ^ k * (L * (L ^ m * chamberFlowSide L m Tr K k)))
        (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)),
      Measurable fun 𝒜 ↦ (Pi.basisFun ℂ (ActivityLeg (L ^ k * (L * (L ^ m *
        chamberFlowSide L m Tr K k))) (L ^ k * L ^ m) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2)).ExteriorAlgebra.repr
          (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
          (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
            k).1.1 X (𝒜, C)) S := fun X C S ↦
    (measurable_repr_extendFamily (isOpen_connectionDomain (by norm_num))
      (mem_holomorphicActivitySpace.1 (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon
        (399 / 400) (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE)
          μs k).1.2).2.2.1 X S).comp (measurable_id.prodMk measurable_const)
  have hW : ∀ t, Measurable fun x ↦ W x t := fun t ↦
    Measurable.comp (measurable_treeLog_chamberPhotonField ρ ((L : ℝ) ^ k * depthMass L mbar K) L
      k (L * (L ^ m * chamberFlowSide L m Tr K k)) (L ^ k * L ^ m)
      (fun y ↦ cubeIndex (L ^ k * L ^ m) (L * chamberFlowSide L m Tr K k) y.1) (q k) (399 / 400)
      (αχ k) mtc (connectedPolymers (L * chamberFlowSide L m Tr K k))
      (extendFamily _ (chamberFlowPairActivityOf ρ L m Tr K vK orderedEpsilon (399 / 400)
        (7 * decay₀ + 7) mbar ((9 : ℕ) : ℝ) (chamberFlowProjectedFamily L hL m Tr K bE) μs
          k).1.1) h𝓔 (fun u : ↥F ↦ ĉ u) (fun _ σ ↦ σ.equivFin.symm) t) hP.measurable
  exact (measurable_const.add (hW t)).sub (hW 0)

end AbelianGauge

/-- info:
'AbelianGauge.measurable_add_treeLog_sub_leafData'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_add_treeLog_sub_leafData
