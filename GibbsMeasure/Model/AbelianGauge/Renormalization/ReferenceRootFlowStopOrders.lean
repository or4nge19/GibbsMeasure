/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootFlowStop

/-!
# The reference roots at the stop of the tuned flow, for every order at once

QED3.tex 31a47c5 thm:interacting-reference-error, eq:interacting-Theta-bound (l.19335–19345):
`exists_referenceRoot_le_of_seam_flowStop_of_complement` with the order `d`, its range
`1 ≤ d ≤ 4` and the coefficient `c_0 = (e^{ℓ_0(ĉ_{c₁})})^{(d)}(0)` quantified after all the
premises, so that one application of its premises serves the orders `d = 2, 4` of the transfer
inputs (eq:transfer-terminal-input l.19808–19816).

* `AbelianGauge.exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement`: at
  a stop given by its stop identity (the initial mass, the vacuum energy and the stop density
  binders).
* `AbelianGauge.exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`
* `AbelianGauge.exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement`: at the
  top tuned pair, the stop identity discharged, the mass window a premise.
* `exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog` and
  `exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog`: the first
  and the third item without the free-log premise `hℓ`.
* `AbelianGauge.ReferenceRootFrame`: the premises on the frame data `D W d … C₁` that the five
  statements share, bundled once (a structure of hypotheses).

## References

* QED3.tex 31a47c5: l.19335–19345, l.19808–19816.
-/

@[expose] public section

noncomputable section

universe v

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial SimpleGraph EuclideanSpace
open scoped ComplexOrder ContDiff Topology

namespace AbelianGauge

open Extraction Polymer

/-- The premises on the exterior-algebra frame of the logarithm `G` of the stop ratio that the five
statements of this file assume after the frame binders `D W d … C₁`, bundled once: the polymer form
of `D`, `G = D + W - W 0` on `Ωsf`, the tree-sum bound on the mixed second derivatives of `W`, and
the support, decay, derivative, counting and constant premises on the frame data. A field is the
premise of the same name in the proofs of these statements, in the same order (the premises of
`exists_referenceRoot_le_of_stopIdentity_flowStop_of_complement`). The parameters before `D` are
the outer variables the premises read; `k`, `mj`, `ej`, `tx`, `pβ` and `Ωsf` receive the
statements' let-bound values. -/
structure ReferenceRootFrame (ρ : ℝ) (L : ℕ) [NeZero L]
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    (m T K k : ℕ) (κ Cd tx pβ ϖ ϖp : ℝ) (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ)
    (F : Finset (Fin 3 → ℕ))
    (ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K
      k)))) (Fin 3) → ℝ)
    (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
      K k))) (Fin 3) → ℝ) → ℂ)
    (Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
      k))) (Fin 3) → ℝ)))
    (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
      CV h_G M Kpol rs CW : ℝ) (N : ℕ)
    (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
      Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
      [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
      × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
      → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
      × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
      ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
      (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
      : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
      3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
      ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
      ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
      chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
      (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
      (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
      * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
      Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
      K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
      (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
      Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
      K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
      (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
      Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
      K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
      * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
      Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
      K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
      3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
      → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
      T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
      ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
      (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
      (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
      ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
      K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
      → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
      Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ) : Prop where
  hD :
    (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
      accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K j)) (A := fun
      j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m * chamberFlowSide L m T K j)))) (Fin 3) →
      ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m T K j)) (fun j X ↦ if h :
      chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (X.image (torusCoarse L
      (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅) (fun j c ↦ if h :
      chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then (connectionScale L (L ^
      j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 → ZMod (L * L ^ j * (L ^
      m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr (siteCast
      (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0) (fun j ↦
      chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ j)) k X
      (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ)))
  hrep :
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t
      + W x t - W x 0)
  hmixed :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ‖iteratedFDeriv ℂ 2 (W x - (fun u ↦ ∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x
      X u))) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦
      1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
      (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
      h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c'))
  B_hEan :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦
      bM.ExteriorAlgebra.repr (E x X u) S) (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx))
  B_hE :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦
      Metric.closedBall (0 : ℂ) tx), ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G)
      (E x X u) ≤ eV ^ (1 / 4 - 7 * εV) * Real.exp (-(κV * dM x X)))
  B_hsupp :
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
      s, bM.ExteriorAlgebra.repr (E x X t) s ≠ 0 → s ⊆ supp x X)
  B_hleg :
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
      i ∈ supp x X, ∑ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc)
  B_hfix :
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀
      i ∈ supp x X, ∀ j, ‖bN.repr (Hf x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF /
      4 * eX x X j)) * hLc)
  B_hd0 :
    (∀ x ∈ Ωsf, ∀ j, dJ x j j = 0)
  B_hd :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x
      X + eX x X j)
  B_hDX :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ DX x X)
  B_hdiam :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3)
  B_hpol :
    (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) *
      Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV)
  B_hQ :
    (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x
      t j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV
      ^ (2 * εV))
  B_h𝒳c :
    (∀ x ∈ Ωsf, ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x)
  B_hloc :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X t = 0)
  B_hsuppD :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X)
  B_hmeet :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x
      X + eX x X j)
  B_hcount :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM
      x X)) ≤ KV * pβ)
  B_hK :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j j', HasDerivAt (fun z ↦ Kc x (Function.update
      (Function.update t c' w) c z) j j') (A₁f x c (Function.update t c' w) j j') (t c))
  B_hF :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update
      (Function.update t c' w) c z) (bM i)) j) (bN.repr (gF x c (Function.update t c' w) (bM i))
      j) (t c))
  B_hDV :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j',
      Kc x (Function.update (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) *
      ExteriorAlgebra.ι ℂ (bN j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update
      (Function.update t c' w) c z)) (E x X (Function.update (Function.update t c' w) c z)) -
      algebraMap ℂ (ExteriorAlgebra ℂ Ng) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X
      (Function.update (Function.update t c' w) c z)))) S) (bN.ExteriorAlgebra.repr (DVf x c
      (Function.update t c' w)) S) (t c))
  B_hdY0 :
    (∀ x ∈ Ωsf, ∀ ξ y, 0 ≤ dY x ξ y)
  B_hdYtri :
    (∀ x ∈ Ωsf, ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z)
  B_hsumY :
    (∀ x ∈ Ωsf, ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF)
  B_hmaj :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
      (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
      (-(γF * dY x z y')))
  B_heX :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤
      dY x (pos x i k) (π' x j))
  B_hXP :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
      x c, dXP x c X ≤ dY x (pos x i k) z + (M + 1))
  B_hdZ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
      x c, dZ x z X ≤ dY x (pos x i k) z)
  B_hcmp :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X
      + dXP x c X + eX x X j)
  B_hdXP :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X)
  B_hpolD :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
      / 2 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV)
  B_hPc :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ)
  B_hdA₁ :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ j j', HasDerivAt (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j
      j') (t c'))
  B_hF' :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      i j, HasDerivAt (fun w ↦ bN.repr (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t
      (bM i)) j) (t c))
  B_hG' :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j)
      (bN.repr (GF x c c' t (bM i)) j) (t c'))
  B_hDE' :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S)
      (bM.ExteriorAlgebra.repr (DEf x c X t) S) (t c))
  B_hDDE :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X
      (Function.update t c' w)) S) (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c'))
  B_hdDV :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ S, HasDerivAt (fun w ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c'
      w)) S) (bN.ExteriorAlgebra.repr (DDVf x c c' t) S) (t c'))
  B_hlocDD :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0)
  B_hsuppDD :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s, bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X)
  B_h𝒳c₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0)
  B_hDEb :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ z ∈ Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
      bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
      (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c))
  B_hDEd :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X
      (Function.update t c' z)) S) (Metric.closedBall (t c') (tx / 2)))
  B_hmaj' :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t
      (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈ Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp
      (-(γF * dY x z y')))
  B_hmajM :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr
      (GF x c c' t (bM i)) j‖ ≤ CH ^ 2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp
      (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y'))
      + Real.exp (-(γF * dY x (pos x i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF *
      dY x z y'))))
  B_hd₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz
      x c, dPX x c X ≤ dY x (pos x i k) z)
  B_hd₀ :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x
      c', d₀f x c c' ≤ dY x z z' ∧ d₀f x c c' ≤ dY x z' z)
  B_hd₁Z :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX
      x c X)
  B_hd₁0 :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X)
  B_hdM0 :
    (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ dM x X)
  B_htri :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX
      x c X + dPX x c' X + M * dM x X + 2 * M + 2)
  B_hd₀sep :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c
      c')
  B_hpol₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF
      / 4 * dZ x z X)) * Real.exp (-((κV - 1) * dM x X)) ≤ 32 * KV)
  B_hdYs :
    (∀ x ∈ Ωsf, ∀ ξ y, dY x ξ y = dY x y ξ)
  B_hJr₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      j j', A₁f x c t j j' ≠ 0 → j ∈ Jr₁ x c t)
  B_hJr₂ :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ j j', A₂f x c c' t j j' ≠ 0 → j ∈ Jr₂ x c c' t)
  B_hfib₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      y, (((Jr₁ x c t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4)
  B_hfib₂ :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ y, (((Jr₂ x c c' t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4)
  B_hdPs :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j))
  B_hdPz :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY
      x y z)
  B_hrow₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
      Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z y')))
  B_hcol₁ :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀
      j' y, ∑ j ∈ univ.filter (fun j ↦ π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c,
      Real.exp (-(γF * dY x y z)) * Real.exp (-(γF * dY x z (π' x j'))))
  B_hrow₂ :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤
      tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 *
      εc * εc' * ∑ z ∈ Qz x c, ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp
      (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) *
      Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y'))))
  B_hsepQ :
    (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x
      c', dsep ≤ dY x z z')
  B_hQc :
    (∀ x ∈ Ωsf, ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ)
  hW :
    (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦
      Metric.ball (0 : ℂ) tx))
  hq :
    qx = 2 / tx
  hsep :
    (∀ c c', c ≠ c' → dsep ≤ d c c')
  hαG :
    0 ≤ αG
  hϑ₀ :
    0 ≤ ϑ₀
  hCV :
    0 ≤ CV
  hκ2 :
    decay₀ + 2 ≤ κ
  hϑL :
    ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2
  h3 :
    3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1
  hM :
    M = ((L ^ m : ℕ) : ℝ)
  hKpol :
    Kpol = count₀
  hrs :
    rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ)
  hdsep :
    dsep = M * rs / (8 * L) - 1
  hN :
    Fintype.card ↥F ≤ N
  hCW :
    CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol
  hϖ :
    ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6))
  hϖp :
    ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7))
  B__hsmall₁ :
    5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV)
  B__hsmall₂ :
    (4 + M ^ 3 / 2) * eV ^ εV ≤ 1
  B__hsmall₃ :
    αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2
  B_hsep :
    6 * M + 8 ≤ dsep
  B_hsF :
    sF = (24 / γF) ^ 3
  B_hCV :
    CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV
  B_hhL :
    1 ≤ hLc
  B_hhG :
    1 ≤ h_G
  B_hγ :
    0 < γF
  B_hγ1 :
    γF ≤ 1
  B_hKpol :
    1 ≤ KV
  B_heS :
    0 < eV
  B_hϑγ :
    ϑ₀ ≤ γF / 8
  B_hϑM :
    ϑ₀ * M ≤ 1
  B_hεc0 :
    0 ≤ εc
  B_hCK0 :
    0 ≤ CK
  B_hεc :
    εc ≤ qx
  B_hwE :
    eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8
  B_hCK :
    CK ≤ CH * sF ^ 2
  B_hCH :
    2 ≤ CH
  B_hεc'0 :
    0 ≤ εc'
  B_hεc' :
    εc' ≤ qx
  B_hC₁ :
    0 ≤ C₁
  B_hCK₁ :
    C₁ * sF ^ 2 ≤ CK

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement` but the free-log
bound `hℓ`. **The reference error at the reference roots for every order, the free-log bound
discharged** (QED3.tex 31a47c5 l.19335–19345), a REDUCTION. PREMISES, named first: those of
`exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement` but `hℓ`, at the
constant `𝒮` given here. BINDER ORDER: as that statement without `hℓ`. Conclusion: as that
statement. Proof: as that statement, from
`exists_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog`. That statement keeps
its own proof, as in the first statement of the chain. No mass gap is claimed.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it).
The premises on the frame data `D … C₁` are one hypothesis, `ReferenceRootFrame`. -/
theorem exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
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
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    ∀ (mt εv : ℝ)
      (Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ),
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt, dirMean A = 0 →
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE k (L * (L ^ m * chamberFlowSide L m
        T K k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) fun _ ↦
        Real.pi / ej 0) (towerCurlScale L (Fin 3) k • (A + fun lt ↦ θ lt.dir / ((ej 0) *
        towerCurlScale L (Fin 3) k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))))) →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
          Real.pi), ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t : ↥F → ℂ, Lc t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in (towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K
        k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k *
        pt))ᶜ, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      ∀ (C₀ t₂ Dj : ℝ),
      1 ≤ C₀ →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y : ℂ, ‖y‖ ≤ t₂ →
        ‖G (Pi.single c y) x - ℓ₀ (ĉ c₁) y‖ ≤ 3 / 8 * ‖y‖ / tx) →
      (∀ x ∈ Ωsf, ∀ T' : Finset ↥F, 2 ≤ T'.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
        ‖Function.variableSetComponent (fun t ↦ G t x) T' t‖ ≤ ϖp) →
      0 < t₂ →
      8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx →
      (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2 →
      4 * (Fintype.card ↥F : ℝ) * Dj * t₂ ^ 2 ≤ e ^ 2 →
      48 * B ^ 2 * (2 * r + 4) ^ 3 ≤ Dj →
      18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 →
      ν = ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) *
        (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
          (2 * Fintype.card ↥F * rt / t₂) ^ 4 →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (nR : ℕ) [NeZero nR] (wR : Fin 4 → ℝ) (μR qR : ℝ), 2 ≤ nR → (∀ i, wR i ≠ 0) →
      0 ≤ wR 0 → 0 ≤ wR (Fin.last 3) → 0 < qR →
      ∀ eF : ↥F ≃ (Fin 3 → Fin (2 * L)),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
        (referenceCompensatedMGF nR p L wR ρ μR qR η e (latticePoint η wl) β (x ∘ eF.symm) : ℂ) =
          Φ fun i ↦ (x i : ℂ)) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 < sκ →
      sκ < 1 →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      ν ≤ κ₁ ^ sκ →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      ReferenceRootFrame ρ L m T K k κ Cd tx pβ ϖ ϖp mj ej αχ F ĉ G Ωsf D W d αG ϑ₀ dsep qx CV h_G M
        Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
        Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc'
        C₁ →
    ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      referenceRoot nR p L wR ρ μR qR η e c₀ (latticePoint η wl) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have H := exists_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog.{v} hρ hρ1 L hL
    hL8
    hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ⟨𝒮, H.1, a, H'.1, fun κ hκ1 hκ2 CF CPph γw hγw hCF
    κd hκd1 hκd2 p₀ ↦ ?_⟩
  refine (H'.2 κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2 p₀).mono fun m hm ps ↦ ?_
  refine (hm ps).elim fun ē Hē ↦ ⟨ē, Hē.1, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt S_hstop Ωsf G S_hG Φ Rsf Lc c₁ Bt M₁ κ₁ sκ ϖ ϖp ν S_hRsf S_hLc S_hΦ C₀ t₂ Dj hC₀ N_hw N_hmix
    N_ht₂ N_h8 N_htN N_htD N_hD N_hϖ₀ N_hν g hgc hge hg0 hgM hw1 hw1M nR _ wR μR qR hnR hwR hwR0
    hwR3 hqR eF S_hψ P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 D W d αG ϑ₀ dsep qx CV h_G M
    Kpol rs CW N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX
    DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH
    sF εc εc' C₁ hfr dd hdd0 hdd4 c₀ hc₀
  obtain ⟨hD, hrep, hmixed, B_hEan, B_hE, B_hsupp, B_hleg, B_hfix, B_hd0, B_hd, B_hDX, B_hdiam,
    B_hpol, B_hQ, B_h𝒳c, B_hloc, B_hsuppD, B_hmeet, B_hcount, B_hK, B_hF, B_hDV, B_hdY0, B_hdYtri,
    B_hsumY, B_hmaj, B_heX, B_hXP, B_hdZ, B_hcmp, B_hdXP, B_hpolD, B_hPc, B_hdA₁, B_hF', B_hG',
    B_hDE', B_hDDE, B_hdDV, B_hlocDD, B_hsuppDD, B_h𝒳c₁, B_hDEb, B_hDEd, B_hmaj', B_hmajM, B_hd₁,
    B_hd₀, B_hd₁Z, B_hd₁0, B_hdM0, B_htri, B_hd₀sep, B_hpol₁, B_hdYs, B_hJr₁, B_hJr₂, B_hfib₁,
    B_hfib₂, B_hdPs, B_hdPz, B_hrow₁, B_hcol₁, B_hrow₂, B_hsepQ, B_hQc, hW, hq, hsep, hαG, hϑ₀, hCV,
    hκ2, hϑL, h3, hM, hKpol, hrs, hdsep, hN, hCW, hϖ, hϖp, B__hsmall₁, B__hsmall₂, B__hsmall₃,
    B_hsep, B_hsF, B_hCV, B_hhL, B_hhG, B_hγ, B_hγ1, B_hKpol, B_heS, B_hϑγ, B_hϑM, B_hεc0, B_hCK0,
    B_hεc, B_hwE, B_hCK, B_hCH, B_hεc'0, B_hεc', B_hC₁, B_hCK₁⟩ := hfr
  exact Hē.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mt εv Ystop hB₀ h28 pt hpt1 hpt S_hstop G S_hG Φ Rsf Lc c₁ Bt M₁ κ₁ sκ ϖ ϖp ν dd
    S_hRsf S_hLc S_hΦ C₀ t₂ Dj hC₀ N_hw N_hmix N_ht₂ N_h8 N_htN N_htD N_hD N_hϖ₀ N_hν g hgc hge
    hg0 hgM hw1 hw1M nR wR μR qR hnR hwR hwR0 hwR3 hqR eF S_hψ c₀ hc₀ P1 P2 P3 P4 P5 P6 P7 P8 P9 P10
    P11 P12 P13 P14 P15 hdd0 hdd4 D W d αG ϑ₀ dsep qx CV h_G M Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN
    Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs
    d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep hmixed B_hEan B_hE B_hsupp B_hleg
    B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF
    B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF'
    B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀
    B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz
    B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hN
    hCW hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol
    B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement` but the stop of the tuned
flow: the initial mass `m_t`, the vacuum energy `ε^v` and the stop density `Y_*` are binders, and
the stop identity at the antiperiodic base is the premise `S_hstop` (thm:term-density l.14140–14152
at the marks, eq:interacting-terminal-ratio l.18095–18098; the form of
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`).
**thm:interacting-reference-error, eq:interacting-Theta-bound at the reference roots for every order
at a stop given by its stop identity** (QED3.tex 31a47c5 l.19335–19345), a REDUCTION. PREMISES,
named first: `S_hstop` and the premises of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`. BINDER ORDER: as that
statement, with `∀ m_t ε^v Y_*` in the place of its three let-bound objects and `S_hstop` after `p_t
≤ v^{p_s}`. Conclusion: as that statement. Proof:
`exists_referenceRoot_le_of_stopIdentity_flowStop_of_complement`. The tuned flow is the instance
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement`.
The premises on the frame data `D … C₁` are one hypothesis, `ReferenceRootFrame`. -/
theorem exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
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
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    ∀ (mt εv : ℝ)
      (Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ),
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      (∃ c : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → ℂ, (∀ θ A, c θ A ≠ 0) ∧ ∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀
        A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt, dirMean A = 0 →
        Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u l : ℂ)) = c θ A * towerFineDensity L
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ bE k (L * (L ^ m * chamberFlowSide L m
        T K k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) εv (ej 0) (ρ / 2 * ∑ i,
        (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u)
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) +
        chamberSeamField (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) fun _ ↦
        Real.pi / ej 0) (towerCurlScale L (Fin 3) k • (A + fun lt ↦ θ lt.dir / ((ej 0) *
        towerCurlScale L (Fin 3) k * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))))) →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t : ↥F → ℂ, Lc t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in (towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K
        k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k *
        pt))ᶜ, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      ∀ (C₀ t₂ Dj : ℝ),
      1 ≤ C₀ →
      (∀ y : ℂ, ‖y‖ ≤ t₂ → ‖ℓ₀ (ĉ c₁) y‖ ≤
        (Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) * ‖y‖ ^ 2 / tx ^ 2) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y : ℂ, ‖y‖ ≤ t₂ →
        ‖G (Pi.single c y) x - ℓ₀ (ĉ c₁) y‖ ≤ 3 / 8 * ‖y‖ / tx) →
      (∀ x ∈ Ωsf, ∀ T' : Finset ↥F, 2 ≤ T'.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
        ‖Function.variableSetComponent (fun t ↦ G t x) T' t‖ ≤ ϖp) →
      0 < t₂ →
      8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx →
      (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2 →
      4 * (Fintype.card ↥F : ℝ) * Dj * t₂ ^ 2 ≤ e ^ 2 →
      48 * B ^ 2 * (2 * r + 4) ^ 3 ≤ Dj →
      18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 →
      ν = ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) *
        (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
          (2 * Fintype.card ↥F * rt / t₂) ^ 4 →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (nR : ℕ) [NeZero nR] (wR : Fin 4 → ℝ) (μR qR : ℝ), 2 ≤ nR → (∀ i, wR i ≠ 0) →
      0 ≤ wR 0 → 0 ≤ wR (Fin.last 3) → 0 < qR →
      ∀ eF : ↥F ≃ (Fin 3 → Fin (2 * L)),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
        (referenceCompensatedMGF nR p L wR ρ μR qR η e (latticePoint η wl) β (x ∘ eF.symm) : ℂ) =
          Φ fun i ↦ (x i : ℂ)) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 < sκ →
      sκ < 1 →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      ν ≤ κ₁ ^ sκ →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      ReferenceRootFrame ρ L m T K k κ Cd tx pβ ϖ ϖp mj ej αχ F ĉ G Ωsf D W d αG ϑ₀ dsep qx CV h_G M
        Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
        Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc'
        C₁ →
    ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      referenceRoot nR p L wR ρ μR qR η e c₀ (latticePoint η wl) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have H := exists_referenceRoot_le_of_stopIdentity_flowStop_of_complement.{v} hρ hρ1 L hL hL8
    hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ⟨𝒮, H.1, a, H'.1, fun κ hκ1 hκ2 CF CPph γw hγw hCF
    κd hκd1 hκd2 p₀ ↦ ?_⟩
  refine (H'.2 κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2 p₀).mono fun m hm ps ↦ ?_
  refine (hm ps).elim fun ē Hē ↦ ⟨ē, Hē.1, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt S_hstop Ωsf G S_hG Φ Rsf Lc c₁ Bt M₁ κ₁ sκ ϖ ϖp ν S_hRsf S_hLc S_hΦ C₀ t₂ Dj hC₀ N_hℓ N_hw
    N_hmix N_ht₂ N_h8 N_htN N_htD N_hD N_hϖ₀ N_hν g hgc hge hg0 hgM hw1 hw1M nR _ wR μR qR hnR hwR
    hwR0 hwR3 hqR eF S_hψ P1 P2 P3 P4 P5 P6 P7 P8 P9 P10 P11 P12 P13 P14 P15 D W d αG ϑ₀ dsep qx CV
    h_G M Kpol rs CW N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp
    dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV
    αV CH sF εc εc' C₁ hfr dd hdd0 hdd4 c₀ hc₀
  obtain ⟨hD, hrep, hmixed, B_hEan, B_hE, B_hsupp, B_hleg, B_hfix, B_hd0, B_hd, B_hDX, B_hdiam,
    B_hpol, B_hQ, B_h𝒳c, B_hloc, B_hsuppD, B_hmeet, B_hcount, B_hK, B_hF, B_hDV, B_hdY0, B_hdYtri,
    B_hsumY, B_hmaj, B_heX, B_hXP, B_hdZ, B_hcmp, B_hdXP, B_hpolD, B_hPc, B_hdA₁, B_hF', B_hG',
    B_hDE', B_hDDE, B_hdDV, B_hlocDD, B_hsuppDD, B_h𝒳c₁, B_hDEb, B_hDEd, B_hmaj', B_hmajM, B_hd₁,
    B_hd₀, B_hd₁Z, B_hd₁0, B_hdM0, B_htri, B_hd₀sep, B_hpol₁, B_hdYs, B_hJr₁, B_hJr₂, B_hfib₁,
    B_hfib₂, B_hdPs, B_hdPz, B_hrow₁, B_hcol₁, B_hrow₂, B_hsepQ, B_hQc, hW, hq, hsep, hαG, hϑ₀, hCV,
    hκ2, hϑL, h3, hM, hKpol, hrs, hdsep, hN, hCW, hϖ, hϖp, B__hsmall₁, B__hsmall₂, B__hsmall₃,
    B_hsep, B_hsF, B_hCV, B_hhL, B_hhG, B_hγ, B_hγ1, B_hKpol, B_heS, B_hϑγ, B_hϑM, B_hεc0, B_hCK0,
    B_hεc, B_hwE, B_hCK, B_hCH, B_hεc'0, B_hεc', B_hC₁, B_hCK₁⟩ := hfr
  exact Hē.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mt εv Ystop hB₀ h28 pt hpt1 hpt S_hstop G S_hG Φ Rsf Lc c₁ Bt M₁ κ₁ sκ ϖ ϖp ν dd
    S_hRsf S_hLc S_hΦ C₀ t₂ Dj hC₀ N_hℓ N_hw N_hmix N_ht₂ N_h8 N_htN N_htD N_hD N_hϖ₀ N_hν g hgc hge
    hg0 hgM hw1 hw1M nR wR μR qR hnR hwR hwR0 hwR3 hqR eF S_hψ c₀ hc₀ P1 P2 P3 P4 P5 P6 P7 P8 P9 P10
    P11 P12 P13 P14 P15 hdd0 hdd4 D W d αG ϑ₀ dsep qx CV h_G M Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN
    Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs
    d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep hmixed B_hEan B_hE B_hsupp B_hleg
    B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK B_hF
    B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁ B_hF'
    B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁ B_hd₀
    B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs B_hdPz
    B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep hN
    hCW hϖ hϖp B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV B_hhL B_hhG B_hγ B_hγ1 B_hKpol
    B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0 B_hεc' B_hC₁ B_hCK₁

/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_referenceRoot_le_of_seam_flowStop_of_complement`.
**thm:interacting-reference-error, eq:interacting-Theta-bound at the reference roots for every
order** (QED3.tex 31a47c5 l.19335–19345), a REDUCTION. PREMISES, named first: those of
`exists_referenceRoot_le_of_seam_flowStop_of_complement` but the order `d`, `d ≠ 0`, `d ≤ 4` and
the coefficient `c_0` with its equation; nothing else. BINDER ORDER: as that statement without
those five, which come after all the premises. CONCLUSION: for every `d ∈ {1, …, 4}` and
`c_0 = (e^{ℓ_0(ĉ_{c₁})})^{(d)}(0)`, the conclusion of that statement. Proof:
`exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement` at the tuned
flow, with the stop identity
`exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks`.
The premises on the frame data `D … C₁` are one hypothesis, `ReferenceRootFrame`. -/
theorem exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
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
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    let mt : ℝ := (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).1
    let εv : ℝ := (chamberTunedFlowPair L m T K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).2
    let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) 0 0
          (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivity ρ L m T K vK ε α κd bE mbar (p₀ : ℝ)
            (tunedFlowMass (stopLevel L m rf T K vK) L
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε))
              (fun i ↦ Real.exp (-depthLogCharge L vK (K - i)) ^ (1 / 4 - 7 * ε))
              (chamberFlowMass L m T K vK ε α κd)
              (chamberFlowStep ρ L m T K vK ε α κd bE mbar (p₀ : ℝ))) (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            A ζ
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t : ↥F → ℂ, Lc t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in (towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K
        k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k *
        pt))ᶜ, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      ∀ (C₀ t₂ Dj : ℝ),
      1 ≤ C₀ →
      (∀ y : ℂ, ‖y‖ ≤ t₂ → ‖ℓ₀ (ĉ c₁) y‖ ≤
        (Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) * ‖y‖ ^ 2 / tx ^ 2) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y : ℂ, ‖y‖ ≤ t₂ →
        ‖G (Pi.single c y) x - ℓ₀ (ĉ c₁) y‖ ≤ 3 / 8 * ‖y‖ / tx) →
      (∀ x ∈ Ωsf, ∀ T' : Finset ↥F, 2 ≤ T'.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
        ‖Function.variableSetComponent (fun t ↦ G t x) T' t‖ ≤ ϖp) →
      0 < t₂ →
      8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx →
      (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2 →
      4 * (Fintype.card ↥F : ℝ) * Dj * t₂ ^ 2 ≤ e ^ 2 →
      48 * B ^ 2 * (2 * r + 4) ^ 3 ≤ Dj →
      18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 →
      ν = ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) *
        (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
          (2 * Fintype.card ↥F * rt / t₂) ^ 4 →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (nR : ℕ) [NeZero nR] (wR : Fin 4 → ℝ) (μR qR : ℝ), 2 ≤ nR → (∀ i, wR i ≠ 0) →
      0 ≤ wR 0 → 0 ≤ wR (Fin.last 3) → 0 < qR →
      ∀ eF : ↥F ≃ (Fin 3 → Fin (2 * L)),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
        (referenceCompensatedMGF nR p L wR ρ μR qR η e (latticePoint η wl) β (x ∘ eF.symm) : ℂ) =
          Φ fun i ↦ (x i : ℂ)) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 < sκ →
      sκ < 1 →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      ν ≤ κ₁ ^ sκ →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      ReferenceRootFrame ρ L m T K k κ Cd tx pβ ϖ ϖp mj ej αχ F ĉ G Ωsf D W d αG ϑ₀ dsep qx CV h_G M
        Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
        Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc'
        C₁ →
    ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      referenceRoot nR p L wR ρ μR qR η e c₀ (latticePoint η wl) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have H := exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement.{v} hρ hρ1 L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ⟨𝒮, H.1, a, H'.1, fun κ hκ1 hκ2 CF CPph γw hγw hCF
    κd hκd1 hκd2 p₀ ↦ ?_⟩
  refine ((H'.2 κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2 p₀).and
    (exists_chargeCeiling_seamStop_chamberTerminalDensity_add_twist_eq_mul_tower_marks hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα p₀)).mono fun m hm ps ↦ ?_
  refine (hm.1 ps).elim fun ē₁ HA ↦ (hm.2 ps).elim fun ē₃ H3 ↦
    ⟨min ē₁ ē₃, lt_min HA.1 H3.1, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqv i]
    exact Real.exp_pos _
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) c4
  have xrad1 : tx * (√h * Cβ) ≤ q (k₀ + 1) ^ (3 * ε) :=
    (markRadii_pos_and_radius_conditions (ε := ε) (hqpos (k₀ + 1)) hh hCβ0).1.2
  have xrad : tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
    rw [← hCβ, ← hqv]
    exact xrad1
  have xηh : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases e5 with e5 | e5 <;> rw [e5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have xesh : q (k₀ + 1) ≤ e * √h := by
    rw [e4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xηh) he.le
  have xesh' : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ e * √h := by
    rw [← hqv]
    exact xesh
  exact HA.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (a11.trans (min_le_left _ _)) k₀ hk₀
    b1 b2 b3 b4 q hqv αχ hαχ Cd hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ
    hh he e3 e4 e5 hCβ e7 ĉ hĉ μm f1 f2 f3 f4 mt εv Ystop hB₀ h28 pt hpt1 hpt
    (H3.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (a11.trans (min_le_right _ _)) k₀ hk₀ p
    η e B r h β z (latticePoint η wl) F d1 c1 c2 he c4 c3 c5 c6 c7 c8 xηh d2 hF xesh' ĉ hĉ ej mj
      (by change q 0 = _; rw [hqv 0, Nat.sub_zero]) rfl vt rfl tx xrad pt (zero_le_one.trans hpt1)
      hpt)


/-- WEAKER THAN THE PRINT, said first: everything said first in
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement` but the free-log bound
`hℓ`. **The reference error at the reference roots for every order at the top tuned pair, the
free-log bound discharged** (QED3.tex 31a47c5 l.19335–19345), a REDUCTION. PREMISES, named
first: those of `exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement` but `hℓ`
(the free-log bound of l.19191–19193 is no longer a premise: it is read inside, see
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop_of_complement_freeLog`), at the
constant `𝒮` given here. BINDER ORDER: as that statement without `hℓ`. Conclusion: as that
statement. Proof: as that statement, from
`exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog`. That
statement keeps its own proof, as in the first statement of the chain. No mass gap is claimed.
The premise on the logarithm of the terminal ratio (`hG`, the premise read as `Ystop (P θ A) (𝒞 t) =
Ystop (P θ A) (𝒞 0) * exp (G t (θ, A))`, prop:interacting-factor l.18094–18106) is asked only at `θ
∈ [-π, π]³`, the box of `Ω_sf`, which is all the proof reads (the premise is read at `x ∈ [-π, π]³ ×
{χ_* = 1}` in `twistAverage_div_eq_integral_cexp_of_stop` and at `x ∈ Ω_sf` in
`exists_rpow_abs_centeredMixedDeriv_le_of_stopIdentity_flowStop`); the premise at every `θ` gives it
by restriction.
JOINT WITNESS: its instance at the leaf's data is reached from
`forall_order_referenceRoot_le_leafData_of_stopRows` (ReferenceStopFieldJoinTheta) through
`exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_compl_freeLog_box_mixed`, where the
frame's premises come from the carrier's statements at the leaf's data and the four named premises
of the join (owed; ruling 452 as ruling 473 applies it).
The premises on the frame data `D … C₁` are one hypothesis, `ReferenceRootFrame`. -/
theorem exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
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
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    let mt : ℝ := (chamberTunedFlowPair L m (T + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).1
    let εv : ℝ := (chamberTunedFlowPair L m (T + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).2
    let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
            (chamberFlowProjectedFamily L hL m T K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
            (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
            (chamberFlowProjectedFamily L hL m T K bE)
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
              (chamberFlowProjectedFamily L hL m T K bE) mt n).1) (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            A ζ
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      (∀ i < stopLevel L m rf T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
          (chamberFlowProjectedFamily L hL m T K bE) mt i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ ∈ Set.univ.pi (fun _ : Fin 3 ↦ Set.Icc (-Real.pi)
          Real.pi), ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t : ↥F → ℂ, Lc t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in (towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K
        k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k *
        pt))ᶜ, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      ∀ (C₀ t₂ Dj : ℝ),
      1 ≤ C₀ →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y : ℂ, ‖y‖ ≤ t₂ →
        ‖G (Pi.single c y) x - ℓ₀ (ĉ c₁) y‖ ≤ 3 / 8 * ‖y‖ / tx) →
      (∀ x ∈ Ωsf, ∀ T' : Finset ↥F, 2 ≤ T'.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
        ‖Function.variableSetComponent (fun t ↦ G t x) T' t‖ ≤ ϖp) →
      0 < t₂ →
      8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx →
      (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2 →
      4 * (Fintype.card ↥F : ℝ) * Dj * t₂ ^ 2 ≤ e ^ 2 →
      48 * B ^ 2 * (2 * r + 4) ^ 3 ≤ Dj →
      18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 →
      ν = ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) *
        (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
          (2 * Fintype.card ↥F * rt / t₂) ^ 4 →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (nR : ℕ) [NeZero nR] (wR : Fin 4 → ℝ) (μR qR : ℝ), 2 ≤ nR → (∀ i, wR i ≠ 0) →
      0 ≤ wR 0 → 0 ≤ wR (Fin.last 3) → 0 < qR →
      ∀ eF : ↥F ≃ (Fin 3 → Fin (2 * L)),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
        (referenceCompensatedMGF nR p L wR ρ μR qR η e (latticePoint η wl) β (x ∘ eF.symm) : ℂ) =
          Φ fun i ↦ (x i : ℂ)) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 < sκ →
      sκ < 1 →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      ν ≤ κ₁ ^ sκ →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      ReferenceRootFrame ρ L m T K k κ Cd tx pβ ϖ ϖp mj ej αχ F ĉ G Ωsf D W d αG ϑ₀ dsep qx CV h_G M
        Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
        Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc'
        C₁ →
    ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      referenceRoot nR p L wR ρ μR qR η e c₀ (latticePoint η wl) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have H := exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog.{v}
    hρ hρ1 L hL hL8 hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ⟨𝒮, H.1, a, H'.1, fun κ hκ1 hκ2 CF CPph γw hγw hCF
    κd hκd1 hκd2 p₀ ↦ ?_⟩
  refine ((H'.2 κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2 p₀).and
    (exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair
      hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα p₀)).mono fun m hm ps ↦ ?_
  refine (hm.1 ps).elim fun ē₁ HA ↦ (hm.2 ps).elim fun ē₃ H3 ↦
    ⟨min ē₁ ē₃, lt_min HA.1 H3.1, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt hwin
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqv i]
    exact Real.exp_pos _
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) c4
  have xrad1 : tx * (√h * Cβ) ≤ q (k₀ + 1) ^ (3 * ε) :=
    (markRadii_pos_and_radius_conditions (ε := ε) (hqpos (k₀ + 1)) hh hCβ0).1.2
  have xrad : tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
    rw [← hCβ, ← hqv]
    exact xrad1
  have xηh : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases e5 with e5 | e5 <;> rw [e5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have xesh : q (k₀ + 1) ≤ e * √h := by
    rw [e4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xηh) he.le
  have xesh' : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ e * √h := by
    rw [← hqv]
    exact xesh
  exact HA.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (a11.trans (min_le_left _ _)) k₀ hk₀
    b1 b2 b3 b4 q hqv αχ hαχ Cd hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ
    hh he e3 e4 e5 hCβ e7 ĉ hĉ μm f1 f2 f3 f4 mt εv Ystop hB₀ h28 pt hpt1 hpt
    (H3.2 rf T K vK mbar (le_trans (by norm_num) a2) a3 a4 a5 a6 a7 a10
      (a11.trans (min_le_right _ _)) hwin k₀ hk₀ p
    η e B r h β z (latticePoint η wl) F d1 c1 c2 he c4 c3 c5 c6 c7 c8 xηh d2 hF xesh' ĉ hĉ ej mj
      (by change q 0 = _; rw [hqv 0, Nat.sub_zero]) rfl vt rfl tx xrad pt (zero_le_one.trans hpt1)
      hpt)

/-- REDUCTION, NOT the source statement, premises named first: every premise of
`exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement` but the stop of the tuned
flow, and the mass window at the projected sequence from the top pair (`|m_i| ≤ e_i^{3/4-8ε}` below
the stop for the masses produced at `chamberFlowProjectedFamily` on the side `T` from
`chamberTunedFlowPair L m (T + 1) …`; at the leaf's data the mass clause of eq:rgfl-common-bounds
l.13756–13762 on row 5's `hstep`). **The reference root at every order at the top tuned pair**
(QED3.tex 31a47c5 thm:interacting-reference-error l.19335–19345 on the reference torus run from
`P_N(e)`, thm:rgfl-common-pair l.13749–13793): the generalised frame
`exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement` at `m_t`, `ε^v` the
TOP tuned pair (side `T + 1`, the pair of `hroot`) and `Y_*` the terminal density of the reference
trajectory at the projected photon family, at its produced terminal vacuum and mass (`m_* ≠ 0` in
general); its premise `S_hstop` is discharged by
`exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair`. The placement
of the probe (in `[ℓ/16, 7ℓ/16]³`) and the coefficient and bound shape of `hroot` are as in the
frame (not converted here). NARROWER THAN THE PRINT: the photon fluctuation family only. No mass gap
is claimed. The premises on the frame data `D … C₁` are one hypothesis, `ReferenceRootFrame`. -/
theorem exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement
    {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL8 : 4 ^ 8 ≤ L)
    (hL2400 : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    {κb : Type} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (hbE : IsReflectionEigenbasis bE)
    (hLfl : 61 * (sizeConst * count₀) * (L : ℝ) ^ (-(3 / 8 : ℝ) + 6 / 200) ≤ 1 / 16)
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]
    {ε : ℝ} (hε : 0 < ε) (hε200 : ε ≤ 1 / 200) (hεα : 1 - ε < α) {αh : ℝ} (hαh0 : 0 < αh)
    (hαh1 : αh < 1) :
    ∃ 𝒮 : ℝ, 1 ≤ 𝒮 ∧ ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ κd : ℝ, 7 * decay₀ + 7 ≤ κd → κd ≤ L * (κd - 6 * decay₀ - 4) - 1 →
      ∀ p₀ : ℕ, ∀ᶠ m in Filter.atTop, ∀ ps : ℝ, ∃ ē : ℝ, 0 < ē ∧
      ∀ (rf T K : ℕ) (vK mbar cf : ℝ),
      (cf + 2) * Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ^ ε ≤
        (1 - (L : ℝ) ^ (-ε / 2)) / 16 →
      15 ≤ vK → 2 ≤ rf → (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ rf < L) →
      (31 * L + 16 : ℝ) < vK ^ rf → depthSizeIndex L m rf T vK 0 ≤ 0 →
      stopDepth L m rf T vK < K → 61 * (sizeConst * count₀) ≤ cf → 1 ≤ p₀ → 0 < mbar →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m rf T K vK)) ≤ ē →
      ∀ k₀ : ℕ, k₀ + 1 = stopLevel L m rf T K vK →
      let k : ℕ := k₀ + 1
      (∀ j, j < (k₀ + 1) → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      2 ≤ chamberFlowSide L m T K (k₀ + 1) →
      31 * (L : ℝ) + 16 < ((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ) →
      (∀ j ≤ (k₀ + 1), (L : ℝ) ^ j * depthMass L mbar K ≤ 1) →
      ∀ q : ℕ → ℝ, (∀ i, q i = Real.exp (-depthLogCharge L vK (K - i))) →
      ∀ αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ, (∀ i, αχ i = fun _ ↦ Real.pi / q i) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      2 * (r + 3 * η / 2 + η) <
        ((L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) : ℕ) : ℝ) * η →
      ∀ (p : ℕ) (wl : ProbeLattice),
      L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + latticePoint η wl)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ h e Cβ Dβ : ℝ, 0 < h → 0 < e → q (k₀ + 1) ≤ 1 → q (k₀ + 1) = e * √(η * ((L ^ (k₀ + 1) : ℕ) :
          ℝ)) →
      (η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ∨ η * ((L ^ (k₀ + 1) : ℕ) : ℝ) = h / L ^ 2) →
      Cβ = 2 * √h * (1 + h + 3 * h ^ 2) * B → 2 * r + 4 ≤ Dβ →
      ∀ ĉ : (Fin 3 → ℕ) → LatticeLink
        (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))) (Fin 3) →
            ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ (k₀ + 1) : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) η
          (referenceCellForm p η (latticePoint η wl) β c) (LatticeLink.equivCubicalCell l)) →
      ∀ μm : ℝ, 0 < μm → μm ≤ (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K →
      2 * ((1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm) * (1328 * 𝒮 ^ 2) * q (k₀ + 1) ^ (2 * ε) ≤ 1 / 2 →
      48 * q (k₀ + 1) ^ (2 * ε) ≤ μm →
    let mj : ℕ → ℝ := fun _ ↦ depthMass L mbar K
    let ej : ℕ → ℝ := q
    let μ : ℝ := (L : ℝ) ^ (k₀ + 1) * depthMass L mbar K
    let qc : ℝ := q (k₀ + 1)
    let αc : Set.powersetCard (Fin 3) 1 → ℝ := αχ (k₀ + 1)
    let 𝔓X : Finset (Fin 3 → ZMod (L * chamberFlowSide L m T K (k₀ + 1))) →
        (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
            1)))))
          (Fin 3) → ℂ) → ℂ := fun X ζ ↦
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
          (k₀ + 1) X ζ
    let 𝔓 : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)), 𝔓X X (fun l ↦ t * (ĉ₀ l : ℂ))
    let ℓ₀ : (LatticeLink (Fin 3 → ZMod (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ +
        1)))))
        (Fin 3) → ℝ) → ℂ → ℂ := fun ĉ₀ t ↦
      𝔓 ĉ₀ t +
      ∑' i : ℕ, (-1) ^ (i + 1) *
        (((coarseOperatorC (n := 2)
            (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
            chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
            (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))
              (siteCast rfl x))
            ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
            (linkPhaseC qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
            (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc)))⁻¹ *
          ((coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))
              (chamberSitePhase L (k₀ + 1) qc ((fun l ↦ t * (ĉ₀ l : ℂ)) +
                  chamberSeamField (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))))
                      αc))) -
            (coarseOperatorC (n := 2)
              (ZMod.torusCast (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))))
              chamberGamma ![6, 6 * √2, 6 * √2, 6] ρ
              (fun x ↦ torusBlockIndex (L ^ (k₀ + 1)) (L * (L ^ m * chamberFlowSide L m T K (k₀ +
                  1)))
                (siteCast rfl x))
              ((L ^ (k₀ + 1) : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L (k₀ + 1)) μ
              (linkPhaseC qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))
              (chamberSitePhase L (k₀ + 1) qc (chamberSeamField
                  (L ^ (k₀ + 1) * (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1)))) αc))))) ^
                      i).trace / i
    let txp : ℝ := q (k₀ + 1) ^ (3 * ε) / (√h * Cβ)
    let g₁ : ℝ := (1 - (L : ℝ)⁻¹)⁻¹ + 4 / μm
    let pβ : ℝ := (Dβ / (η * ((L ^ (k₀ + 1) : ℕ) : ℝ)) + 2 * ((L ^ m : ℕ) : ℝ) + 4) ^ 3
    let Cfr : ℝ := 2592 * Cd * count₀ * Cβ ^ 2 *
      (((L ^ m : ℕ) : ℝ) ^ 2 * Dβ ^ 3 * ((L : ℝ) ^ 4 / h ^ 2) + 8 * ((L ^ m : ℕ) : ℝ) ^ 5 * h)
    let Bwr : ℝ := 16 * Real.exp 6 * Cd * ((L ^ m : ℕ) : ℝ) ^ 3 * count₀ * pβ *
      Real.exp (-((L * chamberFlowSide L m T K (k₀ + 1) : ℕ) : ℝ))
    let B₁ : ℝ := 16 * g₁ * (1328 * 𝒮 ^ 2) * pβ * q (k₀ + 1) ^ (2 * ε)
    let tx : ℝ := q (k₀ + 1) ^ (3 * ε) / (1 + √h * Cβ)
    let rt : ℝ := tx / 4
    let vt : ℝ := depthLogCharge L vK (K - k)
    let mt : ℝ := (chamberTunedFlowPair L m (T + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).1
    let εv : ℝ := (chamberTunedFlowPair L m (T + 1) K vK ε α κd ρ bE mbar (p₀ : ℝ) rf).2
    let Ystop : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
        ℝ) → (LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))))
          (Fin 3) → ℂ) → ℂ := fun A ζ ↦
        chamberTerminalDensity ρ ((L : ℝ) ^ (k₀ + 1) * depthMass L mbar K) L (k₀ + 1)
          (L * (L ^ m * chamberFlowSide L m T K (k₀ + 1))) (L ^ (k₀ + 1) * L ^ m) rfl
          (fun x ↦ cubeIndex (L ^ (k₀ + 1) * L ^ m) (L * chamberFlowSide L m T K (k₀ + 1)) x.1)
          (Real.exp (-depthLogCharge L vK (K - (k₀ + 1)))) α
          (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - (k₀ + 1))))
          (chamberFlowPairVacuumOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
            (chamberFlowProjectedFamily L hL m T K bE) mt εv (k₀ + 1) : ℂ)
          ((chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
            (chamberFlowProjectedFamily L hL m T K bE) mt (k₀ + 1)).1 : ℂ)
          (connectedPolymers (L * chamberFlowSide L m T K (k₀ + 1)))
          (accumulatedDeterminant
            (C := fun n ↦ Fin 3 → ZMod (L * chamberFlowSide L m T K n))
            (A := fun n ↦ LatticeLink
              (Fin 3 → ZMod (L ^ n * (L * (L ^ m * chamberFlowSide L m T K n)))) (Fin 3) → ℂ)
            (fun n ↦ connectedPolymers (L * chamberFlowSide L m T K n))
            (fun n Y ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (Y.image (torusCoarse L (chamberFlowSide L m T K n))).map (siteCast h).toEmbedding
              else ∅)
            (fun n Cn ↦ if h : chamberFlowSide L m T K n = L * chamberFlowSide L m T K (n + 1) then
              (connectionScale L (L ^ n) (L ^ m * chamberFlowSide L m T K n)
                ((fun l : LatticeLink
                    (Fin 3 → ZMod (L * L ^ n * (L ^ m * chamberFlowSide L m T K n))) (Fin 3) ↦
                  Cn (LatticeLink.congr (siteCast (outputSide_eq_of_eq_mul L n (L ^ m) h))
                    (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
            (fun n ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K n) n
              (depthMass L mbar K) (Real.exp (-depthLogCharge L vK (K - n)))
              (fun _ ↦ Real.pi / Real.exp (-depthLogCharge L vK (K - n))))
            (k₀ + 1))
          (extendFamily _ (chamberFlowPairActivityOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
            (chamberFlowProjectedFamily L hL m T K bE)
            (fun n ↦ (chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
              (chamberFlowProjectedFamily L hL m T K bE) mt n).1) (k₀ + 1)).1.1)
          (extendFamily_mem_even_of_mem_chamberActivitySpace
            (chamberRealActivitySpace.val_mem_chamberActivitySpace _))
            A ζ
    let P : (Fin 3 → ℝ) → (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ) → LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ := fun θ A ↦ A +
          fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
              (Fin 3) ↦ θ l.dir / (Real.exp (-depthLogCharge L vK (K - k)) *
                ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ))
    Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁ ≤ 1 / 4 →
      28 ≤ p₀ * vt ^ (p₀ - 1) →
      ∀ (pt : ℝ),
      1 ≤ pt →
      pt ≤ depthLogCharge L vK (K - k) ^ ps →
      (∀ i < stopLevel L m rf T K vK,
        |(chamberFlowPairProducedOf ρ L m T K vK ε α κd mbar (p₀ : ℝ)
          (chamberFlowProjectedFamily L hL m T K bE) mt i).1| ≤
          Real.exp (-depthLogCharge L vK (K - i)) ^ (3 / 4 - 8 * ε)) →
      let Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) := (Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi) ×ˢ
        terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K k)) pt
      ∀ (G : (↥F → ℂ) → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ) → ℂ),
      (∀ t : ↥F → ℂ, (∀ i, ‖t i‖ < tx) → ∀ θ : Fin 3 → ℝ, ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m *
        chamberFlowSide L m T K k)) pt, dirMean A = 0 → Ystop (P θ A) (fun l ↦ ∑ u : ↥F, t u * (ĉ u
        l : ℂ)) = Ystop (P θ A) (fun l ↦ ∑ u : ↥F, (0 : ↥F → ℂ) u * (ĉ u l : ℂ)) * Complex.exp (G t
        (θ, A))) →
      ∀ (Φ Rsf Lc : (↥F → ℂ) → ℂ),
      ∀ c₁ : Fin 3 → ℕ,
      ∀ (Bt M₁ κ₁ sκ ϖ ϖp ν : ℝ),
      (∀ t : ↥F → ℂ, Rsf t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K k))
        (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k * pt),
        fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t : ↥F → ℂ, Lc t = (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc in (towerGood (Fin 3) L bE k (L * (L ^ m * chamberFlowSide L m T K
        k)) (fun j ↦ (vt + ((j : ℕ) + 1 : ℝ) * Real.log L / 2) ^ p₀) (towerCurlScale L (Fin 3) k *
        pt))ᶜ, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k))
        chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej 0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6
        * √2, 6] : Fin 4 → ℝ) i + mj 0) mt ((fun lt ↦ ((towerTransversePotential (Fin 3) L k (L * (L
        ^ m * chamberFlowSide L m T K k)) Fc lt + θ lt.dir / ((ej 0) * (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ)) + (fun l : LatticeLink (Fin 3 → ZMod
        (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k)) (Fin 3) ↦ ∑ u : ↥F, t u * ((e⁻¹ *
        periodizedSource (fun _ ↦ towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k) η
        (referenceCellForm p η (latticePoint η wl) β u) (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL)) / (∫ θ in Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (-Real.pi) Real.pi, ((2 *
        Real.pi) ^ 3)⁻¹ • ∫ Fc, fineWeight (ZMod.torusCast (towerSize L (L * (L ^ m *
        chamberFlowSide L m T K k)) k)) chamberGamma (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) ρ εv (ej
        0) (ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i + mj 0) mt (fun lt ↦
        ((towerTransversePotential (Fin 3) L k (L * (L ^ m * chamberFlowSide L m T K k)) Fc lt + θ
        lt.dir / ((ej 0) * (towerSize L (L * (L ^ m * chamberFlowSide L m T K k)) k : ℕ)) : ℝ) : ℂ))
        ∂((stdGaussian (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k))).map (exactCurvatureSpace (Fin 3) (towerSize L (L * (L ^ m * chamberFlowSide L m T
        K k)) k)).subtypeL))) →
      (∀ t ∈ Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2), Φ t = Rsf t + Lc t) →
      ∀ (C₀ t₂ Dj : ℝ),
      1 ≤ C₀ →
      (∀ y : ℂ, ‖y‖ ≤ t₂ → ‖ℓ₀ (ĉ c₁) y‖ ≤
        (Cfr * q (k₀ + 1) ^ (4 * ε) + Bwr + B₁) * ‖y‖ ^ 2 / tx ^ 2) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y : ℂ, ‖y‖ ≤ t₂ →
        ‖G (Pi.single c y) x - ℓ₀ (ĉ c₁) y‖ ≤ 3 / 8 * ‖y‖ / tx) →
      (∀ x ∈ Ωsf, ∀ T' : Finset ↥F, 2 ≤ T'.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ t₂) →
        ‖Function.variableSetComponent (fun t ↦ G t x) T' t‖ ≤ ϖp) →
      0 < t₂ →
      8 * (Fintype.card ↥F : ℝ) * t₂ ≤ tx →
      (Fintype.card ↥F : ℝ) * t₂ ^ 2 ≤ e ^ 2 →
      4 * (Fintype.card ↥F : ℝ) * Dj * t₂ ^ 2 ≤ e ^ 2 →
      48 * B ^ 2 * (2 * r + 4) ^ 3 ≤ Dj →
      18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 * Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2)) ≤ 1 / 4 →
      ν = ((√(18 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-vt ^ p₀ / 2) +
        6 * ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) ^ 3 *
          Real.exp (-(pt - 1) ^ 2 / (2 * C₀ ^ 2))) * Real.exp (Dj / 2)) ^ (1 / 3 : ℝ) *
        (2 + Real.exp (Dj / 2)) ^ (2 / 3 : ℝ)) ^ (1 / Fintype.card ↥F : ℝ) * 5 *
          (2 * Fintype.card ↥F * rt / t₂) ^ 4 →
      ∀ g : ↥F → (Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K
        k))) (Fin 3) → ℝ) → ℂ → ℂ,
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ContinuousOn (g c x) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        Set.EqOn (Complex.exp ∘ g c x) (fun s ↦ Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (Pi.single c s : ↥F → ℂ) u * (ĉ u l : ℂ)) / Ystop (P x.1 x.2) (fun l ↦ ∑ u : ↥F,
          (0 : ↥F → ℂ) u * (ĉ u l : ℂ))) (Metric.ball 0 txp)) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c, g c x 0 = 0) →
      (∀ x ∈ Ωsf, dirMean x.2 = 0 → ∀ c,
        ∀ s ∈ Metric.ball (0 : ℂ) txp, ‖g c x s - ℓ₀ (ĉ c₁) s‖ ≤ M₁) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        DiffContOnCl ℂ (fun s ↦ G (Pi.single c s) x - ℓ₀ (ĉ c₁) s) (Metric.ball 0 (tx / 2))) →
      (∀ x ∈ Ωsf, dirMean x.2 ≠ 0 → ∀ c,
        ∀ z ∈ Metric.sphere (0 : ℂ) (tx / 2), ‖G (Pi.single c z) x - ℓ₀ (ĉ c₁) z‖ ≤ M₁) →
      ∀ (nR : ℕ) [NeZero nR] (wR : Fin 4 → ℝ) (μR qR : ℝ), 2 ≤ nR → (∀ i, wR i ≠ 0) →
      0 ≤ wR 0 → 0 ≤ wR (Fin.last 3) → 0 < qR →
      ∀ eF : ↥F ≃ (Fin 3 → Fin (2 * L)),
      (∀ x : ↥F → ℝ, (∀ i, |x i| < tx / 2) →
        (referenceCompensatedMGF nR p L wR ρ μR qR η e (latticePoint η wl) β (x ∘ eF.symm) : ℂ) =
          Φ fun i ↦ (x i : ℂ)) →
      DifferentiableOn ℂ Φ (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2)) →
      (∀ x ∈ Ωsf, DifferentiableOn ℂ (fun t ↦ G t x) (Set.univ.pi fun
        _ : ↥F ↦ Metric.ball (0 : ℂ) (tx / 2))) →
      (∀ x ∈ Ωsf, ContinuousOn (fun t ↦ G t x) (Set.univ.pi fun _ :
        ↥F ↦ Metric.closedBall (0 : ℂ) (tx / 2))) →
      (∀ t, Measurable fun x ↦ G t x) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ c, ‖t c‖ = rt) → ‖Complex.exp (G t
        x)‖ ≤ Bt) →
      (∀ x ∈ Ωsf, G 0 x = 0) →
      0 ≤ κ₁ →
      2 * M₁ ≤ κ₁ →
      κ₁ ≤ 1 →
      0 < sκ →
      sκ < 1 →
      2 * ϖp ≤ κ₁ ^ Fintype.card ↥F →
      (Fintype.card ↥F : ℝ) * κ₁ ^ (1 - sκ) ≤ 1 / 2 →
      2 ≤ Fintype.card ↥F →
      ν ≤ κ₁ ^ sκ →
      ∀ (D : (↥F → ℂ) → ℂ) (W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ) (αG ϑ₀ dsep qx
        CV h_G M Kpol rs CW : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg] (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F
        → ℂ) → Mg →ₗ[ℂ] Ng) (gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : ((Fin 3 → ℝ)
        × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg) (𝒳P : ((Fin 3 → ℝ) × (LatticeLink
        (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg) (E
        : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin
        3) → ℝ)) → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
        ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (DDEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
        chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg)
        (Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
        (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ) (supp : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
        * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Finset Ig) (dJ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg →
        Jg → ℕ) (eX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ) (DX dM : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → ℝ) (dXP dPX : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        Pg → ℝ) (dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ) (Pz Qz : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg) (dZ : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Pg → ℝ) (π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → Jg → Zg) (pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
        * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg) (dY : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg →
        Zg → ℝ) (A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin
        3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg
        → Jg → ℂ) (DVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m
        T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L *
        (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Zg → ℕ) (d₀f : ((Fin 3 → ℝ) ×
        (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F →
        ↥F → ℝ) (Jr₁ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
        K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
        → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) →
        Finset Jg) (hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      ReferenceRootFrame ρ L m T K k κ Cd tx pβ ϖ ϖp mj ej αχ F ĉ G Ωsf D W d αG ϑ₀ dsep qx CV h_G M
        Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
        Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc'
        C₁ →
    ∀ dd : ℕ, dd ≠ 0 → dd ≤ 4 → ∀ c₀ : ℝ,
      (c₀ : ℂ) = iteratedDeriv dd (fun sκ ↦ Complex.exp (ℓ₀ (ĉ c₁) sκ)) 0 →
      referenceRoot nR p L wR ρ μR qR η e c₀ (latticePoint η wl) β dd ≤
          (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ∧
        (dd.factorial : ℝ) / rt ^ dd * (2 * Real.exp 1 * κ₁ ^ sκ + ν) ≤
          8 * (dd.factorial : ℝ) / rt ^ dd * κ₁ ^ sκ := by
  have hL1 : 1 < L := lt_of_lt_of_le (by norm_num) hL8
  have hL1r : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL1.le
  have H := exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement.{v} hρ hρ1 L
    hL hL8 hL2400 hα0 hα1 bE hbE hLfl hε hε200 hεα hαh0 hαh1
  refine H.elim fun 𝒮 H ↦ H.2.elim fun a H' ↦ ⟨𝒮, H.1, a, H'.1, fun κ hκ1 hκ2 CF CPph γw hγw hCF
    κd hκd1 hκd2 p₀ ↦ ?_⟩
  refine ((H'.2 κ hκ1 hκ2 CF CPph γw hγw hCF κd hκd1 hκd2 p₀).and
    (exists_chargeCeiling_seamStop_stopDensity_add_twist_eq_mul_tower_marks_of_topPair
      hρ hρ1 L hL
      hα0 hα1 bE hbE hLfl κd hκd1 hκd2 ε hε hε200 hεα p₀)).mono fun m hm ps ↦ ?_
  refine (hm.1 ps).elim fun ē₁ HA ↦ (hm.2 ps).elim fun ē₃ H3 ↦
    ⟨min ē₁ ē₃, lt_min HA.1 H3.1, ?_⟩
  intro rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 k₀ hk₀ k b1 b2 b3 b4 q hqv αχ hαχ Cd
    hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ hh he e3 e4 e5 hCβ e7 ĉ hĉ μm
    f1 f2 f3 f4 mj ej μ qc αc 𝔓X 𝔓 ℓ₀ txp g₁ pβ Cfr Bwr B₁ tx rt vt mt εv Ystop P hB₀ h28 pt hpt1
    hpt hwin
  have hqpos : ∀ i, 0 < q i := fun i ↦ by
    rw [hqv i]
    exact Real.exp_pos _
  have hCβ0 : 0 < Cβ := by
    rw [hCβ]
    exact mul_pos (mul_pos (mul_pos two_pos (Real.sqrt_pos.2 hh))
      (add_pos_of_pos_of_nonneg (add_pos one_pos hh) (by positivity))) c4
  have xrad1 : tx * (√h * Cβ) ≤ q (k₀ + 1) ^ (3 * ε) :=
    (markRadii_pos_and_radius_conditions (ε := ε) (hqpos (k₀ + 1)) hh hCβ0).1.2
  have xrad : tx * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) ≤
      Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ^ (3 * ε) := by
    rw [← hCβ, ← hqv]
    exact xrad1
  have xηh : η * ((L ^ (k₀ + 1) : ℕ) : ℝ) ≤ h := by
    rcases e5 with e5 | e5 <;> rw [e5]
    · exact div_le_self hh.le hL1r
    · exact div_le_self hh.le (one_le_pow₀ hL1r)
  have xesh : q (k₀ + 1) ≤ e * √h := by
    rw [e4]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt xηh) he.le
  have xesh' : Real.exp (-depthLogCharge L vK (K - (k₀ + 1))) ≤ e * √h := by
    rw [← hqv]
    exact xesh
  exact HA.2 rf T K vK mbar cf a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 (a11.trans (min_le_left _ _)) k₀ hk₀
    b1 b2 b3 b4 q hqv αχ hαχ Cd hCd β z η r B c1 c2 c3 c4 c5 c6 c7 c8 c9 p wl d1 d2 F hF h e Cβ Dβ
    hh he e3 e4 e5 hCβ e7 ĉ hĉ μm f1 f2 f3 f4 mt εv Ystop hB₀ h28 pt hpt1 hpt
    (H3.2 rf T K vK mbar (le_trans (by norm_num) a2) a3 a4 a5 a6 a7 a10
      (a11.trans (min_le_right _ _)) hwin k₀ hk₀ p
    η e B r h β z (latticePoint η wl) F d1 c1 c2 he c4 c3 c5 c6 c7 c8 xηh d2 hF xesh' ĉ hĉ ej mj
      (by change q 0 = _; rw [hqv 0, Nat.sub_zero]) rfl vt rfl tx xrad pt (zero_le_one.trans hpt1)
      hpt)

end AbelianGauge

/-- info:
'AbelianGauge.exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement

/-- info:
'AbelianGauge.exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_forall_order_referenceRoot_le_of_seam_flowStop_of_complement

/-- info:
'AbelianGauge.exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement

/--
info:
'AbelianGauge.exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_order_referenceRoot_le_of_stopIdentity_flowStop_of_complement_freeLog

/--
info:
'AbelianGauge.exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  AbelianGauge.exists_forall_order_referenceRoot_le_of_topPair_flowStop_of_complement_freeLog
