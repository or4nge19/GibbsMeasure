/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberLevelOperators

/-!
# The iteration transport of the step densities

The step `T_k^x` of QED3.tex 31a47c5 (eq:rgnl-exact-step, l.12702–12706) maps a level-`k` density
to a level-`(k+1)` density. In the carrier its output `chamberInputDensity … (k + 1) (M K') …`
lives on the fine torus `(ℤ/L L^k (M K'))³` (the torus of `Extraction.connectionScale`,
`chamberExternalStep` and lane C9's `chamberScaledCorrection`), with coarse side `M K'`, cut-off
`L L^k M` and the cubes `cubeIndex (L L^k M) K'`; the input of the next step is typed on
`(ℤ/L^{k+1} (L (M K'')))³` with coarse side `L (M K'')`, cut-off `L^{k+1} M` and the cubes
`cubeIndex (L^{k+1} M) (L K'')`. With `K' = L K''` ("`ℓ/L` admissible", l.9479–9480) these are
the same tori under different natural-number expressions (RV71 T6).

* `val_chamberInputDensity_transport`, `chamberTerminalDensity_transport`: the input density and
  its Berezin integral are natural under `siteCast` of the coarse side `N`, the fine side `T` and
  the cut-off `sc`, with the activity legs relabelled by `Extraction.scaleLeg` and the generator
  orders transported; the coarse generators are relabelled by `siteCast`.
* `val_chamberInputDensity_succ_transport`, `chamberTerminalDensity_succ_transport`: at
  `K' = L K''`, the output density of step `k` IS the input density of step `k + 1` (same polymer
  set `𝒫_{k+1} = connectedPolymers (L K'')`, the cube maps match, `cubeIndex_siteCast_succ`).
* `exists_chamberDensity_transport_data`: witness of the hypotheses — for any data on one side
  there are orders and data on the other side related as required.
* `scaleLeg_rfl`, `scaleLeg_symm_scaleLeg`: the leg relabelling is invertible.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm

namespace AbelianGauge

open Extraction

section Leg

variable {T sc : ℕ} {s : Type*}

/-- Relabelling the legs along `T = T` and `sc ≤ sc` is the identity. -/
theorem scaleLeg_rfl (h : sc ≤ sc) (a : ActivityLeg T sc s) : scaleLeg rfl h a = a := by
  rcases a with ξ | ζ
  · simp only [scaleLeg, Sum.map_inl, siteCast_rfl]
  · simp only [scaleLeg, Sum.map_inr, siteCast_rfl, Prod.mk.eta]
    rfl

/-- The relabellings of the legs along `T = T'`, `sc = sc'` and back are inverse. -/
theorem scaleLeg_symm_scaleLeg {T' sc' : ℕ} (e : T = T') (hsc : sc = sc')
    (a : ActivityLeg T sc s) : scaleLeg e.symm hsc.ge (scaleLeg e hsc.le a) = a := by
  subst e hsc
  rw [scaleLeg_rfl, scaleLeg_rfl]

end Leg

section Transport

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k : ℕ) {N₁ N₂ T₁ T₂ sc₁ sc₂ : ℕ} [NeZero N₁]
  [NeZero N₂] [NeZero T₁] [NeZero T₂] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]
  [i₁ : LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
  [i₂ : LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2))]
  [j₁ : LinearOrder (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2))]
  [j₂ : LinearOrder (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2))]

/-- **The input density is natural under relabelling the tori** (the iteration transport, RV71 T6;
QED3.tex 31a47c5 eq:rg-step-input-density l.10650–10658): for `N₁ = N₂`, `T₁ = T₂`,
`sc₁ = sc₂`, generator orders that correspond under `siteCast` and `scaleLeg`, and data on the
second side that are the relabelled data of the first (cube map, external scalars `𝔓`, activities
`𝓔` with their legs relabelled, block field `A` and external connection `C`), the density on the
first side with its coarse generators relabelled is the density on the second side. -/
theorem val_chamberInputDensity_transport (hN : N₁ = N₂) (e : T₁ = T₂) (hsc : sc₁ = sc₂)
    (hT₁ : T₁ = L ^ k * N₁) (hT₂ : T₂ = L ^ k * N₂)
    (hi : ∀ a b : (Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2),
      i₂.le (siteCast hN a.1, a.2) (siteCast hN b.1, b.2) ↔ i₁.le a b)
    (hj : ∀ a b : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2),
      j₂.le (scaleLeg e hsc.le a) (scaleLeg e hsc.le b) ↔ j₁.le a b)
    (cube₁ : ChamberSite T₁ → Cb) (cube₂ : ChamberSite T₂ → Cb)
    (hcube : ∀ x, cube₂ (siteCast e x.1, x.2) = cube₁ x) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓₁ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) → ℂ)
    (𝔓₂ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) → ℂ)
    (h𝔓 : ∀ X C, 𝔓₂ X C =
      𝔓₁ X fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
    (𝓔₁ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝓔₂ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔 : ∀ X ζ, 𝓔₂ X ζ = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          toLex (scaleLeg e.symm hsc.ge (ofLex g).1, (ofLex g).2))
      (𝓔₁ X (fun l ↦ ζ.1 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
        fun l ↦ ζ.2 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))))
    (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) :
    ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
          toLex (((siteCast hN).symm (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2))
        (WeightedEven.val _ 1 (chamberInputDensity ρ μk L k N₁ sc₁ hT₁ cube₁ q α αχ εv m Pol 𝔓₁
          𝓔₁ h𝓔₁ (fun l ↦ A (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l))
          (fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)))) =
      WeightedEven.val _ 1
        (chamberInputDensity ρ μk L k N₂ sc₂ hT₂ cube₂ q α αχ εv m Pol 𝔓₂ 𝓔₂ h𝓔₂ A C) := by
  subst hN e hsc
  have hi' : i₂ = i₁ := LinearOrder.ext fun a b ↦ by
    simpa only [siteCast_rfl, Prod.mk.eta] using hi a b
  subst hi'
  have hj' : j₂ = j₁ := LinearOrder.ext fun a b ↦ by simpa only [scaleLeg_rfl] using hj a b
  subst hj'
  have hc : cube₂ = cube₁ := funext fun x ↦ by simpa only [siteCast_rfl, Prod.mk.eta] using hcube x
  subst hc
  have hp : 𝔓₂ = 𝔓₁ := funext fun X ↦ funext fun C ↦ by
    rw [h𝔓]
    simp only [linkCongr_siteCast_rfl]
  subst hp
  have hlegs : (LinearMap.funLeft ℂ ℂ fun g : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      toLex (scaleLeg (rfl : T₁ = T₁) (le_refl sc₁) (ofLex g).1, (ofLex g).2)) = LinearMap.id :=
    LinearMap.ext fun f ↦ funext fun g ↦ by
      simp only [LinearMap.funLeft_apply, scaleLeg_rfl, Prod.mk.eta, toLex_ofLex,
        LinearMap.id_apply]
  have he : 𝓔₂ = 𝓔₁ := funext fun X ↦ funext fun ζ ↦ by
    rw [h𝓔, hlegs, ExteriorAlgebra.map_id, AlgHom.id_apply]
    simp only [linkCongr_siteCast_rfl, Prod.mk.eta]
  subst he
  have hA : (fun l ↦ A (LatticeLink.congr (siteCast (rfl : N₁ = N₁)) (Equiv.refl (Fin 3)) l)) =
      A := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  have hC : (fun l ↦ C (LatticeLink.congr (siteCast (rfl : T₁ = T₁)) (Equiv.refl (Fin 3)) l)) =
      C := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  have hg : (LinearMap.funLeft ℂ ℂ fun g : ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
      toLex (((siteCast (rfl : N₁ = N₁)).symm (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2)) =
      LinearMap.id :=
    LinearMap.ext fun f ↦ funext fun g ↦ by
      simp only [LinearMap.funLeft_apply, siteCast_symm_rfl, Prod.mk.eta, toLex_ofLex,
        LinearMap.id_apply]
  rw [hA, hC, hg, ExteriorAlgebra.map_id, AlgHom.id_apply]

/-- **The integrated density is natural under relabelling the tori**: under the hypotheses of
`val_chamberInputDensity_transport`, `y_k^x` (QED3.tex 31a47c5 l.12715) on the first side at the
relabelled arguments is `y_k^x` on the second side. -/
theorem chamberTerminalDensity_transport (hN : N₁ = N₂) (e : T₁ = T₂) (hsc : sc₁ = sc₂)
    (hT₁ : T₁ = L ^ k * N₁) (hT₂ : T₂ = L ^ k * N₂)
    (hi : ∀ a b : (Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2),
      i₂.le (siteCast hN a.1, a.2) (siteCast hN b.1, b.2) ↔ i₁.le a b)
    (hj : ∀ a b : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2),
      j₂.le (scaleLeg e hsc.le a) (scaleLeg e hsc.le b) ↔ j₁.le a b)
    (cube₁ : ChamberSite T₁ → Cb) (cube₂ : ChamberSite T₂ → Cb)
    (hcube : ∀ x, cube₂ (siteCast e x.1, x.2) = cube₁ x) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ) (Pol : Finset (Finset Cb))
    (𝔓₁ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) → ℂ)
    (𝔓₂ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) → ℂ)
    (h𝔓 : ∀ X C, 𝔓₂ X C =
      𝔓₁ X fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
    (𝓔₁ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝓔₂ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔 : ∀ X ζ, 𝓔₂ X ζ = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          toLex (scaleLeg e.symm hsc.ge (ofLex g).1, (ofLex g).2))
      (𝓔₁ X (fun l ↦ ζ.1 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
        fun l ↦ ζ.2 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))))
    (A : LatticeLink (Fin 3 → ZMod N₂) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L k N₁ sc₁ hT₁ cube₁ q α αχ εv m Pol 𝔓₁ 𝓔₁ h𝓔₁
        (fun l ↦ A (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l))
        (fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) =
      chamberTerminalDensity ρ μk L k N₂ sc₂ hT₂ cube₂ q α αχ εv m Pol 𝔓₂ 𝓔₂ h𝓔₂ A C := by
  subst hN e hsc
  have hi' : i₂ = i₁ := LinearOrder.ext fun a b ↦ by
    simpa only [siteCast_rfl, Prod.mk.eta] using hi a b
  subst hi'
  have hj' : j₂ = j₁ := LinearOrder.ext fun a b ↦ by simpa only [scaleLeg_rfl] using hj a b
  subst hj'
  have hc : cube₂ = cube₁ := funext fun x ↦ by simpa only [siteCast_rfl, Prod.mk.eta] using hcube x
  subst hc
  have hp : 𝔓₂ = 𝔓₁ := funext fun X ↦ funext fun C ↦ by
    rw [h𝔓]
    simp only [linkCongr_siteCast_rfl]
  subst hp
  have hlegs : (LinearMap.funLeft ℂ ℂ fun g : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
      toLex (scaleLeg (rfl : T₁ = T₁) (le_refl sc₁) (ofLex g).1, (ofLex g).2)) = LinearMap.id :=
    LinearMap.ext fun f ↦ funext fun g ↦ by
      simp only [LinearMap.funLeft_apply, scaleLeg_rfl, Prod.mk.eta, toLex_ofLex,
        LinearMap.id_apply]
  have he : 𝓔₂ = 𝓔₁ := funext fun X ↦ funext fun ζ ↦ by
    rw [h𝓔, hlegs, ExteriorAlgebra.map_id, AlgHom.id_apply]
    simp only [linkCongr_siteCast_rfl, Prod.mk.eta]
  subst he
  have hA : (fun l ↦ A (LatticeLink.congr (siteCast (rfl : N₁ = N₁)) (Equiv.refl (Fin 3)) l)) =
      A := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  have hC : (fun l ↦ C (LatticeLink.congr (siteCast (rfl : T₁ = T₁)) (Equiv.refl (Fin 3)) l)) =
      C := funext fun l ↦ by rw [linkCongr_siteCast_rfl]
  rw [hA, hC]

end Transport

section Witness

variable {N₁ N₂ T₁ T₂ sc₁ sc₂ : ℕ} {Cb : Type*}
  [i₁ : LinearOrder ((Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2))]
  [j₁ : LinearOrder (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2))]

/-- **Witness of the hypotheses of the transport**: for every generator order and data on the
first side there are orders and data on the second side related as
`val_chamberInputDensity_transport` requires (the lifted orders and the relabelled data). -/
theorem exists_chamberDensity_transport_data (hN : N₁ = N₂) (e : T₁ = T₂) (hsc : sc₁ = sc₂)
    (cube₁ : ChamberSite T₁ → Cb)
    (𝔓₁ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) → ℂ)
    (𝓔₁ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T₁) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) :
    ∃ (i₂ : LinearOrder ((Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2)))
      (j₂ : LinearOrder (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2))) (cube₂ : ChamberSite T₂ → Cb)
      (𝔓₂ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) → ℂ)
      (𝓔₂ : Finset Cb → (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod T₂) (Fin 3) → ℂ) →
          ExteriorAlgebra ℂ (ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)),
      (∀ a b : (Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2),
        i₂.le (siteCast hN a.1, a.2) (siteCast hN b.1, b.2) ↔ i₁.le a b) ∧
      (∀ a b : ActivityLeg T₁ sc₁ (Fin 2 ⊕ Fin 2),
        j₂.le (scaleLeg e hsc.le a) (scaleLeg e hsc.le b) ↔ j₁.le a b) ∧
      (∀ x, cube₂ (siteCast e x.1, x.2) = cube₁ x) ∧
      (∀ X C, 𝔓₂ X C =
        𝔓₁ X fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) ∧
      (∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _)) ∧
      (∀ X ζ, 𝓔₂ X ζ = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
          fun g : ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
            toLex (scaleLeg e.symm hsc.ge (ofLex g).1, (ofLex g).2))
        (𝓔₁ X (fun l ↦ ζ.1 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
          fun l ↦ ζ.2 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)))) := by
  have p : ∀ c : (Fin 3 → ZMod N₁) × (Fin 2 ⊕ Fin 2),
      ((siteCast hN).symm (siteCast hN c.1), c.2) = c := fun c ↦ by
    rw [Equiv.symm_apply_apply]
  refine ⟨LinearOrder.lift' (fun a : (Fin 3 → ZMod N₂) × (Fin 2 ⊕ Fin 2) ↦
      ((siteCast hN).symm a.1, a.2)) fun a b h ↦ by
        simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
        exact Prod.ext h.1 h.2,
    LinearOrder.lift' (scaleLeg e.symm hsc.ge) (scaleLeg_injective _ _),
    fun x ↦ cube₁ ((siteCast e).symm x.1, x.2),
    fun X C ↦ 𝔓₁ X fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
    fun X ζ ↦ ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ActivityLeg T₂ sc₂ (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 ↦
          toLex (scaleLeg e.symm hsc.ge (ofLex g).1, (ofLex g).2))
      (𝓔₁ X (fun l ↦ ζ.1 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
        fun l ↦ ζ.2 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))),
    fun a b ↦ Iff.of_eq (congrArg₂ (fun x y ↦ i₁.le x y) (p a) (p b)),
    fun a b ↦ Iff.of_eq (congrArg₂ (fun x y ↦ j₁.le x y) (scaleLeg_symm_scaleLeg e hsc a)
      (scaleLeg_symm_scaleLeg e hsc b)),
    fun x ↦ by simp only [Equiv.symm_apply_apply], fun _ _ ↦ rfl,
    fun _ _ ↦ map_mem_even _ (h𝓔₁ _ _), fun _ _ ↦ rfl⟩

end Witness

section Succ

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k M K'' : ℕ) [NeZero M] [NeZero K'']

omit [NeZero L] [NeZero M] [NeZero K''] in
/-- **The cube maps of the two typings agree**: the `M`-cube of a fine site of the output torus
`(ℤ/L L^k (M (L K'')))³` at the output cut-off `L L^k M` is the cube of the relabelled site of the
next step's torus `(ℤ/L^{k+1} (L (M K'')))³` at its cut-off `L^{k+1} M`. -/
theorem cubeIndex_siteCast_succ (e : L * L ^ k * (M * (L * K'')) = L ^ (k + 1) * (L * (M * K'')))
    (x : Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) :
    cubeIndex (L ^ (k + 1) * M) (L * K'') (siteCast e x) =
      cubeIndex (L * L ^ k * M) (L * K'') x := by
  have hv : ∀ {T' : ℕ} (e' : L * L ^ k * (M * (L * K'')) = T') (μ : Fin 3),
      (siteCast e' x μ).val = (x μ).val := fun e' μ ↦ by
    subst e'
    rw [siteCast_rfl]
  funext μ
  simp only [cubeIndex, hv e, show L ^ (k + 1) * M = L * L ^ k * M by ring]

variable [LinearOrder ((Fin 3 → ZMod (M * (L * K''))) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((Fin 3 → ZMod (L * (M * K''))) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg (L * L ^ k * (M * (L * K''))) (L * L ^ k * M) (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg (L ^ (k + 1) * (L * (M * K''))) (L ^ (k + 1) * M) (Fin 2 ⊕ Fin 2))]

/-- **The output of step `k` is the input of step `k + 1`** (RV71 T6; QED3.tex 31a47c5
l.12702–12706 iterated, "`ℓ/L` admissible" l.9479–9480): at `K' = L K''`, the level-`(k+1)`
density on the output torus `(ℤ/L L^k (M K'))³` (coarse side `M K'`, cut-off `L L^k M`, cubes
`cubeIndex (L L^k M) K'`, polymer set `𝒫_{k+1} = connectedPolymers K'`) with its coarse
generators relabelled is the level-`(k+1)` input density of the next step on
`(ℤ/L^{k+1} (L (M K'')))³` (coarse side `L (M K'')`, cut-off `L^{k+1} M`, cubes
`cubeIndex (L^{k+1} M) (L K'')`, the same polymer set), for orders and data related as in
`val_chamberInputDensity_transport` (witness `exists_chamberDensity_transport_data`). -/
theorem val_chamberInputDensity_succ_transport (hN : M * (L * K'') = L * (M * K''))
    (e : L * L ^ k * (M * (L * K'')) = L ^ (k + 1) * (L * (M * K'')))
    (hsc : L * L ^ k * M = L ^ (k + 1) * M)
    (hT : L * L ^ k * (M * (L * K'')) = L ^ (k + 1) * (M * (L * K'')))
    (hi : ∀ a b : (Fin 3 → ZMod (M * (L * K''))) × (Fin 2 ⊕ Fin 2),
      (siteCast hN a.1, a.2) ≤ (siteCast hN b.1, b.2) ↔ a ≤ b)
    (hj : ∀ a b : ActivityLeg (L * L ^ k * (M * (L * K''))) (L * L ^ k * M) (Fin 2 ⊕ Fin 2),
      scaleLeg e hsc.le a ≤ scaleLeg e hsc.le b ↔ a ≤ b)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓₁ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) (Fin 3) → ℂ) → ℂ)
    (𝔓₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) → ℂ)
    (h𝔓 : ∀ X C, 𝔓₂ X C =
      𝔓₁ X fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
    (𝓔₁ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * (L * K''))) (L * L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ (k + 1) * (L * (M * K''))) (L ^ (k + 1) * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔 : ∀ X ζ, 𝓔₂ X ζ = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ActivityLeg (L ^ (k + 1) * (L * (M * K''))) (L ^ (k + 1) * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2 ↦ toLex (scaleLeg e.symm hsc.ge (ofLex g).1, (ofLex g).2))
      (𝓔₁ X (fun l ↦ ζ.1 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
        fun l ↦ ζ.2 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))))
    (A : LatticeLink (Fin 3 → ZMod (L * (M * K''))) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) :
    ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ((Fin 3 → ZMod (L * (M * K''))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 ↦
          toLex (((siteCast hN).symm (ofLex g).1.1, (ofLex g).1.2), (ofLex g).2))
        (WeightedEven.val _ 1 (chamberInputDensity ρ μk L (k + 1) (M * (L * K''))
          (L * L ^ k * M) hT (fun x ↦ cubeIndex (L * L ^ k * M) (L * K'') x.1) q α αχ εv m
          (connectedPolymers (L * K'')) 𝔓₁ 𝓔₁ h𝓔₁
          (fun l ↦ A (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l))
          (fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)))) =
      WeightedEven.val _ 1 (chamberInputDensity ρ μk L (k + 1) (L * (M * K'')) (L ^ (k + 1) * M)
        rfl (fun x ↦ cubeIndex (L ^ (k + 1) * M) (L * K'') x.1) q α αχ εv m
        (connectedPolymers (L * K'')) 𝔓₂ 𝓔₂ h𝓔₂ A C) :=
  val_chamberInputDensity_transport ρ μk L (k + 1) hN e hsc hT rfl hi hj _ _
    (fun x ↦ cubeIndex_siteCast_succ L k M K'' e x.1) q α αχ εv m _ 𝔓₁ 𝔓₂ h𝔓 𝓔₁ 𝓔₂ h𝓔₁ h𝓔₂
    h𝓔 A C

/-- **The output of step `k` is the input of step `k + 1`, integrated**: at `K' = L K''`,
`y_{k+1}^x` of the output typing at the relabelled arguments is `y_{k+1}^x` of the next step's
input typing (QED3.tex 31a47c5 l.12715, eq:rgnl-integrated-step iterated). -/
theorem chamberTerminalDensity_succ_transport (hN : M * (L * K'') = L * (M * K''))
    (e : L * L ^ k * (M * (L * K'')) = L ^ (k + 1) * (L * (M * K'')))
    (hsc : L * L ^ k * M = L ^ (k + 1) * M)
    (hT : L * L ^ k * (M * (L * K'')) = L ^ (k + 1) * (M * (L * K'')))
    (hi : ∀ a b : (Fin 3 → ZMod (M * (L * K''))) × (Fin 2 ⊕ Fin 2),
      (siteCast hN a.1, a.2) ≤ (siteCast hN b.1, b.2) ↔ a ≤ b)
    (hj : ∀ a b : ActivityLeg (L * L ^ k * (M * (L * K''))) (L * L ^ k * M) (Fin 2 ⊕ Fin 2),
      scaleLeg e hsc.le a ≤ scaleLeg e hsc.le b ↔ a ≤ b)
    (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (εv m : ℂ)
    (𝔓₁ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) (Fin 3) → ℂ) → ℂ)
    (𝔓₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) → ℂ)
    (h𝔓 : ∀ X C, 𝔓₂ X C =
      𝔓₁ X fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))
    (𝓔₁ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L * L ^ k * (M * (L * K'')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L * L ^ k * (M * (L * K''))) (L * L ^ k * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (𝓔₂ : Finset (Fin 3 → ZMod (L * K'')) →
      (LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ (k + 1) * (L * (M * K''))) (L ^ (k + 1) * M)
          (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔₁ : ∀ X ζ, 𝓔₁ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔₂ : ∀ X ζ, 𝓔₂ X ζ ∈ CliffordAlgebra.even (0 : QuadraticForm ℂ _))
    (h𝓔 : ∀ X ζ, 𝓔₂ X ζ = ExteriorAlgebra.map (LinearMap.funLeft ℂ ℂ
        fun g : ActivityLeg (L ^ (k + 1) * (L * (M * K''))) (L ^ (k + 1) * M) (Fin 2 ⊕ Fin 2) ×ₗ
          Fin 2 ↦ toLex (scaleLeg e.symm hsc.ge (ofLex g).1, (ofLex g).2))
      (𝓔₁ X (fun l ↦ ζ.1 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l),
        fun l ↦ ζ.2 (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l))))
    (A : LatticeLink (Fin 3 → ZMod (L * (M * K''))) (Fin 3) → ℝ)
    (C : LatticeLink (Fin 3 → ZMod (L ^ (k + 1) * (L * (M * K'')))) (Fin 3) → ℂ) :
    chamberTerminalDensity ρ μk L (k + 1) (M * (L * K'')) (L * L ^ k * M) hT
        (fun x ↦ cubeIndex (L * L ^ k * M) (L * K'') x.1) q α αχ εv m
        (connectedPolymers (L * K'')) 𝔓₁ 𝓔₁ h𝓔₁
        (fun l ↦ A (LatticeLink.congr (siteCast hN) (Equiv.refl (Fin 3)) l))
        (fun l ↦ C (LatticeLink.congr (siteCast e) (Equiv.refl (Fin 3)) l)) =
      chamberTerminalDensity ρ μk L (k + 1) (L * (M * K'')) (L ^ (k + 1) * M) rfl
        (fun x ↦ cubeIndex (L ^ (k + 1) * M) (L * K'') x.1) q α αχ εv m
        (connectedPolymers (L * K'')) 𝔓₂ 𝓔₂ h𝓔₂ A C :=
  chamberTerminalDensity_transport ρ μk L (k + 1) hN e hsc hT rfl hi hj _ _
    (fun x ↦ cubeIndex_siteCast_succ L k M K'' e x.1) q α αχ εv m _ 𝔓₁ 𝔓₂ h𝔓 𝓔₁ 𝓔₂ h𝓔₁ h𝓔₂
    h𝓔 A C

end Succ

end AbelianGauge
