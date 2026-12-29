/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ReferenceRootFlowStopOrders

/-!
# The frame premises of the reference roots at the stop can be met

`ReferenceRootFrame` (ReferenceRootFlowStopOrders) bundles the premises on the frame data
`D W d … C₁` that the five statements of that file share. This file shows that the bundle is not
void:

* `AbelianGauge.ReferenceRootFrame.of_eq_empty`: when `Ωsf = ∅` and `F = ∅`, every premise over a
  point of `Ωsf` or over indices of `F` is vacuous and the count premise holds, so the frame follows
  from the polymer form `hD` of `D` and the scalar premises, at symbolic constants;
* `AbelianGauge.exists_referenceRootFrame`: a member, at `L = 2`, `m = 0`, `T = 8`, `K = k = 0`,
  `eV = (1/8) ^ 56`, `εV = 1/56` and empty bases.

## References

* QED3.tex 31a47c5: l.19335–19345.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory CubicalCochain CubicalCell AffineSignedPerm Matrix
  LatticeGauge LatticeGauge.Abelian
open Finset MvPolynomial SimpleGraph EuclideanSpace
open scoped ComplexOrder ContDiff Topology

universe v

namespace AbelianGauge

open Extraction Polymer

/-- **A frame with no stop points and no coefficient indices.** When `Ωsf = ∅` and `F = ∅`,
every premise of `ReferenceRootFrame` over a point of `Ωsf` or over a pair of indices of `F` is
vacuous and the count premise `hN` holds, so the frame follows from the polymer form `hD` of `D`
and the scalar premises. -/
theorem ReferenceRootFrame.of_eq_empty {ρ : ℝ} {L : ℕ} [NeZero L] [∀ a b : ℕ, LinearOrder
    (ActivityLeg a b (Fin 2 ⊕ Fin 2))] [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin
    3 → ZMod c))] [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))] [∀ c : ℕ, LinearOrder
    (ChamberSite c × (Fin 2 ⊕ Fin 2))] {m T K k : ℕ} {κ Cd tx pβ ϖ ϖp : ℝ} {mj ej : ℕ → ℝ} {αχ : ℕ →
    Set.powersetCard (Fin 3) 1 → ℝ} {F : Finset (Fin 3 → ℕ)} {ĉ : (Fin 3 → ℕ) → LatticeLink (Fin 3 →
    ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) → ℝ} {G : (↥F → ℂ) → (Fin 3 →
    ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ) → ℂ}
    {Ωsf : Set ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
    (Fin 3) → ℝ))} {D : (↥F → ℂ) → ℂ} {W : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
    chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → ℂ} {d : ↥F → ↥F → ℝ} {αG ϑ₀ dsep qx CV
    h_G M Kpol rs CW : ℝ} {N : ℕ} {Mg Ng : Type v} [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng]
    [Module ℂ Ng] {Ig Jg Pg Zg : Type v} [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg]
    [Fintype Zg] [DecidableEq Zg] {bM : Module.Basis Ig ℂ Mg} {bN : Module.Basis Jg ℂ Ng} {Hf :
    ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
    ℝ)) → (↥F → ℂ) → Mg →ₗ[ℂ] Ng} {gF : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
    chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng} {GF : ((Fin 3 → ℝ) ×
    (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F →
    (↥F → ℂ) → Mg →ₗ[ℂ] Ng} {𝒳 : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
    chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Finset Pg} {𝒳P : ((Fin 3 → ℝ) × (LatticeLink (Fin 3
    → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Pg} {E : ((Fin 3 →
    ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg →
    (↥F → ℂ) → ExteriorAlgebra ℂ Mg} {DEf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
    chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg} {DDEf :
    ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
    ℝ)) → ↥F → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg} {Kc : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 →
    ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → (↥F → ℂ) → Jg → Jg → ℂ} {supp :
    ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
    ℝ)) → Pg → Finset Ig} {dJ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
    chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Jg → Jg → ℕ} {eX : ((Fin 3 → ℝ) × (LatticeLink (Fin
    3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Pg → Jg → ℕ} {DX dM : ((Fin
    3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) →
    Pg → ℝ} {dXP dPX : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T
    K k))) (Fin 3) → ℝ)) → ↥F → Pg → ℝ} {dP : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m
    * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Jg → ℕ} {Pz Qz : ((Fin 3 → ℝ) × (LatticeLink
    (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → Finset Zg} {dZ :
    ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
    ℝ)) → Zg → Pg → ℝ} {π' : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide
    L m T K k))) (Fin 3) → ℝ)) → Jg → Zg} {pos : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^
    m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Ig → Fin 2 → Zg} {dY : ((Fin 3 → ℝ) ×
    (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → Zg → Zg →
    ℝ} {A₁f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
    (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Jg → Jg → ℂ} {A₂f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
    * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Jg → Jg → ℂ} {DVf :
    ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) →
    ℝ)) → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng} {DDVf : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L
    * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ
    Ng} {dPs : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
    (Fin 3) → ℝ)) → ↥F → Zg → ℕ} {d₀f : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m *
    chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → ↥F → ℝ} {Jr₁ : ((Fin 3 → ℝ) × (LatticeLink
    (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k))) (Fin 3) → ℝ)) → ↥F → (↥F → ℂ) → Finset
    Jg} {Jr₂ : ((Fin 3 → ℝ) × (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
    (Fin 3) → ℝ)) → ↥F → ↥F → (↥F → ℂ) → Finset Jg} {hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ}
    (hF : F = ∅) (hΩ : Ωsf = ∅) (hD : (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L *
      chamberFlowSide L m T K k), accumulatedDeterminant (C := fun j ↦ Fin 3 → ZMod (L *
      chamberFlowSide L m T K j)) (A := fun j ↦ LatticeLink (Fin 3 → ZMod (L ^ j * (L * (L ^ m *
      chamberFlowSide L m T K j)))) (Fin 3) → ℂ) (fun j ↦ connectedPolymers (L * chamberFlowSide L m
      T K j)) (fun j X ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
      (X.image (torusCoarse L (chamberFlowSide L m T K j))).map (siteCast h).toEmbedding else ∅)
      (fun j c ↦ if h : chamberFlowSide L m T K j = L * chamberFlowSide L m T K (j + 1) then
      (connectionScale L (L ^ j) (L ^ m * chamberFlowSide L m T K j) ((fun l : LatticeLink (Fin 3 →
      ZMod (L * L ^ j * (L ^ m * chamberFlowSide L m T K j))) (Fin 3) ↦ c (LatticeLink.congr
      (siteCast (outputSide_eq_of_eq_mul L j (L ^ m) h)) (Equiv.refl (Fin 3)) l)), 0)).1 else 0)
      (fun j ↦ chamberDeterminantTerm ρ L (L ^ m) (chamberFlowSide L m T K j) j (mj j) (ej j) (αχ
      j)) k X (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ)))) (hq : qx = 2 / tx) (hαG : 0 ≤ αG) (hϑ₀ : 0 ≤
      ϑ₀) (hCV : 0 ≤ CV) (hκ2 : decay₀ + 2 ≤ κ) (hϑL : ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2) (h3 : 3 * ((L ^ m
      : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1) (hM : M = ((L ^
      m : ℕ) : ℝ)) (hKpol : Kpol = count₀) (hrs : rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ))
      (hdsep : dsep = M * rs / (8 * L) - 1) (hCW : CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4
      + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol) (hϖ : ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 *
      M - 6))) (hϖp : ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)))
      (B__hsmall₁ : 5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV)) (B__hsmall₂ : (4 + M ^ 3 / 2) * eV ^ εV ≤ 1)
      (B__hsmall₃ : αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 /
      2) (B_hsep : 6 * M + 8 ≤ dsep) (B_hsF : sF = (24 / γF) ^ 3) (B_hCV : CV = 10 ^ 3 * CH ^ 2 * sF
      ^ 4 * KV) (B_hhL : 1 ≤ hLc) (B_hhG : 1 ≤ h_G) (B_hγ : 0 < γF) (B_hγ1 : γF ≤ 1) (B_hKpol : 1 ≤
      KV) (B_heS : 0 < eV) (B_hϑγ : ϑ₀ ≤ γF / 8) (B_hϑM : ϑ₀ * M ≤ 1) (B_hεc0 : 0 ≤ εc) (B_hCK0 : 0
      ≤ CK) (B_hεc : εc ≤ qx) (B_hwE : eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8) (B_hCK : CK ≤ CH * sF ^ 2)
      (B_hCH : 2 ≤ CH) (B_hεc'0 : 0 ≤ εc') (B_hεc' : εc' ≤ qx) (B_hC₁ : 0 ≤ C₁) (B_hCK₁ : C₁ * sF ^
      2 ≤ CK) :
    ReferenceRootFrame ρ L m T K k κ Cd tx pβ ϖ ϖp mj ej αχ F ĉ G Ωsf D W d αG ϑ₀ dsep qx CV h_G M
      Kpol rs CW N Mg Ng Ig Jg Pg Zg bM bN Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP
      Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc'
      C₁ := by
  subst hF hΩ
  exact
    { hD := hD,
      hrep := fun x hx ↦ (Set.notMem_empty x hx).elim,
      hmixed := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hEan := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hE := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hsupp := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hleg := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hfix := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd0 := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hDX := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdiam := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hpol := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hQ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_h𝒳c := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hloc := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hsuppD := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hmeet := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hcount := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hK := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hF := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hDV := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdY0 := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdYtri := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hsumY := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hmaj := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_heX := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hXP := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdZ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hcmp := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdXP := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hpolD := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hPc := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdA₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hF' := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hG' := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hDE' := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hDDE := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdDV := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hlocDD := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hsuppDD := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_h𝒳c₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hDEb := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hDEd := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hmaj' := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hmajM := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd₀ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd₁Z := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd₁0 := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdM0 := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_htri := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hd₀sep := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hpol₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdYs := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hJr₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hJr₂ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hfib₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hfib₂ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdPs := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hdPz := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hrow₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hcol₁ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hrow₂ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hsepQ := fun x hx ↦ (Set.notMem_empty x hx).elim,
      B_hQc := fun x hx ↦ (Set.notMem_empty x hx).elim,
      hW := fun x hx ↦ (Set.notMem_empty x hx).elim,
      hq := hq,
      hsep := fun c ↦ (Finset.notMem_empty c.1 c.2).elim,
      hαG := hαG,
      hϑ₀ := hϑ₀,
      hCV := hCV,
      hκ2 := hκ2,
      hϑL := hϑL,
      h3 := h3,
      hM := hM,
      hKpol := hKpol,
      hrs := hrs,
      hdsep := hdsep,
      hN := by simp,
      hCW := hCW,
      hϖ := hϖ,
      hϖp := hϖp,
      B__hsmall₁ := B__hsmall₁,
      B__hsmall₂ := B__hsmall₂,
      B__hsmall₃ := B__hsmall₃,
      B_hsep := B_hsep,
      B_hsF := B_hsF,
      B_hCV := B_hCV,
      B_hhL := B_hhL,
      B_hhG := B_hhG,
      B_hγ := B_hγ,
      B_hγ1 := B_hγ1,
      B_hKpol := B_hKpol,
      B_heS := B_heS,
      B_hϑγ := B_hϑγ,
      B_hϑM := B_hϑM,
      B_hεc0 := B_hεc0,
      B_hCK0 := B_hCK0,
      B_hεc := B_hεc,
      B_hwE := B_hwE,
      B_hCK := B_hCK,
      B_hCH := B_hCH,
      B_hεc'0 := B_hεc'0,
      B_hεc' := B_hεc',
      B_hC₁ := B_hC₁,
      B_hCK₁ := B_hCK₁ }

/-- **`ReferenceRootFrame` is satisfiable**: its simplest member, `Ωsf = ∅` and `F = ∅`, with
constants solving its scalar premises (`L = 2`, `m = 0`, `T = 8`, `K = k = 0`, `eV = (1/8) ^ 56`,
`εV = 1/56`, empty bases), through `ReferenceRootFrame.of_eq_empty`. -/
theorem exists_referenceRootFrame
    [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
    [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
    [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
    [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))] :
    ∃ D, ReferenceRootFrame 1 2 0 8 0 0 (decay₀ + 2) 0 1 0 0 0 0 0 0 ∅ 0 0 ∅ D 0 0 0 0 15 2
      (10 ^ 3 * 2 ^ 2 * ((24 / 1) ^ 3) ^ 4 * 1) 1 1 count₀ 256
      (3 * (10 ^ 3 * 2 ^ 2 * ((24 / 1) ^ 3) ^ 4 * 1)) 0 PUnit PUnit (Fin 0) (Fin 0) (Fin 1) (Fin 1)
      (Module.Basis.empty PUnit) (Module.Basis.empty PUnit) 0 0 0 ⊥ ⊥ 0 0 0 0 ⊥ 0 0 0 0 0 0 0 ⊥ ⊥ 0
      0 0 0 0 0 0 0 0 0 ⊥ ⊥ 1 1 0 0 ((1 / 8) ^ 56) (1 / 56) 1 0 2 ((24 / 1) ^ 3) 0 0 0 := by
  have hpow : ∀ z : ℝ, ((1 / 8 : ℝ) ^ 56) ^ z = (1 / 8 : ℝ) ^ ((56 : ℝ) * z) := fun z ↦ by
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have hA : (5 : ℝ) * 1 * 1 ≤ ((1 / 8 : ℝ) ^ 56) ^ (-1 / 4 + 1 / 56 : ℝ) := by
    rw [hpow, show (56 : ℝ) * (-1 / 4 + 1 / 56) = -13 by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    norm_num
  have hB : ((1 / 8 : ℝ) ^ 56) ^ (1 / 56 : ℝ) = 1 / 8 := by
    rw [hpow]
    norm_num
  have hC : ((1 / 8 : ℝ) ^ 56) ^ (1 / 4 - 7 * (1 / 56) : ℝ) = (1 / 8) ^ 7 := by
    rw [hpow]
    norm_num
  exact ⟨_, ReferenceRootFrame.of_eq_empty (hF := rfl) (hΩ := rfl)
    (hD := fun _ ↦ rfl)
    (hq := by norm_num)
    (hαG := le_rfl)
    (hϑ₀ := le_rfl)
    (hCV := by positivity)
    (hκ2 := le_rfl)
    (hϑL := by norm_num)
    (h3 := by norm_num [chamberFlowSide])
    (hM := by norm_num)
    (hKpol := rfl)
    (hrs := by norm_num [chamberFlowSide])
    (hdsep := by norm_num)
    (hCW := by ring)
    (hϖ := by ring)
    (hϖp := by ring)
    (B__hsmall₁ := hA)
    (B__hsmall₂ := by rw [hB]; norm_num)
    (B__hsmall₃ := by norm_num)
    (B_hsep := by norm_num)
    (B_hsF := rfl)
    (B_hCV := rfl)
    (B_hhL := le_rfl)
    (B_hhG := le_rfl)
    (B_hγ := one_pos)
    (B_hγ1 := le_rfl)
    (B_hKpol := le_rfl)
    (B_heS := by positivity)
    (B_hϑγ := by norm_num)
    (B_hϑM := by norm_num)
    (B_hεc0 := le_rfl)
    (B_hCK0 := le_rfl)
    (B_hεc := by norm_num)
    (B_hwE := by rw [hC]; norm_num)
    (B_hCK := by positivity)
    (B_hCH := le_rfl)
    (B_hεc'0 := le_rfl)
    (B_hεc' := by norm_num)
    (B_hC₁ := le_rfl)
    (B_hCK₁ := by norm_num)⟩

end AbelianGauge

/-- info: 'AbelianGauge.ReferenceRootFrame.of_eq_empty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.ReferenceRootFrame.of_eq_empty

/-- info: 'AbelianGauge.exists_referenceRootFrame' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.exists_referenceRootFrame
