/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ProbeMixedLogarithmField
public import
  GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDifferentiatedNormsRows

/-!
# The mixed logarithm at every field with the differentiated tree norms discharged

QED3.tex 31a47c5, prop:interacting-mixed-logarithm (l.18969–18989) at every field `(θ, A)` of a
set, with the second and third lines of eq:interacting-differentiated-norms (l.18537–18543)
discharged at every field by the statement of prop:interacting-differentiated-norms with the
rows of the coarse kernel on the barred generators (l.18519–18549, l.18501–18504), a REDUCTION.

* `AbelianGauge.exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_rowSupport`.
-/

@[expose] public section

noncomputable section

universe u v

open Finset SimpleGraph EuclideanSpace CubicalCochain
open scoped ContDiff Topology

namespace AbelianGauge

open LatticeGauge LatticeGauge.Abelian AffineSignedPerm Extraction Polymer

/-- WEAKER THAN THE PRINT, said first: as
`exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_treeLog` and as
`treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` (applied at every field
`x ∈ Ω_sf`, every pair of cells `c ≠ c'` and every mark `|t|_∞ ≤ t_x/2`; the cells set has at
least two cells); the constants of the latter that its second and third lines do not share with
the former are parameters of their own (`h_L`, `γ^F`, `κ`, `K_pol`, `C_K`, `e_*`, `ε`, `α_G`,
`C_H`, `s_F`, `ε_c`, `ε_{c'}`, `C_1`, here `hLc`, `γF`, `κV`, `KV`, `CK`, `eV`, `εV`, `αV`,
`CH`, `sF`, `εc`, `εc'`, `C₁`).
**prop:interacting-mixed-logarithm at every field of a set, with the second and third lines of
eq:interacting-differentiated-norms discharged** (QED3.tex 31a47c5 l.18969–18989, proof
l.18991–19028; prop:interacting-differentiated-norms l.18519–18549, its proof l.18551–18761),
a REDUCTION. PREMISES, named first, at every field `x ∈ Ω_sf`: the tree representation
`𝒢(·; x) = D + W_x - W_x(0)` (l.18992–18995); eq:interacting-tree-mixed (l.18803–18809) at
`P = P_c`, `P' = P_{c'}` with the Grassmann norms of the print, `N_G(∂_c V_+(t); w_{P_c})`,
`ρ_G(∂_{c'} V_+(t); w_{P_{c'}})` and `N_G(∂_c ∂_{c'} V_+(t); 1)` (l.18537–18541), here
`treeSumNorm`, `treeRootNorm` of `DVf x c t` and `DDVf x c c' t`; the bound
`|∂_c ∂_{c'} V_{0,x}(t)| ≤ |∑_X (∂_{c'} ∂_c E^a(X; t))_{00}|` of the mixed derivative of
`V_0 = ∑_X E^a_{00}(X; t)` (l.18505) by the scalar part of the derivatives of the activities;
and the premises of `treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport` (the frame of
prop:interacting-differentiated-norms with the rows of the coarse kernel at the barred
generators, l.17303, l.18501–18504) for the data of each field, with the print's dependence: the
field map `Hf x`, the activities `E x`, the coarse kernel `Kc x`, the polymers and the geometry
at the field; the probe data of `P_c` at `(x, c)`; the derivatives as functions of the full
mark, `∂_c` of `H`, `E`, `K`, `V_+` at the mark `s` being `gF x c s`, `DEf x c X s`, `A₁f x c s`,
`DVf x c s`, and `∂_{c'} ∂_c` at `t` being `GF x c c' t`, `DDEf x c c' X t`, `A₂f x c c' t`,
`DDVf x c c' t`. DISCHARGED: the second and third lines of eq:interacting-differentiated-norms
(l.18537–18543) at every field, pair and mark, and the nonnegativity of the two norms of line two.
BINDER ORDER: as `exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_treeLog` up
to the copies `ĉ`; the type of fields, `Ω_sf`, `𝒢`, `D`, `W`, `V₀`, the cell distances and the
numbers; the Grassmann types, bases and the data of the fields; then the premises and
hypotheses. `a` and `ē₀` are chosen before every field datum. Conclusion:
eq:interacting-mixed-logarithm (l.18974–18978) at every field of `Ω_sf`,
`sup_{|t|_∞ ≤ t_x/2} |𝒢_S(t; x)| ≤ ϖ_sep ≤ ϖ_sep^+` for `|S| ≥ 2`. -/
theorem exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_rowSupport {ρ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ κ : ℝ, κ ≤ L * (κ - decay₀ - 1) →
      Polymer.sizeConst * Polymer.count₀ * L ^ 3 *
        Real.exp (-(L * (κ - Polymer.decay₀ - 1) - κ)) ≤ 1 / 2 →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ CF CPph γw : ℝ, 0 ≤ γw → 32 * a * Real.exp (27 * (κ + 2)) ≤ CF →
      ∀ m T K k : ℕ, L ∣ L ^ m → Odd (L ^ m / L) → 4 * L < L ^ m →
      fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a (κ + 2) ≤ ((L ^ m : ℕ) : ℝ) →
      (∀ j, j < k → j + 1 ≤ K ∧ m + 2 ≤ T + (K - (j + 1))) →
      ∀ (mj ej : ℕ → ℝ) (αχ : ℕ → Set.powersetCard (Fin 3) 1 → ℝ),
      (∀ j < k, 0 ≤ mj j ∧ mj j ≤ 1 / (L ^ j : ℕ) ∧ 0 < ej j ∧ ej j ≤ ē₀ ∧
        ∀ I, Complex.exp (Complex.I * ej j * αχ j I) ^ 2 = 1) →
      ∀ Cd : ℝ, Cd = determinantCalibConst CF CPph γw ((L ^ m : ℕ) : ℝ) →
      ∀ (β : Fin 3 → Fin 3 → ProbeSpace → ℝ) (z : ProbeSpace) (η r B : ℝ), 0 < η → η ≤ 1 →
      0 ≤ r → 0 < B → (∀ μ ν, ContDiff ℝ ∞ (β μ ν)) → (∀ μ ν y, β μ ν y ≠ 0 → ‖y - z‖ ≤ r) →
      (∀ i μ ν y, |partialDeriv i (β μ ν) y| ≤ B) →
      (∀ i i' μ ν y, |partialDeriv i (partialDeriv i' (β μ ν)) y| ≤ B) →
      ∀ (p : ℕ) (v : ProbeSpace),
      L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)) = L * p →
      (∀ y : ProbeSpace, ‖y - (z + v)‖ ≤ r + 2 →
        ∀ μ, (p : ℝ) * (η / 2) / 8 ≤ y μ ∧ y μ ≤ 7 * ((p : ℝ) * (η / 2)) / 8) →
      ∀ F : Finset (Fin 3 → ℕ), (∀ c ∈ F, ∀ μ, c μ < 2 * L) →
      ∀ τ h e es : ℝ, 0 ≤ τ → 0 < e → 0 < es → es ≤ 1 → es ≤ e * √h →
      η * ((L ^ k : ℕ) : ℝ) ≤ h →
      τ * (√h * (2 * √h * (1 + h + 3 * h ^ 2) * B)) < es ^ (3 * ε) →
      (∀ j < k, ej j * (L : ℝ) ^ (((k - j : ℕ) : ℝ) / 2) = es) →
      ∀ ĉ : (Fin 3 → ℕ) →
        LatticeLink (Fin 3 → ZMod (L ^ k * (L * (L ^ m * chamberFlowSide L m T K k)))) (Fin 3) →
          ℝ,
      (∀ c l, ĉ c l = e⁻¹ * (√((L ^ k : ℕ) : ℝ))⁻¹ *
        periodizedSource (fun _ ↦ L ^ k * (L * (L ^ m * chamberFlowSide L m T K k))) η
          (referenceCellForm p η v β c) (LatticeLink.equivCubicalCell l)) →
      ∀ (Ω : Type u) (Ωsf : Set Ω) (G : (↥F → ℂ) → Ω → ℂ) (D : (↥F → ℂ) → ℂ)
        (W V₀ : Ω → (↥F → ℂ) → ℂ) (d : ↥F → ↥F → ℝ)
        (αG ϑ₀ dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp : ℝ) (N : ℕ),
      ∀ (Mg Ng : Type v) [AddCommGroup Mg] [Module ℂ Mg] [AddCommGroup Ng] [Module ℂ Ng] (Ig Jg Pg
        Zg : Type v) [Fintype Ig] [LinearOrder Ig] [Fintype Jg] [LinearOrder Jg] [Fintype Zg]
        [DecidableEq Zg]
        (bM : Module.Basis Ig ℂ Mg) (bN : Module.Basis Jg ℂ Ng) (Hf : Ω → (↥F → ℂ) → Mg →ₗ[ℂ] Ng)
        (gF : Ω → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (GF : Ω → ↥F → ↥F → (↥F → ℂ) → Mg →ₗ[ℂ] Ng) (𝒳 : Ω →
        Finset Pg) (𝒳P : Ω → ↥F → Finset Pg) (E : Ω → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DEf : Ω
        → ↥F → Pg → (↥F → ℂ) → ExteriorAlgebra ℂ Mg) (DDEf : Ω → ↥F → ↥F → Pg → (↥F → ℂ) →
        ExteriorAlgebra ℂ Mg) (Kc : Ω → (↥F → ℂ) → Jg → Jg → ℂ) (supp : Ω → Pg → Finset Ig) (dJ : Ω
        → Jg → Jg → ℕ) (eX : Ω → Pg → Jg → ℕ) (DX dM : Ω → Pg → ℝ) (dXP dPX : Ω → ↥F → Pg → ℝ) (dP :
        Ω → ↥F → Jg → ℕ) (Pz Qz : Ω → ↥F → Finset Zg) (dZ : Ω → Zg → Pg → ℝ) (π' : Ω → Jg → Zg) (pos
        : Ω → Ig → Fin 2 → Zg) (dY : Ω → Zg → Zg → ℝ) (A₁f : Ω → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (A₂f :
        Ω → ↥F → ↥F → (↥F → ℂ) → Jg → Jg → ℂ) (DVf : Ω → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (DDVf
        : Ω → ↥F → ↥F → (↥F → ℂ) → ExteriorAlgebra ℂ Ng) (dPs : Ω → ↥F → Zg → ℕ) (d₀f : Ω → ↥F → ↥F
        → ℝ) (Jr₁ : Ω → ↥F → (↥F → ℂ) → Finset Jg) (Jr₂ : Ω → ↥F → ↥F → (↥F → ℂ) → Finset Jg) (hLc
        γF κV CK eV εV KV αV CH sF εc εc' C₁ : ℝ),
      (∀ t : ↥F → ℂ, D t = ∑ X ∈ connectedPolymers (L * chamberFlowSide L m T K k),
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
          k X (fun l ↦ ∑ c : ↥F, t c * (ĉ c l : ℂ))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → G t x = D t + W x t - W x 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ 2 (W
        x - V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ 2 * ExteriorAlgebra.treeSumNorm bN h_G (fun
        _ ↦ 1) (DDVf x c c' t) + 2 * αG * ExteriorAlgebra.treeSumNorm bN h_G
        (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) * ExteriorAlgebra.treeRootNorm bN
        h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c')) (DVf x c' t) * Real.exp (-ϑ₀ * d c c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ‖iteratedFDeriv ℂ 2
        (V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤ ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf
        x c c' X t)‖) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ S, DifferentiableOn ℂ (fun u ↦ bM.ExteriorAlgebra.repr (E x X u) S)
        (Set.univ.pi fun _ ↦ Metric.closedBall 0 tx)) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ u ∈ Set.univ.pi (fun _ : ↥F ↦ Metric.closedBall (0 : ℂ) tx),
        ExteriorAlgebra.weightedCoeffNorm bM (fun _ ↦ 5 * hLc * h_G) (E x X u) ≤ eV ^ (1 / 4 - 7 *
        εV) * Real.exp (-(κV * dM x X))) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ s, bM.ExteriorAlgebra.repr (E x
        X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∑ j, ‖bN.repr (Hf
        x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ hLc) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ j, ‖bN.repr (Hf
        x t (bM i)) j‖ * Real.exp (ϑ₀ * eX x X j) ≤ Real.exp (-(γF / 4 * eX x X j)) * hLc) →
      (∀ x ∈ Ωsf, ∀ j, dJ x j j = 0) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i j, (dJ x i j : ℝ) ≤ eX x X i + DX x X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ DX x X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ϑ₀ * DX x X ≤ dM x X + 3) →
      (∀ x ∈ Ωsf, ∀ j, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * eX x X j)) * Real.exp (-((κV - 1) * dM x X))
        ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ExteriorAlgebra.treeRootNorm bN h_G
        (ExteriorAlgebra.diamWeight ϑ₀ (dJ x)) (∑ j, ∑ j', Kc x t j j' • (ExteriorAlgebra.ι ℂ (bN j)
        * ExteriorAlgebra.ι ℂ (bN j'))) ≤ 4 * h_G ^ 2 * CK * eV ^ (2 * εV)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, 𝒳P x c ⊆ 𝒳 x) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c → DEf x c X
        t = 0) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s,
        bM.ExteriorAlgebra.repr (DEf x c X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, ∀ j, (dP x c j : ℝ) ≤ DX x X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∑ X ∈ 𝒳P x c, Real.exp (-((κV - 1) * dM x X)) ≤ KV * pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ j
        j', HasDerivAt (fun z ↦ Kc x (Function.update (Function.update t c' w) c z) j j') (A₁f x c
        (Function.update t c' w) j j') (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ i
        j, HasDerivAt (fun z ↦ bN.repr (Hf x (Function.update (Function.update t c' w) c z) (bM i))
        j) (bN.repr (gF x c (Function.update t c' w) (bM i)) j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ᶠ w in 𝓝 (t c'), ∀ S,
        HasDerivAt (fun z ↦ bN.ExteriorAlgebra.repr (-(∑ j, ∑ j', Kc x (Function.update
        (Function.update t c' w) c z) j j' • (ExteriorAlgebra.ι ℂ (bN j) * ExteriorAlgebra.ι ℂ (bN
        j'))) + ∑ X ∈ 𝒳 x, ExteriorAlgebra.map (Hf x (Function.update (Function.update t c' w) c z))
        (E x X (Function.update (Function.update t c' w) c z)) - algebraMap ℂ (ExteriorAlgebra ℂ Ng)
        (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (E x X (Function.update (Function.update t c' w) c
        z)))) S) (bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ ξ y, 0 ≤ dY x ξ y) →
      (∀ x ∈ Ωsf, ∀ ξ y z, dY x ξ z ≤ dY x ξ y + dY x y z) →
      (∀ x ∈ Ωsf, ∀ ξ, ∑ y, Real.exp (-(γF / 2 * dY x ξ y)) ≤ sF) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑
        j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc * ∑ k, ∑ z ∈
        Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k j, (eX x X j : ℝ) ≤ dY x (pos x i k) (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dXP x c X ≤ dY x (pos x i
        k) z + (M + 1)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dZ x z X ≤ dY x (pos x i
        k) z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ j, (dP x c j : ℝ) ≤ DX x X + dXP x c X + eX x X j) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dXP x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 2 * dZ x z X)) * Real.exp
        (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Pz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', HasDerivAt
        (fun w ↦ A₁f x c (Function.update t c' w) j j') (A₂f x c c' t j j') (t c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun w ↦ bN.repr
        (Hf x (Function.update t c w) (bM i)) j) (bN.repr (gF x c t (bM i)) j) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ i j, HasDerivAt (fun
        w ↦ bN.repr (gF x c (Function.update t c' w) (bM i)) j) (bN.repr (GF x c c' t (bM i)) j) (t
        c')) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w
        ↦ bM.ExteriorAlgebra.repr (E x X (Function.update t c w)) S) (bM.ExteriorAlgebra.repr (DEf x
        c X t) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        HasDerivAt (fun w ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' w)) S)
        (bM.ExteriorAlgebra.repr (DDEf x c c' X t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ S, HasDerivAt (fun w
        ↦ bN.ExteriorAlgebra.repr (DVf x c (Function.update t c' w)) S) (bN.ExteriorAlgebra.repr
        (DDVf x c c' t) S) (t c')) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, X ∉ 𝒳P x c
        ∨ X ∉ 𝒳P x c' → DDEf x c c' X t = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳P x c, ∀ s,
        bM.ExteriorAlgebra.repr (DDEf x c c' X t) s ≠ 0 → s ⊆ supp x X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳P x c, dPX x c X = 0) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ z ∈
        Metric.closedBall (t c') (tx / 2), ∀ X ∈ 𝒳 x, ∀ S, HasDerivAt (fun w ↦
        bM.ExteriorAlgebra.repr (E x X (Function.update (Function.update t c' z) c w)) S)
        (bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S) (t c)) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ S,
        DifferentiableOn ℂ (fun z ↦ bM.ExteriorAlgebra.repr (DEf x c X (Function.update t c' z)) S)
        (Metric.closedBall (t c') (tx / 2))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ y', ∑
        j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (gF x c t (bM i)) j‖ ≤ CH * εc' * ∑ k, ∑ z ∈
        Pz x c, Real.exp (-(γF * dY x (pos x i k) z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ X ∈ 𝒳 x, ∀ i ∈ supp
        x X, ∀ y', ∑ j ∈ univ.filter (fun j ↦ π' x j = y'), ‖bN.repr (GF x c c' t (bM i)) j‖ ≤ CH ^
        2 * εc * εc' * ∑ k, ∑ z ∈ Pz x c, ∑ z' ∈ Pz x c', (Real.exp (-(γF * dY x (pos x i k) z)) *
        Real.exp (-(γF * dY x z z')) * Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (pos x
        i k) z')) * Real.exp (-(γF * dY x z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∀ i ∈ supp x X, ∀ k, ∀ z ∈ Pz x c, dPX x c X ≤ dY x (pos x i
        k) z) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Pz x c, ∀ z' ∈ Pz x c', d₀f x c c' ≤ dY x z z' ∧ d₀f x
        c c' ≤ dY x z' z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, ∃ z ∈ Pz x c, dZ x z X ≤ dPX x c X) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ X ∈ 𝒳 x, 0 ≤ dPX x c X) →
      (∀ x ∈ Ωsf, ∀ X ∈ 𝒳 x, 0 ≤ dM x X) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ X ∈ 𝒳 x, d₀f x c c' ≤ dPX x c X + dPX x c' X + M * dM x X
        + 2 * M + 2) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → dsep - 2 * M - 2 ≤ d₀f x c c') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ z ∈ Pz x c, ∑ X ∈ 𝒳 x, Real.exp (-(γF / 4 * dZ x z X)) * Real.exp
        (-((κV - 1) * dM x X)) ≤ 32 * KV) →
      (∀ x ∈ Ωsf, ∀ ξ y, dY x ξ y = dY x y ξ) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₁f x c t j j' ≠ 0 → j ∈
        Jr₁ x c t) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j j', A₂f x c c' t j
        j' ≠ 0 → j ∈ Jr₂ x c c' t) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y, (((Jr₁ x c t).filter fun j ↦
        π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ y, (((Jr₂ x c c'
        t).filter fun j ↦ π' x j = y).card : ℝ) ≤ 4) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ j, dP x c j = dPs x c (π' x j)) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ y, ∀ z ∈ Qz x c, (dPs x c y : ℝ) ≤ dY x y z) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈ univ.filter (fun j'
        ↦ π' x j' = y'), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp (-(γF * dY x (π' x j)
        z)) * Real.exp (-(γF * dY x z y'))) →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j' y, ∑ j ∈ univ.filter (fun j ↦
        π' x j = y), ‖A₁f x c t j j'‖ ≤ C₁ * εc * ∑ z ∈ Qz x c, Real.exp (-(γF * dY x y z)) *
        Real.exp (-(γF * dY x z (π' x j')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) → ∀ j y', ∑ j' ∈
        univ.filter (fun j' ↦ π' x j' = y'), ‖A₂f x c c' t j j'‖ ≤ CH ^ 2 * εc * εc' * ∑ z ∈ Qz x c,
        ∑ z' ∈ Qz x c', (Real.exp (-(γF * dY x (π' x j) z)) * Real.exp (-(γF * dY x z z')) *
        Real.exp (-(γF * dY x z' y')) + Real.exp (-(γF * dY x (π' x j) z')) * Real.exp (-(γF * dY x
        z' z)) * Real.exp (-(γF * dY x z y')))) →
      (∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ z ∈ Qz x c, ∀ z' ∈ Qz x c', dsep ≤ dY x z z') →
      (∀ x ∈ Ωsf, ∀ c : ↥F, ((Qz x c).card : ℝ) ≤ pβ) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (W x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      (∀ x ∈ Ωsf, AnalyticOnNhd ℂ (V₀ x) (Set.univ.pi fun _ : ↥F ↦ Metric.ball (0 : ℂ) tx)) →
      0 < tx → tx / 2 ≤ τ → qx = 2 / tx → (∀ c c', c ≠ c' → dsep ≤ d c c') →
      0 ≤ αG → 0 ≤ ϑ₀ → 0 ≤ CV →
      decay₀ + 2 ≤ κ → ϑ₀ * ((L ^ m : ℕ) : ℝ) ≤ 2 →
      3 * ((L ^ m : ℕ) : ℝ) ≤ ((L * (L ^ m * chamberFlowSide L m T K k) : ℕ) : ℝ) / (8 * L) - 1 →
      M = ((L ^ m : ℕ) : ℝ) → Kpol = count₀ → rs = ((L * chamberFlowSide L m T K k : ℕ) : ℝ) →
      dsep = M * rs / (8 * L) - 1 → ((2 * r + 4) / (η * (L : ℝ) ^ k) + 2 * M + 4) ^ 3 ≤ pβ →
      Fintype.card ↥F ≤ N →
      CW = 3 * CV * h_G ^ 2 + 2 * αG * CV ^ 2 * h_G ^ 4 + 4 * Real.exp 6 * Cd * M ^ 3 * Kpol →
      ϖ = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) →
      ϖp = 2 ^ N * CW * pβ * Real.exp (-ϑ₀ * (M * rs / (8 * L) - 4 * M - 7)) →
      2 ≤ Fintype.card ↥F →
      5 * hLc * h_G ≤ eV ^ (-1 / 4 + εV) →
      (4 + M ^ 3 / 2) * eV ^ εV ≤ 1 →
      αV * (4 * h_G ^ 2 * CK * eV ^ (2 * εV) + 650 * KV * eV ^ (1 / 4 - 7 * εV)) ≤ 1 / 2 →
      6 * M + 8 ≤ dsep →
      sF = (24 / γF) ^ 3 →
      CV = 10 ^ 3 * CH ^ 2 * sF ^ 4 * KV →
      1 ≤ hLc →
      1 ≤ h_G →
      0 < γF →
      γF ≤ 1 →
      1 ≤ KV →
      0 < eV →
      ϑ₀ ≤ γF / 8 →
      ϑ₀ * M ≤ 1 →
      0 ≤ εc →
      0 ≤ CK →
      εc ≤ qx →
      eV ^ (1 / 4 - 7 * εV) ≤ 1 / 8 →
      CK ≤ CH * sF ^ 2 →
      2 ≤ CH →
      0 ≤ εc' →
      εc' ≤ qx →
      0 ≤ C₁ →
      C₁ * sF ^ 2 ≤ CK →
      (∀ x ∈ Ωsf, ∀ S : Finset ↥F, 2 ≤ S.card → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
        ‖Function.variableSetComponent (fun t ↦ G t x) S t‖ ≤ ϖ) ∧ ϖ ≤ ϖp := by
  obtain ⟨a, ha, H⟩ := exists_fermionThreshold_forall_mem_norm_variableSetComponent_le_of_treeLog
    hρ hρ1 L hL hL5 hε hε1 hαh0 hαh1
  refine ⟨a, ha, fun κ hκL hrate ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκL hrate
  refine ⟨ē₀, hē₀, ?_⟩
  intro CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1 hr
    hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ Ω Ωsf G D W
    V₀ d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp N Mg Ng _ _ _ _ Ig Jg Pg Zg _ _ _ _ _ _ bM bN
    Hf gF GF 𝒳 𝒳P E DEf DDEf Kc supp dJ eX DX dM dXP dPX dP Pz Qz dZ π' pos dY A₁f A₂f DVf DDVf dPs
    d₀f Jr₁ Jr₂ hLc γF κV CK eV εV KV αV CH sF εc εc' C₁ hD hrep hmixed hV₀DD B_hEan B_hE B_hsupp
    B_hleg B_hfix B_hd0 B_hd B_hDX B_hdiam B_hpol B_hQ B_h𝒳c B_hloc B_hsuppD B_hmeet B_hcount B_hK
    B_hF B_hDV B_hdY0 B_hdYtri B_hsumY B_hmaj B_heX B_hXP B_hdZ B_hcmp B_hdXP B_hpolD B_hPc B_hdA₁
    B_hF' B_hG' B_hDE' B_hDDE B_hdDV B_hlocDD B_hsuppDD B_h𝒳c₁ B_hDEb B_hDEd B_hmaj' B_hmajM B_hd₁
    B_hd₀ B_hd₁Z B_hd₁0 B_hdM0 B_htri B_hd₀sep B_hpol₁ B_hdYs B_hJr₁ B_hJr₂ B_hfib₁ B_hfib₂ B_hdPs
    B_hdPz B_hrow₁ B_hcol₁ B_hrow₂ B_hsepQ B_hQc hW hV₀ htx htxτ hq hsep hαG hϑ₀ hCV hκ2 hϑL h3 hM
    hKpol hrs hdsep hpβ hN hCW hϖ hϖp hcard B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF B_hCV
    B_hhL B_hhG B_hγ B_hγ1 B_hKpol B_heS B_hϑγ B_hϑM B_hεc0 B_hCK0 B_hεc B_hwE B_hCK B_hCH B_hεc'0
    B_hεc' B_hC₁ B_hCK₁
  have hG0 : 0 ≤ h_G := zero_le_one.trans B_hhG
  have hM0 : 0 ≤ M := by
    rw [hM]
    positivity
  have hpβ0 : 0 ≤ pβ := by
    have h0 : 0 ≤ (2 * r + 4) / (η * (L : ℝ) ^ k) :=
      div_nonneg (by linarith) (mul_nonneg hη.le (by positivity))
    exact (pow_nonneg (by linarith) 3).trans hpβ
  have hrows : ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ExteriorAlgebra.treeSumNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) ≤
          qx * CV * h_G ^ 2 * pβ ∧
        ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
          (DVf x c t) ≤ qx * CV * h_G ^ 2 ∧
        ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦ 1) (DDVf x c c' t) +
            ‖∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf x c c' X t)‖ ≤
          qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-(ϑ₀ * (dsep - 4 * M - 6))) := by
    intro x hx c c' hcc t ht
    have H₀ := treeNorms_polymerInteraction_le_of_coarseChains_of_rowSupport (hL := hLc) (hG := h_G)
      (ϑ := ϑ₀) (γ := γF) (κ := κV) (Kpol := KV) (CK := CK) (eS := eV) (ε := εV) (M₀ := M) (αG :=
      αV) (CH := CH) (sF := sF) (CV := CV) (qx := qx) (εc := εc) (εc' := εc') (C₁ := C₁) (pβ := pβ)
      (dsep := dsep) (tx := tx) (t := t) bM bN (Hf x) (fun w ↦ gF x c (Function.update t c' w)) (gF
      x c' t) (GF x c c' t) (𝒳 x) (𝒳P x c) (𝒳P x c') (E x) (fun X z ↦ DEf x c X (Function.update t
      c' z)) (fun X ↦ DEf x c' X t) (fun X ↦ DDEf x c c' X t) (Kc x) (supp x) (dJ x) (eX x) (DX x)
      (dM x) (dXP x c) (dP x c) (Pz x c) (Pz x c') (dZ x) (π' x) (pos x) (dY x) (fun w ↦ A₁f x c
      (Function.update t c' w)) (A₂f x c c' t) (fun w ↦ DVf x c (Function.update t c' w)) (DDVf x c
      c' t) (∑ X ∈ 𝒳 x, ExteriorAlgebra.algebraMapInv (DDEf x c c' X t)) (Qz x c) (Qz x c') (dPs x
      c) (dPX x c) (dPX x c') (d₀f x c c') c c' hcc B__hsmall₁ B__hsmall₂ B__hsmall₃ B_hsep B_hsF
      B_hCV B_hhL B_hhG hϑ₀ B_hγ B_hγ1 B_hKpol B_heS hM0 B_hϑγ B_hϑM htx hq B_hεc0 hpβ0 B_hCK0
      (B_hEan x hx) (B_hE x hx) (ht c) (fun b ↦ (ht b).trans (by linarith)) (B_hsupp x hx t ht)
      (B_hleg x hx t ht) (B_hfix x hx t ht) (B_hd0 x hx) (B_hd x hx) (B_hDX x hx) (B_hdiam x hx)
      (B_hpol x hx) (B_hQ x hx t ht) (B_h𝒳c x hx c) (by simpa only [Function.update_eq_self] using
      (B_hloc x hx c t ht)) (by simpa only [Function.update_eq_self] using (B_hsuppD x hx c t ht))
      (B_hmeet x hx c) (B_hcount x hx c) (B_hK x hx c c' hcc t ht) (B_hF x hx c c' hcc t ht) (B_hDV
      x hx c c' hcc t ht) (B_hdY0 x hx) (B_hdYtri x hx) (B_hsumY x hx) (by simpa only
      [Function.update_eq_self] using (B_hmaj x hx c t ht)) (B_heX x hx) (B_hXP x hx c) (B_hdZ x hx
      c) (B_hcmp x hx c) (B_hdXP x hx c) (B_hpolD x hx c) (B_hPc x hx c) B_hεc B_hwE B_hCK B_hCH
      (B_hdA₁ x hx c c' hcc t ht) (B_hF' x hx c' t ht) (B_hG' x hx c c' hcc t ht) (B_hDE' x hx c' t
      ht) (B_hDDE x hx c c' hcc t ht) (B_hdDV x hx c c' hcc t ht) (ht c') B_hεc'0 B_hεc' (B_hloc x
      hx c' t ht) (B_hsuppD x hx c' t ht) (B_hlocDD x hx c c' hcc t ht) (B_hsuppDD x hx c c' hcc t
      ht) (B_h𝒳c₁ x hx c) (B_h𝒳c₁ x hx c') (B_hDEb x hx c c' hcc t ht) (B_hDEd x hx c c' hcc t ht)
      (B_hmaj' x hx c' t ht) (B_hmajM x hx c c' hcc t ht) (B_hd₁ x hx c) (B_hd₁ x hx c') (B_hd₀ x hx
      c c' hcc) (B_hd₁Z x hx c) (B_hd₁Z x hx c') (B_hd₁0 x hx c) (B_hd₁0 x hx c') (B_hdM0 x hx)
      (B_htri x hx c c' hcc) (B_hd₀sep x hx c c' hcc) (B_hpol₁ x hx c) (B_hpol₁ x hx c') (B_hPc x hx
      c') rfl (B_hdYs x hx) (Jr₁ x c t) (Jr₂ x c c' t) (by simpa only [Function.update_eq_self]
      using (B_hJr₁ x hx c t ht)) (B_hJr₂ x hx c c' hcc t ht) (B_hfib₁ x hx c t ht) (B_hfib₂ x hx c
      c' hcc t ht) (B_hdPs x hx c) (B_hdPz x hx c) B_hC₁ (by simpa only [Function.update_eq_self]
      using (B_hrow₁ x hx c t ht)) (by simpa only [Function.update_eq_self] using (B_hcol₁ x hx c t
      ht)) B_hCK₁ (B_hrow₂ x hx c c' hcc t ht) (B_hsepQ x hx c c' hcc) (B_hQc x hx c)
    simpa only [Function.update_eq_self] using H₀.2
  have hN₁ : ∀ x ∈ Ωsf, ∀ (c : ↥F) (t : ↥F → ℂ), (∀ b, ‖t b‖ ≤ tx / 2) →
      ExteriorAlgebra.treeSumNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) ≤
          qx * CV * h_G ^ 2 * pβ ∧
        ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
          (DVf x c t) ≤ qx * CV * h_G ^ 2 := by
    intro x hx c t ht
    obtain ⟨c', hc'⟩ := Fintype.exists_ne_of_one_lt_card (by omega) c
    exact ⟨(hrows x hx c c' (Ne.symm hc') t ht).1, (hrows x hx c c' (Ne.symm hc') t ht).2.1⟩
  have hN₂ : ∀ x ∈ Ωsf, ∀ c c' : ↥F, c ≠ c' → ∀ t : ↥F → ℂ, (∀ b, ‖t b‖ ≤ tx / 2) →
      ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦ 1) (DDVf x c c' t) +
          ‖iteratedFDeriv ℂ 2 (V₀ x) t ![Pi.single c 1, Pi.single c' 1]‖ ≤
        qx ^ 2 * CV * h_G ^ 2 * pβ * Real.exp (-ϑ₀ * (dsep - 4 * M - 6)) := by
    intro x hx c c' hcc t ht
    have h3' := (hrows x hx c c' hcc t ht).2.2
    rw [neg_mul]
    linarith [hV₀DD x hx c c' hcc t ht]
  have hρ0 : ∀ x ∈ Ωsf, ∀ (c : ↥F) (t : ↥F → ℂ), 0 ≤ ExteriorAlgebra.treeRootNorm bN h_G
      (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c)) (DVf x c t) := by
    intro x _ c t
    unfold ExteriorAlgebra.treeRootNorm
    exact Finset.sum_nonneg fun p _ ↦ mul_nonneg (pow_nonneg hG0 p) (Real.iSup_nonneg fun i ↦
      Finset.sum_nonneg fun s _ ↦ mul_nonneg (norm_nonneg _)
        (zero_le_one.trans (ExteriorAlgebra.one_le_setDistWeight hϑ₀ _ s)))
  exact H CF CPph γw hγw hCF m T K k hLM hoddM h4 hthr hlev mj ej αχ hdata Cd hCd β z η r B hη hη1
    hr hB hβ hβz hB₁ hB₂ p v hp hadm F hF τ h e es hτ he hes0 hes1 hesh hah hpoly hej ĉ hĉ Ω Ωsf G D
    W V₀ (fun x c t ↦ ExteriorAlgebra.treeSumNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀ (dP x c))
    (DVf x c t)) (fun x c t ↦ ExteriorAlgebra.treeRootNorm bN h_G (ExteriorAlgebra.setDistWeight ϑ₀
    (dP x c)) (DVf x c t)) (fun x c c' t ↦ ExteriorAlgebra.treeSumNorm bN h_G (fun _ ↦ 1) (DDVf x c
    c' t)) d αG ϑ₀ dsep qx CV h_G pβ M Kpol rs tx CW ϖ ϖp N hD hrep hmixed hN₁ hN₂ hW hV₀ htx htxτ
    hq hsep (fun x _ c t ↦ ExteriorAlgebra.treeSumNorm_nonneg bN hG0 (fun s ↦ zero_le_one.trans
    (ExteriorAlgebra.one_le_setDistWeight hϑ₀ _ s)) _) hρ0 hαG hϑ₀ hCV hκ2 hϑL h3 hM hKpol hrs hdsep
    hpβ hN hCW hϖ hϖp

end AbelianGauge
