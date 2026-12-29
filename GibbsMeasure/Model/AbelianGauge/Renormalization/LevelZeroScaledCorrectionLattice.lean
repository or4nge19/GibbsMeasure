/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationLogarithmLattice

/-!
# The lattice clause of the level-zero scaled correction `E_0^*`

QED3.tex 31a47c5 at `k = 0`. The lattice requirement of `K_1^{x,ℂ}` (eq:rg-activity-symmetries,
l.8624–8651: for `g̃ = (S, a)` with the coordinate sign action `r(S)`,
`a_g̃ 𝓔(g̃X; g̃𝒜, g̃𝒞) = 𝓔(X; 𝒜, 𝒞)`, `a_g̃ψ = Sψ(g̃⁻¹·)`, `a_g̃ψ̄ = (S⁻¹)ᵀψ̄(g̃⁻¹·)`), asked of
`E_0^*` by prop:rgnl-scaled-correction (l.12525–12528; proof l.12580: "The map
`(S, a) ↦ (S, a/L)` identifies the lattice actions"), from eq:rgnl-lattice-symmetry for `E_0^#`
(l.12258–12259, `isLatticeCovariant_levelZeroFluctuationLogarithm_add_seam`).

* `isLatticeCovariant_levelZeroScaledCorrection`: `E_0^*(g Y; g ζ) = a_g E_0^*(Y; ζ)` on every
  domain, for `g = blockSymm (L L^0 M) r a` on the level-one sites (`blockSymm 1 r a` on the coarse
  polymers), `a_g = chamberLatticeSubst g ε_g ![S', Sᵀ]`, any spin intertwiner `S S' = 1` of the
  hopping blocks, at the step data, the antiperiodic character and the source's reflection
  eigenbasis (`reblockFamily_equiv`: the reblocking and the scaling commute with the actions).
* `isLatticeCovariant_levelZeroScaledCorrection_spinGroup`: **the lattice clause of
  `E_0^* ∈ K_1^{x,ℂ}`** in the form of the premise `hlat` of
  `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` (every `S` of RN1's spin group with sign
  action `r`, `r.right = 1`, every translation `a`) on every domain, at the source's polymer
  families (all wall-connected polymers).
* `isLatticeCovariant_extendFamily_restrictFamily_levelZeroScaledCorrection`: the same for the
  extension by zero of the restriction to any level-`1` connection domain (the lattice conjunct of
  `chamberActivitySpace`).
* `isLatticeCovariant_levelZeroScaledCorrection_of_eq_pow`: at the printed data `M = L^j`,
  `j ≥ 2`, odd `L ≥ 5`, odd `K' ≥ 4`.
* `exists_levelZeroScaledCorrection_latticeData`: witness of the hypothesis set with a reflection
  `x₃ ↦ -x₃`, its spin lift `γ₃γ₅`, a nonzero translation and `α_χ = π/q`.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge LatticeGauge.Abelian CubicalCell Parametrix ChamberDirac
  AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction OddCover

section Scaled

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **eq:rgnl-lattice-symmetry transported to `E_0^*`** (QED3.tex 31a47c5 l.12525–12528 and
l.12580, "The map `(S, a) ↦ (S, a/L)` identifies the lattice actions", at `k = 0`): at the step
data (`p = torusCast`, the `L`-blocks, `ℓ = L`, the phases `τ₁` of `P_L`), odd `L`, `M`, `K'`,
FBM1's window (`L ∣ L^0 M`, `L^0 M / L` odd, `3 L^0 M + L ≤ L^0 L M K'`), a coordinate sign
change `r` (`r.right = 1`), every translation `a`, the source's reflection eigenbasis `b`, a spin
intertwiner `S S' = 1` of the hopping blocks (any `Γ`), the antiperiodic character and polymer and
reblock families invariant under `blockSymm L r a`:
`E_0^*(g_K Y; g ζ) = a_g E_0^*(Y; ζ)` on every domain, `g = blockSymm (L L^0 M) r a` on the
level-one sites, `g_K = blockSymm 1 r a` on the coarse polymers,
`a_g = chamberLatticeSubst g ε_g ![S', Sᵀ]`. The fine representative of `g` is the same affine
signed permutation on the level-zero torus (`blockSymm (L (L^0 M)) r a`, moving the fine polymers
by `blockSymm L r a`), under which `E_0^#` at the seam-shifted pair is covariant
(`isLatticeCovariant_levelZeroFluctuationLogarithm_add_seam`); the reblocking classes, the scaling
of the connections and of the generators commute with the actions (`reblockFamily_equiv`,
`image_torusCoarse_finsetCongr`, `connectionScale_connectionPairAct`,
`chamberLegScaling_comp_chamberLatticeSubst`, the signs read through the torus identification
`latticeSymmetrySign_siteCast`). -/
theorem isLatticeCovariant_levelZeroScaledCorrection
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))]
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M)
    (hodd : Odd (L ^ 0 * M / L)) (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ)
    {S S' : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (h𝒴 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒴 ↔ X ∈ 𝒴)
    (hΛ : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      Λ ↔ X ∈ Λ)
    (h𝒳' : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr
      X ∈ 𝒳' ↔ X ∈ 𝒳') (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (blockSymm 1 r a)).finsetCongr
      (connectionPairAct (blockSymm (L * L ^ 0 * M) r a))
      (chamberLatticeSubst (blockSymm (L * L ^ 0 * M) r a)
        (latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a)) ![S', Sᵀ])
      dom'
      (levelZeroScaledCorrection γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ m'
        𝒳 b p₀ wl 𝒴 Λ 𝒳') := by
  have hE := isLatticeCovariant_levelZeroFluctuationLogarithm_add_seam (K := L * K')
    (by ring) rfl hL hM (hL.mul hK') hK' hdvd hodd hN3 hr a hb m q α hS hB Γ bL hχ m' h𝒳 h𝒴 hΛ
    p₀ wl
  have hg : blockSymm (L * (L ^ 0 * M)) r a = blockSymm (L * L ^ 0 * M) r a := by
    rw [Nat.mul_assoc]
  have hε : latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a) ∘
      siteCast (show L ^ 0 * (L * (M * K')) = L * L ^ 0 * (M * K') by ring) =
      latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * L ^ 0 * M) r a) :=
    funext fun x ↦ latticeSymmetrySign_siteCast _ _ x
  rw [hg, ← hε] at hE
  intro Y ζ hζ
  unfold levelZeroScaledCorrection
  exact reblockFamily_equiv 𝒳' (fun X ↦ X.image (torusCoarse L K')) _
    (connectionScale L (L ^ 0) (M * K')) _ _ (Equiv.injective _) h𝒳'
    (fun X ↦ image_torusCoarse_finsetCongr hL r a X) _ _
    (connectionScale_connectionPairAct L (L ^ 0) (M * K') _) _ _
    (chamberLegScaling_comp_chamberLatticeSubst _ _ L α _ _ _) (dom := Set.univ)
    (fun _ _ ↦ Set.mem_univ _) (fun X _ ζ hζ ↦ hE X ζ hζ) Y hζ

/-- **The lattice clause of `E_0^* ∈ K_1^{x,ℂ}`** (QED3.tex 31a47c5 l.8624–8651 at level `1`, asked
of `E_0^*` by prop:rgnl-scaled-correction l.12525–12528, proof l.12580; eq:rgnl-lattice-symmetry
l.12258–12259 at `k = 0`), in the form of the premise `hlat` of
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` at `n = L L^0`: for every `S` of RN1's
spin group with sign action `r` (`S γ_μ S⁻¹ = r_μ γ_μ`, `r.right = 1`) and every translation `a`,
`E_0^*(g_K Y; g ζ) = a_g E_0^*(Y; ζ)` on every domain, `g = blockSymm (L L^0 M) r a`,
`g_K = blockSymm 1 r a`, `a_g = chamberLatticeSubst g ε_g ![S⁻¹, Sᵀ]`, at the step data
(`p = torusCast`, the `L`-blocks, `ℓ = L`, the phases `τ₁` of `P_L`, the chamber spin matrices,
any `Γ`), the antiperiodic character `e^{iqα_χ{ν}} = -1` (l.948–949), the source's reflection
eigenbasis and the source's polymer and reblock families (all wall-connected polymers), for every
mass, `b_L`, `q`, `α`, `m'`, box half-width and leg weights. The hypotheses are data: odd `L`,
`M`, `K'` and FBM1's window, which hold at the printed data
(`isLatticeCovariant_levelZeroScaledCorrection_of_eq_pow`). The intertwiner of the hopping blocks
is `bondHopping_mul_eq_of_conj_eq`; membership of `S` in the spin group is not used (at `k = 0`
the barred spin matrix is `Sᵀ` itself). -/
theorem isLatticeCovariant_levelZeroScaledCorrection_spinGroup (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M)
    (hodd : Odd (L ^ 0 * M / L)) (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionPairAct (blockSymm (L * L ^ 0 * M) r a))
        (chamberLatticeSubst (blockSymm (L * L ^ 0 * M) r a)
          (latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom'
        (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ
          m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') := fun S _ r hr hSr a ↦
  isLatticeCovariant_levelZeroScaledCorrection hL hM hK' hdvd hodd hN3 hr a hb m q α
    (Units.mul_inv S) (bondHopping_mul_eq_of_conj_eq hr hSr (Units.mul_inv S) w ρ) Γ bL hχ m'
    (fun X ↦ by rw [h𝒳c, h𝒳c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒴c, h𝒴c]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [hΛc, hΛc]; exact connected_induce_finsetCongr_toPerm _ X)
    (fun X ↦ by rw [h𝒳'c, h𝒳'c]; exact connected_induce_finsetCongr_toPerm _ X) p₀ wl dom'

/-- **The clause `Lat` of `E_0^* ∈ K_1^{x,ℂ}` on every level-`1` connection domain** (QED3.tex
31a47c5 l.8624–8651 with l.12525–12528 and l.12580 at `k = 0`; the lattice conjunct of
`chamberActivitySpace`): under the data of `isLatticeCovariant_levelZeroScaledCorrection_spinGroup`,
the extension by zero of the restriction of `E_0^*` to any level-`1` connection domain is lattice
covariant there for every `(S, a)` (the domain is preserved by the block symmetries,
`connectionPairAct_blockSymm_mem_connectionDomain`). The premise `hlat` of
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn` is
`isLatticeCovariant_levelZeroScaledCorrection_spinGroup` at that domain. -/
theorem isLatticeCovariant_extendFamily_restrictFamily_levelZeroScaledCorrection (w : Fin 4 → ℝ)
    (ρ m : ℝ) (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (hL : Odd L) (hM : Odd M) (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M)
    (hodd : Odd (L ^ 0 * M / L)) (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ) :
    ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionPairAct (blockSymm (L * L ^ 0 * M) r a))
        (chamberLatticeSubst (blockSymm (L * L ^ 0 * M) r a)
          (latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ])
        (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
        (extendFamily _ (restrictFamily
          (connectionDomain (ι := Fin 3) (L * L ^ 0) (M * K') M R θ θ₁ θ₂ θ₃ t₁ t₂)
          (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α
            αχ m' 𝒳 b p₀ wl 𝒴 Λ 𝒳'))) := fun S hS r hr hSr a ↦
  (isLatticeCovariant_levelZeroScaledCorrection_spinGroup w ρ m Γ bL q α hχ hL hM hK' hdvd hodd
    hN3 m' h𝒳c h𝒴c hΛc h𝒳'c hb p₀ wl _ S hS r hr hSr a).extendFamily_restrictFamily
    fun _ hζ ↦ connectionPairAct_blockSymm_mem_connectionDomain (hL.mul hL.pow) hM r a hζ

/-- **The lattice clause of `E_0^*` at the printed data**
(`isLatticeCovariant_levelZeroScaledCorrection_spinGroup` with `levelZeroWindow_of_eq_pow`): odd
`L ≥ 5`, `M = L^j` with `j ≥ 2` (RNM1's `M = L^m`) and odd `K' ≥ 4`. -/
theorem isLatticeCovariant_levelZeroScaledCorrection_of_eq_pow {j : ℕ} (hL : Odd L) (hL5 : 5 ≤ L)
    (hj : 2 ≤ j) (hM : M = L ^ j) (hK'4 : 4 ≤ K') (hK' : Odd K') (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    {𝒳 𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))}
    (h𝒳c : ∀ X, X ∈ 𝒳 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒴c : ∀ X, X ∈ 𝒴 ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (hΛc : ∀ X, X ∈ Λ ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected)
    (h𝒳'c : ∀ X, X ∈ 𝒳' ↔ ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (L * K'))).induce
      (X : Set (Fin 3 → ZMod (L * K')))).Connected) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    ∀ S ∈ chamberSpinGroup, ∀ r : SignedPerm (Fin 3), r.right = 1 →
      (∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ * ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) =
        ((r.left μ : ℤ) : ℂ) • chamberGamma μ) → ∀ a : Fin 3 → ℤ,
      IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
          (blockSymm 1 r a)).finsetCongr
        (connectionPairAct (blockSymm (L * L ^ 0 * M) r a))
        (chamberLatticeSubst (blockSymm (L * L ^ 0 * M) r a)
          (latticeSymmetrySign (L * L ^ 0 * (M * K')) (blockSymm (L * L ^ 0 * M) r a))
          ![((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ), (S : Matrix _ _ ℂ)ᵀ]) dom'
        (levelZeroScaledCorrection chamberGamma w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast (L ^ 0 * (L * (M * K')))) L 1 ZMod.torusLift) q α αχ
          m' 𝒳 b p₀ wl 𝒴 Λ 𝒳') :=
  have hw := levelZeroWindow_of_eq_pow hL hL5 hj hM hK'4
  isLatticeCovariant_levelZeroScaledCorrection_spinGroup w ρ m Γ bL q α hχ hL (hM ▸ hL.pow) hK'
    hw.1 hw.2.1 hw.2.2.1 m' h𝒳c h𝒴c hΛc h𝒳'c hb p₀ wl dom'

end Scaled

section Witness

/-- **Witness of the hypothesis set of the lattice clause of `E_0^*`, at a reflection and a nonzero
translation** (`exists_firstVertexLatticeData`, `exists_levelZeroCovarianceSeamData`): for every
`q ≠ 0` there are the reflection `r = (1, 1, -1)` (`r.right = 1`, `r ≠ 1`) with its spin lift
`S = γ₃γ₅` in RN1's spin group (`S γ_μ S⁻¹ = r_μ γ_μ`), the nonzero translation `a = e₁` with
`blockSymm (5 · 5^0 · 25) r a ≠ 1`, the antiperiodic character `α_χ = π/q`, a reflection
eigenbasis at `L = 5`, the odd data `L = 5`, `M = 25 = 5²`, `K' = 13` with FBM1's window, and the
family of all connected polymers of `(ℤ/5·13)³`. -/
theorem exists_levelZeroScaledCorrection_latticeData {q : ℝ} (hq : q ≠ 0) :
    ∃ r : SignedPerm (Fin 3), r.right = 1 ∧ r ≠ 1 ∧
      (∃ S ∈ chamberSpinGroup, ∀ μ, (S : Matrix _ _ ℂ) * chamberGamma μ *
        ((S⁻¹ : (Matrix _ _ ℂ)ˣ) : Matrix _ _ ℂ) = ((r.left μ : ℤ) : ℂ) • chamberGamma μ) ∧
      (∃ a : Fin 3 → ℤ, a ≠ 0 ∧ blockSymm (5 * 5 ^ 0 * 25) r a ≠ 1) ∧
      (∃ αχ : Set.powersetCard (Fin 3) 1 → ℝ,
        ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1) ∧
      (∃ b : OrthonormalBasis (Fin (Module.finrank ℝ (blockAxialKernel (Fin 3) 5))) ℝ
        (blockAxialKernel (Fin 3) 5), IsReflectionEigenbasis b) ∧
      Odd 5 ∧ Odd 25 ∧ Odd 13 ∧ 5 ∣ 5 ^ 0 * 25 ∧ Odd (5 ^ 0 * 25 / 5) ∧
      3 * (5 ^ 0 * 25) + 5 ≤ 5 ^ 0 * (5 * (25 * 13)) ∧
      ∃ 𝒳 : Finset (Finset (Fin 3 → ZMod (5 * 13))), ∀ X, X ∈ 𝒳 ↔
        ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (5 * 13))).induce
          (X : Set (Fin 3 → ZMod (5 * 13)))).Connected := by
  classical
  obtain ⟨r, hr, -, -, h2, ⟨U, hU, hUc, hUi⟩, -, hSr, -, -, -, -, -, -, -, -, hb⟩ :=
    exists_firstVertexLatticeData
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hχ, -⟩ := exists_levelZeroCovarianceSeamData hq
  have hr1 : r ≠ 1 := fun h ↦ by
    rw [h, SemidirectProduct.one_left, Pi.one_apply] at h2
    exact absurd h2 (by decide)
  refine ⟨r, hr, hr1, ⟨U, hU, fun μ ↦ by rw [hUc, hUi]; exact hSr μ⟩,
    ⟨Pi.single 0 1, fun h ↦ by simpa using congrFun h 0, fun h ↦ hr1 ?_⟩, hχ, hb,
    ⟨2, by norm_num⟩, ⟨12, by norm_num⟩, ⟨6, by norm_num⟩, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩,
    by norm_num, ⟨univ.filter fun X : Finset (Fin 3 → ZMod (5 * 13)) ↦
      ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (5 * 13))).induce
        (X : Set (Fin 3 → ZMod (5 * 13)))).Connected, fun X ↦ by simp⟩⟩
  have := congrArg SemidirectProduct.right h
  rwa [blockSymm_right, SemidirectProduct.one_right] at this

end Witness

end AbelianGauge
