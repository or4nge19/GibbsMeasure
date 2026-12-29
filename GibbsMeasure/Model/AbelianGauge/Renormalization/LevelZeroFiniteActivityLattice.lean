/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFirstVertexLattice

/-!
# The level-zero finite activity under the lattice symmetries

The lattice line of [NL1, prop:rgnl-symmetries] (eq:rgnl-lattice-symmetry, QED3.tex 31a47c5
l.12258–12259; proof l.12302–12318: "The relation `M_k(g̃X, g̃B) = g̃ M_k(X, B) g̃⁻¹`, change of
chamber/spin indices, incoming symmetry, and eq:rg-step-substitution-covariances give invariance
of the bilinear, mass, activity and reconstruction terms ... The preceding commutation rules
through both localizations ... prove eq:rgnl-lattice-symmetry") for the level-zero finite activity
`F(Y)` (`levelZeroFiniteActivity`, eq:rgnl-finite-activity l.11563–11579 at `k = 0`), at the step
data and the antiperiodic fermion connection `B + A_χ` (`e^{iqα{ν}} = -1`, l.948–949).

* `map_chamberLatticeSubst_levelZeroLocalInteraction`: the local terms
  `I(X) = -[|X| = 1] m' ⟨ψ̄, ψ⟩_X` (no input activity at `k = 0`) under RN1's
  `a_g = chamberLatticeSubst g ε ![S', Sᵀ]`: the mass form is invariant for `S S' = 1`
  (`map_diagBilin_siteSpin`).
* `levelZeroFiniteActivity_finsetCongr_blockSymm_add_seam`: `F(g_K Y; g B + A_χ; Z') =
  (h × a_g) F(Y; B + A_χ; Z)` for `g = blockSymm s r b` whose cube map `g_K = blockSymm 1 r b` is a
  symmetry `blockSymm L r a` of the `L`-blocks of cubes (the first localization's weakening
  parameters move by `weakeningParamPerm L r a`), under the photon premise
  `Z'(σ') = g Z((σ ∘ ψ)')` (`finiteActivity_finsetCongr`; the substitution is the identity, the
  first families `map_chamberLatticeSubst_levelZeroFirstFamily`, the shift
  `map_prodMap_fluctuationShift_levelZeroFluctuationField_blockSymm_add_seam`, the local terms).
* `levelZeroFiniteActivity_finsetCongr_blockSymm_mul_add_seam`: the same at the symmetry
  `g = blockSymm (L s) r a` of the cubes of side `L s` (NL1's `(S, a) ↦ (S, a/L)`, l.12580: the
  level-one symmetry `(S, a)` acting on the level-zero torus; `blockSymm_mul_eq`,
  `blockSymm_one_fineTranslation`).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
* [RN1] *Relevant extraction and contraction of local interactions*, §2.2.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm EuclideanSpace
open scoped Kronecker

namespace AbelianGauge

open Extraction OddCover

section LocalTerms

variable {N sc : ℕ} [NeZero N] {s : Type*} [DecidableEq s] [Fintype s]

/-- **The level-zero local terms under the lattice symmetries** (QED3.tex 31a47c5 l.12414–12421,
the local terms `I(X) = 𝓔(X) - [|X| = 1] m' ⟨ψ̄, ψ⟩_X` with no input activity at `k = 0`; NL1's
"invariance of the ... mass ... terms", l.12313–12316): if the cube labels move by `φ` under `g`,
RN1's `a_g = chamberLatticeSubst g ε ![S', Sᵀ]` with `ε² = 1` and `S S' = 1` carries `I(X)` to
`I(φ X)` (`map_diagBilin_siteSpin`: `(Sᵀ)ᵀ 1 S' = 1`). -/
theorem map_chamberLatticeSubst_levelZeroLocalInteraction [LinearOrder (ActivityLeg N sc s)]
    {K : ℕ} (g : AffineSignedPerm (Fin 3)) (φ : (Fin 3 → ZMod K) ≃ (Fin 3 → ZMod K))
    (hcube : ∀ y : Fin 3 → ZMod N, cubeIndex sc K (g • y) = φ (cubeIndex sc K y))
    {ε : (Fin 3 → ZMod N) → ℂ} (hε : ∀ c, ε c * ε c = 1) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1) (ν : ℝ) (m' : ℂ) (X : Finset (Fin 3 → ZMod K)) :
    localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν m' 0 (φ.finsetCongr X) =
      ExteriorAlgebra.map (chamberLatticeSubst g ε ![S', Sᵀ])
        (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν m' 0 X) := by
  have hd := map_diagBilin_siteSpin (a := chamberLatticeSubst g ε ![S', Sᵀ])
    (ρ := chamberSiteAct g) (φ := φ) (cube := fun x : ChamberSite N ↦ cubeIndex sc K x.1)
    (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
    (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun v ↦ hcube v.1)
    (ε₀ := fun x ↦ ε x.1) (ε₁ := fun x ↦ ε x.1) (M₀ := S') (M₁ := Sᵀ)
    (fun v β ↦ chamberLatticeSubst_single_inl g ε _ 0 v β)
    (fun v β ↦ chamberLatticeSubst_single_inl g ε _ 1 v β) (fun v ↦ hε v.1) ν 1 X
  rw [transpose_transpose, Matrix.mul_one, hS] at hd
  have hc : (φ.finsetCongr X).card = X.card := by rw [Equiv.finsetCongr_apply, card_map]
  simp only [localInteraction, Pi.zero_apply, map_sub, map_zero, hc]
  split_ifs
  · rw [map_smul, hd]
  · rw [map_zero]

end LocalTerms

section FiniteActivity

variable {L N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The level-zero `F(Y)` under the lattice symmetries** (eq:rgnl-lattice-symmetry, QED3.tex
31a47c5 l.12258–12259, proof l.12302–12318, the finite-activity step at `k = 0`), at the step
data: for odd `L`, `L ∣ s`, `s / L` odd, `s K = L^0 L N'`, FBM1's window, `L K' = K`, a spin
intertwiner `S S' = 1` of the hopping blocks (no condition on `Γ`), the antiperiodic character,
`g = blockSymm s r b` whose cube map `g_K = blockSymm 1 r b` is the symmetry `blockSymm L r a` of
the `L`-blocks of cubes, an invariant polymer family, and photon fields with
`Z'(σ') = g Z((σ ∘ ψ)')`, `ψ = weakeningParamPerm L r a`: if the total connections are
`B + A_χ` and `g B + A_χ`, then `F(g_K Y; ζ'; Z') = (h × a_g) F(Y; ζ; Z)` with
`h = pairMap (siteSpinMatrix g̃ ε_g S') (siteSpinMatrix g̃ ε_g Sᵀ)` and
`a_g = chamberLatticeSubst g ε_g ![S', Sᵀ]` (`finiteActivity_finsetCongr`: identity substitution,
`map_chamberLatticeSubst_levelZeroFirstFamily`,
`map_prodMap_fluctuationShift_levelZeroFluctuationField_blockSymm_add_seam`,
`map_chamberLatticeSubst_levelZeroLocalInteraction`, the weakening parameters by
`filter_weakeningCells_subset_finsetCongr`, `union_biUnion_weakeningCells_finsetCongr`). -/
theorem levelZeroFiniteActivity_finsetCongr_blockSymm_add_seam
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hT : L * K' = K) {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) (r : SignedPerm (Fin 3)) (b a : Fin 3 → ℤ)
    (hb : blockSymm 1 r b = blockSymm L r a) {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ}
    (hZ : ∀ σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ,
      Zf' (fun j ↦ σ (.inl j)) = connectionAct (blockSymm sc r b)
        (Zf fun j ↦ σ (Polymer.weakeningParamPerm L r a (.inl j))))
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r b)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)}
    (hζ : ζ.1 + ζ.2 = Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (hζ' : ζ'.1 + ζ'.2 = connectionAct (blockSymm sc r b) Bl + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf' 𝒳 ζ'
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r b)).finsetCongr Y) =
      ExteriorAlgebra.map ((pairMap (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
          (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) S')
          (siteSpinMatrix (chamberSiteAct (blockSymm sc r b))
            (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b) x.1) Sᵀ)).prodMap
          (chamberLatticeSubst (blockSymm sc r b)
            (latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm sc r b)) ![S', Sᵀ]))
        (levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ Y) := by
  have hsco : Odd sc := Nat.mul_div_cancel' hdvd ▸ hL.mul hodd
  have : NeZero sc := ⟨hsco.pos.ne'⟩
  have hcube : ∀ y : Fin 3 → ZMod (L ^ 0 * (L * N')),
      cubeIndex sc K (blockSymm sc r b • y) =
        MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm 1 r b) (cubeIndex sc K y) :=
    fun y ↦ cubeIndex_blockSymm_smul hsco hNK r b y
  have hB' : ∀ r' i, bondHopping γ w ρ ((blockSymm sc r b).right * r') i =
      S * bondHopping γ w ρ r' i * S' := fun r' i ↦ by rw [blockSymm_right]; exact hB r' i
  unfold levelZeroFiniteActivity
  rw [hζ, hζ']
  refine Eq.trans ?_ (AlgHom.toLinearMap_apply _ _)
  refine finiteActivity_finsetCongr
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (β := Fin 3 → ZMod K) (blockSymm 1 r b))
    (Polymer.weakeningParamPerm (n := K) (K := K') L r a)
    (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (β := Fin 3 → ZMod K) (blockSymm 1 r b))
    h𝒳 (fun X ↦ ?_)
    (fun X P ↦ ?_) h𝒳 (fun X ↦ ?_) (fun X P ↦ ?_) _ (fun _ _ ↦ ?_) (fun i X t ↦ ?_)
    (fun t x ↦ ?_) (fun X ↦ ?_) Y
  · rw [hb]
    exact Polymer.filter_weakeningCells_subset_finsetCongr hT r a X
  · rw [hb]
    exact Polymer.union_biUnion_weakeningCells_finsetCongr hT r a X P
  · rfl
  · simp only [Equiv.finsetCongr_apply, Finset.map_union]
  · rfl
  · simp only [AlgHom.toLinearMap_apply, map_prodMap_map_inr]
    rw [map_chamberLatticeSubst_levelZeroFirstFamily (blockSymm sc r b) _ hcube
      (latticeSymmetrySign_mul_self _ _) hB' q hZ i X t]
  · simp only [AlgHom.toLinearMap_apply]
    exact (map_prodMap_fluctuationShift_levelZeroFluctuationField_blockSymm_add_seam hL hNK hdvd
      hodd hN3 m q α r b hS hB Γ bL hχ Sᵀ Bl t x).symm
  · simp only [AlgHom.toLinearMap_apply, map_prodMap_map_inr]
    rw [map_chamberLatticeSubst_levelZeroLocalInteraction (blockSymm sc r b) _ hcube
      (latticeSymmetrySign_mul_self _ _) hS _ m' X]

/-- **The level-zero `F(Y)` under a symmetry of the cubes of side `L s`** (NL1's
`(S, a) ↦ (S, a/L)`, QED3.tex 31a47c5 l.12580: the level-one lattice symmetry `(S, a)` acts on the
level-zero torus as `g = blockSymm (L s) r a`, which moves the cubes of side `s` by the symmetry
`blockSymm L r a` of their `L`-blocks): `F(g_K Y; g B + A_χ; Z') = (h × a_g) F(Y; B + A_χ; Z)` in
the setting of `levelZeroFiniteActivity_finsetCongr_blockSymm_add_seam`, with no relation between
two translations (`blockSymm_mul_eq`: `g = blockSymm s r (L a + c₀ - r c₀)`;
`blockSymm_one_fineTranslation`). -/
theorem levelZeroFiniteActivity_finsetCongr_blockSymm_mul_add_seam
    [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hT : L * K' = K) {γ : Fin 3 → Matrix s s ℂ}
    {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) (r : SignedPerm (Fin 3)) (a : Fin 3 → ℤ)
    {S S' : Matrix s s ℂ} (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ}
    (hZ : ∀ σ : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K) → ℂ,
      Zf' (fun j ↦ σ (.inl j)) = connectionAct (blockSymm (L * sc) r a)
        (Zf fun j ↦ σ (Polymer.weakeningParamPerm L r a (.inl j))))
    {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳)
    (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)}
    (hζ : ζ.1 + ζ.2 = Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
      (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (hζ' : ζ'.1 + ζ'.2 = connectionAct (blockSymm (L * sc) r a) Bl + fun l ↦
      ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf' 𝒳 ζ'
        ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr Y) =
      ExteriorAlgebra.map ((pairMap (siteSpinMatrix (chamberSiteAct (blockSymm (L * sc) r a))
          (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm (L * sc) r a) x.1) S')
          (siteSpinMatrix (chamberSiteAct (blockSymm (L * sc) r a))
            (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm (L * sc) r a) x.1)
              Sᵀ)).prodMap
          (chamberLatticeSubst (blockSymm (L * sc) r a)
            (latticeSymmetrySign (L ^ 0 * (L * N')) (blockSymm (L * sc) r a)) ![S', Sᵀ]))
        (levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ Y) := by
  have hsco : Odd sc := Nat.mul_div_cancel' hdvd ▸ hL.mul hodd
  have hg := blockSymm_mul_eq hsco hL r a
  have hgK := (blockSymm_one_fineTranslation L r a).symm
  rw [hg] at hZ hζ' ⊢
  rw [hgK] at h𝒳 ⊢
  exact levelZeroFiniteActivity_finsetCongr_blockSymm_add_seam hL hNK hdvd hodd hN3 hT m q α r _
    a (blockSymm_one_fineTranslation L r a) hS hB Γ bL hχ m' hZ h𝒳 Bl hζ hζ' Y

end FiniteActivity

section LevelZeroBoxActivity

variable {L M K K' : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s]

/-- **The level-zero `F(Y)` under the lattice symmetries with the photon box map** (the input `hF`
of `isLatticeCovariant_fluctuationActivity_liftContinuous` for `E_0^#`, QED3.tex 31a47c5
l.12312–12317, "the photon box measure is invariant", at `k = 0`): at the step data (FBM1's cubes
of side `L^0 M` on `(ℤ/L^0 L M K')³`, `M K = L M K'`, `L K' = K`, odd `L, M, K, K'`, FBM1's window),
for a coordinate sign change `r`, the level-one translation `a`, the source's reflection
eigenbasis `b`, a spin intertwiner `S S' = 1` of the hopping blocks, the antiperiodic character
and an invariant polymer family, there are basis signs `t` such that for every box point `z`,
with the box map `σ_g` of the signed slice permutation,
`F(g_K Y; g B + A_χ; Z(σ_g z)) = (h × a_g) F(Y; B + A_χ; Z(z))`,
`g = blockSymm (L L^0 M) r a`, `g_K = blockSymm L r a`
(`exists_weakenedBasisFluctuation_boxSignedPerm_hZ` at `a_H = L a + c₀ - r c₀`, `a_R = a`,
`blockSymm_mul_eq`; `levelZeroFiniteActivity_finsetCongr_blockSymm_mul_add_seam`). -/
theorem exists_levelZeroFiniteActivity_boxSignedPerm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)]
    (hN : M * K = L * (M * K')) (hT : L * K' = K) (hL : Odd L) (hM : Odd M) (hK : Odd K)
    (hK' : Odd K') (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K')))
    {r : SignedPerm (Fin 3)} (hr : r.right = 1) (a : Fin 3 → ℤ) {κb : Type*} [Fintype κb]
    {b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)} (hb : IsReflectionEigenbasis b)
    {γ : Fin 3 → Matrix s s ℂ} {w : Fin 4 → ℝ} {ρ : ℝ} (m q α : ℝ) {S S' : Matrix s s ℂ}
    (hS : S * S' = 1)
    (hB : ∀ r' i, bondHopping γ w ρ (r * r') i = S * bondHopping γ w ρ r' i * S')
    (Γ : Matrix s s ℂ) (bL : ℝ) {αχ : Set.powersetCard (Fin 3) 1 → ℝ}
    (hχ : ∀ ν, Complex.exp (Complex.I * q * αχ (Set.powersetCard.ofSingleton ν)) = -1)
    (m' : ℂ) {𝒳 : Finset (Finset (Fin 3 → ZMod K))}
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr X ∈
      𝒳 ↔ X ∈ 𝒳) :
    ∃ t : κb → ℤˣ, ∀ (p₀ : ℝ) (z : (Fin 3 → ZMod (M * K')) × κb ⊕
        NoncentralFace (Fin 3) L (M * K') → Set.Icc (-p₀) p₀)
      (Bl : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)
      (ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ)),
      ζ.1 + ζ.2 = (Bl + fun l ↦ ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
        (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) →
      ζ'.1 + ζ'.2 = (connectionAct (blockSymm (L * (L ^ 0 * M)) r a) Bl + fun l ↦
        ((CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * (M * K'))) αχ
          (LatticeLink.equivCubicalCell l) : ℝ) : ℂ)) →
      ∀ Y : Finset (Fin 3 → ZMod K),
      levelZeroFiniteActivity (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m'
          (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b (fun Υ ↦
            (ProbabilityTheory.boxSignedPerm
              (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a + (fun _ ↦ ((M / 2 : ℕ) : ℤ)) -
                r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right
              (fun Υ' ↦ (sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a +
                (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).left
                  ((sliceBasisSignedPerm (M * K') hL hr ((M : ℤ) • a +
                    (fun _ ↦ ((M / 2 : ℕ) : ℤ)) - r • fun _ ↦ ((M / 2 : ℕ) : ℤ)) t).right Υ'))
              p₀ z Υ : ℝ)))
          𝒳 ζ'
          ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (blockSymm L r a)).finsetCongr Y) =
        ExteriorAlgebra.map ((pairMap
            (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
            (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
              (blockSymm (L * (L ^ 0 * M)) r a) x.1) S')
            (siteSpinMatrix (chamberSiteAct (blockSymm (L * (L ^ 0 * M)) r a))
              (fun x ↦ latticeSymmetrySign (L ^ 0 * (L * (M * K')))
                (blockSymm (L * (L ^ 0 * M)) r a) x.1) Sᵀ)).prodMap
            (chamberLatticeSubst (blockSymm (L * (L ^ 0 * M)) r a)
              (latticeSymmetrySign (L ^ 0 * (L * (M * K'))) (blockSymm (L * (L ^ 0 * M)) r a))
              ![S', Sᵀ]))
          (levelZeroFiniteActivity (sc := L ^ 0 * M) γ w ρ (ZMod.torusCast _)
            (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
            (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m'
            (weakenedBasisFluctuation (L ^ 0) L M K M K' 0 b fun Υ ↦ (z Υ : ℝ)) 𝒳 ζ Y) := by
  have hsco : Odd (L ^ 0 * M) := by simpa using hM
  have hg := blockSymm_mul_eq hsco hL r a
  have hG : blockSymm M r ((L : ℤ) • a + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
      r • (fun _ ↦ ((L / 2 : ℕ) : ℤ))) = blockSymm (M * L) r a := by
    rw [mul_comm M L]
    exact (blockSymm_mul_eq hM hL r a).symm
  obtain ⟨t, ht⟩ := exists_weakenedBasisFluctuation_boxSignedPerm_hZ (n := L ^ 0) hN rfl
    (by simp) hL hM hK hM hK' hr _ a hG 0 hb (Fin 3 → ZMod K)
  refine ⟨t, fun p₀ z Bl ζ ζ' hζ hζ' Y ↦ ?_⟩
  have hNK : L ^ 0 * M * K = L ^ 0 * (L * (M * K')) := by rw [Nat.mul_assoc, hN]
  refine levelZeroFiniteActivity_finsetCongr_blockSymm_mul_add_seam hL hNK hdvd hodd hN3 hT m q
    α r a hS hB Γ bL hχ m' (fun σ ↦ ?_) h𝒳 Bl hζ hζ' Y
  rw [hg]
  exact ht p₀ z _ (fun j ↦ by
    rcases j with c | c <;> simp only [Polymer.weakeningParamPerm, Equiv.sumCongr_apply,
      Sum.map_inl, Sum.map_inr, MulAction.toPerm_apply, blockSymm_one_fineTranslation]) σ

/-- **The numerical data of the level-zero `F` lattice line at the source's data** (`L = 5`,
`M = 25`, `K = 65`, `K' = 13`: `L K' = K`, `M K = L M K'`, `L ∣ L^0 M`, `L^0 M / L` odd and
FBM1's window `3 L^0 M + L ≤ L^0 L M K'`); the remaining hypotheses at a reflection are
`exists_firstVertexLatticeData`, the antiperiodic character `exists_levelZeroCovarianceSeamData`. -/
theorem levelZeroFiniteActivityLatticeWindow_five :
    5 * 13 = 65 ∧ 25 * 65 = 5 * (25 * 13) ∧ 5 ∣ 5 ^ 0 * 25 ∧ Odd (5 ^ 0 * 25 / 5) ∧
      3 * (5 ^ 0 * 25) + 5 ≤ 5 ^ 0 * (5 * (25 * 13)) :=
  ⟨by norm_num, by norm_num, ⟨5, by norm_num⟩, ⟨2, by norm_num⟩, by norm_num⟩

end LevelZeroBoxActivity

end AbelianGauge
