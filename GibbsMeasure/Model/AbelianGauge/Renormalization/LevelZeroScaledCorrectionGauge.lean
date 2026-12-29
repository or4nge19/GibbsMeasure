/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationFieldGauge

/-!
# The gauge clause of the level-zero scaled correction `E_0^*`

QED3.tex 31a47c5 at `k = 0`. The local gauge requirement of `K_1^{x,ℂ}` (l.8656–8664: for real
`λ, λ'` and two pairs in the domain with `𝒜¹ = 𝒜 - dλ`, `𝒞¹ = 𝒞 - dλ'` on bonds at distance at
most one from `X`, `G_{λ+λ'} 𝓔(X; 𝒜¹, 𝒞¹) = 𝓔(X; 𝒜, 𝒞)`), asked of `E_0^*` by
prop:rgnl-scaled-correction (l.12525–12528, proof l.12580–12583: "For gauges,
`Λ_L(c) = L^{1/2} Λ(c/L)` and `(dΛ)_L = dΛ_L`"), from eq:rgnl-gauge-symmetry (l.12261–12270, proof
l.12320–12354) at `k = 0`. At `k = 0` there is no incoming activity, the first vertex and the
mass form do not read the connection, and the only connection reading of `F` is the shift by
`W_0^#(s'', 𝒜 + 𝒞)`.

* `map_gaugeSubst_firstVertex_activityLeg`, `map_gaugeSubst_levelZeroFirstFamily`: the real-gauge
  line of eq:rg-step-first-vertex-symmetries (l.11034, proof l.11089–11091) at the level-zero
  generators: the vertex and the first families are invariant
  (`AffineSignedPerm.map_monomialSubst_firstVertex`; the `legSite` of a pair is its first site).
* `map_prodMap_gaugeSubst_levelZeroFiniteActivity_sub_gradient`: `F(Y)` at a global real gauge.
* `map_prodMap_gaugeSubst_levelZeroFiniteActivity_of_meets`: `F(Y)` at a gauge on the bonds
  meeting `Y` (`levelZeroFiniteActivity_congr_of_meets`).
* `isGaugeCovariant_levelZeroFluctuationLogarithm`: eq:rgnl-gauge-symmetry for `E_0^#` at the step
  data on every domain, for the bonds at any radius `R` (in particular `R = 1`, the source's
  distance one at mesh `1`); the level-zero Gaussian of mode measure `1/48` is gauge invariant.
* `isGaugeCovariant_reblockFamily_chamberLegScaling`: the reblocking along `S_L` at `k = 0`
  (no restriction to the activity legs).
* `isGaugeCovariant_levelZeroScaledCorrection`: **the gauge clause of `E_0^* ∈ K_1^{x,ℂ}`** at the
  charge `e_1 = L^{1/2} e_0`, on every domain and for the bonds at any radius; at the radius
  `L · L^0` and the level-1 connection domain it is the premise `hgauge` of
  `restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`.
* `isGaugeCovariant_levelZeroScaledCorrection_of_eq_pow`: the same at the printed data
  `M = L^j`, `j ≥ 2`, odd `L ≥ 5`, `K' ≥ 4` (`levelZeroWindow_of_eq_pow`);
  `levelZeroGaugeWindow_five`: witness of the hypothesis set of the chain.

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction

section FirstFamily

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s]
  [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ)

/-- **The real-gauge line of the first-vertex symmetries at the level-zero generators**
(eq:rg-step-first-vertex-symmetries, QED3.tex 31a47c5 l.11034: `G_λ 𝒱_0(Z, □) = 𝒱_0(Z, □)`,
proof l.11089–11091: "the two generators in each term have the same first photon site and
opposite bar indices, so their phases cancel"), at the generators of the level-zero first
family (ordinary legs `ψ, ψ̄` of the chamber spinors, Hölder legs `χ, χ̄` of the pairs
`(x, x^{(3)})`): for every charge `q'` and real gauge `λ`, the gauge automorphism `G_λ` of the
activity legs (phase `e^{±iq'λ}` of `legSite`, the first site of a pair,
`HolderPair.ofSites_fst`) fixes `𝒱_0` at every site measure, link field and site set
(`map_monomialSubst_firstVertex`). -/
theorem map_gaugeSubst_firstVertex_activityLeg [LinearOrder (ActivityLeg N sc s)] (q' : ℝ)
    (lam : (Fin 3 → ZMod N) → ℝ) (ν : ℂ) (z : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)
    (S : Finset ((Fin 3 → ZMod N) × SignedPerm (Fin 3))) :
    ExteriorAlgebra.map (gaugeSubst q' (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) lam)
      (firstVertex p γ w ρ (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) ν z S) =
      firstVertex p γ w ρ (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) ν z S := by
  have hθ : ∀ c : Fin 3 → ZMod N,
      Complex.exp (Complex.I * ((barSign 1 : ℤ) : ℂ) * q' * lam c) *
        Complex.exp (Complex.I * ((barSign 0 : ℤ) : ℂ) * q' * lam c) = 1 := fun c ↦ by
    rw [← Complex.exp_add, ← Complex.exp_zero]
    congr 1
    simp only [barSign_one, barSign_zero, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    ring
  have hψ : ∀ (x : (Fin 3 → ZMod N) × SignedPerm (Fin 3)) (β : s),
      gaugePhase q' (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam
        (toLex (Sum.inl (x, β), 0) : ActivityLeg N sc s ×ₗ Fin 2) =
      Complex.exp (Complex.I * ((barSign 0 : ℤ) : ℂ) * q' * lam x.1) := fun x β ↦ by
    simp only [gaugePhase, ofLex_toLex, legSite, Sum.elim_inl]
  have hψb : ∀ (x : (Fin 3 → ZMod N) × SignedPerm (Fin 3)) (β : s),
      gaugePhase q' (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam
        (toLex (Sum.inl (x, β), 1) : ActivityLeg N sc s ×ₗ Fin 2) =
      Complex.exp (Complex.I * ((barSign 1 : ℤ) : ℂ) * q' * lam x.1) := fun x β ↦ by
    simp only [gaugePhase, ofLex_toLex, legSite, Sum.elim_inl]
  have hχ : ∀ (b : Fin 2) (x : (Fin 3 → ZMod N) × SignedPerm (Fin 3)) (β : s),
      gaugePhase q' (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam
        (pairGen (sc := sc) b (x, chamberNeighbor p x (Fin.last 3), β)) =
      Complex.exp (Complex.I * ((barSign b : ℤ) : ℂ) * q' * lam x.1) := fun b x β ↦ by
    simp only [gaugePhase, pairGen, ofLex_toLex, legSite, Sum.elim_inr, HolderPair.ofSites_fst]
  rw [gaugeSubst]
  exact map_monomialSubst_firstVertex p γ w ρ _ _ _ _ hθ _ hψ (hχ 0) hψb (hχ 1) ν z S

omit [NeZero K] [NeZero K'] in
/-- **The real-gauge invariance of the level-zero first families**: the first families
`G_i(σ, X)` (`G₁ = 𝒱_0(Z(σ'), □)` on single cubes, `G₂ = G₃ = 0`) are fixed by the gauge
automorphism `G_λ` of the activity legs at every charge, gauge, photon field and datum
(`map_gaugeSubst_firstVertex_activityLeg`). -/
theorem map_gaugeSubst_levelZeroFirstFamily [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (q' : ℝ) (lam : (Fin 3 → ZMod N) → ℝ) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) :
    ExteriorAlgebra.map (gaugeSubst q' (fun g ↦ barSign (ofLex g).2)
        (fun g ↦ legSite (ofLex g).1) lam) (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ) =
      levelZeroFirstFamily (sc := sc) γ w ρ p q Zf i X σ := by
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero, hX, ↓reduceIte]
      exact map_gaugeSubst_firstVertex_activityLeg γ w ρ p q' lam _ _ _
    · simp [levelZeroFirstFamily, hX]
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

end FirstFamily

section FiniteActivity

variable {L N' K K' sc : ℕ} [NeZero L] [NeZero N'] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
  (Γ : Matrix s s ℂ) (bL q α : ℝ) [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
  [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)]

/-- **The level-zero `F(Y)` at a global real gauge** (eq:rgnl-gauge-symmetry, QED3.tex 31a47c5
l.12320–12354, the finite-activity step at `k = 0`), at the step data: if the total connections
satisfy `𝒜 + 𝒞 = 𝒜' + 𝒞' - ∇Λ` on every bond, the product `G^u_Λ × G_Λ` of the gauges of the
fluctuation generators and of the activity legs carries `F(Y; 𝒜, 𝒞)` to `F(Y; 𝒜', 𝒞')`: the
substitution is the identity, the shift is intertwined
(`map_prodMap_gaugeSubst_fluctuationShift_levelZeroFluctuationField_sub_gradient`), and the first
families and the mass form are gauge invariant (`map_gaugeSubst_levelZeroFirstFamily`,
`map_gaugeSubst_localInteraction`). -/
theorem map_prodMap_gaugeSubst_levelZeroFiniteActivity_sub_gradient (hdvd : L ∣ sc)
    (hodd : Odd (sc / L)) (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)}
    (h : ζ.1 + ζ.2 = ζ'.1 + ζ'.2 - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ (ofLex g).1.1.1)
        lam).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam))
      (levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ Y) =
      levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ' Y := by
  unfold levelZeroFiniteActivity
  rw [h]
  refine (AlgHom.toLinearMap_apply _ _).symm.trans ?_
  refine (map_finiteActivity _ 𝒳 _ _
    (fun _ ↦ LinearMap.id (R := ℂ) (M := ExteriorAlgebra ℂ
      (((ChamberSite (L ^ 0 * (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2 → ℂ))))
    (fun _ ↦ LinearMap.id (R := ℂ) (M := ExteriorAlgebra ℂ
      (((ChamberSite (L ^ 0 * (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2 → ℂ))))
    (fun _ _ ↦ ?_) _ 𝒳 _ _ _ _ (fun t x ↦ ?_) _ Y).trans
    (finiteActivity_congr_of_vertex _ _ _ _ (fun i X t _ ↦ ?_) _ _ _ _ (fun X ↦ ?_) Y)
  · rfl
  · simp only [AlgHom.toLinearMap_apply]
    exact map_prodMap_gaugeSubst_fluctuationShift_levelZeroFluctuationField_sub_gradient γ w ρ m Γ
      bL q α hdvd hodd hN3 _ lam t x
  · simp only [AlgHom.toLinearMap_apply, map_prodMap_map_inr, map_gaugeSubst_levelZeroFirstFamily]
  · simp only [AlgHom.toLinearMap_apply, map_prodMap_map_inr]
    rw [map_gaugeSubst_localInteraction (sgn := fun g ↦ barSign (ofLex g).2)
      (site := fun g ↦ legSite (ofLex g).1)
      (ψ := fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2))
      (ψb := fun a ↦ toLex (Sum.inl a, 1)) (fun x : ChamberSite (L ^ 0 * (L * N')) ↦ x.1)
      (fun _ ↦ ⟨barSign_zero, rfl⟩) (fun _ ↦ ⟨barSign_one, rfl⟩) lam _ m' (F := 0) (map_zero _)]

/-- **The level-zero `F(Y)` at a gauge on the bonds meeting `Y`** (eq:rgnl-gauge-symmetry at
`k = 0`, the local form, QED3.tex 31a47c5 l.12321–12327: "In a summand assigned to `Y`, all
parameters outside `Y` vanish ... `B¹` may be replaced by `B - dΛ` in every row used in that
summand"), at the step data: if `(𝒜₁ + 𝒞₁)(l) = (𝒜 + 𝒞)(l) - ∇Λ(l)` on the bonds meeting `Y`,
then `(G^u_Λ × G_Λ) F(Y; 𝒜₁, 𝒞₁) = F(Y; 𝒜, 𝒞)` (`levelZeroFiniteActivity_congr_of_meets` to the
global gauge, then `map_prodMap_gaugeSubst_levelZeroFiniteActivity_sub_gradient`). The
hypotheses are the window conditions of the level-zero walk expansion
(`levelZeroWindow_of_eq_pow`). -/
theorem map_prodMap_gaugeSubst_levelZeroFiniteActivity_of_meets (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * N')) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * N')) (hsc : 4 * L < sc) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ)
    {Y : Finset (Fin 3 → ZMod K)}
    {ζ ζ₁ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)}
    (h : ∀ l : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3),
      (cubeIndex sc K l.site ∈ Y ∨ cubeIndex sc K (l.site + Pi.single l.dir 1) ∈ Y) →
        (ζ₁.1 + ζ₁.2) l = (ζ.1 + ζ.2) l - (gradient (Pi.single · 1) lam l : ℂ)) :
    ExteriorAlgebra.map ((gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ (ofLex g).1.1.1)
        lam).prodMap
        (gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam))
      (levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ₁ Y) =
      levelZeroFiniteActivity (sc := sc) γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ Y := by
  rw [levelZeroFiniteActivity_congr_of_meets γ w ρ m Γ bL q α hL hNK hdvd hodd hN3 hsc m' Zf 𝒳
    (ζ := ζ₁) (ζ' := (ζ.1 + ζ.2 - fun l ↦ (gradient (Pi.single · 1) lam l : ℂ), 0))
    fun l hl ↦ by simp only [h l hl, Pi.add_apply, Pi.sub_apply, Pi.zero_apply, add_zero]]
  exact map_prodMap_gaugeSubst_levelZeroFiniteActivity_sub_gradient γ w ρ m Γ bL q α hdvd hodd
    hN3 m' Zf 𝒳 lam (add_zero _) Y

end FiniteActivity

section Logarithm

variable {L M K K' sc : ℕ} [NeZero L] [NeZero M] [NeZero K] [NeZero K'] {s : Type*}
  [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
  (Γ : Matrix s s ℂ) (bL q α : ℝ)

/-- **eq:rgnl-gauge-symmetry for the level-zero connected logarithm `E_0^#`** (QED3.tex 31a47c5
l.12261–12270, proof l.12286–12354, at `k = 0`), at the step data (`p = torusCast`, the `L`-blocks,
`ℓ = L`, the phases `τ₁` of `P_L`) and every other datum, on every domain and for the bonds at
every radius `R` of the polymer (the source asks distance at most one, `R = 1` at mesh `1`): for
real `λ, λ'` and pairs with `𝒜¹ = 𝒜 - ∇λ`, `𝒞¹ = 𝒞 - ∇λ'` on those bonds,
`G_{λ+λ'} E_0^#(X; 𝒜¹, 𝒞¹) = E_0^#(X; 𝒜, 𝒞)`. "Wick pairings are real and invariant under
`W ↦ UW`, `W̄ ↦ (U⁻¹)ᵀ W̄`" (l.12296–12297): the gauge of the fluctuation generators fixes the
level-zero Gaussian of mode measure `1/48` with determinant one
(`map_gaugeSubst_barSign_gaussianForm_diagonal`, `det_gaugeSubst_barSign`), and the local terms
are carried to each other at every box point
(`map_prodMap_gaugeSubst_levelZeroFiniteActivity_of_meets`;
`isGaugeCovariant_fluctuationActivity_liftContinuous`). No domain premise: at `k = 0` there is no
incoming activity and no contour shift of the connection. -/
theorem isGaugeCovariant_levelZeroFluctuationLogarithm
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) sc s)]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × s)] (hL : Odd L)
    (hNK : sc * K = L ^ 0 * (L * (M * K'))) (hdvd : L ∣ sc) (hodd : Odd (sc / L))
    (hN3 : 3 * sc + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < sc) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) sc s ×ₗ Fin 2 → ℝ) [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × s) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ : Finset (Finset (Fin 3 → ZMod K))) (R : ℕ)
    (dom : Set ((LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * (M * K')))) (Fin 3) → ℂ))) :
    IsGaugeCovariant (Pi.single · 1) q (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R (cubeIndex sc K)) dom
      (levelZeroFluctuationLogarithm γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α m' 𝒳 b p₀ wl 𝒴 Λ) :=
  isGaugeCovariant_fluctuationActivity_liftContinuous wl (Real.sqrt 48)
    (fun _ ↦ Units.mk0 (48⁻¹ : ℂ) inv_fortyEight_ne_zero)
    (fun _ : (Fin 3 → ZMod (M * K')) × κb ⊕ NoncentralFace (Fin 3) L (M * K') ↦
      ProbabilityTheory.boxGaussian p₀) (Pi.single · 1) q _ _ _ _ dom
    (fun _ _ h ↦ nearLinks_subset_of_subset _ _ h)
    (fun lam ↦ map_gaugeSubst_barSign_gaussianForm_diagonal q
      (fun t : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ t.1.1) lam _)
    (fun lam ↦ det_gaugeSubst_barSign q
      (fun t : ChamberSite (L ^ 0 * (L * (M * K'))) × s ↦ t.1.1) lam)
    Subtype.val _ Λ fun _ lam lam' p _ p₁ _ h₁ h₂ _ ↦
      map_prodMap_gaugeSubst_levelZeroFiniteActivity_of_meets (N' := M * K') γ w ρ m Γ bL q α hL
        hNK hdvd hodd hN3 hsc m' _ 𝒳 (lam + lam') (ζ := p) (ζ₁ := p₁) fun l hl ↦ by
          simp only [Pi.add_apply, h₁ l (mem_nearLinks_of_meets R hl),
            h₂ l (mem_nearLinks_of_meets R hl), map_add, Complex.ofReal_add]
          ring

end Logarithm

section Reblock

variable {s : Type*} {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]

/-- **The local gauge requirement along the reblocking at level zero** (the gauge part of
prop:rgnl-scaled-correction, QED3.tex 31a47c5 l.12580–12583, at `k = 0`, where the old generators
are the activity legs and `E_0^*` is formed without a restriction): if a family `E` of the
activity legs is gauge covariant at the charge `e` on the bonds within `R` steps of its polymers
on `dom`, and the connection scaling maps `dom'` into `dom`, then `∑_{X̄^L = LY} S_L E(X; ζ_L)` is
gauge covariant at `e_1 = L^{1/2} e` on the bonds within `R' ≥ R` steps on `dom'`
(`IsGaugeCovariant.reblockFamily`, `chamberLegScaling_comp_gaugeSubst`; the `k ≥ 1` form is
`isGaugeCovariant_reblockFamily_chamberLegScaling_funLeft`). -/
theorem isGaugeCovariant_reblockFamily_chamberLegScaling (hMN : M * Nc = Nu) {R R' : ℕ}
    (hR : R ≤ R') (e α : ℝ) (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    {E : Finset (Fin 3 → ZMod (L * Nc)) →
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
        (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R (cubeIndex (n * M) (L * Nc))) dom E) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e)
      (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1)
      (nearLinks R' (cubeIndex (L * n * M) Nc)) dom'
      (reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L Nc))
        (chamberLegScaling (show n * (L * Nu) = L * n * Nu by ring)
          (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
            (Nat.le_mul_of_pos_left n (NeZero.pos L))) L α)
        (connectionScale L n Nu) E) := by
  have h : L * n * Nu = n * (L * Nu) := by ring
  have hn (X : Finset (Fin 3 → ZMod (L * Nc)))
      {l : LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3)}
      (hl : l ∈ nearLinks R (cubeIndex (n * M) (L * Nc)) X) :
      (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))).symm l ∈
        nearLinks R' (cubeIndex (L * n * M) Nc) (X.image (torusCoarse L Nc)) :=
    nearLinks_mono hR _ _ (linkCongr_symm_mem_nearLinks hMN h hl)
  exact IsGaugeCovariant.reblockFamily hG 𝒳 _ _ hdom (gaugeScale L n Nu)
    (fun X _ lam lam' p p₁ h₁ h₂ ↦ ⟨fun l hl ↦ connectionScale_gradient p p₁ lam l
      (h₁ _ (hn X hl)), fun l hl ↦ connectionScale_gradient
        (p.2, p.1) (p₁.2, p₁.1) lam' l (h₂ _ (hn X hl))⟩)
    fun lam ↦ chamberLegScaling_comp_gaugeSubst _ h _ L α e _ lam

end Reblock

section Scaled

variable {L M K' : ℕ} [NeZero L] [NeZero M] [NeZero K']

/-- **The gauge clause of `E_0^* ∈ K_1^{x,ℂ}`** (QED3.tex 31a47c5 l.8656–8664 at level `1`, asked
of `E_0^*` by prop:rgnl-scaled-correction l.12525–12528; the source's argument l.12580–12583: "For
gauges, `Λ_L(c) = L^{1/2} Λ(c/L)` and `(dΛ)_L = dΛ_L`, and the scaled neighborhoods on which the
kernels depend are contained in the stipulated unit neighborhood"), at the step data
(`p = torusCast`, the `L`-blocks, `ℓ = L`, the phases `τ₁` of `P_L`) and every other datum: for
real `λ, λ'` and two connection pairs with `𝒜¹ = 𝒜 - ∇λ`, `𝒞¹ = 𝒞 - ∇λ'` on the bonds within
`R'` steps of a site over `Y`, `G_{λ+λ'} E_0^*(Y; 𝒜¹, 𝒞¹) = E_0^*(Y; 𝒜, 𝒞)` at the level-1 charge
`e_1 = L^{1/2} e_0`, on every domain `dom'` and at every radius `R'`. At `R' = L · L^0` (distance
one at mesh `1/L`) and the level-1 connection domain this is the premise `hgauge` of
`restrictFamily_mem_chamberActivitySpace_of_isAnalyticOn`. The hypotheses are the window
conditions of the level-zero walk expansion (those of `isReadLocal_levelZeroScaledCorrection`),
which hold at the printed data (`isGaugeCovariant_levelZeroScaledCorrection_of_eq_pow`).
Chain: `isGaugeCovariant_levelZeroFluctuationLogarithm` (at radius `0`: the bonds meeting the
polymer), the seam translation `𝒜_L ↦ 𝒜_L + A_χ` (the same on both pairs), and
`isGaugeCovariant_reblockFamily_chamberLegScaling`. -/
theorem isGaugeCovariant_levelZeroScaledCorrection
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (hL : Odd L)
    (hdvd : L ∣ L ^ 0 * M) (hodd : Odd (L ^ 0 * M / L))
    (hN3 : 3 * (L ^ 0 * M) + L ≤ L ^ 0 * (L * (M * K'))) (hsc : 4 * L < L ^ 0 * M) (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (R' : ℕ)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R' (cubeIndex (L * L ^ 0 * M) K')) dom'
      (levelZeroScaledCorrection γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α αχ m' 𝒳 b p₀ wl 𝒴 Λ
        𝒳') := by
  have hE := isGaugeCovariant_levelZeroFluctuationLogarithm (K := L * K') γ w ρ m Γ bL q α hL
    (by ring) hdvd hodd hN3 hsc m' 𝒳 b p₀ wl 𝒴 Λ 0 Set.univ
  unfold levelZeroScaledCorrection
  refine isGaugeCovariant_reblockFamily_chamberLegScaling rfl (Nat.zero_le R') q α 𝒳'
    (dom := Set.univ) (fun _ _ ↦ Set.mem_univ _) fun X lam lam' p _ p₁ _ h₁ h₂ ↦
      hE X lam lam' _ (Set.mem_univ _) _ (Set.mem_univ _) (fun l hl ↦ ?_) h₂
  simp only [Pi.add_apply, h₁ l hl]
  ring

/-- **The gauge clause of `E_0^* ∈ K_1^{x,ℂ}` at the printed data** (the hypotheses of
`isGaugeCovariant_levelZeroScaledCorrection` discharged by `levelZeroWindow_of_eq_pow`): odd
`L ≥ 5`, `M = L^j` with `j ≥ 2` (RNM1's `M = L^m`) and `K' ≥ 4`; the instance `L = 5`, `M = 5²`,
`K' = 13` is `levelZeroWindow_five`. -/
theorem isGaugeCovariant_levelZeroScaledCorrection_of_eq_pow {j : ℕ} (hL : Odd L) (hL5 : 5 ≤ L)
    (hj : 2 ≤ j) (hM : M = L ^ j) (hK' : 4 ≤ K')
    (γ : Fin 3 → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (w : Fin 4 → ℝ) (ρ m : ℝ)
    (Γ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (bL q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    [LinearOrder (ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L * L ^ 0 * (M * K')) (L * L ^ 0 * M) (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2))] (m' : ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * K')))) {κb : Type*} [Fintype κb]
    (b : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (p₀ : ℝ) [Fact (0 < p₀)]
    (wl : ActivityLeg (L ^ 0 * (L * (M * K'))) (L ^ 0 * M) (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℝ)
    [Fact (∀ j, 0 < wl j)]
    [Fact (∀ g, 0 < Sum.elim (fun _ ↦ Real.sqrt 48) wl
      (ofLex g : ((ChamberSite (L ^ 0 * (L * (M * K'))) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2) ⊕ _))]
    (𝒴 Λ 𝒳' : Finset (Finset (Fin 3 → ZMod (L * K')))) (R' : ℕ)
    (dom' : Set ((LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * L ^ 0 * (M * K'))) (Fin 3) → ℂ))) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * q) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R' (cubeIndex (L * L ^ 0 * M) K')) dom'
      (levelZeroScaledCorrection γ w ρ (ZMod.torusCast _)
        (fun x ↦ torusCoarse L (M * K') (torusCoarse (L ^ 0) (L * (M * K')) x)) L m Γ bL
        (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α αχ m' 𝒳 b p₀ wl 𝒴 Λ
        𝒳') :=
  have hw := levelZeroWindow_of_eq_pow hL hL5 hj hM hK'
  isGaugeCovariant_levelZeroScaledCorrection γ w ρ m Γ bL q α αχ hL hw.1 hw.2.1 hw.2.2.1
    hw.2.2.2 m' 𝒳 b p₀ wl 𝒴 Λ 𝒳' R' dom'

/-- **Witness of the hypothesis set of the level-zero gauge chain** (the hypotheses `hL`, `hNK`,
`hdvd`, `hodd`, `hN3`, `hsc` of `isGaugeCovariant_levelZeroFluctuationLogarithm` and
`map_prodMap_gaugeSubst_levelZeroFiniteActivity_of_meets`, hence of
`isGaugeCovariant_levelZeroScaledCorrection`): `L = 5`, `M = 5²`, `K' = 13`, cube side
`s = L^0 M = 25` and `K = L K' = 65` cubes (`levelZeroWindow_five`). -/
theorem levelZeroGaugeWindow_five :
    Odd 5 ∧ 5 ^ 0 * 25 * (5 * 13) = 5 ^ 0 * (5 * (25 * 13)) ∧ 5 ∣ 5 ^ 0 * 25 ∧
      Odd (5 ^ 0 * 25 / 5) ∧ 3 * (5 ^ 0 * 25) + 5 ≤ 5 ^ 0 * (5 * (25 * 13)) ∧
      4 * 5 < 5 ^ 0 * 25 :=
  ⟨by decide, by norm_num, levelZeroWindow_five⟩

end Scaled

end AbelianGauge
