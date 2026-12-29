/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationField
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFiniteActivityHolomorphy
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedContraction
public import GibbsMeasure.Model.ChamberDirac.LevelZeroCovarianceDomain

/-!
# The level-zero first family and the level-zero finite activity

QED3.tex 31a47c5 at `k = 0`. There is no input activity, no `Ψ` and no substitution
(l.10975–10976, l.11559–11561): the first families are

  `G₁(s, □) = 𝒱_0(Z(s'), □)`,   `G₂ = G₃ = 0`,   `E_{≤3} = Loc G₁`,

with the first-step vertex `𝒱_0` of eq:rg-step-first-vertex (l.10998–11007, `firstVertex` at
site measure `1/48` and the complex link field `e^{iqZ(s')}`), and the finite activity is
eq:rgnl-finite-activity (l.11563–11579) with `G₄ = 0` and `m' = m` (l.11579):

  `F(Y) = Loc (G_{≤3}^W + G₅)(Y)`,   `G_{≤3}^W(s'', X) = E_{≤3}(X; ψ^# + W_0^#(s'', B))`,

`G₅` the contour difference of the mass form `-m ⟨ψ̄, ψ⟩_□` along the shift. The generators are
the level-zero fluctuation generators `W` on the chamber spinors and the activity legs
(`ActivityLeg`: ordinary legs and Hölder pairs; the vertex uses the pairs `(x, x^{(3)})`,
`pairGen`), the shift is `levelZeroFluctuationField`.

## Main definitions

* `levelZeroFirstFamily`: `G₁, G₂, G₃` at `k = 0` (`G₁` on single cubes, zero on the other
  polymers).
* `levelZeroFiniteActivity`: `F(Y)` at `k = 0` — `finiteActivity` with the identity
  substitution, the first families carried to the fluctuation and old generators by `map inr`,
  the shift `ψ^# ↦ ψ^# + W_0^#(s'', 𝒜 + 𝒞)` and the local terms `I(X) = -[X = □] m ⟨ψ̄, ψ⟩_□`
  (`localInteraction` with no input activity).

## Main results

* `differentiable_repr_levelZeroFirstFamily`: the coefficients of `G_i(s, X)` are entire in the
  weakening parameters when the photon field `Z(s')` is (l.11015–11016).
* `differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd`: the coefficients of `F(Y)` are
  holomorphic in the connection pair `(𝒜, 𝒞)` wherever the entries of `Γ_0` at the parameters
  with coordinates `0` or `1` are analytic (the generic form, any data `p, β, ℓ, τ`).
* `levelZeroFiniteActivity_mem_localSubalgebra`: the generator clause of
  prop:rgnl-finite-locality at `k = 0` (l.11585–11586): `F(Y)` has fluctuation generators only at
  the chamber modes over `Y`, for any data (`sc K = N`).
* `exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain`: the analyticity in the
  connection variables of prop:rgnl-finite-locality (l.11589–11590) at `k = 0`, at the source's
  level-zero objects, on `R̃_0^- × 𝔛_0` (the premise on `Γ_0` discharged by
  `exists_analyticOnNhd_levelZeroCovariance_interior` at the reference of each point).

## References

* [NL1] *Nonlinear renormalization step*, now §RGNL of `QED3.tex` (31a47c5), l.10972–11053,
  l.11516–11590.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroActivity

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K'] {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
  {B : Type*} [DecidableEq B] (β : (Fin 3 → ZMod N) → B) (ℓ : ℕ) [NeZero ℓ] (m : ℝ)
  (Γ : Matrix s s ℂ) (bL : ℝ)
  (τ : (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ) →ₗ[ℂ]
    ((Fin 3 → ZMod N) × SignedPerm (Fin 3) → ℂ))
  (q α : ℝ) (L : ℕ)

/-- **The level-zero first families** (QED3.tex 31a47c5 l.11559–11561): at `k = 0`,
`G₁(s, □) = 𝒱_0(Z(s'), □)` — `firstVertex` at the site measure `1/48` (`∫_□ dx = 48⁻¹ ∑`,
l.11009) and the complex link field `e^{iqZ(s')}` of the photon field `Zf` at the photon
parameters `s'`, on the chamber sites over the cube, with the ordinary legs `ψ, ψ̄` and the Hölder
legs `χ, χ̄` of the pairs `(x, x^{(3)})` — and zero on the polymers that are not single cubes
(l.11552); `G₂ = G₃ = 0`. -/
def levelZeroFirstFamily [LinearOrder (ActivityLeg N sc s)]
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    Fin 3 → Finset (Fin 3 → ZMod K) →
      ((((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :=
  ![fun X σ ↦ if X.card = 1 then
      firstVertex p γ w ρ (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) (1 / 48)
        (expLinkC q fun c ↦ Zf (fun i ↦ σ (.inl i)) (LatticeLink.equivCubicalCell.symm c))
        {x | cubeIndex sc K x.1 ∈ X}
    else 0,
    fun _ _ ↦ 0, fun _ _ ↦ 0]

/-- **The level-zero finite activity** `F(Y; 𝒜, 𝒞)` (eq:rgnl-finite-activity, QED3.tex 31a47c5
l.11563–11579, at `k = 0`): `finiteActivity` with the identity substitution (no `Ψ`, l.11559),
the level-zero first families carried to the fluctuation and old generators by `map inr`, the
second localization over the fermion cubes with the shift
`ψ^# ↦ ψ^# + W_0^#(s'', 𝒜 + 𝒞)`, `ψ̄^# ↦ ψ̄^# + W̄_0^#(s'', 𝒜 + 𝒞)` (`levelZeroFluctuationField`)
and the local terms `I(X) = -[X = □] m' ⟨ψ̄, ψ⟩_□` at the site measure `1/48` (no input activity,
so `G₄ = 0`; `m' = m`, l.11579). -/
def levelZeroFiniteActivity [LinearOrder (ActivityLeg N sc s)] (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    ExteriorAlgebra ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) × (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)) :=
  finiteActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
    (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
    (fun i X t ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
      (levelZeroFirstFamily γ w ρ p q Zf i X t))
    𝒳 (fun X ↦ X) (fun X P ↦ X ∪ P)
    (fun s'' ↦ (fluctuationShift (pairMap
      (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) s'')
      (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) s''))).toLinearMap)
    (fun X ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)) Y

/-- **The level-zero first families are entire in the weakening parameters** (QED3.tex 31a47c5
l.11015–11016, "its coefficients are entire functions of `Z`"): when the photon field `Z(s')` is
entire in the photon parameters, every coefficient of `G_i(s, X)` is entire in `s`
(`differentiableOn_repr_firstVertex` at the nowhere-zero phases `e^{±iqZ(s')}`). -/
theorem differentiable_repr_levelZeroFirstFamily [LinearOrder (ActivityLeg N sc s)]
    {Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ} (hZ : Differentiable ℂ Zf) (i : Fin 3)
    (X : Finset (Fin 3 → ZMod K)) (S : Finset (ActivityLeg N sc s ×ₗ Fin 2)) :
    Differentiable ℂ fun σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ ↦
      (Pi.basisFun ℂ (ActivityLeg N sc s ×ₗ Fin 2)).ExteriorAlgebra.repr
        (levelZeroFirstFamily γ w ρ p q Zf i X σ) S := by
  have hZc : ∀ l : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1, DifferentiableOn ℂ
      (fun σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ ↦
        expLinkC q (fun c ↦ Zf (fun i ↦ σ (.inl i)) (LatticeLink.equivCubicalCell.symm c)) l)
      Set.univ := by
    intro l
    have h0 : Differentiable ℂ
        fun σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ ↦
          Zf (fun i ↦ σ (.inl i)) :=
      hZ.comp (differentiable_pi.2 fun i ↦ differentiable_apply _)
    have h1 : Differentiable ℂ
        fun σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ ↦
          Zf (fun i ↦ σ (.inl i)) (LatticeLink.equivCubicalCell.symm l) :=
      differentiable_pi.1 h0 _
    exact ((h1.const_mul (Complex.I * q)).cexp).differentiableOn
  rw [← differentiableOn_univ]
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero, hX, ↓reduceIte]
      exact differentiableOn_repr_firstVertex p γ w ρ _ _ _ _
        (fun x ↦ differentiableOn_bondPhaseC
          (z := fun σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ ↦
            expLinkC q fun c ↦ Zf (fun i ↦ σ (.inl i)) (LatticeLink.equivCubicalCell.symm c)) p hZc
          (fun e _ l ↦ expLinkC_ne_zero q _ l) x _) _ _ S
    · simp [levelZeroFirstFamily, hX]
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

/-- **`F(Y)` at level zero is holomorphic in the connection pair** (the generic form, at any
level-zero data `p, β, ℓ, τ`, of the analyticity in the connection variables of
prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590, at `k = 0`;
`differentiableOn_repr_finiteActivity`): the substitution is the identity, the first families and
the local terms do not read the connection, so on a set `Ω` of pairs `ζ = (𝒜, 𝒞)` whose total
connection has its cell connection in `W`, every coefficient of `F(Y; ζ)` in any basis `bF` is
holomorphic on `Ω` when the entries of `Γ_0(t)` at the link field `e^{iqA'}` and the phases
`e^{iqτA'}` are analytic on `W` for the parameters `t` with coordinates `0` or `1` (`hCov`). At the
source's level-zero objects `hCov` holds on the interior of the reference ball of each point of
`R̃_0^- × 𝔛_0` (`exists_analyticOnNhd_levelZeroCovariance_interior`), and the statement there is
`exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain`. -/
theorem differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd
    [LinearOrder (ActivityLeg N sc s)] [LinearOrder (ChamberSite N × s)] {I : Type*} [Finite I]
    [LinearOrder I]
    (bF : Module.Basis I ℂ (((ChamberSite N × s) ×ₗ Fin 2 → ℂ) ×
      (ActivityLeg N sc s ×ₗ Fin 2 → ℂ))) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K))) {W : Set (CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)}
    (hCov : ∀ t : (Fin 3 → ZMod K) → ℂ, (∀ c, t c = 0 ∨ t c = 1) →
      ∀ y y' : ChamberSite N × s, AnalyticOnNhd ℂ (fun A' ↦ levelZeroCovariance γ w ρ p β ℓ
        (m + ρ / 2 * ∑ i, w i) Γ bL sc (expLinkC q A') (expPhaseC q τ A') cubeNeighbours t y y')
        W)
    {Ω : Set ((LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))}
    (hΩ : ∀ ζ ∈ Ω, (fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ∈ W)
    (Y : Finset (Fin 3 → ZMod K)) (S : Finset I) :
    DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
      (levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y) S) Ω := by
  have hsh : ∀ t : (Fin 3 → ZMod K) → ℂ, (∀ c, t c = 0 ∨ t c = 1) →
      ∀ T S : Finset I, DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
        ((fluctuationShift (pairMap
          (levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) t)
          (barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) t))).toLinearMap
            (bF.ExteriorAlgebra T)) S) Ω := fun t ht T S ↦
    differentiableOn_repr_fluctuationShift_levelZeroFluctuationField_of_analyticOnNhd γ w ρ p β
      ℓ m Γ bL τ q α L t (hCov t ht) bF hΩ T S
  unfold levelZeroFiniteActivity
  exact differentiableOn_repr_finiteActivity bF 𝒳 _ _ (sub := fun _ _ ↦ LinearMap.id)
    (fun _ _ _ ↦ differentiableOn_const _)
    (G := fun _ i X t ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
      (levelZeroFirstFamily γ w ρ p q Zf i X t))
    (fun _ _ _ _ _ _ ↦ differentiableOn_const _) 𝒳 _ _ hsh
    (Iℓ := fun _ X ↦ map (LinearMap.inr ℂ ((ChamberSite N × s) ×ₗ Fin 2 → ℂ) _)
      (localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X))
    (fun _ _ _ ↦ differentiableOn_const _) Y S

/-- **The fluctuation generators of the level-zero `F(Y)` lie over `Y`** (QED3.tex 31a47c5
prop:rgnl-finite-locality, l.11585–11586, "has fluctuation generators only at unit indices in
`Y`", at `k = 0`; the `k = 0` form of `chamberFiniteActivity_mem_localSubalgebra`; the premise
`hloc` of `liftContinuous_mem_fieldLocal` for the level-zero local terms): at `k = 0` the
fluctuation generators are the chamber spinors (l.10989–10995, l.8052–8053; l.13075–13076 in the
cover lemma), and on the `M`-cubes `(ℤ/K)³` of the
second localization, `sc K = N`, `F(Y; 𝒜, 𝒞)` lies in the local subalgebra of the chamber modes
whose cube `cubeIndex sc K` is in `Y`, for every photon field `Zf`, polymer set `𝒳`, mass `m'`
and connection pair. The columns of `W_0^#(s'', B)`, `W̄_0^#(s'', B)` at parameters vanishing off
`Y` have no modes off `Y` at any leg (`levelZeroFluctuationField_apply_eq_zero`,
`barLevelZeroFluctuationField_apply_eq_zero`), so no locality of the first activity or of the mass
form is used (`localize_secondFamily_mem_localSubalgebra` with every leg). -/
theorem levelZeroFiniteActivity_mem_localSubalgebra [LinearOrder (ActivityLeg N sc s)]
    [LinearOrder (ChamberSite N × s)] (hn : sc * K = N) (hsc : 0 < sc) (m' : ℂ)
    (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    levelZeroFiniteActivity γ w ρ p β ℓ m Γ bL τ q α L m' Zf 𝒳 ζ Y ∈
      localSubalgebra (N := ActivityLeg N sc s ×ₗ Fin 2 → ℂ)
        (WeightedEven.modesOf (fun v : ChamberSite N × s ↦ cubeIndex sc K v.1.1) Y) := by
  have htop : ∀ (_ : DecidableEq (ActivityLeg N sc s ×ₗ Fin 2))
      (x : ExteriorAlgebra ℂ (ActivityLeg N sc s ×ₗ Fin 2 → ℂ)),
      x ∈ Algebra.adjoin ℂ (ι ℂ '' {v | ∃ g ∈ (Set.univ : Set (ActivityLeg N sc s)), ∃ b,
        v = Pi.single (toLex (g, b)) 1}) := by
    intro _ x
    have hx : x ∈ Algebra.adjoin ℂ (Set.range (ι ℂ)) := by
      rw [CliffordAlgebra.adjoin_range_ι]; trivial
    refine Algebra.adjoin_le ?_ hx
    rintro _ ⟨v, rfl⟩
    rw [← (Pi.basisFun ℂ _).sum_repr v, map_sum]
    refine Subalgebra.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, Pi.basisFun_apply]
    refine Subalgebra.smul_mem _ (Algebra.subset_adjoin ?_) _
    exact ⟨_, ⟨(ofLex j).1, Set.mem_univ _, (ofLex j).2, rfl⟩, rfl⟩
  convert localize_secondFamily_mem_localSubalgebra 𝒳
    (fun t ↦ levelZeroFluctuationField γ w ρ p β ℓ m Γ bL τ q α L (ζ.1 + ζ.2) t)
    (fun t ↦ barLevelZeroFluctuationField (s := s) (sc := sc) q α L (ζ.1 + ζ.2) t)
    (fun X ↦ firstActivity 𝒳 (fun X ↦ ({c | Polymer.weakeningCells L c ⊆ X} : Finset _))
      (fun X P ↦ X ∪ P.biUnion (Polymer.weakeningCells L)) (fun _ ↦ LinearMap.id)
      (levelZeroFirstFamily (sc := sc) γ w ρ p q Zf) X)
    (fun X ↦ localInteraction (fun x : ChamberSite N ↦ cubeIndex sc K x.1)
      (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc s ×ₗ Fin 2))
      (fun a ↦ toLex (Sum.inl a, 1)) (1 / 48) m' 0 X)
    (fun v : ChamberSite N × s ↦ cubeIndex sc K v.1.1) (fun _ ↦ Set.univ) Y
    (fun _ _ _ ↦ htop _ _) (fun _ _ _ ↦ htop _ _) ?_ using 3
  · rw [levelZeroFiniteActivity, finiteActivity]
    congr 2
    funext X
    simp only [firstActivity, map_sum, Localization.map_localize, LinearMap.id_apply]
  · intro t ht g _ v hv
    exact ⟨levelZeroFluctuationField_apply_eq_zero γ w ρ p β ℓ m Γ bL τ q α L hn hsc _ Y t ht v hv
      g, barLevelZeroFluctuationField_apply_eq_zero q α L _ Y t ht v hv g⟩

end LevelZeroActivity

section LevelZeroActivityDomain

open EuclideanSpace

/-- **`F(Y)` at level zero is holomorphic on `R̃_0^- × 𝔛_0`** (the analyticity in the connection
variables of prop:rgnl-finite-locality, QED3.tex 31a47c5 l.11589–11590, at `k = 0`, at the
source's level-zero objects): on the torus `(ℤ/L N')³` (written `L^0 L N'`) with the link field
`e^{i q A}`, the `L`-blocks `torusCoarse L N'`, the phases `e^{i q τ₁ A}` of `P_L` (`nestedPhaseMap`
at depth one with `torusLift`) and the block side `ℓ = L`, there are constants `G₀`, `C_V`, `C_C`
(those of `exists_analyticOnNhd_levelZeroCovariance_interior` in dimension three, uniform in
`γ₅`) such that for every `γ₅`, cube side `s_c` with `2⁵ C_C G₀ ≤ s_c`, reference bounds
`θ₀ ≥ e^{-3/4+ε}`, `θ₁ ≥ e^{-3/4+ε} + e^{-1+2ε} + e^{-3/4+4ε}/4` with `2 |q| 3 L θ₁ ≤ 1` and
`C_V |q| 3 L (θ₀ + 2 θ₁) G₀ ≤ 1/2`, and enlarged cubes of radius `R ≥ 3 s_c / 2 + 3 L + 2`, every
coefficient of `F(Y; 𝒜, 𝒞)` in any basis `bF` is holomorphic on `R̃_0^- × 𝔛_0`. Near each
`ζ₀ = (𝒜₀, 𝒞₀)` the cell connection of `𝒜 + 𝒞` stays in the interior of the reference ball of
`ζ₀` (`exists_firstFamilies_reference` at `n = L^0`, `mem_interior_of_isLocallyRegular`), where
the entries of `Γ_0(t)` are analytic (`exists_analyticOnNhd_levelZeroCovariance_interior`); this
discharges `hCov` of `differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd`. -/
theorem exists_differentiableOn_repr_levelZeroFiniteActivity_splitGaugeDomain {s : Type*}
    [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L : ℕ) [NeZero L] (hL : Odd L) {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ CV, 0 ≤ CV ∧ ∃ CC, 0 ≤ CC ∧
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 → (∀ μ, Γ * γ μ * Γ = -γ μ) →
      ∀ (N' : ℕ) [NeZero N'] (m : ℝ), 0 ≤ m →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
      3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc → (2 : ℝ) ^ 5 * CC * G₀ ≤ sc →
      ∀ (q e ε θ R θ₀ θ₁ : ℝ) (M : ℕ), 0 < e → 1 < contourRadius₁ e ε → 0 ≤ θ → 0 < M →
      3 * sc / 2 + 3 * L + 2 ≤ R → e ^ (-3 / 4 + ε) ≤ θ₀ →
      e ^ (-3 / 4 + ε) + e ^ (-1 + 2 * ε) + e ^ (-3 / 4 + 4 * ε) / 4 ≤ θ₁ →
      2 * |q| * (3 * L * θ₁) ≤ 1 → CV * (|q| * (3 * L * (θ₀ + 2 * θ₁))) * G₀ ≤ 1 / 2 →
      ∀ (α : ℝ) {K' : ℕ} [NeZero K'] [LinearOrder (ActivityLeg (L ^ 0 * (L * N')) sc s)]
        [LinearOrder (ChamberSite (L ^ 0 * (L * N')) × s)] {I : Type*} [Finite I] [LinearOrder I]
        (bF : Module.Basis I ℂ (((ChamberSite (L ^ 0 * (L * N')) × s) ×ₗ Fin 2 → ℂ) ×
          (ActivityLeg (L ^ 0 * (L * N')) sc s ×ₗ Fin 2 → ℂ))) (m' : ℂ)
        (Zf : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
          LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ)
        (𝒳 : Finset (Finset (Fin 3 → ZMod K))) (Y : Finset (Fin 3 → ZMod K)) (S : Finset I),
      DifferentiableOn ℂ (fun ζ ↦ bF.ExteriorAlgebra.repr
        (levelZeroFiniteActivity γ w ρ (ZMod.torusCast _)
          (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
          (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L m' Zf 𝒳 ζ Y) S)
        (splitGaugeDomain (L ^ 0) (L * N') M R θ ((1 - e ^ ε) * connectionThreshold e ε 1)
          ((1 - e ^ ε) * connectionThreshold e ε 2) ((1 - e ^ ε) * connectionThreshold e ε 3)
          (connectionThreshold e ε 1) (connectionThreshold e ε 2) (connectionThreshold e ε 3) ×ˢ
          differenceDomain (L ^ 0) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) := by
  obtain ⟨G₀, hG₀, CV, hCV, CC, hCC, H⟩ :=
    exists_analyticOnNhd_levelZeroCovariance_interior γ w ρ (by norm_num) hγ hγγ hρ hw0 L hL hbL
  refine ⟨G₀, hG₀, CV, hCV, CC, hCC, fun Γ hΓ hΓΓ hanti N' _ m hm sc K _ hNK hdvd hodd hN3 hsc
    hMc q e ε θ R θ₀ θ₁ M he hr₁ hθ hM hR hθ₀n hθ₁n hqθ hsmall α K' _ _ _ I _ _ bF m' Zf 𝒳 Y S ↦
    ?_⟩
  have hn1 : ((L ^ 0 : ℕ) : ℝ) = 1 := by rw [pow_zero, Nat.cast_one]
  have h3 : ((2 : ℕ) : ℝ) + 1 = 3 := by norm_num
  have hβ : IsTorusBlocks L fun x : Fin 3 → ZMod (L ^ 0 * (L * N')) ↦
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) := by
    have h := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) (L ^ 0) L N'
    rwa [show L * L ^ 0 = L by rw [pow_zero, mul_one]] at h
  have hb : ∀ x : Fin 3 → ZMod (L ^ 0 * (L * N')), blockIndex L (ZMod.torusLift x) =
      ZMod.torusLift (torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) := fun x ↦ by
    have h := blockIndex_pow_succ_torusLift (L := L) (N' := N') 0 x
    rwa [zero_add, pow_one] at h
  have hc : ∀ z : Fin 3 → ℤ, torusCoarse L N' (torusCoarse (L ^ 0) (L * N')
      (ZMod.torusCast (L ^ 0 * (L * N')) z)) = ZMod.torusCast N' (blockIndex L z) := fun z ↦ by
    have h := torusCoarse_torusCoarse_torusCast (L := L) (N' := N') 0 z
    rwa [zero_add, pow_one] at h
  have hp : ∀ μ : Fin 3,
      ZMod.torusCast (L ^ 0 * (L * N')) (Pi.single μ 1 : Fin 3 → ℤ) = Pi.single μ 1 :=
    fun μ ↦ ZMod.torusCast_single _ μ
  have hθ₀ : 0 ≤ θ₀ := (Real.rpow_pos_of_pos he _).le.trans hθ₀n
  have hβp := fun x ↦ hβ.exists_photonCube (NeZero.pos L) hp x
  have he2 : 0 < e ^ (-ε / 2) / 2 := div_pos (Real.rpow_pos_of_pos he _) two_pos
  intro ζ₀ hζ₀
  refine (exists_firstFamilies_reference (n := L ^ 0) (Nc := L * N') (K := K) (L := L) he
    (isSplitGaugeRegular_of_mem_splitGaugeDomain hζ₀.1) hM hNK
      (by rw [hn1, div_one, mul_one]; linarith) _ hp).elim
      fun A₀ h ↦ h.elim fun ν h ↦ h.elim fun θ₀' h ↦ h.elim fun θ₁' h ↦ ?_
  have hθ₀le : θ₀' ≤ θ₀ := by
    have h' := h.2.2.1
    rw [hn1, mul_one] at h'
    exact h'.trans hθ₀n
  have hθ₁le : θ₁' ≤ θ₁ := by
    have h' := h.2.2.2.1
    rw [hn1, mul_one] at h'
    exact h'.trans hθ₁n
  have hA₀ : ∀ k x μ, (∃ x', torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x') =
      torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x) ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
      |A₀ (linkEquiv (x, μ)) - (ν k (x + ZMod.torusCast _ (Pi.single μ 1)) - ν k x)| ≤ θ₀ :=
    fun k x μ ⟨x', hx, hx'⟩ ↦ (h.2.1 k x μ ⟨x', (torusDist_le_of_block_eq hp hβp hx.symm).trans_eq
      (by push_cast; ring), hx'⟩).trans hθ₀le
  have hAn := H Γ hΓ hΓΓ hanti (L ^ 0 * (L * N')) (ZMod.torusCast _) hp _ hβ m hm sc K hNK hdvd
    hodd hN3 hsc hMc q ZMod.torusLift (ZMod.torusCast_torusLift _)
    (fun x x' hxx ↦ by rw [hb, hb]; exact congrArg ZMod.torusLift hxx)
    (fun z x hzx ↦ by rw [hc, hzx, hb, ZMod.torusCast_torusLift]) A₀ ν θ₀ θ₁ hθ₀ hA₀
    (by rw [h3]; exact hqθ) (by rw [h3]; exact hsmall) (Fin 3 → ZMod K) cubeNeighbours
  have hW0 := LatticeGauge.Abelian.mem_interior_of_isLocallyRegular
    (A₀ := fun c ↦ (A₀ c : ℂ)) hr₁
    (fun Z hZ' t' ht' c ↦
      (h.2.2.2.2 (isDifferenceBounded_of_mem_differenceDomain hζ₀.2) hZ' t' ht' c).trans hθ₁le)
    (isLocallyRegular_zero he2.le he2.le he2.le) hθ he2 he2 he2
  rw [add_zero] at hW0
  have hc₀ : Continuous fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ↦
        fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c) :=
    continuous_pi fun c ↦ (continuous_apply _).comp (continuous_fst.add continuous_snd)
  have hΩ := (isOpen_interior (s := {A' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 →
      ℂ | ∀ l, ‖A' l - A₀ l‖ ≤ θ₁})).preimage hc₀
  have hD := differentiableOn_repr_levelZeroFiniteActivity_of_analyticOnNhd γ w ρ
    (ZMod.torusCast _) (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L m Γ bL
    (nestedPhaseMap (ZMod.torusCast _) L 1 ZMod.torusLift) q α L bF m' Zf 𝒳
    (fun t _ y y' ↦ hAn t y y')
    (Ω := (fun ζ : (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ) ↦
        fun c ↦ (ζ.1 + ζ.2) (LatticeLink.equivCubicalCell.symm c)) ⁻¹'
      interior {A' : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ |
        ∀ l, ‖A' l - A₀ l‖ ≤ θ₁}) (fun ζ hζ ↦ hζ) Y S
  exact (hD.differentiableAt (hΩ.mem_nhds hW0)).differentiableWithinAt

end LevelZeroActivityDomain

end AbelianGauge
