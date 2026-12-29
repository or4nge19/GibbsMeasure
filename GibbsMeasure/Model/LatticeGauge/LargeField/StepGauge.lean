/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TripleSymmetry
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepPotential
public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.OctetLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.GaussianCoefficients
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge

/-!
# The gauge covariance of the step ingredients on triples

`YM3/YM3_main.tex` @5d883a6, Proposition II-147-20 (L43800–43803: the terms of the real progression
are gauge invariant on their cores) and the source's argument for the readings of the regular
companion (L42934–42941). The step output is built from the triple `P = (U, A′, 𝐉)` through the
bare configuration `𝐔 = e^{iη_{k+1} A′} U` (`bareField`, L38770–38772), its block fields, the local
Gaussian data, the normalizer forms, the potentials, the fourth potential and the fluctuation term.

* `bareField_tripleGaugeTransform`: **the bare configuration is covariant**, `𝐔(P^u) = 𝐔(P)^u`
  for every `SU(n)`-valued gauge `u` (`triplePair_tripleGaugeTransform`).
* `stepPair_tripleGaugeTransform`: **the level-`k` pair is covariant**, `p_k(P^u) = p_k(P)^u`
  (`pairGaugeTransform`), the pair at which the local Gaussian data are read (II-38-12).
* `complexLevelAverage_gaugeTransform_unitary`: **the `k`-fold complex average is covariant on its
  domain** (I-3-55 at every step of `𝓜^k`, L1219–1230, with the locality L1194–1199): for a unitary
  gauge `h` of level `m + k` the domain `complexLevelAverageDefined` at `c` is invariant and
  `𝓜^k(U^h)(c) = h_m(c₋) 𝓜^k(U)(c) h_m(c₊)⁻¹`, `h_m` the carrier's restricted gauge
  `levelGaugeN A L N (m + k) h m` (`= h ∘ levelEmbedN`, `levelGaugeN_eq`; one restriction map).
  Its home is `ExtendedBlockAverage/ComplexGauge` (W118's file; move owed).
* `levelBlockField_tripleGaugeTransform`, `stepBlockField_tripleGaugeTransform`: **the block fields
  are covariant** (`V = 𝓜^k 𝐔`, L38770–38772): `V(P^u)(c) = u_k(c₋) V(P)(c) u_k(c₊)⁻¹` on the domain
  of the complex iterate at `c`, `u_k` the restriction of `u` to level `K - k` (`k ≤ K`; on the
  fine torus of the step for `k < K`); `complexLevelAverageDefined_gaugeTransform_unitary_iff`: the
  domain is invariant both ways; `stepBlockField_tripleGaugeTransform_eq`: on the domain at every
  bond, `V(P^u) = V(P)^{u_k}`.
* `oneStepConstraint_stepBlockField_tripleGaugeTransform`: **the one-step chart of the block field
  is covariant**, `f_{V(P^u)}(Ad(u_k) B)(c) = Ad(u_k(c₋)) f_{V(P)}(B)(c)` where `V(P)` and
  `e^{iB} V(P)` lie in `𝒪'_c` (YM3-C's `oneStepConstraint_gaugeTransform`, I-3-55).

Owed (lgt Divergences YM3-STEP-PROGRAMME): the covariance of the local Gaussian data (the regional
forms `regionalFormMatrix` at the pair `p_k(P)^u`, their connected coefficients and strings),
normalizer forms, potentials (in the scalar coordinates, through the adjoint action on the colour
basis), fourth potential and fluctuation term; with the core inclusion (I-93-100, a conclusion of
the tower estimate I-93-99/I-93-83) these give the gauge invariance of Proposition II-147-20.
-/

@[expose] public section

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- **The bare configuration of a gauge-transformed triple** (L38770–38772 with L37132–37136):
`𝐔(P^u) = e^{iη Ad(u)A′} U^u = (e^{iη A′} U)^u` (`triplePair_tripleGaugeTransform`). -/
theorem bareField_tripleGaugeTransform {X : Type*} [AddCommGroup X] (e : ι → X) (L k : ℕ)
    (u : X → Matrix.specialUnitaryGroup n ℂ) (P : Triple ι n X) :
    bareField n L k (tripleGaugeTransform e u P) =
      gaugeTransform LatticeLink.site (LatticeLink.target e)
        (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x)))
        (bareField n L k P) := by
  rw [bareField, bareField, triplePair_tripleGaugeTransform]
  rfl

/-- **The level-`k` pair of a gauge-transformed triple** (II-38-12, L37526–37531, with
L37132–37136): `p_k(P^u) = p_k(P)^u`, the pair of the local Gaussian data (`localGaussian`) of the
step (`triplePair_tripleGaugeTransform`; the rescaling `L^{-d}` of the current commutes with the
conjugation). -/
theorem stepPair_tripleGaugeTransform [Fintype ι] (D : ConstructionData ι n) (k : ℕ) {X : Type*}
    [AddCommGroup X] (e : ι → X) (u : X → Matrix.specialUnitaryGroup n ℂ) (P : Triple ι n X) :
    stepPair D k (tripleGaugeTransform e u P) =
      pairGaugeTransform e (fun x ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (u x)))
        (stepPair D k P) := by
  rw [stepPair, stepPair, triplePair_tripleGaugeTransform]
  refine Prod.ext rfl (funext fun l ↦ ?_)
  simp only [pairAtPreviousLevel, pairGaugeTransform, Pi.smul_apply, Matrix.mul_smul,
    Matrix.smul_mul]

end LatticeGauge.LargeField

namespace LatticeGauge

section Average

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Nontrivial A] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The `k`-fold complex average is gauge covariant on its domain** (YM3 I-3-55, complex part,
L1139–1141 and L1166–1171, at every step of the iterate `𝓜^k`, L1219–1230, with the locality
L1194–1199): for a unitary gauge `h` of the sites of level `m + k`, the domain
`complexLevelAverageDefined` at `c` is invariant and `𝓜^k(U^h)(c) = h_m(c₋) 𝓜^k(U)(c) h_m(c₊)⁻¹`,
`h_m = levelGaugeN A L N (m + k) h m` the restriction of `h` to the iterated block centres of
level `m` (`levelGaugeN_eq`). -/
theorem complexLevelAverage_gaugeTransform_unitary (m : ℕ) : ∀ (k : ℕ)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary A)
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    complexLevelAverageDefined A L N m k U c →
    complexLevelAverageDefined A L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) c ∧
      complexLevelAverage L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) c =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ levelGaugeN A L N (m + k) h m) (complexLevelAverage L N m k U) c
  | 0, h, U, c, _ => by
    refine ⟨trivial, ?_⟩
    have h0 : levelGaugeN A L N (m + 0) h m = h := levelGaugeN_self (K := m) h
    rw [h0]
    rfl
  | k + 1, h, U, c, hdef => by
    obtain ⟨hst, hdef'⟩ := hdef
    have hM : ∀ l ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ fun y ↦ h (torusBlockCenter L (towerSize L N (m + k)) y))
          (complexBlockAverage L (towerSize L N (m + k)) U) l := fun l hl ↦ by
      refine (complexBlockAverage_gaugeTransform_unitary h (hst l hl)).2.trans ?_
      rw [gaugeTransform_apply]
      simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
      rfl
    have hc := complexLevelAverage_congr m k hM
    have ih := complexLevelAverage_gaugeTransform_unitary m k
      (fun y ↦ h (torusBlockCenter L (towerSize L N (m + k)) y)) hdef'
    have hg : levelGaugeN A L N (m + (k + 1)) h m = levelGaugeN A L N (m + k)
        (fun y ↦ h (torusBlockCenter L (towerSize L N (m + k)) y)) m := by
      rw [levelGaugeN, levelGaugeN, dite_eq_left (by omega), dite_eq_left (by omega)]
      exact levelGauge_succ_castSucc (m + k) h ⟨m, by omega⟩
    refine ⟨⟨fun l hl ↦ (complexBlockAverage_gaugeTransform_unitary h (hst l hl)).1,
      hc.2.2 ih.1⟩, ?_⟩
    rw [hg]
    exact hc.1.trans ih.2

/-- **The domain of the `k`-fold complex average is gauge invariant**, both ways
(`complexLevelAverage_gaugeTransform_unitary` at `h` and at `h⁻¹`; the invariance of `𝒪'` in
I-3-55, L1139–1141, along the iterate). -/
theorem complexLevelAverageDefined_gaugeTransform_unitary_iff (m k : ℕ)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary A)
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι} :
    complexLevelAverageDefined A L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) c ↔
      complexLevelAverageDefined A L N m k U c := by
  refine ⟨fun hU ↦ ?_, fun hU ↦ (complexLevelAverage_gaugeTransform_unitary m k h hU).1⟩
  have h1 := (complexLevelAverage_gaugeTransform_unitary m k h⁻¹ hU).1
  have e : (Unitary.toUnits ∘ h⁻¹ : (ι → ZMod (towerSize L N (m + k))) → Aˣ) =
      (Unitary.toUnits ∘ h)⁻¹ := funext fun x ↦ map_inv Unitary.toUnits (h x)
  rwa [e, gaugeTransform_inv_gaugeTransform] at h1

end Average

end LatticeGauge

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section BlockField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]

/-- **The block field of a gauge-transformed triple** (L38770–38772, `V = 𝓜^k 𝐔`; I-3-55 along the
iterate, `complexLevelAverage_gaugeTransform_unitary`): for `k ≤ K` and an `SU(n)` gauge `u` of the
bare torus, at every coarse link `c` of level `K - k` at which the bare field of `P` (read through
`castLink`) is in the domain of the `k`-fold complex average, so is that of `P^u`, and
`V(P^u)(c) = u_k(c₋) V(P)(c) u_k(c₊)⁻¹`, `u_k` the restriction of `u` (read through `castSite`) to
the iterated block centres of level `K - k` (`levelGaugeN`). -/
theorem levelBlockField_tripleGaugeTransform (L N K k : ℕ) [NeZero L] [NeZero N] (hk : k ≤ K)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (P : Triple ι n (BareSite ι L N K)) {c : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι}
    (hc : complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
      (fun l ↦ bareField n L k P (castLink _ _ l)) c) :
    complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ bareField n L k (tripleGaugeTransform (Pi.single · 1) u P) (castLink _ _ l)) c ∧
      levelBlockField n L N K k (tripleGaugeTransform (Pi.single · 1) u P) c =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ levelGaugeN (Matrix n n ℂ) L N (K - k + k)
            (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) (K - k))
          (levelBlockField n L N K k P) c := by
  have hK : towerSize L N (K - k + k) = towerSize L N K := by rw [Nat.sub_add_cancel hk]
  have hbare : (fun l ↦ bareField n L k (tripleGaugeTransform (Pi.single · 1) u P)
      (castLink (towerSize L N (K - k + k)) _ l)) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x)))
        (fun l ↦ bareField n L k P (castLink _ _ l)) := by
    funext l
    rw [bareField_tripleGaugeTransform, gaugeTransform_apply, gaugeTransform_apply]
    simp only [Function.comp_apply, castLink, LatticeLink.target, castSite_add_single_of_eq hK]
  have key := complexLevelAverage_gaugeTransform_unitary (K - k) k
    (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) hc
  rw [← hbare] at key
  exact key

/-- **The block field of the step read on its fine torus is gauge covariant** (`stepBlockField`,
`k < K`): at every bond `l` of the fine torus of the step `k → k + 1` whose cast is in the domain of
the `k`-fold complex average, `V(P^u)(l) = u_k(l₋) V(P)(l) u_k(l₊)⁻¹` with the restricted gauge
`u_k` of `levelBlockField_tripleGaugeTransform` read through `castSite`. -/
theorem stepBlockField_tripleGaugeTransform (L N K k : ℕ) [NeZero L] [NeZero N] (hk : k < K)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (P : Triple ι n (BareSite ι L N K))
    {l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι}
    (hc : complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
      (fun l ↦ bareField n L k P (castLink _ _ l)) (castLink _ (towerSize L N (K - k)) l)) :
    complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ bareField n L k (tripleGaugeTransform (Pi.single · 1) u P) (castLink _ _ l))
        (castLink _ (towerSize L N (K - k)) l) ∧
      stepBlockField n L N K k (tripleGaugeTransform (Pi.single · 1) u P) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (fun x ↦ Unitary.toUnits (levelGaugeN (Matrix n n ℂ) L N (K - k + k)
            (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) (K - k)
              (castSite ι _ (towerSize L N (K - k)) x)))
          (stepBlockField n L N K k P) l := by
  have key := levelBlockField_tripleGaugeTransform L N K k hk.le u P hc
  refine ⟨key.1, ?_⟩
  unfold stepBlockField stepField
  rw [key.2, gaugeTransform_apply, gaugeTransform_apply]
  simp only [Function.comp_apply, castLink, LatticeLink.target, castSite_add_single hk]

/-- **The block field of a gauge-transformed triple on its domain** (`k < K`): when the bare
field of `P` is in the domain of the `k`-fold complex average at the cast of every bond of the
step, the step block field of `P^u` is the gauge transform of that of `P` by the restricted gauge
`u_k ∘ castSite` (`stepBlockField_tripleGaugeTransform` at every bond). -/
theorem stepBlockField_tripleGaugeTransform_eq (L N K k : ℕ) [NeZero L] [NeZero N] (hk : k < K)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (P : Triple ι n (BareSite ι L N K))
    (hc : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ bareField n L k P (castLink _ _ l)) (castLink _ (towerSize L N (K - k)) l)) :
    stepBlockField n L N K k (tripleGaugeTransform (Pi.single · 1) u P) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ fun x ↦ levelGaugeN (Matrix n n ℂ) L N (K - k + k)
          (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) (K - k)
            (castSite ι _ (towerSize L N (K - k)) x))
        (stepBlockField n L N K k P) :=
  funext fun l ↦ (stepBlockField_tripleGaugeTransform L N K k hk u P (hc l)).2

/-- **The one-step chart of the step block field is covariant under gauges of the triple**
(YM3 I-3-55 at the relative average, L31347–31349, at `V = 𝓜^k 𝐔`, L38770–38772): with the
restricted gauge `h = u_k ∘ castSite` of the fine torus of the step, on the domain of the block
field (`hc`) and where `V(P)` and `e^{iB} V(P)` lie in `𝒪'_c`,
`f_{V(P^u)}(Ad(h) B)(c) = Ad(h(c₋)) f_{V(P)}(B)(c)` (YM3-C's `oneStepConstraint_gaugeTransform`). -/
theorem oneStepConstraint_stepBlockField_tripleGaugeTransform (L N K k : ℕ) [NeZero L] [NeZero N]
    (hk : k < K) (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ)
    (P : Triple ι n (BareSite ι L N K))
    (hc : ∀ l : LatticeLink (ι → ZMod (L * towerSize L N (K - (k + 1)))) ι,
      complexLevelAverageDefined (Matrix n n ℂ) L N (K - k) k
        (fun l ↦ bareField n L k P (castLink _ _ l)) (castLink _ (towerSize L N (K - k)) l))
    {B : Form ι n (ι → ZMod (L * towerSize L N (K - (k + 1))))}
    {c : LatticeLink (ι → ZMod (towerSize L N (K - (k + 1)))) ι}
    (hV : stepBlockField n L N K k P ∈ complexBlockAverageDomain (Matrix n n ℂ) L _ c)
    (hBV : expField (fun l ↦ (B l : Matrix n n ℂ)) * stepBlockField n L N K k P ∈
      complexBlockAverageDomain (Matrix n n ℂ) L _ c) :
    oneStepConstraint L _ (stepBlockField n L N K k (tripleGaugeTransform (Pi.single · 1) u P))
        (fun l ↦ tracelessConj n (levelGaugeN (Matrix n n ℂ) L N (K - k + k)
          (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) (K - k)
            (castSite ι _ (towerSize L N (K - k)) l.site) : Matrix n n ℂ) (B l)) c =
      tracelessConj n (levelGaugeN (Matrix n n ℂ) L N (K - k + k)
          (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) (K - k)
            (castSite ι _ (towerSize L N (K - k))
              (torusBlockCenter L (towerSize L N (K - (k + 1))) c.site)) : Matrix n n ℂ)
        (oneStepConstraint L _ (stepBlockField n L N K k P) B c) := by
  rw [stepBlockField_tripleGaugeTransform_eq L N K k hk u P hc]
  exact oneStepConstraint_gaugeTransform (fun x ↦ levelGaugeN (Matrix n n ℂ) L N (K - k + k)
    (fun x ↦ Matrix.specialUnitaryGroup.toUnitary (u (castSite ι _ _ x))) (K - k)
      (castSite ι _ (towerSize L N (K - k)) x)) hV hBV

end BlockField

end LatticeGauge.LargeField
