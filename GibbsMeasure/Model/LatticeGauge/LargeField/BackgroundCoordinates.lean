/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.InverseDatumTwist
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.NonlinearResponse
public import GibbsMeasure.Model.LatticeGauge.GaugeTransform
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.WeightedWilson

/-!
# The coordinates of the canonical critical background

`YM3/YM3_main.tex` @5d883a6 (YM3), Theorem I-58-22 (L30228–30322): the continuation `Φ_{V₀}` of
the axial critical representative has the form `Φ_{V₀}(B) = (e^{iηA(B)} U₀)^{h(B)}`, `U₀ = U°(0)`,
with a multiplier `λ(B)` such that
`𝖱_𝗆 Dᵀ A = 0`, `𝒬(A) = B♮`, `F'(A) = 𝒬'(A)ᵀ λ(B)` (L30285–30294), in the normalisation of
`sec:critical-response` (I-88-94, L27793–27796: `𝒬(T) = B'`, `𝖱 Dᵀ T = 0`,
`F'(T) = (Q + 𝖢'_T)ᵀ λ`): the bare spacing `η = ξ = L^{-K}`, bare pairings with weight `ξ^d`
(YM3's `ξ³`), dimensionless rows with weight `ξ_c⁻¹` (I-86-6), `D`, `Dᵀ`, `𝖱` at the reference
`U₀` (L30302).

* `accumulatedFactor` `v_k[𝐔; a]`: the accumulated factors of the straightened iterates
  (L28044–28049, `v_0 = 1`, `v_{j+1} = v_j 𝗏(W_j, a_j)`; the mean chart's `v_j[A]`, L24280);
* `axialReference` `U₀`: the axial critical representative at `B = 0` (L30275), as units;
  over the trivial datum it is flat (`axialReference_one`, `U°(1) = 1`);
* `rowConstraint` `𝒬(A)`: the dimensionless straightened average, `ξ_c` times the physical
  constraint (`Q_pr = 𝗆⁻¹ Q`, L32809);
* `nodeFactor` `v_q[U₀; ηA](y)`: the accumulated factor at a top `y` (I-82-16, L39663);
* `regionActionGradient` `F'(A)`: the gradient of the region action `F` for the bare pairing
  (`regionActionGradientIn` at an ambient region);
* `IsBackgroundCoordinates`: the conditions of Theorem I-58-22 on `(A, h, λ)` at `B`, with the node
  normalisation of Lemma I-82-15 (I-82-16: `h(y) v_q[U₀; ηA](y) = I` at the tops), `A` and `h - I`
  in the ball of radius `r`; `backgroundCoordinatesDefined` (exactly one such triple) and
  `backgroundCoordinates` (that triple; `(0, 1, 0)` off the domain).

Its first coordinate is YM3's canonical potential `𝓗_{𝐁♭,V₀}(B)` of Lemma I-82-15 (L39654–39665)
and its second the gauge `u_B`: the proof of I-82-15 takes "the potential in the proof of
I-58-22" (L39683–39686) and its axial gauge factor at a top is `v_q⁻¹` (L39686–39687), so I-58-22's
`A` and I-82-15's `𝓗` are one object (`backgroundCoordinates_spec`). The normalisation fixes the
residual gauge at the tops: "the fixed-point uniqueness and the gauge normalization give
uniqueness of the pair near zero" (L39689–39690). Without it a constant gauge commuting with `U₀`
and `B♮` (every constant one at `V₀ = 1`, `B = 0`) gives a second triple.

The source asserts the existence of holomorphic `A, h, λ` with these properties; it does not print
a uniqueness radius. The radius `r` is an explicit argument (as `aorb`, `rG`); the theorem's bounds
put `(A(B), h(B))` in the ball once `K_G(ρ) sup|B| < r`. The gauge `h` lives on the sites of `Ω₀`
(the end points of the inner bonds on which `Φ_{V₀}` is compared); a top is read at its bare block
centre (`levelEmbedN`, the centred scheme). Witness: `backgroundCoordinatesDefined_of_eq_empty`.

At the flat field (`U₀ = 1`, `axialCritical_one`, `axialReference_one`): `v_q[1; 0] = 1`
(`nodeFactor_one_zero`), `𝒬(0) = 0` (`rowConstraint_one_zero`), `F'(0) = 0`
(`regionActionGradientIn_one_zero`), `Φ_1(0) = 1` (`backgroundContinuation_one_zero`); hence on the
domain at `B = 0` over `V₀ = 1` the coordinates are `(0, 1, 0)` (`backgroundCoordinates_one_zero`,
the vanishing at zero of I-82-15 at the octet datum, reduced to the domain).
NOT here (lgt Divergences YM3-CRITICAL-BACKGROUND): Theorem I-58-22 (the existence of the
continuation and of the triple, and the uniqueness of the triple in a ball, i.e. the domain), and
Lemma I-82-15's holomorphy, reality at real data, vanishing at zero for `V₀ ≠ 1` and (I-93-47).
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge.LargeField

section Accumulated

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L N : ℕ)

/-- **The accumulated factors** of the straightened iterates (YM3 L28044–28049; the accumulated
factors `v_j[A]` of the mean chart, I-39-36 L24280, L24657) from level `m + k` to level `m`:
`v_0 = 1`, `v_{j+1}(y) = v_j(y) 𝗏(W_j, a_j)(y)`, `W_j = 𝓜^j 𝐔`, `a_{j+1} = 𝒬¹(W_j, a_j)`
(`straighteningVertex`, `straighteningStep`); a site `y` of level `m` is read at a finer level at
its iterated block centre (`levelEmbedN`, the centred scheme). The finest step first, as
`straightenedIterate`: `v_{k+1}[𝐔; a](y) = 𝗏(𝐔, a)(ŷ) v_k[𝓜𝐔; 𝒬¹(𝐔, a)](y)`. -/
noncomputable def accumulatedFactor (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) →
      Form ι n (ι → ZMod (towerSize L N (m + k))) → (ι → ZMod (towerSize L N m)) →
        (Matrix n n ℂ)ˣ
  | 0 => fun _ _ _ ↦ 1
  | k + 1 => fun U a y ↦
      straighteningVertex L (towerSize L N (m + k)) U a (levelEmbedN L N (m + k) m y) *
        accumulatedFactor m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (straighteningStep L (towerSize L N (m + k)) U a) y

/-- **Witness: the accumulated factors of `a = 0` at the flat field are `1`.** -/
theorem accumulatedFactor_one_zero (m : ℕ) : ∀ (k : ℕ) (y : ι → ZMod (towerSize L N m)),
    accumulatedFactor (n := n) L N m k
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) 0 y = 1
  | 0, _ => rfl
  | k + 1, y => by
    change straighteningVertex L (towerSize L N (m + k))
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) 0
          (levelEmbedN L N (m + k) m y) *
      accumulatedFactor L N m k
        (complexBlockAverage L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ))
        (straighteningStep L (towerSize L N (m + k))
          (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ) 0) y = 1
    rw [complexBlockAverage_one_eq, straighteningStep_one_zero, straighteningVertex_one_zero,
      accumulatedFactor_one_zero m k y, one_mul]

end Accumulated

section Coordinates

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
variable (L N K : ℕ) [NeZero L] [NeZero N]

/-- **The reference configuration** `U₀ = U°(0)` (YM3 L30275) as a configuration of units. -/
noncomputable def axialReference (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) :
    LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ :=
  fun l ↦ Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary
    (axialCritical L N K o Ω A aorb V₀ l))

/-- **Over the trivial datum the axial representative is flat**, `U°(1) = 1`, for one-step maps
fixing the flat field (the actual averages do, `torusSpecialUnitaryBlockAverageMap_one`) and
`a_orb > 0`: the flat field satisfies the defining conditions over `1` (it is critical over its
own reduced datum, which is `1`), hence is the unique solution on the domain, and the value off
it. -/
theorem axialCritical_one [Nonempty n] (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) : axialCritical L N K o Ω A aorb 1 = 1 := by
  have h1 : IsAxialCritical L N K o Ω A aorb 1 1 := by
    refine ⟨fun _ _ ↦ rfl, ?_, one_mem_regularCriticalDomain _ haorb,
      isFreeNodeAxial_self o _ _ A 1⟩
    have hV : (fun i (b : ↥(reducedRows L N K Ω i)) ↦
        (1 : RealDatum n (reducedRows L N K Ω)) ⟨i, b⟩) = fun i (b : ↥(reducedRows L N K Ω i)) ↦
          finestAverage L N i (1 : LevelField ι n L N K) b.1 A := by
      funext i b
      exact (finestAverage_one_of_map_one hA i b.1).symm
    rw [hV]
    exact one_mem_reducedCriticalSet _ A
  by_cases h : axialCriticalDefined L N K o Ω A aorb 1
  · exact (eq_axialCritical h h1).symm
  · exact axialCritical_of_not h

/-- **Over the trivial datum the reference is flat**, `U°(1) = 1` (YM3's octet maps
`ℍ_q = 𝓗_{𝐁^□_q,1}`, L40611, are exponentiated without a reference, L40711–40714), for one-step
maps fixing the flat field and `a_orb > 0` (`axialCritical_one`). -/
theorem axialReference_one [Nonempty n] (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) : axialReference L N K o Ω A aorb 1 = 1 := by
  funext l
  simp [axialReference, axialCritical_one L N K o Ω hA haorb]

/-- **The dimensionless straightened average** `𝒬(A)` (YM3 I-88-94, I-58-22): at a row `c`,
`ξ_c` times the physical constraint, i.e. the straightened iterate of `ξ A` at `c`
(`Q_pr = 𝗆⁻¹ Q`, L32809). -/
noncomputable def rowConstraint (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n := fun c ↦
  ((levelSpacing L c.1 : ℝ) : ℂ) • physicalConstraint L N K Ω U A c

/-- **The node factor** `v_q[𝐔; ηA](y)` (YM3 I-82-16, L39663; `v[A](y) = v_n(y)` for `y ∈ Λ_n`,
L28048): at a top `y` of level `i` (YM3's `Λ_{K-i}`), the accumulated factor of the straightened
iterates from the bare level `K` to `i` of the zero extension of `ξ A` (the iterate read by
`physicalConstraint`). -/
noncomputable def nodeFactor (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    TopIndex ι L N K Ω → (Matrix n n ℂ)ˣ := fun y ↦
  accumulatedFactor L N y.1 (K - y.1)
    (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2))) U)
    (cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s))
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2)))
      (((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A)) y.2.1

/-- **The gradient of the region action in an ambient region** `F'(A)` (YM3 I-88-94, I-58-22,
L32906–32907): the field with `(F'(A), δ)_ξ = dF(A)[δ]` for the bare pairing of weight `ξ^d`
(`weightedPairing_pairingDual`), `F(A) = ξ⁻¹ ∑_{p ⊂ amb} a_p(e^{iξA} 𝐔)` (`regionActionIn`); the
localized response maps use the local region `amb = W` (`localResponseMaps`). -/
noncomputable def regionActionGradientIn (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n :=
  pairingDual (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
    (fderiv ℂ (regionActionIn L N K Ω amb U) A).toLinearMap

/-- **The gradient of the region action** `F'(A)` (YM3 I-88-94, I-58-22): `regionActionGradientIn`
at the ambient region `Ω₀` (the region action `regionAction`). -/
noncomputable def regionActionGradient (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n :=
  regionActionGradientIn L N K Ω (Ω 0) U A

variable (ι n) in
/-- The coordinate triples `(A, h, λ)`: a bond field on the inner bonds of `Ω₀`, a complex gauge on
the sites of `Ω₀` and a row field. -/
abbrev CoordinateTriple (Ω : ℕ → Finset (BareSite ι L N K)) : Type _ :=
  (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) × (↥(Ω 0) → (Matrix n n ℂ)ˣ) ×
    RowField n (reducedRows L N K Ω)

/-- **The background system at the reference** `U₀` (its `𝖱`, `D`, `Dᵀ` do not read the current,
taken `0`). -/
noncomputable def referenceSystem (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) :
    BackgroundSystem n ↥(Ω 0) ↥(innerBonds (Pi.single · 1) (Ω 0)) (TopIndex ι L N K Ω)
      (RowIndex (reducedRows L N K Ω)) :=
  backgroundSystem L N K Ω (axialReference L N K o Ω A aorb V₀, 0)

/-- **The conditions of Theorem I-58-22 with the node normalisation of Lemma I-82-15** on
`t = (A, h, λ)` at a complex row field `B` (YM3 L30277–30294, I-82-16 L39660–39664):
`‖A‖ < r` and `sup_x |h(x) - I| < r`; on every inner bond of `Ω₀`,
`Φ_{V₀}(B)(b) = h(b₋) e^{iηA(b)} U₀(b) h(b₊)⁻¹` (YM3's `U^u(⟨x, y⟩) = u(x) U u(y)⁻¹`, L511–514);
`𝖱_𝗆 Dᵀ A = 0`; `h(y) v_q[U₀; ηA](y) = I` at the bare site of every top `y` (L39663, "at a top,
the ascent is empty, so the axial gauge factor there is exactly the inverse of the accumulated
factor `v_q`", L39686–39687); `𝒬(A) = B♮`; `F'(A) = 𝒬'(A)ᵀ λ`. -/
def IsBackgroundCoordinates (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG r : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) (B : RowField n (reducedRows L N K Ω))
    (t : CoordinateTriple ι n L N K Ω) : Prop :=
  ‖t.1‖ < r ∧ (∀ x, ‖(t.2.1 x : Matrix n n ℂ) - 1‖ < r) ∧
    (∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
      backgroundContinuation L N K o Ω A aorb rG V₀ B b.1 =
        gaugeTransform (innerBondStart (Pi.single · 1)) (innerBondEnd (Pi.single · 1)) t.2.1
          (fun b' ↦ expUnit (Complex.I • (((levelSpacing L K : ℝ) : ℂ) •
            (t.1 b' : Matrix n n ℂ))) * axialReference L N K o Ω A aorb V₀ b'.1) b) ∧
    (referenceSystem L N K o Ω A aorb V₀).meanComplement
      ((referenceSystem L N K o Ω A aorb V₀).gradientTranspose t.1) = 0 ∧
    (∀ (y : TopIndex ι L N K Ω) (x : ↥(Ω 0)), x.1 = levelEmbedN L N K y.1 y.2.1 →
      t.2.1 x * nodeFactor L N K Ω (axialReference L N K o Ω A aorb V₀) t.1 y = 1) ∧
    rowConstraint L N K Ω (axialReference L N K o Ω A aorb V₀) t.1 =
      inverseDatumTwist L N K Ω (axialReference L N K o Ω A aorb V₀) B ∧
    regionActionGradient L N K Ω (axialReference L N K o Ω A aorb V₀) t.1 =
      pairingTranspose (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (fun c : RowIndex (reducedRows L N K Ω) ↦ (levelSpacing L c.1)⁻¹)
        (fderiv ℂ (rowConstraint L N K Ω (axialReference L N K o Ω A aorb V₀)) t.1).toLinearMap
        t.2.2

/-- The domain of the coordinates: exactly one triple satisfies the conditions in the ball. -/
def backgroundCoordinatesDefined (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG r : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) (B : RowField n (reducedRows L N K Ω)) : Prop :=
  ∃! t, IsBackgroundCoordinates L N K o Ω A aorb rG r V₀ B t

open Classical in
/-- **The coordinates `(A(B), h(B), λ(B))` of the canonical critical background** (Theorem I-58-22,
L30283–30294) at the uniqueness radius `r`; `(0, 1, 0)` off the domain. -/
noncomputable def backgroundCoordinates (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG r : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) (B : RowField n (reducedRows L N K Ω)) :
    CoordinateTriple ι n L N K Ω :=
  if h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B then h.exists.choose
  else (0, 1, 0)

/-- **On its domain the coordinates satisfy the conditions.** -/
theorem isBackgroundCoordinates_backgroundCoordinates {o : List ι}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG r : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)} {B : RowField n (reducedRows L N K Ω)}
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B) :
    IsBackgroundCoordinates L N K o Ω A aorb rG r V₀ B
      (backgroundCoordinates L N K o Ω A aorb rG r V₀ B) := by
  rw [backgroundCoordinates, dite_eq_left h]
  exact h.exists.choose_spec

/-- **Witness of the domain**: for the empty region every coordinate space is a point (the inner
bonds, the sites and the rows are empty), and the conditions hold for every `r > 0`. -/
theorem backgroundCoordinatesDefined_of_eq_empty (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K)) (hΩ : Ω 0 = ∅)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG : ℝ) {r : ℝ}
    (hr : 0 < r) (V₀ : RealDatum n (reducedRows L N K Ω))
    (B : RowField n (reducedRows L N K Ω)) :
    backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B := by
  have : IsEmpty ↥(Ω 0) := ⟨fun x ↦ by simpa [hΩ] using x.2⟩
  have : IsEmpty ↥(innerBonds (ι := ι) (Pi.single · 1) (Ω 0)) :=
    ⟨fun b ↦ by simpa [hΩ] using (mem_filter.1 b.2).2.1⟩
  have : IsEmpty (RowIndex (reducedRows L N K Ω)) :=
    ⟨fun c ↦ by simpa [hΩ] using (mem_reducedRows.1 c.2.2).2.1⟩
  refine ⟨(0, 1, 0), ⟨by simpa using hr, isEmptyElim, isEmptyElim, Subsingleton.elim _ _,
    fun _ x ↦ isEmptyElim x, Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
    fun t _ ↦ Subsingleton.elim _ _⟩

/-- **On its domain the coordinates are the only solution** of the conditions (the uniqueness
near zero of L39689–39690 and L40616–40618, used to identify transported maps). -/
theorem eq_backgroundCoordinates {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG r : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)} {B : RowField n (reducedRows L N K Ω)}
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B)
    {t : CoordinateTriple ι n L N K Ω} (ht : IsBackgroundCoordinates L N K o Ω A aorb rG r V₀ B t) :
    t = backgroundCoordinates L N K o Ω A aorb rG r V₀ B :=
  h.unique ht (isBackgroundCoordinates_backgroundCoordinates L N K h)

/-- **(I-82-16) for the canonical potential** `𝓗 = A(B)` and its gauge `u_B = h(B)` on the
domain: reduction of YM3 Lemma I-82-15 (L39654–39665) to `backgroundCoordinatesDefined`, which
Theorem I-58-22 and Lemma I-82-15 owe at `sup|B| < r_B` (lgt Divergences
YM3-CRITICAL-BACKGROUND): `Φ_{V₀}(B) = (e^{iη𝓗(B)} U₀)^{u_B}` on the inner bonds of `Ω₀`,
`𝖱_𝗆 Dᵀ 𝓗(B) = 0` and `u_B(y) v_q[U₀; η𝓗(B)](y) = I` at every top. -/
theorem backgroundCoordinates_spec {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG r : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)} {B : RowField n (reducedRows L N K Ω)}
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r V₀ B) :
    (∀ b : ↥(innerBonds (Pi.single · 1) (Ω 0)),
      backgroundContinuation L N K o Ω A aorb rG V₀ B b.1 =
        gaugeTransform (innerBondStart (Pi.single · 1)) (innerBondEnd (Pi.single · 1))
          (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1
          (fun b' ↦ expUnit (Complex.I • (((levelSpacing L K : ℝ) : ℂ) •
            ((backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1 b' : Matrix n n ℂ))) *
              axialReference L N K o Ω A aorb V₀ b'.1) b) ∧
    (referenceSystem L N K o Ω A aorb V₀).meanComplement
      ((referenceSystem L N K o Ω A aorb V₀).gradientTranspose
        (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1) = 0 ∧
    (∀ (y : TopIndex ι L N K Ω) (x : ↥(Ω 0)), x.1 = levelEmbedN L N K y.1 y.2.1 →
      (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).2.1 x *
        nodeFactor L N K Ω (axialReference L N K o Ω A aorb V₀)
          (backgroundCoordinates L N K o Ω A aorb rG r V₀ B).1 y = 1) :=
  have hc := isBackgroundCoordinates_backgroundCoordinates L N K h
  ⟨hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1⟩

omit [Fintype ι] [LinearOrder ι] in
/-- The transported flat configuration is flat. -/
theorem cast_one_linkUnits {s t : ℕ} (h : s = t) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h) 1 = 1 := by
  subst h
  rfl

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] in
/-- The transported zero form is zero. -/
theorem cast_zero_form {s t : ℕ} (h : s = t) :
    cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h) 0 = 0 := by
  subst h
  rfl

/-- **At the flat field the node factors of `A = 0` are `1`.** -/
theorem nodeFactor_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) (y : TopIndex ι L N K Ω) :
    nodeFactor (n := n) L N K Ω 1 0 y = 1 := by
  unfold nodeFactor
  simp only [map_zero, smul_zero]
  rw [cast_one_linkUnits (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2)),
    cast_zero_form (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2))]
  exact accumulatedFactor_one_zero L N _ _ _

/-- **At the flat field the constraint of `A = 0` vanishes**, `𝒬(0) = 0`. -/
theorem rowConstraint_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) :
    rowConstraint (n := n) L N K Ω 1 0 = 0 := by
  funext c
  simp only [rowConstraint, physicalConstraint, map_zero, smul_zero]
  rw [cast_one_linkUnits (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)),
    cast_zero_form (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)),
    straightenedIterate_one_zero]
  simp only [Pi.zero_apply, smul_zero]

/-- The first derivative at `0` of the weighted Wilson action at the flat field, read through the
zero extension of `ξ A`, vanishes. -/
theorem fderiv_weightedWilsonActionC_innerExtend_zero (Ω : ℕ → Finset (BareSite ι L N K))
    (c : LatticePlaquette (BareSite ι L N K) ι → ℂ) :
    fderiv ℂ (fun A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n ↦
      weightedWilsonActionC (Pi.single · 1)
        ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) c
        (1 : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
        (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
          (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ))) 0 = 0 := by
  let Lin : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
      LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ :=
    LinearMap.toContinuousLinearMap ((((levelSpacing L K : ℝ) : ℂ)) •
      (LinearMap.compLeft (tracelessSubmodule n).subtype (LatticeLink (BareSite ι L N K) ι) ∘ₗ
        innerExtend n (Pi.single · 1) (Ω 0)))
  have he : (fun A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n ↦
      weightedWilsonActionC (Pi.single · 1)
        ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) c
        (1 : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
        (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) •
          (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ))) =
      weightedWilsonActionC (Pi.single · 1)
        ((2 : ℂ)⁻¹ • (Matrix.traceLinearMap n ℂ ℂ).toContinuousLinearMap) c
        (1 : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ) ∘ ⇑Lin := rfl
  rw [he, fderiv_comp _ ((analyticAt_weightedWilsonActionC _ _ c 1 (Lin 0)).differentiableAt)
    Lin.differentiableAt, Lin.fderiv, map_zero, fderiv_weightedWilsonActionC_zero,
    ContinuousLinearMap.zero_comp]

/-- **The flat field is critical for the region action**, `F'(0) = 0` at `𝐔 = 1`. -/
theorem regionActionGradientIn_one_zero (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) : regionActionGradientIn (n := n) L N K Ω amb 1 0 = 0 := by
  have h : fderiv ℂ (regionActionIn (n := n) L N K Ω amb 1) 0 = 0 := by
    unfold regionActionIn
    exact fderiv_weightedWilsonActionC_innerExtend_zero L N K Ω _
  rw [regionActionGradientIn, h, ContinuousLinearMap.toLinearMap_zero, pairingDual, map_zero,
    map_zero]

/-- **Over the trivial datum the continuation is flat at `B = 0`** (for `r_G > 0`, one-step maps
fixing the flat field and `a_orb > 0`): a continuation equals `U°(e^{i0} 1) = U°(1) = 1` at the
real point `0` of the ball, and the value off the domain is `1`. -/
theorem backgroundContinuation_one_zero [Nonempty n] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) {rG : ℝ} (hrG : 0 < rG) :
    backgroundContinuation L N K o Ω A aorb rG 1 0 = 1 := by
  by_cases h : ∃ Φ, IsBackgroundContinuation L N K o Ω A aorb rG 1 Φ
  · have hc := isBackgroundContinuation_backgroundContinuation h
    have h0 : rowFieldOfReal
        (0 : RowIndex (reducedRows L N K Ω) → Matrix.tracelessSelfAdjoint n) = 0 := by
      funext c
      apply Subtype.ext
      rfl
    have hr : realRowExp (1 : RealDatum n (reducedRows L N K Ω)) 0 = 1 := by
      funext c
      simp [realRowExp]
    funext l
    apply Units.ext
    have key := hc.2.2 0 (by rw [h0]; exact Metric.mem_ball_self hrG) l
    rw [h0, hr, axialCritical_one L N K o Ω hA haorb] at key
    simpa using key
  · simp only [backgroundContinuation, h, ↓reduceDIte]

/-- **The canonical potential vanishes at zero over the trivial datum** (YM3 Lemma I-82-15,
L39654–39665, "vanishing at zero", at `V₀ = 1`: the octet maps `ℍ_q = 𝓗_{𝐁^□_q,1}` of L40611):
reduction to the domain at `B = 0` (`backgroundCoordinatesDefined`, owed by Theorem I-58-22 and
Lemma I-82-15, lgt Divergences YM3-CRITICAL-BACKGROUND). There `(𝓗(0), u_0, λ(0)) = (0, 1, 0)`:
`(0, 1, 0)` satisfies the conditions (`U₀ = 1`, `Φ_1(0) = 1`, `v_q[1; 0] = 1`, `𝒬(0) = 0 = B♮`,
`F'(0) = 0`) and the triple is unique on the domain. -/
theorem backgroundCoordinates_one_zero [Nonempty n] (o : List ι)
    (Ω : ℕ → Finset (BareSite ι L N K))
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} (hA : ∀ j, A j 1 = 1)
    {aorb : ℝ} (haorb : 0 < aorb) {rG r : ℝ} (hrG : 0 < rG) (hr : 0 < r)
    (h : backgroundCoordinatesDefined L N K o Ω A aorb rG r 1 0) :
    backgroundCoordinates L N K o Ω A aorb rG r 1 0 = (0, 1, 0) := by
  have hU := axialReference_one L N K o Ω hA haorb
  refine (eq_backgroundCoordinates L N K h (t := (0, 1, 0)) ?_).symm
  refine ⟨by simpa using hr, fun x ↦ by simpa using hr, fun b ↦ ?_, ?_, fun y x _ ↦ ?_, ?_, ?_⟩
  · dsimp only
    rw [backgroundContinuation_one_zero L N K o Ω hA haorb hrG, gaugeTransform_one, hU]
    simp [expUnit_zero]
  · dsimp only
    rw [map_zero, map_zero]
  · dsimp only
    rw [hU, nodeFactor_one_zero]
    simp
  · dsimp only
    rw [hU, rowConstraint_one_zero, inverseDatumTwist_one_zero]
  · dsimp only
    rw [hU, regionActionGradient, regionActionGradientIn_one_zero, map_zero]

end Coordinates

end LatticeGauge.LargeField
