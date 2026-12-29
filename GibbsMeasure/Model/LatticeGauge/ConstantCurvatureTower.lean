/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerStep
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift
public import GibbsMeasure.Mathlib.Topology.Algebra.Star.SelfAdjoint
public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorus
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Exponential

/-!
# The constant curvature background along the tower

A field with values in the one-parameter subgroup `exp (i ℝ t₀)` of the unitaries of a
C⋆-algebra (`lineField t₀ B`, `B` a real field) is abelian: its transports are the exponentials of
the path sums of `B` (`pathHolonomy_lineField`), and when its loops are within `π` of `1` its
double-contour block average is the exponential of the abelian block average of `B`
(`blockAverage_lineField`).

The **constant curvature fields with twist** are `B_{θ,c}(x, μ) = θ(x, e_μ) + c_μ` on `ℤ^ι`
(`linearCurvatureField`) for a biadditive `θ` and a constant `c`, of curvature
`θ(e_μ, e_ν) - θ(e_ν, e_μ)` on every plaquette (`pathSum_square_linearCurvatureField`). Only the
antisymmetric part of `θ` is gauge invariant (`linearCurvatureField_of_symm`,
`pathSum_linearCurvatureField_eq_antisymm`): the symmetric gauge `θ = f / 2` is the affine field
`a⁰_f` of [Y] Def 10.6 (eq-affine-fields-5) on the `ℤ⁴`-limit lattice, and the Landau gauge (the
strictly upper part of `f`) is gauge equivalent to it.

**On the torus** `(ℤ/M)^ι` the constant curvature field is a connection with transition functions
('t Hooft): `T_{θ,c,κ}` (`torusCurvatureField`) is `B_{θ,c}` read on the lifts of the sites to the
fundamental domain `[0, M)^ι`, corrected on the links across the seam by the transition function
`θ(M q, x̃') + κ(M q)` (`torusWrap`, `κ` a seam phase). Under **flux quantization**
(`IsFluxQuantizedAlong`: `exp (i θ(M v, M w) t₀) = 1`, the flux through each coordinate `2`-torus
a period) its pull-back to the cover `ℤ^ι` is the gauge transform of `exp (i B_{θ,c} t₀)` by the
transition gauge (`lineField_torusCurvatureField_torusCast`), so its plaquettes, loops and block
averages are those of the field `𝒰_f` of [Y] Def 10.6. The flux per plaquette is a multiple of a
period over `M²` (`isFluxQuantizedAlong_intPhase`); the per-link quantization
`exp (i θ(M v, w) t₀) = 1` of the magnetic torus (`MagneticKernel.IsTorusQuantized`) is stronger
(`IsTorusQuantized.isFluxQuantizedAlong_one`).

## Main results

* `blockAverage_linearCurvatureField`: the abelian block average of `B_{θ,c}` from `y` is
  `θ(y, L e_μ)` plus its value from `0`: the loops close, so only the straight path sees `y`.
* `torusBlockAverageMap_lineField_torusCurvatureField`: **the constant curvature fields are closed
  under the block average** (for the double-contour average of the carrier, the analogue of [Y]
  Lemma 10.6 (b), which uses the group means of CMP109 (0.10)–(0.12)): on `(ℤ/LN)^ι`, with the flux
  quantized along `t₀` and the loops of the average within `π`, the averaged field of
  `exp (i T_{θ,c,κ} t₀)` is `exp (i T_{L²θ, c', κ'} t₀)` on `(ℤ/N)^ι`, `c' = blockTwist L θ c`,
  `κ' = blockSeam L θ κ`.
* `abs_loopFlux_le`: the loop fluxes of the average are at most `d ℓ² Θ / 2`, `Θ` a bound on the
  curvatures.
* `levelFieldN_lineField_torusCurvatureField`: **along the tower**, the averaged field of level
  `i` of the constant curvature field of the finest torus is the constant curvature field
  `exp (i T_{L^{2(K-i)} θ, c^{(K-i)}, κ^{(K-i)}} t₀)` (`towerTwist`, `towerSeam`), exactly.

* `curvatureBackground L N K t₀ θ c s`: the background `exp (i T_{sθ, sc, 0} t₀)` of the finest
  torus; `analyticAt_towerAverageDeriv_curvatureBackground`,
  `analyticAt_contourSliceDeriv_curvatureBackground`: **the linearised averages `Q_i(U_s)` and
  contour gauges `σ_m(U_s)` are analytic in `s`** on every field; `towerAverageJet`,
  `contourSliceJet`: **the averaging data of degree `j`**, their Taylor coefficients at `s = 0`
  (degree `0`: the flat field, `towerAverageJet_zero`, `contourSliceJet_zero`);
  `exists_hasSum_towerAverageJet`, `exists_hasSum_contourSliceJet`: `Q_i(U_s) = ∑_j s^j Q_i^{(j)}`
  for small `s`.

The twist `c^{(i)}` and the seam phase `κ^{(i)}` are a flat connection: on `ℤ^ι` a gradient, on
the torus the holonomies around the cycles, so they are part of the background. The family
`curvatureBackground` is defined for every `s`; at the fluxes `s` quantized along `t₀` it is the
constant curvature background. On a fixed torus the quantized fluxes are discrete (`s M² θ` a
period), so they do not accumulate at `0`: the jets at `s = 0` read the family at unquantized `s`,
where the torus field carries a Dirac string, the curl `(1 - M²) (θ(e_μ, e_ν) - θ(e_ν, e_μ))` on
the corner plaquette of each coordinate `2`-torus of the fundamental domain. The jets that are
uniform in the volume are those in the local frames (`TowerLineJet`), on the coarse links whose
read cone avoids those corners.

Searched: Mathlib at the pin (`Commute.expUnitary_add`, `argSelfAdjoint_expUnitary`,
`HasFPowerSeriesOnBall.hasSum_iteratedFDeriv`, `iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod`);
carrier: `blockAverage_eq_expUnitary_sum`, `loopIndex`, `loopWeight` (`AbsoluteContinuity`),
`Abelian.blockAverage`, `Abelian.pathSum_eq_toAdd_pathHolonomy`, `Abelian.pathSum_gradient`
(`Abelian/BlockAverage`), `map_pathHolonomy` (`Path`), `pathEnd_blockLoopWord`
(`BlockAverage`), `curvatureField` (`ConstantCurvature`, the symmetric gauge on `ℤ^ι`, with
`diagPhase`), `MagneticKernel.IsTorusQuantized` (`MagneticTorus`), `MagneticKernel.intPhase`
(`MagneticKernel`), `Abelian.length_blockLoopWord_le` (`Abelian/AxialCoercive`). [Y] =
`theorem_0_complete_account_raw_III.tex` §10.6 (Def `10.6:not-affine-fields`, Lemma
`10.6:lem-constant-fields`).
-/

@[expose] public section

open Complex Filter Topology Finset

namespace LatticeGauge

/-! ### Fields along a one-parameter subgroup -/

section Line

variable {A : Type*} [CStarAlgebra A]

/-- The one-parameter subgroup `t ↦ exp (i t t₀)` as a homomorphism from `Multiplicative ℝ`. -/
noncomputable def expLine (t₀ : selfAdjoint A) : Multiplicative ℝ →* unitary A where
  toFun t := selfAdjoint.expUnitary (Multiplicative.toAdd t • t₀)
  map_one' := by simp
  map_mul' a b := by
    rw [toAdd_mul, add_smul]
    refine Commute.expUnitary_add ?_
    simp only [selfAdjoint.val_smul]
    exact ((Commute.refl (t₀ : A)).smul_left _).smul_right _

theorem expLine_ofAdd (t₀ : selfAdjoint A) (t : ℝ) :
    expLine t₀ (Multiplicative.ofAdd t) = selfAdjoint.expUnitary (t • t₀) :=
  rfl

theorem expUnitary_smul_add (t₀ : selfAdjoint A) (a b : ℝ) :
    selfAdjoint.expUnitary ((a + b) • t₀) =
      selfAdjoint.expUnitary (a • t₀) * selfAdjoint.expUnitary (b • t₀) := by
  rw [← expLine_ofAdd, ofAdd_add, map_mul, expLine_ofAdd, expLine_ofAdd]

variable {X ι : Type*}

/-- **The field along a generator** `l ↦ exp (i B(l) t₀)` of a real field `B`. -/
noncomputable def lineField (t₀ : selfAdjoint A) (B : LatticeLink X ι → ℝ) :
    LatticeLink X ι → unitary A :=
  fun l ↦ selfAdjoint.expUnitary (B l • t₀)

/-- **The transports of a field along a generator** are the exponentials of the path sums. -/
theorem pathHolonomy_lineField [AddGroup X] (e : ι → X) (t₀ : selfAdjoint A)
    (B : LatticeLink X ι → ℝ) (x : X) (w : List (ι × Bool)) :
    pathHolonomy e (lineField t₀ B) x w =
      selfAdjoint.expUnitary (Abelian.pathSum e B x w • t₀) := by
  rw [Abelian.pathSum_eq_toAdd_pathHolonomy, ← expLine_ofAdd, ofAdd_toAdd, map_pathHolonomy]
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- The loop weights of the double-contour average reproduce the abelian block average. -/
theorem sum_loopWeight_mul_pathSum [AddCommGroup X] (e : ι → X) (L : ℕ)
    (B : LatticeLink X ι → ℝ) (y : X) (μ : ι) :
    ∑ t ∈ loopIndex L, loopWeight L t * Abelian.pathSum e B y (blockLoopWord L μ t.2.1 t.2.2) +
        Abelian.pathSum e B y (List.replicate L (μ, true)) =
      Abelian.blockAverage e L B y μ := by
  rw [Abelian.blockAverage, loopIndex, Finset.sum_sigma]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
  simp only [loopWeight]
  ring

/-- **The block average of a field along a generator** whose loops are within `π` of `1` is the
exponential of the abelian block average. -/
theorem blockAverage_lineField [AddCommGroup X] (e : ι → X) (L : ℕ) (t₀ : selfAdjoint A)
    (B : LatticeLink X ι → ℝ) (y : X) (μ : ι)
    (hsmall : ∀ t ∈ loopIndex L,
      ‖Abelian.pathSum e B y (blockLoopWord L μ t.2.1 t.2.2) • t₀‖ < Real.pi) :
    blockAverage e L (lineField t₀ B) y μ =
      selfAdjoint.expUnitary (Abelian.blockAverage e L B y μ • t₀) := by
  rw [blockAverage_eq_expUnitary_sum, pathHolonomy_lineField,
    Finset.sum_congr rfl fun t ht ↦ by
      rw [pathHolonomy_lineField, argSelfAdjoint_expUnitary (hsmall t ht), smul_smul],
    ← Finset.sum_smul, ← expUnitary_smul_add, sum_loopWeight_mul_pathSum]

omit [Fintype ι] [DecidableEq ι] in
/-- **Transport along a morphism of lattices**: for an additive map `π` sending the steps to the
steps, the transport of the pulled-back field is the transport of the field from the image. -/
theorem pathHolonomy_comp_map {X' G : Type*} [AddGroup X] [AddGroup X'] [Group G] {e : ι → X}
    {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) (U : LatticeLink X' ι → G) (x : X)
    (w : List (ι × Bool)) :
    pathHolonomy e (fun l ↦ U ⟨π l.site, l.dir⟩) x w = pathHolonomy e' U (π x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons s w ih =>
    rw [pathHolonomy_cons, pathHolonomy_cons, ih]
    obtain ⟨μ, _ | _⟩ := s
    · simp [stepTransport, stepTarget, map_sub, hπ]
    · simp [stepTransport, stepTarget, map_add, hπ]

/-- **The block average along a morphism of lattices.** -/
theorem blockAverage_comp_map {X' : Type*} [AddGroup X] [AddGroup X'] {e : ι → X}
    {e' : ι → X'} (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) (L : ℕ)
    (U : LatticeLink X' ι → unitary A) (y : X) (μ : ι) :
    blockAverage e L (fun l ↦ U ⟨π l.site, l.dir⟩) y μ = blockAverage e' L U (π y) μ := by
  simp only [blockAverage_eq_expUnitary_sum, pathHolonomy_comp_map π hπ]

end Line

/-! ### Constant curvature fields with twist -/

section Curvature

variable {ι : Type*} [DecidableEq ι]

/-- **The constant curvature field with twist on `ℤ^ι`**: `B_{θ,c}(x, μ) = θ(x, e_μ) + c_μ`. -/
noncomputable def linearCurvatureField (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) :
    LatticeLink (ι → ℤ) ι → ℝ :=
  fun l ↦ θ l.site (Pi.single l.dir 1) + c l.dir

/-- **`B_{θ,c}` has constant curvature**: its sum around the square `x → x + e_μ → x + e_μ + e_ν →
x + e_ν → x` is `θ(e_μ, e_ν) - θ(e_ν, e_μ)`, independent of `x` and `c`. -/
theorem pathSum_square_linearCurvatureField (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (x : ι → ℤ) (μ ν : ι) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) x
        [(μ, true), (ν, true), (μ, false), (ν, false)] =
      θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1) := by
  simp only [Abelian.pathSum_cons, Abelian.pathSum_nil, stepTarget, ↓reduceIte,
    Bool.false_eq_true, linearCurvatureField, map_add, map_sub, AddMonoidHom.add_apply,
    AddMonoidHom.sub_apply]
  ring

/-- **The path sums of `B_{θ,c}` translate**: from `x + v` they gain `θ(v, d)`, `d` the
displacement of the path. -/
theorem pathSum_linearCurvatureField_add (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (x v : ι → ℤ) (w : List (ι × Bool)) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) (x + v) w =
      Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) x w +
        θ v (pathEnd (Pi.single · 1) 0 w) := by
  rw [pathEnd_eq_add_sum, zero_add]
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    rw [Abelian.pathSum_cons, Abelian.pathSum_cons, List.map_cons, List.sum_cons, map_add]
    obtain ⟨μ, _ | _⟩ := s
    · simp only [stepTarget, Bool.false_eq_true, ↓reduceIte]
      have e₁ : x + v - Pi.single μ 1 = x - Pi.single μ 1 + v := by abel
      rw [e₁, ih]
      simp only [linearCurvatureField, map_add, AddMonoidHom.add_apply, map_neg]
      ring
    · simp only [stepTarget, ↓reduceIte]
      have e₁ : x + v + Pi.single μ 1 = x + Pi.single μ 1 + v := by abel
      rw [e₁, ih]
      simp only [linearCurvatureField, map_add, AddMonoidHom.add_apply]
      ring

/-- **The path sums of the twist along a closed path vanish**: the constant field `c` is the
gradient of `x ↦ ∑ c_μ x_μ`. -/
theorem pathSum_linearCurvatureField_eq_of_pathEnd_eq (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) [Finite ι] {x : ι → ℤ} {w : List (ι × Bool)}
    (hw : pathEnd (Pi.single · 1) x w = x) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) x w =
      Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) x w := by
  have := Fintype.ofFinite ι
  have hsplit : linearCurvatureField θ c = linearCurvatureField θ 0 +
      Abelian.gradient (Pi.single · 1) (fun x : ι → ℤ ↦ ∑ μ, c μ * (x μ : ℝ)) := by
    funext l
    simp only [linearCurvatureField, Pi.add_apply, Pi.zero_apply, add_zero,
      Abelian.gradient_apply, LatticeLink.target, Pi.add_apply]
    rw [← Finset.sum_sub_distrib]
    simp only [Int.cast_add, mul_add, add_sub_cancel_left, Pi.single_apply, Int.cast_ite,
      Int.cast_one, Int.cast_zero, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
  rw [hsplit, Abelian.pathSum_add, Abelian.pathSum_gradient, hw, sub_self, add_zero]

end Curvature

/-! ### Path sums of gradients -/

section Gradient

/-- **The path sum of a field minus a gradient around a closed path** is that of the field. -/
theorem Abelian.pathSum_sub_gradient_of_pathEnd_eq {X ι : Type*}
    [AddCommGroup X] {e : ι → X} (B : LatticeLink X ι → ℝ) (χ : X → ℝ) {x : X}
    {w : List (ι × Bool)} (hw : pathEnd e x w = x) :
    Abelian.pathSum e (B - Abelian.gradient e χ) x w = Abelian.pathSum e B x w := by
  rw [sub_eq_add_neg, ← map_neg, Abelian.pathSum_add, Abelian.pathSum_gradient, hw, sub_self,
    add_zero]

end Gradient

/-! ### Flux quantization and the torus field with transition functions -/

section Torus

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [DecidableEq ι]

/-- **Flux quantization along the generator `t₀`** on the torus `(ℤ/M)^ι` ('t Hooft):
`exp (i θ(M v, M w) t₀) = 1` for all `v, w`. For a form
`θ(v, w) = ∑_{a, b} Θ_{ab} v_a w_b` with `M² Θ_{ab} ∈ 2πℤ` for all `a, b` it holds along `t₀ = 1`
(`isFluxQuantizedAlong_intPhase`). -/
def IsFluxQuantizedAlong (M : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (t₀ : selfAdjoint A) : Prop :=
  ∀ v w : ι → ℤ, selfAdjoint.expUnitary (θ ((M : ℤ) • v) ((M : ℤ) • w) • t₀) = 1

omit [DecidableEq ι] in
/-- **Quantization of the coarse flux**: if `θ` is quantized on `(ℤ/LM)^ι`, then `L² θ` is
quantized on `(ℤ/M)^ι`. -/
theorem IsFluxQuantizedAlong.sq_smul {L M : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {t₀ : selfAdjoint A} (h : IsFluxQuantizedAlong (L * M) θ t₀) :
    IsFluxQuantizedAlong M ((L ^ 2 : ℝ) • θ) t₀ := by
  intro v w
  have e : ((L ^ 2 : ℝ) • θ) ((M : ℤ) • v) ((M : ℤ) • w) =
      θ (((L * M : ℕ) : ℤ) • v) (((L * M : ℕ) : ℤ) • w) := by
    rw [Nat.cast_mul, mul_smul, mul_smul, map_zsmul θ (L : ℤ), AddMonoidHom.zsmul_apply,
      map_zsmul (θ ((M : ℤ) • v)) (L : ℤ), AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]
    generalize θ ((M : ℤ) • v) ((M : ℤ) • w) = x
    simp only [smul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  rw [e]
  exact h v w

omit [DecidableEq ι] in
/-- For `A = ℂ` and `t₀ = 1`, the torus quantization of the phase `e^{iθ}` of `MagneticTorus`
(every link pair) gives flux quantization along `1`. -/
theorem _root_.MagneticKernel.IsTorusQuantized.isFluxQuantizedAlong_one {M : ℕ}
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} (h : MagneticKernel.IsTorusQuantized M θ) :
    IsFluxQuantizedAlong M θ (1 : selfAdjoint ℂ) := by
  intro v w
  have h₁ := (h ((M : ℤ) • w) v).2
  apply Subtype.ext
  rw [selfAdjoint.expUnitary_coe, selfAdjoint.val_smul, selfAdjoint.val_one, ←
    Complex.exp_eq_exp_ℂ]
  simp only [MagneticKernel.phase] at h₁
  simpa [mul_comm] using h₁

omit [DecidableEq ι] in
/-- **Integral fluxes are quantized** along `1`: if `M² Θ_{ab} ∈ 2πℤ` for all `a, b`, then the form
`intPhase Θ`, `(v, w) ↦ ∑_{a,b} Θ_{ab} v_a w_b`, is flux quantized along `1` on `(ℤ/M)^ι`. Its
curvature is `Θ_{μν} - Θ_{νμ}`: the Landau gauge of a curvature `f` is the strictly upper part of
`f`, the symmetric gauge of [Y] Def 10.6 (`symGauge`) is `f / 2`. -/
theorem isFluxQuantizedAlong_intPhase [Fintype ι] (M : ℕ) {Θ : ι → ι → ℝ} (k : ι → ι → ℤ)
    (hk : ∀ a b, (M : ℝ) ^ 2 * Θ a b = k a b * (2 * Real.pi)) :
    IsFluxQuantizedAlong M (MagneticKernel.intPhase Θ) (1 : selfAdjoint A) := by
  intro v w
  have e : MagneticKernel.intPhase Θ ((M : ℤ) • v) ((M : ℤ) • w) =
      ((∑ a, ∑ b, k a b * v a * w b : ℤ) : ℝ) * (2 * Real.pi) := by
    simp only [MagneticKernel.intPhase_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    linear_combination ((v a : ℝ) * (w b : ℝ)) * hk a b
  rw [e]
  exact selfAdjoint.expUnitary_intCast_mul_two_pi_smul_one _

/-- **The wrap of a link of the torus** `(ℤ/M)^ι`: `x̃ + e_μ - x̃'`, `x̃` and `x̃'` the lifts of its
sites to the fundamental domain `[0, M)^ι`; it is `0` inside the domain and `M e_μ` across its
seam. -/
def torusWrap {M : ℕ} (l : LatticeLink (ι → ZMod M) ι) : ι → ℤ :=
  ZMod.torusLift l.site + Pi.single l.dir 1 - ZMod.torusLift (l.target (Pi.single · 1))

/-- **The constant curvature field on the torus** `(ℤ/M)^ι`, with twist `c` and seam phase `κ`:
`θ(x̃, e_μ) + c_μ`, `x̃` the lift of the site to `[0, M)^ι`, corrected across the seam by the
transition function: `- θ(M q, x̃') - κ(M q)`, `M q` the wrap of the link (`torusWrap`) and `x̃'`
the lift of its target. Under flux quantization it is the trivialisation on the fundamental
domain of the constant curvature field `B_{θ,c}` of the cover `ℤ^ι`
(`lineField_torusCurvatureField_torusCast`), so that its plaquettes are those of `B_{θ,c}`
(`plaquetteHolonomy_lineField_torusCurvatureField`). -/
noncomputable def torusCurvatureField (M : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (κ : (ι → ℤ) →+ ℝ) : LatticeLink (ι → ZMod M) ι → ℝ :=
  fun l ↦ θ (ZMod.torusLift l.site) (Pi.single l.dir 1) + c l.dir -
    (θ (torusWrap l) (ZMod.torusLift (l.target (Pi.single · 1))) + κ (torusWrap l))

/-- **The transition gauge** on the cover `ℤ^ι`: `G(z) = θ(z - z̃, z̃) + κ(z - z̃)`, `z̃` the lift
of the reduction of `z`. -/
noncomputable def transitionGauge (M : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : (ι → ℤ) →+ ℝ)
    (z : ι → ℤ) : ℝ :=
  θ (z - ZMod.torusLift (ZMod.torusCast M z)) (ZMod.torusLift (ZMod.torusCast M z)) +
    κ (z - ZMod.torusLift (ZMod.torusCast M z))

omit [DecidableEq ι] in
/-- The transition gauge at a point `v + M n` of the cover, `v` in the fundamental domain. -/
theorem transitionGauge_add_smul (M : ℕ) [NeZero M] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (κ : (ι → ℤ) →+ ℝ) {v : ι → ℤ} (h₀ : ∀ i, 0 ≤ v i) (hlt : ∀ i, v i < M) (n : ι → ℤ) :
    transitionGauge M θ κ (v + (M : ℤ) • n) = θ ((M : ℤ) • n) v + κ ((M : ℤ) • n) := by
  have h : ZMod.torusLift (ZMod.torusCast M (v + (M : ℤ) • n)) = v := by
    rw [map_add, ZMod.torusCast_smul_self, add_zero, ZMod.torusLift_torusCast_of_mem M h₀ hlt]
  rw [transitionGauge, h, add_sub_cancel_left]

theorem torusCurvatureField_smul (M : ℕ) (s : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (κ : (ι → ℤ) →+ ℝ) :
    torusCurvatureField M (s • θ) (s • c) (s • κ) = s • torusCurvatureField M θ c κ := by
  funext l
  simp only [torusCurvatureField, AddMonoidHom.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem torusCurvatureField_zero (M : ℕ) :
    torusCurvatureField (ι := ι) M 0 0 0 = 0 := by
  funext l
  simp [torusCurvatureField]

/-- **The torus field is the trivialisation of the field on the cover**: under flux quantization,
the pull-back of `exp (i T t₀)` to `ℤ^ι`, `T = torusCurvatureField M θ c κ`, is
`exp (i (B_{θ,c} - ∇G) t₀)`, `G` the transition gauge: the gauge transform of the constant
curvature field `exp (i B_{θ,c} t₀)` of the cover by `exp (i G t₀)`. -/
theorem lineField_torusCurvatureField_torusCast {M : ℕ} [NeZero M]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A} (hq : IsFluxQuantizedAlong M θ t₀)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) (l : LatticeLink (ι → ℤ) ι) :
    lineField t₀ (torusCurvatureField M θ c κ) ⟨ZMod.torusCast M l.site, l.dir⟩ =
      lineField t₀ (linearCurvatureField θ c -
        Abelian.gradient (Pi.single · 1) (transitionGauge M θ κ)) l := by
  obtain ⟨z, μ⟩ := l
  set zt := ZMod.torusLift (ZMod.torusCast M z) with hzt
  set wt := ZMod.torusLift (ZMod.torusCast M (zt + Pi.single μ 1)) with hwt
  set n : ι → ℤ := fun i ↦ z i / M
  set q : ι → ℤ := fun i ↦ (zt + Pi.single μ 1 : ι → ℤ) i / M
  have hz : z = zt + (M : ℤ) • n := ZMod.eq_torusLift_torusCast_add_smul M z
  have hzq : zt + Pi.single μ 1 = wt + (M : ℤ) • q :=
    ZMod.eq_torusLift_torusCast_add_smul M (zt + Pi.single μ 1)
  have htarget : ZMod.torusCast M (zt + Pi.single μ 1) = ZMod.torusCast M z + Pi.single μ 1 := by
    rw [map_add, hzt, ZMod.torusCast_torusLift, ZMod.torusCast_single]
  have hdom (x : ι → ZMod M) :
      (∀ i, 0 ≤ ZMod.torusLift x i) ∧ ∀ i, ZMod.torusLift x i < M :=
    ⟨ZMod.torusLift_nonneg x, ZMod.torusLift_lt x⟩
  have hG₀ : transitionGauge M θ κ z = θ ((M : ℤ) • n) zt + κ ((M : ℤ) • n) := by
    conv_lhs => rw [hz]
    exact transitionGauge_add_smul M θ κ (hdom _).1 (hdom _).2 n
  have hG₁ : transitionGauge M θ κ (z + Pi.single μ 1) =
      θ ((M : ℤ) • (n + q)) wt + κ ((M : ℤ) • (n + q)) := by
    have e : z + Pi.single μ 1 = wt + (M : ℤ) • (n + q) := by
      calc z + Pi.single μ 1 = (zt + Pi.single μ 1) + (M : ℤ) • n := by rw [hz]; abel
        _ = wt + (M : ℤ) • (n + q) := by rw [hzq, smul_add]; abel
    rw [e]
    exact transitionGauge_add_smul M θ κ (hdom _).1 (hdom _).2 _
  have hwrap : torusWrap (⟨ZMod.torusCast M z, μ⟩ : LatticeLink (ι → ZMod M) ι) = (M : ℤ) • q := by
    simp only [torusWrap, LatticeLink.target_mk, ← htarget, ← hzt, ← hwt]
    rw [hzq]
    abel
  have hT : torusCurvatureField M θ c κ ⟨ZMod.torusCast M z, μ⟩ =
      θ zt (Pi.single μ 1) + c μ - (θ ((M : ℤ) • q) wt + κ ((M : ℤ) • q)) := by
    rw [torusCurvatureField, hwrap]
    simp only [LatticeLink.target_mk, ← htarget, ← hzt, ← hwt]
  have hval : (linearCurvatureField θ c - Abelian.gradient (Pi.single · 1)
      (transitionGauge M θ κ)) ⟨z, μ⟩ = torusCurvatureField M θ c κ ⟨ZMod.torusCast M z, μ⟩ +
        θ ((M : ℤ) • n) ((M : ℤ) • q) := by
    rw [hT, Pi.sub_apply, Abelian.gradient_apply, LatticeLink.target_mk, hG₀, hG₁,
      linearCurvatureField]
    have hθ := congrArg (θ ((M : ℤ) • n)) hzq
    simp only [map_add] at hθ
    simp only [smul_add, map_add, AddMonoidHom.add_apply]
    conv_lhs => rw [hz]
    simp only [map_add, AddMonoidHom.add_apply]
    linarith
  change selfAdjoint.expUnitary (torusCurvatureField M θ c κ ⟨ZMod.torusCast M z, μ⟩ • t₀) =
    selfAdjoint.expUnitary (_ • t₀)
  rw [hval, expUnitary_smul_add, hq n q, mul_one]

omit [CStarAlgebra A] in
/-- **The torus field on the cover, as a real field: the Dirac string.** The pull-back of
`T = torusCurvatureField M θ c κ` to `ℤ^ι` is `B_{θ,c} - ∇G` minus `θ(z - z̃, w)`, `z̃` the lift of
the reduction of `z` and `w` the wrap of the link (`torusWrap`). The defect `θ(z - z̃, w)` is
`θ(M n, M q)`: a period of `exp (i θ t₀)` exactly under flux quantization
(`lineField_torusCurvatureField_torusCast`), and nonzero on the links that wrap from a wrapped
cell, so that `T` is not a constant curvature field (`torusCurvatureField_corner`). -/
theorem torusCurvatureField_torusCast {M : ℕ} [NeZero M] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) (z : ι → ℤ) (μ : ι) :
    torusCurvatureField M θ c κ ⟨ZMod.torusCast M z, μ⟩ =
      (linearCurvatureField θ c - Abelian.gradient (Pi.single · 1) (transitionGauge M θ κ))
          ⟨z, μ⟩ -
        θ (z - ZMod.torusLift (ZMod.torusCast M z))
          (torusWrap (⟨ZMod.torusCast M z, μ⟩ : LatticeLink (ι → ZMod M) ι)) := by
  set zt := ZMod.torusLift (ZMod.torusCast M z) with hzt
  set wt := ZMod.torusLift (ZMod.torusCast M (zt + Pi.single μ 1)) with hwt
  set n : ι → ℤ := fun i ↦ z i / M
  set q : ι → ℤ := fun i ↦ (zt + Pi.single μ 1 : ι → ℤ) i / M
  have hz : z = zt + (M : ℤ) • n := ZMod.eq_torusLift_torusCast_add_smul M z
  have hzq : zt + Pi.single μ 1 = wt + (M : ℤ) • q :=
    ZMod.eq_torusLift_torusCast_add_smul M (zt + Pi.single μ 1)
  have htarget : ZMod.torusCast M (zt + Pi.single μ 1) = ZMod.torusCast M z + Pi.single μ 1 := by
    rw [map_add, hzt, ZMod.torusCast_torusLift, ZMod.torusCast_single]
  have hdom (x : ι → ZMod M) :
      (∀ i, 0 ≤ ZMod.torusLift x i) ∧ ∀ i, ZMod.torusLift x i < M :=
    ⟨ZMod.torusLift_nonneg x, ZMod.torusLift_lt x⟩
  have hG₀ : transitionGauge M θ κ z = θ ((M : ℤ) • n) zt + κ ((M : ℤ) • n) := by
    conv_lhs => rw [hz]
    exact transitionGauge_add_smul M θ κ (hdom _).1 (hdom _).2 n
  have hG₁ : transitionGauge M θ κ (z + Pi.single μ 1) =
      θ ((M : ℤ) • (n + q)) wt + κ ((M : ℤ) • (n + q)) := by
    have e : z + Pi.single μ 1 = wt + (M : ℤ) • (n + q) := by
      calc z + Pi.single μ 1 = (zt + Pi.single μ 1) + (M : ℤ) • n := by rw [hz]; abel
        _ = wt + (M : ℤ) • (n + q) := by rw [hzq, smul_add]; abel
    rw [e]
    exact transitionGauge_add_smul M θ κ (hdom _).1 (hdom _).2 _
  have hwrap : torusWrap (⟨ZMod.torusCast M z, μ⟩ : LatticeLink (ι → ZMod M) ι) = (M : ℤ) • q := by
    simp only [torusWrap, LatticeLink.target_mk, ← htarget, ← hzt, ← hwt]
    rw [hzq]
    abel
  have hT : torusCurvatureField M θ c κ ⟨ZMod.torusCast M z, μ⟩ =
      θ zt (Pi.single μ 1) + c μ - (θ ((M : ℤ) • q) wt + κ ((M : ℤ) • q)) := by
    rw [torusCurvatureField, hwrap]
    simp only [LatticeLink.target_mk, ← htarget, ← hzt, ← hwt]
  have hval : (linearCurvatureField θ c - Abelian.gradient (Pi.single · 1)
      (transitionGauge M θ κ)) ⟨z, μ⟩ = torusCurvatureField M θ c κ ⟨ZMod.torusCast M z, μ⟩ +
        θ ((M : ℤ) • n) ((M : ℤ) • q) := by
    rw [hT, Pi.sub_apply, Abelian.gradient_apply, LatticeLink.target_mk, hG₀, hG₁,
      linearCurvatureField]
    have hθ := congrArg (θ ((M : ℤ) • n)) hzq
    simp only [map_add] at hθ
    simp only [smul_add, map_add, AddMonoidHom.add_apply]
    conv_lhs => rw [hz]
    simp only [map_add, AddMonoidHom.add_apply]
    linarith
  have hzn : z - zt = (M : ℤ) • n := by
    conv_lhs => rw [hz]
    abel
  rw [hval, hzn, hwrap]
  ring

omit [CStarAlgebra A] in
/-- **The Dirac string at the corner** (witness): at unquantized flux the torus field is not a
constant curvature field. On the plaquette of directions `μ ≠ ν` at the corner
`(M - 1) (e_μ + e_ν)` of the fundamental domain, the curl of `T = torusCurvatureField M θ c κ` is
`(1 - M²) (θ(e_μ, e_ν) - θ(e_ν, e_μ))`, while it is `θ(e_μ, e_ν) - θ(e_ν, e_μ)` on the plaquettes
inside the domain. So `exp (i s T t₀)` has a plaquette angle of order `|s| M² Θ` there; the frame
jets of `CurvatureFrame` are stated only on the links whose read cone avoids these plaquettes. -/
theorem torusCurvatureField_corner {M : ℕ} [NeZero M] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) {μ ν : ι} (hμν : μ ≠ ν) :
    torusCurvatureField M θ c κ
        ⟨ZMod.torusCast M ((M - 1 : ℤ) • (Pi.single μ 1 + Pi.single ν 1)), μ⟩ +
      torusCurvatureField M θ c κ
        ⟨ZMod.torusCast M ((M - 1 : ℤ) • (Pi.single μ 1 + Pi.single ν 1) + Pi.single μ 1), ν⟩ -
      torusCurvatureField M θ c κ
        ⟨ZMod.torusCast M ((M - 1 : ℤ) • (Pi.single μ 1 + Pi.single ν 1) + Pi.single ν 1), μ⟩ -
      torusCurvatureField M θ c κ
        ⟨ZMod.torusCast M ((M - 1 : ℤ) • (Pi.single μ 1 + Pi.single ν 1)), ν⟩ =
      (1 - (M : ℝ) ^ 2) * (θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1))
    := by
  set z : ι → ℤ := (M - 1 : ℤ) • (Pi.single μ 1 + Pi.single ν 1) with hz
  have hM : (1 : ℤ) ≤ M := by exact_mod_cast NeZero.one_le
  -- lifts in the fundamental domain
  have hlift {v : ι → ℤ} (h₀ : ∀ i, 0 ≤ v i) (hlt : ∀ i, v i < M) :
      ZMod.torusLift (ZMod.torusCast M v) = v := ZMod.torusLift_torusCast_of_mem M h₀ hlt
  have hsing (a : ι) : ((M - 1 : ℤ) • (Pi.single a 1 : ι → ℤ)) = fun i ↦
      if i = a then (M - 1 : ℤ) else 0 := by
    funext i
    by_cases h : i = a <;> simp [h]
  have hzv : z = fun i ↦ if i = μ ∨ i = ν then (M - 1 : ℤ) else 0 := by
    funext i
    rw [hz]
    by_cases h₁ : i = μ
    · subst h₁; simp [hμν]
    · by_cases h₂ : i = ν
      · subst h₂; simp [h₁]
      · simp [h₁, h₂]
  have hz0 : ZMod.torusLift (ZMod.torusCast M z) = z := by
    refine hlift (fun i ↦ ?_) (fun i ↦ ?_) <;> rw [hzv] <;> dsimp only <;> split_ifs <;> omega
  have hμ' : z + Pi.single μ 1 = (M : ℤ) • Pi.single μ 1 + (M - 1 : ℤ) • Pi.single ν 1 := by
    funext i
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp_all
  have hν' : z + Pi.single ν 1 = (M : ℤ) • Pi.single ν 1 + (M - 1 : ℤ) • Pi.single μ 1 := by
    funext i
    simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp_all
  have hcast (a b : ι) : ZMod.torusCast M ((M : ℤ) • Pi.single a 1 + (M - 1 : ℤ) • Pi.single b 1) =
      ZMod.torusCast M ((M - 1 : ℤ) • Pi.single b 1) := by
    rw [map_add, ZMod.torusCast_smul_self, zero_add]
  have hlb (b : ι) : ZMod.torusLift (ZMod.torusCast M ((M - 1 : ℤ) • (Pi.single b 1 : ι → ℤ))) =
      (M - 1 : ℤ) • Pi.single b 1 := by
    refine hlift (fun i ↦ ?_) (fun i ↦ ?_) <;> rw [hsing] <;> dsimp only <;> split_ifs <;> omega
  -- the wraps of the two links that leave the wrapped cells
  have hwrap (a b : ι) (hab : a ≠ b) :
      torusWrap (⟨ZMod.torusCast M ((M : ℤ) • Pi.single a 1 + (M - 1 : ℤ) • Pi.single b 1), b⟩ :
        LatticeLink (ι → ZMod M) ι) = (M : ℤ) • Pi.single b 1 := by
    have ht : ZMod.torusCast M ((M : ℤ) • Pi.single a 1 + (M - 1 : ℤ) • Pi.single b 1) +
        Pi.single b 1 = ZMod.torusCast M ((M : ℤ) • (Pi.single a 1 + Pi.single b 1)) := by
      rw [← ZMod.torusCast_single, ← map_add]
      congr 1
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> simp_all
    simp only [torusWrap, LatticeLink.target_mk]
    rw [ht, ZMod.torusCast_smul_self, ZMod.torusLift_zero, sub_zero, hcast, hlb]
    funext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    split_ifs <;> simp_all
  have hθ (u v : ι → ℤ) : θ ((M : ℤ) • u) ((M : ℤ) • v) = (M : ℝ) ^ 2 * θ u v := by
    rw [map_zsmul, map_zsmul, AddMonoidHom.smul_apply, zsmul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  have d₁ (w : ι → ℤ) : θ (z - ZMod.torusLift (ZMod.torusCast M z)) w = 0 := by
    rw [hz0, sub_self, map_zero, AddMonoidHom.zero_apply]
  have d₂ (a b : ι) (hab : a ≠ b) (h' : z + Pi.single a 1 =
      (M : ℤ) • Pi.single a 1 + (M - 1 : ℤ) • Pi.single b 1) :
      θ (z + Pi.single a 1 - ZMod.torusLift (ZMod.torusCast M (z + Pi.single a 1)))
        (torusWrap (⟨ZMod.torusCast M (z + Pi.single a 1), b⟩ : LatticeLink (ι → ZMod M) ι)) =
        (M : ℝ) ^ 2 * θ (Pi.single a 1) (Pi.single b 1) := by
    rw [h', hwrap a b hab, hcast, hlb, add_sub_cancel_right, hθ]
  rw [torusCurvatureField_torusCast, torusCurvatureField_torusCast, torusCurvatureField_torusCast,
    torusCurvatureField_torusCast, d₁, d₁, d₂ μ ν hμν hμ', d₂ ν μ hμν.symm hν']
  have hG : transitionGauge M θ κ (z + Pi.single ν 1 + Pi.single μ 1) =
      transitionGauge M θ κ (z + Pi.single μ 1 + Pi.single ν 1) := by
    rw [add_right_comm]
  simp only [Pi.sub_apply, Abelian.gradient_apply, LatticeLink.target_mk, linearCurvatureField,
    map_add, AddMonoidHom.add_apply, hG]
  ring

end Torus

/-! ### The block average of the constant curvature fields -/

section Average

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The abelian block average of `B_{θ,c}`**: from `y` it is `θ(y, L e_μ)` plus its value from
`0`. -/
theorem blockAverage_linearCurvatureField (L : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)
    (y : ι → ℤ) (μ : ι) :
    Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) y μ =
      θ y (L • Pi.single μ 1) +
        Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) 0 μ := by
  have hloop (n : ι → ℤ) (Γ Γ' : List (ι × Bool)) (hΓ : Γ ∈ contourFamily n)
      (hΓ' : Γ' ∈ contourFamily n) :
      Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) y (blockLoopWord L μ Γ Γ') =
        Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) 0 (blockLoopWord L μ Γ Γ') := by
    have h := pathSum_linearCurvatureField_add θ c 0 y (blockLoopWord L μ Γ Γ')
    rw [zero_add, pathEnd_blockLoopWord hΓ hΓ', map_zero, add_zero] at h
    exact h
  have hstraight := pathSum_linearCurvatureField_add θ c 0 y (List.replicate L (μ, true))
  rw [zero_add, pathEnd_replicate, zero_add] at hstraight
  rw [Abelian.blockAverage, Abelian.blockAverage, hstraight]
  have hsum : ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) y (blockLoopWord L μ Γ Γ') =
      ∑ n ∈ blockOffsets L, ((L : ℝ) ^ Fintype.card ι)⁻¹ *
      ∑ Γ ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
        ∑ Γ' ∈ contourFamily n, ((#(contourFamily n) : ℝ))⁻¹ *
          Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ c) 0
            (blockLoopWord L μ Γ Γ') :=
    Finset.sum_congr rfl fun n _ ↦ congrArg _ <| Finset.sum_congr rfl fun Γ hΓ ↦ congrArg _ <|
      Finset.sum_congr rfl fun Γ' hΓ' ↦ by rw [hloop n Γ Γ' hΓ hΓ']
  rw [hsum]
  ring

variable (L : ℕ) in
/-- **The twist of the averaged field**: `c'_μ = θ(h, L e_μ) + (M B_{θ,c})(0, μ)`, `h` the offset
`⌊L/2⌋` of the block centres. -/
noncomputable def blockTwist (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (μ : ι) : ℝ :=
  θ (fun _ ↦ ((L / 2 : ℕ) : ℤ)) (L • Pi.single μ 1) +
    Abelian.blockAverage (Pi.single · 1) L (linearCurvatureField θ c) 0 μ

variable (L) in
/-- The path sum of the curvature `θ` around the loop `t` of the double-contour average. -/
noncomputable def loopFlux (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (μ : ι)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) : ℝ :=
  Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) 0 (blockLoopWord L μ t.2.1 t.2.2)

omit [Fintype ι] in
theorem loopFlux_smul (L : ℕ) (r : ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (μ : ι)
    (t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)) :
    loopFlux L (r • θ) μ t = r * loopFlux L θ μ t := by
  have h : linearCurvatureField (r • θ) 0 = r • linearCurvatureField θ (0 : ι → ℝ) := by
    funext l
    simp [linearCurvatureField]
  rw [loopFlux, loopFlux, h, Abelian.pathSum_smul, smul_eq_mul]

omit [Fintype ι] in
theorem linearCurvatureField_add_zero (θ₁ θ₂ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) :
    linearCurvatureField (θ₁ + θ₂) 0 = linearCurvatureField θ₁ 0 + linearCurvatureField θ₂ 0 := by
  funext l
  simp only [linearCurvatureField, AddMonoidHom.add_apply, Pi.add_apply, Pi.zero_apply, add_zero]

omit [Fintype ι] in
/-- **The symmetric part of the curvature form is a gauge**: for `S` symmetric, `B_{S,0}` is the
gradient of `x ↦ S(x, x) / 2` plus the constant field `-S(e_μ, e_μ) / 2`. Two forms with the same
antisymmetric part, such as the symmetric gauge `θ = f / 2` of [Y] Def 10.6 (`a⁰_f`) and the
Landau gauge (`landauForm`), give gauge-equivalent fields up to a constant twist. -/
theorem linearCurvatureField_of_symm (S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (hS : ∀ v w, S v w = S w v) :
    linearCurvatureField S 0 = Abelian.gradient (Pi.single · 1) (fun x ↦ S x x / 2) +
      linearCurvatureField 0 (fun μ ↦ -(S (Pi.single μ 1) (Pi.single μ 1) / 2)) := by
  funext l
  simp only [linearCurvatureField, Pi.add_apply, Abelian.gradient_apply, LatticeLink.target,
    map_add, AddMonoidHom.add_apply, AddMonoidHom.zero_apply, Pi.zero_apply, add_zero, zero_add]
  rw [hS (Pi.single l.dir 1) l.site]
  ring

omit [Fintype ι] in
/-- **The path sums of `B_{θ,0}` around closed paths read the antisymmetric part
`(θ - θᵀ) / 2` of `θ` only.** -/
theorem pathSum_linearCurvatureField_eq_antisymm [Finite ι] (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    {x : ι → ℤ} {w : List (ι × Bool)} (hw : pathEnd (Pi.single · 1) x w = x) :
    Abelian.pathSum (Pi.single · 1) (linearCurvatureField θ 0) x w =
      Abelian.pathSum (Pi.single · 1)
        (linearCurvatureField ((1 / 2 : ℝ) • (θ - θ.flip)) 0) x w := by
  set S : (ι → ℤ) →+ (ι → ℤ) →+ ℝ := (1 / 2 : ℝ) • (θ + θ.flip) with hSdef
  have hS : ∀ v w, S v w = S w v := fun v w ↦ by
    simp only [hSdef, AddMonoidHom.smul_apply, AddMonoidHom.add_apply, AddMonoidHom.flip_apply]
    ring
  have hsplit : θ = (1 / 2 : ℝ) • (θ - θ.flip) + S := by
    refine AddMonoidHom.ext fun v ↦ AddMonoidHom.ext fun w ↦ ?_
    simp only [hSdef, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.flip_apply, smul_eq_mul]
    ring
  have hzero : Abelian.pathSum (Pi.single · 1) (linearCurvatureField S 0) x w = 0 := by
    rw [linearCurvatureField_of_symm S hS, Abelian.pathSum_add, Abelian.pathSum_gradient, hw,
      sub_self, zero_add, pathSum_linearCurvatureField_eq_of_pathEnd_eq 0 _ hw]
    have h0 : linearCurvatureField (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (0 : ι → ℝ) = 0 := by
      funext l
      simp [linearCurvatureField]
    rw [h0, Abelian.pathSum_zero]
  conv_lhs => rw [hsplit, linearCurvatureField_add_zero, Abelian.pathSum_add, hzero, add_zero]

omit [Fintype ι] in
/-- The sites of the links of a path of length `ℓ` from `x` are within `ℓ` of `x` in every
coordinate. -/
theorem abs_site_sub_le_of_mem_pathLinks {x : ι → ℤ} {w : List (ι × Bool)}
    {l : LatticeLink (ι → ℤ) ι} (hl : l ∈ pathLinks (Pi.single · 1) x w) (ν : ι) :
    |l.site ν - x ν| ≤ w.length := by
  induction w generalizing x with
  | nil => simp [pathLinks_nil] at hl
  | cons s w ih =>
    rw [pathLinks_cons, List.mem_cons] at hl
    obtain ⟨μ, b⟩ := s
    have hstep : |stepTarget (Pi.single · 1) x (μ, b) ν - x ν| ≤ 1 := by
      by_cases h : ν = μ <;> cases b <;> simp [stepTarget, h]
    rcases hl with rfl | hl
    · have : |(stepLink (Pi.single · 1) x (μ, b)).site ν - x ν| ≤ 1 := by
        by_cases h : ν = μ <;> cases b <;> simp [stepLink, h]
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      have := Nat.cast_nonneg (α := ℤ) w.length
      linarith
    · have h₁ := ih hl
      have h₂ := abs_sub_le (l.site ν) (stepTarget (Pi.single · 1) x (μ, b) ν) (x ν)
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

variable (ι) in
/-- The constant of the loop flux bound: `d ℓ² / 2`, `ℓ = 2 (d + 1) L` the bound on the length of
the loops of the average. -/
noncomputable def loopFluxConst (L : ℕ) : ℝ :=
  Fintype.card ι * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 / 2

omit [DecidableEq ι] in
theorem loopFluxConst_nonneg (L : ℕ) : 0 ≤ loopFluxConst ι L := by
  unfold loopFluxConst
  positivity

variable (L : ℕ) in
/-- **The seam phase of the averaged field**: `κ'(v) = θ(L v, h) + κ(L v)`, `h` the offset `⌊L/2⌋`
of the block centres. -/
noncomputable def blockSeam (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : (ι → ℤ) →+ ℝ) :
    (ι → ℤ) →+ ℝ :=
  AddMonoidHom.mk' (fun v ↦ θ ((L : ℤ) • v) (fun _ ↦ ((L / 2 : ℕ) : ℤ)) + κ ((L : ℤ) • v))
    fun v w ↦ by simp only [smul_add, map_add, AddMonoidHom.add_apply]; ring

omit [Fintype ι] [DecidableEq ι] in
theorem blockSeam_apply (L : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : (ι → ℤ) →+ ℝ)
    (v : ι → ℤ) :
    blockSeam L θ κ v = θ ((L : ℤ) • v) (fun _ ↦ ((L / 2 : ℕ) : ℤ)) + κ ((L : ℤ) • v) :=
  rfl

/-- **The constant curvature fields are closed under the block average**: with the flux quantized
along `t₀` on `(ℤ/LN)^ι` and the loops of the average within `π`, the averaged field of
`exp (i T_{θ,c,κ} t₀)` is `exp (i T_{L²θ, c', κ'} t₀)` on `(ℤ/N)^ι`, `c' = blockTwist L θ c`,
`κ' = blockSeam L θ κ`. -/
theorem torusBlockAverageMap_lineField_torusCurvatureField {L N : ℕ} [NeZero L] [NeZero N]
    {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsFluxQuantizedAlong (L * N) θ t₀)
    (hsmall : ∀ μ, ∀ t ∈ loopIndex L, ‖loopFlux L θ μ t • t₀‖ < Real.pi) (c : ι → ℝ)
    (κ : (ι → ℤ) →+ ℝ) :
    torusBlockAverageMap L N (lineField t₀ (torusCurvatureField (L * N) θ c κ)) =
      lineField t₀ (torusCurvatureField N ((L ^ 2 : ℝ) • θ) (blockTwist L θ c)
        (blockSeam L θ κ)) := by
  funext l
  obtain ⟨z, μ⟩ := l
  set h : ι → ℤ := fun _ ↦ ((L / 2 : ℕ) : ℤ) with hh
  set zt := ZMod.torusLift z with hzt
  set wt := ZMod.torusLift (z + Pi.single μ 1) with hwt
  set y : ι → ℤ := (L : ℤ) • zt + h with hy
  have hL : (0 : ℤ) < L := by exact_mod_cast NeZero.pos L
  have hh2 : ((L / 2 : ℕ) : ℤ) < L := by exact_mod_cast Nat.div_lt_self (NeZero.pos L) one_lt_two
  -- the points `L x̃ + h` of the fundamental domain of the fine torus
  have hdom {x : ι → ZMod N} :
      (∀ i, 0 ≤ ((L : ℤ) • ZMod.torusLift x + h) i) ∧
        ∀ i, ((L : ℤ) • ZMod.torusLift x + h) i < ((L * N : ℕ) : ℤ) := by
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · have := ZMod.torusLift_nonneg x i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh]
      positivity
    · have := ZMod.torusLift_lt x i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hh, Nat.cast_mul]
      nlinarith
  have hcentre : ZMod.torusCast (L * N) y = torusBlockCenter L N z := by
    funext ν
    have hyν : y ν = ((L * (z ν).val + L / 2 : ℕ) : ℤ) := by
      rw [hy]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hzt, ZMod.torusLift_apply,
        Nat.cast_add, Nat.cast_mul, hh]
    rw [ZMod.torusCast_apply, hyν, Int.cast_natCast]
    rfl
  set B := linearCurvatureField θ c with hB
  set G := transitionGauge (L * N) θ κ with hG
  have hpull : (fun l : LatticeLink (ι → ℤ) ι ↦
      lineField t₀ (torusCurvatureField (L * N) θ c κ) ⟨ZMod.torusCast (L * N) l.site, l.dir⟩) =
        lineField t₀ (B - Abelian.gradient (Pi.single · 1) G) :=
    funext fun l ↦ lineField_torusCurvatureField_torusCast hq c κ l
  have hba := blockAverage_comp_map (ZMod.torusCast (L * N)) (ZMod.torusCast_single (L * N)) L
    (lineField t₀ (torusCurvatureField (L * N) θ c κ)) y μ
  rw [hpull, hcentre] at hba
  -- the transition gauge at the ends of the coarse link
  have hG₀ : G y = 0 := by
    have h₀ := transitionGauge_add_smul (L * N) θ κ (hdom (x := z)).1 (hdom (x := z)).2 0
    rw [smul_zero, add_zero] at h₀
    rw [hG, h₀]
    simp
  set q : ι → ℤ := fun i ↦ (zt + Pi.single μ 1 : ι → ℤ) i / N
  have hzq : zt + Pi.single μ 1 = wt + (N : ℤ) • q := by
    have h₁ := ZMod.eq_torusLift_torusCast_add_smul N (zt + Pi.single μ 1)
    rwa [map_add, hzt, ZMod.torusCast_torusLift, ZMod.torusCast_single] at h₁
  have hG₁ : G (y + L • Pi.single μ 1) =
      θ ((L : ℤ) • (N : ℤ) • q) ((L : ℤ) • wt + h) + κ ((L : ℤ) • (N : ℤ) • q) := by
    have e : y + L • Pi.single μ 1 = ((L : ℤ) • wt + h) + ((L * N : ℕ) : ℤ) • q := by
      rw [← Nat.cast_smul_eq_nsmul ℤ L, hy, Nat.cast_mul, mul_smul]
      calc (L : ℤ) • zt + h + (L : ℤ) • Pi.single μ 1 = (L : ℤ) • (zt + Pi.single μ 1) + h := by
            rw [smul_add]; abel
        _ = _ := by rw [hzq, smul_add]; abel
    rw [hG, e, transitionGauge_add_smul (L * N) θ κ (hdom (x := z + Pi.single μ 1)).1
      (hdom (x := z + Pi.single μ 1)).2 q, Nat.cast_mul, mul_smul]
  -- the loops of the average are those of `B_{θ,c}`
  have hloops : ∀ t ∈ loopIndex L, ‖Abelian.pathSum (Pi.single · 1)
      (B - Abelian.gradient (Pi.single · 1) G) y (blockLoopWord L μ t.2.1 t.2.2) • t₀‖ <
        Real.pi := by
    intro t ht
    obtain ⟨n, Γ, Γ'⟩ := t
    have hm := Finset.mem_sigma.1 ht
    have hp := Finset.mem_product.1 hm.2
    have hclose := pathEnd_blockLoopWord (e := (Pi.single · (1 : ℤ))) (L := L) (μ := μ) hp.1
      hp.2 y
    rw [Abelian.pathSum_sub_gradient_of_pathEnd_eq B G hclose, hB,
      pathSum_linearCurvatureField_eq_of_pathEnd_eq θ c hclose]
    have h0 := pathSum_linearCurvatureField_add θ 0 0 y (blockLoopWord L μ Γ Γ')
    rw [zero_add, pathEnd_blockLoopWord hp.1 hp.2, map_zero, add_zero] at h0
    rw [h0]
    exact hsmall μ _ ht
  have hval : Abelian.blockAverage (Pi.single · 1) L B y μ =
      ((L ^ 2 : ℝ) • θ) zt (Pi.single μ 1) + blockTwist L θ c μ := by
    rw [hB, blockAverage_linearCurvatureField, blockTwist, hy, map_add θ, AddMonoidHom.add_apply,
      map_zsmul θ (L : ℤ) zt, AddMonoidHom.zsmul_apply,
      map_nsmul (θ zt) L (Pi.single μ 1), AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]
    generalize θ zt (Pi.single μ 1) = x
    simp only [smul_eq_mul, zsmul_eq_mul, nsmul_eq_mul, hh]
    push_cast
    ring
  have hwrap : torusWrap (⟨z, μ⟩ : LatticeLink (ι → ZMod N) ι) = (N : ℤ) • q := by
    simp only [torusWrap, LatticeLink.target_mk, ← hzt, ← hwt]
    rw [hzq]
    abel
  change blockAverage (Pi.single · 1) L _ (torusBlockCenter L N z) μ = _
  rw [← hba, blockAverage_lineField _ L t₀ _ y μ hloops]
  change _ = selfAdjoint.expUnitary (torusCurvatureField N ((L ^ 2 : ℝ) • θ) (blockTwist L θ c)
    (blockSeam L θ κ) ⟨z, μ⟩ • t₀)
  congr 2
  have key : θ ((L : ℤ) • (N : ℤ) • q) ((L : ℤ) • wt + h) =
      ((L ^ 2 : ℝ) • θ) ((N : ℤ) • q) wt + θ ((L : ℤ) • (N : ℤ) • q) h := by
    rw [map_add, map_zsmul θ (L : ℤ) ((N : ℤ) • q), AddMonoidHom.zsmul_apply,
      AddMonoidHom.zsmul_apply, map_zsmul (θ ((N : ℤ) • q)) (L : ℤ) wt]
    simp only [AddMonoidHom.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  rw [sub_eq_add_neg, ← map_neg, Abelian.blockAverage_add, Abelian.blockAverage_gradient, hval,
    Pi.neg_apply, Pi.neg_apply, hG₀, hG₁, key, torusCurvatureField, hwrap, blockSeam_apply]
  simp only [LatticeLink.target_mk, ← hwt, ← hzt, hh]
  ring

end Average

/-! ### Along the tower -/

section Tower

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

/-- The path sum of the antisymmetric part of `θ` along a word of length at most `2 (d + 1) L`
from `0`. -/
theorem abs_pathSum_antisymm_le {L : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {Θ : ℝ}
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (hΘ0 : 0 ≤ Θ) {w : List (ι × Bool)}
    (hlen : w.length ≤ 2 * Fintype.card ι * L + 2 * L) :
    ‖Abelian.pathSum (Pi.single · 1) (linearCurvatureField ((1 / 2 : ℝ) • (θ - θ.flip)) 0) 0 w‖ ≤
      loopFluxConst ι L * Θ := by
  have hℓ0 : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have hFb (ν κ : ι) : |((1 / 2 : ℝ) • (θ - θ.flip)) (Pi.single ν 1) (Pi.single κ 1)| ≤ Θ / 2 := by
    have h := hΘ ν κ
    have e : ((1 / 2 : ℝ) • (θ - θ.flip)) (Pi.single ν 1) (Pi.single κ 1) =
        (θ (Pi.single ν 1) (Pi.single κ 1) - θ (Pi.single κ 1) (Pi.single ν 1)) / 2 := by
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.sub_apply, AddMonoidHom.flip_apply,
        smul_eq_mul]
      ring
    rw [e, abs_div, abs_two]
    linarith
  have hlink : ∀ l ∈ pathLinks (Pi.single · 1) 0 w,
      ‖linearCurvatureField ((1 / 2 : ℝ) • (θ - θ.flip)) 0 l‖ ≤
        Fintype.card ι * (w.length * (Θ / 2)) := by
    intro l hl
    have hexp := LinearMap.pi_apply_eq_sum_univ
      (((1 / 2 : ℝ) • (θ - θ.flip)).flip (Pi.single l.dir 1)).toIntLinearMap l.site
    simp only [AddMonoidHom.coe_toIntLinearMap, AddMonoidHom.flip_apply, zsmul_eq_mul] at hexp
    have hsingle (ν : ι) : (fun j ↦ if ν = j then (1 : ℤ) else 0) = Pi.single ν 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    simp only [hsingle] at hexp
    simp only [linearCurvatureField, Pi.zero_apply, add_zero, Real.norm_eq_abs]
    rw [hexp]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ ν ∈ (Finset.univ : Finset ι),
        |(l.site ν : ℝ) * ((1 / 2 : ℝ) • (θ - θ.flip)) (Pi.single ν 1) (Pi.single l.dir 1)| ≤
          w.length * (Θ / 2) := by
      intro ν _
      have h₁ : |(l.site ν : ℝ)| ≤ w.length := by
        have := abs_site_sub_le_of_mem_pathLinks hl ν
        simp only [Pi.zero_apply, sub_zero] at this
        exact_mod_cast this
      rw [abs_mul]
      exact mul_le_mul h₁ (hFb ν l.dir) (abs_nonneg _) hℓ0
    refine (Finset.sum_le_sum hterm).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (Abelian.norm_pathSum_le hlink).trans ?_
  have hC : (w.length : ℝ) ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) := by
    have h : (w.length : ℝ) ≤ 2 * Fintype.card ι * L + 2 * L := by exact_mod_cast hlen
    push_cast
    linarith
  have hsq : (w.length : ℝ) * w.length ≤ ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 := by
    rw [← sq]
    exact pow_le_pow_left₀ hℓ0 hC 2
  have h2 : (0 : ℝ) ≤ Fintype.card ι * Θ / 2 := by positivity
  have e : (w.length : ℝ) * (Fintype.card ι * (w.length * (Θ / 2))) =
      Fintype.card ι * Θ / 2 * (w.length * w.length) := by ring
  rw [e, loopFluxConst]
  calc Fintype.card ι * Θ / 2 * ((w.length : ℝ) * w.length) ≤
        Fintype.card ι * Θ / 2 * ((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq h2
    _ = _ := by ring

/-- **The loop fluxes are bounded by the curvatures**: `|Φ_t| ≤ d ℓ² Θ / 2` for the loops `t` of
the average, `Θ` a bound on the curvatures `|θ(e_μ, e_ν) - θ(e_ν, e_μ)|`. -/
theorem abs_loopFlux_le {L : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {Θ : ℝ}
    (hΘ : ∀ μ ν : ι, |θ (Pi.single μ 1) (Pi.single ν 1) - θ (Pi.single ν 1) (Pi.single μ 1)| ≤ Θ)
    (μ : ι) {t : Σ _ : ι → ℤ, List (ι × Bool) × List (ι × Bool)} (ht : t ∈ loopIndex L) :
    |loopFlux L θ μ t| ≤ loopFluxConst ι L * Θ := by
  obtain ⟨hn, hΓ, hΓ'⟩ := mem_loopIndex.1 ht
  have hclose := pathEnd_blockLoopWord (e := (Pi.single · (1 : ℤ))) (L := L) (μ := μ) hΓ hΓ' 0
  have hlen := Abelian.length_blockLoopWord_le hn hΓ hΓ' μ
  rw [loopFlux, pathSum_linearCurvatureField_eq_antisymm θ hclose, ← Real.norm_eq_abs]
  exact abs_pathSum_antisymm_le hΘ ((abs_nonneg _).trans (hΘ μ μ)) hlen

variable (L) in
/-- **The twists of the tower**: `c^{(0)} = c` on the finest torus and
`c^{(d+1)} = blockTwist L ((L²)^d θ) c^{(d)}` at depth `d + 1`. -/
noncomputable def towerTwist (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) : ℕ → ι → ℝ
  | 0 => c
  | d + 1 => blockTwist L (((L : ℝ) ^ 2) ^ d • θ) (towerTwist θ c d)

variable (L) in
/-- **The seam phases of the tower**: `κ^{(0)} = κ` on the finest torus and
`κ^{(d+1)} = blockSeam L ((L²)^d θ) κ^{(d)}` at depth `d + 1`. -/
noncomputable def towerSeam (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (κ : (ι → ℤ) →+ ℝ) :
    ℕ → (ι → ℤ) →+ ℝ
  | 0 => κ
  | d + 1 => blockSeam L (((L : ℝ) ^ 2) ^ d • θ) (towerSeam θ κ d)

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The quantization of the levels**: if `θ` is quantized on the finest torus, `(L²)^{K-j} θ` is
quantized on the torus of level `j`. -/
theorem IsFluxQuantizedAlong.level {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ} {t₀ : selfAdjoint A}
    (hq : IsFluxQuantizedAlong (towerSize L N K) θ t₀) {j : ℕ} (hj : j ≤ K) :
    IsFluxQuantizedAlong (towerSize L N j) (((L : ℝ) ^ 2) ^ (K - j) • θ) t₀ := by
  induction hj using Nat.decreasingInduction with
  | self => simpa using hq
  | of_succ j hjK ih =>
    have h := IsFluxQuantizedAlong.sq_smul (L := L) (M := towerSize L N j) ih
    rwa [smul_smul, ← pow_succ', show K - (j + 1) + 1 = K - j by omega] at h

/-- **The averaged fields of a constant curvature field along the tower**: with the flux
quantized along `t₀` on the finest torus and the loops of the averages of every level within `π`,
the averaged field of level `i ≤ K` of `exp (i T_{θ,c,κ} t₀)` is the constant curvature field
`exp (i T_{(L²)^{K-i} θ, c^{(K-i)}, κ^{(K-i)}} t₀)` of the torus of level `i`. -/
theorem levelFieldN_lineField_torusCurvatureField {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}
    {t₀ : selfAdjoint A} (hq : IsFluxQuantizedAlong (towerSize L N K) θ t₀)
    (hsmall : ∀ d < K, ∀ μ, ∀ t ∈ loopIndex L,
      ‖loopFlux L (((L : ℝ) ^ 2) ^ d • θ) μ t • t₀‖ < Real.pi)
    (c : ι → ℝ) (κ : (ι → ℤ) →+ ℝ) {i : ℕ} (hi : i ≤ K) :
    levelFieldN A L N K (lineField t₀ (torusCurvatureField (towerSize L N K) θ c κ)) i =
      lineField t₀ (torusCurvatureField (towerSize L N i) (((L : ℝ) ^ 2) ^ (K - i) • θ)
        (towerTwist L θ c (K - i)) (towerSeam L θ κ (K - i))) := by
  induction hi using Nat.decreasingInduction with
  | self => simp [towerTwist, towerSeam]
  | of_succ i hiK ih =>
    rw [levelFieldN_succ _ hiK, ih]
    have hd : K - i = K - (i + 1) + 1 := by omega
    have hq' := hq.level (L := L) (N := N) (show i + 1 ≤ K by omega)
    have h := torusBlockAverageMap_lineField_torusCurvatureField (L := L)
      (N := towerSize L N i) hq' (hsmall (K - (i + 1)) (by omega))
      (towerTwist L θ c (K - (i + 1))) (towerSeam L θ κ (K - (i + 1)))
    rw [hd, towerTwist, towerSeam, pow_succ' ((L : ℝ) ^ 2) (K - (i + 1)), ← smul_smul]
    exact h

end Tower

/-! ### The averaging data at the constant curvature background -/

section Jets

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N]

variable (L N K) in
/-- **The constant curvature background of curvature `s θ` and twist `s c`** on the finest torus
of the tower: `exp (i T_{sθ, sc, 0} t₀)`, with transition functions across the seams. At the
fluxes `s` quantized along `t₀` its averaged fields are constant curvature fields
(`levelFieldN_lineField_torusCurvatureField`). -/
noncomputable def curvatureBackground (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (s : ℝ) : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
  lineField t₀ (torusCurvatureField (towerSize L N K) (s • θ) (s • c) 0)

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem curvatureBackground_zero (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) : curvatureBackground (ι := ι) L N K t₀ θ c 0 = 1 := by
  funext l
  simp [curvatureBackground, lineField, torusCurvatureField_zero, selfAdjoint.expUnitary_zero]

omit [Fintype ι] [NeZero L] [NeZero N] in
theorem coe_curvatureBackground_apply (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (c : ι → ℝ) (s : ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (curvatureBackground L N K t₀ θ c s l : A) =
      NormedSpace.exp (s • (I • (torusCurvatureField (towerSize L N K) θ c 0 l • (t₀ : A)))) := by
  have h := torusCurvatureField_smul (towerSize L N K) s θ c 0
  rw [smul_zero] at h
  simp only [curvatureBackground, lineField, h, selfAdjoint.expUnitary_coe, selfAdjoint.val_smul,
    Pi.smul_apply, smul_eq_mul]
  congr 1
  rw [mul_smul, smul_comm s I]

/-- The twisted background `(s, Y) ↦ exp (i Y) U_{sθ, sc}` is jointly analytic. -/
theorem analyticAt_coe_twistField_curvatureBackground (t₀ : selfAdjoint A)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
    (p₀ : ℝ × FineField ι A L N K) :
    AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      (twistField (curvatureBackground L N K t₀ θ c p.1) p.2 l : A)) p₀ := by
  have h₁ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      (twistField (1 : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) p.2 l : A)) p₀ :=
    (analyticAt_coe_twistField 1 l p₀.2).comp analyticAt_snd
  have h₂ : AnalyticAt ℝ (fun p : ℝ × FineField ι A L N K ↦
      (curvatureBackground L N K t₀ θ c p.1 l : A)) p₀ := by
    simp only [coe_curvatureBackground_apply]
    exact (NormedSpace.exp_analytic (𝕂 := ℝ) _).comp (analyticAt_fst.smul analyticAt_const)
  refine (h₁.mul h₂).congr (Eventually.of_forall fun p ↦ ?_)
  simp [twistField]

end Jets

/-! ### The jets of the linearised averages at the constant curvature background -/

section JetsTower

variable {A : Type*} [CStarAlgebra A] {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}
  [NeZero L] [NeZero N] (t₀ : selfAdjoint A) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (c : ι → ℝ)

/-- **A family of field coordinates analytic in `(s, Y)` has derivatives in `Y` analytic in `s`**:
if `G : ℝ × E → (X → selfAdjoint A)` is analytic near `(0, 0)` and `G s = G (s, ·)`, then for
every `Y`, `s ↦ fderiv (G (s, ·)) 0 Y` is analytic at `0`. The derivative is read through the
direction `τ ↦ (s, τ Y)`, so that no space of operators on self-adjoint fields enters. -/
theorem analyticAt_fderiv_apply_of_analyticAt {E X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Fintype X] {G : ℝ × E → X → selfAdjoint A} (hG : AnalyticAt ℝ G (0, 0))
    (Y : E) : AnalyticAt ℝ (fun s ↦ fderiv ℝ (fun Z ↦ G (s, Z)) 0 Y) 0 := by
  -- the coordinates in `A` along the line
  set H : ℝ × ℝ → X → A := fun q x ↦ (G (q.1, q.2 • Y) x : A) with hH
  have hlin : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ ((q.1, q.2 • Y) : ℝ × E)) (0, 0) :=
    analyticAt_fst.prod (analyticAt_snd.smul analyticAt_const)
  have hHa : AnalyticAt ℝ H (0, 0) := by
    refine analyticAt_pi_iff.2 fun x ↦ ?_
    have h1 : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ G (q.1, q.2 • Y)) (0, 0) :=
      hG.comp_of_eq (f := fun q : ℝ × ℝ ↦ ((q.1, q.2 • Y) : ℝ × E)) hlin (by simp)
    exact ((((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ selfAdjoint A) x)).analyticAt _).comp
        h1
  -- for `s` near `0`, the derivative in `Y` is the derivative of `H` in the second variable
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ x, ((fderiv ℝ (fun Z ↦ G (s, Z)) 0 Y x : selfAdjoint A) : A) =
      fderiv ℝ H (s, 0) (0, 1) x := by
    have hpt : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × E)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    have hpt' : Tendsto (fun s : ℝ ↦ ((s, 0) : ℝ × ℝ)) (𝓝 0) (𝓝 (0, 0)) :=
      (continuous_id.prodMk continuous_const).tendsto' _ _ rfl
    filter_upwards [hpt.eventually hG.eventually_analyticAt,
      hpt'.eventually hHa.eventually_analyticAt] with s hs hs' x
    have hGs : HasFDerivAt (fun Z ↦ G (s, Z)) (fderiv ℝ (fun Z ↦ G (s, Z)) 0) 0 :=
      (hs.differentiableAt.comp (0 : E) (hasFDerivAt_prodMk_right s (0 : E)).differentiableAt
        ).hasFDerivAt
    have h₁ : HasDerivAt (fun τ : ℝ ↦ ((G (s, τ • Y) x : selfAdjoint A) : A))
        ((fderiv ℝ (fun Z ↦ G (s, Z)) 0 Y x : selfAdjoint A) : A) 0 := by
      have hτ : HasDerivAt (fun τ : ℝ ↦ τ • Y) Y 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
      have hGs' : HasFDerivAt (fun Z ↦ G (s, Z)) (fderiv ℝ (fun Z ↦ G (s, Z)) 0)
          ((0 : ℝ) • Y) := by
        rw [zero_smul]
        exact hGs
      have hc := HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := X → selfAdjoint A) (0 : ℝ)
        hGs' hτ
      exact (((selfAdjoint.submodule ℝ A).subtypeL : selfAdjoint A →L[ℝ] A).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ selfAdjoint A) x)).hasFDerivAt
          |>.comp_hasDerivAt (0 : ℝ) hc
    have h₂ : HasDerivAt (fun τ : ℝ ↦ H (s, τ) x) (fderiv ℝ H (s, 0) (0, 1) x) 0 := by
      have hτ : HasDerivAt (fun τ : ℝ ↦ ((s, τ) : ℝ × ℝ)) (0, 1) 0 :=
        (hasDerivAt_const (0 : ℝ) s).prodMk (hasDerivAt_id 0)
      have hc := hs'.differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hτ
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ A) x).hasFDerivAt
        |>.comp_hasDerivAt (0 : ℝ) hc
    exact h₁.unique h₂
  -- analyticity of the right-hand side, then of the self-adjoint values
  refine analyticAt_pi_iff.2 fun x ↦ AnalyticAt.of_coe_selfAdjoint ?_
  have h₃ : AnalyticAt ℝ (fun s : ℝ ↦ fderiv ℝ H ((s, 0) : ℝ × ℝ) (0, 1) x) 0 := by
    have h₄ : AnalyticAt ℝ (fun s : ℝ ↦ fderiv ℝ H ((s, 0) : ℝ × ℝ)) 0 :=
      hHa.fderiv.comp_of_eq (f := fun s : ℝ ↦ ((s, 0) : ℝ × ℝ))
        (analyticAt_id.prod analyticAt_const) rfl
    have h₅ : AnalyticAt ℝ (fun T : (ℝ × ℝ) →L[ℝ] (X → A) ↦ T (0, 1) x) (fderiv ℝ H (0, 0)) :=
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : X ↦ A) x)).comp
        (ContinuousLinearMap.apply ℝ (X → A) ((0, 1) : ℝ × ℝ))).analyticAt _
    exact h₅.comp_of_eq (f := fun s : ℝ ↦ fderiv ℝ H ((s, 0) : ℝ × ℝ)) h₄ rfl
  refine h₃.congr ?_
  filter_upwards [hev] with s hs
  exact (hs x).symm

/-- **The linearised averages at the constant curvature background are analytic in `s`**: for
every field `Y`, `s ↦ Q_i(U_{sθ, sc}) Y` is analytic at `s = 0`, for every level `i ≤ K`. -/
theorem analyticAt_towerAverageDeriv_curvatureBackground {i : ℕ} (hi : i ≤ K)
    (Y : FineField ι A L N K) :
    AnalyticAt ℝ (fun s ↦ towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set F : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField (curvatureBackground L N K t₀ θ c p.1) p.2 with hFdef
  set U : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ curvatureBackground L N K t₀ θ c p.1 with hUdef
  have hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) (0, 0) := fun l ↦
    analyticAt_coe_twistField_curvatureBackground t₀ θ c l _
  have hU : ∀ l, AnalyticAt ℝ (fun p ↦ (U p l : A)) (0, 0) := fun l ↦ by
    have h := analyticAt_coe_twistField_curvatureBackground (L := L) (N := N) (K := K) t₀ θ c l
      (0, 0)
    have h' := h.comp_of_eq (x := ((0 : ℝ), (0 : FineField ι A L N K)))
      (f := fun p : ℝ × FineField ι A L N K ↦ (p.1, (0 : FineField ι A L N K)))
      (analyticAt_fst.prod analyticAt_const) rfl
    refine h'.congr (Eventually.of_forall fun p ↦ ?_)
    simp [U, twistField_zero]
  have h1 : F (0, 0) = 1 := by simp [F, curvatureBackground_zero, twistField_zero]
  have h1' : U (0, 0) = 1 := by simp [U, curvatureBackground_zero]
  have hF0 : TowerLoopsNear A L N K r (F (0, 0)) := by rw [h1]; exact towerLoopsNear_one hr
  have hU0 : TowerLoopsNear A L N K r (U (0, 0)) := by rw [h1']; exact towerLoopsNear_one hr
  set G : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
    fun p c ↦ Unitary.argSelfAdjoint (levelFieldN A L N K (F p) i c *
      (levelFieldN A L N K (U p) i c)⁻¹) with hGdef
  have hG : AnalyticAt ℝ G (0, 0) := by
    refine analyticAt_pi_iff.2 fun c ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun p ↦ levelFieldN A L N K (F p) i c * (levelFieldN A L N K (U p) i c)⁻¹)
      ?_ ?_
    · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      refine (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hF hF0 hi c).mul ?_
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
        (analyticAt_coe_levelFieldN_of_arg (fun hf h₀ ↦ H hf h₀) hU hU0 hi c)
    · simp [h1, h1', levelFieldN_one, hr]
  -- near `s = 0` the coordinates are differentiable, so `Q_i` is their derivative
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), AnalyticAt ℝ G (s, 0) :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      hG.eventually_analyticAt
  refine (analyticAt_fderiv_apply_of_analyticAt hG Y).congr ?_
  filter_upwards [hev] with s hs
  have hd : DifferentiableAt ℝ (fun Z ↦ G (s, Z)) 0 :=
    hs.differentiableAt.comp (𝕜 := ℝ) (0 : FineField ι A L N K)
      ((differentiableAt_const s).prodMk differentiableAt_id)
  change fderiv ℝ (levelCoord (curvatureBackground L N K t₀ θ c s) i) 0 Y = _
  rw [(hasFDerivAt_levelCoord (U := curvatureBackground L N K t₀ θ c s) (i := i) hd).fderiv]

/-- **The linearised contour gauges at the constant curvature background are analytic in `s`**:
for every field `Y`, `s ↦ σ_m(U_{sθ, sc}) Y` is analytic at `s = 0`, for every depth `m ≤ K`. -/
theorem analyticAt_contourSliceDeriv_curvatureBackground (o : List ι) {m : ℕ} (hm : m ≤ K)
    (Y : FineField ι A L N K) :
    AnalyticAt ℝ (fun s ↦ contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y) 0 := by
  obtain ⟨r, hr, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  set F : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ twistField (curvatureBackground L N K t₀ θ c p.1) p.2 with hFdef
  set U : ℝ × FineField ι A L N K → LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A :=
    fun p ↦ curvatureBackground L N K t₀ θ c p.1 with hUdef
  have hF : ∀ l, AnalyticAt ℝ (fun p ↦ (F p l : A)) (0, 0) := fun l ↦
    analyticAt_coe_twistField_curvatureBackground t₀ θ c l _
  have hU : ∀ l, AnalyticAt ℝ (fun p ↦ (U p l : A)) (0, 0) := fun l ↦ by
    have h := analyticAt_coe_twistField_curvatureBackground (L := L) (N := N) (K := K) t₀ θ c l
      (0, 0)
    have h' := h.comp_of_eq (x := ((0 : ℝ), (0 : FineField ι A L N K)))
      (f := fun p : ℝ × FineField ι A L N K ↦ (p.1, (0 : FineField ι A L N K)))
      (analyticAt_fst.prod analyticAt_const) rfl
    refine h'.congr (Eventually.of_forall fun p ↦ ?_)
    simp [U, twistField_zero]
  have h1 : F (0, 0) = 1 := by simp [F, curvatureBackground_zero, twistField_zero]
  have h1' : U (0, 0) = 1 := by simp [U, curvatureBackground_zero]
  have hF0 : TowerLoopsNear A L N K r (F (0, 0)) := by rw [h1]; exact towerLoopsNear_one hr
  have hU0 : TowerLoopsNear A L N K r (U (0, 0)) := by rw [h1']; exact towerLoopsNear_one hr
  set G : ℝ × FineField ι A L N K → (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
    fun p x ↦ Unitary.argSelfAdjoint ((averageFrame A L N K o (U p) m x)⁻¹ *
      averageFrame A L N K o (F p) m x) with hGdef
  have hG : AnalyticAt ℝ G (0, 0) := by
    refine analyticAt_pi_iff.2 fun x ↦ AnalyticAt.of_coe_selfAdjoint ?_
    refine H (f := fun p ↦ (averageFrame A L N K o (U p) m x)⁻¹ *
      averageFrame A L N K o (F p) m x) ?_ ?_
    · simp only [Submonoid.coe_mul, ← Unitary.star_eq_inv, Unitary.coe_star]
      refine AnalyticAt.mul ?_ (analyticAt_coe_averageFrame_of_arg o (fun hf h₀ ↦ H hf h₀) hF hF0
        hm x)
      exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
        (analyticAt_coe_averageFrame_of_arg o (fun hf h₀ ↦ H hf h₀) hU hU0 hm x)
    · simp [h1, h1', averageFrame_one, hr]
  exact analyticAt_fderiv_apply_of_analyticAt hG Y

/-- **The averaging data of degree `j`** at the constant curvature background, on the field `Y`:
the `j`-th Taylor coefficient at `s = 0` of `s ↦ Q_i(U_{sθ, sc}) Y` (`towerAverageDeriv`,
`curvatureBackground`). -/
noncomputable def towerAverageJet (i j : ℕ) (Y : FineField ι A L N K) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → selfAdjoint A :=
  ((j.factorial : ℝ))⁻¹ •
    iteratedDeriv j (fun s ↦ towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y) 0

/-- **The contour data of degree `j`** at the constant curvature background, on the field `Y`:
the `j`-th Taylor coefficient at `s = 0` of `s ↦ σ_m(U_{sθ, sc}) Y`. -/
noncomputable def contourSliceJet (o : List ι) (m j : ℕ) (Y : FineField ι A L N K) :
    (ι → ZMod (towerSize L N K)) → selfAdjoint A :=
  ((j.factorial : ℝ))⁻¹ •
    iteratedDeriv j (fun s ↦ contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y) 0

/-- The averaging data of degree `0` are the linearised averages at the flat field. -/
theorem towerAverageJet_zero (i : ℕ) (Y : FineField ι A L N K) :
    towerAverageJet t₀ θ c i 0 Y = towerAverageDeriv 1 i Y := by
  simp [towerAverageJet, curvatureBackground_zero]

/-- The contour data of degree `0` are the linearised contour gauges at the flat field. -/
theorem contourSliceJet_zero (o : List ι) (m : ℕ) (Y : FineField ι A L N K) :
    contourSliceJet t₀ θ c o m 0 Y = contourSliceDeriv o 1 m Y := by
  simp [contourSliceJet, curvatureBackground_zero]

/-- A function analytic at `0` is the sum of its Taylor series near `0`. -/
theorem _root_.AnalyticAt.exists_hasSum_iteratedDeriv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] {f : ℝ → F} (hf : AnalyticAt ℝ f 0) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε →
      HasSum (fun j ↦ s ^ j • (((j.factorial : ℝ))⁻¹ • iteratedDeriv j f 0)) (f s) := by
  obtain ⟨p, r, hp⟩ := hf
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Metric.eball_mem_nhds (0 : ℝ) hp.r_pos)
  refine ⟨ε, hε, fun s hs ↦ ?_⟩
  have hs' : s ∈ Metric.eball (0 : ℝ) r := hball (by simpa [Real.dist_eq, sub_zero] using hs)
  have h := hp.hasSum_iteratedFDeriv hs'
  rw [zero_add] at h
  refine h.congr_fun fun j ↦ ?_
  rw [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, smul_smul, smul_smul]
  simp [Finset.prod_const, Finset.card_univ, mul_comm]

/-- **The linearised averages are the sums of their jets**: for `|s|` small,
`Q_i(U_{sθ, sc}) Y = ∑_j s^j Q_i^{(j)} Y`. -/
theorem exists_hasSum_towerAverageJet {i : ℕ} (hi : i ≤ K) (Y : FineField ι A L N K) :
    ∃ ε > 0, ∀ s : ℝ, |s| < ε →
      HasSum (fun j ↦ s ^ j • towerAverageJet t₀ θ c i j Y)
        (towerAverageDeriv (curvatureBackground L N K t₀ θ c s) i Y) :=
  (analyticAt_towerAverageDeriv_curvatureBackground t₀ θ c hi Y).exists_hasSum_iteratedDeriv

/-- **The linearised contour gauges are the sums of their jets**: for `|s|` small,
`σ_m(U_{sθ, sc}) Y = ∑_j s^j σ_m^{(j)} Y`. -/
theorem exists_hasSum_contourSliceJet (o : List ι) {m : ℕ} (hm : m ≤ K)
    (Y : FineField ι A L N K) : ∃ ε > 0, ∀ s : ℝ, |s| < ε →
      HasSum (fun j ↦ s ^ j • contourSliceJet t₀ θ c o m j Y)
        (contourSliceDeriv o (curvatureBackground L N K t₀ θ c s) m Y) :=
  (analyticAt_contourSliceDeriv_curvatureBackground t₀ θ c o hm Y).exists_hasSum_iteratedDeriv

end JetsTower

end LatticeGauge
