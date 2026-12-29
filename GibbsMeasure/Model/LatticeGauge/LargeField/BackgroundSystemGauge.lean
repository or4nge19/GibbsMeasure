/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.OneStepGauge
public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingTranspose

/-!
# The constrained background system at a gauge-transformed pair

`YM3/YM3_main.tex` @5d883a6, Proposition II-147-20 (L43800–43803, L43871–43873) at the
constrained background system of a region sequence (`backgroundSystemIn`, L25769–25826 with
L19232–19312). For a unitary gauge `g` of the sites and the pair `P^g = (U^g, Ad(g) 𝐉)`
(`pairGaugeTransform`, L37132–37136):

* `tracelessConj_units_mul`, `commutatorPairing_units_conj`: `Ad(AB) = Ad(A) Ad(B)` and the
  commutator pairing is invariant under `Ad`;
* `regionGradientOp_gaugeTransform`, `regionLaplacianOp_gaugeTransform`: `D` and `Δ°` are
  conjugated, `D^{U^g} = Ad_β D^U Ad_σ⁻¹`, `Δ°^{U^g} = Ad_σ Δ° Ad_σ⁻¹` (L19256–19275);
* `currentBondPairing_gaugeTransform`, `currentSitePairing_gaugeTransform`: the two parts of the
  current form `𝔮_𝐉` are invariant (eq:bg-current-form, L25792–25796);
* `weightedWilsonActionC_gaugeTransform`: **the holomorphic Wilson action is gauge invariant**
  for a conjugation-invariant trace; `regionActionIn_gaugeTransform`: so is the region action;
* `scalarTransport_congr_field`, `scalarTransport_gaugeTransform`: the ordered scalar transport
  `T_𝐔(y, x)` (eq:flat-complex-scalar-transport, L18835–18838) reads `𝐔` only on `𝖣_k(c)` and is
  covariant, `T_{𝐔^h}(y, x) = h(y) T_𝐔(y, x) h(x)⁻¹`, where the complex iterate is defined;
* `orderedScalarMean_gaugeTransform`: `Q′(𝐔^g) = Ad_τ Q′(𝐔) Ad_σ⁻¹` (L19290–19292) where the
  complex iterates exist at the tops; `physicalConstraint_gaugeTransform`: on its domain
  `physicalConstraintDefined` (witnesses `physicalConstraintDefined_one_zero` and, near `0`,
  `eventually_physicalConstraintDefined_one`), the physical
  constraint `𝒬` (L19278–19281) is covariant, `𝒬^{𝐔^g}(Ad_β A) = Ad_ρ 𝒬^𝐔(A)`, through the tower
  casts (`cast_gaugeTransform`, `cast_form_tracelessConj`, `castSite_levelEmbedN`);
* `backgroundSystemIn_pairGaugeTransform`: **the constrained background system is covariant**,
  `S(P^g) = S(P)^{(g_σ, g_β, g_τ, g_ρ)}` (`BackgroundSystem.colourTransform`), wherever its local
  maps exist (L19288–19290: the complex iterates at the tops and the physical constraint near
  `0`), with `g_τ`, `g_ρ` the values of `g` at the bare sites of the tops and row starts.
-/

@[expose] public section

open Finset Filter Topology NormedSpace

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

section Colour

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `Ad(AB) = Ad(A) ∘ Ad(B)` for units. -/
theorem tracelessConj_units_mul (A B : (Matrix n n ℂ)ˣ) :
    tracelessConj n ((A * B : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      tracelessConj n A ∘ₗ tracelessConj n B := by
  refine LinearMap.ext fun X ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, coe_tracelessConj_apply, coe_tracelessConj_apply,
    coe_tracelessConj_apply, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit, mul_inv_rev]
  simp only [Units.val_mul, Matrix.mul_assoc]

/-- `Ad` of the inverse unit of a unitary is `Ad` of its adjoint. -/
theorem tracelessConj_coe_toUnits_inv (u : unitary (Matrix n n ℂ)) :
    tracelessConj n (((Unitary.toUnits u)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      tracelessConj n (star (u : Matrix n n ℂ)) :=
  rfl

/-- **The commutator pairing is invariant under `Ad`**:
`½ tr (i [Ad(u) X, Ad(u) Y] Ad(u) J) = ½ tr (i [X, Y] J)`. -/
theorem commutatorPairing_units_conj (u : (Matrix n n ℂ)ˣ) (J : Matrix n n ℂ)
    (X Y : tracelessSubmodule n) :
    commutatorPairing ((u : Matrix n n ℂ) * J * (↑u⁻¹ : Matrix n n ℂ))
        (tracelessConj n (u : Matrix n n ℂ) X) (tracelessConj n (u : Matrix n n ℂ) Y) =
      commutatorPairing J X Y := by
  have e : (u : Matrix n n ℂ) * ((X : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)) *
        ((u : Matrix n n ℂ) * ((Y : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ))) -
      (u : Matrix n n ℂ) * ((Y : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ)) *
        ((u : Matrix n n ℂ) * ((X : Matrix n n ℂ) * (↑u⁻¹ : Matrix n n ℂ))) =
      (u : Matrix n n ℂ) * ((X : Matrix n n ℂ) * Y - (Y : Matrix n n ℂ) * X) *
        (↑u⁻¹ : Matrix n n ℂ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Units.inv_mul_cancel_left]
  have e2 : (u : Matrix n n ℂ) * ((X : Matrix n n ℂ) * Y - (Y : Matrix n n ℂ) * X) *
        (↑u⁻¹ : Matrix n n ℂ) * ((u : Matrix n n ℂ) * J * (↑u⁻¹ : Matrix n n ℂ)) =
      (u : Matrix n n ℂ) * (((X : Matrix n n ℂ) * Y - (Y : Matrix n n ℂ) * X) * J) *
        (↑u⁻¹ : Matrix n n ℂ) := by
    simp only [Matrix.mul_assoc, Units.inv_mul_cancel_left]
  rw [commutatorPairing_apply, commutatorPairing_apply, coe_tracelessConj_apply,
    coe_tracelessConj_apply, Ring.inverse_unit]
  congr 1
  rw [e, e2, Matrix.trace_units_conj]

/-- `commutatorPairing_units_conj` at a unitary `u`, the gauge coerced through `Unitary.toUnits`. -/
theorem commutatorPairing_unitary_conj (u : unitary (Matrix n n ℂ)) (J : Matrix n n ℂ)
    (X Y : tracelessSubmodule n) :
    commutatorPairing ((Unitary.toUnits u : Matrix n n ℂ) * J *
        (↑(Unitary.toUnits u)⁻¹ : Matrix n n ℂ))
        (tracelessConj n (u : Matrix n n ℂ) X) (tracelessConj n (u : Matrix n n ℂ) Y) =
      commutatorPairing J X Y :=
  commutatorPairing_units_conj (Unitary.toUnits u) J X Y

/-- `Ad(u T v) = Ad(u) Ad(T) Ad(v)` for units `u`, `v` and every matrix `T` (both sides vanish
when `T` is singular: `Ring.inverse_units_mul_mul`). -/
theorem tracelessConj_units_mul_mul (u v : (Matrix n n ℂ)ˣ) (T : Matrix n n ℂ) :
    tracelessConj n ((u : Matrix n n ℂ) * T * (v : Matrix n n ℂ)) =
      tracelessConj n u ∘ₗ tracelessConj n T ∘ₗ tracelessConj n v := by
  refine LinearMap.ext fun X ↦ Subtype.ext ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, coe_tracelessConj_apply, coe_tracelessConj_apply,
    coe_tracelessConj_apply, coe_tracelessConj_apply, Ring.inverse_units_mul_mul,
    Ring.inverse_unit, Ring.inverse_unit]
  simp only [Matrix.mul_assoc]

/-- `Ad(u T v⋆) = Ad(u) Ad(T) Ad(v⋆)` for unitaries `u`, `v`. -/
theorem tracelessConj_unitary_mul_mul_star (u v : unitary (Matrix n n ℂ)) (T : Matrix n n ℂ) :
    tracelessConj n ((u : Matrix n n ℂ) * T * star (v : Matrix n n ℂ)) =
      tracelessConj n u ∘ₗ tracelessConj n T ∘ₗ tracelessConj n (star (v : Matrix n n ℂ)) :=
  tracelessConj_units_mul_mul (Unitary.toUnits u) (Unitary.toUnits (star v)) T

end Colour

section Link

variable {X ι n : Type*} [AddCommGroup X] [Fintype n] [DecidableEq n] (e : ι → X)

/-- `Ad` of a gauge-transformed link: `Ad(U^g(b)) = Ad(g(b₋)) Ad(U(b)) Ad(g(b₊))⁻¹`. -/
theorem tracelessConj_gaugeTransform_apply (g : X → unitary (Matrix n n ℂ))
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (b : LatticeLink X ι) :
    tracelessConj n ((gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Unitary.toUnits ∘ g) U b : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      tracelessConj n (g b.site : Matrix n n ℂ) ∘ₗ tracelessConj n (U b : Matrix n n ℂ) ∘ₗ
        tracelessConj n (star (g (b.site + e b.dir) : Matrix n n ℂ)) := by
  rw [gaugeTransform_apply, tracelessConj_units_mul, tracelessConj_units_mul, LinearMap.comp_assoc]
  rfl

/-- `Ad` of the inverse of a gauge-transformed link:
`Ad(U^g(b)⁻¹) = Ad(g(b₊)) Ad(U(b)⁻¹) Ad(g(b₋))⁻¹`. -/
theorem tracelessConj_gaugeTransform_inv_apply (g : X → unitary (Matrix n n ℂ))
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (b : LatticeLink X ι) :
    tracelessConj n (((gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Unitary.toUnits ∘ g) U b)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      tracelessConj n (g (b.site + e b.dir) : Matrix n n ℂ) ∘ₗ
        tracelessConj n ((U b)⁻¹ : (Matrix n n ℂ)ˣ) ∘ₗ
          tracelessConj n (star (g b.site : Matrix n n ℂ)) := by
  have h : (gaugeTransform LatticeLink.site (LatticeLink.target e) (Unitary.toUnits ∘ g) U b)⁻¹ =
      (Unitary.toUnits ∘ g) (b.site + e b.dir) * (U b)⁻¹ * ((Unitary.toUnits ∘ g) b.site)⁻¹ := by
    rw [gaugeTransform_apply]
    change ((Unitary.toUnits ∘ g) b.site * U b *
      ((Unitary.toUnits ∘ g) (b.site + e b.dir))⁻¹)⁻¹ = _
    group
  rw [h, tracelessConj_units_mul, tracelessConj_units_mul, LinearMap.comp_assoc]
  rfl

end Link

section Region

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

omit [DecidableEq ι] in
/-- **The covariant gradient is conjugated** (L19256–19266): `D^{U^g} = Ad_β D^U Ad_σ⁻¹`, `Ad_σ`
and `Ad_β` the colour conjugations of the site and bond fields of `Y`. -/
theorem regionGradientOp_gaugeTransform (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (g : X → unitary (Matrix n n ℂ)) :
    regionGradientOp e Y ξ (gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Unitary.toUnits ∘ g) U) =
      colourConj n (fun b : ↥(innerBonds e Y) ↦ g b.1.site) ∘ₗ regionGradientOp e Y ξ U ∘ₗ
        colourConj n (star fun x : ↥Y ↦ g x.1) := by
  refine LinearMap.ext fun f ↦ funext fun b ↦ ?_
  simp only [regionGradientOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, colourConj_apply,
    tracelessConj_gaugeTransform_apply, map_smul, map_sub, innerBondEnd, innerBondStart,
    Pi.star_apply, Unitary.coe_star, tracelessConj_tracelessConj_star]

omit [DecidableEq ι] [Fintype X] in
/-- **The Dirichlet Laplacian is conjugated** (I-63-28, L19269–19275):
`Δ°^{U^g} = Ad_σ Δ° Ad_σ⁻¹`. -/
theorem regionLaplacianOp_gaugeTransform (Y : Finset X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (g : X → unitary (Matrix n n ℂ)) :
    regionLaplacianOp e Y ξ (gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Unitary.toUnits ∘ g) U) =
      colourConj n (fun x : ↥Y ↦ g x.1) ∘ₗ regionLaplacianOp e Y ξ U ∘ₗ
        colourConj n (star fun x : ↥Y ↦ g x.1) := by
  refine LinearMap.ext fun f ↦ funext fun x ↦ ?_
  have hterm (ν : ι) :
      ((if h : x.1 + e ν ∈ Y then
          tracelessConj n ((gaugeTransform LatticeLink.site (LatticeLink.target e)
            (Unitary.toUnits ∘ g) U ⟨x.1, ν⟩ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∘ₗ
            LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (⟨x.1 + e ν, h⟩ : ↥Y) else 0) +
        if h : x.1 - e ν ∈ Y then
          tracelessConj n (((gaugeTransform LatticeLink.site (LatticeLink.target e)
            (Unitary.toUnits ∘ g) U ⟨x.1 - e ν, ν⟩)⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∘ₗ
            LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (⟨x.1 - e ν, h⟩ : ↥Y)
        else 0) f =
      tracelessConj n (g x.1 : Matrix n n ℂ)
        (((if h : x.1 + e ν ∈ Y then
          tracelessConj n (U ⟨x.1, ν⟩ : Matrix n n ℂ) ∘ₗ
            LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (⟨x.1 + e ν, h⟩ : ↥Y) else 0) +
        if h : x.1 - e ν ∈ Y then
          tracelessConj n (↑(U ⟨x.1 - e ν, ν⟩)⁻¹ : Matrix n n ℂ) ∘ₗ
            LinearMap.proj (φ := fun _ ↦ tracelessSubmodule n) (⟨x.1 - e ν, h⟩ : ↥Y)
        else 0) (colourConj n (star fun x : ↥Y ↦ g x.1) f)) := by
    rw [LinearMap.add_apply, LinearMap.add_apply, map_add]
    congr 1
    · by_cases h : x.1 + e ν ∈ Y
      · simp only [h, ↓reduceDIte, LinearMap.comp_apply, LinearMap.proj_apply,
          tracelessConj_gaugeTransform_apply, colourConj_apply, Pi.star_apply, Unitary.coe_star]
      · simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]
    · by_cases h : x.1 - e ν ∈ Y
      · simp only [h, ↓reduceDIte, LinearMap.comp_apply, LinearMap.proj_apply,
          tracelessConj_gaugeTransform_inv_apply, sub_add_cancel, colourConj_apply, Pi.star_apply,
          Unitary.coe_star]
      · simp only [h, ↓reduceDIte, LinearMap.zero_apply, map_zero]
  simp only [regionLaplacianOp, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, colourConj_apply, hterm, map_smul, map_sub, map_sum,
    LinearMap.proj_apply, Pi.star_apply, Unitary.coe_star, tracelessConj_tracelessConj_star]

omit [DecidableEq ι] in
/-- **The bond part of the current form is invariant** (eq:bg-current-form, L25792–25794) under
`(U, 𝐉, A, v) ↦ (U^g, Ad(g) 𝐉, Ad_β A, Ad_σ v)`. -/
theorem currentBondPairing_gaugeTransform (Y : Finset X) (w : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (J : LatticeLink X ι → Matrix n n ℂ)
    (g : X → unitary (Matrix n n ℂ)) :
    (currentBondPairing e Y w (gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Unitary.toUnits ∘ g) U)
        (fun l ↦ ((Unitary.toUnits ∘ g) l.site : Matrix n n ℂ) * J l *
          (((Unitary.toUnits ∘ g) l.site)⁻¹ : (Matrix n n ℂ)ˣ))).compl₁₂
        (colourConj n (fun b : ↥(innerBonds e Y) ↦ g b.1.site))
        (colourConj n (fun x : ↥Y ↦ g x.1)) =
      currentBondPairing e Y w U J := by
  refine LinearMap.ext₂ fun A v ↦ ?_
  simp only [currentBondPairing, LinearMap.compl₁₂_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.BilinForm.flip_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, colourConj_apply, Function.comp_apply,
    tracelessConj_gaugeTransform_apply, innerBondEnd, innerBondStart,
    tracelessConj_star_tracelessConj, commutatorPairing_unitary_conj]

omit [DecidableEq ι] in
/-- **The site part of the current form is invariant** (eq:bg-current-form, L25794) under
`(U, 𝐉, v, v′) ↦ (U^g, Ad(g) 𝐉, Ad_σ v, Ad_σ v′)`. -/
theorem currentSitePairing_gaugeTransform (Y : Finset X) (w ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (J : LatticeLink X ι → Matrix n n ℂ)
    (g : X → unitary (Matrix n n ℂ)) :
    (currentSitePairing e Y w ξ (gaugeTransform LatticeLink.site (LatticeLink.target e)
        (Unitary.toUnits ∘ g) U)
        (fun l ↦ ((Unitary.toUnits ∘ g) l.site : Matrix n n ℂ) * J l *
          (((Unitary.toUnits ∘ g) l.site)⁻¹ : (Matrix n n ℂ)ˣ))).compl₁₂
        (colourConj n (fun x : ↥Y ↦ g x.1)) (colourConj n (fun x : ↥Y ↦ g x.1)) =
      currentSitePairing e Y w ξ U J := by
  refine LinearMap.ext₂ fun v v' ↦ ?_
  have hD : regionGradientOp e Y ξ (gaugeTransform LatticeLink.site (LatticeLink.target e)
      (Unitary.toUnits ∘ g) U) (colourConj n (fun x : ↥Y ↦ g x.1) v') =
      colourConj n (fun b : ↥(innerBonds e Y) ↦ g b.1.site) (regionGradientOp e Y ξ U v') := by
    rw [regionGradientOp_gaugeTransform, LinearMap.comp_apply, LinearMap.comp_apply,
      colourConj_star_colourConj]
  simp only [currentSitePairing, LinearMap.compl₁₂_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply, hD,
    colourConj_apply, Function.comp_apply, innerBondStart, commutatorPairing_unitary_conj]


/-- **The zero extension of a conjugated bond field** is the conjugated zero extension:
`ext(Ad_β A)(l) = Ad(g(l₋)) ext(A)(l)`. -/
theorem innerExtend_colourConj (Y : Finset X) (g : X → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds e Y) → tracelessSubmodule n) (l : LatticeLink X ι) :
    innerExtend n e Y (colourConj n (fun b : ↥(innerBonds e Y) ↦ g b.1.site) A) l =
      tracelessConj n (g l.site : Matrix n n ℂ) (innerExtend n e Y A l) := by
  simp only [innerExtend, LinearMap.pi_apply]
  split_ifs with h
  · rfl
  · simp

end Region

/-! ### The holomorphic Wilson action -/

section Wilson

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι] [LinearOrder ι]
  (e : ι → X)

omit [Fintype X] [Fintype ι] [LinearOrder ι] in
/-- `e^{i Ad(u) Z} W^u = (e^{iZ} W)^u` for a units-valued gauge `u`, the background read in the
units (`g ↦ g • 1`). -/
theorem expField_units_conj_mul_gaugeTransform (u : X → Aˣ) (W : LatticeLink X ι → Aˣ)
    (Z : LatticeLink X ι → A) :
    expField (fun l ↦ (u l.site : A) * Z l * ↑(u l.site)⁻¹) *
        ((MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘
          gaugeTransform LatticeLink.site (LatticeLink.target e) u W) =
      gaugeTransform LatticeLink.site (LatticeLink.target e) u
        (expField Z * ((MonoidHom.smulOneHom : Aˣ →* A).toHomUnits ∘ W)) := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  funext l
  have hs (w : Aˣ) : (MonoidHom.smulOneHom : Aˣ →* A).toHomUnits w = w :=
    Units.ext (by simp [MonoidHom.smulOneHom, Units.smul_def])
  have hexp : exp (Complex.I • ((u l.site : A) * Z l * ↑(u l.site)⁻¹)) =
      (u l.site : A) * exp (Complex.I • Z l) * ↑(u l.site)⁻¹ := by
    rw [← exp_units_conj, mul_smul_comm, smul_mul_assoc]
  ext1
  simp only [Pi.mul_apply, Function.comp_apply, hs, gaugeTransform_apply, Units.val_mul,
    coe_expField]
  rw [hexp]
  simp only [mul_assoc, Units.inv_mul_cancel_left]

/-- **The weighted holomorphic Wilson action is gauge invariant** (the plaquette holonomies are
conjugated, `plaquetteHolonomy_gaugeTransform`) for a trace `τ` invariant under conjugation by
units: `A³(c, W^u)(Ad(u) Z) = A³(c, W)(Z)`. -/
theorem weightedWilsonActionC_gaugeTransform (τ : A →L[ℂ] ℂ)
    (hτ : ∀ (u : Aˣ) (a : A), τ ((u : A) * a * ↑u⁻¹) = τ a) (c : LatticePlaquette X ι → ℂ)
    (u : X → Aˣ) (W : LatticeLink X ι → Aˣ) (Z : LatticeLink X ι → A) :
    weightedWilsonActionC e τ c (gaugeTransform LatticeLink.site (LatticeLink.target e) u W)
        (fun l ↦ (u l.site : A) * Z l * ↑(u l.site)⁻¹) =
      weightedWilsonActionC e τ c W Z := by
  unfold weightedWilsonActionC
  rw [expField_units_conj_mul_gaugeTransform]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hinv (H : Aˣ) : (u p.site * H * (u p.site)⁻¹)⁻¹ = u p.site * H⁻¹ * (u p.site)⁻¹ := by
    group
  rw [plaquetteHolonomy_gaugeTransform, hinv, Units.val_mul, Units.val_mul, Units.val_mul,
    Units.val_mul, hτ, hτ]

end Wilson

/-! ### The ordered scalar transport at a gauge-transformed field -/

section Transport

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N : ℕ}
  [NeZero L] [NeZero N]

/-- **The ordered scalar transport reads the field only on `𝖣_k(c)`** (YM3 L18835–18838, with the
locality of the complex iterates, L1194–1199, L26829–26833): fields of level `m + k` agreeing on
the determining links of a link `c` of level `m` at the block of `x` give the same transport
`T_𝐔(y, x)` (`scalarTransport`). -/
theorem scalarTransport_congr_field (m : ℕ) : ∀ (k : ℕ)
    {U U' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {x : ι → ZMod (towerSize L N (m + k))} {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    c.site = towerIndex L N (m + k) m x →
    (∀ l ∈ determiningLinks L N m k c, U l = U' l) →
    scalarTransport L N m k U x = scalarTransport L N m k U' x
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, U, U', x, c, hx, hU => by
    have hb : c.site = towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) x) :=
      hx.trans (towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_add_right m k) x)
    have hl : (⟨torusBlockIndex L (towerSize L N (m + k)) x, c.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) ∈ determiningLinks L N m k c := by
      have h := mem_determiningLinks_towerIndex m k
        (⟨torusBlockIndex L (towerSize L N (m + k)) x, c.dir⟩ :
          LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)
      rw [← hb] at h
      exact h
    have hM : ∀ l ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) U l =
          complexBlockAverage L (towerSize L N (m + k)) U' l := fun l' hl' ↦
      complexBlockAverage_congr_of_readLinks fun l hl ↦
        hU l (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl' hl)
    have hW : complexContourMean (Pi.single · 1) U
        (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
        (torusBlockOffset L (towerSize L N (m + k)) x) =
      complexContourMean (Pi.single · 1) U'
        (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
        (torusBlockOffset L (towerSize L N (m + k)) x) :=
      complexContourMean_congr fun Γ hΓ l hl' ↦ hU l
        (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl
          (mem_blockAverageReadLinks_of_mem_contourFamily
            (c := ⟨torusBlockIndex L (towerSize L N (m + k)) x, c.dir⟩)
            (torusBlockOffset_mem_blockOffsets x) hΓ hl'))
    change scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
        (torusBlockIndex L (towerSize L N (m + k)) x) * complexContourMean (Pi.single · 1) U
          (torusBlockCenter L (towerSize L N (m + k))
            (torusBlockIndex L (towerSize L N (m + k)) x))
          (torusBlockOffset L (towerSize L N (m + k)) x) =
      scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U')
        (torusBlockIndex L (towerSize L N (m + k)) x) * complexContourMean (Pi.single · 1) U'
          (torusBlockCenter L (towerSize L N (m + k))
            (torusBlockIndex L (towerSize L N (m + k)) x))
          (torusBlockOffset L (towerSize L N (m + k)) x)
    rw [scalarTransport_congr_field m k hb hM, hW]

variable [Nonempty n]

/-- **The ordered scalar transport is gauge covariant on the domain of the complex iterates**
(eq:flat-complex-scalar-transport, YM3 L18835–18838: `T_𝐔(y, x) = W_{k-1}(y, x_{k-1}) ⋯ W_0(x₁, x)`,
with I-3-55 at every factor: (I-3-24) for the averaged contour variables and the covariance of the
complex branch, L1139–1141, L1166–1171): for a unitary gauge `h` of the sites of level `m + k` and
a link `c` of level `m` at the block of `x` on which the `k`-fold complex iterate is defined
(`complexLevelAverageDefined`), `T_{𝐔^h}(y, x) = h(y) T_𝐔(y, x) h(x)⁻¹`, `y` the iterated block
centre of `c₋` (`levelEmbedN`). -/
theorem scalarTransport_gaugeTransform (m : ℕ) : ∀ (k : ℕ)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {x : ι → ZMod (towerSize L N (m + k))} {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    c.site = towerIndex L N (m + k) m x →
    complexLevelAverageDefined (Matrix n n ℂ) L N m k U c →
    scalarTransport L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) x =
      (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ) * scalarTransport L N m k U x *
        star (h x : Matrix n n ℂ)
  | 0, h, U, x, c, hx, _ => by
    have hx' : levelEmbedN L N (m + 0) m c.site = x := by
      rw [hx]
      exact (levelEmbedN_self (K := m) _).trans (towerIndex_self (k := m) x)
    change (1 : Matrix n n ℂ) =
      (h (levelEmbedN L N (m + 0) m c.site) : Matrix n n ℂ) * 1 * star (h x : Matrix n n ℂ)
    rw [hx', Matrix.mul_one, Unitary.mul_star_self_of_mem (h x).2]
  | k + 1, h, U, x, c, hx, hdef => by
    obtain ⟨hst, hdef'⟩ := hdef
    have hb : c.site = towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) x) :=
      hx.trans (towerIndex_succ_eq_towerIndex_torusBlockIndex (Nat.le_add_right m k) x)
    have hl : (⟨torusBlockIndex L (towerSize L N (m + k)) x, c.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) ∈ determiningLinks L N m k c := by
      have h := mem_determiningLinks_towerIndex m k
        (⟨torusBlockIndex L (towerSize L N (m + k)) x, c.dir⟩ :
          LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)
      rw [← hb] at h
      exact h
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
    have hc := scalarTransport_congr_field m k hb hM
    have ih := scalarTransport_gaugeTransform m k
      (fun y ↦ h (torusBlockCenter L (towerSize L N (m + k)) y)) hb hdef'
    have hW := complexContourMean_gaugeTransform_unitary (Pi.single · 1) h U
      (torusBlockCenter L (towerSize L N (m + k)) (torusBlockIndex L (towerSize L N (m + k)) x))
      (torusBlockOffset L (towerSize L N (m + k)) x) fun Γ hΓ Γ' hΓ' ↦
        (((hst _ hl) _ (torusBlockOffset_mem_blockOffsets x)).1 Γ hΓ Γ' hΓ').le
    have e2 (u : unitary (Matrix n n ℂ)) :
        (↑(Unitary.toUnits u)⁻¹ : Matrix n n ℂ) = star (u : Matrix n n ℂ) := rfl
    erw [torusBlockCenter_add_sum_zsmul] at hW
    simp only [Function.comp_apply, e2] at hW
    change scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ h) U)) (torusBlockIndex L (towerSize L N (m + k)) x) *
        complexContourMean (Pi.single · 1) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U)
          (torusBlockCenter L (towerSize L N (m + k))
            (torusBlockIndex L (towerSize L N (m + k)) x))
          (torusBlockOffset L (towerSize L N (m + k)) x) =
      (h (levelEmbedN L N (m + (k + 1)) m c.site) : Matrix n n ℂ) *
        (scalarTransport L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (torusBlockIndex L (towerSize L N (m + k)) x) * complexContourMean (Pi.single · 1) U
            (torusBlockCenter L (towerSize L N (m + k))
              (torusBlockIndex L (towerSize L N (m + k)) x))
            (torusBlockOffset L (towerSize L N (m + k)) x)) * star (h x : Matrix n n ℂ)
    rw [hc, ih, hW, levelEmbedN_add_succ]
    have hu : star (h (torusBlockCenter L (towerSize L N (m + k))
        (torusBlockIndex L (towerSize L N (m + k)) x)) : Matrix n n ℂ) *
        (((Unitary.toUnits ∘ h) (torusBlockCenter L (towerSize L N (m + k))
          (torusBlockIndex L (towerSize L N (m + k)) x)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = 1 :=
      Unitary.star_mul_self_of_mem (h _).2
    simp only [mul_assoc]
    rw [← mul_assoc (star _) _ _, hu, one_mul]
    try rfl

end Transport

/-! ### Transport of fields along the tower casts -/

section Cast

variable {ι n : Type*} [Fintype n] [DecidableEq n]

/-- The transport of a site function along `s = t` reads it at the cast site. -/
theorem cast_siteFun_apply {G : Type*} {s t : ℕ} (h : s = t) (g : (ι → ZMod s) → G)
    (x : ι → ZMod t) :
    cast (congrArg (fun s : ℕ ↦ (ι → ZMod s) → G) h) g x = g (castSite ι t s x) := by
  subst h
  rw [castSite_self]
  rfl

/-- The transport of a site along `s = t` is the cast of its residues. -/
theorem cast_site_eq_castSite {s t : ℕ} (h : s = t) (x : ι → ZMod s) :
    cast (congrArg (fun s : ℕ ↦ ι → ZMod s) h) x = castSite ι s t x := by
  subst h
  rw [castSite_self]
  rfl

/-- **The transport of a gauge-transformed field** along `s = t` is the transported field
transformed by the transported gauge. -/
theorem cast_gaugeTransform [DecidableEq ι] {s t : ℕ} (h : s = t)
    (g : (ι → ZMod s) → unitary (Matrix n n ℂ))
    (U : LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ g) U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘
          cast (congrArg (fun s : ℕ ↦ (ι → ZMod s) → unitary (Matrix n n ℂ)) h) g)
        (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h) U) := by
  subst h
  rfl

/-- **The transport of a conjugated form** along `s = t` is the transported form conjugated by
the transported gauge. -/
theorem cast_form_tracelessConj {s t : ℕ} (h : s = t)
    (g : (ι → ZMod s) → unitary (Matrix n n ℂ)) (a : Form ι n (ι → ZMod s)) :
    cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h)
        (fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ) (a l)) =
      fun l ↦ tracelessConj n
        (cast (congrArg (fun s : ℕ ↦ (ι → ZMod s) → unitary (Matrix n n ℂ)) h) g l.site :
          Matrix n n ℂ) (cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) h) a l) := by
  subst h
  rfl

/-- The iterated block centres of level `i` in two equal finest levels agree through the cast of
residues. -/
theorem castSite_levelEmbedN {L N K' K : ℕ} (e : K' = K) (i : ℕ)
    (z : ι → ZMod (towerSize L N i)) :
    castSite ι (towerSize L N K') (towerSize L N K) (levelEmbedN L N K' i z) =
      levelEmbedN L N K i z := by
  subst e
  rw [castSite_self]

end Cast

/-! ### The background system at a gauge-transformed pair -/

section Tower

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L N K : ℕ)
  [NeZero L] [NeZero N]

/-- **The region action is gauge invariant** (eq:small-system-quadratic-operators, first line):
`A ↦ ξ⁻¹ ∑_p a_p(e^{iξA} 𝐔)` at `(U^g, Ad_β A)` is its value at `(U, A)`. -/
theorem regionActionIn_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    regionActionIn L N K Ω amb (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (Unitary.toUnits ∘ g) U)
        (colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A) =
      regionActionIn L N K Ω amb U A := by
  unfold regionActionIn
  have hZ : (fun l ↦ ((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0)
      (colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A) l :
        Matrix n n ℂ)) =
      fun l ↦ ((Unitary.toUnits ∘ g) l.site : Matrix n n ℂ) *
        (((levelSpacing L K : ℝ) : ℂ) • (innerExtend n (Pi.single · 1) (Ω 0) A l : Matrix n n ℂ)) *
          (↑((Unitary.toUnits ∘ g) l.site)⁻¹ : Matrix n n ℂ) := by
    funext l
    simp only [innerExtend, LinearMap.pi_apply]
    split_ifs with h
    · simp only [LinearMap.proj_apply, colourConj_apply, coe_tracelessConj_apply,
        Function.comp_apply, ring_inverse_coe_unitary, mul_smul_comm, smul_mul_assoc,
        Matrix.mul_assoc]
      rfl
    · simp
  rw [hZ, weightedWilsonActionC_gaugeTransform _ _ fun u a ↦ by
    change (2 : ℂ)⁻¹ • ((u : Matrix n n ℂ) * a * (↑u⁻¹ : Matrix n n ℂ)).trace =
      (2 : ℂ)⁻¹ • a.trace
    rw [Matrix.trace_units_conj]]

/-- **The Hessian of the region action is covariant**:
`d²𝒜^{U^g}(0)(Ad_β A₁, Ad_β A₂) = d²𝒜^U(0)(A₁, A₂)`. -/
theorem fderiv_fderiv_regionActionIn_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (A₁ A₂ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω amb (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U))) 0
        (colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₁)
        (colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₂) =
      fderiv ℂ (fderiv ℂ (regionActionIn L N K Ω amb U)) 0 A₁ A₂ := by
  have e := fderiv_fderiv_comp_equiv_of_eventuallyEq
    (colourConjEquiv n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site))
    (ContinuousLinearEquiv.refl ℂ ℂ)
    (F := regionActionIn L N K Ω amb (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U))
    (G := regionActionIn L N K Ω amb U) (x := 0)
    (Filter.Eventually.of_forall fun A ↦ by
      simp only [Function.comp_apply, colourConjEquiv_apply, ContinuousLinearEquiv.refl_apply]
      exact regionActionIn_gaugeTransform L N K Ω amb U g A) A₁ A₂
  simpa only [colourConjEquiv_apply, map_zero, ContinuousLinearEquiv.refl_apply] using e

omit [NeZero L] [NeZero N] in
/-- **The ordered scalar mean at a top** (YM3 L19290–19292 with eq:flat-complex-scalar-transport,
L18835–18838): `(Q′λ)(y) = L^{-dk} ∑_{x ∈ B^k(y)} Ad(T_𝐔(y, x)) λ(x)`. -/
theorem orderedScalarMean_apply (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (lam : ↥(Ω 0) → tracelessSubmodule n) (y : TopIndex ι L N K Ω) :
    orderedScalarMean L N K Ω U lam y =
      ((((L : ℝ) ^ (Fintype.card ι * (K - y.1)))⁻¹ : ℝ) : ℂ) •
        ∑ x ∈ univ.filter (fun x : ↥(Ω 0) ↦ towerIndex L N K y.1 x.1 = y.2.1),
          tracelessConj n (scalarTransport L N y.1 (K - y.1)
            (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
              (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2))) U)
            (cast (congrArg (fun s : ℕ ↦ ι → ZMod s)
              (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ y.1.2))) x.1)) (lam x) := by
  simp only [orderedScalarMean, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]

/-- **The domain of the physical constraint** (YM3 L19278–19281; L19288–19290: "These definitions
are made wherever the local maps exist"): at every row `c`, the straightened iterates of `ξ A`
read by `physicalConstraint` are taken on their domain (`straightenedIterateDefined`). -/
def physicalConstraintDefined (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) : Prop :=
  ∀ c : RowIndex (reducedRows L N K Ω), straightenedIterateDefined L N c.1 (K - c.1)
    (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2))) U)
    (cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s))
      (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)))
      (((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A)) c.2.1

/-- **Witness of the domain of the physical constraint**: the flat field at `A = 0`. -/
theorem physicalConstraintDefined_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) :
    physicalConstraintDefined (n := n) L N K Ω 1 0 := fun c ↦ by
  simp only [map_zero, smul_zero]
  rw [cast_one_linkUnits (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2)),
    cast_zero_form (towerSize_eq_add_sub L N K (Nat.le_of_lt_succ c.1.2))]
  exact straightenedIterateDefined_one_zero L N _ _ _


/-- **The first derivative of the physical constraint is covariant** where the constraint is
(L19278–19281; the hypothesis `hC` is `physicalConstraint_gaugeTransform_eventuallyEq`):
`d𝒬^{U^g}(0) A = Ad_ρ d𝒬^U(0) (Ad_β⁻¹ A)`. -/
theorem fderiv_physicalConstraint_gaugeTransform_of_eventuallyEq
    (Ω : ℕ → Finset (BareSite ι L N K)) (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (gρ : RowIndex (reducedRows L N K Ω) → unitary (Matrix n n ℂ))
    (hC : physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) ∘
          colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) =ᶠ[𝓝 0]
        colourConj n gρ ∘ physicalConstraint L N K Ω U)
    (A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    fderiv ℂ (physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U)) 0 A =
      colourConj n gρ (fderiv ℂ (physicalConstraint L N K Ω U) 0
        (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A)) := by
  have hC' : physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) ∘
        colourConjEquiv n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) =ᶠ[𝓝 0]
      colourConjEquiv n gρ ∘ physicalConstraint L N K Ω U := hC
  have key := hC'.fderiv_eq (𝕜 := ℂ)
  rw [ContinuousLinearEquiv.comp_right_fderiv, ContinuousLinearEquiv.comp_fderiv, map_zero] at key
  have e := congrArg (fun T : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →L[ℂ]
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n ↦
      T (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A)) key
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, colourConjEquiv_apply,
    colourConj_colourConj_star] at e
  exact e

/-- **The second derivative of the physical constraint is covariant** under the hypothesis `hC`:
`d²𝒬^{U^g}(0)(A₁, A₂) = Ad_ρ d²𝒬^U(0)(Ad_β⁻¹ A₁, Ad_β⁻¹ A₂)`. -/
theorem fderiv_fderiv_physicalConstraint_gaugeTransform_of_eventuallyEq
    (Ω : ℕ → Finset (BareSite ι L N K)) (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (gρ : RowIndex (reducedRows L N K Ω) → unitary (Matrix n n ℂ))
    (hC : physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) ∘
          colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) =ᶠ[𝓝 0]
        colourConj n gρ ∘ physicalConstraint L N K Ω U)
    (A₁ A₂ : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :
    fderiv ℂ (fderiv ℂ (physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U))) 0 A₁ A₂ =
      colourConj n gρ (fderiv ℂ (fderiv ℂ (physicalConstraint L N K Ω U)) 0
        (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₁)
        (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₂)) := by
  have hC' : physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) ∘
        colourConjEquiv n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) =ᶠ[𝓝 0]
      colourConjEquiv n gρ ∘ physicalConstraint L N K Ω U := hC
  have e := fderiv_fderiv_comp_equiv_of_eventuallyEq _ _ hC'
    (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₁)
    (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₂)
  simp only [colourConjEquiv_apply, map_zero, colourConj_colourConj_star] at e
  exact e

variable [Nonempty n]

/-- **Witness of the germ of the domain of the physical constraint** (the hypothesis `hC` of
`backgroundSystemIn_pairGaugeTransform`): at the flat field and `L ≥ 2`, the physical constraint is
defined for all `A` near `0` (`straightenedIterate_one_le`, the flat case of
prop:flat-complex-averaging (ii), L18813–18815). -/
theorem eventually_physicalConstraintDefined_one (hL : 2 ≤ L)
    (Ω : ℕ → Finset (BareSite ι L N K)) :
    ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n),
      physicalConstraintDefined L N K Ω 1 A := by
  simp only [physicalConstraintDefined]
  refine Filter.eventually_all.2 fun c ↦ ?_
  have hle : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  have e := towerSize_eq_add_sub L N K hle
  have hc₀ : 0 < min (straighteningRadius (Fintype.card ι) L / 4)
      ((L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant (Fintype.card ι) L)) := by
    have h1 := straighteningRadius_pos (Fintype.card ι) L
    have hL0 : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L)
    have h2 : 0 < straighteningRemainderConstant (Fintype.card ι) L := by
      unfold straighteningRemainderConstant
      positivity
    have h3 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    exact lt_min (by positivity) (by positivity)
  have hLk : ((L : ℝ) ^ (K - c.1)) ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne L)
  let F : (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) →
      Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))) := fun A ↦
    ((L : ℝ) ^ (K - c.1)) • fun l ↦ (((levelSpacing L K : ℝ) : ℂ) •
      innerExtend n (Pi.single · 1) (Ω 0) A) (castLink _ (towerSize L N K) l)
  have hF : Continuous F :=
    (continuous_const_smul ((L : ℝ) ^ (K - c.1))).comp
      (continuous_pi fun l ↦ (continuous_apply (castLink _ (towerSize L N K) l)).comp
        ((continuous_const_smul (((levelSpacing L K : ℝ) : ℂ))).comp
          (innerExtend n (Pi.single · 1) (Ω 0)).continuous_of_finiteDimensional))
  have hF0 : F 0 = 0 := by
    funext l
    simp [F]
  have hev : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n),
      F A ∈ Metric.closedBall (0 : Form ι n (ι → ZMod (towerSize L N (c.1 + (K - c.1)))))
        (min (straighteningRadius (Fintype.card ι) L / 4)
          ((L : ℝ) ^ 2 * Real.log 2 / (8 * straighteningRemainderConstant (Fintype.card ι) L))) :=
    hF.continuousAt.preimage_mem_nhds (by rw [hF0]; exact Metric.closedBall_mem_nhds 0 hc₀)
  refine hev.mono fun A hA ↦ ?_
  rw [Metric.mem_closedBall, dist_zero_right] at hA
  have key := (straightenedIterate_one_le L (N := N) hL c.1 (K - c.1) hA).1 c.2.1
  rw [cast_one_linkUnits e]
  have hcast : cast (congrArg (fun s : ℕ ↦ Form ι n (ι → ZMod s)) e)
      (((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A) =
      ((L : ℝ) ^ (K - c.1))⁻¹ • F A := by
    simp only [F, smul_smul, inv_mul_cancel₀ hLk, one_smul]
    funext l
    exact cast_form_apply e _ l
  rw [hcast]
  exact key

/-- **The ordered scalar mean is gauge covariant where the complex iterates exist** (YM3
L19290–19292 with eq:flat-complex-scalar-transport, L18835–18838, and
`scalarTransport_gaugeTransform`; "These definitions are made wherever the local maps exist",
L19288–19290): if at every top `y` the complex iterate from the bare level is defined at some link
from `y` (`finestComplexAverageDefined`), then `Q′(𝐔^g) = Ad_τ Q′(𝐔) Ad_σ⁻¹`, with `g_τ(y) = g` at
the bare site `levelEmbedN y` of the top and `g_σ` the restriction of `g` to `Ω₀`. -/
theorem orderedScalarMean_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hU : ∀ y : TopIndex ι L N K Ω, ∃ μ : ι,
      finestComplexAverageDefined L N K y.1 U ⟨y.2.1, μ⟩) :
    orderedScalarMean L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) =
      colourConj n (fun y : TopIndex ι L N K Ω ↦ g (levelEmbedN L N K y.1 y.2.1)) ∘ₗ
        orderedScalarMean L N K Ω U ∘ₗ colourConj n (star fun x : ↥(Ω 0) ↦ g x.1) := by
  refine LinearMap.ext fun lam ↦ funext fun y ↦ ?_
  obtain ⟨μ, hμ⟩ := hU y
  have hle : (y.1 : ℕ) ≤ K := Nat.le_of_lt_succ y.1.2
  have e := towerSize_eq_add_sub L N K hle
  have hμ' : complexLevelAverageDefined (Matrix n n ℂ) L N y.1 (K - y.1)
      (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
        (towerSize_eq_add_sub L N K hle)) U) ⟨y.2.1, μ⟩ := by
    have h := hμ
    rw [finestComplexAverageDefined, dite_eq_left hle] at h
    exact h
  rw [LinearMap.comp_apply, LinearMap.comp_apply, colourConj_apply, orderedScalarMean_apply,
    orderedScalarMean_apply, map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsite : (⟨y.2.1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N y.1)) ι).site =
      towerIndex L N (y.1 + (K - y.1)) y.1 (cast (congrArg (fun s : ℕ ↦ ι → ZMod s)
        (towerSize_eq_add_sub L N K hle)) x.1) := by
    rw [towerIndex_castSite_eq hle, cast_site_eq_castSite e, castSite_castSite e]
    exact (mem_filter.1 hx).2.symm
  have hT := scalarTransport_gaugeTransform (L := L) (N := N) y.1 (K - y.1)
    (cast (congrArg (fun s : ℕ ↦ (ι → ZMod s) → unitary (Matrix n n ℂ))
      (towerSize_eq_add_sub L N K hle)) g) hsite hμ'
  rw [cast_gaugeTransform e, hT, cast_siteFun_apply e, cast_siteFun_apply e,
    castSite_levelEmbedN (Nat.add_sub_cancel' hle), cast_site_eq_castSite e, castSite_castSite e,
    tracelessConj_unitary_mul_mul_star]
  rfl

/-- **The physical constraint is gauge covariant on its domain** (YM3 L19278–19281, with
eq:straightening-covariance along the straightened iterates, `straightenedIterate_gaugeTransform`,
read through the tower casts): `𝒬^{𝐔^g}(Ad_β A) = Ad_ρ 𝒬^𝐔(A)`, with `g_ρ(c) = g` at the bare
site `levelEmbedN c₋` of the row and `g_β(b) = g(b₋)`. -/
theorem physicalConstraint_gaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    {A : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n}
    (hA : physicalConstraintDefined L N K Ω U A) :
    physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U)
        (colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A) =
      colourConj n
        (fun c : RowIndex (reducedRows L N K Ω) ↦ g (levelEmbedN L N K c.1 c.2.1.site))
        (physicalConstraint L N K Ω U A) := by
  funext c
  have hle : (c.1 : ℕ) ≤ K := Nat.le_of_lt_succ c.1.2
  have e := towerSize_eq_add_sub L N K hle
  have hF : ((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0)
      (colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A) =
      fun l ↦ tracelessConj n (g l.site : Matrix n n ℂ)
        ((((levelSpacing L K : ℝ) : ℂ) • innerExtend n (Pi.single · 1) (Ω 0) A) l) :=
    funext fun l ↦ by rw [Pi.smul_apply, Pi.smul_apply, innerExtend_colourConj, map_smul]
  have hS := (straightenedIterate_gaugeTransform (L := L) (N := N) c.1 (K - c.1)
    (cast (congrArg (fun s : ℕ ↦ (ι → ZMod s) → unitary (Matrix n n ℂ))
      (towerSize_eq_add_sub L N K hle)) g) (hA c)).2
  simp only [physicalConstraint, colourConj_apply]
  rw [cast_gaugeTransform e, hF, cast_form_tracelessConj e, hS, map_smul, cast_siteFun_apply e,
    castSite_levelEmbedN (Nat.add_sub_cancel' hle)]

/-- **The physical constraint is gauge covariant near `0`** where it is defined near `0`
(`physicalConstraint_gaugeTransform`): the eventual identity of
`fderiv_physicalConstraint_gaugeTransform_of_eventuallyEq`. -/
theorem physicalConstraint_gaugeTransform_eventuallyEq (Ω : ℕ → Finset (BareSite ι L N K))
    (U : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hU : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n),
      physicalConstraintDefined L N K Ω U A) :
    physicalConstraint L N K Ω (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ g) U) ∘
          colourConj n (fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) =ᶠ[𝓝 0]
      colourConj n
        (fun c : RowIndex (reducedRows L N K Ω) ↦ g (levelEmbedN L N K c.1 c.2.1.site)) ∘
          physicalConstraint L N K Ω U :=
  hU.mono fun _ hA ↦ physicalConstraint_gaugeTransform L N K Ω U g hA

/-- **The constrained background system is gauge covariant** (YM3 L25769–25826 with L19232–19312;
the gauge invariance of Proposition II-147-20, L43800–43803, at the background system; "These
definitions are made wherever the local maps exist", L19288–19290): at a pair `P` whose complex
iterates are defined at a link from every top (`finestComplexAverageDefined`, the domain of the
ordered scalar mean `Q′`) and whose physical constraint `𝒬` is defined near `0`
(`physicalConstraintDefined`), the system at `P^g = (U^g, Ad(g) 𝐉)` is the colour transform
`S(P^g) = S(P)^{(g_σ, g_β, g_τ, g_ρ)}` (`colourTransform`), with `g_σ`, `g_β` the restrictions of
`g` to the sites and bond starts of `Ω₀` and `g_τ`, `g_ρ` its values at the bare sites
(`levelEmbedN`) of the tops and of the row starts. -/
theorem backgroundSystemIn_pairGaugeTransform (Ω : ℕ → Finset (BareSite ι L N K))
    (amb : Finset (BareSite ι L N K)) (P : Pair ι n (BareSite ι L N K))
    (g : BareSite ι L N K → unitary (Matrix n n ℂ))
    (hQ : ∀ y : TopIndex ι L N K Ω, ∃ μ : ι,
      finestComplexAverageDefined L N K y.1 P.1 ⟨y.2.1, μ⟩)
    (hC : ∀ᶠ A in 𝓝 (0 : ↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n),
      physicalConstraintDefined L N K Ω P.1 A) :
    backgroundSystemIn L N K Ω amb
        (pairGaugeTransform (Pi.single · 1) (Unitary.toUnits ∘ g) P) =
      (backgroundSystemIn L N K Ω amb P).colourTransform (fun x ↦ g x.1) (fun b ↦ g b.1.site)
        (fun y ↦ g (levelEmbedN L N K y.1 y.2.1))
        (fun c ↦ g (levelEmbedN L N K c.1 c.2.1.site)) := by
  have hC' := physicalConstraint_gaugeTransform_eventuallyEq L N K Ω P.1 g hC
  unfold backgroundSystemIn BackgroundSystem.colourTransform
  simp only [pairGaugeTransform]
  rw [BackgroundSystem.mk.injEq]
  refine ⟨rfl, rfl, rfl, rfl, regionLaplacianOp_gaugeTransform _ _ _ _ _,
    regionGradientOp_gaugeTransform _ _ _ _ _,
    orderedScalarMean_gaugeTransform L N K Ω P.1 g hQ, rfl, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact LinearMap.ext fun A ↦
      fderiv_physicalConstraint_gaugeTransform_of_eventuallyEq L N K Ω P.1 g _ hC' A
  · refine LinearMap.ext₂ fun A₁ A₂ ↦ ?_
    have e := fderiv_fderiv_regionActionIn_gaugeTransform L N K Ω amb P.1 g
      (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₁)
      (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦ g b.1.site) A₂)
    rw [colourConj_colourConj_star, colourConj_colourConj_star] at e
    exact e
  · exact LinearMap.ext₂ fun A₁ A₂ ↦
      fderiv_fderiv_physicalConstraint_gaugeTransform_of_eventuallyEq L N K Ω P.1 g _ hC'
        A₁ A₂
  · refine LinearMap.ext₂ fun A v ↦ ?_
    have e := congrArg (fun T ↦ T (colourConj n (star fun b : ↥(innerBonds (Pi.single · 1) (Ω 0)) ↦
      g b.1.site) A) (colourConj n (star fun x : ↥(Ω 0) ↦ g x.1) v))
      (currentBondPairing_gaugeTransform (Pi.single · 1) (Ω 0)
        (levelSpacing L K ^ Fintype.card ι) P.1 P.2 g)
    simpa only [LinearMap.compl₁₂_apply, colourConj_colourConj_star] using e
  · refine LinearMap.ext₂ fun v v' ↦ ?_
    have e := congrArg (fun T ↦ T (colourConj n (star fun x : ↥(Ω 0) ↦ g x.1) v)
      (colourConj n (star fun x : ↥(Ω 0) ↦ g x.1) v'))
      (currentSitePairing_gaugeTransform (Pi.single · 1) (Ω 0)
        (levelSpacing L K ^ Fintype.card ι) (levelSpacing L K) P.1 P.2 g)
    simpa only [LinearMap.compl₁₂_apply, colourConj_colourConj_star] using e
  · funext b
    exact toTraceless_units_conj (Unitary.toUnits (g b.1.site)) (P.2 b.1)

end Tower

end LatticeGauge.LargeField
