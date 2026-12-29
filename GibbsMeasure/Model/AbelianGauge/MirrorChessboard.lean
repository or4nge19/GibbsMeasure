/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.MirrorTranslation
public import GibbsMeasure.Specification.ReflectionPositivity.TranslationChessboard

/-!
# The chessboard estimate at a chamber mirror with a translation

The even Grassmann insertions depending on the photon configuration form a commutative ring
`ConfigEven` (pointwise, the even part of the exterior algebra being commutative). The translation
of the chamber sites and of the configurations by a lattice vector `a` (`shiftAut a`) and the
Grassmann reflection of a split mirror together with the reflection of the configurations
(`reflectAut`) are multiplicative automorphisms of it, with

* `shiftAut a * shiftAut b = shiftAut (a + b)`, `shiftAut 0 = 1` (`shiftAut_mul`, `shiftAut_zero`);
* `reflectAut * reflectAut = 1` (`reflectAut_mul_self`);
* `reflectAut * shiftAut (p v) * reflectAut = shiftAut (p (R v))`, `R` the linear part of the
  mirror (`reflectAut_mul_shiftAut_mul_reflectAut`); for `v` along the normal, `R v = -v`.

The chamber functional is covariant under the translation:
`Z_τ[shiftAut a G] = Z_{τ_a* τ}[G]` (`chamberFunctional_shiftAut`), from
`AbelianGauge.chamberFunctional_pullbackConfig`.

These are the hypotheses on `T` and `Θ` of the one-direction chessboard estimate
`MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold` ([LP1] `thm:slab-chessboard`).

## Main definitions

* `AffineSignedPerm.ConfigEven`: the even Grassmann insertions.
* `AffineSignedPerm.shiftAut`, `AffineSignedPerm.ChamberSplit.reflectAut`.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §3.1, Proposition `thm:slab-chessboard`.
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s]

omit [DecidableEq X] [Fintype X] in
/-- The linear part of a translation is the identity. -/
theorem signedPerm_translate {p : (Fin (n + 1) → ℤ) →+ X} (a : X) :
    (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).signedPerm = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · funext j
    rfl
  · rfl

/-- **The translation substitution is the relabeling by the translation of the chamber sites.** -/
theorem isometrySubst_translate [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
    {p : (Fin (n + 1) → ℤ) →+ X} (a : X) :
    AbelianGauge.isometrySubst (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a)
      (1 : Matrix s s ℂ) 1 = siteRelabel (siteShift a) := by
  have hR := signedPerm_translate (p := p) a
  refine LinearMap.ext fun v ↦ ?_
  ext q
  obtain ⟨⟨⟨y, α⟩, c⟩, rfl⟩ := toLex.surjective q
  have hE : (chamberEquiv (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toEquiv
      (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).signedPerm).symm y =
      (siteShift a).symm y := by
    rw [hR]
    refine Prod.ext ?_ ?_
    · change (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a).toEquiv.symm y.1 = y.1 + -a
      rw [Equiv.symm_apply_eq, LatticeIsometry.translate_apply, neg_add_cancel_right]
    · simp [chamberEquiv, siteShift]
  fin_cases c <;>
  · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, AbelianGauge.isometrySubst,
      LinearMap.comp_apply, LinearEquiv.coe_coe, relabel_apply, siteRelabel_apply,
      Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, Equiv.refl_symm,
      Equiv.refl_apply, pairMap_apply_toLex_zero, pairMap_apply_toLex_one, transpose_apply,
      kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul, hE]
    rw [← Fintype.sum_prod_type']
    simp

/-! ### The even Grassmann insertions and their automorphisms -/

variable (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ) (s) in
/-- **The even Grassmann insertions** depending on the photon configuration: a commutative ring,
the even part of the exterior algebra being commutative. -/
abbrev ConfigEven :=
  AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
    CliffordAlgebra.even (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))

variable {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- The translation of an insertion by `a`, as a function. -/
def shiftFun (a : X) (G : ConfigEven s p r) : ConfigEven s p r :=
  fun c ↦ ⟨map (siteRelabel (siteShift a)) (G (AbelianGauge.pullbackConfig
    (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) r 1 c)), map_mem_even _ (G _).2⟩

omit [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s] [Fintype s] in
theorem map_siteRelabel_map_siteRelabel (P Q : X × SignedPerm (Fin (n + 1)) ≃
    X × SignedPerm (Fin (n + 1)))
    (x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) :
    map (siteRelabel P) (map (siteRelabel Q) x) = map (siteRelabel (Q.trans P)) x := by
  rw [← AlgHom.comp_apply, map_comp_map, siteRelabel_comp]

omit [Fintype X] [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftFun_shiftFun [Finite X] (a b : X) (G : ConfigEven s p r) :
    shiftFun a (shiftFun b G) = shiftFun (a + b) G := by
  have := Fintype.ofFinite X
  funext c
  refine Subtype.ext ?_
  simp only [shiftFun, map_siteRelabel_map_siteRelabel, siteShift_trans,
    AbelianGauge.pullbackConfig_translate_translate, add_comm b a]

omit [Fintype X] [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftFun_zero [Finite X] (G : ConfigEven s p r) : shiftFun 0 G = G := by
  have := Fintype.ofFinite X
  funext c
  refine Subtype.ext ?_
  simp only [shiftFun, siteShift_zero, siteRelabel_refl, ExteriorAlgebra.map_id,
    AlgHom.id_apply, AbelianGauge.pullbackConfig_translate_zero]

/-- **The translation of the insertions** by `a`, a multiplicative automorphism. -/
def shiftAut (a : X) : MulAut (ConfigEven s p r) where
  toFun := shiftFun a
  invFun := shiftFun (-a)
  left_inv G := by rw [shiftFun_shiftFun, neg_add_cancel, shiftFun_zero]
  right_inv G := by rw [shiftFun_shiftFun, add_neg_cancel, shiftFun_zero]
  map_mul' G H := by
    funext c
    exact Subtype.ext (map_mul _ _ _)

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_apply (a : X) (G : ConfigEven s p r) : shiftAut a G = shiftFun a G :=
  rfl

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_mul (a b : X) :
    shiftAut (p := p) (r := r) (s := s) a * shiftAut b = shiftAut (a + b) :=
  MulEquiv.ext fun G ↦ shiftFun_shiftFun a b G

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_zero : shiftAut (p := p) (r := r) (s := s) (0 : X) = 1 :=
  MulEquiv.ext fun G ↦ shiftFun_zero G

omit [DecidableEq X] [DecidableEq s] [Fintype s] in
theorem shiftAut_pow (a : X) (k : ℕ) :
    shiftAut (p := p) (r := r) (s := s) a ^ k = shiftAut (k • a) := by
  induction k with
  | zero => rw [pow_zero, zero_smul, shiftAut_zero]
  | succ k ih => rw [pow_succ, ih, shiftAut_mul, succ_nsmul]

section Reflection

variable (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) {m : Fin (n + 1) → ℤ}
  {γ : Fin (n + 1) → Matrix s s ℂ}

/-- The Grassmann reflection keeps the even elements. -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_mem_even (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ)
      {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    θ.grassmannReflect m γ x ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) := by
  have h := mapSemilinear_mem_even (grassmannReflection (chamberReflect θ)
    (spinMatrix γ (unitNormal m))) hx
  rw [← Subalgebra.mem_toSubmodule, CliffordAlgebra.even_toSubmodule] at h ⊢
  exact (CliffordAlgebra.reverse_mem_evenOdd_iff _).2 h

/-- The Grassmann reflection is multiplicative on the even elements. -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_mul_of_mem_even
    (m : Fin (n + 1) → ℤ) (γ : Fin (n + 1) → Matrix s s ℂ)
    {x y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    θ.grassmannReflect m γ (x * y) = θ.grassmannReflect m γ x * θ.grassmannReflect m γ y := by
  rw [LatticeReflection.grassmannReflect, map_mul, CliffordAlgebra.reverse.map_mul]
  exact ((Subalgebra.mem_center_iff.1 (even_le_center (θ.grassmannReflect_mem_even m γ hy)))
    (θ.grassmannReflect m γ x)).symm

/-- The reflection of an insertion at the mirror of `(θ, m)`, as a function. -/
def _root_.CubicalCochain.LatticeReflection.reflectFun (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ) (G : ConfigEven s p r) : ConfigEven s p r :=
  fun c ↦ ⟨θ.grassmannReflect m γ (G (AbelianGauge.reflect θ r 1 c)),
    θ.grassmannReflect_mem_even m γ (G _).2⟩

theorem _root_.CubicalCochain.LatticeReflection.reflectFun_reflectFun (hm : m ⬝ᵥ m ∣ 2)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (G : ConfigEven s p r) :
    θ.reflectFun m γ (θ.reflectFun m γ G) = G := by
  funext c
  refine Subtype.ext ?_
  simp only [LatticeReflection.reflectFun, AbelianGauge.reflect_reflect,
    θ.grassmannReflect_grassmannReflect hm hγ hγγ]

/-- **The reflection of the insertions** at the mirror of a lattice reflection `θ` with integer
normal `m` (`m ⬝ᵥ m ∣ 2`), a multiplicative involution. -/
def _root_.CubicalCochain.LatticeReflection.reflectAut (hm : m ⬝ᵥ m ∣ 2)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    MulAut (ConfigEven s p r) where
  toFun := θ.reflectFun m γ
  invFun := θ.reflectFun m γ
  left_inv := θ.reflectFun_reflectFun hm hγ hγγ
  right_inv := θ.reflectFun_reflectFun hm hγ hγγ
  map_mul' G H := by
    funext c
    exact Subtype.ext (θ.grassmannReflect_mul_of_mem_even m γ (H _).2)

variable (hm : m ⬝ᵥ m ∣ 2) (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

theorem _root_.CubicalCochain.LatticeReflection.reflectAut_apply (G : ConfigEven s p r) :
    θ.reflectAut hm hγ hγγ G = θ.reflectFun m γ G :=
  rfl

theorem _root_.CubicalCochain.LatticeReflection.reflectAut_mul_self :
    θ.reflectAut (r := r) hm hγ hγγ * θ.reflectAut hm hγ hγγ = 1 :=
  MulEquiv.ext fun G ↦ θ.reflectFun_reflectFun hm hγ hγγ G

/-- **The reflection conjugates a translation along the normal to the reflected translation**:
`Θ T_{p v} Θ = T_{p (R v)}`. -/
theorem _root_.CubicalCochain.LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut
    (v : Fin (n + 1) → ℤ) :
    θ.reflectAut (r := r) hm hγ hγγ * shiftAut (p v) * θ.reflectAut hm hγ hγγ =
      shiftAut (p (θ.signedPerm • v)) := by
  refine MulEquiv.ext fun G ↦ ?_
  funext c
  refine Subtype.ext ?_
  have hP : (θ.chamberReflectPerm.trans (siteShift (p v))).trans θ.chamberReflectPerm =
      siteShift (p (θ.signedPerm • v)) :=
    Equiv.ext fun x ↦ chamberReflect_siteShift_chamberReflect θ v x
  simp only [MulAut.mul_apply, LatticeReflection.reflectAut_apply, shiftAut_apply,
    LatticeReflection.reflectFun, shiftFun]
  rw [θ.grassmannReflect_map_siteRelabel_grassmannReflect hm hγ hγγ, hP,
    AbelianGauge.reflect_pullbackConfig_translate_reflect]

end Reflection

variable [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]

/-- **Translation covariance of the chamber functional**: `Z_τ[T_a G] = Z_{τ_a* τ}[G]`. -/
theorem chamberFunctional_shiftAut (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ M : ℝ) (τ : CubicalCell X (Fin (n + 1)) 1 → Circle) (hr : 0 < r) (a : X)
    (G : ConfigEven s p r) :
    AbelianGauge.chamberFunctional p γ w ρ M τ r (fun c ↦ (shiftAut a G c : _)) =
      AbelianGauge.chamberFunctional p γ w ρ M (pullbackLinkField
        (LatticeIsometry.translate (fun μ ↦ p (Pi.single μ 1)) a) τ) r (fun c ↦ (G c : _)) := by
  rw [AbelianGauge.chamberFunctional_pullbackConfig _ w ρ M τ hr (S := 1) (S' := 1) (mul_one 1)
    (fun v ↦ by rw [Matrix.one_mul, Matrix.mul_one, signedPerm_translate, one_smul]),
    isometrySubst_translate]
  rfl

/-! ### Insertions supported on a set of chamber sites -/

/-- The spinor components of a set of chamber sites. -/
def siteComps (U : Set (X × SignedPerm (Fin (n + 1)))) : Set ((X × SignedPerm (Fin (n + 1))) × s) :=
  {a | a.1 ∈ U}

omit [AddCommGroup X] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The Grassmann reflection moves the support by the reflection of the sites.** -/
theorem grassmannReflection_mem_supportSpan {θ : X × SignedPerm (Fin (n + 1)) →
    X × SignedPerm (Fin (n + 1))} (hθ : Function.Involutive θ) (J : Matrix s s ℂ)
    {U : Set (X × SignedPerm (Fin (n + 1)))}
    {v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ}
    (hv : v ∈ supportSpan ℂ (siteComps (s := s) U)) :
    grassmannReflection θ J v ∈ supportSpan ℂ (siteComps (s := s) {x | θ x ∈ U}) := by
  refine mem_supportSpan.2 fun q hq ↦ ?_
  obtain ⟨⟨a, c⟩, rfl⟩ := toLex.surjective q
  have hq' : θ a.1 ∉ U := by simpa [siteComps] using hq
  have h0 (α : s) (c' : Fin 2) : v (toLex ((θ a.1, α), c')) = 0 :=
    mem_supportSpan.1 hv _ (by simpa [siteComps] using hq')
  fin_cases c
  · simp [grassmannReflection_apply_zero hθ, h0]
  · simp [grassmannReflection_apply_one hθ, h0]

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The Grassmann reflection maps the algebra of `U` to that of its reflection.** -/
theorem _root_.CubicalCochain.LatticeReflection.grassmannReflect_mem_supportAlg
    (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)) (m : Fin (n + 1) → ℤ)
    (γ : Fin (n + 1) → Matrix s s ℂ) {U : Set (X × SignedPerm (Fin (n + 1)))}
    {x : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hx : x ∈ supportAlg ℂ (siteComps (s := s) U)) :
    θ.grassmannReflect m γ x ∈ supportAlg ℂ (siteComps (s := s) {y | chamberReflect θ y ∈ U}) :=
  reverse_mem_supportAlg (mapSemilinear_mem_supportAlg _
    (fun _ hv ↦ grassmannReflection_mem_supportSpan (chamberReflect_involutive θ) _ hv)
    hx)

namespace ChamberMirror

variable (C : ChamberMirror p) {γ : Fin (n + 1) → Matrix s s ℂ} {w : Fin (n + 2) → ℝ} {ρ : ℝ}
  (M : ℝ)

/-- **The adapted reflection is the geometric one** on even insertions supported where the gauge
of the seam is a sign, constant on the sites and on their reflection. -/
theorem reflect_eq_split_reflect {U : Set (X × SignedPerm (Fin (n + 1)))} {ε₃ ε₄ : Circle}
    (h₃ : ε₃ * ε₃ = 1) (hgU : ∀ x ∈ U, C.gauge x = ε₃) (h₄ : ε₄ * ε₄ = 1)
    (hgV : ∀ x, chamberReflect C.split.refl x ∈ U → C.gauge x = ε₄)
    {y : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hy : y ∈ supportAlg ℂ (siteComps (s := s) U))
    (he : y ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
    C.reflect γ y = C.split.refl.grassmannReflect C.split.normal γ y := by
  have h₄' : ε₄⁻¹ * ε₄⁻¹ = 1 := by rw [← mul_inv, h₄, inv_one]
  rw [ChamberMirror.reflect, map_gaugeSubst_eq_self_of_mem_even h₃ (fun a ha ↦ hgU a.1 ha) hy he,
    map_gaugeSubst_eq_self_of_mem_even h₄' (fun a ha ↦ by
      simp only [Pi.inv_apply, hgV a.1 ha])
        (C.split.refl.grassmannReflect_mem_supportAlg C.split.normal γ hy)
      (C.split.refl.grassmannReflect_mem_even C.split.normal γ he)]

variable (γ w ρ) in
/-- **Cauchy–Schwarz at a chamber mirror for the geometric reflection**: for a background
`τ₀ · seam · dλ` and even insertions of the closed-upper data supported on a set `U` of upper
chamber sites, on which (and on whose reflection) `λ` and the gauge of the seam are signs,
`‖Z[Θ(Φ'(θ c)) Φ(c)]‖² ≤ ‖Z[Θ(Φ(θ c)) Φ(c)]‖ ‖Z[Θ(Φ'(θ c)) Φ'(c)]‖`, `Θ` the Grassmann
reflection of the split ([LP1] `eq:reg-grassmann-reflection`). -/
theorem norm_chamberFunctional_split_reflect_mul_sq_le
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) (lam : X → Circle)
    {U : Set (X × SignedPerm (Fin (n + 1)))} (hU : siteComps (s := s) U ⊆ C.upperComps)
    {ε₁ ε₂ ε₃ ε₄ : Circle} (h₁ : ε₁ * ε₁ = 1) (hlU : ∀ x ∈ U, (lam x.1)⁻¹ = ε₁)
    (h₂ : ε₂ * ε₂ = 1) (hlV : ∀ x, chamberReflect C.split.refl x ∈ U → (lam x.1)⁻¹ = ε₂)
    (h₃ : ε₃ * ε₃ = 1) (hgU : ∀ x ∈ U, C.gauge x = ε₃) (h₄ : ε₄ * ε₄ = 1)
    (hgV : ∀ x, chamberReflect C.split.refl x ∈ U → C.gauge x = ε₄)
    {Φ' Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hs' : ∀ q, Φ' q ∈ supportAlg ℂ (siteComps (s := s) U))
    (hs : ∀ q, Φ q ∈ supportAlg ℂ (siteComps (s := s) U))
    (he' : ∀ q, Φ' q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (he : ∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hm' : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S)
    (hm : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S) {K' K : ℝ}
    (hb' : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S‖ ≤ K')
    (hb : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S‖ ≤ K) :
    ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c))‖ ^ 2 ≤
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c))‖ *
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) *
        Φ' (AbelianGauge.upperData C.photon c))‖ := by
  have hZ {Ψ' Ψ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
      (hs' : ∀ q, Ψ' q ∈ supportAlg ℂ (siteComps (s := s) U))
      (hs : ∀ q, Ψ q ∈ supportAlg ℂ (siteComps (s := s) U))
      (he' : ∀ q, Ψ' q ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
      (he : ∀ q, Ψ q ∈ CliffordAlgebra.even
        (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) :
      AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Ψ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) * Ψ (AbelianGauge.upperData C.photon c)) =
      AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r
        (fun c ↦ C.reflect γ (Ψ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
            Ψ (AbelianGauge.upperData C.photon c)) := by
    rw [AbelianGauge.chamberFunctional_mul_gaugeLinkField, C.photon_eq]
    congr 1
    funext c
    rw [map_mul, map_gaugeSubst_eq_self_of_mem_even h₁ (fun a ha ↦ hlU a.1 ha) (hs _) (he _),
      map_gaugeSubst_eq_self_of_mem_even h₂ (fun a ha ↦ hlV a.1 ha)
        (C.split.refl.grassmannReflect_mem_supportAlg C.split.normal γ (hs' _))
          (C.split.refl.grassmannReflect_mem_even C.split.normal γ (he' _)),
      C.reflect_eq_split_reflect h₃ hgU h₄ hgV (hs' _) (he' _)]
  rw [hZ hs' hs he' he, hZ hs hs he he, hZ hs' hs' he' he']
  exact C.norm_chamberFunctional_reflect_mul_sq_le_of_mem γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr
    (fun q ↦ supportAlg_mono hU (hs' q)) (fun q ↦ supportAlg_mono hU (hs q)) he' he hm' hm hb' hb

variable (γ w ρ) in
/-- **Cauchy–Schwarz at a chamber mirror for the geometric reflection, with invariant insertions**:
for a background `τ₀ · seam · dλ`, even insertions of the closed-upper data supported on the upper
chamber sites, invariant (with their reflections) under the gauge substitution of `λ⁻¹`, and on
which the adapted reflection is the geometric one,
`‖Z[Θ(Φ'(θ c)) Φ(c)]‖² ≤ ‖Z[Θ(Φ(θ c)) Φ(c)]‖ ‖Z[Θ(Φ'(θ c)) Φ'(c)]‖`. -/
theorem norm_chamberFunctional_split_reflect_mul_sq_le_of_inv
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : |ρ| ≤ 1) (hw : ∀ i, 0 ≤ w i)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) (lam : X → Circle)
    {Φ' Φ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
    (hs' : ∀ q, Φ' q ∈ supportAlg ℂ C.upperComps) (hs : ∀ q, Φ q ∈ supportAlg ℂ C.upperComps)
    (he' : ∀ q, Φ' q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (he : ∀ q, Φ q ∈ CliffordAlgebra.even
      (0 : QuadraticForm ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)))
    (hm' : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S)
    (hm : ∀ S, Measurable fun q ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S) {K' K : ℝ}
    (hb' : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ' q) S‖ ≤ K')
    (hb : ∀ q S, ‖(Pi.basisFun ℂ _).ExteriorAlgebra.repr (Φ q) S‖ ≤ K)
    (hi' : ∀ q, map (gaugeSubst fun x ↦ (lam x.1)⁻¹) (Φ' q) = Φ' q)
    (hi : ∀ q, map (gaugeSubst fun x ↦ (lam x.1)⁻¹) (Φ q) = Φ q)
    (hiR' : ∀ q, map (gaugeSubst fun x ↦ (lam x.1)⁻¹)
      (C.split.refl.grassmannReflect C.split.normal γ (Φ' q)) =
      C.split.refl.grassmannReflect C.split.normal γ (Φ' q))
    (hiR : ∀ q, map (gaugeSubst fun x ↦ (lam x.1)⁻¹)
      (C.split.refl.grassmannReflect C.split.normal γ (Φ q)) =
      C.split.refl.grassmannReflect C.split.normal γ (Φ q))
    (hC' : ∀ q, C.reflect γ (Φ' q) = C.split.refl.grassmannReflect C.split.normal γ (Φ' q))
    (hC : ∀ q, C.reflect γ (Φ q) = C.split.refl.grassmannReflect C.split.normal γ (Φ q)) :
    ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c))‖ ^ 2 ≤
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) *
        Φ (AbelianGauge.upperData C.photon c))‖ *
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Φ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) *
        Φ' (AbelianGauge.upperData C.photon c))‖ := by
  have hZ {Ψ' Ψ : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
      (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
      (hi : ∀ q, map (gaugeSubst fun x ↦ (lam x.1)⁻¹) (Ψ q) = Ψ q)
      (hiR : ∀ q, map (gaugeSubst fun x ↦ (lam x.1)⁻¹)
        (C.split.refl.grassmannReflect C.split.normal γ (Ψ' q)) =
        C.split.refl.grassmannReflect C.split.normal γ (Ψ' q))
      (hC : ∀ q, C.reflect γ (Ψ' q) = C.split.refl.grassmannReflect C.split.normal γ (Ψ' q)) :
      AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Ψ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) * Ψ (AbelianGauge.upperData C.photon c)) =
      AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam) r
        (fun c ↦ C.reflect γ (Ψ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.photon.toLatticeReflection r 1 c))) *
            Ψ (AbelianGauge.upperData C.photon c)) := by
    rw [AbelianGauge.chamberFunctional_mul_gaugeLinkField, C.photon_eq]
    congr 1
    funext c
    rw [map_mul, hi, hiR, hC]
  rw [hZ hi hiR' hC', hZ hi hiR hC, hZ hi' hiR' hC']
  exact C.norm_chamberFunctional_reflect_mul_sq_le_of_mem γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr
    hs' hs he' he hm' hm hb' hb

end ChamberMirror

end AffineSignedPerm
