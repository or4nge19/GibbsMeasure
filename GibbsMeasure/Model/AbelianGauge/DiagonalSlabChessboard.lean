/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalChessboard

/-!
# The chessboard estimate in a diagonal direction

On a lattice `Γ ≤ ℤⁿ⁺¹` split along `e_τ - e_σ` with half period `m = N · 2g`, cut by the
diagonal levels `ℓ = x_τ - x_σ mod 2m` into the `2N` open slabs `j · 2g < ℓ < (j + 1) · 2g`, the
chamber functional `Z` with background `τ₀ · diagCoordSeam` satisfies the one-direction
chessboard estimate

  `‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖`

for even insertions `Y_z` local in the open slab `0` (`SlabLocal`), `T` the translation by
`g (e_τ - e_σ)` and `Fold` the fold of `TranslationChessboard` with the Grassmann reflection `Θ`
in the mirror `ℓ = 0` (`norm_chamberFunctional_prod_pow_le_prod_slabFold`). It is Georgii's
Lemma (17.9) through `MeasureTheory.GibbsMeasure.norm_pow_prod_le_prod_slabFold`, from:

* Cauchy–Schwarz at a chamber mirror for local insertions of the closed upper half on whose sites
  the level gauge and the gauge of the seam are signs
  (`ChamberMirror.norm_chamberFunctional_reflectAut_mul_sq_le`), at the diagonal mirror `ℓ = 0`
  for the insertions of the upper open slabs (`norm_chamberFunctional_diagReflectAut_mul_sq_le`):
  the diagonal seam is the seam of the mirror times a level gauge `-1` on the upper slabs and `1`
  on the lower ones, and the gauge of the mirror is `1` off the levels `0, m`;
* the invariance of the functional of slab-local products under `T`
  (`chamberFunctional_shiftAut_prod`, `chamberFunctional_diagShiftAut_prod_slabPlace`);
* the relations `T^{2N} = 1`, `Θ² = 1`, `Θ T Θ = T⁻¹` (`diagShiftAut_pow`,
  `diagReflectAut_mul_diagShiftAut_mul_diagReflectAut`).

No transfer operator enters. This is the rectangular chessboard in the diagonal frame used by the
amplification [LP1] `thm:diag-amplification` (its first step, `eq:diag-amplified-power`, needs it
in the three directions of `D(a, b, c)`; this file is the direction `x_τ - x_σ`). The comparison
from the diagonal to the coordinate frame (`eq:slab-chessboard-coordinate`, the straightenings)
is not done here.

The automorphisms `diagShiftAut`, `diagReflectAut` are typed with the multiplication of the
commutative monoid of insertions, as `TranslationChessboard` uses it: mixing it with the
multiplication found directly on the insertions makes the unifier unfold the ring structure of the
even Grassmann algebra, so the proofs relating them to `shiftAut` and `reflectAut` are in term
mode.

## Main results

* `AffineSignedPerm.ChamberMirror.norm_chamberFunctional_reflectAut_mul_sq_le`.
* `AffineSignedPerm.norm_chamberFunctional_diagReflectAut_mul_sq_le`.
* `AffineSignedPerm.norm_chamberFunctional_prod_pow_le_prod_slabFold`.
* `AbelianGauge.norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold`: the direction `ℓ₋`
  of `D(a, b, c)` with the antiperiodic background `diagTorusBackground a b c 1 1 1`, which is the
  diagonal seam times a background invariant under the reflection in `ℓ₋ = 0` and the translations
  along `e₋` (`pullbackLinkField_translate_diagTorusBackground`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), `thm:reg-adapted-positivity`, `eq:slab-chessboard-rectangular` (on a torus rectangular
  in the diagonal frame), `thm:diag-amplification`.
* [FILS78] J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection
  positivity. I*, Comm. Math. Phys. 62 (1978), §4.
* H.-O. Georgii, *Gibbs Measures and Phase Transitions*, Lemma (17.9).
-/

@[expose] public section

noncomputable section

open MeasureTheory CubicalCochain CubicalCell Matrix ExteriorAlgebra AffineSignedPerm
open MeasureTheory.GibbsMeasure (slabPlace slabFold torusPosFinset mem_torusPosFinset
  slabPlace_sub_one norm_pow_prod_le_prod_slabFold)

namespace AffineSignedPerm

open LatticeGauge AbelianGauge

/-! ### Cauchy–Schwarz at a chamber mirror for local insertions -/

namespace ChamberMirror

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
  {p : (Fin (n + 1) → ℤ) →+ X} {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {r : ℝ} (C : ChamberMirror p)
  {γ : Fin (n + 1) → Matrix s s ℂ}

/-- **Cauchy–Schwarz at a chamber mirror for local insertions**: for a background
`τ₀ · seam · dλ` invariant under the reflection and trivial on the cut, and even insertions `x, y`
local in cells of the closed upper half and in a set `U` of upper chamber sites, on which (and on
whose reflection) `λ` and the gauge of the seam are signs,
`‖Z(Θ y · x)‖² ≤ ‖Z(Θ x · x)‖ ‖Z(Θ y · y)‖`, `Θ` the Grassmann reflection of the split acting on
the insertions (`ChamberSplit.reflectAut`). -/
theorem norm_chamberFunctional_reflectAut_mul_sq_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin (n + 2) → ℝ}
    {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell X (Fin (n + 1)) 1 → Circle} (hτ₀ : reflectLinkField C.split.refl τ₀ = τ₀)
    (hτ₀cut : ∀ b ∈ C.photon.toLatticeReflection.cut 1, τ₀ b = 1) (hr : 0 < r) (lam : X → Circle)
    {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)} {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))}
    {U : Set (X × SignedPerm (Fin (n + 1)))}
    (hR₁ : R₁ ⊆ C.photon.upper 1 ∪ C.photon.toLatticeReflection.boundary 1)
    (hR₂ : R₂ ⊆ C.photon.upper (1 + 1) ∪ C.photon.toLatticeReflection.boundary (1 + 1))
    (hU : U ⊆ C.split.upper) {ε₁ ε₂ ε₃ ε₄ : Circle} (h₁ : ε₁ * ε₁ = 1)
    (hlU : ∀ x ∈ U, (lam x.1)⁻¹ = ε₁) (h₂ : ε₂ * ε₂ = 1)
    (hlV : ∀ x, chamberReflect C.split.refl x ∈ U → (lam x.1)⁻¹ = ε₂)
    (h₃ : ε₃ * ε₃ = 1) (hgU : ∀ x ∈ U, C.gauge x = ε₃) (h₄ : ε₄ * ε₄ = 1)
    (hgV : ∀ x, chamberReflect C.split.refl x ∈ U → C.gauge x = ε₄)
    {x y : ConfigEven s p r} (hx : IsLocalIns R₁ R₂ U x) (hy : IsLocalIns R₁ R₂ U y) :
    ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ ((C.split.refl.reflectAut C.split.normal_dvd hγ hγγ y * x) c : _))‖ ^ 2 ≤
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ ((C.split.refl.reflectAut C.split.normal_dvd hγ hγγ x * x) c : _))‖ *
      ‖AbelianGauge.chamberFunctional p γ w ρ M (τ₀ * C.seam * gaugeLinkField p lam) r
        (fun c ↦ ((C.split.refl.reflectAut C.split.normal_dvd hγ hγγ y * y) c : _))‖ := by
  obtain ⟨Φ, hΦ, hs, he, hm, K, hb⟩ := C.exists_upperData_of_isLocalIns hR₁ hR₂ hx
  obtain ⟨Φ', hΦ', hs', he', hm', K', hb'⟩ := C.exists_upperData_of_isLocalIns hR₁ hR₂ hy
  have hZ (G G' : ConfigEven s p r)
      {Ψ Ψ' : (AbelianGauge.ClosedUpper C.photon 1 → AddCircle r) ×
        (AbelianGauge.ClosedUpper C.photon (1 + 1) → ℝ) →
          ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)}
      (hG : ∀ c, (G c : ExteriorAlgebra ℂ _) = Ψ (AbelianGauge.upperData C.photon c))
      (hG' : ∀ c, (G' c : ExteriorAlgebra ℂ _) = Ψ' (AbelianGauge.upperData C.photon c)) :
      (fun c ↦ ((C.split.refl.reflectAut C.split.normal_dvd hγ hγγ G' * G) c :
        ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ))) =
        fun c ↦ C.split.refl.grassmannReflect C.split.normal γ (Ψ' (AbelianGauge.upperData C.photon
          (AbelianGauge.reflect C.split.refl r 1 c))) * Ψ (AbelianGauge.upperData C.photon c) := by
    funext c
    change C.split.refl.grassmannReflect C.split.normal γ
      (G' (AbelianGauge.reflect C.split.refl r 1 c) :
      ExteriorAlgebra ℂ _) * (G c : ExteriorAlgebra ℂ _) = _
    rw [hG, hG']
  rw [hZ x y hΦ hΦ', hZ x x hΦ hΦ, hZ y y hΦ' hΦ']
  exact C.norm_chamberFunctional_split_reflect_mul_sq_le γ w ρ M hγγ hγ hρ hw hτ₀ hτ₀cut hr lam
    (fun _ ha ↦ hU ha) h₁ hlU h₂ hlV h₃ hgU h₄ hgV hs' hs he' he hm' hm hb' hb

end ChamberMirror

/-! ### The translation and the reflection of the diagonal slabs -/

section Chessboard

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
  {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) {m : ℕ} [NeZero m]
  (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
  {s : Type*} [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] {r : ℝ}
  {γ : Fin (n + 1) → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)

open Classical in
/-- **The reflection of the insertions in the diagonal mirror `ℓ = 0`.** -/
abbrev diagReflectAut : @MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.reflectAut
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd (r := r) hγ hγγ

open Classical in
/-- **The translation of the insertions down by one diagonal slab.** -/
abbrev diagShiftAut (g : ℕ) : @MulAut (ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (@MulOne.toMul _ (@MulOneClass.toMulOne _ (@Monoid.toMulOneClass _
      (@CommMonoid.toMonoid _ inferInstance)))) :=
  (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r)
    (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)))⁻¹

omit [NeZero m] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
theorem diagShiftAut_inv_pow (g k : ℕ) :
    (diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g)⁻¹ ^ k =
      shiftAut (k • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)) := by
  rw [diagShiftAut, inv_inv, shiftAut_pow]

open Classical in
/-- **The reflection of a slab-local insertion of the slab `0` is local in the slab `2N - 1`.** -/
theorem SlabLocal.diagReflectAut {h N : ℕ} (hm : m = N * h) (hN : 0 < N)
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : SlabLocal hdvd s r h 0 G) :
    SlabLocal hdvd s r h (2 * N - 1) (diagReflectAut hτσ hmem hdvd hγ hγγ G) := by
  have h := IsLocalIns.reflectAut (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd
    hγ hγγ hG
  have e : 2 * N - 1 = 2 * N - 1 - 0 := rfl
  rw [e]
  exact h.mono (fun c hc ↦ mem_diagSlabCells_of_reflect hdvd hτσ hmem hm (by omega) hc)
    (fun c hc ↦ mem_diagSlabCells_of_reflect hdvd hτσ hmem hm (by omega) hc)
    (fun x hx ↦ mem_diagSlabSites_of_reflect hdvd hτσ hmem hm (by omega) hx)

omit [NeZero m] [DecidableEq s] in
open Classical in
theorem SlabLocal.of_add {h N : ℕ} (hm : m = N * h) {j : ℕ}
    {G : ConfigEven s (QuotientAddGroup.mk' Γ) r} (hG : SlabLocal hdvd s r h (j + 2 * N) G) :
    SlabLocal hdvd s r h j G :=
  IsLocalIns.mono (fun _ hc ↦ mem_diagSlabCells_of_add hdvd hm hc)
    (fun _ hc ↦ mem_diagSlabCells_of_add hdvd hm hc)
    (fun _ hx ↦ mem_diagSlabSites_of_add hdvd hm hx) hG

open Classical in
/-- **The placed letters are local in their slab**: the content `Y j` of the slab `0` placed in the
slab `z`, or its reflected copy placed there. -/
theorem slabLocal_slabPlace {g N : ℕ} (hm : m = N * (2 * g)) (hN : 0 < N)
    [NeZero N] {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, SlabLocal hdvd s r (2 * g) 0 (Y j)) (z : ZMod (2 * N)) (a : ZMod (2 * N) × Bool) :
    SlabLocal hdvd s r (2 * g) z.val (slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
      (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
        (diagReflectAut hτσ hmem hdvd hγ hγγ) Y z a) := by
  obtain ⟨j, b⟩ := a
  cases b
  · simp only [slabPlace, Bool.false_eq_true, ite_false,
      diagShiftAut_inv_pow]
    have h := (hY j).shiftAut hdvd hτσ z.val
    rw [zero_add] at h
    exact h
  · simp only [slabPlace, ite_true, diagShiftAut_inv_pow]
    have h := ((hY j).diagReflectAut hτσ hmem hdvd hγ hγγ hm hN).shiftAut hdvd hτσ (z.val + 1)
    rw [show 2 * N - 1 + (z.val + 1) = z.val + 2 * N by omega] at h
    exact h.of_add hdvd hm

/-! ### The translation invariance of slab-local products -/

omit [NeZero m] in
include hτσ in
open Classical in
/-- **The translation by one diagonal slab leaves the functional of slab-local products
invariant**: the translated diagonal seam is the seam times a level gauge which is a sign on each
open slab, and a sign acts trivially on the even insertions of a slab. -/
theorem chamberFunctional_shiftAut_prod {g N : ℕ} (hm : m = N * (2 * g)) (hg : g < m)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (hr : 0 < r) {ι : Type*} (t : Finset ι)
    (y : ι → ConfigEven s (QuotientAddGroup.mk' Γ) r)
    (hy : ∀ i ∈ t, ∃ j, j + 1 ≤ 2 * N ∧ SlabLocal hdvd s r (2 * g) j (y i)) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ (shiftAut (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))
          (∏ i ∈ t, y i) c : _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((∏ i ∈ t, y i) c : _)) := by
  rw [chamberFunctional_shiftAut γ w ρ M _ hr, pullbackLinkField_mul, hτ₀T,
    show QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g) =
      ((((g : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) : Fin (n + 1) → ℤ) :
        (Fin (n + 1) → ℤ) ⧸ Γ) from rfl,
    pullbackLinkField_translate_diagCoordSeam hdvd hτσ hg, ← mul_assoc,
    chamberFunctional_mul_gaugeLinkField]
  congr 1
  funext c
  rw [Finset.prod_apply]
  refine Finset.prod_induction (fun i ↦ y i c) (fun x ↦ ExteriorAlgebra.map
    (gaugeSubst (s := s) fun z ↦ (diagLevelGauge hdvd (fun l : ZMod (2 * m) ↦
      if 2 * m ≤ l.val + 2 * g then (-1 : Circle) else 1) z.1)⁻¹)
      (x : ExteriorAlgebra ℂ ((((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s) ×ₗ
        Fin 2) → ℂ)) = x) (fun a b ha hb ↦ ?_) ?_ (fun i hi ↦ ?_)
  · change ExteriorAlgebra.map _ (a.1 * b.1) = a.1 * b.1
    rw [map_mul, ha, hb]
  · exact map_one _
  obtain ⟨j, hj, Φ, hΦ, -, hs, he, -⟩ := hy i hi
  rw [hΦ]
  refine map_gaugeSubst_eq_self_of_mem_even (ε := (if j + 1 = 2 * N then -1 else 1)⁻¹)
    (by split_ifs <;> simp) (fun a ha ↦ ?_) (hs _) (he _)
  rw [levelGauge_shift_eq hdvd hm hj ha]

/-! ### Cauchy–Schwarz at the diagonal mirror on the upper slabs -/

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] in
open Classical in
/-- **The gauge of the mirror `ℓ = 0` is `1` on the open slabs**: they avoid the level `m`. -/
theorem gauge_diagonalOf_of_mem_diagSlabSites {h N : ℕ} (hm : m = N * h) {j : ℕ}
    (hj : j + 1 ≤ 2 * N) {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSites hdvd h j) :
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).gauge x = 1 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [MirrorHeight.gauge]
  refine ite_eq_right fun hx' ↦ ?_
  have h1 : (diagCoord τ σ 0 hdvd x.1).val = m := hx'.1
  rw [hx, val_slabLevel hm hj (by omega)] at h1
  by_cases hjN : j + 1 ≤ N
  · exact (slab_lt_of_lt hm hjN (by omega)).ne h1
  · exact (slab_gt_of_ge hm (by omega) hi1).ne' h1

open Classical in
/-- **Cauchy–Schwarz at the diagonal mirror `ℓ = 0` on the open upper slabs**: for even
insertions `x, y` local in the open slabs `0, …, N - 1` and a background `τ₀` invariant under the
reflection, the functional with background `τ₀ · diagCoordSeam` satisfies
`‖Z(Θ y · x)‖² ≤ ‖Z(Θ x · x)‖ ‖Z(Θ y · y)‖`. The diagonal seam is the seam of the mirror times a
level gauge which is `-1` on the upper slabs and `1` on their reflections, and the gauge of the
mirror is `1` on all open slabs, so the adapted reflection is the geometric one there
([LP1] `thm:reg-adapted-positivity`, [M] Theorem 4.10). -/
theorem norm_chamberFunctional_diagReflectAut_mul_sq_le {h N : ℕ} (hm : m = N * h)
    {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) {x y : ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hx : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSites hdvd h j} x)
    (hy : IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd h j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd h j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSites hdvd h j} y) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAut hτσ hmem hdvd hγ hγγ y * x) c : _))‖ ^ 2 ≤
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAut hτσ hmem hdvd hγ hγγ x * x) c : _))‖ *
      ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((diagReflectAut hτσ hmem hdvd hγ hγγ y * y) c : _))‖ := by
  have hseam : τ₀ * diagCoordSeam τ σ hdvd =
      τ₀ * (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberMirror.seam *
        gaugeLinkField (QuotientAddGroup.mk' Γ) (diagLevelGauge hdvd fun z : ZMod (2 * m) ↦
          if z.val ≤ ((m + 0 : ℤ) : ZMod (2 * m)).val then (-1 : Circle) else 1) := by
    rw [MirrorHeight.diagCoordSeam_eq_seam_mul_diagLevelGauge hτσ m hmem hdvd 0, ← mul_assoc]
    rfl
  rw [hseam]
  refine (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberMirror
    |>.norm_chamberFunctional_reflectAut_mul_sq_le hγ hγγ hw hρ M hτ₀
      (fun b hb ↦ (MirrorHeight.not_mem_cut_diagonalOf hτσ m hmem hdvd 0 b hb).elim) hr _
      (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun u hu ↦ ?_) (ε₁ := (-1)⁻¹) (by simp) (fun u hu ↦ ?_)
      (ε₂ := 1⁻¹) (by simp) (fun u hu ↦ ?_) (mul_one 1) (fun u hu ↦ ?_) (mul_one 1)
      (fun u hu ↦ ?_) hx hy
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCells hdvd hτσ hmem hm hj hc
  · obtain ⟨j, hj, hc⟩ := hc
    exact mem_upper_of_mem_diagSlabCells hdvd hτσ hmem hm hj hc
  · obtain ⟨j, hj, hu⟩ := hu
    exact mem_upper_of_mem_diagSlabSites hdvd hτσ hmem hm hj hu
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_lt hdvd hm hj hu]
  · obtain ⟨j, hj, hu⟩ := hu
    rw [levelGauge_seam_of_ge hdvd hm (j := 2 * N - 1 - j) (by omega) (by omega)
      (mem_diagSlabSites_of_reflect hdvd hτσ hmem hm (by omega) hu)]
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSites hτσ hmem hdvd hm (by omega) hu
  · obtain ⟨j, hj, hu⟩ := hu
    exact gauge_diagonalOf_of_mem_diagSlabSites hτσ hmem hdvd hm (j := 2 * N - 1 - j)
      (by omega) (mem_diagSlabSites_of_reflect hdvd hτσ hmem hm (by omega) hu)

omit [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- The reflection in the diagonal mirror reverses the diagonal step. -/
theorem signedPerm_diagonalOf_smul_diagStep (g : ℕ) :
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.signedPerm •
      diagStep (τ := τ) (σ := σ) g = -diagStep (τ := τ) (σ := σ) g := by
  have hself (v : Fin (n + 1) → ℤ) (hv : v ⬝ᵥ v ∣ 2) : SignedPerm.reflection v hv • v = -v := by
    rw [SignedPerm.reflection_smul (R := ℤ)]
    simp only [Int.cast_id, Int.ediv_mul_cancel hv]
    rw [two_smul]
    abel
  have hn : (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal =
      Pi.single τ 1 - Pi.single σ 1 := by
    change Pi.single τ 1 + Pi.single σ (-1) = _
    rw [Pi.single_neg, ← sub_eq_add_neg]
  rw [diagStep, smul_comm, (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.signedPerm_eq,
    ← hn, hself, smul_neg]

omit [NeZero m] [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
include hmem in
open Classical in
/-- The translation by one slab has order `2N`: `2N g (e_τ - e_σ) = m (e_τ - e_σ) ∈ Γ`. -/
theorem diagShiftAut_pow {g N : ℕ} (hm : m = N * (2 * g)) :
    diagShiftAut (s := s) (r := r) (Γ := Γ) (τ := τ) (σ := σ) g ^ (2 * N) = 1 := by
  have ha : (2 * N) • QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g) = 0 := by
    rw [← map_nsmul, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    convert hmem using 1
    rw [diagStep, ← natCast_zsmul, smul_smul, hm]
    push_cast
    ring_nf
  rw [diagShiftAut, inv_pow, shiftAut_pow, ha, shiftAut_zero, inv_one]

omit [LinearOrder ((((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))) × s)] in
open Classical in
/-- **The reflection inverts the translation by one slab**: `Θ T Θ = T⁻¹`. -/
theorem diagReflectAut_mul_diagShiftAut_mul_diagReflectAut (g : ℕ) :
    diagReflectAut hτσ hmem hdvd hγ hγγ * diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g *
      diagReflectAut hτσ hmem hdvd hγ hγγ =
        (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ := by
  have h0 : QuotientAddGroup.mk' Γ (-diagStep (τ := τ) (σ := σ) g) +
      QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g) = 0 := by
    rw [← map_add, neg_add_cancel, map_zero]
  have h1 : shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r)
      (QuotientAddGroup.mk' Γ (-diagStep (τ := τ) (σ := σ) g)) *
      shiftAut (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)) = 1 := by
    rw [shiftAut_mul, h0, shiftAut_zero]
  have h4 : (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.signedPerm •
      (-diagStep (τ := τ) (σ := σ) g) = diagStep (τ := τ) (σ := σ) g := by
    rw [smul_neg, signedPerm_diagonalOf_smul_diagStep hτσ hmem hdvd, neg_neg]
  have h3 := LatticeReflection.reflectAut_mul_shiftAut_mul_reflectAut
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl (r := r) (s := s)
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd hγ hγγ
    (-diagStep (τ := τ) (σ := σ) g)
  -- term mode: rewriting inside the automorphisms of the insertions is slow
  exact (congrArg (fun x ↦
    (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.reflectAut
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd
    (r := r) hγ hγγ * x * (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.reflectAut
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd
      (r := r) hγ hγγ) (eq_inv_of_mul_eq_one_left h1).symm).trans
        ((h3.trans (congrArg (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ) (r := r))
          (congrArg (QuotientAddGroup.mk' Γ) h4))).trans (inv_inv _).symm)

open Classical in
/-- **The placed letters of the upper half are local in the upper open slabs.** -/
theorem isLocalIns_prod_slabPlace {g N : ℕ} [NeZero N] (hm : m = N * (2 * g))
    {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, SlabLocal hdvd s r (2 * g) 0 (Y j)) (b : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    IsLocalIns {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd (2 * g) j}
      {c | ∃ j, j + 1 ≤ N ∧ c ∈ diagSlabCells hdvd (2 * g) j}
      {u | ∃ j, j + 1 ≤ N ∧ u ∈ diagSlabSites hdvd (2 * g) j}
      (∏ z ∈ torusPosFinset N, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
          (diagReflectAut hτσ hmem hdvd hγ hγγ) Y z (b z)) := by
  refine (isLocalIns_prod (torusPosFinset N)
    (R₁ := fun z ↦ diagSlabCells hdvd (2 * g) z.val)
    (R₂ := fun z ↦ diagSlabCells hdvd (2 * g) z.val)
    (U := fun z ↦ diagSlabSites hdvd (2 * g) z.val)
    fun z _ ↦ slabLocal_slabPlace hτσ hmem hdvd hγ hγγ hm (NeZero.pos N) hY z (b z)).mono
      ?_ ?_ ?_ <;>
  · intro c hc
    simp only [Set.mem_iUnion] at hc
    obtain ⟨z, hz, hc⟩ := hc
    exact ⟨z.val, Nat.succ_le_of_lt (mem_torusPosFinset.1 hz), hc⟩

open Classical in
/-- **The functional of a product of placed letters is invariant under the translation by one
slab.** -/
theorem chamberFunctional_diagShiftAut_prod_slabPlace {g N : ℕ} [NeZero N]
    (hm : m = N * (2 * g)) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (hr : 0 < r) {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, SlabLocal hdvd s r (2 * g) 0 (Y j)) (α : ZMod (2 * N) → ZMod (2 * N) × Bool) :
    chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g
          (∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
            (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
              (diagReflectAut hτσ hmem hdvd hγ hγγ) Y z (α z)) c : _)) =
      chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
          (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
            (diagReflectAut hτσ hmem hdvd hγ hγγ) Y z (α z))
            c : _)) := by
  have hN : 0 < N := NeZero.pos N
  have hg : g < m := by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · exact absurd (by rw [hm, h0, mul_zero, mul_zero]) (NeZero.ne m)
    · rw [hm]
      calc g < 2 * g := by omega
        _ ≤ N * (2 * g) := Nat.le_mul_of_pos_left _ hN
  let Zf : ConfigEven s (QuotientAddGroup.mk' Γ) r → ℂ := fun G ↦ chamberFunctional
    (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r (fun c ↦ (G c : _))
  have hTX : (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
      (∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
          (diagReflectAut hτσ hmem hdvd hγ hγγ) Y z (α z)) =
      ∏ z, slabPlace (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r)
        (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
          (diagReflectAut hτσ hmem hdvd hγ hγγ) Y (z - 1) (α z) :=
    (map_prod _ _ _).trans (Finset.prod_congr rfl fun z _ ↦
      (slabPlace_sub_one (diagShiftAut_pow hmem hm) Y z (α z)).symm)
  -- term mode: rewriting inside the functional of the insertions is slow
  exact (congrArg Zf hTX).trans ((chamberFunctional_shiftAut_prod hτσ hdvd hm hg hτ₀T w ρ M hr
    Finset.univ _ fun z _ ↦ ⟨(z - 1).val, Nat.succ_le_of_lt (z - 1).val_lt,
      slabLocal_slabPlace hτσ hmem hdvd hγ hγγ hm hN hY (z - 1) (α z)⟩).symm.trans
        ((congrArg (fun G ↦ Zf (shiftAut (QuotientAddGroup.mk' Γ
          (diagStep (τ := τ) (σ := σ) g)) G)) hTX.symm).trans
            (congrArg Zf (MulAut.apply_inv_self _ (shiftAut (s := s) (p := QuotientAddGroup.mk' Γ)
              (r := r) (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) _))))

open Classical in
/-- **The chessboard estimate in a diagonal direction** ([LP1] `eq:slab-chessboard-rectangular` on
a torus rectangular in the diagonal frame, [FILS78, §4]): on a lattice split along `e_τ - e_σ` with
half period `m = N · 2g`, for a background `τ₀` invariant under the reflection in `ℓ = 0` and the
translation by `g (e_τ - e_σ)`, and even insertions `Y_z` local in the open slab `0`,

  `‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖`,

`T^{-z}` the translation by `z g (e_τ - e_σ)` (`diagShiftAut_inv_pow`), for the functional `Z` with
background `τ₀ · diagCoordSeam`. No transfer operator enters: the estimate is Georgii's
Lemma (17.9) from the Cauchy–Schwarz inequality at the mirror `ℓ = 0`
(`norm_chamberFunctional_diagReflectAut_mul_sq_le`) and the invariance of the functional under
the translation of slab-local products (`chamberFunctional_shiftAut_prod`). -/
theorem norm_chamberFunctional_prod_pow_le_prod_slabFold {g N : ℕ} [NeZero N]
    (hm : m = N * (2 * g)) {w : Fin (n + 2) → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1)
    (M : ℝ) {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).photon.toLatticeReflection τ₀ = τ₀)
    (hτ₀T : pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g))) τ₀ =
        τ₀)
    (hr : 0 < r) {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' Γ) r}
    (hY : ∀ j, SlabLocal hdvd s r (2 * g) 0 (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
        (fun c ↦ ((∏ z : ZMod (2 * N),
          ((diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)⁻¹ ^ z.val) (Y z)) c : _))‖ ^
          (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M
        (τ₀ * diagCoordSeam τ σ hdvd) r (fun c ↦ (slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' Γ) r) N
          (diagShiftAut (s := s) (r := r) (τ := τ) (σ := σ) g)
          (diagReflectAut hτσ hmem hdvd hγ hγγ) (Y z) c : _))‖ :=
  norm_pow_prod_le_prod_slabFold (diagShiftAut_pow hmem hm)
    ((MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.refl.reflectAut_mul_self
      (MirrorHeight.diagonalOf hτσ m hmem hdvd 0).toChamberSplit.normal_dvd hγ hγγ)
    (diagReflectAut_mul_diagShiftAut_mul_diagReflectAut hτσ hmem hdvd hγ hγγ g)
    (fun G ↦ chamberFunctional (QuotientAddGroup.mk' Γ) γ w ρ M (τ₀ * diagCoordSeam τ σ hdvd) r
      (fun c ↦ (G c : _))) Y
    (chamberFunctional_diagShiftAut_prod_slabPlace hτσ hmem hdvd hγ hγγ hm M hτ₀T hr hY)
    (fun α β ↦ norm_chamberFunctional_diagReflectAut_mul_sq_le hτσ hmem hdvd hγ hγγ hm hw hρ M
      hτ₀ hr (isLocalIns_prod_slabPlace hτσ hmem hdvd hγ hγγ hm hY α)
      (isLocalIns_prod_slabPlace hτσ hmem hdvd hγ hγγ hm hY β))

end Chessboard

end AffineSignedPerm

/-! ### The direction `ℓ₋` of the rectangular diagonal torus `D(a, b, c)` -/

namespace AbelianGauge

open AffineSignedPerm AffineSignedPerm.MirrorHeight LatticeGauge

section DiagonalTorus

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)}

/-- The translation by `g (e_τ - e_σ)` preserves the antidiagonal seam. -/
theorem pullbackLinkField_translate_antidiagCoordSeam (hτσ : τ ≠ σ) {m' : ℕ}
    (hadd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)))
        (antidiagCoordSeam τ σ hadd) = antidiagCoordSeam τ σ hadd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, antidiagCoordSeam_linkEquiv,
    antidiagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply, antidiagCoord_add_mk]
  simp [diagStep, hτσ, hτσ.symm]

/-- The translation by `g (e_τ - e_σ)` preserves the seam of a transverse coordinate. -/
theorem pullbackLinkField_translate_axisCoordSeam {μ : Fin (n + 1)} (hμτ : μ ≠ τ) (hμσ : μ ≠ σ)
    {c : ℕ} (hΓ : ∀ γ ∈ Γ, (c : ℤ) ∣ γ μ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ (diagStep (τ := τ) (σ := σ) g)))
        (axisCoordSeam μ hΓ) = axisCoordSeam μ hΓ := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv]
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [QuotientAddGroup.mk'_apply, ← QuotientAddGroup.mk_add, axisCoord_mk, axisCoord_mk]
    simp [diagStep, hμτ, hμσ]

variable (a b c : ℕ)

/-- The seam background of `D(a, b, c)` is the background with `ea` lowered by one times the
diagonal seam. -/
theorem diagTorusBackground_eq_mul_diagCoordSeam (ea eb ec : ℤ) :
    diagTorusBackground a b c ea eb ec = diagTorusBackground a b c (ea - 1) eb ec *
      diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c) := by
  simp only [diagTorusBackground]
  rw [mul_right_comm _ _ (diagCoordSeam _ _ _), mul_right_comm _ _ (diagCoordSeam _ _ _),
    ← _root_.zpow_add_one, sub_add_cancel]

/-- The seam background of `D(a, b, c)` with `ea = 0` is invariant under the translations by
`g e₋`. -/
theorem pullbackLinkField_translate_diagTorusBackground (eb ec : ℤ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c)
          (diagStep (τ := 0) (σ := 1) g))) (diagTorusBackground a b c 0 eb ec) =
      diagTorusBackground a b c 0 eb ec := by
  have hz {u : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle} {e : ℤ}
      (hu : pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c)
          (diagStep (τ := 0) (σ := 1) g))) u = u) :
      pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c)
          (diagStep (τ := 0) (σ := 1) g))) (u ^ e) = u ^ e := by
    funext l
    have h := congrFun hu l
    rw [pullbackLinkField] at h ⊢
    rw [Pi.pow_apply, Pi.pow_apply, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul, h]
  simp only [diagTorusBackground, zpow_zero, one_mul]
  rw [pullbackLinkField_mul,
    hz (pullbackLinkField_translate_antidiagCoordSeam (by decide) _ g),
    hz (pullbackLinkField_translate_axisCoordSeam (by decide) (by decide) _ g)]

open Classical in
/-- **The chessboard estimate in the direction `ℓ₋` of `D(a, b, c)`** with the antiperiodic
background (the boundary character `-1` on the three periods `a e₋`, `b e₊`, `c e₃`), for
`a = N · 2g` and even insertions `Y_z` local in the open slab `0 < x₀ - x₁ < 2g`:
`‖Z(∏_z T^{-z} Y_z)‖^{2N} ≤ ∏_z ‖Z(Fold Y_z)‖`. -/
theorem norm_chamberFunctional_diagTorus_prod_pow_le_prod_slabFold [NeZero a] {g N : ℕ}
    [NeZero N] (ha : a = N * (2 * g)) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)]
    {s : Type*} [Fintype s] [DecidableEq s]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b c) × SignedPerm (Fin 3)) × s)] {r : ℝ}
    {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Y : ZMod (2 * N) → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r}
    (hY : ∀ j, SlabLocal (dvd_sub_of_mem_diagTorus a b c) s r (2 * g) 0 (Y j)) :
    ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r
        (fun q ↦ ((∏ z : ZMod (2 * N), ((diagShiftAut (s := s) (r := r) (τ := 0) (σ := 1)
          g)⁻¹ ^ z.val) (Y z)) q : _))‖ ^ (2 * N) ≤
      ∏ z : ZMod (2 * N), ‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b c)) γ w ρ M
        (diagTorusBackground a b c 1 1 1) r (fun q ↦ (slabFold
          (𝒜 := ConfigEven s (QuotientAddGroup.mk' (diagTorus a b c)) r) N
          (diagShiftAut (s := s) (r := r) (τ := 0) (σ := 1) g)
          (diagReflectAut (by decide) (smul_diagonal_mem_diagTorus a b c)
            (dvd_sub_of_mem_diagTorus a b c) hγ hγγ) (Y z) q : _))‖ := by
  rw [diagTorusBackground_eq_mul_diagCoordSeam, sub_self]
  exact norm_chamberFunctional_prod_pow_le_prod_slabFold (by decide)
    (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) hγ hγγ ha hw hρ M
    (reflectLinkField_diagTorusBackground a b c 0 0 1 1 ⟨0, (add_zero 0).symm⟩)
    (pullbackLinkField_translate_diagTorusBackground a b c 1 1 g) hr hY

end DiagonalTorus

end AbelianGauge
