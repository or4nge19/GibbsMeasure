/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DiagonalTorusSourceClass

/-!
# The chessboard of `D'(n/2, n, n)` through the fold along `ℓ₊`

The fold along `ℓ₊` (DiagonalPlusDictionary) bounds `Z_{D'}` by the partition functions
`Z_D[T_w Y_n]` of the arrays `Y_n` of copies of the layers, on the background `τ_D` of `D`
translated by `w = (b - 1)(e₀ + e₁)`; the chessboard of `D` (DiagonalTorusSourceClass) bounds
`Z_{τ_{-v}^* τ_D}[∏_κ G_κ]` for integrands of the source's class in the cells of doubled offsets
`(0, 0, -1) + 2ℓ(v)`. This file joins them: [QED3] `eq:slab-chessboard-diagonal` at
`𝕋 = D'(n/2, n, n)` (QED3.tex 31a47c5 L2068–2072, proof L2081–2084, L2140–2143).

* **The common offset `O = (-2, 2, -1)`, `v = e₁`.** A translation lowering a level by one moves
  its seam one level up (`pullbackLinkField_translate_diagCoordSeam_of_step`,
  `pullbackLinkField_translate_antidiagCoordSeam_of_step`); `w + e₁` lowers `ℓ₋` and `ℓ₊` by one,
  so `τ_{w + e₁}^* τ_D = τ_D · dg`, `g` the sign of the levels `ℓ₋ ≡ 0`, `ℓ₊ ≡ 0`
  (`pullbackLinkField_translate_diagTorusBackground_of_step`), walls of the open cells
  (`diagCoord_ne_zero_of_mem_diagSlabSites`, `antidiagCoord_ne_zero_of_mem_antidiagSlabSites`,
  `wallGauge_eq_one_of_mem_diagTorusCellSites`). A sign gauge fixes the integrands with local
  truncations (`AffineSignedPerm.gaugeAut_eq_self_of_isLocalIns_smul`), so
  `Z_{τ_D}[T_w ∏ G_κ] = Z_{τ_{-e₁}^* τ_D}[∏ G_κ]`
  (`chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate`).
* **The entries of the arrays.** `T_{-e₁} M_{n,l} = C_l T₊ⁿ T_{-e₁}`
  (`shiftAut_neg_single_one_mul_plusCopy`, `M_{n,l} = S C_l S⁻¹ T₊ⁿ` of `plusCopy_eq_slabCopy`);
  the entries are local with the growth of the source's class in their cells
  (`diagTorusCellLocal_shiftAut_plusCopy`, `isGrowthIns_diagTorus_shiftAut_plusCopy`,
  `isScalarPullback_plusCopy`), the array is the product of its entries over the cells of `D`
  (`prod_plusCopy_prod_insertNth`, `Fin.prod_prod_insertNth_eq_prod_update`).
* **The folds of the entries are the folds of the integrands**: copies of one direction
  (`cellMove_update_one_diagTorusFrame`, `chamberFunctional_prod_cellMove_update_one_slabCopy`)
  and the parity of the translations by slabs of `ℓ₊`, iterated and passed to the growth class
  (`chamberFunctional_diagTorus_prod_cellMove_shift_inv_pow`,
  `chamberFunctional_diagTorus_prod_cellMove_pow_of_growth`,
  `chamberFunctional_translate_prod_cellMove_plusCopy`); the seminorms of the growth class are
  nonnegative reals
  (`chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_growth`).
* **The chessboard of each array** (`norm_chamberFunctional_diagTorus_plusArray_le_of_growth` on
  the growth class, `norm_chamberFunctional_diagTorus_plusArray_le` at the source's class) and **the
  chessboard of `D'`** (`norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy`, the exponents
  by `Fin.prod_prod_update_eq_prod_pow`), at the source torus
  (`norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy`, `D'(n/2, n, n)`, `n ∈ 2hℤ`,
  `h = 2j ≥ 4`). NOT the source statement in the cells (one offset `o = (-1, 1, -1/2)`, even
  `h ≥ 4`; every even `h ≥ 2`, `h = 2` included, is
  `norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy_of_pos`, DiagonalPlusLayerPairs). The
  cubic companion is in
`DiagonalMinusChessboard`; Divergences LP1-GRASSMANN-SLAB (ii).

## References

* [QED3] QED3.tex 31a47c5, §4.3, `eq:slab-admissible-product` (L1552–1565), `eq:slab-cells`
  (L2018–2023), `eq:slab-chessboard-norm` (L2036–2044), `thm:slab-chessboard` (L2045–2072), its
  proof (L2081–2084, L2140–2143).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm
  RandomField

/-! ### The seams under a one-level translation -/

namespace LatticeGauge

section OneLevel

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} {m : ℕ} [NeZero m]

/-- **A translation lowering the diagonal level by one moves the diagonal seam up one level**: if
`u_τ - u_σ ≡ -1 (mod 2m)`, the translate of the seam of the step `-1 → 0` of `x_τ - x_σ` is the
seam times the link field of the gauge `-1` on the level `0`. -/
theorem pullbackLinkField_translate_diagCoordSeam_of_step (hτσ : τ ≠ σ)
    (hd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {u : Fin (n + 1) → ℤ}
    (hu : ((u τ - u σ : ℤ) : ZMod (2 * m)) = -1) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (diagCoordSeam τ σ hd) =
      diagCoordSeam τ σ hd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (diagLevelGauge hd fun z ↦ if z = 0 then -1 else 1) := by
  have : Fact (1 < 2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have h10 : (1 : ZMod (2 * m)) ≠ 0 := one_ne_zero
  have hn0 : (-1 : ZMod (2 * m)) ≠ 0 := neg_ne_zero.2 h10
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply,
    gaugeLinkField_diagLevelGauge_linkEquiv hd hτσ, diagCoordSeam_linkEquiv,
    diagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply, diagCoord_add_mk, hu]
  set z := diagCoord τ σ 0 hd x
  rcases eq_or_ne ν τ with rfl | hντ
  · simp only [true_and, hτσ, false_and, or_false, ite_true]
    by_cases h0 : z = 0
    · simp [h0, h10]
    by_cases h1 : z = -1
    · simp [h1, hn0]
    · have h2 : z + -1 ≠ -1 := fun h ↦ h0 (by simpa using h)
      have h3 : z + 1 ≠ 0 := fun h ↦ h1 (eq_neg_of_add_eq_zero_left h)
      simp [h0, h1, h2, h3]
  rcases eq_or_ne ν σ with rfl | hνσ
  · simp only [true_and, hντ, false_and, false_or, ite_true, ite_false]
    by_cases h0 : z = 0
    · simp [h0, hn0]
    by_cases h1 : z = 1
    · simp [h1, h10]
    · simp [h0, h1, ← sub_eq_add_neg, sub_eq_zero]
  · simp only [hντ, hνσ, false_and, or_self, ite_false, add_zero, inv_mul_cancel, mul_one]

/-- **A translation lowering the antidiagonal level by one moves the antidiagonal seam up one
level**: if `u_τ + u_σ ≡ -1 (mod 2m)`, the translate of the seam of the step `-1 → 0` of
`x_τ + x_σ` is the seam times the link field of the gauge `-1` on the level `0`. -/
theorem pullbackLinkField_translate_antidiagCoordSeam_of_step (hτσ : τ ≠ σ)
    (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) {u : Fin (n + 1) → ℤ}
    (hu : ((u τ + u σ : ℤ) : ZMod (2 * m)) = -1) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (antidiagCoordSeam τ σ hadd) =
      antidiagCoordSeam τ σ hadd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (fun x ↦ if antidiagCoord τ σ 0 hadd x = 0 then -1 else 1) := by
  have : Fact (1 < 2 * m) := ⟨by have := NeZero.pos m; omega⟩
  have h10 : (1 : ZMod (2 * m)) ≠ 0 := one_ne_zero
  have hn0 : (-1 : ZMod (2 * m)) ≠ 0 := neg_ne_zero.2 h10
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply, gaugeLinkField_linkEquiv,
    antidiagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, antidiagCoord_add_mk, antidiagCoord_add_mk, hu]
  set z := antidiagCoord τ σ 0 hadd x
  by_cases hν : ν = τ ∨ ν = σ
  · have hs : (((Pi.single ν 1 : Fin (n + 1) → ℤ) τ + (Pi.single ν 1 : Fin (n + 1) → ℤ) σ :
        ℤ) : ZMod (2 * m)) = 1 := by
      rcases hν with rfl | rfl
      · simp [hτσ.symm]
      · simp [hτσ]
    rw [hs]
    simp only [hν, true_and]
    by_cases h0 : z = 0
    · simp [h0, h10]
    by_cases h1 : z = -1
    · simp [h1, hn0]
    · have h2 : z + -1 ≠ -1 := fun h ↦ h0 (by simpa using h)
      have h3 : z + 1 ≠ 0 := fun h ↦ h1 (eq_neg_of_add_eq_zero_left h)
      simp [h0, h1, h2, h3]
  · have hs : (((Pi.single ν 1 : Fin (n + 1) → ℤ) τ + (Pi.single ν 1 : Fin (n + 1) → ℤ) σ :
        ℤ) : ZMod (2 * m)) = 0 := by
      obtain ⟨h1, h2⟩ := not_or.1 hν
      simp [Ne.symm h1, Ne.symm h2]
    rw [hs]
    simp only [hν, false_and, ite_false, add_zero, inv_mul_cancel, mul_one]

omit [NeZero m] in
/-- A translation transverse to `e_μ` keeps the seam of `x_μ`. -/
theorem pullbackLinkField_translate_axisCoordSeam_of_eq_zero {μ : Fin (n + 1)} {c : ℕ}
    (hΓ : ∀ γ ∈ Γ, (c : ℤ) ∣ γ μ) {u : Fin (n + 1) → ℤ} (hu : u μ = 0) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ u)) (axisCoordSeam μ hΓ) =
      axisCoordSeam μ hΓ := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, QuotientAddGroup.mk'_apply,
    axisCoordSeam_linkEquiv_add hΓ x hu]

omit [NeZero m] in
/-- **The level `0` is a wall of the open diagonal slabs**: if `h ∣ 2m`, no chamber site of an
open diagonal slab of width `h` is at the level `0`. -/
theorem diagCoord_ne_zero_of_mem_diagSlabSites (hd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    {h : ℕ} (hh : h ∣ 2 * m) {j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ diagSlabSites hd h j) : diagCoord τ σ 0 hd x.1 ≠ 0 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [hx, Ne, ZMod.natCast_eq_zero_iff]
  intro h0
  have hi : h ∣ i := (Nat.dvd_add_right (dvd_mul_left h j)).1 (hh.trans h0)
  have := Nat.le_of_dvd (by omega) hi
  omega

omit [NeZero m] in
/-- **The level `0` is a wall of the open antidiagonal slabs**: if `h ∣ 2m`, no chamber site of
an open antidiagonal slab of width `h` is at the level `0`. -/
theorem antidiagCoord_ne_zero_of_mem_antidiagSlabSites (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    {h : ℕ} (hh : h ∣ 2 * m) {j : ℕ} {x : ((Fin (n + 1) → ℤ) ⧸ Γ) × SignedPerm (Fin (n + 1))}
    (hx : x ∈ antidiagSlabSites hadd h j) : antidiagCoord τ σ 0 hadd x.1 ≠ 0 := by
  obtain ⟨i, hi1, hih, hx⟩ := hx
  rw [hx, Ne, ZMod.natCast_eq_zero_iff]
  intro h0
  have hi : h ∣ i := (Nat.dvd_add_right (dvd_mul_left h j)).1 (hh.trans h0)
  have := Nat.le_of_dvd (by omega) hi
  omega

end OneLevel

end LatticeGauge

/-! ### A sign gauge fixes an integrand with local truncations -/

namespace AffineSignedPerm

section GaugeTrunc

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Fintype X] {s : Type*} [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] {p : (Fin (n + 1) → ℤ) →+ X} {r : ℝ}

/-- **A sign gauge constant on the sites of the truncations fixes the integrand**: if `Y` agrees
at every configuration with one of the local insertions `Z_R = t_R · Y` (`t_R = 1` for some `R`),
and `g ≡ ε`, `ε² = 1`, on their sites, then `g · Y = Y` (`IsLocalIns.gaugeAut_eq_self` on `Z_R`;
the gauge transformation acts on the values). -/
theorem gaugeAut_eq_self_of_isLocalIns_smul {R₁ : Set (CubicalCell X (Fin (n + 1)) 1)}
    {R₂ : Set (CubicalCell X (Fin (n + 1)) (1 + 1))} {U : Set (X × SignedPerm (Fin (n + 1)))}
    {Y : ConfigEven s p r} {Z : ℕ → ConfigEven s p r} (hZ : ∀ R, IsLocalIns R₁ R₂ U (Z R))
    {t : ℕ → AbelianGauge.Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (Z R c : ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) =
      ((t R c : ℝ) : ℂ) • (Y c : ExteriorAlgebra ℂ _)) (htl : ∀ c, ∃ R, t R c = 1)
    {g : X → Circle} {ε : Circle} (hε : ε * ε = 1) (hg : ∀ x ∈ U, g x.1 = ε) :
    gaugeAut s p r g Y = Y := by
  funext c
  refine Subtype.ext ?_
  obtain ⟨R, hR⟩ := htl c
  have h := congrArg (fun Z' : ConfigEven s p r ↦ (Z' c).1)
    ((hZ R).gaugeAut_eq_self hε hg)
  simp only [gaugeAut_apply, ht R c, hR, Complex.ofReal_one, one_smul] at h
  rw [gaugeAut_apply]
  exact h

end GaugeTrunc

end AffineSignedPerm

/-! ### The background of `D(a, b, c)` under the half-diagonal step -/

namespace AbelianGauge

open LatticeGauge

section HalfStep

variable (a b : ℕ)

/-- **The half-diagonal step moves the seam background of `D(a, b, c)` by the gauge of the walls
`ℓ₋ ≡ 0`, `ℓ₊ ≡ 0`** (for `ea = eb = 1`): if `u` lowers `ℓ₋ = x₀ - x₁ (mod 2a)` and
`ℓ₊ = x₀ + x₁ (mod 2b)` by one and `u₂ = 0` (`u = -e₀`, or `(b - 1)(e₀ + e₁) + e₁`), then
`τ_u^* τ_D = τ_D · dg`, `g = -1` on `ℓ₋ ≡ 0` times `-1` on `ℓ₊ ≡ 0`. -/
theorem pullbackLinkField_translate_diagTorusBackground_of_step [NeZero a] [NeZero b] (c : ℕ)
    (ec : ℤ) {u : Fin 3 → ℤ} (hum : ((u 0 - u 1 : ℤ) : ZMod (2 * a)) = -1)
    (hup : ((u 0 + u 1 : ℤ) : ZMod (2 * b)) = -1) (hu2 : u 2 = 0) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c))
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' (diagTorus a b c) u))
        (diagTorusBackground a b c 1 1 ec) =
      diagTorusBackground a b c 1 1 ec * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c))
        (diagLevelGauge (dvd_sub_of_mem_diagTorus a b c) (fun z ↦ if z = 0 then -1 else 1) *
          fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x = 0 then -1
            else 1) := by
  simp only [diagTorusBackground, zpow_one]
  rw [pullbackLinkField_mul, pullbackLinkField_mul, pullbackLinkField_zpow,
    pullbackLinkField_translate_diagCoordSeam_of_step (by decide) _ hum,
    pullbackLinkField_translate_antidiagCoordSeam_of_step (by decide) _ hup,
    pullbackLinkField_translate_axisCoordSeam_of_eq_zero _ hu2, gaugeLinkField_mul]
  ac_rfl

end HalfStep

/-! ### The common offset of the arrays and the chessboard -/

section CommonOffset

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] in
/-- **The gauge of the walls `ℓ₋ ≡ 0`, `ℓ₊ ≡ 0` is `1` on the open cells** of the frame of
`D(a, b, 2m)` (`a = N₀ · 2g₀`, `b = N₁ · 2g₁`). -/
theorem wallGauge_eq_one_of_mem_diagTorusCellSites (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) {j₀ j₁ j₂ : ℕ}
    {x : ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)}
    (hx : x ∈ diagTorusCellSites a b m g j₀ j₁ j₂) :
    (diagLevelGauge (dvd_sub_of_mem_diagTorus a b (2 * m)) (fun z ↦ if z = 0 then -1 else 1) *
      fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b (2 * m)) x = 0 then
        (-1 : Circle) else 1) x.1 = 1 := by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := hx
  have e₀ : 2 * g 0 ∣ 2 * a := ⟨2 * N 0, by rw [ha]; ring⟩
  have e₁ : 2 * g 1 ∣ 2 * b := ⟨2 * N 1, by rw [hb]; ring⟩
  simp only [Pi.mul_apply, diagLevelGauge]
  rw [ite_eq_right (diagCoord_ne_zero_of_mem_diagSlabSites _ e₀ h₀),
    ite_eq_right (antidiagCoord_ne_zero_of_mem_antidiagSlabSites _ e₁ h₁), mul_one]

variable [NeZero a] [NeZero b]

open Classical in
/-- **The background of the arrays of the fold along `ℓ₊` is the background of the chessboard at
`v = e₁`** (a step of the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5
L2081–2084, L2140–2143: the arrays of `norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift`
are evaluated at `T_w`, `w = (b - 1)(e₀ + e₁)`, on `τ_D`; the chessboard
`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth` at `v` is on
`τ_{-v}^* τ_D`): for integrands `G_κ` with local truncations `X_{R,κ} = t_{R,κ} G_κ` in the cells
moved by `e₁` (the cells of doubled offsets `O = (-2, 2, -1)`),

  `Z_{τ_D}[T_w ∏_κ G_κ] = Z_{τ_{-e₁}^* τ_D}[∏_κ G_κ]`.

`T_w = T_{w + e₁} T_{-e₁}`, and `w + e₁` lowers `ℓ₋` and `ℓ₊` by one, so
`τ_{w+e₁}^* τ_D = τ_D · dg` with `g` the sign of the walls `ℓ₋ ≡ 0`, `ℓ₊ ≡ 0`
(`pullbackLinkField_translate_diagTorusBackground_of_step`), which is `1` on the open cells
(`wallGauge_eq_one_of_mem_diagTorusCellSites`) and fixes the translated integrands
(`gaugeAut_eq_self_of_isLocalIns_smul`). -/
theorem chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (X R κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r
        (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) (∏ κ, G κ)) q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ, G κ) q : _)) := by
  have hb1 : 1 ≤ b := Nat.pos_of_neZero b
  have hsplit : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1))) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1)) *
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) := by
    rw [shiftAut_mul, ← map_add, add_neg_cancel_right]
  have hum : ((((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
      Fin 3 → ℤ) 0 - ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
      Fin 3 → ℤ) 1 : ℤ) : ZMod (2 * a)) = -1 := by
    simp
  have hup : ((((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
      Fin 3 → ℤ) 0 + ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
      Fin 3 → ℤ) 1 : ℤ) : ZMod (2 * b)) = -1 := by
    have e : (((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
        Fin 3 → ℤ) 0 + ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
        Fin 3 → ℤ) 1 : ℤ) = ((2 * b : ℕ) : ℤ) + -1 := by
      simp
      omega
    rw [e, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add, Int.cast_neg,
      Int.cast_one]
  have hu2 : ((((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)) + Pi.single 1 1 :
      Fin 3 → ℤ) 2 = 0 := by simp
  have hgauge : gaugeAut s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
      (diagLevelGauge (dvd_sub_of_mem_diagTorus a b (2 * m)) (fun z ↦ if z = 0 then -1 else 1) *
        fun x ↦ if antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b (2 * m)) x = 0 then
          (-1 : Circle) else 1)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (∏ κ, G κ)) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (∏ κ, G κ) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun κ _ ↦ ?_
    obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ)))
    exact gaugeAut_eq_self_of_isLocalIns_smul (fun R ↦ hX R κ) (t := fun R c ↦ t R κ (φ c))
      (fun R c ↦ hφ (G κ) (X R κ) (t R κ) (ht R κ) c) (fun c ↦ (htl κ (φ c)).exists)
      (mul_one 1) fun x hx ↦ wallGauge_eq_one_of_mem_diagTorusCellSites a b m g N ha hb hx
  rw [hsplit, MulAut.mul_apply, chamberFunctional_shiftAut_eq_gaugeAut γ w ρ M hr
    (pullbackLinkField_translate_diagTorusBackground_of_step a b (2 * m) 1 hum hup hu2),
    hgauge]
  exact chamberFunctional_shiftAut γ w ρ M _ hr _ _

end CommonOffset

end AbelianGauge

/-! ### The folds of the copies of the layers along `ℓ₊` -/

/-- **The copy of a slab to itself is the identity** (`T⁻¹^j T^j = 1`). -/
theorem MeasureTheory.GibbsMeasure.slabCopy_self {G : Type*} [Group G] (T Θ : G) (j : ℕ) :
    MeasureTheory.GibbsMeasure.slabCopy T Θ j j = 1 := by
  unfold MeasureTheory.GibbsMeasure.slabCopy
  rw [ite_eq_left ⟨j, rfl⟩, inv_pow, inv_mul_cancel]

/-- **The conjugated copy from the slab `0` moved by a translation** (the group form of
`shiftAut_neg_single_one_mul_plusCopy`): if `b c = a`, `a c⁻¹ = b`, `a` commutes with `C` and `b`
with `T`, then `b (c C c⁻¹ Tⁿ) = C Tⁿ b`. -/
theorem MeasureTheory.GibbsMeasure.mul_conj_mul_pow_eq {G : Type*} [Group G] {a b c C T : G}
    (hC : Commute a C) (hT : Commute b T) (hab : b * c = a) (hac : a * c⁻¹ = b) (n : ℕ) :
    b * (c * C * c⁻¹ * T ^ n) = C * T ^ n * b := by
  calc b * (c * C * c⁻¹ * T ^ n) = b * c * C * c⁻¹ * T ^ n := by simp only [mul_assoc]
    _ = C * (a * c⁻¹) * T ^ n := by rw [hab, hC.eq, mul_assoc C]
    _ = C * T ^ n * b := by rw [hac, mul_assoc, (hT.pow_right n).eq, ← mul_assoc]

namespace AbelianGauge

open LatticeGauge

section PlusCopyFold

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] in
open Classical in
/-- **The copies of a layer along `ℓ₊` moved by `-e₁`** (the copies of
`plusCopy_eq_slabCopy` read in the frame of the chessboard at `v = e₁`): with `S = T_{e₀}`,
`T_{-e₁} (S C_l S⁻¹ T₊ⁿ) = C_l T₊ⁿ T_{-e₁}`, `C_l = slabCopy(T₊, Θ₊; 0, l)`. The translation
`T_{-e₁} S = T_{e₀ - e₁}` commutes with `T₊` and with `Θ₊` (`antidiagReflectAut_mul_shiftAut`,
`R(e₀ - e₁) = e₀ - e₁`), hence with `C_l`. -/
theorem shiftAut_neg_single_one_mul_plusCopy (l n : ℕ) :
    shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) *
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 l *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ n) =
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 l *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ n *
        shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) := by
  have hcomm (u u' : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u')) := by
    change _ * _ = _ * _
    rw [shiftAut_mul, shiftAut_mul,
      add_comm (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)]
  have hT (u : Fin 3 → ℤ) : Commute
      (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u))
      (antidiagShiftAut a b (2 * m) s r (g 1)) := (hcomm u _).inv_right
  have hΘ : Commute (shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1 - Pi.single 1 1)))
      (antidiagReflectAut a b (2 * m) s hγ hγγ r) := by
    have h := antidiagReflectAut_mul_shiftAut (a := a) (b := b) (c := 2 * m) r hγ hγγ
      (Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ)
    have e : (![-(Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) 1,
        -(Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) 0,
        (Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) 2] : Fin 3 → ℤ) =
        Pi.single 0 1 - Pi.single 1 1 := by
      funext i
      fin_cases i <;> simp
    rw [e] at h
    exact h.symm
  have hab : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) *
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (Pi.single 0 1 - Pi.single 1 1)) := by
    rw [shiftAut_mul, ← map_add, neg_add_eq_sub]
  have hac : shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (Pi.single 0 1 - Pi.single 1 1)) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ =
      shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) := by
    rw [← shiftAut_neg, shiftAut_mul, ← map_neg, ← map_add]
    exact congrArg (fun u ↦ shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) u)) (by abel)
  exact MeasureTheory.GibbsMeasure.mul_conj_mul_pow_eq
    (G := type_of% (antidiagShiftAut a b (2 * m) s r (g 1)))
    (MeasureTheory.GibbsMeasure.commute_slabCopy (hT _) hΘ 0 l) (hT _) hab hac n

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
open Classical in
/-- **The move to a cell differing in the direction `ℓ₊` only is the copy of that direction**
(`slabCopy_self` in the other directions). -/
theorem cellMove_update_one_diagTorusFrame (κ₀ : ∀ i, Fin (2 * N i)) (l : Fin (2 * N 1))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
        (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ x (Function.update κ₀ 1 l) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
        (κ₀ 1) l x := by
  have e : cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
      (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ x (Function.update κ₀ 1 l) =
      slabCopy (diagTorusFrameShift a b m g s r 2) (diagTorusFrameReflect a b m s r hγ hγγ 2)
        (κ₀ 2) (κ₀ 2) (slabCopy (diagTorusFrameShift a b m g s r 1)
          (diagTorusFrameReflect a b m s r hγ hγγ 1) (κ₀ 1) l
          (slabCopy (diagTorusFrameShift a b m g s r 0) (diagTorusFrameReflect a b m s r hγ hγγ 0)
            (κ₀ 0) (κ₀ 0) x)) := rfl
  rw [e, MeasureTheory.GibbsMeasure.slabCopy_self, MeasureTheory.GibbsMeasure.slabCopy_self]
  rfl

open Classical in
/-- **The fold of a copy along `ℓ₊` is the fold of the original** (the source's `Fold_𝕋 G^{[κ]} =
Fold_𝕋 G`, QED3.tex 31a47c5 L2025–2030, L2036–2041, for the copies of the direction `ℓ₊`):
`Z_τ[Fold_{κ₀[1 ↦ l]} C(κ₀₁ → l) x] = Z_τ[Fold_{κ₀} x]` (`cellMove_update_one_diagTorusFrame`,
`cellMove_cellMove_slabCopy_diagTorusFrame`). -/
theorem chamberFunctional_prod_cellMove_update_one_slabCopy (w : Fin 4 → ℝ) (ρ M : ℝ)
    (τ : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 1 → Circle)
    (κ₀ : ∀ i, Fin (2 * N i)) (l : Fin (2 * N 1))
    (x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M τ r
        (fun q ↦ ((∏ κ', cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (Function.update κ₀ 1 l)
          (slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
            (κ₀ 1) l x) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M τ r
        (fun q ↦ ((∏ κ', cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ x κ') q : _)) := by
  have e : (∏ κ', cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
      (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (Function.update κ₀ 1 l)
      (slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1)
        (κ₀ 1) l x) κ') =
      ∏ κ', cellMove (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
        (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ x κ' := by
    rw [← cellMove_update_one_diagTorusFrame a b m g N r hγ hγγ κ₀ l x]
    exact Finset.prod_congr rfl fun κ' _ ↦
      cellMove_cellMove_slabCopy_diagTorusFrame a b m g r hγ hγγ κ₀ _ κ' x
  rw [e]

variable [∀ i, NeZero (N i)]

open Classical in
/-- **The fold of a cell integrand moved up `i` slabs of `ℓ₊` is its fold** (the parity
`chamberFunctional_diagTorus_prod_cellMove_shift_one_inv`, iterated): for `z` local in the open
cell `κ₀` of the layer `0` and `i < 2N₁`, `Z_D[Fold_{κ₀[1 ↦ i]} (T₊⁻¹)^i z] = Z_D[Fold_{κ₀} z]`. -/
theorem chamberFunctional_diagTorus_prod_cellMove_shift_inv_pow (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    {κ₀ : ∀ i, Fin (2 * N i)} (hκ₀ : (κ₀ 1 : ℕ) = 0)
    {z : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hz : DiagTorusCellLocal a b m g s r (κ₀ 0) (κ₀ 1) (κ₀ 2) z) (l : Fin (2 * N 1)) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (Function.update κ₀ 1 l)
          (((diagTorusFrameShift a b m g s r 1)⁻¹ ^ (l : ℕ)) z) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ z κ') q : _)) := by
  suffices h : ∀ (i : ℕ) (hi : i < 2 * N 1),
      DiagTorusCellLocal a b m g s r (κ₀ 0) i (κ₀ 2)
        (((diagTorusFrameShift a b m g s r 1)⁻¹ ^ i) z) ∧
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (Function.update κ₀ 1 ⟨i, hi⟩)
          (((diagTorusFrameShift a b m g s r 1)⁻¹ ^ i) z) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ₀ z κ') q : _)) from
    (h l l.isLt).2
  intro i
  induction i with
  | zero =>
    intro hi
    have e : Function.update κ₀ 1 ⟨0, hi⟩ = κ₀ :=
      Function.update_eq_self_iff.2 (Fin.ext hκ₀.symm)
    rw [e, pow_zero, MulAut.one_apply]
    exact ⟨hκ₀ ▸ hz, rfl⟩
  | succ i ih =>
    intro hi
    obtain ⟨hl, he⟩ := ih (by omega)
    have hl' : DiagTorusCellLocal a b m g s r (κ₀ 0) (i + 1) (κ₀ 2)
        (((diagTorusFrameShift a b m g s r 1)⁻¹ ^ (i + 1)) z) := by
      rw [pow_succ', MulAut.mul_apply]
      exact DiagTorusCellLocal.antidiagShiftAut_inv a b m g hl
    refine ⟨hl', ?_⟩
    have hG : DiagTorusCellLocal a b m g s r (Function.update κ₀ 1 ⟨i, by omega⟩ 0)
        (Function.update κ₀ 1 ⟨i, by omega⟩ 1) (Function.update κ₀ 1 ⟨i, by omega⟩ 2)
        (((diagTorusFrameShift a b m g s r 1)⁻¹ ^ i) z) := by
      simpa only [Function.update_self, Function.update_of_ne (show (0 : Fin 3) ≠ 1 by decide),
        Function.update_of_ne (show (2 : Fin 3) ≠ 1 by decide)] using hl
    have hpar := chamberFunctional_diagTorus_prod_cellMove_shift_one_inv a b m g N r hγ hγγ ha
      hb hm w ρ M hr (κ := Function.update κ₀ 1 ⟨i, by omega⟩)
      (κp := Function.update κ₀ 1 ⟨i + 1, hi⟩)
      (fun j hj ↦ by rw [Function.update_of_ne hj, Function.update_of_ne hj])
      (by rw [Function.update_self, Function.update_self]; exact (Nat.mod_eq_of_lt hi).symm) hG
    rw [pow_succ', MulAut.mul_apply, hpar, he]

omit [Fintype s] [DecidableEq s]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)] in
open Classical in
/-- The powers of the frame translations act by a pullback on the scalar factors. -/
theorem isScalarPullback_diagTorusFrameShift_pow (i : Fin 3) (k : ℕ) :
    IsScalarPullback _ r ⇑(diagTorusFrameShift a b m g s r i ^ k) := by
  have h1 : IsScalarPullback _ r ⇑(diagTorusFrameShift a b m g s r i) := by
    fin_cases i
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
    · exact isScalarPullback_shiftFun _
  induction k with
  | zero =>
    rw [pow_zero]
    exact isScalarPullback_id
  | succ k ih =>
    rw [pow_succ]
    exact h1.comp ih

open Classical in
/-- **The fold of a cell integrand of growth moved to the layer `0` of `ℓ₊` is its fold**
(`chamberFunctional_diagTorus_prod_cellMove_shift_inv_pow` at the truncations and dominated
convergence, `tendsto_chamberFunctional_prod_cellMove_slabCopy`): for `y` with local truncations
`X_R = t_R y` in the open cell `κ` and growth `e^{(1/2 - ε) ∑ F²}` on it,
`Z_D[Fold_{κ[1 ↦ 0]} T₊^{κ₁} y] = Z_D[Fold_κ y]`. -/
theorem chamberFunctional_diagTorus_prod_cellMove_pow_of_growth (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    {κ : ∀ i, Fin (2 * N i)}
    {X : ℕ → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    {y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2) (X R)) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 2) (hy : DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ 0) (κ 1) (κ 2) y)
    {t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (X R c).1 = ((t R c : ℝ) : ℂ) • (y c).1)
    (ht1 : ∀ R c, |t R c| ≤ 1) (htl : ∀ c, ∀ᶠ R in atTop, t R c = 1) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (Function.update κ 1 0)
          ((diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ)) y) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ y κ') q : _)) := by
  have hη : 0 ≤ 1 / 2 - ε := by linarith
  have hR (R : ℕ) : chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      γ w ρ M (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
        (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
          (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) (Function.update κ 1 0)
        ((diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ)) (X R)) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (diagTorusBackground a b (2 * m) 1 1 1) r (fun q ↦ ((∏ κ', cellMove
          (fun c u v x ↦ slabCopy (diagTorusFrameShift a b m g s r c)
            (diagTorusFrameReflect a b m s r hγ hγγ c) u v x) κ (X R) κ') q : _)) := by
    have hz := diagTorusCellLocal_pow a b m g N r hγ hγγ ha hb hm 1 κ (X R) (hX R)
    have h := chamberFunctional_diagTorus_prod_cellMove_shift_inv_pow a b m g N r hγ hγγ ha hb
      hm w ρ M hr (κ₀ := Function.update κ 1 0) (by simp) hz (κ 1)
    have e : ((diagTorusFrameShift a b m g s r 1)⁻¹ ^ (κ 1 : ℕ))
        ((diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ)) (X R)) = X R := by
      rw [← MulAut.mul_apply, inv_pow, inv_mul_cancel, MulAut.one_apply]
    rw [Function.update_idem, Function.update_eq_self, e] at h
    exact h.symm
  have hL := tendsto_chamberFunctional_prod_cellMove_slabCopy a b m g N r hγ hγγ ha hb hm w ρ M
    (diagTorusBackground a b (2 * m) 1 1 1) hr (κ₀ := κ) hX hε hε' hy ht ht1 htl
  refine (isScalarPullback_diagTorusFrameShift_pow a b m g (s := s) r 1 (κ 1 : ℕ)).elim
    fun φ hφ ↦ ?_
  have hpow : DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (Function.update κ 1 0 0)
      (Function.update κ 1 0 1) (Function.update κ 1 0 2)
      ((diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ)) y) := by
    have h := isGrowthIns_diagTorus_slabMove a b m g N r hγ hγγ ha hb hm hη 1 κ (κ 1) 0 y
      (by simpa only [Function.update_eq_self] using hy)
    have e : MeasureTheory.GibbsMeasure.slabMove (N 1) (diagTorusFrameShift a b m g s r 1)
        (diagTorusFrameReflect a b m s r hγ hγγ 1) (κ 1) 0 =
          diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ) := by
      simp only [MeasureTheory.GibbsMeasure.slabMove, Fin.val_zero, Even.zero, ite_true,
        pow_zero, one_mul]
    rwa [e] at h
  have hL' := tendsto_chamberFunctional_prod_cellMove_slabCopy a b m g N r hγ hγγ ha hb hm w ρ
    M (diagTorusBackground a b (2 * m) 1 1 1) hr (κ₀ := Function.update κ 1 0)
    (X := fun R ↦ (diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ)) (X R))
    (X₀ := (diagTorusFrameShift a b m g s r 1 ^ (κ 1 : ℕ)) y)
    (fun R ↦ diagTorusCellLocal_pow a b m g N r hγ hγγ ha hb hm 1 κ (X R) (hX R)) hε hε'
    hpow
    (t := fun R c ↦ t R (φ c)) (fun R c ↦ hφ y (X R) (t R) (ht R) c)
    (fun R c ↦ ht1 R (φ c)) (fun c ↦ htl (φ c))
  exact tendsto_nhds_unique hL' (hL.congr fun R ↦ (hR R).symm)

end PlusCopyFold

/-! ### The entries of the arrays of the fold along `ℓ₊` -/

section PlusArrayEntry

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)] in
open Classical in
include hγ hγγ in
/-- **The copies `M_{n,l} = S C_l S⁻¹ T₊ⁿ` of the fold along `ℓ₊` act by a pullback on the scalar
factors** (words in translations and reflections; `slabCopy_induction`). -/
theorem isScalarPullback_plusCopy (l n : ℕ) :
    IsScalarPullback _ r ⇑(shiftAut (s := s) (r := r)
      (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 l *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (g 1) ^ n
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) := by
  have hC : IsScalarPullback _ r ⇑(slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
      (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 l) :=
    MeasureTheory.GibbsMeasure.slabCopy_induction
      (G := type_of% (antidiagShiftAut a b (2 * m) s r (g 1))) (fun e ↦ IsScalarPullback _ r ⇑e)
      isScalarPullback_id (fun x y hx hy ↦ hy.comp hx) (isScalarPullback_shiftFun _)
      (isScalarPullback_shiftFun _) (isScalarPullback_reflectFun _ _ _) 0 l
  have hT : IsScalarPullback _ r ⇑(antidiagShiftAut a b (2 * m) s r (g 1) ^ n) := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact isScalarPullback_id
    | succ k ih =>
      rw [pow_succ]
      exact (isScalarPullback_shiftFun _).comp ih
  exact ((hT.comp (isScalarPullback_shiftFun _)).comp hC).comp (isScalarPullback_shiftFun _)

open Classical in
/-- **The entries of the arrays of the fold along `ℓ₊` are local in their cells**: if `T_{-e₁} x`
is local in the open cell `κ''[1 ↦ n]` of `D(a, b, 2m)`, then `T_{-e₁} M_{n,l} x`,
`l = κ''₁`, is local in the open cell `κ''` (`shiftAut_neg_single_one_mul_plusCopy`,
`diagTorusCellLocal_pow`, `diagTorusCellLocal_slabCopy`). -/
theorem diagTorusCellLocal_shiftAut_plusCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (κ'' : ∀ i, Fin (2 * N i))
    (n : Fin (2 * N 1))
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : DiagTorusCellLocal a b m g s r (Function.update κ'' 1 n 0) (Function.update κ'' 1 n 1)
      (Function.update κ'' 1 n 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) :
    DiagTorusCellLocal a b m g s r (κ'' 0) (κ'' 1) (κ'' 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
          antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x)) := by
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
          antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1) 0
        (κ'' 1 : ℕ) ((diagTorusFrameShift a b m g s r 1 ^ (n : ℕ))
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) :=
    DFunLike.congr_fun
      (shiftAut_neg_single_one_mul_plusCopy a b m g r hγ hγγ (κ'' 1 : ℕ) (n : ℕ)) x
  rw [hM]
  have h2 := diagTorusCellLocal_pow a b m g N r hγ hγγ ha hb hm 1 (Function.update κ'' 1 n) _ hx
  rw [Function.update_idem, show ((Function.update κ'' 1 n 1 : Fin (2 * N 1)) : ℕ) = n from by
    rw [Function.update_self]] at h2
  have h3 := diagTorusCellLocal_slabCopy a b m g N r hγ hγγ ha hb hm 1 κ'' 0 (κ'' 1) _ h2
  simp only [Function.update_eq_self, Fin.val_zero] at h3
  exact h3

open Classical in
/-- **The entries of the arrays of the fold along `ℓ₊` have growth on their cells** (the growth
form of `diagTorusCellLocal_shiftAut_plusCopy`). -/
theorem isGrowthIns_diagTorus_shiftAut_plusCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {η : ℝ} (hη : 0 ≤ η)
    (κ'' : ∀ i, Fin (2 * N i)) (n : Fin (2 * N 1))
    {x : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hx : DiagTorusCellGrowth a b m g s r η (Function.update κ'' 1 n 0)
      (Function.update κ'' 1 n 1) (Function.update κ'' 1 n 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) :
    DiagTorusCellGrowth a b m g s r η (κ'' 0) (κ'' 1) (κ'' 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
          antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x)) := by
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
          antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) x) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1) 0
        (κ'' 1 : ℕ) ((diagTorusFrameShift a b m g s r 1 ^ (n : ℕ))
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) :=
    DFunLike.congr_fun
      (shiftAut_neg_single_one_mul_plusCopy a b m g r hγ hγγ (κ'' 1 : ℕ) (n : ℕ)) x
  rw [hM]
  have h2 : DiagTorusCellGrowth a b m g s r η (Function.update (Function.update κ'' 1 n) 1 0 0)
      (Function.update (Function.update κ'' 1 n) 1 0 1)
      (Function.update (Function.update κ'' 1 n) 1 0 2)
      ((diagTorusFrameShift a b m g s r 1 ^ (Function.update κ'' 1 n 1 : ℕ))
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
          (-(Pi.single 1 1 : Fin 3 → ℤ))) x)) := by
    have h := isGrowthIns_diagTorus_slabMove a b m g N r hγ hγγ ha hb hm hη 1
      (Function.update κ'' 1 n) (Function.update κ'' 1 n 1) 0
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) x)
      (by simpa only [Function.update_eq_self] using hx)
    have e : MeasureTheory.GibbsMeasure.slabMove (N 1) (diagTorusFrameShift a b m g s r 1)
        (diagTorusFrameReflect a b m s r hγ hγγ 1) (Function.update κ'' 1 n 1) 0 =
          diagTorusFrameShift a b m g s r 1 ^ (Function.update κ'' 1 n 1 : ℕ) := by
      rw [MeasureTheory.GibbsMeasure.slabMove, ite_eq_left (by simp), Fin.val_zero, pow_zero,
        one_mul]
    rwa [e] at h
  rw [Function.update_idem, show ((Function.update κ'' 1 n 1 : Fin (2 * N 1)) : ℕ) = n from by
    rw [Function.update_self]] at h2
  have h3 := isGrowthIns_diagTorus_slabCopy a b m g N r hγ hγγ ha hb hm hη 1 κ'' 0 (κ'' 1) _ h2
  simp only [Function.update_eq_self, Fin.val_zero] at h3
  exact h3

open Classical in
/-- **The fold of an entry of the arrays of the fold along `ℓ₊` is the fold of its integrand**
(the seminorm of a copy is the seminorm of the original, QED3.tex 31a47c5 L2025–2041, for the
copies `M_{n,l}` of the fold along `ℓ₊`, read in the frame of the chessboard at `v = e₁`): for
`Y` with local truncations `X_R = t_R Y` in the cells moved by `e₁` and growth
`e^{(1/2 - ε) ∑ F²}` there, at the cell `κ = κ''[1 ↦ n]`,
`Z^{e₁}[Fold_{κ''} M_{n,κ''₁} Y] = Z^{e₁}[Fold_κ Y]` on `τ_{-e₁}^* τ_D`
(`chamberFunctional_translate_prod_cellMove_slabCopy`, `shiftAut_neg_single_one_mul_plusCopy`,
`chamberFunctional_prod_cellMove_update_one_slabCopy`,
`chamberFunctional_diagTorus_prod_cellMove_pow_of_growth`). -/
theorem chamberFunctional_translate_prod_cellMove_plusCopy (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) (w : Fin 4 → ℝ) (ρ M : ℝ) (hr : 0 < r)
    (κ'' : ∀ i, Fin (2 * N i)) (n : Fin (2 * N 1))
    (Y : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R, DiagTorusCellLocal a b m g s r (Function.update κ'' 1 n 0)
      (Function.update κ'' 1 n 1) (Function.update κ'' 1 n 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) (X R)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hY : DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (Function.update κ'' 1 n 0)
      (Function.update κ'' 1 n 1) (Function.update κ'' 1 n 2) (shiftAut (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) Y))
    {t : ℕ → Configuration (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R c, (X R c).1 = ((t R c : ℝ) : ℂ) • (Y c).1)
    (ht1 : ∀ R c, |t R c| ≤ 1) (htl : ∀ c, ∀ᶠ R in atTop, t R c = 1) :
    chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ''
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
          antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
            : MulAut (ConfigEven s
              (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) Y) κ') q : _)) =
      chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) (Function.update κ'' 1 n) Y κ') q : _)) := by
  rw [chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr
      (Pi.single 1 1) _ κ'',
    chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr
      (Pi.single 1 1) Y (Function.update κ'' 1 n)]
  have hM : shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ)))
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
          slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
            (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
          antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
            : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) Y) =
      slabCopy (diagTorusFrameShift a b m g s r 1) (diagTorusFrameReflect a b m s r hγ hγγ 1) 0
        (κ'' 1 : ℕ) ((diagTorusFrameShift a b m g s r 1 ^ (n : ℕ))
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))) Y)) :=
    DFunLike.congr_fun
      (shiftAut_neg_single_one_mul_plusCopy a b m g r hγ hγγ (κ'' 1 : ℕ) (n : ℕ)) Y
  rw [hM]
  have hfold := chamberFunctional_prod_cellMove_update_one_slabCopy a b m g N r hγ hγγ w ρ M
    (diagTorusBackground a b (2 * m) 1 1 1) (Function.update κ'' 1 0) (κ'' 1)
    ((diagTorusFrameShift a b m g s r 1 ^ (n : ℕ)) (shiftAut (QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) Y))
  simp only [Function.update_idem, Function.update_eq_self, Function.update_self,
    Fin.val_zero] at hfold
  rw [hfold]
  obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
    (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ)))
  have hpar := chamberFunctional_diagTorus_prod_cellMove_pow_of_growth a b m g N r hγ hγγ ha hb
    hm w ρ M hr (κ := Function.update κ'' 1 n)
    (X := fun R ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (-(Pi.single 1 1 : Fin 3 → ℤ))) (X R))
    (y := shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
      (-(Pi.single 1 1 : Fin 3 → ℤ))) Y) hX hε hε' hY (t := fun R c ↦ t R (φ c))
    (fun R c ↦ hφ Y (X R) (t R) (ht R) c) (fun R c ↦ ht1 R (φ c)) (fun c ↦ htl (φ c))
  simp only [Function.update_idem, Function.update_self] at hpar
  exact hpar

end PlusArrayEntry

/-! ### The seminorm of the growth class is nonnegative -/

section GrowthNonneg

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

open Classical in
open scoped ComplexOrder in
/-- **The fold partition functions of the growth class are nonnegative** (the limit of
`chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg` at the truncations,
`tendsto_chamberFunctional_prod_cellMove_slabCopy`): `0 ≤ Z[Fold^v_κ G_κ]` on `τ_{-v}^* τ_D` for
arrays `G_κ` with local truncations `X_{R,κ} = t_{R,κ} G_κ` in the cells moved by `v` and growth
`e^{(1/2 - ε) ∑ F²}` there; so `‖G_κ‖_D = Z[Fold^v_κ G_κ]^{1/N}` is a nonnegative real. -/
theorem chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_growth
    (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ}
    {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) (v : Fin 3 → ℤ)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1)
    (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) x)))
        κ (G κ) κ') q : _)) := by
  obtain ⟨φ, hφ⟩ := isScalarPullback_shiftFun (s := s) (r := r)
    (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
    (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))
  have key := tendsto_chamberFunctional_prod_cellMove_slabCopy a b m g N r hγ hγγ ha hb hm w ρ
    M (diagTorusBackground a b (2 * m) 1 1 1) hr (κ₀ := κ)
    (X := fun R ↦ shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v))
      (X R κ))
    (X₀ := shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (-v)) (G κ))
    (fun R ↦ hX R κ) hε hε' (hG κ) (t := fun R c ↦ t R κ (φ c))
    (fun R c ↦ hφ (G κ) (X R κ) (t R κ) (ht R κ) c) (fun R c ↦ ht1 R κ (φ c))
    (fun c ↦ htl κ (φ c))
  rw [chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr v (G κ) κ]
  refine ge_of_tendsto' key fun R ↦ ?_
  have h := chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg a b m g N r hγ
    hγγ ha hb hm hw hρ M hr v (X R) (hX R) κ
  rwa [chamberFunctional_translate_prod_cellMove_slabCopy a b m g N r hγ hγγ M hr v
    (X R κ) κ] at h

end GrowthNonneg

/-! ### The chessboard of an array of the fold along `ℓ₊` -/

section PlusArray

open MeasureTheory.GibbsMeasure (slabCopy cellMove)

variable (a b m : ℕ) (g N : Fin 3 → ℕ) {s : Type*} [Fintype s] [DecidableEq s] (r : ℝ)
  {γ : Fin 3 → Matrix s s ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)]
  [NeZero a] [NeZero b] [NeZero m] [∀ i, NeZero (N i)]

/-- The doubled offsets `(-2, 2, o)` are `(0, 0, o)` moved by `-e₁` (`o = -1` the link planes of
`x₂`, `o = 0` the site planes). -/
theorem offset_add_two_mul_dotInt_diagFrame_neg_single_one {o : ℤ} (i : Fin 3) :
    (![-2, 2, o] : Fin 3 → ℤ) i + 2 * dotInt (diagFrame i) (-(Pi.single 1 1 : Fin 3 → ℤ)) =
      ![0, 0, o] i := by
  fin_cases i
  · simp [dotInt_diagFrame_zero]
  · simp [dotInt_diagFrame_one]
  · simp [dotInt_diagFrame_two]

/-- **A product over one coordinate of the products over the others is the product over the
tuples**: `∏_y ∏_p g(y, G(p[i ↦ x])) = ∏_κ g(κ_i, G(κ[i ↦ x]))` (`Fin.insertNthEquiv`). -/
theorem _root_.Fin.prod_prod_insertNth_eq_prod_update {d : ℕ} {α : Fin (d + 1) → Type*}
    [∀ i, Fintype (α i)] {B M : Type*} [CommMonoid M] (i : Fin (d + 1)) (x : α i)
    (g : α i → B → M) (G : (∀ j, α j) → B) :
    ∏ y : α i, ∏ p : (∀ j, α (i.succAbove j)), g y (G (Fin.insertNth i x p)) =
      ∏ κ : (∀ j, α j), g (κ i) (G (Function.update κ i x)) := by
  rw [← Fintype.prod_prod_type']
  exact Fintype.prod_equiv (Fin.insertNthEquiv α i) _ _ fun q ↦ by
    rw [Fin.insertNthEquiv_apply, Fin.insertNth_apply_same]
    exact congrArg (fun κ ↦ g q.1 (G κ)) (Fin.update_insertNth i q.1 x q.2).symm

omit [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] [NeZero a] [NeZero b] [NeZero m]
  [∀ i, NeZero (N i)] in
/-- **The array of the layer `n` is the product of its entries over the cells of `D`**:
`∏_l M_{n,l} ∏_{κ'} G(n, κ') = ∏_{κ''} M_{n,κ''₁} G(κ''[1 ↦ n])` (`Fin.insertNthEquiv`). -/
theorem prod_plusCopy_prod_insertNth (n : Fin (2 * N 1))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r) :
    ∏ l : Fin (2 * N 1), (shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
        : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
        (fun u ↦ ∏ κ' : (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i))),
          G (Fin.insertNth 1 n κ') u) =
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        (shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 n)) := by
  have e (M : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)) :
      M (fun u ↦ ∏ κ' : (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i))),
        G (Fin.insertNth 1 n κ') u) =
        ∏ κ' : (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i))),
          M (G (Fin.insertNth 1 n κ')) :=
    (congrArg M (Finset.prod_fn Finset.univ fun κ' ↦ G (Fin.insertNth 1 n κ')).symm).trans
      (map_prod M _ _)
  simp only [e]
  exact Fin.prod_prod_insertNth_eq_prod_update (α := fun i ↦ Fin (2 * N i)) 1 n _ G

omit [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × s)] in
open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of the fold along `ℓ₊` on the growth class** (a step of
the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084: "apply the same
inequality to each such array"; reduction, NOT the source statement in the cells, Divergences
LP1-GRASSMANN-SLAB): for cell integrands `G_κ` with local truncations `X_{R,κ} = t_{R,κ} G_κ`
(`|t| ≤ 1`, `t → 1`) and growth `e^{(1/2 - ε) ∑ F²}` of `T_{-e₁} G_κ` in the open cells of the
diagonal frame moved by `e₁`, the array of the layer `n`, `Y_n = ∏_l M_{n,l} ∏_{κ'} G(n, κ')`,
`M_{n,l} = S C_l S⁻¹ T₊ⁿ` (`plusCopy_eq_slabCopy`, `S = T_{e₀}`), evaluated at `T_w`,
`w = (b - 1)(e₀ + e₁)`, on `τ_D`:

  `|Z_D[T_w Y_n]| ≤ ∏_{κ''} Z^{e₁}[Fold_{κ''[1 ↦ n]} G_{κ''[1 ↦ n]}]^{1/N}` in `ℂ`,

on `τ_{-e₁}^* τ_D` with the copies of the cells moved by `e₁`. The background of the array is that
of the chessboard at `v = e₁` (`chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate`); the
entries `M_{n,κ''₁} G_κ` (`prod_plusCopy_prod_insertNth`) have the truncations `M_{n,κ''₁} X_{R,κ}`,
local in the cells (`diagTorusCellLocal_shiftAut_plusCopy`) with the growth of `G_κ`
(`isGrowthIns_diagTorus_shiftAut_plusCopy`), so the chessboard of the growth class applies
(`norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth`), and the fold of an
entry is the fold of its integrand (`chamberFunctional_translate_prod_cellMove_plusCopy`). -/
theorem norm_chamberFunctional_diagTorus_plusArray_le_of_growth (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    {X : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hX : ∀ R κ, DiagTorusCellLocal a b m g s r (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (X R κ)))
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 2)
    (hG : ∀ κ, DiagTorusCellGrowth a b m g s r (1 / 2 - ε) (κ 0) (κ 1) (κ 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
        (-(Pi.single 1 1 : Fin 3 → ℤ))) (G κ)))
    {t : ℕ → (∀ i, Fin (2 * N i)) → Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1 → ℝ}
    (ht : ∀ R κ c, (X R κ c).1 = ((t R κ c : ℝ) : ℂ) • (G κ c).1)
    (ht1 : ∀ R κ c, |t R κ c| ≤ 1) (htl : ∀ κ c, ∀ᶠ R in atTop, t R κ c = 1)
    (n : Fin (2 * N 1)) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ l : Fin (2 * N 1),
              (shiftAut (s := s) (r := r)
                  (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
                (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹ *
              antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
                : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (fun u ↦ ∏ κ' : (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i))),
                G (Fin.insertNth 1 n κ') u))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) (Function.update κ'' 1 n)
          (G (Function.update κ'' 1 n)) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  choose φ hφ using fun l : Fin (2 * N 1) ↦ by
    have h := isScalarPullback_plusCopy a b m g r hγ hγγ (l : ℕ) (n : ℕ)
    unfold IsScalarPullback at h
    exact h
  have hsc (R : ℕ) (κ'' : ∀ i, Fin (2 * N i)) (c : Configuration (fun μ ↦ QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1)) r 1) :
      ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 n)) c).1 =
      ((t R (Function.update κ'' 1 n) (φ (κ'' 1) c) : ℝ) : ℂ) •
        ((shiftAut (s := s) (r := r) (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 n)) c).1 :=
    hφ (κ'' 1) (G (Function.update κ'' 1 n)) (X R (Function.update κ'' 1 n))
      (t R (Function.update κ'' 1 n)) (ht R _) c
  rw [prod_plusCopy_prod_insertNth a b m g N r hγ hγγ n G,
    chamberFunctional_diagTorus_shiftAut_antidiag_eq_translate a b m g N r ha hb w ρ M hr
      (fun κ'' ↦ (shiftAut (s := s) (r := r)
          (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (G (Function.update κ'' 1 n)))
      (X := fun R κ'' ↦ (shiftAut (s := s) (r := r)
          (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
        (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
        slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
          (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
        (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
        antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
          : MulAut (ConfigEven s
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
          (X R (Function.update κ'' 1 n)))
      (fun R κ'' ↦ diagTorusCellLocal_shiftAut_plusCopy a b m g N r hγ hγγ ha hb hm κ'' n
        (hX R _))
      (t := fun R κ'' c ↦ t R (Function.update κ'' 1 n) (φ (κ'' 1) c)) hsc
      (fun κ'' c ↦ htl _ _)]
  refine (norm_chamberFunctional_diagTorus_translate_le_prod_slabCopy_of_growth a b m g N r hγ
    hγγ ha hb hm hw hρ M hr (Pi.single 1 1)
    (fun κ'' ↦ (shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
        : MulAut (ConfigEven s
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
        (G (Function.update κ'' 1 n)))
    (X := fun R κ'' ↦ (shiftAut (s := s) (r := r)
        (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
      (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
      slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
        (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (κ'' 1 : ℕ) *
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)))⁻¹ *
      antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
        : MulAut (ConfigEven s
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
        (X R (Function.update κ'' 1 n)))
    (fun R κ'' ↦ diagTorusCellLocal_shiftAut_plusCopy a b m g N r hγ hγγ ha hb hm κ'' n
      (hX R _)) hε hε'
    (fun κ'' ↦ isGrowthIns_diagTorus_shiftAut_plusCopy a b m g N r hγ hγγ ha hb hm
      (by linarith) κ'' n (hG _))
    (t := fun R κ'' c ↦ t R (Function.update κ'' 1 n) (φ (κ'' 1) c)) hsc
    (fun R κ'' c ↦ ht1 R _ _) (fun κ'' c ↦ htl _ _)).trans_eq
    (Finset.prod_congr rfl fun κ'' _ ↦ ?_)
  rw [chamberFunctional_translate_prod_cellMove_plusCopy a b m g N r hγ hγγ ha hb hm w ρ M hr
    κ'' n (G (Function.update κ'' 1 n)) (X := fun R ↦ X R (Function.update κ'' 1 n))
    (fun R ↦ hX R _) hε hε' (hG _) (t := fun R c ↦ t R (Function.update κ'' 1 n) c)
    (fun R c ↦ ht R _ c) (fun R c ↦ ht1 R _ c) (fun c ↦ htl _ c)]

open Classical in
open scoped ComplexOrder in
/-- **The chessboard bound of an array of the fold along `ℓ₊` at the source's class** (a step of
the proof of [QED3, eq:slab-chessboard-diagonal], QED3.tex 31a47c5 L2081–2084: "apply the same
inequality to each such array"; reduction, NOT the source statement in the cells, Divergences
LP1-GRASSMANN-SLAB): for the cell integrands `G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)`, `Q_κ` the open
cells of the diagonal frame with doubled offsets `O = (-2, 2, -1)` and doubled width `2H`
(`2g₀ = 2g₁ = g₂ = H`, `a = N₀ · 2g₀`, `b = N₁ · 2g₁`, `m = N₂ g₂`), and the array of the layer
`n`, `Y_n = ∏_l M_{n,l} ∏_{κ'} G(n, κ')`, `M_{n,l} = S C_l S⁻¹ T₊ⁿ`
(`plusCopy_eq_slabCopy`, `S = T_{e₀}`), evaluated at `T_w`, `w = (b - 1)(e₀ + e₁)`, on `τ_D`
(the right side of `norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift`):

  `|Z_D[T_w Y_n]| ≤ ∏_{κ''} Z^{e₁}[Fold_{κ''[1 ↦ n]} G_{κ''[1 ↦ n]}]^{1/N}` in `ℂ`,

each factor the seminorm `‖G_κ‖_D` of the cell `κ = κ''[1 ↦ n]`, on `τ_{-e₁}^* τ_D` with the
copies of the cells moved by `e₁`: `norm_chamberFunctional_diagTorus_plusArray_le_of_growth` at
the truncations `ι F_κ^{(R)}`, local in the cells
(`diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc`), with the growth of `ι F_κ`
(`exists_isGrowthIns_shiftAut_quotRead`). -/
theorem norm_chamberFunctional_diagTorus_plusArray_le (ha : a = N 0 * (2 * g 0))
    (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {H : ℕ} (h0 : 2 * g 0 = H)
    (h1 : 2 * g 1 = H) (h2 : g 2 = H) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (n : Fin (2 * N 1)) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (diagTorusBackground a b (2 * m) 1 1 1) r
          (fun q ↦ ((shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (((b - 1 : ℕ) : ℤ) • (Pi.single 0 1 + Pi.single 1 1)))
            (∏ l : Fin (2 * N 1),
              (shiftAut (s := s) (r := r)
                  (p := QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
                (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single 0 1)) *
              slabCopy (antidiagShiftAut a b (2 * m) s r (g 1))
                (antidiagReflectAut a b (2 * m) s hγ hγγ r) 0 (l : ℕ) *
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (Pi.single 0 1)))⁻¹ *
              antidiagShiftAut a b (2 * m) s r (g 1) ^ (n : ℕ)
                : MulAut (ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r))
              (fun u ↦ ∏ κ' : (∀ i : Fin 2, Fin (2 * N ((1 : Fin 3).succAbove i))),
                G (Fin.insertNth 1 n κ') u))) q : _))‖ : ℝ) : ℂ) ≤
      ∏ κ'' : (∀ i, Fin (2 * N i)),
        chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m g s r c)
              (diagTorusFrameReflect a b m s r hγ hγγ c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) (Function.update κ'' 1 n)
          (G (Function.update κ'' 1 n)) κ') q : _)) ^ (1 / ((∏ i, (2 * N i) : ℕ) : ℂ)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha, h0] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame _ _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  choose ε hε hε' hgr using fun κ ↦ exists_isGrowthIns_shiftAut_quotRead hH h0 h1 h2 ha hb hm
    offset_add_two_mul_dotInt_diagFrame_neg_single_one κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact norm_chamberFunctional_diagTorus_plusArray_le_of_growth a b m g N r hγ hγγ ha hb hm hw hρ
    M hr G (X := GR)
    (fun R κ ↦ diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc hr h0 h1 h2 ha hb hm
      offset_add_two_mul_dotInt_diagFrame_neg_single_one (j := fun i ↦ (κ i : ℕ))
      (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c) n

open Classical in
open scoped ComplexOrder in
/-- **The seminorm of the source's class is a nonnegative real**: for the cell integrands
`G_κ = ι F_κ`, `F_κ ∈ 𝒜_{Γ_κ}(Q_κ)` with the cells of
`norm_chamberFunctional_diagTorus_plusArray_le`, `0 ≤ Z^{e₁}[Fold_κ G_κ]`
(`chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_growth` at the
truncations `ι F_κ^{(R)}`). -/
theorem chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_admissible
    (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2) {H : ℕ}
    (h0 : 2 * g 0 = H) (h1 : 2 * g 1 = H) (h2 : g 2 = H) {w : Fin 4 → ℝ} {ρ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r)
    {Γ : (∀ i, Fin (2 * N i)) → AddSubgroup (Fin 3 → ℤ)}
    {F : (∀ i, Fin (2 * N i)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 s →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible s r (Γ κ)
      (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)))
    (G : (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r)
    (hG : ∀ κ c, (G κ c : ExteriorAlgebra ℂ _) =
      quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) c)
    (κ : ∀ i, Fin (2 * N i)) :
    0 ≤ chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) γ w ρ M
        (pullbackLinkField (LatticeIsometry.translate
          (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
          (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ))))
          (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
        (fun c u u' x ↦
          (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
            (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
          (slabCopy (diagTorusFrameShift a b m g s r c) (diagTorusFrameReflect a b m s r hγ hγγ c)
            u u' (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ (G κ) κ') q : _)) := by
  have hH : 0 < H := by
    have h := NeZero.pos a
    rw [ha, h0] at h
    exact Nat.pos_of_ne_zero fun h' ↦ by simp [h'] at h
  have hfin (κ : ∀ i, Fin (2 * N i)) : (cellsIn (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ))
      fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)).Finite :=
    (finite_boxCells diagFrame_separates _ _ _).subset
      (cellsIn_realCell_subset_boxCells diagFrame _ _ _ _)
  obtain ⟨GR, hGR⟩ : ∃ GR : ℕ → (∀ i, Fin (2 * N i)) →
      ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r,
      ∀ R κ c, (GR R κ c : ExteriorAlgebra ℂ _) =
        quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r
          (curvatureTrunc (cellsIn (realCell diagFrame ![-2, 2, -1] (2 * (H : ℤ))
            fun i ↦ ((κ i : ℕ) : ℤ)) (1 + 1)) R (F κ)) c :=
    ⟨fun R κ c ↦ ⟨_, quotRead_mem_even (curvatureTrunc_mem_admissible (hfin κ) (hF κ) R) _ c⟩,
      fun _ _ _ ↦ rfl⟩
  choose ε hε hε' hgr using fun κ ↦ exists_isGrowthIns_shiftAut_quotRead hH h0 h1 h2 ha hb hm
    offset_add_two_mul_dotInt_diagFrame_neg_single_one κ (hF κ)
  obtain ⟨ε₀, hε₀, hε₀', hε₀κ⟩ := exists_pos_le_half_forall_le hε
  choose t ht ht1 htl using fun κ ↦ exists_quotRead_curvatureTrunc_eq_smul_quotient
    (Γ := diagTorus a b ((2 * m : ℕ) : ℤ)) (r := r) (hfin κ) (F κ)
  exact chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_growth a b m g N r
    hγ hγγ ha hb hm hw hρ M hr (Pi.single 1 1) G (X := GR)
    (fun R κ ↦ diagTorusCellLocal_shiftAut_quotRead_curvatureTrunc hr h0 h1 h2 ha hb hm
      offset_add_two_mul_dotInt_diagFrame_neg_single_one (j := fun i ↦ (κ i : ℕ))
      (fun _ ↦ Int.cast_natCast _) (hF κ) R (hGR R κ)) hε₀ hε₀'
    (fun κ ↦ IsGrowthIns.mono_exp (hgr κ (G κ) (hG κ)) (by linarith [hε₀κ κ]))
    (t := fun R κ ↦ t κ R) (fun R κ c ↦ by rw [hGR, hG]; exact ht κ R c)
    (fun R κ c ↦ ht1 κ R c) (fun κ c ↦ htl κ c) κ

end PlusArray

/-- **A product over the layers of the products over the cells with one coordinate set**:
`∏_n ∏_κ p(κ[i ↦ n]) = (∏_κ p κ)^{L_i}` (`Fin.insertNthEquiv`). -/
theorem _root_.Fin.prod_prod_update_eq_prod_pow {d : ℕ} {L : Fin (d + 1) → ℕ} {M : Type*}
    [CommMonoid M] (i : Fin (d + 1)) (p : (∀ μ, Fin (L μ)) → M) :
    ∏ n : Fin (L i), ∏ κ : (∀ μ, Fin (L μ)), p (Function.update κ i n) = (∏ κ, p κ) ^ L i := by
  calc ∏ n : Fin (L i), ∏ κ : (∀ μ, Fin (L μ)), p (Function.update κ i n)
      = ∏ κ : (∀ μ, Fin (L μ)), ∏ n : Fin (L i), p (Function.update κ i n) := Finset.prod_comm
    _ = ∏ q : Fin (L i) × (∀ j, Fin (L (i.succAbove j))),
          ∏ n : Fin (L i), p (Fin.insertNth i n q.2) := by
        refine (Fintype.prod_equiv (Fin.insertNthEquiv (fun μ ↦ Fin (L μ)) i) _ _
          fun q ↦ ?_).symm
        simp [Fin.insertNthEquiv]
    _ = ∏ _l : Fin (L i), ∏ κ' : (∀ j, Fin (L (i.succAbove j))),
          ∏ n : Fin (L i), p (Fin.insertNth i n κ') := Fintype.prod_prod_type _
    _ = (∏ κ' : (∀ j, Fin (L (i.succAbove j))), ∏ n : Fin (L i), p (Fin.insertNth i n κ')) ^
          L i := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = (∏ κ, p κ) ^ L i := by
        congr 1
        rw [Finset.prod_comm, ← Fintype.prod_prod_type']
        exact Fintype.prod_equiv (Fin.insertNthEquiv (fun μ ↦ Fin (L μ)) i) _ _ fun q ↦ rfl

open scoped ComplexOrder in
/-- **A nonnegative complex number has a real root**: `z ^ (1/n) = (Re z)^(1/n)` for `0 ≤ z`. -/
theorem _root_.Complex.cpow_one_div_natCast_eq_ofReal_rpow_re {z : ℂ} (hz : 0 ≤ z) (n : ℕ) :
    z ^ (1 / (n : ℂ)) = ((z.re ^ (1 / (n : ℝ)) : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.1 hz
  have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← h2])
  rw [Complex.ofReal_cpow h1]
  conv_lhs => rw [hz']
  push_cast
  rfl

open scoped ComplexOrder in
/-- **A bound by a product of roots of nonnegative complex numbers is a real bound**. -/
theorem _root_.Complex.le_prod_rpow_re_of_ofReal_le_prod_cpow {ι : Type*} [Fintype ι] {x : ℝ}
    {Z : ι → ℂ} (hZ : ∀ κ, 0 ≤ Z κ) {n : ℕ}
    (h : ((x : ℝ) : ℂ) ≤ ∏ κ, Z κ ^ (1 / (n : ℂ))) : x ≤ ∏ κ, (Z κ).re ^ (1 / (n : ℝ)) := by
  rw [Finset.prod_congr rfl fun κ _ ↦ Complex.cpow_one_div_natCast_eq_ofReal_rpow_re (hZ κ) n,
    ← Complex.ofReal_prod, Complex.real_le_real] at h
  exact h

open scoped ComplexOrder in
/-- **The `k`-th root of a power bound by a product of roots** (`k ≠ 0`): if
`x^k ≤ (∏ (Re Z_κ)^{1/n})^k`, `x ≥ 0`, `Z_κ ≥ 0`, then `x ≤ ∏ Z_κ^{1/n}` in `ℂ`. -/
theorem _root_.Complex.ofReal_le_prod_cpow_one_div_of_pow_le {ι : Type*} [Fintype ι] {x : ℝ}
    (hx : 0 ≤ x) {Z : ι → ℂ} (hZ : ∀ κ, 0 ≤ Z κ) {n k : ℕ} (hk : k ≠ 0)
    (h : x ^ k ≤ (∏ κ, (Z κ).re ^ (1 / (n : ℝ))) ^ k) :
    ((x : ℝ) : ℂ) ≤ ∏ κ, Z κ ^ (1 / (n : ℂ)) := by
  rw [Finset.prod_congr rfl fun κ _ ↦ Complex.cpow_one_div_natCast_eq_ofReal_rpow_re (hZ κ) n,
    ← Complex.ofReal_prod, Complex.real_le_real]
  exact (pow_le_pow_iff_left₀ hx (Finset.prod_nonneg fun κ _ ↦
    Real.rpow_nonneg (Complex.nonneg_iff.1 (hZ κ)).1 _) hk).1 h

/-! ### `eq:slab-chessboard-diagonal` at `D'(a, b, 2m)` -/

section PlusChessboard

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

variable {a b m : ℕ} {S : AddSubgroup (Fin 3 → ℤ)}
  (hSec : ∀ v, v ∈ S ↔ v ∈ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ) ∧ diagPlusNormal ⬝ᵥ v = 0)
  (hS : ∀ v ∈ S, diagPlusNormal ⬝ᵥ v = 0) (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite)
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))] (r : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
    (Fin 2 ⊕ Fin 2))]
  [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
  [NeZero a] [NeZero b] [NeZero m]

open Classical in
open scoped ComplexOrder in
include hSec hfin in
/-- **The chessboard estimate of `D'(a, b, 2m)` by the seminorms of `D(a, b, 2m)`** ([QED3]
`eq:slab-chessboard-diagonal`, QED3.tex 31a47c5 L2068–2072, at `𝕋 = D'`, for the rectangular
diagonal tori `a = (N₀ + 1) h`, `b = (N₁ + 1) h`, `2m = 2(N₂ + 1) h` of even height width
`h = 2j`, `j > 1`, with the spin matrices `γ_μ = diag(σ_μ, -σ_μ)` (L744); proof L2081–2084,
L2140–2143): for the cell integrands `G_κ = ι F_κ` of the source's class,
`F_κ ∈ 𝒜(Q_κ)` (`eq:slab-admissible-product` L1552–1565), `Q_κ` the open cells of the diagonal
frame (`eq:slab-cells` L2018–2023) with the offsets `o = (-1, 1, -1/2)` (doubled `(-2, 2, -1)`)
and width `h`, `0 ≤ κ_a < 2N_a + 2`,

  `|Z_{D'}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_D`,  `‖G‖_D = Z_D[Fold_D G]^{1/N}`, `N = ∏_a (2N_a + 2)`,

`Z_{D'}` on the background `τ_D(1, 0, 1)` (`χ(b e₊) = +1`), `Z_D` on `τ_{-e₁}^* τ_D(1, 1, 1)` with
the copies `Fold` of the cells `Q_κ` (`eq:slab-chessboard-norm` L2036–2041), the seminorms
nonnegative reals. The fold along `ℓ₊`
(`norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift`) with its copies read as the
source's copies (`plusCopy_eq_slabCopy`), the chessboard of `D` of each array
(`norm_chamberFunctional_diagTorus_plusArray_le`), and the exponents
`∏_n ∏_{κ''} ‖G_{κ''[1 ↦ n]}‖ = (∏_κ ‖G_κ‖)^{2N₁ + 2}` (`Fin.prod_prod_update_eq_prod_pow`). NOT
the source statement in the cells: one offset `o = (-1, 1, -1/2)` and even `h ≥ 4` (`h = 2`, with
`N₁` odd: `norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy_pair`; odd `h ≥ 3`:
`norm_chamberFunctional_diagTorus_diagPlus_le_prod_wallCopy_pair`); the other admissible offsets
and `h = 1` are owed (Divergences LP1-GRASSMANN-SLAB (ii)). -/
theorem norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy [Fact (0 < r)] {j : ℕ}
    (hj : 1 < j) {N : Fin 3 → ℕ} (ha : a = (N 0 + 1) * (2 * j)) (hb : b = (N 1 + 1) * (2 * j))
    (hm : m = (N 2 + 1) * (2 * j)) {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * N μ + 2)) → (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![-2, 2, -1] (2 * (2 * (j : ℤ))) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk' (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground a b (2 * m) 1 0 1) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
            (diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (a : ℤ) (b : ℤ) ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) : ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground a b (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift a b m ![j, j, 2 * j] (Fin 2 ⊕ Fin 2) r c)
              (diagTorusFrameReflect a b m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))
                (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u,
            quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * N i + 2) : ℕ) : ℂ)) := by
  have hj' : (1 : ℤ) < (j : ℤ) := by exact_mod_cast hj
  have hx₀ : planeHeight hS (planeCylinderHom S (Pi.single 0 1)) = 1 := by
    rw [planeHeight_planeCylinderHom_diagPlus]
    simp
  have hH : 2 * (j : ℤ) =
      planeHeight hS ((j : ℤ) • planeCylinderHom S diagPlusNormal) + diagOfs () := by
    rw [planeHeight_zsmul_diagPlusNormal]
    simp [diagOfs]
  have hoH : diagOfs () + 2 * (j : ℤ) = 2 * j := by simp [diagOfs]
  have hHo : 2 * (j : ℤ) + diagOfs () = 2 * j := by simp [diagOfs]
  have ha' : (2 * (N 0 : ℤ) + 2) * (2 * (j : ℤ)) ≤ 2 * (a : ℤ) :=
    le_of_eq (by rw [ha]; push_cast; ring)
  have hb' : (b : ℤ) = (2 * (N 1 : ℤ) + 2) * j := by rw [hb]; push_cast; ring
  have hc' : (2 * (N 2 : ℤ) + 2) * (2 * (j : ℤ)) ≤ ((2 * m : ℕ) : ℤ) :=
    le_of_eq (by rw [hm]; push_cast; ring)
  have ho : (![-2, 2, -1] : Fin 3 → ℤ) 1 =
      2 * planeHeight hS (planeCylinderHom S (Pi.single 0 1)) := by
    rw [hx₀]; norm_num
  have hfold := norm_chamberFunctional_diagTorus_diagPlus_pow_le_pauli_shift hSec hS hfin r w ρ M
    hj' rfl hH hoH hHo ha' hb' hc' (planeCylinderHom S (Pi.single 0 1)) hx₀ ho 1 1 hw hρ hF
  have ha'' : a = (fun i ↦ N i + 1) 0 * (2 * (![j, j, 2 * j] : Fin 3 → ℕ) 0) := ha
  have hb'' : b = (fun i ↦ N i + 1) 1 * (2 * (![j, j, 2 * j] : Fin 3 → ℕ) 1) := hb
  have hm'' : m = (fun i ↦ N i + 1) 2 * (![j, j, 2 * j] : Fin 3 → ℕ) 2 := hm
  have hF'' : ∀ κ : (∀ i, Fin (2 * (fun i ↦ N i + 1) i)), F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![-2, 2, -1] (2 * ((2 * j : ℕ) : ℤ)) fun i ↦ ((κ i : ℕ) : ℤ)) :=
    fun κ ↦ by
      have e : ((2 * j : ℕ) : ℤ) = 2 * (j : ℤ) := by push_cast; ring
      rw [e]
      exact hF κ
  have hnn (κ : ∀ μ, Fin (2 * N μ + 2)) :=
    chamberFunctional_diagTorus_translate_prod_cellMove_slabCopy_nonneg_of_admissible a b m
      ![j, j, 2 * j] (fun i ↦ N i + 1) r isHermitian_fromBlocks_pauli
      (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha'' hb'' hm'' (H := 2 * j) rfl rfl rfl
      hw hρ M Fact.out hF'' (fun κ u ↦ ⟨quotRead (QuotientAddGroup.mk'
      (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
    (fun _ _ ↦ rfl) κ
  refine Complex.ofReal_le_prod_cpow_one_div_of_pow_le (norm_nonneg _) hnn
    (by omega : 2 * N 1 + 2 ≠ 0) ?_
  refine hfold.trans ((Finset.prod_le_prod₀ (fun n _ ↦ norm_nonneg _) fun n _ ↦ ?_).trans_eq
    (Fin.prod_prod_update_eq_prod_pow (L := fun μ ↦ 2 * N μ + 2) 1 _))
  simp only [plusCopy_eq_slabCopy hSec hS r isHermitian_fromBlocks_pauli
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) (g := j)
    (v := ((j : ℕ) : ℤ) • planeCylinderHom S diagPlusNormal) rfl]
  exact Complex.le_prod_rpow_re_of_ofReal_le_prod_cpow (fun κ'' ↦ hnn _)
    (norm_chamberFunctional_diagTorus_plusArray_le a b m ![j, j, 2 * j] (fun i ↦ N i + 1) r
      isHermitian_fromBlocks_pauli (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) ha'' hb'' hm''
      (H := 2 * j) rfl rfl rfl hw hρ M Fact.out hF'' (fun κ u ↦ ⟨quotRead (QuotientAddGroup.mk'
        (diagTorus a b ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩)
      (fun _ _ ↦ rfl) n)

end PlusChessboard

/-! ### `eq:slab-chessboard-diagonal` at the source torus `D'(n/2, n, n)` -/

section PlusSource

open MeasureTheory.GibbsMeasure (slabCopy cellMove)
open Matrix (fromBlocks fromBlocks_neg_anticomm pauli pauli_mul_add_pauli_mul)

open Classical in
open scoped ComplexOrder in
/-- **[QED3, eq:slab-chessboard-diagonal] at `𝕋 = D'(n/2, n, n)`** (QED3.tex 31a47c5 L2068–2072,
proof L2081–2084, L2140–2143; `γ_μ = diag(σ_μ, -σ_μ)`, L744): for `n = 2m ∈ 2hℤ`,
`m = (k + 1) h`, of even height width `h = 2j ≥ 4` (so `n ≥ 8`), the cells `Q_κ` of the diagonal
frame with the offsets `o = (-1, 1, -1/2)` and width `h`, represented by
`0 ≤ κ₁ < n/h`, `0 ≤ κ₂ < 2n/h`, `0 ≤ κ₃ < n/h` (L2066–2067), and `G_κ = ι F_κ`,
`F_κ ∈ 𝒜(Q_κ)`,

  `|Z_{D'(n/2, n, n)}[∏_κ G_κ]| ≤ ∏_κ ‖G_κ‖_{D(n/2, n, n)}`.

`norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy` with its hypotheses witnessed at
`D(m, 2m, 2m)`: the section `planeSection D (e₀ + e₁)` (`mem_planeSection`), the finite fibres of
its heights (`finite_planeHeight_preimage`). NOT the source statement in the cells (one offset
`o = (-1, 1, -1/2)`, even `h ≥ 4`; `h = 2` is
`norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy_of_pos`; odd `h ≥ 3` is
`norm_chamberFunctional_diagTorusPrime_le_prod_wallCopy`; the other admissible offsets and `h = 1`
owed). The cubic companion is in
`DiagonalMinusChessboard`. -/
theorem norm_chamberFunctional_diagTorusPrime_le_prod_slabCopy {m j k : ℕ} (hj : 1 < j)
    (hm : m = (k + 1) * (2 * j)) [NeZero m]
    [Fintype ((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))] (r : ℝ)
    [Fact (0 < r)]
    [LinearOrder ((PlaneCylinder (planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
      ((2 * m : ℕ) : ℤ)) diagPlusNormal) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
      SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (((Fin 3 → ℤ) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))]
    {w : Fin 4 → ℝ} {ρ : ℝ} (hw : ∀ i, 0 ≤ w i) (hρ : |ρ| ≤ 1) (M : ℝ)
    {F : (∀ μ, Fin (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) μ + 2)) →
      (CubicalCell (Fin 3 → ℤ) (Fin 3) 1 → ℝ) → ExteriorAlgebra ℂ (CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ)}
    (hF : ∀ κ, F κ ∈ admissible (Fin 2 ⊕ Fin 2) r ⊥
      (realCell diagFrame ![-2, 2, -1] (2 * (2 * (j : ℤ))) fun μ ↦ ((κ μ : ℕ) : ℤ))) :
    ((‖chamberFunctional (QuotientAddGroup.mk'
          (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
        (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
        (diagTorusBackground m (2 * m) (2 * m) 1 0 1) r
        (fun u ↦ ((∏ κ, ⟨quotRead (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))) r (F κ) u,
          quotRead_mem_even (hF κ) _ _⟩ : CliffordAlgebra.even (0 : QuadraticForm ℂ
            (((((Fin 3 → ℤ) ⧸ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)) ×
              SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ))) :
            ExteriorAlgebra ℂ _))‖ : ℝ) : ℂ) ≤
      ∏ κ, chamberFunctional (QuotientAddGroup.mk'
            (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ)))
          (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M
          (pullbackLinkField (LatticeIsometry.translate
            (fun μ ↦ QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (Pi.single μ 1))
            (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
              (-(Pi.single 1 1 : Fin 3 → ℤ))))
            (diagTorusBackground m (2 * m) (2 * m) 1 1 1)) r (fun q ↦ ((∏ κ', cellMove
          (fun c u u' x ↦
            (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
              ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ)))).symm
            (slabCopy (diagTorusFrameShift m (2 * m) m ![j, j, 2 * j] (Fin 2 ⊕ Fin 2) r c)
              (diagTorusFrameReflect m (2 * m) m (Fin 2 ⊕ Fin 2) r isHermitian_fromBlocks_pauli
                (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul) c) u u'
              (shiftAut (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
                ((2 * m : ℕ) : ℤ)) (-(Pi.single 1 1 : Fin 3 → ℤ))) x))) κ
          (fun u ↦ ⟨quotRead (QuotientAddGroup.mk' (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ)
            ((2 * m : ℕ) : ℤ))) r (F κ) u, quotRead_mem_even (hF κ) _ _⟩) κ') q : _)) ^
          (1 / ((∏ i, (2 * (![k, 2 * k + 1, k] : Fin 3 → ℕ) i + 2) : ℕ) : ℂ)) := by
  have hSec : ∀ v, v ∈ planeSection (diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ))
      diagPlusNormal ↔ v ∈ diagTorus (m : ℤ) ((2 * m : ℕ) : ℤ) ((2 * m : ℕ) : ℤ) ∧
        diagPlusNormal ⬝ᵥ v = 0 := fun _ ↦ mem_planeSection
  exact norm_chamberFunctional_diagTorus_diagPlus_le_prod_slabCopy hSec
    (dotProduct_eq_zero_of_isSection hSec)
    (finite_planeHeight_preimage diagPlusNormal_dvd_two hSec) r hj (N := ![k, 2 * k + 1, k])
    (by exact hm)
    (by rw [hm]; change 2 * ((k + 1) * (2 * j)) = (2 * k + 1 + 1) * (2 * j); ring)
    (by exact hm) hw hρ M hF

end PlusSource

end AbelianGauge
