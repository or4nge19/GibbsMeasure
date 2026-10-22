/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorReflectionPositivity
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorInvariance
public import GibbsMeasure.Specification.RandomField.CompatibleTori

/-!
# The diagonal mirrors of the split tori

A lattice `Γ ≤ ℤⁿ⁺¹` is split along `e_τ - e_σ` with half period `m` if `m (e_τ - e_σ) ∈ Γ` and
`2m ∣ γ_τ - γ_σ` on `Γ`. Its diagonal mirrors `x_τ - x_σ = k` carry height data
(`AffineSignedPerm.MirrorHeight.diagonalOf`, `Model/AbelianGauge/ChamberMirrorDiagonal`): normal
`e_τ - e_σ`, half period `m` and height `x_τ - x_σ - k mod 2m`, on the photon split reflection
`CubicalCochain.SplitReflection.diagonal`.
Hence the law `chamberLaw` with background `τ₀ · seam` is reflection positive and invariant at
these mirrors (`isReflectionPositiveOn_chamberLaw_diagonalOf`,
`measurePreserving_chamberLaw_diagonalOf`). The split torus `diagSplitLattice τ σ m` is the case
`MirrorHeight.diagonal = diagonalOf` (`diagonal_eq_diagonalOf`), and the rectangular diagonal
torus `D(a, b, c)` (`CubicalCochain.diagTorus`, periods `a e₋, b e₊, c e₃`; the companion tori
`D(m/2, m, m)` of LPM1 §10) is split along `e₋` with half period `a`.

On `D(a, b, c)` the background taken for the fermion boundary character `χ(a e₋) = (-1)^{ea}`,
`χ(b e₊) = (-1)^{eb}`, `χ(c e₃) = (-1)^{ec}` is `diagTorusBackground a b c ea eb ec`: the product
of the seams `-1` on the links crossing the levels `-1 → 0` of `x₀ - x₁ mod 2a`,
`x₀ + x₁ mod 2b` and `x₂ mod c` (`LatticeGauge.diagCoordSeam`, `LatticeGauge.antidiagCoordSeam`,
`LatticeGauge.axisCoordSeam`), to the powers `ea`, `eb`, `ec`. The antiperiodic torus is
`ea = eb = ec = 1`. The diagonal seam is the seam of every diagonal mirror up to a gauge
transformation (`MirrorHeight.exists_diagCoordSeam_eq_seam_mul_gaugeLinkField`), so the
background is the background with `ea` lowered by one times the seam of the mirror, up to a gauge
transformation; for `ea` even the background is invariant under the diagonal reflection, which
cuts no link. Hence a character with `ea` odd is admissible at the `ℓ₋` mirrors: reflection
positivity and invariance of its law (`isReflectionPositiveOn_chamberLaw_diagTorusBackground`,
`measurePreserving_chamberLaw_diagTorusBackground`).

## Main definitions

* `LatticeGauge.axisCoord`: the coordinate `x_μ mod m` of `ℤᵈ ⧸ Γ`.
* `LatticeGauge.diagCoordSeam`, `LatticeGauge.antidiagCoordSeam`, `LatticeGauge.axisCoordSeam`:
  the seams of the levels `-1 → 0` of `diagCoord`, `antidiagCoord` and `axisCoord`.
* `AbelianGauge.diagTorusBackground`: their product on `D(a, b, c)`.

## References

* LPM1 (QED₃ infinite-lattice reflection positivity), §§3.3, 10, Proposition
  `thm:reg-adapted-positivity`.
-/

@[expose] public section

open MeasureTheory CubicalCochain CubicalCell LatticeGauge AffineSignedPerm

namespace AffineSignedPerm.MirrorHeight

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)}

open Classical in
theorem diagonalOf_photon (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) :
    (diagonalOf hτσ m hmem hdvd k).photon = SplitReflection.diagonal hτσ hmem hdvd k := by
  rfl

open Classical in
/-- The diagonal mirror of the split torus is the case `Γ = diagSplitLattice τ σ m`. -/
theorem diagonal_eq_diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m] (k : ℤ) :
    diagonal hτσ m k = diagonalOf hτσ m (smul_single_sub_single_mem_diagSplitLattice hτσ m)
      (dvd_sub_of_mem_diagSplitLattice m) k := by
  rfl

open Classical in
/-- The diagonal mirror cuts no link. -/
theorem not_mem_cut_diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ)
    (b : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1) :
    b ∉ (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection.cut 1 := by
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective b
  intro h
  have h' := (LatticeReflection.mem_diagonal_cut_iff hτσ _).1 h
  simp only [linkEquiv_apply, Set.powersetCard.val_ofCard, Finset.mem_singleton] at h'
  exact hτσ (h'.2.1.trans h'.2.2.symm)

variable {s : Type*} [Fintype s] [DecidableEq s] {σ' : Fin (n + 1) → Matrix s s ℂ}
  {w : Fin (n + 2) → ℝ} {ρ : ℝ} {r : ℝ}

open Classical in
/-- **Reflection positivity at the diagonal mirror `x_τ - x_σ = k` of a split lattice**: for a
background `τ₀` invariant under the reflection, the field strength of `chamberLaw` with background
`τ₀ · seam` is reflection positive on the observables of the upper cells. -/
theorem isReflectionPositiveOn_chamberLaw_diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
    (hσ : ∀ μ, (σ' μ).IsHermitian)
    (hσσ : ∀ μ ν, σ' μ * σ' ν + σ' ν * σ' μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' Γ) σ' w ρ M
        (τ₀ * (diagonalOf hτσ m hmem hdvd k).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      (pullback (R := ℝ) (diagRefl τ σ k fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
        (Equiv.swap τ σ) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin (n + 1) → Fin (n + 1) → ℤ))
        2)
      (diagonalUpperCells τ σ k hdvd 2) :=
  ((diagonalOf hτσ m hmem hdvd k).toChamberMirror
    |>.isReflectionPositiveOn_map_fieldStrength_chamberLaw hσ hσσ hw hρ M hτ₀
      (fun b hb ↦ (not_mem_cut_diagonalOf hτσ m hmem hdvd k b hb).elim) hr).mono
    Set.subset_union_left

open Classical in
/-- **Invariance at the diagonal mirror `x_τ - x_σ = k` of a split lattice.** -/
theorem measurePreserving_chamberLaw_diagonalOf (hτσ : τ ≠ σ) (m : ℕ) [NeZero m]
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ) [Fintype ((Fin (n + 1) → ℤ) ⧸ Γ)]
    (hσ : ∀ μ, (σ' μ).IsHermitian)
    (hσσ : ∀ μ ν, σ' μ * σ' ν + σ' ν * σ' μ = if μ = ν then 2 else 0) (M : ℝ)
    {τ₀ : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle}
    (hτ₀ : reflectLinkField (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection τ₀ = τ₀)
    (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (diagRefl τ σ k fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h)
        (Equiv.swap τ σ) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin (n + 1) → Fin (n + 1) → ℤ))
        2)
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' Γ) σ' w ρ M
        (τ₀ * (diagonalOf hτσ m hmem hdvd k).seam) r).map (AbelianGauge.fieldStrength _ r 1))
      ((AbelianGauge.chamberLaw (QuotientAddGroup.mk' Γ) σ' w ρ M
        (τ₀ * (diagonalOf hτσ m hmem hdvd k).seam) r).map (AbelianGauge.fieldStrength _ r 1)) :=
  (diagonalOf hτσ m hmem hdvd k).measurePreserving_pullback_map_fieldStrength_chamberLaw hσ hσσ w
    ρ M hτ₀ hr

end AffineSignedPerm.MirrorHeight

/-! ### Coordinates and level seams of a quotient lattice -/

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ μ : Fin d} {m : ℕ}

/-- The coordinate `x_μ` of `ℤᵈ ⧸ Γ` modulo `m`, defined when `m` divides `γ_μ` on `Γ`. -/
def axisCoord (μ : Fin d) {m : ℕ} (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (x : (Fin d → ℤ) ⧸ Γ) :
    ZMod m :=
  QuotientAddGroup.lift Γ ((Int.castAddHom (ZMod m)).comp (Pi.evalAddMonoidHom (fun _ ↦ ℤ) μ))
    (fun γ hγ ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, Int.coe_castAddHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hΓ γ hγ) x

/-- The coordinate of the class of `y` is `y_μ mod m`. -/
theorem axisCoord_mk {hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ} (y : Fin d → ℤ) :
    axisCoord μ hΓ y = ((y μ : ℤ) : ZMod m) := by
  simp [axisCoord]

/-- The diagonal coordinate with offset `k` is the one with offset `0` minus `k`. -/
theorem diagCoord_eq_diagCoord_zero_sub {k : ℤ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hdvd x = diagCoord τ σ 0 hdvd x - k := by
  simp [diagCoord]

variable {k : ℤ} {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}

/-- The diagonal reflection preserves the antidiagonal coordinate. -/
theorem antidiagCoord_diagRefl {j : ℤ} {hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ} (hτσ : τ ≠ σ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    antidiagCoord τ σ j hadd (diagRefl τ σ k hswap x) = antidiagCoord τ σ j hadd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [diagRefl_mk, antidiagCoord_mk, antidiagCoord_mk]
    simp [hτσ, hτσ.symm]
    ring

/-- The diagonal reflection preserves the coordinates transverse to the exchanged ones. -/
theorem axisCoord_diagRefl {hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ} (hμτ : μ ≠ τ) (hμσ : μ ≠ σ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    axisCoord μ hΓ (diagRefl τ σ k hswap x) = axisCoord μ hΓ x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [diagRefl_mk, axisCoord_mk, axisCoord_mk]
    simp [Equiv.swap_apply_of_ne_of_ne hμτ hμσ, hμτ, hμσ]

/-- **The diagonal seam**: `-1` on the links crossing the level `-1 → 0` of `x_τ - x_σ mod 2m`,
i.e. on the `τ`-links from `x_τ - x_σ ≡ -1` and the `σ`-links from `x_τ - x_σ ≡ 0`. -/
noncomputable def diagCoordSeam (τ σ : Fin d) {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (l : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) 1) : Circle :=
  if ((linkEquiv.symm l).2 = τ ∧ diagCoord τ σ 0 hdvd (linkEquiv.symm l).1 = -1) ∨
      ((linkEquiv.symm l).2 = σ ∧ diagCoord τ σ 0 hdvd (linkEquiv.symm l).1 = 0) then -1 else 1

/-- **The antidiagonal seam**: `-1` on the links crossing the level `-1 → 0` of
`x_τ + x_σ mod 2m`, i.e. on the `τ`- and `σ`-links from `x_τ + x_σ ≡ -1`. -/
noncomputable def antidiagCoordSeam (τ σ : Fin d) {m : ℕ}
    (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) (l : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) 1) :
    Circle :=
  if ((linkEquiv.symm l).2 = τ ∨ (linkEquiv.symm l).2 = σ) ∧
      antidiagCoord τ σ 0 hadd (linkEquiv.symm l).1 = -1 then -1 else 1

/-- **The coordinate seam**: `-1` on the links crossing the level `-1 → 0` of `x_μ mod m`, i.e.
on the `μ`-links from `x_μ ≡ -1`. -/
noncomputable def axisCoordSeam (μ : Fin d) {m : ℕ} (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ)
    (l : CubicalCell ((Fin d → ℤ) ⧸ Γ) (Fin d) 1) : Circle :=
  if (linkEquiv.symm l).2 = μ ∧ axisCoord μ hΓ (linkEquiv.symm l).1 = -1 then -1 else 1

/-- The diagonal seam on the link `x → x + e_ν`. -/
theorem diagCoordSeam_linkEquiv (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) (ν : Fin d) :
    diagCoordSeam τ σ hdvd (linkEquiv (x, ν)) =
      if (ν = τ ∧ diagCoord τ σ 0 hdvd x = -1) ∨ (ν = σ ∧ diagCoord τ σ 0 hdvd x = 0) then -1
      else 1 := by
  rw [diagCoordSeam, Equiv.symm_apply_apply]

/-- The antidiagonal seam on the link `x → x + e_ν`. -/
theorem antidiagCoordSeam_linkEquiv (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) (ν : Fin d) :
    antidiagCoordSeam τ σ hadd (linkEquiv (x, ν)) =
      if (ν = τ ∨ ν = σ) ∧ antidiagCoord τ σ 0 hadd x = -1 then -1 else 1 := by
  rw [antidiagCoordSeam, Equiv.symm_apply_apply]

/-- The coordinate seam on the link `x → x + e_ν`. -/
theorem axisCoordSeam_linkEquiv (hΓ : ∀ γ ∈ Γ, (m : ℤ) ∣ γ μ) (x : (Fin d → ℤ) ⧸ Γ)
    (ν : Fin d) :
    axisCoordSeam μ hΓ (linkEquiv (x, ν)) =
      if ν = μ ∧ axisCoord μ hΓ x = -1 then -1 else 1 := by
  rw [axisCoordSeam, Equiv.symm_apply_apply]

/-- The diagonal seam is `± 1`, so its even powers are trivial. -/
theorem diagCoordSeam_zpow_of_even (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {e : ℤ}
    (he : Even e) : diagCoordSeam τ σ hdvd ^ e = 1 := by
  funext l
  rw [Pi.pow_apply, diagCoordSeam, Pi.one_apply]
  split_ifs
  · exact he.neg_one_zpow
  · exact one_zpow e

end LatticeGauge

/-! ### Reflected link fields at the diagonal mirrors -/

namespace AffineSignedPerm

/-- The reflected link field of a power is the power of the reflected link field. -/
theorem reflectLinkField_zpow {n : ℕ} {X : Type*} [AddCommGroup X]
    {p : (Fin (n + 1) → ℤ) →+ X} (θ : LatticeReflection fun μ ↦ p (Pi.single μ 1))
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (j : ℤ) :
    reflectLinkField θ (u ^ j) = reflectLinkField θ u ^ j := by
  funext b
  simp only [reflectLinkField, Pi.pow_apply]
  rw [← zpow_mul, ← zpow_mul, mul_comm]

namespace MirrorHeight

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)} (hτσ : τ ≠ σ) (m : ℕ)
  [NeZero m] (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin (n + 1) → ℤ) ∈ Γ)
  (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (k : ℤ)

open Classical in
@[simp]
theorem diagonalOf_normal :
    (diagonalOf hτσ m hmem hdvd k).normal = Pi.single τ 1 + Pi.single σ (-1) :=
  rfl

open Classical in
@[simp]
theorem diagonalOf_period : (diagonalOf hτσ m hmem hdvd k).period = m :=
  rfl

open Classical in
@[simp]
theorem diagonalOf_height (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (diagonalOf hτσ m hmem hdvd k).height x = diagCoord τ σ k hdvd x :=
  rfl

open Classical in
/-- The seam of the diagonal mirror on a `τ`-link: `-1` exactly on the links starting at height
`m`. -/
theorem diagonalOf_seam_linkEquiv_left (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (diagonalOf hτσ m hmem hdvd k).seam (linkEquiv (x, τ)) =
      if diagCoord τ σ k hdvd x = m then -1 else 1 := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  have hs : (linkEquiv (x, τ) : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1).site =
      x := rfl
  have hx := (diagCoord τ σ k hdvd x).val_lt
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs, diagonalOf_height, diagonalOf_normal, diagonalOf_period,
    dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero, one_mul,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ, add_zero,
    ZMod.eq_natCast_iff_val_eq hm]
  split_ifs <;> first | rfl | omega

open Classical in
/-- The seam of the diagonal mirror on a `σ`-link: `-1` exactly on the links ending at height
`m`. -/
theorem diagonalOf_seam_linkEquiv_right (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (diagonalOf hτσ m hmem hdvd k).seam (linkEquiv (x, σ)) =
      if diagCoord τ σ k hdvd x - 1 = m then -1 else 1 := by
  have hm : m < 2 * m := by have := NeZero.pos m; omega
  have hs : (linkEquiv (x, σ) : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1).site =
      x := rfl
  have hx := (diagCoord τ σ k hdvd x).val_lt
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs, diagonalOf_height, diagonalOf_normal, diagonalOf_period,
    dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero, one_mul,
    Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ.symm, zero_add,
    ZMod.eq_natCast_iff_val_eq hm, ZMod.val_sub_one_eq_ite]
  split_ifs <;> first | rfl | omega

open Classical in
/-- The seam of the diagonal mirror is trivial on the links transverse to the normal. -/
theorem diagonalOf_seam_linkEquiv_of_ne {ν : Fin (n + 1)} (hντ : ν ≠ τ) (hνσ : ν ≠ σ)
    (x : (Fin (n + 1) → ℤ) ⧸ Γ) :
    (diagonalOf hτσ m hmem hdvd k).seam (linkEquiv (x, ν)) = 1 := by
  have hs : (linkEquiv (x, ν) : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1).site =
      x := rfl
  have hx := (diagCoord τ σ k hdvd x).val_lt
  rw [seam]
  simp only [Equiv.symm_apply_apply, hs, diagonalOf_height, diagonalOf_normal, diagonalOf_period,
    dotProduct_single_one_add_single_neg_one_self hτσ, Int.ediv_self two_ne_zero, one_mul,
    Pi.add_apply, Pi.single_eq_of_ne hντ, Pi.single_eq_of_ne hνσ, add_zero]
  split_ifs <;> first | rfl | omega

open Classical in
/-- The reflected link field at the diagonal mirror: the reflection reverses no link. -/
theorem reflectLinkField_diagonalOf_linkEquiv (u : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ)
    (Fin (n + 1)) 1 → Circle) (x : (Fin (n + 1) → ℤ) ⧸ Γ) (ν : Fin (n + 1)) :
    reflectLinkField (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection u
        (linkEquiv (x, ν)) =
      u (linkEquiv (diagRefl τ σ k (fun _ h ↦ comp_swap_mem_of_dvd hmem hdvd h) x,
        Equiv.swap τ σ ν)) := by
  have hs : (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection.sign ν = 1 := rfl
  rw [reflectLinkField_linkEquiv, hs, ite_eq_right (by decide), sub_zero, Units.val_one,
    zpow_one]
  rfl

open Classical in
/-- **The diagonal seam is the seam of every diagonal mirror up to a gauge transformation**, for
every half period `m` and offset `k`. (The proof takes the gauge `-1` on the sites with
`x_τ - x_σ mod 2m` in `{0, …, m + k}`, which moves the level `-1 → 0` of `x_τ - x_σ` to the level
`m → m + 1` of the height `x_τ - x_σ - k`.) -/
theorem exists_diagCoordSeam_eq_seam_mul_gaugeLinkField :
    ∃ g : (Fin (n + 1) → ℤ) ⧸ Γ → Circle,
      diagCoordSeam τ σ hdvd =
        (diagonalOf hτσ m hmem hdvd k).seam * gaugeLinkField (QuotientAddGroup.mk' Γ) g := by
  set Λ : ZMod (2 * m) := m + k with hΛ
  refine ⟨fun x ↦ if (diagCoord τ σ 0 hdvd x).val ≤ Λ.val then -1 else 1, ?_⟩
  have hΛv := Λ.val_lt
  have key : ∀ z : ZMod (2 * m), (if z = -1 then (-1 : Circle) else 1) =
      (if z = Λ then -1 else 1) * ((if z.val ≤ Λ.val then (-1 : Circle) else 1)⁻¹ *
        if (z + 1).val ≤ Λ.val then -1 else 1) := by
    intro z
    have hz := z.val_lt
    have h1 : z = -1 ↔ z.val + 1 = 2 * m := by
      rw [eq_neg_iff_add_eq_zero, ← ZMod.val_eq_zero, ZMod.val_add_one_eq_ite]
      split_ifs with h <;> simp [h]
    have h2 : z = Λ ↔ z.val = Λ.val := (ZMod.val_injective _).eq_iff.symm
    simp only [h1, h2, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  have key' : ∀ z : ZMod (2 * m), (if z = 0 then (-1 : Circle) else 1) =
      (if z - 1 = Λ then -1 else 1) * ((if z.val ≤ Λ.val then (-1 : Circle) else 1)⁻¹ *
        if (z - 1).val ≤ Λ.val then -1 else 1) := by
    intro z
    have hz := z.val_lt
    have h1 : z = 0 ↔ z.val = 0 := by rw [ZMod.val_eq_zero]
    have h2 : z - 1 = Λ ↔ (z - 1).val = Λ.val := (ZMod.val_injective _).eq_iff.symm
    simp only [h1, h2, ZMod.val_sub_one_eq_ite]
    split_ifs <;> first | omega | simp
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [Pi.mul_apply, gaugeLinkField_linkEquiv, diagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply]
  rcases eq_or_ne ν τ with rfl | hντ
  · rw [diagonalOf_seam_linkEquiv_left, diagCoord_add_single_left hτσ,
      diagCoord_eq_diagCoord_zero_sub hdvd x (k := k)]
    simp only [true_and, hτσ, false_and, or_false,
      sub_eq_iff_eq_add (b := (k : ZMod (2 * m)))]
    exact key _
  rcases eq_or_ne ν σ with rfl | hνσ
  · rw [diagonalOf_seam_linkEquiv_right, diagCoord_add_single_right hτσ,
      diagCoord_eq_diagCoord_zero_sub hdvd x (k := k),
      sub_right_comm _ (k : ZMod (2 * m)) (1 : ZMod (2 * m))]
    simp only [true_and, hντ, false_and, false_or,
      sub_eq_iff_eq_add (b := (k : ZMod (2 * m)))]
    exact key' _
  · rw [diagonalOf_seam_linkEquiv_of_ne hτσ m hmem hdvd k hντ hνσ,
      diagCoord_add_single_of_ne hντ hνσ, one_mul, inv_mul_cancel]
    simp [hντ, hνσ]

open Classical in
/-- The diagonal reflection preserves the antidiagonal seam. -/
theorem reflectLinkField_antidiagCoordSeam_diagonalOf {m' : ℕ}
    (hadd : ∀ γ ∈ Γ, (2 * m' : ℤ) ∣ γ τ + γ σ) :
    reflectLinkField (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection
      (antidiagCoordSeam τ σ hadd) = antidiagCoordSeam τ σ hadd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [reflectLinkField_diagonalOf_linkEquiv, antidiagCoordSeam_linkEquiv,
    antidiagCoordSeam_linkEquiv, antidiagCoord_diagRefl hτσ]
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left, Equiv.swap_apply_right, or_comm]

open Classical in
/-- The diagonal reflection preserves the seam of a transverse coordinate. -/
theorem reflectLinkField_axisCoordSeam_diagonalOf {μ : Fin (n + 1)} (hμτ : μ ≠ τ) (hμσ : μ ≠ σ)
    {c : ℕ} (hΓ : ∀ γ ∈ Γ, (c : ℤ) ∣ γ μ) :
    reflectLinkField (diagonalOf hτσ m hmem hdvd k).photon.toLatticeReflection
      (axisCoordSeam μ hΓ) = axisCoordSeam μ hΓ := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [reflectLinkField_diagonalOf_linkEquiv, axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv,
    axisCoord_diagRefl hμτ hμσ]
  simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_of_ne_of_ne hμτ hμσ]

end MirrorHeight

end AffineSignedPerm

/-! ### The rectangular diagonal torus `D(a, b, c)` -/

namespace AbelianGauge

open AffineSignedPerm.MirrorHeight

variable (a b c : ℕ)

/-- `a (e₀ - e₁)` is a period of `D(a, b, c)`. -/
theorem smul_diagonal_mem_diagTorus :
    (a : ℤ) • (Pi.single 0 1 - Pi.single 1 1 : Fin 3 → ℤ) ∈ diagTorus a b c :=
  smul_diagonalNormal_mem_diagTorus _ _ _

/-- `2a ∣ γ₀ - γ₁` on `D(a, b, c)`. -/
theorem dvd_sub_of_mem_diagTorus : ∀ γ ∈ diagTorus a b c, (2 * a : ℤ) ∣ γ 0 - γ 1 :=
  fun _ h ↦ (mem_diagTorus.1 h).1

/-- `2b ∣ γ₀ + γ₁` on `D(a, b, c)`. -/
theorem dvd_add_of_mem_diagTorus : ∀ γ ∈ diagTorus a b c, (2 * b : ℤ) ∣ γ 0 + γ 1 :=
  fun _ h ↦ (mem_diagTorus.1 h).2.1

/-- `c ∣ γ₂` on `D(a, b, c)`. -/
theorem dvd_two_of_mem_diagTorus : ∀ γ ∈ diagTorus a b c, (c : ℤ) ∣ γ 2 :=
  fun _ h ↦ (mem_diagTorus.1 h).2.2

/-- **The seam background of `D(a, b, c)` with exponents `ea`, `eb`, `ec`**, the background taken
for the boundary character `χ(a e₋) = (-1)^{ea}`, `χ(b e₊) = (-1)^{eb}`, `χ(c e₃) = (-1)^{ec}`:
the seams of `x₀ - x₁ mod 2a`, `x₀ + x₁ mod 2b` and `x₂ mod c` (`-1` on the links crossing their
levels `-1 → 0`), to the powers `ea`, `eb`, `ec`. -/
noncomputable def diagTorusBackground (ea eb ec : ℤ) :
    CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b c) (Fin 3) 1 → Circle :=
  diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c) ^ ea *
    antidiagCoordSeam 0 1 (dvd_add_of_mem_diagTorus a b c) ^ eb *
      axisCoordSeam 2 (dvd_two_of_mem_diagTorus a b c) ^ ec

variable [NeZero a]

open Classical in
/-- **A character odd on `a e₋` is admissible at the `ℓ₋` mirrors**: its background is the
background with `ea` lowered by one times the seam of the mirror `x₀ - x₁ = k`, up to a gauge
transformation. (The identity holds for every `ea`.) -/
theorem exists_diagTorusBackground_eq_mul_seam (k : ℤ) (ea eb ec : ℤ) :
    ∃ g : (Fin 3 → ℤ) ⧸ diagTorus a b c → Circle,
      diagTorusBackground a b c ea eb ec =
        diagTorusBackground a b c (ea - 1) eb ec *
          (diagonalOf (τ := 0) (σ := 1) (by decide) a (smul_diagonal_mem_diagTorus a b c)
            (dvd_sub_of_mem_diagTorus a b c) k).seam *
          gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c)) g := by
  obtain ⟨g, hg⟩ := exists_diagCoordSeam_eq_seam_mul_gaugeLinkField (τ := 0) (σ := 1)
    (by decide) a (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) k
  refine ⟨g, ?_⟩
  have h : diagTorusBackground a b c ea eb ec = diagTorusBackground a b c (ea - 1) eb ec *
      diagCoordSeam 0 1 (dvd_sub_of_mem_diagTorus a b c) := by
    simp only [diagTorusBackground]
    rw [mul_right_comm _ _ (diagCoordSeam _ _ _), mul_right_comm _ _ (diagCoordSeam _ _ _),
      ← zpow_add_one, sub_add_cancel]
  rw [h, hg, mul_assoc]

open Classical in
/-- A background even on `a e₋` is invariant under the reflection in `x₀ - x₁ = k`. -/
theorem reflectLinkField_diagTorusBackground (k : ℤ) (ea eb ec : ℤ) (hea : Even ea) :
    reflectLinkField (diagonalOf (τ := 0) (σ := 1) (by decide) a
        (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c)
          k).photon.toLatticeReflection
      (diagTorusBackground a b c ea eb ec) = diagTorusBackground a b c ea eb ec := by
  simp only [diagTorusBackground]
  rw [diagCoordSeam_zpow_of_even _ hea, one_mul, reflectLinkField_mul, reflectLinkField_zpow,
    reflectLinkField_zpow, reflectLinkField_antidiagCoordSeam_diagonalOf,
    reflectLinkField_axisCoordSeam_diagonalOf _ _ _ _ _ (by decide) (by decide)]

variable {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ}
  {w : Fin 4 → ℝ} {ρ : ℝ} {r : ℝ}

open Classical in
/-- **Reflection positivity at the `ℓ₋` mirrors `x₀ - x₁ = k` of `D(a, b, c)` of the law of a
boundary character** odd on `a e₋` (e.g. the antiperiodic torus, `ea = eb = ec = 1`). -/
theorem isReflectionPositiveOn_chamberLaw_diagTorusBackground (k : ℤ) (ea eb ec : ℤ)
    (hea : Odd ea) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (hw : ∀ i, 0 ≤ w i)
    (hρ : |ρ| ≤ 1) (M : ℝ) (hr : 0 < r) :
    RandomField.IsReflectionPositiveOn
      ((chamberLaw (QuotientAddGroup.mk' (diagTorus a b c)) σ w ρ M
        (diagTorusBackground a b c ea eb ec) r).map (fieldStrength _ r 1))
      (pullback (R := ℝ) (diagRefl 0 1 k fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) h)
        (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2)
      (diagonalUpperCells 0 1 k (dvd_sub_of_mem_diagTorus a b c) 2) := by
  obtain ⟨g, hg⟩ := exists_diagTorusBackground_eq_mul_seam a b c k ea eb ec
  rw [hg, chamberLaw_mul_gaugeLinkField]
  exact isReflectionPositiveOn_chamberLaw_diagonalOf (by decide) a _ _ k hσ hσσ hw hρ M
    (reflectLinkField_diagTorusBackground a b c k (ea - 1) eb ec (hea.sub_odd odd_one)) hr

open Classical in
/-- **Invariance at the `ℓ₋` mirrors of `D(a, b, c)` of the law of a boundary character** odd on
`a e₋`. -/
theorem measurePreserving_chamberLaw_diagTorusBackground (k : ℤ) (ea eb ec : ℤ)
    (hea : Odd ea) [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b c)] (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) (M : ℝ) (hr : 0 < r) :
    MeasurePreserving
      (pullback (R := ℝ) (diagRefl 0 1 k fun _ h ↦ comp_swap_mem_of_dvd
          (smul_diagonal_mem_diagTorus a b c) (dvd_sub_of_mem_diagTorus a b c) h)
        (Equiv.swap 0 1) 1 (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin 3 → Fin 3 → ℤ)) 2)
      ((chamberLaw (QuotientAddGroup.mk' (diagTorus a b c)) σ w ρ M
        (diagTorusBackground a b c ea eb ec) r).map (fieldStrength _ r 1))
      ((chamberLaw (QuotientAddGroup.mk' (diagTorus a b c)) σ w ρ M
        (diagTorusBackground a b c ea eb ec) r).map (fieldStrength _ r 1)) := by
  obtain ⟨g, hg⟩ := exists_diagTorusBackground_eq_mul_seam a b c k ea eb ec
  rw [hg, chamberLaw_mul_gaugeLinkField]
  exact measurePreserving_chamberLaw_diagonalOf (by decide) a _ _ k hσ hσσ M
    (reflectLinkField_diagTorusBackground a b c k (ea - 1) eb ec (hea.sub_odd odd_one)) hr

end AbelianGauge
