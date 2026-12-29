/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import GibbsMeasure.Mathlib.LinearAlgebra.UnitaryGroup
public import GibbsMeasure.Mathlib.Data.ZMod.Neg
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Pi

/-!
# Tori split along a diagonal

The torus `ℤᵈ ⧸ Γ` of a sublattice `Γ`, with the links `⟨x, μ⟩ : x → x + e_μ`, the plaquettes
`⟨x, μ < ν⟩` and the holonomy of `LatticeGauge.Basic` at the unit steps
`e_μ = Pi.single μ 1 mod Γ` (`QuotientAddGroup.mk ∘ (Pi.single · 1)`). The reflection
`R x = x ∘ swap τ σ + k (e_τ - e_σ)` across `x_τ - x_σ = k` acts on it when `Γ` is split along
`e_τ - e_σ` with period `m`: `m (e_τ - e_σ) ∈ Γ` and `2m ∣ γ_τ - γ_σ` on `Γ`, e.g.
`diagSplitLattice τ σ L`
`= ⟨L (e_τ ± e_σ), L e_ρ⟩` (`diagSplitLattice_eq_closure`), stable under the swap of `τ` and `σ`
(`comp_swap_mem_diagSplitLattice`). Then `c = x_τ - x_σ - k` is defined
mod `2m`, `R` negates it and moves `x` by `-c (e_τ - e_σ)`, so it fixes exactly the two planes
`c ≡ 0` and `c ≡ m` (`diagRefl_eq_self_iff`). The closed halves `c ∈ {0, …, m}` and
`-c ∈ {0, …, m}` are exchanged by `R`, cover the torus and meet in the two planes
(`mem_diagPosHalf_and_diagRefl_mem_iff`). A link moves `c` by `0` or `±1`, so none crosses
(`mem_diagPosLinks_or_diagLinkRefl_mem`), and for `1 < m` each moved link and plaquette lies in
exactly one closed half (`mem_diagPosLinks_iff_diagLinkRefl_not_mem`,
`mem_diagPosPlaquettes_iff_diagPlaquetteRefl_not_mem`). The linear part of `R` permutes
coordinates, so `R` maps `x → x + e_μ` onto `R x → R x + e_{swap μ}` with its orientation:
`U ↦ U ∘ diagLinkRefl` permutes the link variables and inverts none
(`squareHolonomy_comp_diagLinkRefl`). The fixed plaquettes are
the transverse and the `(τ, σ)`-plaquettes at fixed sites (`diagPlaquetteRefl_eq_self_iff`).

The cubic torus `(ℤ/N)ᵈ = ℤᵈ ⧸ Nℤᵈ` is split along no diagonal: no lattice is split along both
a coordinate axis and a diagonal (`not_forall_dvd_sub_of_smul_single_mem`).
-/

public section

open MeasureTheory Matrix

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} {k : ℤ} {m : ℕ}

/-! ### The diagonal reflection of `ℤᵈ ⧸ Γ` -/

section Sites

/-- A lattice split along `e_τ - e_σ` is stable under `x ↦ x ∘ swap τ σ`, which moves `γ` by
`-(γ_τ - γ_σ) (e_τ - e_σ)`, a multiple of `2m (e_τ - e_σ)`. -/
theorem comp_swap_mem_of_dvd (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) {γ : Fin d → ℤ} (hγ : γ ∈ Γ) :
    γ ∘ Equiv.swap τ σ ∈ Γ := by
  obtain ⟨j, hj⟩ := hdvd γ hγ
  have h : γ ∘ Equiv.swap τ σ = γ + (-2 * j) • ((m : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) := by
    ext i
    by_cases hτ : i = τ
    · subst hτ
      by_cases hσ : i = σ
      · subst hσ
        simp
      · simp [hσ]
        linarith
    · by_cases hσ : i = σ
      · subst hσ
        simp [hτ]
        linarith
      · simp [Equiv.swap_apply_of_ne_of_ne hτ hσ, hτ, hσ]
  rw [h]
  exact Γ.add_mem hγ (Γ.zsmul_mem hmem _)

/-- The reflection of `ℤᵈ ⧸ Γ` across the diagonal plane `x_τ - x_σ = k`,
`x ↦ x ∘ swap τ σ + k (e_τ - e_σ)`, for `Γ` stable under the transposition. Its linear part
permutes coordinates, so it maps unit steps to unit steps (`diagRefl_add_single`). -/
@[expose]
def diagRefl (τ σ : Fin d) (k : ℤ) (hΓ : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ) :
    (Fin d → ℤ) ⧸ Γ ≃ (Fin d → ℤ) ⧸ Γ :=
  Function.Involutive.toPerm (fun x ↦ QuotientAddGroup.map Γ Γ
      (LinearMap.funLeft ℤ ℤ (Equiv.swap τ σ)).toAddMonoidHom
        (fun γ hγ ↦ AddSubgroup.mem_comap.2 (hΓ γ hγ)) x +
      ((k • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ)) <| by
    intro x
    induction x using QuotientAddGroup.induction_on with
    | H y =>
      dsimp only
      rw [QuotientAddGroup.map_mk, ← QuotientAddGroup.mk_add, QuotientAddGroup.map_mk,
        ← QuotientAddGroup.mk_add]
      refine congrArg _ (funext fun i ↦ ?_)
      simp [LinearMap.funLeft_apply, Pi.single_apply, Equiv.swap_apply_def]
      split_ifs <;> simp_all [eq_comm]

variable {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}

theorem diagRefl_mk (y : Fin d → ℤ) :
    diagRefl τ σ k hswap y =
      ((y ∘ Equiv.swap τ σ + k • (Pi.single τ 1 - Pi.single σ 1) : Fin d → ℤ) :
        (Fin d → ℤ) ⧸ Γ) := by
  rw [QuotientAddGroup.mk_add]
  rfl

@[simp]
theorem diagRefl_diagRefl (x : (Fin d → ℤ) ⧸ Γ) :
    diagRefl τ σ k hswap (diagRefl τ σ k hswap x) = x :=
  (diagRefl τ σ k hswap).left_inv x

/-- `R` maps the step `e_μ` to the step `e_{swap μ}`, forward. -/
theorem diagRefl_add_single (x : (Fin d → ℤ) ⧸ Γ) (μ : Fin d) :
    diagRefl τ σ k hswap (x + (Pi.single μ 1 : Fin d → ℤ)) =
      diagRefl τ σ k hswap x + (Pi.single (Equiv.swap τ σ μ) 1 : Fin d → ℤ) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [← QuotientAddGroup.mk_add, diagRefl_mk, diagRefl_mk, ← QuotientAddGroup.mk_add]
    refine congrArg _ ?_
    rw [show (y + Pi.single μ 1) ∘ Equiv.swap τ σ =
      y ∘ Equiv.swap τ σ + (Pi.single μ 1 : Fin d → ℤ) ∘ Equiv.swap τ σ from rfl,
      Pi.single_comp_equiv, Equiv.symm_swap]
    abel

/-- The diagonal coordinate `x_τ - x_σ - k` of `ℤᵈ ⧸ Γ` modulo `2m`, defined when `2m` divides
`γ_τ - γ_σ` on `Γ`. `R` negates it (`diagCoord_diagRefl`) and a unit step moves it by `1` (`e_τ`),
`-1` (`e_σ`) or `0`. -/
@[expose]
def diagCoord (τ σ : Fin d) (k : ℤ) {m : ℕ} (hΓ : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ)
    (x : (Fin d → ℤ) ⧸ Γ) : ZMod (2 * m) :=
  QuotientAddGroup.lift Γ ((Int.castAddHom (ZMod (2 * m))).comp
    (Pi.evalAddMonoidHom (fun _ ↦ ℤ) τ - Pi.evalAddMonoidHom (fun _ ↦ ℤ) σ)) (fun γ hγ ↦ by
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, Int.coe_castAddHom,
        ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast hΓ γ hγ) x - k

variable {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}

theorem diagCoord_mk (y : Fin d → ℤ) :
    diagCoord τ σ k hdvd y = ((y τ - y σ - k : ℤ) : ZMod (2 * m)) := by
  simp [diagCoord]

theorem diagCoord_add_mk (x : (Fin d → ℤ) ⧸ Γ) (y : Fin d → ℤ) :
    diagCoord τ σ k hdvd (x + y) = diagCoord τ σ k hdvd x + ((y τ - y σ : ℤ) : ZMod (2 * m)) := by
  induction x using QuotientAddGroup.induction_on with
  | H z =>
    rw [← QuotientAddGroup.mk_add, diagCoord_mk, diagCoord_mk, Pi.add_apply, Pi.add_apply]
    push_cast
    ring

theorem diagCoord_add_single_left (hτσ : τ ≠ σ) (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hdvd (x + (Pi.single τ 1 : Fin d → ℤ)) = diagCoord τ σ k hdvd x + 1 := by
  simp [diagCoord_add_mk, hτσ.symm]

theorem diagCoord_add_single_right (hτσ : τ ≠ σ) (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hdvd (x + (Pi.single σ 1 : Fin d → ℤ)) = diagCoord τ σ k hdvd x - 1 := by
  simp [diagCoord_add_mk, hτσ, sub_eq_add_neg]

theorem diagCoord_add_single_of_ne {μ : Fin d} (hτ : μ ≠ τ) (hσ : μ ≠ σ)
    (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hdvd (x + (Pi.single μ 1 : Fin d → ℤ)) = diagCoord τ σ k hdvd x := by
  simp [diagCoord_add_mk, hτ.symm, hσ.symm]

theorem diagCoord_diagRefl (hτσ : τ ≠ σ) (x : (Fin d → ℤ) ⧸ Γ) :
    diagCoord τ σ k hdvd (diagRefl τ σ k hswap x) = -diagCoord τ σ k hdvd x := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [diagRefl_mk, diagCoord_mk, diagCoord_mk]
    simp [hτσ, hτσ.symm]
    ring

/-- **Both invariant planes are fixed pointwise.** On a torus split along `e_τ - e_σ` with
period `m`, `R` fixes exactly `c ≡ 0` and `c ≡ m` (mod `2m`): it moves `x` by
`-c (e_τ - e_σ)`, in `Γ` once `m ∣ c`. On `(ℤ/N)ᵈ` the plane `c ≡ N/2` is glided instead. -/
theorem diagRefl_eq_self_iff [NeZero m] (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {x : (Fin d → ℤ) ⧸ Γ} :
    diagRefl τ σ k hswap x = x ↔ diagCoord τ σ k hdvd x = 0 ∨ diagCoord τ σ k hdvd x = m := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ZMod.neg_eq_self_iff_of_two_mul, ← diagCoord_diagRefl hτσ (hswap := hswap), h]
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    rw [diagCoord_mk] at h
    have hc : (m : ℤ) ∣ y τ - y σ - k := by
      have h2 : (m : ℤ) ∣ ((2 * m : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
      rcases h with h | h
      · exact h2.trans ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
      · rw [← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub] at h
        simpa using dvd_sub (dvd_refl (m : ℤ)) (h2.trans h)
    obtain ⟨j, hj⟩ := hc
    rw [diagRefl_mk, QuotientAddGroup.eq]
    have h' : -(y ∘ Equiv.swap τ σ + k • (Pi.single τ 1 - Pi.single σ 1)) + y =
        j • ((m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ)) := by
      ext i
      by_cases hτ : i = τ
      · subst hτ
        simp [hτσ]
        linarith
      · by_cases hσ : i = σ
        · subst hσ
          simp [hτ]
          linarith
        · simp [Equiv.swap_apply_of_ne_of_ne hτ hσ, hτ, hσ]
    rw [h']
    exact Γ.zsmul_mem hmem j

end Sites

/-! ### The two closed halves and their links -/

section Halves

/-- The closed positive half `c ∈ {0, …, m}` of `ℤᵈ ⧸ Γ`, `c = x_τ - x_σ - k` mod `2m`, bounded by
the two fixed planes. Its reflection is the closed negative half `-c ∈ {0, …, m}`. -/
@[expose]
def diagPosHalf (τ σ : Fin d) (k : ℤ) {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) :
    Set ((Fin d → ℤ) ⧸ Γ) :=
  {x | (diagCoord τ σ k hdvd x).val ≤ m}

/-- The links `⟨x, μ⟩ : x → x + e_μ` of the closed positive half: both ends in `diagPosHalf`. -/
@[expose]
def diagPosLinks (τ σ : Fin d) (k : ℤ) {m : ℕ} (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) :
    Set (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :=
  {l | l.site ∈ diagPosHalf τ σ k hdvd ∧
    l.site + (Pi.single l.dir 1 : Fin d → ℤ) ∈ diagPosHalf τ σ k hdvd}

/-- The reflection of links `⟨x, μ⟩ ↦ ⟨R x, swap τ σ μ⟩`: the image of `x → x + e_μ` with its
orientation (`diagRefl_add_single`), so `Θ U = U ∘ diagLinkRefl` inverts no link variable. -/
@[expose]
def diagLinkRefl (τ σ : Fin d) (k : ℤ) (hΓ : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ) :
    LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) ≃ LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) :=
  LatticeLink.congr (diagRefl τ σ k hΓ) (Equiv.swap τ σ)

variable {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ} {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}

@[simp]
theorem diagLinkRefl_apply (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    diagLinkRefl τ σ k hswap l = ⟨diagRefl τ σ k hswap l.site, Equiv.swap τ σ l.dir⟩ :=
  rfl

theorem diagRefl_mem_diagPosHalf_iff (hτσ : τ ≠ σ) {x : (Fin d → ℤ) ⧸ Γ} :
    diagRefl τ σ k hswap x ∈ diagPosHalf τ σ k hdvd ↔ (-diagCoord τ σ k hdvd x).val ≤ m := by
  simp only [diagPosHalf, Set.mem_ofPred_eq, diagCoord_diagRefl hτσ]

/-- The closed halves cover the torus. -/
theorem mem_diagPosHalf_or_diagRefl_mem [NeZero m] (hτσ : τ ≠ σ) (x : (Fin d → ℤ) ⧸ Γ) :
    x ∈ diagPosHalf τ σ k hdvd ∨ diagRefl τ σ k hswap x ∈ diagPosHalf τ σ k hdvd := by
  rw [diagRefl_mem_diagPosHalf_iff hτσ]
  exact ZMod.val_le_or_val_neg_le _

/-- **The closed halves meet in the two fixed planes.** -/
theorem mem_diagPosHalf_and_diagRefl_mem_iff [NeZero m] (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ) {x : (Fin d → ℤ) ⧸ Γ} :
    x ∈ diagPosHalf τ σ k hdvd ∧ diagRefl τ σ k hswap x ∈ diagPosHalf τ σ k hdvd ↔
      diagRefl τ σ k hswap x = x := by
  rw [diagRefl_mem_diagPosHalf_iff hτσ, diagRefl_eq_self_iff hτσ hmem]
  exact ZMod.val_le_and_val_neg_le_iff _

theorem diagLinkRefl_mem_diagPosLinks_iff (hτσ : τ ≠ σ)
    {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)} :
    diagLinkRefl τ σ k hswap l ∈ diagPosLinks τ σ k hdvd ↔
      (-diagCoord τ σ k hdvd l.site).val ≤ m ∧
        (-diagCoord τ σ k hdvd (l.site + (Pi.single l.dir 1 : Fin d → ℤ))).val ≤ m := by
  simp only [diagPosLinks, Set.mem_ofPred_eq, diagLinkRefl_apply, ← diagRefl_add_single,
    diagRefl_mem_diagPosHalf_iff hτσ]

/-- **No link crosses the fixed planes**: a link moves `c` by `0` or `±1`, so it lies in the
closed positive half or is reflected into it. -/
theorem mem_diagPosLinks_or_diagLinkRefl_mem [NeZero m] (hτσ : τ ≠ σ)
    (l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    l ∈ diagPosLinks τ σ k hdvd ∨ diagLinkRefl τ σ k hswap l ∈ diagPosLinks τ σ k hdvd := by
  rw [diagLinkRefl_mem_diagPosLinks_iff hτσ]
  obtain ⟨x, μ⟩ := l
  simp only [diagPosLinks, diagPosHalf, Set.mem_ofPred_eq]
  by_cases hτ : μ = τ
  · subst hτ
    rw [diagCoord_add_single_left hτσ]
    exact ZMod.val_le_and_val_add_one_le_or _
  by_cases hσ : μ = σ
  · subst hσ
    have := ZMod.val_le_and_val_add_one_le_or (diagCoord τ μ k hdvd x - 1)
    rw [sub_add_cancel] at this
    rw [diagCoord_add_single_right hτσ]
    tauto
  · rw [diagCoord_add_single_of_ne hτ hσ]
    have := ZMod.val_le_or_val_neg_le (diagCoord τ σ k hdvd x)
    tauto

/-- The links fixed by the reflection are the transverse links of the two fixed planes. -/
theorem diagLinkRefl_eq_self_iff [NeZero m] (hτσ : τ ≠ σ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)} :
    diagLinkRefl τ σ k hswap l = l ↔
      (diagCoord τ σ k hdvd l.site = 0 ∨ diagCoord τ σ k hdvd l.site = m) ∧ l.dir ≠ τ ∧
        l.dir ≠ σ := by
  have hfix : Equiv.swap τ σ l.dir = l.dir ↔ l.dir ≠ τ ∧ l.dir ≠ σ := by
    rw [← not_iff_not, ← Ne, Equiv.swap_apply_ne_self_iff]
    tauto
  rw [diagLinkRefl_apply, LatticeLink.ext_iff]
  dsimp only
  rw [diagRefl_eq_self_iff hτσ hmem (hdvd := hdvd), ← hfix]

/-- **Each moved link is in exactly one closed half** (for `1 < m`), the condition on the link
reflection in Osterwalder–Seiler. -/
theorem mem_diagPosLinks_iff_diagLinkRefl_not_mem (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {l : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)} (hl : diagLinkRefl τ σ k hswap l ≠ l) :
    l ∈ diagPosLinks τ σ k hdvd ↔ diagLinkRefl τ σ k hswap l ∉ diagPosLinks τ σ k hdvd := by
  have : NeZero m := ⟨by omega⟩
  rw [diagLinkRefl_mem_diagPosLinks_iff hτσ]
  obtain ⟨x, μ⟩ := l
  simp only [diagPosLinks, diagPosHalf, Set.mem_ofPred_eq]
  by_cases hτ : μ = τ
  · subst hτ
    rw [diagCoord_add_single_left hτσ]
    exact ZMod.val_le_and_val_add_one_le_iff_not hm _
  by_cases hσ : μ = σ
  · subst hσ
    have := ZMod.val_le_and_val_add_one_le_iff_not hm (diagCoord τ μ k hdvd x - 1)
    rw [sub_add_cancel] at this
    rw [diagCoord_add_single_right hτσ]
    tauto
  · rw [diagCoord_add_single_of_ne hτ hσ]
    have hx : ¬(diagCoord τ σ k hdvd x = 0 ∨ diagCoord τ σ k hdvd x = m) := by
      rw [← diagRefl_eq_self_iff hτσ hmem (hswap := hswap)]
      intro h
      exact hl (by simp [h, Equiv.swap_apply_of_ne_of_ne hτ hσ])
    have h₁ := ZMod.val_le_or_val_neg_le (diagCoord τ σ k hdvd x)
    have h₂ := ZMod.val_le_and_val_neg_le_iff (diagCoord τ σ k hdvd x)
    tauto

end Halves

/-! ### Plaquettes -/

section Plaquette

variable {G 𝕜 n : Type*} [Group G] [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The reflection of plaquettes `⟨x, μ, ν⟩`, `μ < ν`: based at `R x`, spanned by the transposed
directions in increasing order. -/
@[expose]
def diagPlaquetteRefl (τ σ : Fin d) (k : ℤ) (hΓ : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ) :
    LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d) ≃ LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d) :=
  Function.Involutive.toPerm (fun p ↦ ⟨diagRefl τ σ k hΓ p.site,
      min (Equiv.swap τ σ p.dir1) (Equiv.swap τ σ p.dir2),
      max (Equiv.swap τ σ p.dir1) (Equiv.swap τ σ p.dir2),
    min_lt_max.2 ((Equiv.swap τ σ).injective.ne p.dir1_lt_dir2.ne)⟩) <| by
    rintro ⟨x, μ, ν, h⟩
    rcases lt_or_gt_of_ne ((Equiv.swap τ σ).injective.ne h.ne) with h' | h'
    · simp [min_eq_left h'.le, max_eq_right h'.le, h.le]
    · simp [min_eq_right h'.le, max_eq_left h'.le, h.le]

variable {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ} {hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ}

theorem diagPlaquetteRefl_apply (x : (Fin d → ℤ) ⧸ Γ) {μ ν : Fin d} (h : μ < ν) :
    diagPlaquetteRefl τ σ k hswap ⟨x, μ, ν, h⟩ = ⟨diagRefl τ σ k hswap x,
      min (Equiv.swap τ σ μ) (Equiv.swap τ σ ν), max (Equiv.swap τ σ μ) (Equiv.swap τ σ ν),
        min_lt_max.2 ((Equiv.swap τ σ).injective.ne h.ne)⟩ :=
  rfl

theorem squareHolonomy_comp_diagLinkRefl (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)
    (x : (Fin d → ℤ) ⧸ Γ) (μ ν : Fin d) :
    squareHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1))
      (U ∘ diagLinkRefl τ σ k hswap) x μ ν =
      squareHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1)) U
        (diagRefl τ σ k hswap x) (Equiv.swap τ σ μ) (Equiv.swap τ σ ν) := by
  simp only [squareHolonomy, Function.comp_apply, diagLinkRefl_apply, diagRefl_add_single]

/-- The character of a reflected plaquette is that of its mirror image on `U ∘ diagLinkRefl`
(reversed when the transposition flips the order of its directions). -/
theorem re_trace_plaquetteHolonomy_diagPlaquetteRefl (ρ : G →* unitaryGroup n 𝕜)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G)
    (p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)) :
    RCLike.re (trace (ρ (plaquetteHolonomy (QuotientAddGroup.mk ∘ (Pi.single · 1))
      U (diagPlaquetteRefl τ σ k hswap p)) : Matrix n n 𝕜)) =
      RCLike.re (trace (ρ (plaquetteHolonomy
        (QuotientAddGroup.mk ∘ (Pi.single · 1)) (U ∘ diagLinkRefl τ σ k hswap)
          p) : Matrix n n 𝕜)) := by
  obtain ⟨x, μ, ν, h⟩ := p
  rw [diagPlaquetteRefl_apply]
  simp only [plaquetteHolonomy]
  rw [squareHolonomy_comp_diagLinkRefl]
  rcases lt_or_gt_of_ne ((Equiv.swap τ σ).injective.ne h.ne) with h' | h'
  · rw [min_eq_left h'.le, max_eq_right h'.le]
  · rw [min_eq_right h'.le, max_eq_left h'.le, squareHolonomy_swap, map_inv,
      UnitaryGroup.trace_inv, RCLike.star_def, RCLike.conj_re]

/-- **The plaquettes fixed by the reflection** are those based at a fixed site and spanned by
`τ, σ` or by two transverse directions. -/
theorem diagPlaquetteRefl_eq_self_iff (hτσ : τ ≠ σ) {x : (Fin d → ℤ) ⧸ Γ} {μ ν : Fin d}
    (h : μ < ν) :
    diagPlaquetteRefl τ σ k hswap ⟨x, μ, ν, h⟩ = ⟨x, μ, ν, h⟩ ↔
      diagRefl τ σ k hswap x = x ∧
        (μ = τ ∧ ν = σ ∨ μ = σ ∧ ν = τ ∨ μ ≠ τ ∧ μ ≠ σ ∧ ν ≠ τ ∧ ν ≠ σ) := by
  have hfix {a : Fin d} : Equiv.swap τ σ a = a ↔ a ≠ τ ∧ a ≠ σ := by
    rw [← not_iff_not, ← Ne, Equiv.swap_apply_ne_self_iff]
    tauto
  rw [diagPlaquetteRefl_apply, LatticePlaquette.mk.injEq]
  refine and_congr_right fun _ ↦ ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun h' ↦ ?_⟩
  · rcases min_choice (Equiv.swap τ σ μ) (Equiv.swap τ σ ν) with h₃ | h₃ <;>
      rcases max_choice (Equiv.swap τ σ μ) (Equiv.swap τ σ ν) with h₄ | h₄ <;>
      rw [h₃] at h₁ <;> rw [h₄] at h₂
    · exact absurd (h₁.symm.trans h₂) h.ne
    · exact .inr (.inr ⟨(hfix.1 h₁).1, (hfix.1 h₁).2, (hfix.1 h₂).1, (hfix.1 h₂).2⟩)
    · by_cases hμτ : μ = τ
      · subst hμτ
        exact .inl ⟨rfl, by rw [← h₂, Equiv.swap_apply_left]⟩
      by_cases hμσ : μ = σ
      · subst hμσ
        exact .inr (.inl ⟨rfl, by rw [← h₂, Equiv.swap_apply_right]⟩)
      · exact absurd ((hfix.2 ⟨hμτ, hμσ⟩).symm.trans h₂) h.ne
    · exact absurd (h₁.symm.trans h₂) h.ne
  · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨h₁, h₂, h₃, h₄⟩
    · simp [min_eq_right h.le, max_eq_left h.le]
    · simp [min_eq_right h.le, max_eq_left h.le]
    · simp [hfix.2 ⟨h₁, h₂⟩, hfix.2 ⟨h₃, h₄⟩, min_eq_left h.le, max_eq_right h.le]

/-- The plaquettes of the closed positive half: all four corners in `diagPosHalf`. -/
@[expose]
def diagPosPlaquettes (τ σ : Fin d) (k : ℤ) {m : ℕ}
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) :
    Set (LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)) :=
  {p | p.site ∈ diagPosHalf τ σ k hdvd ∧
    p.site + (Pi.single p.dir1 1 : Fin d → ℤ) ∈ diagPosHalf τ σ k hdvd ∧
    p.site + (Pi.single p.dir2 1 : Fin d → ℤ) ∈ diagPosHalf τ σ k hdvd ∧
    p.site + (Pi.single p.dir1 1 : Fin d → ℤ) + (Pi.single p.dir2 1 : Fin d → ℤ) ∈
      diagPosHalf τ σ k hdvd}

theorem diagPlaquetteRefl_mem_diagPosPlaquettes_iff (hτσ : τ ≠ σ) {x : (Fin d → ℤ) ⧸ Γ}
    {μ ν : Fin d} (h : μ < ν) :
    diagPlaquetteRefl τ σ k hswap ⟨x, μ, ν, h⟩ ∈ diagPosPlaquettes τ σ k hdvd ↔
      (-diagCoord τ σ k hdvd x).val ≤ m ∧
      (-diagCoord τ σ k hdvd (x + (Pi.single μ 1 : Fin d → ℤ))).val ≤ m ∧
      (-diagCoord τ σ k hdvd (x + (Pi.single ν 1 : Fin d → ℤ))).val ≤ m ∧
      (-diagCoord τ σ k hdvd (x + (Pi.single μ 1 : Fin d → ℤ) + (Pi.single ν 1 : Fin d → ℤ))).val
        ≤ m := by
  rw [diagPlaquetteRefl_apply]
  simp only [diagPosPlaquettes, Set.mem_ofPred_eq]
  rcases le_total (Equiv.swap τ σ μ) (Equiv.swap τ σ ν) with h' | h'
  · rw [min_eq_left h', max_eq_right h']
    simp only [← diagRefl_add_single, diagRefl_mem_diagPosHalf_iff hτσ]
  · rw [min_eq_right h', max_eq_left h']
    simp only [← diagRefl_add_single, diagRefl_mem_diagPosHalf_iff hτσ,
      add_right_comm x (Pi.single ν 1 : Fin d → ℤ)]
    tauto

/-- **Each moved plaquette is in exactly one closed half** (for `1 < m`): its corners have `c` in
`{a}`, `{a, a + 1}`, `{a - 1, a}` or `{a - 1, a, a + 1}`, the first and last off the fixed
planes. -/
theorem mem_diagPosPlaquettes_iff_diagPlaquetteRefl_not_mem (hτσ : τ ≠ σ) (hm : 1 < m)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ)
    {p : LatticePlaquette ((Fin d → ℤ) ⧸ Γ) (Fin d)}
    (hp : diagPlaquetteRefl τ σ k hswap p ≠ p) :
    p ∈ diagPosPlaquettes τ σ k hdvd ↔
      diagPlaquetteRefl τ σ k hswap p ∉ diagPosPlaquettes τ σ k hdvd := by
  have : NeZero m := ⟨by omega⟩
  obtain ⟨x, μ, ν, h⟩ := p
  have hp' := (diagPlaquetteRefl_eq_self_iff hτσ h).not.1 hp
  rw [diagRefl_eq_self_iff hτσ hmem (hdvd := hdvd)] at hp'
  clear hp
  rw [diagPlaquetteRefl_mem_diagPosPlaquettes_iff hτσ h]
  simp only [diagPosPlaquettes, diagPosHalf, Set.mem_ofPred_eq]
  by_cases hμτ : μ = τ
  · subst μ
    by_cases hνσ : ν = σ
    · subst ν
      have h0 : ¬(diagCoord τ σ k hdvd x = 0 ∨ diagCoord τ σ k hdvd x = m) :=
        fun h0 ↦ hp' ⟨h0, .inl ⟨rfl, rfl⟩⟩
      clear hp'
      simp only [diagCoord_add_single_left hτσ, diagCoord_add_single_right hτσ,
        add_sub_cancel_right]
      have := ZMod.val_sub_one_le_and_val_le_and_val_add_one_le_iff_not hm
        (fun h ↦ h0 (.inl h)) (fun h ↦ h0 (.inr h))
      tauto
    · clear hp'
      simp only [diagCoord_add_single_left hτσ, diagCoord_add_single_of_ne h.ne' hνσ]
      have := ZMod.val_le_and_val_add_one_le_iff_not hm (diagCoord τ σ k hdvd x)
      tauto
  by_cases hμσ : μ = σ
  · subst μ
    by_cases hντ : ν = τ
    · subst ν
      have h0 : ¬(diagCoord τ σ k hdvd x = 0 ∨ diagCoord τ σ k hdvd x = m) :=
        fun h0 ↦ hp' ⟨h0, .inr (.inl ⟨rfl, rfl⟩)⟩
      clear hp'
      simp only [diagCoord_add_single_left hτσ, diagCoord_add_single_right hτσ,
        sub_add_cancel]
      have := ZMod.val_sub_one_le_and_val_le_and_val_add_one_le_iff_not hm
        (fun h ↦ h0 (.inl h)) (fun h ↦ h0 (.inr h))
      tauto
    · clear hp'
      simp only [diagCoord_add_single_right hτσ, diagCoord_add_single_of_ne hντ h.ne']
      have := ZMod.val_le_and_val_add_one_le_iff_not hm (diagCoord τ σ k hdvd x - 1)
      rw [sub_add_cancel] at this
      tauto
  by_cases hντ : ν = τ
  · subst ν
    clear hp'
    simp only [diagCoord_add_single_left hτσ, diagCoord_add_single_of_ne hμτ hμσ]
    have := ZMod.val_le_and_val_add_one_le_iff_not hm (diagCoord τ σ k hdvd x)
    tauto
  by_cases hνσ : ν = σ
  · subst ν
    clear hp'
    simp only [diagCoord_add_single_right hτσ, diagCoord_add_single_of_ne hμτ hμσ]
    have := ZMod.val_le_and_val_add_one_le_iff_not hm (diagCoord τ σ k hdvd x - 1)
    rw [sub_add_cancel] at this
    tauto
  · simp only [diagCoord_add_single_of_ne hμτ hμσ, diagCoord_add_single_of_ne hντ hνσ]
    have h0 : ¬(diagCoord τ σ k hdvd x = 0 ∨ diagCoord τ σ k hdvd x = m) :=
      fun h0 ↦ hp' ⟨h0, .inr (.inr ⟨hμτ, hμσ, hντ, hνσ⟩)⟩
    clear hp'
    have h₁ := ZMod.val_le_or_val_neg_le (diagCoord τ σ k hdvd x)
    have h₂ := ZMod.val_le_and_val_neg_le_iff (diagCoord τ σ k hdvd x)
    tauto

end Plaquette

/-! ### Split lattices -/

section Lattice

/-- The lattice `⟨L (e_τ + e_σ), L (e_τ - e_σ), L e_ρ : ρ ≠ τ, σ⟩`: `L ∣ x_i` for
every `i` and `2L ∣ x_τ - x_σ` (`mem_diagSplitLattice`). It is split along `e_τ - e_σ` with
period `L`. -/
@[expose]
def diagSplitLattice (τ σ : Fin d) (L : ℕ) : AddSubgroup (Fin d → ℤ) :=
  ((AddMonoidHom.compLeft (Int.castAddHom (ZMod L)) (Fin d)).prod
    ((Int.castAddHom (ZMod (2 * L))).comp
      (Pi.evalAddMonoidHom (fun _ ↦ ℤ) τ - Pi.evalAddMonoidHom (fun _ ↦ ℤ) σ))).ker

theorem mem_diagSplitLattice {L : ℕ} {x : Fin d → ℤ} :
    x ∈ diagSplitLattice τ σ L ↔ (∀ i, (L : ℤ) ∣ x i) ∧ (2 * L : ℤ) ∣ x τ - x σ := by
  simp only [diagSplitLattice, AddMonoidHom.mem_ker, AddMonoidHom.prod_apply, Prod.mk_eq_zero,
    funext_iff, AddMonoidHom.compLeft_apply, Function.comp_apply, Int.coe_castAddHom,
    Pi.zero_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, Pi.evalAddMonoidHom_apply,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rfl

/-- `diagSplitLattice τ σ L` is generated by `L (e_τ + e_σ)`, `L (e_τ - e_σ)` and the `L e_ρ`,
`ρ ≠ τ, σ`: `x = (b + c) L (e_τ + e_σ) + c L (e_τ - e_σ) + ∑ᵨ x_ρ e_ρ` for `x_τ = L (b + 2c)`,
`x_σ = L b`. -/
theorem diagSplitLattice_eq_closure (hτσ : τ ≠ σ) (L : ℕ) :
    diagSplitLattice τ σ L = AddSubgroup.closure
      ({(L : ℤ) • (Pi.single τ 1 + Pi.single σ 1), (L : ℤ) • (Pi.single τ 1 - Pi.single σ 1)} ∪
        (fun ρ ↦ (L : ℤ) • (Pi.single ρ 1 : Fin d → ℤ)) '' {ρ | ρ ≠ τ ∧ ρ ≠ σ}) := by
  refine le_antisymm (fun x hx ↦ ?_) ((AddSubgroup.closure_le _).2 ?_)
  · obtain ⟨hL, hx⟩ := mem_diagSplitLattice.1 hx
    -- the transverse part
    have key (y : Fin d → ℤ) (hτ : y τ = 0) (hσ : y σ = 0) (hy : ∀ i, (L : ℤ) ∣ y i) :
        y ∈ AddSubgroup.closure ({(L : ℤ) • (Pi.single τ 1 + Pi.single σ 1),
          (L : ℤ) • (Pi.single τ 1 - Pi.single σ 1)} ∪
            (fun ρ ↦ (L : ℤ) • (Pi.single ρ 1 : Fin d → ℤ)) '' {ρ | ρ ≠ τ ∧ ρ ≠ σ}) := by
      rw [← Finset.univ_sum_single y]
      refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
      by_cases hiτ : i = τ
      · simp [hiτ, hτ]
      by_cases hiσ : i = σ
      · simp [hiσ, hσ]
      obtain ⟨a, ha⟩ := hy i
      have h : Pi.single i (y i) = a • ((L : ℤ) • (Pi.single i 1 : Fin d → ℤ)) := by
        rw [ha, smul_smul, ← Pi.single_smul, smul_eq_mul, mul_one, mul_comm]
      rw [h]
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Or.inr ⟨i, ⟨hiτ, hiσ⟩, rfl⟩)) a
    rcases eq_or_ne L 0 with rfl | hL0
    · exact key x (by simpa using hL τ) (by simpa using hL σ) hL
    obtain ⟨a, ha⟩ := hL τ
    obtain ⟨b, hb⟩ := hL σ
    obtain ⟨c, hc⟩ : (2 : ℤ) ∣ a - b := by
      rw [ha, hb, ← mul_sub, mul_comm (2 : ℤ)] at hx
      exact (mul_dvd_mul_iff_left (by exact_mod_cast hL0)).1 hx
    set y := x - (b + c) • ((L : ℤ) • (Pi.single τ 1 + Pi.single σ 1) : Fin d → ℤ) -
      c • ((L : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) with hy
    have hyτ : y τ = 0 := by
      simp [hy, hτσ, ha]
      linear_combination (L : ℤ) * hc
    have hyσ : y σ = 0 := by
      simp [hy, hτσ.symm, hb]
      ring
    have hyL (i : Fin d) : (L : ℤ) ∣ y i := by
      by_cases hiτ : i = τ
      · rw [hiτ, hyτ]
        exact dvd_zero _
      by_cases hiσ : i = σ
      · rw [hiσ, hyσ]
        exact dvd_zero _
      simpa [hy, hiτ, hiσ] using hL i
    have hx' : x = y + (b + c) • ((L : ℤ) • (Pi.single τ 1 + Pi.single σ 1)) +
        c • ((L : ℤ) • (Pi.single τ 1 - Pi.single σ 1)) := by
      rw [hy]
      abel
    rw [hx']
    exact add_mem (add_mem (key y hyτ hyσ hyL) (AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Or.inl (Or.inl rfl))) _)) (AddSubgroup.zsmul_mem _
        (AddSubgroup.subset_closure (Or.inl (Or.inr rfl))) _)
  · rintro _ ((rfl | rfl) | ⟨ρ, ⟨hρτ, hρσ⟩, rfl⟩) <;> refine mem_diagSplitLattice.2 ⟨fun i ↦ ?_, ?_⟩
    · exact ⟨_, smul_eq_mul _ _⟩
    · simp [hτσ, hτσ.symm]
    · exact ⟨_, smul_eq_mul _ _⟩
    · simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ,
        Pi.single_eq_of_ne hτσ.symm, smul_eq_mul]
      exact ⟨1, by ring⟩
    · exact ⟨_, smul_eq_mul _ _⟩
    · simp [hρτ.symm, hρσ.symm]

instance {L : ℕ} [NeZero L] : (diagSplitLattice τ σ L).FiniteIndex :=
  AddSubgroup.finiteIndex_ker _

theorem smul_single_sub_single_mem_diagSplitLattice (hτσ : τ ≠ σ) (L : ℕ) :
    (L : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ diagSplitLattice τ σ L := by
  refine mem_diagSplitLattice.2 ⟨fun i ↦ ⟨_, smul_eq_mul _ _⟩, ?_⟩
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ,
    Pi.single_eq_of_ne hτσ.symm, smul_eq_mul]
  exact ⟨1, by ring⟩

theorem dvd_sub_of_mem_diagSplitLattice (L : ℕ) :
    ∀ γ ∈ diagSplitLattice τ σ L, (2 * L : ℤ) ∣ γ τ - γ σ :=
  fun _ h ↦ (mem_diagSplitLattice.1 h).2

/-- The split lattice is stable under `x ↦ x ∘ swap τ σ`. -/
theorem comp_swap_mem_diagSplitLattice (L : ℕ) :
    ∀ γ ∈ diagSplitLattice τ σ L, γ ∘ Equiv.swap τ σ ∈ diagSplitLattice τ σ L := fun γ h ↦ by
  obtain ⟨hL, hd⟩ := mem_diagSplitLattice.1 h
  refine mem_diagSplitLattice.2 ⟨fun i ↦ hL _, ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    ← neg_sub]
  exact hd.neg_right

/-- **No lattice is split along a coordinate axis and a diagonal.** If `Γ` is split along `e_τ`
(`a e_τ ∈ Γ`, `a ∣ γ_τ` on `Γ`; e.g. `Γ = aℤᵈ`, the cubic torus) then `m (e_τ - e_σ) ∈ Γ` forces
`a ∣ m` and `a e_τ ∈ Γ` forces `2m ∣ a`, impossible for `m > 0`. -/
theorem not_forall_dvd_sub_of_smul_single_mem (hτσ : τ ≠ σ) {a : ℕ} (hm : 0 < m)
    (ha : (a : ℤ) • (Pi.single τ 1 : Fin d → ℤ) ∈ Γ) (hΓa : ∀ γ ∈ Γ, (a : ℤ) ∣ γ τ)
    (hmem : (m : ℤ) • (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ∈ Γ) :
    ¬∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ := by
  intro hdvd
  have h₁ := hdvd _ ha
  have h₂ := hΓa _ hmem
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hτσ,
    Pi.single_eq_of_ne hτσ.symm, smul_eq_mul, mul_one, mul_zero, sub_zero] at h₁ h₂
  have := Int.le_of_dvd (by omega) (h₁.trans h₂)
  omega

end Lattice

end LatticeGauge
