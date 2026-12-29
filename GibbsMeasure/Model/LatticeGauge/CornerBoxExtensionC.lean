/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.CornerBoxGauge
public import GibbsMeasure.Model.LatticeGauge.CovariantCurlNorm
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# The additive axial extension of a field from a box

T. Bałaban, CMP 98 (1985), 17, proof of Proposition 1 (the axial gauge); CMP 99 (1985), 389,
(1.7)–(1.8): a field `Y` with values in a C⋆-algebra `A` whose flat curls are at most `δ` on the
box of side `ℓ` with corner `c` of the torus `(ℤ/n)^ι` is, on the links of the box, the gradient of
its **axial potential** `φ` (the sum of `Y` along the axial contour from `c`) up to
`(d - 1)(ℓ - 1) δ`. For a cut-off `χ` supported in the box, the field
`Ŷ = χ (Y - ∇φ) + ∇(χ φ)`, i.e. `Ŷ(l) = χ(l₋) Y(l) + (χ(l₊) - χ(l₋)) φ(l₊)`, is linear in `Y`,
equals `Y` where `χ = 1` at both ends of a link, and is a global field whose links are at most
`s + κ d ℓ s` and whose flat curls are at most `δ + 2 κ (d - 1) ℓ δ`, `s` a bound of the links of
`Y` and `κ` one of the first differences of `χ` (constants ours).

The plain cut-off `χ Y` does not suffice: its curl contains `|dχ| |Y| ~ s / W`, which at fine
spacing `η` (`s = r η`, `W ~ L^{K-i}`) is not `O(η²)`; the axial decomposition replaces `Y` by
`Y - ∇φ`, whose links are `O(ℓ δ) = O(η)` times smaller, and the gradient part has no curl.

* `apply_covPathSum_one`, `norm_covPathSum_one_le`: the flat transport `covPathSum e 1` of an
  `A`-valued field is the path sum (real functionals give the abelian `Abelian.pathSum`).
* `cornerBoxPotentialC` (data), `norm_sub_cornerBoxPotentialC_le`: the axial potential of a box
  and its gradient bound (from `Abelian.abs_le_of_pathSum_cornerBox_eq_zero` through real
  functionals, `NormedSpace.norm_le_dual_bound`); `norm_cornerBoxPotentialC_le`.
* `cornerBoxExtensionC` (data), `cornerBoxExtensionC_apply_of_eq_one` (agreement),
  `curlC_cornerBoxExtensionC` (the curl identity),
  `norm_cornerBoxExtensionC_le`, `norm_curlC_cornerBoxExtensionC_le`: the bounds when `χ` is
  supported at least one step inside the box (two steps from its upper faces); the offsets of the
  neighbours are `val_add_single_sub_self`, `val_sub_single_sub_self`, `add_single_sub_of_ne`,
  `val_target_sub_lt_of_supp`, `val_sub_add_one_lt_of_supp`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A]

/-! ### The flat transport is the path sum -/

section Flat

variable {X : Type*} [AddCommGroup X] (e : ι → X)

/-- **A real functional of the flat transport is the abelian path sum** of the field read through
the functional. -/
theorem apply_covPathSum_one (f : StrongDual ℝ A) (h : LatticeLink X ι → A) (x : X)
    (w : List (ι × Bool)) :
    f (covPathSum e (1 : LatticeLink X ι → unitary A) h x w) =
      Abelian.pathSum e (fun l ↦ f (h l)) x w := by
  induction w generalizing x with
  | nil => simp
  | cons s w ih =>
    have h1 : stepTransport e (1 : LatticeLink X ι → unitary A) x s = 1 := by
      obtain ⟨μ, _ | _⟩ := s <;> simp [stepTransport]
    rw [covPathSum_cons_smul, h1, map_one, one_smul, map_add, ih, Abelian.pathSum_cons]
    congr 1
    obtain ⟨μ, _ | _⟩ := s
    · simp [covStepGen]
    · simp [covStepGen]

/-- **The flat transport along a word is at most its length times a bound of the links.** -/
theorem norm_covPathSum_one_le {h : LatticeLink X ι → A} {s : ℝ} (hs : ∀ l, ‖h l‖ ≤ s) (x : X)
    (w : List (ι × Bool)) :
    ‖covPathSum e (1 : LatticeLink X ι → unitary A) h x w‖ ≤ w.length * s := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    have h1 : stepTransport e (1 : LatticeLink X ι → unitary A) x a = 1 := by
      obtain ⟨μ, _ | _⟩ := a <;> simp [stepTransport]
    rw [covPathSum_cons_smul, h1, map_one, one_smul, List.length_cons]
    have hg : ‖covStepGen e (1 : LatticeLink X ι → unitary A) h x a‖ ≤ s := by
      obtain ⟨μ, _ | _⟩ := a
      · simpa [covStepGen] using hs _
      · simpa [covStepGen] using hs _
    refine (norm_add_le _ _).trans ?_
    have := ih (stepTarget e x a)
    push_cast
    linarith

end Flat

/-! ### The axial potential of a box -/

section Box

variable [LinearOrder ι] {n : ℕ}

/-- **The axial potential of a box** with corner `c`, for the order `o` of the directions: at a
site `x`, the flat transport (the path sum) of `Y` along the axial contour from `c` with the
offsets `(x - c).val`. -/
noncomputable def cornerBoxPotentialC (o : List ι) (c : ι → ZMod n) :
    (LatticeLink (ι → ZMod n) ι → A) →ₗ[ℂ] (ι → ZMod n) → A where
  toFun Y x := covPathSum (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary A) Y c
    (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ))
  map_add' Y Y' := funext fun _ ↦ covPathSum_add _ _ Y Y' _ _
  map_smul' a Y := funext fun _ ↦ covPathSum_smul _ _ a Y _ _

theorem cornerBoxPotentialC_apply (o : List ι) (c : ι → ZMod n)
    (Y : LatticeLink (ι → ZMod n) ι → A) (x : ι → ZMod n) :
    cornerBoxPotentialC o c Y x =
      covPathSum (Pi.single · 1) (1 : LatticeLink (ι → ZMod n) ι → unitary A) Y c
        (axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) :=
  rfl

variable [NeZero n]

omit [LinearOrder ι] in
/-- A site whose offsets from the corner are below `ℓ` is the site of the box with those
offsets. -/
theorem cornerBoxSite_val_sub {ℓ : ℕ} (c x : ι → ZMod n) (hx : ∀ ν, (x ν - c ν).val < ℓ) :
    cornerBoxSite c (fun ν ↦ (⟨(x ν - c ν).val, hx ν⟩ : Fin ℓ)) = x := by
  funext ν
  simp [cornerBoxSite]

variable [Fintype ι]

/-- **The links of a box are gradients of the axial potential up to `(d - 1)(ℓ - 1) δ`**: if
`ℓ ≤ n` and every plaquette of the box of side `ℓ` with corner `c` has flat curl at most `δ`,
then at every link `⟨x, μ⟩` with both ends in the box
`‖Y ⟨x, μ⟩ - (φ (x + e_μ) - φ x)‖ ≤ (d - 1)(ℓ - 1) δ`, `φ = cornerBoxPotentialC o c Y`. -/
theorem norm_sub_cornerBoxPotentialC_le {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) {ℓ : ℕ}
    (hℓ : ℓ ≤ n) {c : ι → ZMod n} {Y : LatticeLink (ι → ZMod n) ι → A} {δ : ℝ} (hδ : 0 ≤ δ)
    (hY : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖curlC (Pi.single · 1) Y p‖ ≤ δ)
    (x : ι → ZMod n) (hx : ∀ ν, (x ν - c ν).val < ℓ) {μ : ι} (hxμ : (x μ - c μ).val + 1 < ℓ) :
    ‖Y ⟨x, μ⟩ - (cornerBoxPotentialC o c Y (x + Pi.single μ 1) - cornerBoxPotentialC o c Y x)‖ ≤
      ((Fintype.card ι : ℝ) - 1) * ((ℓ : ℝ) - 1) * δ := by
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨μ⟩
  have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  have hB : 0 ≤ ((Fintype.card ι : ℝ) - 1) * ((ℓ : ℝ) - 1) * δ :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) hδ
  refine NormedSpace.norm_le_dual_bound ℝ _ hB fun f ↦ ?_
  set a : LatticeLink (ι → ZMod n) ι → ℝ := fun l ↦ f (Y l) with ha
  set χ : (ι → ZMod n) → ℝ := fun z ↦ f (cornerBoxPotentialC o c Y z) with hχ
  have hχz (z : ι → ZMod n) : χ z = Abelian.pathSum (Pi.single · 1) a c
      (axialWord o fun μ ↦ (((z μ - c μ).val : ℕ) : ℤ)) :=
    apply_covPathSum_one _ f Y c _
  have hχc : χ c = 0 := by
    have h0 : (fun μ ↦ (((c μ - c μ).val : ℕ) : ℤ)) = 0 := by
      funext μ
      simp
    rw [hχz, h0, axialWord_zero, Abelian.pathSum_nil]
  have hT (i : ι → Fin ℓ) : Abelian.pathSum (Pi.single · 1)
      (a - Abelian.gradient (Pi.single · 1) χ) c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) = 0 := by
    have hw : (fun μ ↦ (((cornerBoxSite c i μ - c μ).val : ℕ) : ℤ)) =
        fun μ ↦ ((i μ : ℕ) : ℤ) := by
      funext μ
      simp only [cornerBoxSite, add_sub_cancel_left]
      rw [ZMod.val_natCast_of_lt ((i μ).2.trans_le hℓ)]
    have hs : Abelian.pathSum (Pi.single · 1) (a - Abelian.gradient (Pi.single · 1) χ) c
        (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) =
        Abelian.pathSum (Pi.single · 1) a c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) -
          Abelian.pathSum (Pi.single · 1) (Abelian.gradient (Pi.single · 1) χ) c
            (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ)) :=
      map_sub (Abelian.pathSumₗ ℝ (Pi.single · 1) c (axialWord o fun μ ↦ ((i μ : ℕ) : ℤ))) a _
    rw [hs, Abelian.pathSum_gradient, pathEnd_cornerBoxTransport ho ho', hχc, sub_zero, hχz, hw,
      sub_self]
  have hcurl (p : LatticePlaquette (ι → ZMod n) ι) (hp : p.InCornerBox c ℓ) :
      |Abelian.curl (Pi.single · 1) (a - Abelian.gradient (Pi.single · 1) χ) p| ≤ ‖f‖ * δ := by
    rw [map_sub, Abelian.curl_gradient, sub_zero]
    have e : Abelian.curl (Pi.single · 1) a p = f (curlC (Pi.single · 1) Y p) := by
      simp only [Abelian.curl_apply, curlC, curl_apply, ha, map_add, map_sub]
    rw [e, ← Real.norm_eq_abs]
    exact (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hY p hp) (norm_nonneg _))
  have key := Abelian.abs_le_of_pathSum_cornerBox_eq_zero ho ho' hcurl
    (mul_nonneg (norm_nonneg f) hδ) hT (fun ν ↦ ⟨(x ν - c ν).val, hx ν⟩) (μ := μ) hxμ
  rw [cornerBoxSite_val_sub c x hx] at key
  have e : f (Y ⟨x, μ⟩ - (cornerBoxPotentialC o c Y (x + Pi.single μ 1) -
      cornerBoxPotentialC o c Y x)) =
      (a - Abelian.gradient (Pi.single · 1) χ) ⟨x, μ⟩ := by
    simp only [map_sub, Pi.sub_apply, Abelian.gradient_apply, LatticeLink.target_mk, ha, hχ]
  rw [e, Real.norm_eq_abs]
  refine key.trans (le_of_eq ?_)
  ring

omit [NeZero n] in
/-- **The axial potential at a site with offsets at most `m`** is at most `d m s` if the links of
`Y` are at most `s`. -/
theorem norm_cornerBoxPotentialC_le {o : List ι} (ho : o.Nodup) {m : ℕ} {c : ι → ZMod n}
    {Y : LatticeLink (ι → ZMod n) ι → A} {s : ℝ} (hs0 : 0 ≤ s) (hs : ∀ l, ‖Y l‖ ≤ s)
    (x : ι → ZMod n) (hx : ∀ ν, (x ν - c ν).val ≤ m) :
    ‖cornerBoxPotentialC o c Y x‖ ≤ Fintype.card ι * m * s := by
  rw [cornerBoxPotentialC_apply]
  refine (norm_covPathSum_one_le _ hs c _).trans ?_
  have hlen := length_axialWord_le ho (L := m)
    (n := fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)) fun ν ↦ by
      simp only [Int.natAbs_natCast]
      exact hx ν
  have h' : ((axialWord o fun μ ↦ (((x μ - c μ).val : ℕ) : ℤ)).length : ℝ) ≤
      Fintype.card ι * (m : ℝ) := by
    exact_mod_cast hlen
  exact mul_le_mul_of_nonneg_right h' hs0

omit [Fintype ι] in
/-- The offset of `x + e_μ` along `μ` is one more than that of `x` below the side of the torus. -/
theorem val_add_single_sub_self (x c : ι → ZMod n) (μ : ι) (h : (x μ - c μ).val + 1 < n) :
    ((x + Pi.single μ 1 : ι → ZMod n) μ - c μ).val = (x μ - c μ).val + 1 := by
  have e : (x + Pi.single μ 1 : ι → ZMod n) μ - c μ = (((x μ - c μ).val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Pi.add_apply, Pi.single_eq_same, Nat.cast_one]
    ring
  rw [e, ZMod.val_natCast_of_lt h]

omit [Fintype ι] in
/-- The offset of `x - e_μ` along `μ` is one less than that of `x` if that is positive. -/
theorem val_sub_single_sub_self (x c : ι → ZMod n) (μ : ι) (h : 1 ≤ (x μ - c μ).val) :
    ((x - Pi.single μ 1 : ι → ZMod n) μ - c μ).val = (x μ - c μ).val - 1 := by
  have e : (x - Pi.single μ 1 : ι → ZMod n) μ - c μ = (((x μ - c μ).val - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub h, ZMod.natCast_zmod_val, Pi.sub_apply, Pi.single_eq_same, Nat.cast_one]
    ring
  rw [e, ZMod.val_natCast_of_lt ((Nat.sub_le _ _).trans_lt (ZMod.val_lt _))]

omit [Fintype ι] [NeZero n] in
/-- The offsets of `x ± e_μ` along the other directions are those of `x`. -/
theorem add_single_sub_of_ne (x c : ι → ZMod n) {μ ν : ι} (h : ν ≠ μ) (t : ZMod n) :
    (x + Pi.single μ t : ι → ZMod n) ν - c ν = x ν - c ν := by
  rw [Pi.add_apply, Pi.single_eq_of_ne h, add_zero]

end Box

/-! ### The extension -/

section Extension

variable [LinearOrder ι] {n : ℕ}

/-- **The additive axial extension** of a field from a box with corner `c`, for the cut-off `χ`:
`Ŷ(l) = χ(l₋) Y(l) + (χ(l₊) - χ(l₋)) φ(l₊)`, `φ = cornerBoxPotentialC o c Y`, i.e.
`Ŷ = χ (Y - ∇φ) + ∇(χ φ)`. It is `ℂ`-linear in `Y`. -/
noncomputable def cornerBoxExtensionC (o : List ι) (c : ι → ZMod n) (χ : (ι → ZMod n) → ℝ) :
    (LatticeLink (ι → ZMod n) ι → A) →ₗ[ℂ] LatticeLink (ι → ZMod n) ι → A where
  toFun Y l := ((χ l.site : ℝ) : ℂ) • Y l +
    ((χ (l.target (Pi.single · 1)) - χ l.site : ℝ) : ℂ) •
      cornerBoxPotentialC o c Y (l.target (Pi.single · 1))
  map_add' Y Y' := by
    funext l
    simp only [map_add, Pi.add_apply, smul_add]
    abel
  map_smul' a Y := by
    funext l
    simp only [map_smul, Pi.smul_apply, smul_add, RingHom.id_apply, smul_comm _ a]

theorem cornerBoxExtensionC_apply (o : List ι) (c : ι → ZMod n) (χ : (ι → ZMod n) → ℝ)
    (Y : LatticeLink (ι → ZMod n) ι → A) (l : LatticeLink (ι → ZMod n) ι) :
    cornerBoxExtensionC o c χ Y l = ((χ l.site : ℝ) : ℂ) • Y l +
      ((χ (l.target (Pi.single · 1)) - χ l.site : ℝ) : ℂ) •
        cornerBoxPotentialC o c Y (l.target (Pi.single · 1)) :=
  rfl

/-- **The extension agrees with the field where the cut-off is `1` at both ends of a link.** -/
theorem cornerBoxExtensionC_apply_of_eq_one (o : List ι) (c : ι → ZMod n)
    {χ : (ι → ZMod n) → ℝ} (Y : LatticeLink (ι → ZMod n) ι → A) {l : LatticeLink (ι → ZMod n) ι}
    (hs : χ l.site = 1) (ht : χ (l.target (Pi.single · 1)) = 1) :
    cornerBoxExtensionC o c χ Y l = Y l := by
  rw [cornerBoxExtensionC_apply, hs, ht, sub_self]
  simp

/-- **The curl of the extension** (`curl ∇ = 0`): at a plaquette `p` at `x` along `μ < ν`,
`curl Ŷ(p) = χ(x) curl Y(p) + (χ(x + e_μ) - χ(x)) (Y - ∇φ)(x + e_μ, ν)
  - (χ(x + e_ν) - χ(x)) (Y - ∇φ)(x + e_ν, μ)`. -/
theorem curlC_cornerBoxExtensionC (o : List ι) (c : ι → ZMod n) (χ : (ι → ZMod n) → ℝ)
    (Y : LatticeLink (ι → ZMod n) ι → A) (p : LatticePlaquette (ι → ZMod n) ι) :
    curlC (Pi.single · 1) (cornerBoxExtensionC o c χ Y) p =
      ((χ p.site : ℝ) : ℂ) • curlC (Pi.single · 1) Y p +
      ((χ (p.site + Pi.single p.dir1 1) - χ p.site : ℝ) : ℂ) •
        (Y ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
          (cornerBoxPotentialC o c Y (p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1) -
            cornerBoxPotentialC o c Y (p.site + Pi.single p.dir1 1))) -
      ((χ (p.site + Pi.single p.dir2 1) - χ p.site : ℝ) : ℂ) •
        (Y ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ -
          (cornerBoxPotentialC o c Y (p.site + Pi.single p.dir2 1 + Pi.single p.dir1 1) -
            cornerBoxPotentialC o c Y (p.site + Pi.single p.dir2 1))) := by
  have h12 : p.site + Pi.single p.dir2 1 + Pi.single p.dir1 1 =
      p.site + Pi.single p.dir1 1 + Pi.single p.dir2 1 := add_right_comm _ _ _
  simp only [curlC, curl_apply, cornerBoxExtensionC_apply, LatticeLink.target_mk, h12]
  push_cast
  module

end Extension

/-! ### The bounds of the extension -/

section Bounds

variable [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n]

omit [Fintype ι] in
/-- If the cut-off is supported one step inside the box (two steps from its upper faces), the
end of a link at which `χ` does not vanish at either end lies in the box. -/
theorem val_target_sub_lt_of_supp {ℓ : ℕ} (hℓ : ℓ ≤ n) {c : ι → ZMod n}
    {χ : (ι → ZMod n) → ℝ}
    (hsupp : ∀ x, χ x ≠ 0 → ∀ ν, 1 ≤ (x ν - c ν).val ∧ (x ν - c ν).val + 2 < ℓ)
    {l : LatticeLink (ι → ZMod n) ι}
    (h : χ l.site ≠ 0 ∨ χ (l.target (Pi.single · 1)) ≠ 0) (ν : ι) :
    ((l.target (Pi.single · 1)) ν - c ν).val < ℓ := by
  rcases h with h | h
  · have hs := hsupp _ h
    rw [LatticeLink.target]
    by_cases hν : ν = l.dir
    · subst hν
      rw [val_add_single_sub_self _ _ _ (by have := (hs l.dir).2; omega)]
      have := (hs l.dir).2
      omega
    · rw [add_single_sub_of_ne _ _ hν]
      have := (hs ν).2
      omega
  · have := (hsupp _ h ν).2
    omega

/-- **The links of the extension** are at most `s + κ d ℓ s` if the links of `Y` are at most `s`,
`0 ≤ χ ≤ 1`, the first differences of `χ` are at most `κ`, and `χ` is supported one step inside
the box of side `ℓ ≤ n` (two steps from its upper faces). -/
theorem norm_cornerBoxExtensionC_le {o : List ι} (ho : o.Nodup) {ℓ : ℕ} (hℓ : ℓ ≤ n)
    {c : ι → ZMod n} {χ : (ι → ZMod n) → ℝ} {κ s : ℝ} (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1)
    (hκ : ∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ κ)
    (hsupp : ∀ x, χ x ≠ 0 → ∀ ν, 1 ≤ (x ν - c ν).val ∧ (x ν - c ν).val + 2 < ℓ)
    {Y : LatticeLink (ι → ZMod n) ι → A} (hs0 : 0 ≤ s) (hs : ∀ l, ‖Y l‖ ≤ s)
    (l : LatticeLink (ι → ZMod n) ι) :
    ‖cornerBoxExtensionC o c χ Y l‖ ≤ s + κ * (Fintype.card ι * ℓ * s) := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ l.site l.dir)
  rw [cornerBoxExtensionC_apply]
  by_cases h0 : χ l.site = 0 ∧ χ (l.target (Pi.single · 1)) = 0
  · rw [h0.1, h0.2, sub_self]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, norm_zero]
    positivity
  have h : χ l.site ≠ 0 ∨ χ (l.target (Pi.single · 1)) ≠ 0 := by tauto
  have hφ := norm_cornerBoxPotentialC_le ho (m := ℓ) hs0 hs _
    fun ν ↦ (val_target_sub_lt_of_supp hℓ hsupp h ν).le
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hχ0 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)).trans (hs l)
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hκ l.site l.dir) hφ (norm_nonneg _) hκ0

omit [Fintype ι] in
/-- If the cut-off is supported one step inside the box (two steps from its upper faces) and does
not vanish at `x` or at a neighbour `x + e_μ`, then `x` is at least one step from the upper faces
of the box. -/
theorem val_sub_add_one_lt_of_supp {ℓ : ℕ} {c : ι → ZMod n} {χ : (ι → ZMod n) → ℝ}
    (hsupp : ∀ x, χ x ≠ 0 → ∀ ν, 1 ≤ (x ν - c ν).val ∧ (x ν - c ν).val + 2 < ℓ)
    {x : ι → ZMod n} (h : χ x ≠ 0 ∨ ∃ μ, χ (x + Pi.single μ 1) ≠ 0) (ν : ι) :
    (x ν - c ν).val + 1 < ℓ := by
  rcases h with h | ⟨μ, h⟩
  · have := (hsupp x h ν).2
    omega
  · have hs := hsupp _ h
    by_cases hν : ν = μ
    · subst hν
      have e := val_sub_single_sub_self (x + Pi.single ν 1) c ν (hs ν).1
      rw [add_sub_cancel_right] at e
      rw [e]
      have := (hs ν).2
      omega
    · have e := add_single_sub_of_ne x c hν (1 : ZMod n)
      have := (hs ν).2
      rw [e] at this
      omega

/-- **The flat curls of the extension** are at most `δ + 2 κ (d - 1) ℓ δ` if the flat curls of
`Y` on the plaquettes of the box of side `ℓ ≤ n` with corner `c` are at most `δ`, `0 ≤ χ ≤ 1`,
the first differences of `χ` are at most `κ`, and `χ` is supported one step inside the box (two
steps from its upper faces) (`curlC_cornerBoxExtensionC`, `norm_sub_cornerBoxPotentialC_le`). -/
theorem norm_curlC_cornerBoxExtensionC_le {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {ℓ : ℕ} (hℓ : ℓ ≤ n) {c : ι → ZMod n} {χ : (ι → ZMod n) → ℝ} {κ δ : ℝ}
    (hχ0 : ∀ x, 0 ≤ χ x) (hχ1 : ∀ x, χ x ≤ 1) (hκ : ∀ x μ, |χ (x + Pi.single μ 1) - χ x| ≤ κ)
    (hsupp : ∀ x, χ x ≠ 0 → ∀ ν, 1 ≤ (x ν - c ν).val ∧ (x ν - c ν).val + 2 < ℓ)
    {Y : LatticeLink (ι → ZMod n) ι → A} (hδ : 0 ≤ δ)
    (hY : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox c ℓ →
      ‖curlC (Pi.single · 1) Y p‖ ≤ δ)
    (p : LatticePlaquette (ι → ZMod n) ι) :
    ‖curlC (Pi.single · 1) (cornerBoxExtensionC o c χ Y) p‖ ≤
      δ + 2 * κ * (((Fintype.card ι : ℝ) - 1) * ℓ * δ) := by
  have hκ0 : 0 ≤ κ := (abs_nonneg _).trans (hκ p.site p.dir1)
  have hd1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨p.dir1⟩
  have hB0 : 0 ≤ ((Fintype.card ι : ℝ) - 1) * ℓ * δ :=
    mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hδ
  rw [curlC_cornerBoxExtensionC]
  by_cases h0 : χ p.site = 0 ∧ χ (p.site + Pi.single p.dir1 1) = 0 ∧
      χ (p.site + Pi.single p.dir2 1) = 0
  · rw [h0.1, h0.2.1, h0.2.2, sub_self]
    simp only [Complex.ofReal_zero, zero_smul, add_zero, sub_zero, norm_zero]
    positivity
  have h : χ p.site ≠ 0 ∨ ∃ μ, χ (p.site + Pi.single μ 1) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 ⟨hc.1, hc.2 _, hc.2 _⟩
  have hx := val_sub_add_one_lt_of_supp hsupp h
  have hxl : ∀ ν, (p.site ν - c ν).val < ℓ := fun ν ↦ by have := hx ν; omega
  have hp : p.InCornerBox c ℓ :=
    ⟨fun ν ↦ ⟨(p.site ν - c ν).val, hxl ν⟩, cornerBoxSite_val_sub c p.site hxl, hx _, hx _⟩
  have hnext (μ ν : ι) (hμν : ν ≠ μ) :
      (∀ κ', ((p.site + Pi.single μ 1 : ι → ZMod n) κ' - c κ').val < ℓ) ∧
        ((p.site + Pi.single μ 1 : ι → ZMod n) ν - c ν).val + 1 < ℓ := by
    refine ⟨fun κ' ↦ ?_, ?_⟩
    · by_cases hκ' : κ' = μ
      · subst hκ'
        rw [val_add_single_sub_self _ _ _ (by have := hx κ'; omega)]
        exact hx κ'
      · rw [add_single_sub_of_ne _ _ hκ']
        exact hxl κ'
    · rw [add_single_sub_of_ne _ _ hμν]
      exact hx ν
  have h₂ := hnext p.dir1 p.dir2 p.dir1_lt_dir2.ne'
  have h₃ := hnext p.dir2 p.dir1 p.dir1_lt_dir2.ne
  have b₂ := norm_sub_cornerBoxPotentialC_le ho ho' hℓ hδ hY _ h₂.1 h₂.2
  have b₃ := norm_sub_cornerBoxPotentialC_le ho ho' hℓ hδ hY _ h₃.1 h₃.2
  have hℓ' : ((ℓ : ℝ) - 1) ≤ ℓ := by linarith
  have hB : ((Fintype.card ι : ℝ) - 1) * ((ℓ : ℝ) - 1) * δ ≤
      ((Fintype.card ι : ℝ) - 1) * ℓ * δ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ' (by linarith)) hδ
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (hχ0 _), Real.norm_eq_abs, Real.norm_eq_abs]
  have t₁ : χ p.site * ‖curlC (Pi.single · 1) Y p‖ ≤ δ :=
    (mul_le_of_le_one_left (norm_nonneg _) (hχ1 _)).trans (hY p hp)
  have t₂ := mul_le_mul (hκ p.site p.dir1) (b₂.trans hB) (norm_nonneg _) hκ0
  have t₃ := mul_le_mul (hκ p.site p.dir2) (b₃.trans hB) (norm_nonneg _) hκ0
  linarith

end Bounds

end LatticeGauge
