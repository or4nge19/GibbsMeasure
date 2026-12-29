/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CovariantStep
public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintScale
public import GibbsMeasure.Model.LatticeGauge.MultiscaleDomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatBasicEstimateSource

/-!
# The flat and the covariant curl-aware norms at a background with small links

Said first: no printed counterpart. T. Bałaban, CMP 99 (1985) 389, (3.39) (PDF p. 397) bounds
the COVARIANT gradient of the source operator at a background `U₀`; the norm of CMP 102 (1985)
277, (43), (46) (PDF p. 285) at `U₀ = 1` is the flat one. The two curl-aware norms of a field
`Z` at the scale `sc` — the flat one, `curlScaling` (the curl `curlC`), and the covariant one at
`W`, `covariantCurlScaling` (the linearised plaquette holonomy `covariantCurlC`) — have the same
link part; their plaquette parts differ by at most `32 ε η` on a plaquette whose four links are
within `ε` of `1` and carry values of norm at most `η`
(`norm_covariantCurlC_sub_curlC_le_of_pathLinks`). Hence, when every link satisfies
`‖W(l) − 1‖ ≤ α sc(l)` and the scale changes by a factor at most `κ ≥ 1` from the base site of a
plaquette to the other two sites of its boundary, each norm is at most `1 + 32 κ² α` times the
other.

* `norm_ofFun_curlScaling_le_of_norm_sub_one_le`,
  `norm_ofFun_covariantCurlScaling_le_of_norm_sub_one_le`: the two directions, for every scale.
* `norm_ofFun_layerCurlScaling_le_of_norm_sub_one_le`,
  `norm_ofFun_covariantCurlScaling_layerScale_le_of_norm_sub_one_le`: the layered scale
  `ℓ(x)⁻¹` of a domain sequence separated by `ϱ ≥ 4 L` (`κ = L`), at a background with
  `‖U₀(l) − 1‖ ≤ α ℓ(l)⁻¹`: the constant `1 + 32 L² α`.

Not compiled (a computation on paper): the factor `α` cannot be dropped. At a pure gauge (every
plaquette `1`) with a link `R ≠ 1` of fixed norm distance from `1` in the deepest layer, a field
that is `Ad` of a constant field has covariant norm `‖Y‖ ℓ` and flat curl of order
`‖R − 1‖ ‖Y‖` weighted by `ℓ²`.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [CStarAlgebra A] [AddCommGroup X] [Fintype X] [Fintype ι]
  [LinearOrder ι]

omit [Fintype X] [Fintype ι] in
/-- The value part of a field on the four links of a plaquette, at a scale that changes by at
most `κ ≥ 1` from the base site to the two other sites of the boundary. -/
theorem norm_le_of_mem_pathLinks_plaquetteWord (e : ι → X) (sc : X → ℝ) {κ r : ℝ}
    (hκ : 1 ≤ κ) (hr : 0 ≤ r) (hsc : ∀ x, 0 < sc x) (p : LatticePlaquette X ι)
    (hgeo : sc (p.site + e p.dir1) ≤ κ * sc p.site ∧ sc (p.site + e p.dir2) ≤ κ * sc p.site)
    {Z : LatticeLink X ι → A} (hZ : ∀ l, ‖Z l‖ ≤ r * sc l.site) :
    ∀ l ∈ pathLinks e p.site (plaquetteWord p), ‖Z l‖ ≤ r * (κ * sc p.site) := by
  have h₀ : r * sc p.site ≤ r * (κ * sc p.site) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hsc _).le hκ) hr
  have hZ₁ : ‖Z ⟨p.site, p.dir1⟩‖ ≤ r * (κ * sc p.site) := (hZ _).trans h₀
  have hZ₂ : ‖Z ⟨p.site + e p.dir1, p.dir2⟩‖ ≤ r * (κ * sc p.site) :=
    (hZ _).trans (mul_le_mul_of_nonneg_left hgeo.1 hr)
  have hZ₃ : ‖Z ⟨p.site + e p.dir2, p.dir1⟩‖ ≤ r * (κ * sc p.site) :=
    (hZ _).trans (mul_le_mul_of_nonneg_left hgeo.2 hr)
  have hZ₄ : ‖Z ⟨p.site, p.dir2⟩‖ ≤ r * (κ * sc p.site) := (hZ _).trans h₀
  intro l hl
  simp only [plaquetteWord, pathLinks_cons, pathLinks_nil, stepLink, stepTarget, ↓reduceIte,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl
  · exact hZ₁
  · exact hZ₂
  · convert hZ₃ using 5
    abel_nf
  · convert hZ₄ using 5
    abel_nf

omit [Fintype X] [Fintype ι] in
/-- The four links of a plaquette within `α κ sc(p)` of `1`. -/
theorem norm_sub_one_le_of_plaquette (e : ι → X) (W : LatticeLink X ι → unitary A)
    (sc : X → ℝ) {α κ : ℝ} (hα : 0 ≤ α) (hκ : 1 ≤ κ) (hsc : ∀ x, 0 < sc x)
    (hW : ∀ l, ‖((W l : unitary A) : A) - 1‖ ≤ α * sc l.site) (p : LatticePlaquette X ι)
    (hgeo : sc (p.site + e p.dir1) ≤ κ * sc p.site ∧ sc (p.site + e p.dir2) ≤ κ * sc p.site) :
    ‖((W ⟨p.site, p.dir1⟩ : unitary A) : A) - 1‖ ≤ α * (κ * sc p.site) ∧
      ‖((W ⟨p.site + e p.dir1, p.dir2⟩ : unitary A) : A) - 1‖ ≤ α * (κ * sc p.site) ∧
      ‖((W ⟨p.site + e p.dir2, p.dir1⟩ : unitary A) : A) - 1‖ ≤ α * (κ * sc p.site) ∧
      ‖((W ⟨p.site, p.dir2⟩ : unitary A) : A) - 1‖ ≤ α * (κ * sc p.site) := by
  have h₀ : α * sc p.site ≤ α * (κ * sc p.site) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (hsc _).le hκ) hα
  exact ⟨(hW _).trans h₀, (hW _).trans (mul_le_mul_of_nonneg_left hgeo.1 hα),
    (hW _).trans (mul_le_mul_of_nonneg_left hgeo.2 hα), (hW _).trans h₀⟩

/-- **The flat curl-aware norm is at most `1 + 32 κ² α` times the covariant one** at a
background `W` with `‖W(l) − 1‖ ≤ α sc(l)` on every link, for a scale that changes by at most
`κ ≥ 1` from the base site of a plaquette to the two other sites of its boundary. -/
theorem norm_ofFun_curlScaling_le_of_norm_sub_one_le (e : ι → X)
    (W : LatticeLink X ι → unitary A) (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) {α κ : ℝ}
    (hα : 0 ≤ α) (hκ : 1 ≤ κ) (hW : ∀ l, ‖((W l : unitary A) : A) - 1‖ ≤ α * sc l.site)
    (hgeo : ∀ p : LatticePlaquette X ι,
      sc (p.site + e p.dir1) ≤ κ * sc p.site ∧ sc (p.site + e p.dir2) ≤ κ * sc p.site)
    (Z : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (curlScaling e sc hsc) Z‖ ≤
      (1 + 32 * κ ^ 2 * α) * ‖ScaledSup.ofFun (covariantCurlScaling e W sc hsc) Z‖ := by
  set r := ‖ScaledSup.ofFun (covariantCurlScaling e W sc hsc) Z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  obtain ⟨hl, hp⟩ := (CovariantCurlNorm.norm_le_iff hr0).1 le_rfl
  simp only [ScaledSup.toFun_ofFun] at hl hp
  have hC : 0 ≤ 32 * κ ^ 2 * α := by positivity
  refine (CurlNorm.norm_le_iff (mul_nonneg (by positivity) hr0)).2 ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · simp only [ScaledSup.toFun_ofFun]
    have hs := (hsc l.site).le
    calc ‖Z l‖ ≤ r * sc l.site := hl l
      _ ≤ (1 + 32 * κ ^ 2 * α) * r * sc l.site := by
        nlinarith [mul_nonneg (mul_nonneg hC hr0) hs]
  · simp only [ScaledSup.toFun_ofFun]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := norm_sub_one_le_of_plaquette e W sc hα hκ hsc hW p (hgeo p)
    have hd := norm_covariantCurlC_sub_curlC_le_of_pathLinks e W Z p
      (norm_le_of_mem_pathLinks_plaquetteWord e sc hκ hr0 hsc p (hgeo p) hl) h₁ h₂ h₃ h₄
    calc ‖curlC e Z p‖ = ‖covariantCurlC e W Z p - (covariantCurlC e W Z p - curlC e Z p)‖ := by
          rw [sub_sub_cancel]
      _ ≤ ‖covariantCurlC e W Z p‖ + ‖covariantCurlC e W Z p - curlC e Z p‖ := norm_sub_le _ _
      _ ≤ r * sc p.site ^ 2 + 32 * (α * (κ * sc p.site)) * (r * (κ * sc p.site)) :=
          add_le_add (hp p) hd
      _ = (1 + 32 * κ ^ 2 * α) * r * sc p.site ^ 2 := by ring

/-- **The covariant curl-aware norm is at most `1 + 32 κ² α` times the flat one**, under the
hypotheses of `norm_ofFun_curlScaling_le_of_norm_sub_one_le`. -/
theorem norm_ofFun_covariantCurlScaling_le_of_norm_sub_one_le (e : ι → X)
    (W : LatticeLink X ι → unitary A) (sc : X → ℝ) (hsc : ∀ x, 0 < sc x) {α κ : ℝ}
    (hα : 0 ≤ α) (hκ : 1 ≤ κ) (hW : ∀ l, ‖((W l : unitary A) : A) - 1‖ ≤ α * sc l.site)
    (hgeo : ∀ p : LatticePlaquette X ι,
      sc (p.site + e p.dir1) ≤ κ * sc p.site ∧ sc (p.site + e p.dir2) ≤ κ * sc p.site)
    (Z : LatticeLink X ι → A) :
    ‖ScaledSup.ofFun (covariantCurlScaling e W sc hsc) Z‖ ≤
      (1 + 32 * κ ^ 2 * α) * ‖ScaledSup.ofFun (curlScaling e sc hsc) Z‖ := by
  set r := ‖ScaledSup.ofFun (curlScaling e sc hsc) Z‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  obtain ⟨hl, hp⟩ := (CurlNorm.norm_le_iff hr0).1 le_rfl
  simp only [ScaledSup.toFun_ofFun] at hl hp
  have hC : 0 ≤ 32 * κ ^ 2 * α := by positivity
  refine (CovariantCurlNorm.norm_le_iff (mul_nonneg (by positivity) hr0)).2
    ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · simp only [ScaledSup.toFun_ofFun]
    have hs := (hsc l.site).le
    calc ‖Z l‖ ≤ r * sc l.site := hl l
      _ ≤ (1 + 32 * κ ^ 2 * α) * r * sc l.site := by
        nlinarith [mul_nonneg (mul_nonneg hC hr0) hs]
  · simp only [ScaledSup.toFun_ofFun]
    obtain ⟨h₁, h₂, h₃, h₄⟩ := norm_sub_one_le_of_plaquette e W sc hα hκ hsc hW p (hgeo p)
    have hd := norm_covariantCurlC_sub_curlC_le_of_pathLinks e W Z p
      (norm_le_of_mem_pathLinks_plaquetteWord e sc hκ hr0 hsc p (hgeo p) hl) h₁ h₂ h₃ h₄
    calc ‖covariantCurlC e W Z p‖ =
          ‖(covariantCurlC e W Z p - curlC e Z p) + curlC e Z p‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖covariantCurlC e W Z p - curlC e Z p‖ + ‖curlC e Z p‖ := norm_add_le _ _
      _ ≤ 32 * (α * (κ * sc p.site)) * (r * (κ * sc p.site)) + r * sc p.site ^ 2 :=
          add_le_add hd (hp p)
      _ = (1 + 32 * κ ^ 2 * α) * r * sc p.site ^ 2 := by ring

section Layered

variable {L : ℕ} [NeZero L]

/-- On a domain sequence separated by `ϱ ≥ 4 L`, the layered scale `ℓ(x)⁻¹` changes by a factor at
most `L` from the base site of a plaquette to the two other sites of its boundary. -/
theorem inv_layerScale_add_single_le {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
    (Multiscale.layerScale L K Ω (p.site + Pi.single p.dir1 1))⁻¹ ≤
        L * (Multiscale.layerScale L K Ω p.site)⁻¹ ∧
      (Multiscale.layerScale L K Ω (p.site + Pi.single p.dir2 1))⁻¹ ≤
        L * (Multiscale.layerScale L K Ω p.site)⁻¹ := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  obtain ⟨-, h₁, h₂, -, -⟩ := Multiscale.torusDist_stencil_le_two p.site p.dir1 p.dir2
  exact ⟨Multiscale.inv_le_mul_inv_of_le_mul (Multiscale.layerScale_pos hL _)
      (Multiscale.layerScale_pos hL _)
      (Multiscale.layerScale_le_mul_of_torusDist_le_two NeZero.one_le
        hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ h₁),
    Multiscale.inv_le_mul_inv_of_le_mul (Multiscale.layerScale_pos hL _)
      (Multiscale.layerScale_pos hL _)
      (Multiscale.layerScale_le_mul_of_torusDist_le_two NeZero.one_le
        hΩ.isMultiscaleGeometry.nested hΩ.separated_of_one_le hϱ h₂)⟩

/-- Said first: no printed counterpart; the comparison of the norm of the premise (CMP 102b (43),
(46), PDF p. 285, flat curl) with the norm of the covariant gradient of CMP 99b (3.39) (PDF
p. 397). **The flat layered curl-aware norm is at most `1 + 32 L² α` times the covariant one** at
a background `U₀` whose links satisfy `‖U₀(l) − 1‖ ≤ α ℓ(l)⁻¹`, `ℓ = layerScale`, on a domain
sequence separated by `ϱ ≥ 4 L`. -/
theorem norm_ofFun_layerCurlScaling_le_of_norm_sub_one_le {N K Mc : ℕ} [NeZero N] {ϱ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {α : ℝ} (hα : 0 ≤ α)
    (hU₀ : ∀ l, ‖((U₀ l : unitary A) : A) - 1‖ ≤ α * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Z‖ ≤ (1 + 32 * (L : ℝ) ^ 2 * α) *
      ‖ScaledSup.ofFun (covariantCurlScaling (Pi.single · 1) U₀
        (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
        fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x)) Z‖ :=
  norm_ofFun_curlScaling_le_of_norm_sub_one_le (Pi.single · 1) U₀ _ _ hα
    (Nat.one_le_cast.2 NeZero.one_le) hU₀ (inv_layerScale_add_single_le hΩ hϱ) Z

/-- Said first: no printed counterpart (see `norm_ofFun_layerCurlScaling_le_of_norm_sub_one_le`).
**The covariant layered curl-aware norm at `U₀` is at most `1 + 32 L² α` times the flat one**
under the same hypotheses. -/
theorem norm_ofFun_covariantCurlScaling_layerScale_le_of_norm_sub_one_le {N K Mc : ℕ} [NeZero N]
    {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} (hΩ : IsDomainSequence L N K Mc ϱ Ω)
    (hϱ : 4 * (L : ℝ) ≤ ϱ) (U₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {α : ℝ} (hα : 0 ≤ α)
    (hU₀ : ∀ l, ‖((U₀ l : unitary A) : A) - 1‖ ≤ α * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) :
    ‖ScaledSup.ofFun (covariantCurlScaling (Pi.single · 1) U₀
        (fun x ↦ (Multiscale.layerScale L K Ω x)⁻¹)
        fun x ↦ inv_pos.2 (Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) x)) Z‖ ≤
      (1 + 32 * (L : ℝ) ^ 2 * α) * ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Z‖ :=
  norm_ofFun_covariantCurlScaling_le_of_norm_sub_one_le (Pi.single · 1) U₀ _ _ hα
    (Nat.one_le_cast.2 NeZero.one_le) hU₀ (inv_layerScale_add_single_le hΩ hϱ) Z

end Layered

end LatticeGauge
