/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.RandomField.LatticeMirror
public import GibbsMeasure.Specification.RandomField.PeriodicExtension
public import GibbsMeasure.Model.AbelianGauge.TorusReflection
public import GibbsMeasure.Model.AbelianGauge.DiagonalReflection

/-!
# Torus mirrors cover lattice mirrors

The split reflections of the finite tori (`SplitReflection.torusLink`, `torusSite` on the cubic
torus `(ℤ/2N)ᵈ`, and `SplitReflection.diagonal` on `ℤᵈ ⧸ Γ`) are covered by the mirrors of `ℤᵈ`
of `RandomField.LatticeMirror`, with the same directions and signs:

* `cubicTorusProj_coordinate_link`: the link mirror `x_μ = -1/2` covers `torusReflAt`;
* `cubicTorusProj_coordinate_site`: the site mirror `x_μ = 0` covers `hatReflAt`;
* `mk_diagonal`: the diagonal mirror `x_τ - x_σ = k` covers `diagRefl`.

A finite set of cells in the open positive half space of the lattice mirror lands in the upper
cells of the torus mirror once the torus is large (`eventually_image_subset_torusUpperCells`,
`eventually_image_subset_torusSiteUpperCells`, `torusCell_mem_diagonalUpperCells`). With
`IsReflectionPositiveOn.map_periodicExtension`, reflection positivity of torus laws on their
upper cells becomes the eventual positivity of the extended laws used by the infinite-volume
assembly (`eventually_isReflectionPositiveOn_map_periodicExtension_link`).
-/

@[expose] public section

open MeasureTheory Filter Set Finset LatticeGauge MeasureTheory.GibbsMeasure

namespace CubicalCochain

variable {d : ℕ}

/-! ### The cubic torus -/

/-- The projection of `ℤᵈ` onto the cubic torus `(ℤ/2N)ᵈ`. -/
def cubicTorusProj (N : ℕ) (x : Fin d → ℤ) : Fin d → ZMod (2 * N) :=
  fun i ↦ (x i : ZMod (2 * N))

theorem cubicTorusProj_add_single (N : ℕ) (x : Fin d → ℤ) (i : Fin d) :
    cubicTorusProj N (x + Pi.single i 1) = cubicTorusProj N x + Pi.single i 1 := by
  funext j
  simp only [cubicTorusProj, Pi.add_apply, Pi.single_apply, Int.cast_add]
  split_ifs <;> simp

/-- **The link mirror `x_μ = -1/2` of `ℤᵈ` covers the link reflection of the cubic torus.** -/
theorem cubicTorusProj_coordinate_link (N : ℕ) (μ : Fin d) (x : Fin d → ℤ) :
    cubicTorusProj N ((LatticeReflection.coordinatePlane μ (-1)).toFun x) =
      torusReflAt N μ (cubicTorusProj N x) := by
  funext j
  simp only [cubicTorusProj, LatticeReflection.coordinatePlane_apply, torusReflAt_apply,
    Function.update_apply]
  split_ifs <;> push_cast <;> rfl

/-- **The site mirror `x_μ = 0` of `ℤᵈ` covers the site reflection of the cubic torus.** -/
theorem cubicTorusProj_coordinate_site (N : ℕ) (μ : Fin d) (x : Fin d → ℤ) :
    cubicTorusProj N ((LatticeReflection.coordinatePlane μ 0).toFun x) =
      hatReflAt N μ (cubicTorusProj N x) := by
  funext j
  simp only [cubicTorusProj, LatticeReflection.coordinatePlane_apply, hatReflAt_apply,
    Function.update_apply]
  split_ifs <;> push_cast <;> simp

theorem coordinate_dirs (N : ℕ) (μ : Fin d) (a : ℤ) :
    (LatticeReflection.coordinatePlane μ a).dirs = (LatticeReflection.torusLink N μ).dirs :=
  rfl

theorem coordinate_sign (N : ℕ) (μ : Fin d) (a : ℤ) :
    (LatticeReflection.coordinatePlane μ a).sign = (LatticeReflection.torusLink N μ).sign :=
  rfl

/-- The `μ` coordinate of the image of a nonnegative integer below `2N` is that integer. -/
theorem val_cubicTorusProj {N : ℕ} {x : Fin d → ℤ} {μ : Fin d} (h0 : 0 ≤ x μ)
    (hN : x μ < 2 * N) : (cubicTorusProj N x μ).val = (x μ).toNat := by
  rw [cubicTorusProj, show (x μ : ZMod (2 * N)) = (((x μ).toNat : ℕ) : ZMod (2 * N)) by
    rw [← Int.cast_natCast (R := ZMod (2 * N)), Int.toNat_of_nonneg h0]]
  exact ZMod.val_natCast_of_lt (by omega)

/-- A cell of `ℤᵈ` with all vertices in `x_μ > -1/2` and `x_μ + 1 < N` lies, on the cubic torus,
in the upper cells of the link reflection. -/
theorem torusCell_mem_torusUpperCells {N : ℕ} {μ : Fin d} {n : ℕ}
    {c : CubicalCell (Fin d → ℤ) (Fin d) n} (hc : c ∈ halfSpaceCells (Pi.single μ 1) (-1) n)
    (hN : c.site μ + 1 < N) :
    RandomField.torusCell (cubicTorusProj N) n c ∈ torusUpperCells N μ n := by
  have h0 : 0 ≤ c.site μ := by
    simp only [halfSpaceCells, mem_ofPred_eq, Pi.single_apply] at hc
    have : ∑ i ∈ (c.dirs : Finset (Fin d)), min 0 (if i = μ then (1 : ℤ) else 0) = 0 :=
      sum_eq_zero fun i _ ↦ by split_ifs <;> simp
    rw [this] at hc
    simp at hc
    omega
  have hval := val_cubicTorusProj (N := N) h0 (by omega)
  refine ⟨?_, fun _ ↦ ?_⟩
  · change (cubicTorusProj N c.site μ).val < N
    omega
  · have h1 : cubicTorusProj N c.site μ + 1 = cubicTorusProj N (c.site + Pi.single μ 1) μ := by
      simp [cubicTorusProj]
    change (cubicTorusProj N c.site μ + 1).val < N
    rw [h1, val_cubicTorusProj (by simp; omega) (by simp; omega)]
    simp only [Pi.add_apply, Pi.single_eq_same]
    omega

/-- **Finite sets of positive cells lie eventually in the torus upper half** of the link
reflection. -/
theorem eventually_image_subset_torusUpperCells (μ : Fin d) {n : ℕ}
    (Λ : Finset (CubicalCell (Fin d → ℤ) (Fin d) n))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (Pi.single μ 1) (-1) n) :
    ∀ᶠ N in atTop, RandomField.torusCell (cubicTorusProj N) n '' Λ ⊆ torusUpperCells N μ n := by
  refine eventually_atTop.2 ⟨Λ.sup fun c ↦ (c.site μ + 2).toNat, fun N hN ↦ ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have := (Finset.le_sup (f := fun c ↦ (c.site μ + 2).toNat) hc).trans hN
  exact torusCell_mem_torusUpperCells (hΛ hc) (by omega)

/-- A cell of `ℤᵈ` with all vertices in `x_μ > 0` and `x_μ < N` lies, on the cubic torus, in the
upper cells of the site reflection. -/
theorem torusCell_mem_torusSiteUpperCells {N : ℕ} {μ : Fin d} {n : ℕ}
    {c : CubicalCell (Fin d → ℤ) (Fin d) n} (hc : c ∈ halfSpaceCells (Pi.single μ 1) 0 n)
    (hN : c.site μ < N) :
    RandomField.torusCell (cubicTorusProj N) n c ∈ torusSiteUpperCells N μ n := by
  have h1 : 1 ≤ c.site μ := by
    simp only [halfSpaceCells, mem_ofPred_eq, Pi.single_apply] at hc
    have : ∑ i ∈ (c.dirs : Finset (Fin d)), min 0 (if i = μ then (1 : ℤ) else 0) = 0 :=
      sum_eq_zero fun i _ ↦ by split_ifs <;> simp
    rw [this] at hc
    simp at hc
    omega
  have hval := val_cubicTorusProj (N := N) (by omega : 0 ≤ c.site μ) (by omega)
  refine ⟨?_, fun _ ↦ ?_⟩
  · change (cubicTorusProj N c.site μ).val < N
    omega
  · change 0 < (cubicTorusProj N c.site μ).val
    omega

/-- **Finite sets of positive cells lie eventually in the torus upper half** of the site
reflection. -/
theorem eventually_image_subset_torusSiteUpperCells (μ : Fin d) {n : ℕ}
    (Λ : Finset (CubicalCell (Fin d → ℤ) (Fin d) n))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (Pi.single μ 1) 0 n) :
    ∀ᶠ N in atTop,
      RandomField.torusCell (cubicTorusProj N) n '' Λ ⊆ torusSiteUpperCells N μ n := by
  refine eventually_atTop.2 ⟨Λ.sup fun c ↦ (c.site μ + 1).toNat, fun N hN ↦ ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  have := (Finset.le_sup (f := fun c ↦ (c.site μ + 1).toNat) hc).trans hN
  exact torusCell_mem_torusSiteUpperCells (hΛ hc) (by omega)

/-- **Torus reflection positivity becomes eventual positivity of the extended laws** at the link
mirror `x_μ = -1/2`: torus laws `ρ i` on tori of sides `2 N i → ∞`, reflection positive on the
upper cells of the link reflection, extend periodically to laws reflection positive on each
finite set of positive cells of `ℤᵈ`, eventually. -/
theorem eventually_isReflectionPositiveOn_map_periodicExtension_link {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (μ : Fin d) {n : ℕ}
    {ρ : (i : ℕ) → Measure (CubicalCell (Fin d → ZMod (2 * N i)) (Fin d) n → ℝ)}
    (hρ : ∀ i, RandomField.IsReflectionPositiveOn (ρ i)
      (pullback (R := ℝ) (torusReflAt (N i) μ) (LatticeReflection.torusLink (N i) μ).dirs
        (LatticeReflection.torusLink (N i) μ).sign (Pi.single · 1) n)
      (torusUpperCells (N i) μ n))
    (Λ : Finset (CubicalCell (Fin d → ℤ) (Fin d) n))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (Pi.single μ 1) (-1) n) :
    ∀ᶠ i in atTop, RandomField.IsReflectionPositiveOn
      ((ρ i).map (RandomField.periodicExtension (cubicTorusProj (N i)) n))
      (pullback (R := ℝ) (LatticeReflection.coordinatePlane μ (-1)).toFun
        (LatticeReflection.coordinatePlane μ (-1)).dirs
        (LatticeReflection.coordinatePlane μ (-1)).sign
        (unitStep (Fin d)) n) Λ := by
  filter_upwards [hN.eventually (eventually_image_subset_torusUpperCells μ Λ hΛ)] with i hi
  exact RandomField.IsReflectionPositiveOn.map_periodicExtension
    (fun x j ↦ cubicTorusProj_add_single (N i) x j)
    (fun x ↦ cubicTorusProj_coordinate_link (N i) μ x)
    ((LatticeReflection.coordinatePlane μ (-1)).continuous_pullback n).measurable
    ((hρ i).mono hi)

/-- **Torus reflection positivity becomes eventual positivity of the extended laws** at the site
mirror `x_μ = 0`. -/
theorem eventually_isReflectionPositiveOn_map_periodicExtension_site {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (μ : Fin d) {n : ℕ}
    {ρ : (i : ℕ) → Measure (CubicalCell (Fin d → ZMod (2 * N i)) (Fin d) n → ℝ)}
    (hρ : ∀ i, RandomField.IsReflectionPositiveOn (ρ i)
      (pullback (R := ℝ) (hatReflAt (N i) μ) (LatticeReflection.torusLink (N i) μ).dirs
        (LatticeReflection.torusLink (N i) μ).sign (Pi.single · 1) n)
      (torusSiteUpperCells (N i) μ n))
    (Λ : Finset (CubicalCell (Fin d → ℤ) (Fin d) n))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (Pi.single μ 1) 0 n) :
    ∀ᶠ i in atTop, RandomField.IsReflectionPositiveOn
      ((ρ i).map (RandomField.periodicExtension (cubicTorusProj (N i)) n))
      (pullback (R := ℝ) (LatticeReflection.coordinatePlane μ 0).toFun
        (LatticeReflection.coordinatePlane μ 0).dirs (LatticeReflection.coordinatePlane μ 0).sign
        (unitStep (Fin d)) n) Λ := by
  filter_upwards [hN.eventually (eventually_image_subset_torusSiteUpperCells μ Λ hΛ)] with i hi
  exact RandomField.IsReflectionPositiveOn.map_periodicExtension
    (fun x j ↦ cubicTorusProj_add_single (N i) x j)
    (fun x ↦ cubicTorusProj_coordinate_site (N i) μ x)
    ((LatticeReflection.coordinatePlane μ 0).continuous_pullback n).measurable
    ((hρ i).mono hi)

/-! ### Diagonal mirrors of quotient lattices -/

/-- **The diagonal mirror `x_τ - x_σ = k` of `ℤᵈ` covers the diagonal reflection of `ℤᵈ ⧸ Γ`.** -/
theorem mk_diagonal {Γ : AddSubgroup (Fin d → ℤ)} {τ σ : Fin d} (hτσ : τ ≠ σ) (k : ℤ)
    (hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ) (x : Fin d → ℤ) :
    ((LatticeReflection.diagonalPlane hτσ k).toFun x : (Fin d → ℤ) ⧸ Γ) =
      diagRefl τ σ k hswap (x : (Fin d → ℤ) ⧸ Γ) := by
  rw [diagRefl_mk]
  congr 1
  funext j
  simp only [LatticeReflection.diagonalPlane_apply, Pi.add_apply, Function.comp_apply,
    Pi.smul_apply, Pi.single_apply, Equiv.swap_apply_def, smul_eq_mul, sub_eq_add_neg]
  split_ifs <;> subst_vars <;> simp_all

/-- A cell of `ℤᵈ` with all vertices in `x_τ - x_σ > k` and diagonal height below `m - 1` lies,
on `ℤᵈ ⧸ Γ`, in the upper cells of the diagonal split reflection. -/
theorem torusCell_mem_diagonalUpperCells {Γ : AddSubgroup (Fin d → ℤ)} {m : ℕ} {τ σ : Fin d}
    (hdvd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (hτσ : τ ≠ σ) {k : ℤ} {n : ℕ}
    {c : CubicalCell (Fin d → ℤ) (Fin d) n}
    (hc : c ∈ halfSpaceCells (diagonalNormal τ σ) (2 * k) n)
    (hm : c.site τ - c.site σ - k + 2 ≤ m) :
    RandomField.torusCell (QuotientAddGroup.mk (s := Γ)) n c ∈
      diagonalUpperCells τ σ k hdvd n := by
  set v := c.site τ - c.site σ - k
  have hmin : ∑ i ∈ (c.dirs : Finset (Fin d)), min 0 (diagonalNormal τ σ i) =
      if σ ∈ (c.dirs : Finset (Fin d)) then -1 else 0 := by
    have hval : ∀ i, min 0 (diagonalNormal τ σ i) = if i = σ then -1 else 0 := fun i ↦ by
      simp only [diagonalNormal, Pi.sub_apply, Pi.single_apply]
      split_ifs <;> subst_vars <;> simp_all
    simp only [hval, sum_ite_eq']
  have hsite : ∑ i, diagonalNormal τ σ i * c.site i = c.site τ - c.site σ := by
    simp [diagonalNormal, sub_mul, sum_sub_distrib, Pi.single_apply]
  simp only [halfSpaceCells, mem_ofPred_eq, hmin, hsite] at hc
  have hv1 : 1 ≤ v ∧ (σ ∈ (c.dirs : Finset (Fin d)) → 2 ≤ v) := by
    constructor <;> [skip; intro hσ] <;> split_ifs at hc <;> omega
  have hcoord : (diagCoord τ σ k hdvd (c.site : (Fin d → ℤ) ⧸ Γ)).val = v.toNat := by
    rw [diagCoord_mk, show (v : ZMod (2 * m)) = ((v.toNat : ℕ) : ZMod (2 * m)) by
      rw [← Int.cast_natCast (R := ZMod (2 * m)), Int.toNat_of_nonneg (by omega)]]
    exact ZMod.val_natCast_of_lt (by omega)
  change (diagCoord τ σ k hdvd (c.site : (Fin d → ℤ) ⧸ Γ)).val ≤ m ∧
    (σ ∈ (c.dirs : Finset (Fin d)) → 0 < (diagCoord τ σ k hdvd (c.site : (Fin d → ℤ) ⧸ Γ)).val) ∧
    (τ ∈ (c.dirs : Finset (Fin d)) → (diagCoord τ σ k hdvd (c.site : (Fin d → ℤ) ⧸ Γ)).val < m) ∧
    (τ ∉ (c.dirs : Finset (Fin d)) → σ ∉ (c.dirs : Finset (Fin d)) →
      0 < (diagCoord τ σ k hdvd (c.site : (Fin d → ℤ) ⧸ Γ)).val ∧
        (diagCoord τ σ k hdvd (c.site : (Fin d → ℤ) ⧸ Γ)).val < m)
  rw [hcoord]
  omega

/-- **Finite sets of positive cells lie eventually in the upper half** of the diagonal split
reflections of quotient lattices `ℤᵈ ⧸ Γ i` with `m i → ∞`. -/
theorem eventually_image_subset_diagonalUpperCells {Γ : ℕ → AddSubgroup (Fin d → ℤ)}
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {τ σ : Fin d}
    (hdvd : ∀ i, ∀ γ ∈ Γ i, (2 * m i : ℤ) ∣ γ τ - γ σ) (hτσ : τ ≠ σ) (k : ℤ) {n : ℕ}
    (Λ : Finset (CubicalCell (Fin d → ℤ) (Fin d) n))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (diagonalNormal τ σ) (2 * k) n) :
    ∀ᶠ i in atTop, RandomField.torusCell (QuotientAddGroup.mk (s := Γ i)) n '' Λ ⊆
      diagonalUpperCells τ σ k (hdvd i) n := by
  filter_upwards [hm.eventually_ge_atTop (Λ.sup fun c ↦ (c.site τ - c.site σ - k + 2).toNat)]
    with i hi
  rintro _ ⟨c, hc, rfl⟩
  have := (Finset.le_sup (f := fun c ↦ (c.site τ - c.site σ - k + 2).toNat) hc).trans hi
  exact torusCell_mem_diagonalUpperCells (hdvd i) hτσ (hΛ hc) (by omega)

/-- **Reflection positivity on adapted tori becomes eventual positivity of the extended laws** at
the diagonal mirror `x_τ - x_σ = k`: torus laws `ρ i` on `ℤᵈ ⧸ Γ i`, `Γ i` split along
`e_τ - e_σ` with half period `m i → ∞`, reflection positive on the upper cells of the diagonal
split reflection, extend periodically to laws eventually reflection positive on each finite set
of positive cells of `ℤᵈ`. -/
theorem eventually_isReflectionPositiveOn_map_periodicExtension_diagonal
    {Γ : ℕ → AddSubgroup (Fin d → ℤ)} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) {τ σ : Fin d}
    (hdvd : ∀ i, ∀ γ ∈ Γ i, (2 * m i : ℤ) ∣ γ τ - γ σ)
    (hswap : ∀ i, ∀ γ ∈ Γ i, γ ∘ Equiv.swap τ σ ∈ Γ i) (hτσ : τ ≠ σ) (k : ℤ) {n : ℕ}
    {ρ : (i : ℕ) → Measure (CubicalCell ((Fin d → ℤ) ⧸ Γ i) (Fin d) n → ℝ)}
    (hρ : ∀ i, RandomField.IsReflectionPositiveOn (ρ i)
      (pullback (R := ℝ) (diagRefl τ σ k (hswap i)) (Equiv.swap τ σ) 1
        (QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ)) n)
      (diagonalUpperCells τ σ k (hdvd i) n))
    (Λ : Finset (CubicalCell (Fin d → ℤ) (Fin d) n))
    (hΛ : (Λ : Set _) ⊆ halfSpaceCells (diagonalNormal τ σ) (2 * k) n) :
    ∀ᶠ i in atTop, RandomField.IsReflectionPositiveOn
      ((ρ i).map (RandomField.periodicExtension (QuotientAddGroup.mk (s := Γ i)) n))
      (pullback (R := ℝ) (LatticeReflection.diagonalPlane hτσ k).toFun (Equiv.swap τ σ) 1
        (unitStep (Fin d)) n) Λ := by
  filter_upwards [eventually_image_subset_diagonalUpperCells hm hdvd hτσ k Λ hΛ] with i hi
  exact RandomField.IsReflectionPositiveOn.map_periodicExtension
    (e' := QuotientAddGroup.mk ∘ (Pi.single · 1 : Fin d → Fin d → ℤ))
    (fun x j ↦ by simp [QuotientAddGroup.mk_add])
    (fun x ↦ mk_diagonal hτσ k (hswap i) x)
    ((LatticeReflection.diagonalPlane hτσ k).continuous_pullback n).measurable
    ((hρ i).mono hi)

end CubicalCochain
