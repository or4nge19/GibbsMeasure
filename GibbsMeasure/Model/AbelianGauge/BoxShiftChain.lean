/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.BoxReduction

/-!
# The exact two-layer expansion of a box slab integrand

QED3.tex 31a47c5:3995–4019 (the proof of thm:diag-polynomial-reduction): eliminate lowest planes,
then highest planes, then apply the final thin-layer recursions. Every step is an exact identity
with shifted bosonic factors (eq:diag-outer-identity holds "for every `Φ` entire in the plaquette
variables and bounded on each tube", :3889–3891), so the whole chain is one exact expansion
(`BoxShiftsTo`), chosen once on `ℤ^{n+1}` and valid on every torus injective on the box:

* `IsBoxSlab.exists_shiftsTo_lowestPlane`, `IsBoxSlab.exists_shiftsTo_highestPlane`: one exact
  outer-plane step on box slab integrands;
* `IsBoxSlab.exists_shiftsTo_twoPlane`: every box slab integrand expands exactly into box
  integrands of two adjacent planes, with integer shifts;
* `IsBoxSlab.exists_shiftsTo_twoLayer`: every box slab integrand expands exactly into two-layer
  box integrands (`IsBoxTwoLayer`, the class `𝒫₁(c)` on `ℤ^{n+1}`), with integer shifts.

The error in a tilted law is then taken once, on the final two-layer terms only
(`BoxShiftsTo.boxReducesTo` for the error of the whole chain at once), and any further factor
entire and bounded on tubes (a curvature character `φ_β`) may ride along inside `Φ`.
-/

@[expose] public section

noncomputable section

open CubicalCell CubicalCochain ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ} {B : Finset (Fin (n + 1) → ℤ)} {s : Type*} [Fintype s] [DecidableEq s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle) {r : ℝ}

variable [LinearOrder (BoxSpinor B s)]

/-- **One exact lowest-plane elimination** on box slab integrands. -/
theorem IsBoxSlab.exists_shiftsTo_lowestPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ D : ℕ}
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo (ℓ + 2) (D + (4 * n + 7)) Y) :
    ∃ L, (∀ x ∈ L, IsBoxSlab B s μ (lo + 1) (ℓ + 1) D x.1) ∧ BoxShiftsTo γ w ρ M τ₀ Y L :=
  hY.elim fun y hy ↦ (exists_boxFields_of_subset (boxSlabLinks_mono (by omega :
    D + 3 ≤ D + (4 * n + 7))) hy.1).elim fun y₀ hy₀ ↦
      (exists_boxShiftsTo_lowestPlane γ w ρ M τ₀ hγ hw hρ hn μ lo ℓ D (y := y₀)
        (boxFields_mono (fun q hq ↦ by exact ⟨hq.1, hq.2.1, hq.2.2.mono (by omega)⟩)
          hy₀.1)).elim fun _ h ↦ h.elim fun y' h ↦ h.elim fun _ hκ ↦ ⟨_, fun x hx ↦
            (List.mem_ofFn.1 hx).elim fun a ha ↦ ha ▸ ⟨y' a, hκ.1 a, rfl⟩,
            (congrArg (fun Z ↦ BoxShiftsTo γ w ρ M τ₀ Z _) (hy.2.trans hy₀.2.symm)).mpr hκ.2⟩

/-- **One exact highest-plane elimination** on box slab integrands. -/
theorem IsBoxSlab.exists_shiftsTo_highestPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ D : ℕ}
    {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo (ℓ + 2) (D + (4 * n + 7)) Y) :
    ∃ L, (∀ x ∈ L, IsBoxSlab B s μ lo (ℓ + 1) D x.1) ∧ BoxShiftsTo γ w ρ M τ₀ Y L :=
  hY.elim fun y hy ↦ (exists_boxFields_of_subset (boxSlabLinks_mono (by omega :
    D + 3 ≤ D + (4 * n + 7))) hy.1).elim fun y₀ hy₀ ↦
      (exists_boxShiftsTo_highestPlane γ w ρ M τ₀ hγ hw hρ hn μ lo ℓ D (y := y₀)
        (boxFields_mono (fun q hq ↦ by exact ⟨hq.1, hq.2.1, hq.2.2.mono (by omega)⟩)
          hy₀.1)).elim fun _ h ↦ h.elim fun y' h ↦ h.elim fun _ hκ ↦ ⟨_, fun x hx ↦
            (List.mem_ofFn.1 hx).elim fun a ha ↦ ha ▸ ⟨y' a, hκ.1 a, rfl⟩,
            (congrArg (fun Z ↦ BoxShiftsTo γ w ρ M τ₀ Z _) (hy.2.trans hy₀.2.symm)).mpr hκ.2⟩

/-- Membership in a bound list of shifted terms. -/
theorem exists_mem_of_mem_flatMap_map {α β γ' : Type*} [Add γ'] {L : List (α × γ')}
    {L' : α × γ' → List (β × γ')} {z : β × γ'}
    (hz : z ∈ L.flatMap fun x ↦ (L' x).map fun z ↦ (z.1, x.2 + z.2)) :
    ∃ x ∈ L, ∃ z' ∈ L' x, z.1 = z'.1 := by
  obtain ⟨x, hx, hz⟩ := List.mem_flatMap.1 hz
  obtain ⟨z', hz', rfl⟩ := List.mem_map.1 hz
  exact ⟨x, hx, z', hz', rfl⟩

/-- **The exact expansion of a box slab integrand into two planes** (the outer phase of
[LP1, thm:diag-polynomial-reduction], QED3.tex 31a47c5:3995–4002): an integrand of the slab
`lo, …, lo + ℓ` at depth `D + (ℓ - 1)(4n + 7)` expands exactly, on every torus injective on the
box and for every factor entire and bounded on tubes, into integrands of the two planes
`lo + d, lo + d + 1` at depth `D` with integer shifts, for every `d + 1 ≤ ℓ`. -/
theorem IsBoxSlab.exists_shiftsTo_twoPlane
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ)
    (hd : d + 1 ≤ ℓ) {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ L, (∀ x ∈ L, IsBoxSlab B s μ (lo + d) 1 D x.1) ∧ BoxShiftsTo γ w ρ M τ₀ Y L := by
  have hlow : ∀ (e : ℕ) (lo : ℤ) (E k : ℕ)
      (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)), 1 ≤ k →
      IsBoxSlab B s μ lo (k + e) (E + e * (4 * n + 7)) Y →
        ∃ L, (∀ x ∈ L, IsBoxSlab B s μ (lo + e) k E x.1) ∧ BoxShiftsTo γ w ρ M τ₀ Y L := by
    intro e
    induction e with
    | zero =>
      intro lo E k Y _ hY
      exact ⟨[(Y, 0)], fun x hx ↦ by rw [List.mem_singleton.1 hx]; simpa using hY,
        BoxShiftsTo.refl γ w ρ M τ₀ Y⟩
    | succ e ih =>
      intro lo E k Y hk hY
      have hY' : IsBoxSlab B s μ lo (k + e - 1 + 2) (E + e * (4 * n + 7) + (4 * n + 7)) Y := by
        rw [show k + e - 1 + 2 = k + (e + 1) by omega,
          show E + e * (4 * n + 7) + (4 * n + 7) = E + (e + 1) * (4 * n + 7) by ring]
        exact hY
      obtain ⟨L₁, hL₁, h₁⟩ := hY'.exists_shiftsTo_lowestPlane γ w ρ M τ₀ hγ hw hρ hn
      choose! L' hL' using fun x (hx : x ∈ L₁) ↦ ih (lo + 1) E k x.1 hk (by
        rw [show k + e = k + e - 1 + 1 by omega]
        exact hL₁ x hx)
      refine ⟨_, fun z hz ↦ ?_, h₁.bind fun x hx ↦ (hL' x hx).2⟩
      obtain ⟨x, hx, z', hz', hzz⟩ := exists_mem_of_mem_flatMap_map hz
      rw [hzz, show lo + ((e + 1 : ℕ) : ℤ) = lo + 1 + (e : ℤ) by push_cast; ring]
      exact (hL' x hx).1 z' hz'
  have hhigh : ∀ (e : ℕ) (E k : ℕ)
      (Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)), 1 ≤ k →
      IsBoxSlab B s μ (lo + d) (k + e) (E + e * (4 * n + 7)) Y →
        ∃ L, (∀ x ∈ L, IsBoxSlab B s μ (lo + d) k E x.1) ∧ BoxShiftsTo γ w ρ M τ₀ Y L := by
    intro e
    induction e with
    | zero =>
      intro E k Y _ hY
      exact ⟨[(Y, 0)], fun x hx ↦ by rw [List.mem_singleton.1 hx]; simpa using hY,
        BoxShiftsTo.refl γ w ρ M τ₀ Y⟩
    | succ e ih =>
      intro E k Y hk hY
      have hY' : IsBoxSlab B s μ (lo + d) (k + e - 1 + 2)
          (E + e * (4 * n + 7) + (4 * n + 7)) Y := by
        rw [show k + e - 1 + 2 = k + (e + 1) by omega,
          show E + e * (4 * n + 7) + (4 * n + 7) = E + (e + 1) * (4 * n + 7) by ring]
        exact hY
      obtain ⟨L₁, hL₁, h₁⟩ := hY'.exists_shiftsTo_highestPlane γ w ρ M τ₀ hγ hw hρ hn
      choose! L' hL' using fun x (hx : x ∈ L₁) ↦ ih E k x.1 hk (by
        rw [show k + e = k + e - 1 + 1 by omega]
        exact hL₁ x hx)
      refine ⟨_, fun z hz ↦ ?_, h₁.bind fun x hx ↦ (hL' x hx).2⟩
      obtain ⟨x, hx, z', hz', hzz⟩ := exists_mem_of_mem_flatMap_map hz
      rw [hzz]
      exact (hL' x hx).1 z' hz'
  have hY' : IsBoxSlab B s μ lo ((ℓ - d) + d)
      ((D + (ℓ - d - 1) * (4 * n + 7)) + d * (4 * n + 7)) Y := by
    rw [show ℓ - d + d = ℓ by omega, show D + (ℓ - d - 1) * (4 * n + 7) + d * (4 * n + 7) =
      D + (ℓ - 1) * (4 * n + 7) by
        rw [add_assoc, ← add_mul, show ℓ - d - 1 + d = ℓ - 1 by omega]]
    exact hY
  obtain ⟨L₁, hL₁, h₁⟩ := hlow d lo _ (ℓ - d) Y (by omega) hY'
  choose! L' hL' using fun x (hx : x ∈ L₁) ↦ hhigh (ℓ - d - 1) D 1 x.1 le_rfl (by
    rw [show 1 + (ℓ - d - 1) = ℓ - d by omega]
    exact hL₁ x hx)
  refine ⟨_, fun z hz ↦ ?_, h₁.bind fun x hx ↦ (hL' x hx).2⟩
  obtain ⟨x, hx, z', hz', hzz⟩ := exists_mem_of_mem_flatMap_map hz
  rw [hzz]
  exact (hL' x hx).1 z' hz'

/-- **[QED3, thm:diag-polynomial-reduction] on `ℤ^{n+1}`, exact form** (QED3.tex 31a47c5:3995–4019
for the box integrands): a box integrand of the slab `lo, …, lo + ℓ` at depth
`D + 8n + 5 + (ℓ - 1)(4n + 7)` expands exactly, on every torus injective on the box and for every
factor entire and bounded on tubes, into two-layer box integrands at the link plane between
`lo + d` and `lo + d + 1` with integer shifts, for every `d + 1 ≤ ℓ`. -/
theorem IsBoxSlab.exists_shiftsTo_twoLayer
    (hγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hw : ∀ i, w i ≠ 0)
    (hρ : ρ ^ 2 ≠ 1) (hn : 0 < n) {μ : Fin (n + 1)} {lo : ℤ} {ℓ : ℕ} (D d : ℕ)
    (hd : d + 1 ≤ ℓ) {Y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (hY : IsBoxSlab B s μ lo ℓ (D + 8 * n + 5 + (ℓ - 1) * (4 * n + 7)) Y) :
    ∃ L, (∀ x ∈ L, IsBoxTwoLayer B s μ (lo + d) D x.1) ∧ BoxShiftsTo γ w ρ M τ₀ Y L := by
  obtain ⟨L₁, hL₁, h₁⟩ := hY.exists_shiftsTo_twoPlane γ w ρ M τ₀ hγ hw hρ hn (D + 8 * n + 5) d hd
  choose! Y' hY' using fun x (hx : x ∈ L₁) ↦ (hL₁ x hx).exists_twoLayer γ w ρ M τ₀ hγ hw hρ
  refine ⟨_, fun z hz ↦ ?_, h₁.bind (L' := fun x ↦ [(Y' x, 0)]) fun x hx ↦
    BoxShiftsTo.of_boxEquiv (hY' x hx).2⟩
  obtain ⟨x, hx, z', hz', hzz⟩ := exists_mem_of_mem_flatMap_map hz
  rw [hzz, List.mem_singleton.1 hz']
  exact (hY' x hx).1

end AbelianGauge
