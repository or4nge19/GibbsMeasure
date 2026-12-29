/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CubicBackground
public import GibbsMeasure.Model.AbelianGauge.ChamberMirrorTorus
public import GibbsMeasure.Specification.RandomField.PeriodicExtension
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Isometry

/-!
# The cells of half-integer width of the rectangular tori

For an odd width numerator `p` and side counts `K`, the rectangular torus `∏ μ, ℤ/(K μ p)` carries
`2 K μ` cells of width `p/2` in the direction `μ`: the cell `J` is the open interval
`(pJ/2, p(J+1)/2)` of the coordinate. Their walls alternate between site planes `x ≡ 0 (mod p)`
and link planes `x + ½ ≡ (p + 1)/2 (mod p)` ([VT] L449–453, L482–486; [RR] L483–498).

* `baseCellPlaquettes p`: the plaquettes of the base cell `(0, p/2)³` of `ℤ³`;
* `IsHalfCellObservable p O`: a real, measurable function of the covering field depending only on
  the base cell, of growth `C e^{(1/2 - ε) ∑_{base cell} F²}` ([LP1] `eq:slab-integrand-growth`);
* `halfWall p K κ`: the wall map of the cell `κ`, `x ↦ x + ip` (`κ_μ = 2i`) or `x ↦ (i + 1)p - x`
  (`κ_μ = 2i + 1`) in each direction, a lattice isometry carrying the base cell onto the cell `κ`;
* `halfCellCopy p K κ O`: the copy in the cell `κ` of a base-cell observable, as a function of
  the torus field;
* `halfTorusFunctional p K w ρ M r G = ∫ G(F(c)) e^{-‖F‖²/2} |det 𝒟̄|² dc`, the unnormalized
  functional of the Pauli chamber weight with the antiperiodic background.

These are the objects of the chessboard estimate at half-integer width, the fold positivity and
the fold bound across side counts consumed by [VT] Theorem A (9) (`eq:transfer-general`,
`eq:transfer-fold-trace`, `eq:transfer-fold-upper`).

## References

* [VT] *Volume transfer and component cumulants for lattice QED in three dimensions*
  (`QED3/Submanuscripts/Volume transfer (VT1)/VTM1.tex`), §3.1, L449–453, L482–535, L586–638.
* [RR] *Reference response* (`QED3/Submanuscripts/Reference response (RR1)/RRM1.tex`), L483–498.
* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex`), §4.
-/

@[expose] public section

noncomputable section

open Finset CubicalCochain MeasureTheory

namespace AbelianGauge

/-- **The plaquettes of the base cell `(0, p/2)³` of `ℤ³`**: in every direction `μ`, a plaquette
spanning `μ` lies between the walls (`0 ≤ 2x_μ`, `2(x_μ + 1) ≤ p`), and one not spanning `μ` lies
strictly between them (`0 < 2x_μ < p`). -/
def baseCellPlaquettes (p : ℕ) : Set (CubicalCell (Fin 3 → ℤ) (Fin 3) 2) :=
  {σ | ∀ μ, (μ ∈ (σ.dirs : Finset (Fin 3)) → 0 ≤ 2 * σ.site μ ∧ 2 * (σ.site μ + 1) ≤ p) ∧
    (μ ∉ (σ.dirs : Finset (Fin 3)) → 0 < 2 * σ.site μ ∧ 2 * σ.site μ < p)}

/-- **The base-cell observables** ([VT] L500–535, [LP1] `eq:slab-integrand-growth`): real,
measurable functions of the covering field depending only on the plaquettes of the base cell, of
growth `C e^{(1/2 - ε) ∑_{σ ∈ base cell} F σ²}`, `0 < ε ≤ 1/2`. -/
structure IsHalfCellObservable (p : ℕ) (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) :
    Prop where
  eq_of_eqOn : ∀ F F', (∀ σ ∈ baseCellPlaquettes p, F σ = F' σ) → O F = O F'
  measurable : Measurable O
  growth : ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ F,
    |O F| ≤ C * Real.exp ((1 / 2 - ε) * ∑' σ, (baseCellPlaquettes p).indicator (F · ^ 2) σ)

/-- **Constants are base-cell observables** (witness of the class). -/
theorem isHalfCellObservable_const (p : ℕ) (a : ℝ) : IsHalfCellObservable p fun _ ↦ a where
  eq_of_eqOn _ _ _ := rfl
  measurable := measurable_const
  growth := ⟨|a|, 1 / 2, abs_nonneg a, by norm_num, le_rfl, fun F ↦ by
    rw [sub_self, zero_mul, Real.exp_zero, mul_one]⟩

variable (p : ℕ) (K : Fin 3 → ℕ)

/-- The wall map of the cell `J` of a direction on the coordinate: `x ↦ x + ip` for `J = 2i`,
`x ↦ (i + 1) p - x` for `J = 2i + 1`. -/
def halfWallCoord (μ : Fin 3) (J : ℕ) (x : ZMod (K μ * p)) : ZMod (K μ * p) :=
  if Even J then x + ((J / 2 * p : ℕ) : ZMod (K μ * p))
  else ((J / 2 + 1) * p : ℕ) - x

theorem halfWallCoord_add_one (μ : Fin 3) (J : ℕ) (x : ZMod (K μ * p)) :
    halfWallCoord p K μ J (x + 1) = halfWallCoord p K μ J x + if Even J then 1 else -1 := by
  unfold halfWallCoord
  split_ifs <;> ring

theorem halfWallCoord_halfWallCoord_of_odd (μ : Fin 3) {J : ℕ} (hJ : ¬Even J)
    (x : ZMod (K μ * p)) : halfWallCoord p K μ J (halfWallCoord p K μ J x) = x := by
  unfold halfWallCoord
  rw [ite_eq_right hJ, ite_eq_right hJ]
  ring

/-- **The wall map of the cell `κ`** of the torus `∏ μ, ℤ/(K μ p)`: in the direction `μ`,
`x ↦ x + ip` for `κ_μ = 2i` and `x ↦ (i + 1)p - x` for `κ_μ = 2i + 1`, with the signs `±1` of
the steps; it carries the base cell onto the cell `κ`. -/
def halfWall (κ : ∀ μ, Fin (2 * K μ)) :
    LatticeIsometry (fun μ ↦ (Pi.single μ 1 : ∀ i, ZMod (K i * p)))
      (fun μ ↦ (Pi.single μ 1 : ∀ i, ZMod (K i * p))) where
  toFun x μ := halfWallCoord p K μ (κ μ) (x μ)
  invFun x μ := if Even (κ μ : ℕ) then x μ - ((κ μ / 2 * p : ℕ) : ZMod (K μ * p))
    else halfWallCoord p K μ (κ μ) (x μ)
  left_inv x := funext fun μ ↦ by
    by_cases h : Even (κ μ : ℕ)
    · simp only [halfWallCoord, ite_eq_left h]
      ring
    · simp only [ite_eq_right h]
      exact halfWallCoord_halfWallCoord_of_odd p K μ h _
  right_inv x := funext fun μ ↦ by
    by_cases h : Even (κ μ : ℕ)
    · simp only [halfWallCoord, ite_eq_left h]
      ring
    · simp only [ite_eq_right h]
      exact halfWallCoord_halfWallCoord_of_odd p K μ h _
  dirs := Equiv.refl _
  sign μ := if Even (κ μ : ℕ) then 1 else -1
  map_add_step x ν := by
    funext μ
    change halfWallCoord p K μ (κ μ) (x μ + (Pi.single ν 1 : ∀ i, ZMod (K i * p)) μ) =
      halfWallCoord p K μ (κ μ) (x μ) +
        ((if Even (κ ν : ℕ) then 1 else -1 : ℤˣ) : ℤ) • (Pi.single ν 1 : ∀ i, ZMod (K i * p)) μ
    rcases eq_or_ne μ ν with rfl | hμν
    · rw [Pi.single_eq_same, halfWallCoord_add_one]
      split_ifs <;> simp
    · rw [Pi.single_eq_of_ne hμν, add_zero, smul_zero, add_zero]

/-- **The copy in the cell `κ`** of a base-cell observable, as a function of the torus field: `O`
of the periodic extension of the pullback of `F` along the wall map. -/
def halfCellCopy (κ : ∀ μ, Fin (2 * K μ)) (O : (CubicalCell (Fin 3 → ℤ) (Fin 3) 2 → ℝ) → ℝ) :
    (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ :=
  fun F ↦ O (RandomField.periodicExtension (cubicProjHom fun μ ↦ K μ * p) 2
    (pullback (R := ℝ) (halfWall p K κ).toFun (halfWall p K κ).dirs (halfWall p K κ).sign
      (fun μ ↦ (Pi.single μ 1 : ∀ i, ZMod (K i * p))) 2 F))

/-- **The unnormalized functional of the Pauli chamber weight** on the torus `∏ μ, ℤ/(K μ p)` with
the antiperiodic background: `Z_K[G] = ∫ G(F(c)) e^{-‖F‖²/2} |det 𝒟̄|² dc`. -/
def halfTorusFunctional [∀ μ, NeZero (K μ * p)] (w : Fin 4 → ℝ) (ρ M r : ℝ)
    (G : (CubicalCell (∀ i, ZMod (K i * p)) (Fin 3) 2 → ℝ) → ℝ) : ℝ :=
  ∫ c, photonFermionWeight (cubicProjHom fun μ ↦ K μ * p) Matrix.pauli w ρ M
    (cubicBackground (fun μ ↦ K μ * p) 1) c * G (fieldStrength _ r 1 c)

end AbelianGauge
