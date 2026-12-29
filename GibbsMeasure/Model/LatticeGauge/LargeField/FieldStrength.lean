/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RegionJetNorm
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# The field strength and the current `J(U) = D_Uᵀ F_U`

`YM3/YM3_main.tex` (upstream `5d883a6`), (I-2-5)–(I-2-7), L2876–2915: for a complex configuration
`U` at spacing `ξ`, the field strength `F_U(p) = (∂U(p) - ∂U(p)⁻¹) / (2iξ²)` and the current
`J(U) = D_Uᵀ F_U`.

* `plaquetteFieldStrength e ξ U`: `F_U` for a configuration in a group `Γ` acting on a
  C⋆-algebra `A` by left multiplication (the unitary group, the units `Aˣ`), `unitsImPart` of the
  plaquette holonomy divided by `ξ²`; its oriented extension is `F_U` of the square
  (`skewPlaquette_plaquetteFieldStrength`, `F_{νμ} = -F_{μν}`).
* `current_eq_smul_covariantCurlAdjoint`: the carrier's current (CMP 109 (1.8), no projection)
  is `ξ⁻¹ D⋆ F_U`, `D⋆` the codifferential `covariantCurlAdjoint` of the transpose (I-2-5): this
  is (I-2-7) on the whole lattice.
* `unitsImPart_mem_tracelessSubmodule`, `plaquetteFieldStrength_mem_tracelessSubmodule`: on
  `SL(2, ℂ)` (`#n = 2`, `det = 1`), `F_U` is traceless (I-2-6, L2899–2904).
* `current_eq_regionCurlTranspose`: on a region `Y`, at a bond all of whose plaquettes are inner
  (`fullLinks`: "`J(U)(b)` is defined when all four plaquettes containing `b` are defined",
  L2911–2915), the current is `D_Uᵀ F_U` for the region transpose `regionCurlTranspose` of `F_U`
  on the inner plaquettes.
-/

@[expose] public section

open Complex

namespace LatticeGauge

section FieldStrength

variable {X ι A : Type*} [AddCommGroup X] (e : ι → X) [LinearOrder ι] [CStarAlgebra A]
  {Γ : Type*} [Group Γ] [MulAction Γ A]

/-- **The field strength** `F_U(p) = (∂U(p) - ∂U(p)⁻¹) / (2iξ²)` (YM3_main.tex (I-2-7),
L2895–2898) of a configuration `U` in a group `Γ` acting on `A` by left multiplication, at the
spacing `ξ`: `ξ⁻²` times the holomorphic imaginary part `unitsImPart` of the plaquette holonomy
(on the units `(W - W⁻¹) / 2i`, on a unitary `(W - W⋆) / 2i`). -/
noncomputable def plaquetteFieldStrength (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (p : LatticePlaquette X ι) : A :=
  (ξ ^ 2)⁻¹ • unitsImPart (plaquetteHolonomy e U p)

/-- The holomorphic imaginary part is odd under inversion. -/
theorem unitsImPart_inv (W : Γ) : unitsImPart (A := A) W⁻¹ = -unitsImPart W := by
  simp only [unitsImPart, inv_inv, ← smul_neg, neg_sub]

omit [LinearOrder ι] in
/-- The square spanned by a direction and itself has holonomy `1`, hence no imaginary part. -/
theorem unitsImPart_squareHolonomy_self (U : LatticeLink X ι → Γ) (x : X) (μ : ι) :
    unitsImPart (A := A) (squareHolonomy e U x μ μ) = 0 := by
  have h : squareHolonomy e U x μ μ = 1 := by simp [squareHolonomy]
  rw [h, unitsImPart_one]

/-- **The oriented extension of `F_U` is `F_U` of the square** (`F_{νμ} = -F_{μν}`, L2888):
`F̃(x; μ, ν) = ξ⁻² Im ∂U(x; μ, ν)`, the square at `x` spanned by `μ` then `ν`, in either order and
`0` at `μ = ν`. -/
theorem skewPlaquette_plaquetteFieldStrength (ξ : ℝ) (U : LatticeLink X ι → Γ) (x : X)
    (μ ν : ι) :
    skewPlaquette (plaquetteFieldStrength (A := A) e ξ U) x μ ν =
      (ξ ^ 2)⁻¹ • unitsImPart (squareHolonomy e U x μ ν) := by
  unfold skewPlaquette plaquetteFieldStrength plaquetteHolonomy
  split_ifs with h₁ h₂
  · rfl
  · rw [squareHolonomy_swap, unitsImPart_inv, smul_neg, neg_neg]
  · rw [le_antisymm (not_lt.1 h₂) (not_lt.1 h₁), unitsImPart_squareHolonomy_self, smul_zero]

variable [Fintype ι] [IsScalarTower Γ A A]

/-- **The current is `ξ⁻¹ D⋆ F_U`** (YM3_main.tex (I-2-5), (I-2-7), L2876–2898, on the whole
lattice): the carrier's current with no projection, `ξ⁻³ ∑_{ν, ±} Im W^±_ν` (CMP 109 (1.8)), is
`(D_Uᵀ F_U)_μ(x) = ξ⁻¹ ∑_ν [F_{μν}(x) - Ad(U(⟨x - ξ e_ν, x⟩)⁻¹) F_{μν}(x - ξ e_ν)]`, the
codifferential `covariantCurlAdjoint` of the field strength: the staple of `⟨x, μ⟩` along `+ν` is
the square at `x`, the staple along `-ν` the transported inverse of the square at `x - e_ν`
(`pathHolonomy_stapleWord`), and `Im` commutes with the transport (`unitsImPart_conj`). -/
theorem current_eq_smul_covariantCurlAdjoint (ξ : ℝ) (U : LatticeLink X ι → Γ)
    (l : LatticeLink X ι) :
    current e (ContinuousLinearMap.id ℂ A) ξ U l =
      ξ⁻¹ • covariantCurlAdjoint e U (plaquetteFieldStrength e ξ U) l := by
  have hconj (g S : Γ) : (ConjAct.smulOneHom A g)⁻¹ • unitsImPart (A := A) S =
      -unitsImPart (g⁻¹ * S⁻¹ * g) := by
    rw [← map_inv, ConjAct.smulOneHom_smul, ← unitsImPart_conj, inv_inv, ← unitsImPart_inv]
    congr 1
    group
  have hterm (ν : ι) : skewPlaquette (plaquetteFieldStrength (A := A) e ξ U) l.site l.dir ν -
      (ConjAct.smulOneHom A (U ⟨l.site - e ν, ν⟩))⁻¹ •
        skewPlaquette (plaquetteFieldStrength (A := A) e ξ U) (l.site - e ν) l.dir ν =
      (ξ ^ 2)⁻¹ • ∑ b : Bool, unitsImPart (pathHolonomy e U l.site (stapleWord l.dir ν b)) := by
    obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e U l.site l.dir ν
    rw [skewPlaquette_plaquetteFieldStrength, skewPlaquette_plaquetteFieldStrength,
      smul_comm ((ConjAct.smulOneHom A (U ⟨l.site - e ν, ν⟩))⁻¹) ((ξ ^ 2)⁻¹ : ℝ), hconj,
      Fintype.sum_bool, ht, hf, smul_neg, sub_neg_eq_add, smul_add]
  have hξ : ξ⁻¹ * (ξ ^ 2)⁻¹ = (ξ ^ 3)⁻¹ := by rw [← mul_inv]; ring
  rw [covariantCurlAdjoint_apply_smul, Finset.sum_congr rfl fun ν _ ↦ hterm ν, ← Finset.smul_sum,
    smul_smul, hξ, current]
  simp only [ContinuousLinearMap.id_apply]

end FieldStrength

end LatticeGauge

namespace LatticeGauge.LargeField

section Region

open scoped Matrix.Norms.L2Operator

variable {X ι n : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype ι] [LinearOrder ι]
  [Fintype n] [DecidableEq n] (e : ι → X)

/-- **On `SL(2, ℂ)` the holomorphic imaginary part is traceless** (YM3_main.tex (I-2-6),
L2899–2904: `X + X⁻¹ = (tr X) 1` by Cayley–Hamilton, "Hence `F_U` is traceless"): at `det W = 1`
and `#n = 2`, `tr W⁻¹ = tr W` (`Matrix.trace_inv_of_card_eq_two`). -/
theorem unitsImPart_mem_tracelessSubmodule (hn : Fintype.card n = 2) {W : (Matrix n n ℂ)ˣ}
    (hW : (W : Matrix n n ℂ).det = 1) : unitsImPart W ∈ tracelessSubmodule n := by
  rw [unitsImPart_units]
  refine Submodule.smul_mem _ _ ?_
  rw [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply, Matrix.trace_sub,
    Matrix.coe_units_inv, Matrix.trace_inv_of_card_eq_two hn hW, sub_self]

omit [Fintype X] [DecidableEq X] [Fintype ι] in
/-- **A configuration in `SL(n, ℂ)` has its plaquette holonomies in `SL(n, ℂ)`.** -/
theorem det_plaquetteHolonomy_eq_one {W : LatticeLink X ι → (Matrix n n ℂ)ˣ}
    (hW : ∀ l, (W l : Matrix n n ℂ).det = 1) (p : LatticePlaquette X ι) :
    ((plaquetteHolonomy e W p : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  simp only [plaquetteHolonomy, squareHolonomy, Units.val_mul, Matrix.det_mul,
    Matrix.coe_units_inv, Matrix.det_nonsing_inv, hW, Ring.inverse_one, mul_one]

omit [Fintype X] [DecidableEq X] [Fintype ι] in
/-- **`F_U` is traceless on `SL(2, ℂ)`** (YM3_main.tex L2904): the field strength of a
configuration with values of determinant `1`, `#n = 2`, is `𝔰𝔩(2, ℂ)`-valued. -/
theorem plaquetteFieldStrength_mem_tracelessSubmodule (hn : Fintype.card n = 2)
    {W : LatticeLink X ι → (Matrix n n ℂ)ˣ} (hW : ∀ l, (W l : Matrix n n ℂ).det = 1) (ξ : ℝ)
    (p : LatticePlaquette X ι) : plaquetteFieldStrength e ξ W p ∈ tracelessSubmodule n :=
  Submodule.smul_of_tower_mem _ _
    (unitsImPart_mem_tracelessSubmodule hn (det_plaquetteHolonomy_eq_one e hW p))

variable {e} in
/-- **The current at a full bond is `D_Uᵀ F_U`** (YM3_main.tex (I-2-7), L2895–2898, with the
domain convention L2911–2915): for a configuration `W` in `SL(2, ℂ)` (`#n = 2`, `det = 1`) and an
inner bond `b` of a region `Y` all of whose plaquettes are inner, the carrier's current (no
projection) at the spacing `ξ ≠ 0` is the region transpose `regionCurlTranspose` (`D_Uᵀ`, (I-2-5))
of the field strength `F_U` on the inner plaquettes; the codifferential reads only the plaquettes
through `b` (`covariantCurlAdjoint_congr_of_mem_links`). -/
theorem current_eq_regionCurlTranspose (hn : Fintype.card n = 2) {Y : Finset X} {ξ : ℝ}
    (hξ : ξ ≠ 0) (W : LatticeLink X ι → (Matrix n n ℂ)ˣ) (hW : ∀ l, (W l : Matrix n n ℂ).det = 1)
    (b : ↥(innerBonds e Y))
    (hb : ∀ p : LatticePlaquette X ι, b.1 ∈ p.links e → p.corners e ⊆ ↑Y) :
    current e (ContinuousLinearMap.id ℂ (Matrix n n ℂ)) ξ W b.1 =
      (regionCurlTranspose n e Y ξ W (fun p ↦ ⟨plaquetteFieldStrength e ξ W p.1,
        plaquetteFieldStrength_mem_tracelessSubmodule e hn hW ξ p.1⟩) b : Matrix n n ℂ) := by
  rw [coe_regionCurlTranspose_apply hξ, current_eq_smul_covariantCurlAdjoint]
  refine congrArg (ξ⁻¹ • ·) (covariantCurlAdjoint_congr_of_mem_links e W fun p hp ↦ ?_)
  rw [dite_eq_left (mem_innerPlaquettes.2 (hb p hp))]

end Region

end LatticeGauge.LargeField
