/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CouplingSlot
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The lattice stress-tensor density and the off-diagonal tensor vertex

The lattice stress tensor of the Wilson action, as a local density on the plaquettes of a lattice
`X` with unit steps `e`, for a gauge group `G` with a matrix representation `ρ : G →* M_n(ℂ)` and a
family `X_b` of generators ([CA] Definition 10.1:def-orbital-spin-densities; [Y] (8.5)). It is
read from the holonomies of the plaquettes based at their boundary links:

* the boundary links of a plaquette `p = {x; α, β}`, in the order of its boundary path
  (`LatticePlaquette.boundaryLink`), and the holonomy of `p` read from its boundary link `k`, the
  loop around `∂p` starting at the initial point of that link and traversing it first
  (`LatticePlaquette.holonomyAt`; at `k = 0` it is `plaquetteHolonomy`, `holonomyAt_zero`);
* the colour components `w^X_{ℓ,p} = -Re tr (X ρ(W_{ℓ,p}))` of the holonomy of `p` read from its
  boundary link `ℓ` (`LatticePlaquette.colourComponent`, `0` off `∂p`);
* the plaquettes `p(ℓ, ±ρ)` spanned by a link and a transverse direction
  (`LatticeLink.plaquettePos`, `LatticeLink.plaquetteNeg`), the vector
  `u^X_{ℓ,ρ} = -½ (w^X_{ℓ,p(ℓ,ρ)} - w^X_{ℓ,p(ℓ,-ρ)})` (`displacementVector`), and the elementary
  density `𝔡_{ℓ,p,ρ} = ∑_b u^{X_b}_{ℓ,ρ} w^{X_b}_{ℓ,p}` (`elementaryDensity`);
* the offsets `a⁻¹ (x_ℓ - x_p)` of the boundary links from the barycentre, `∓½ e_β` on the two
  `α`-links and `±½ e_α` on the two `β`-links (`LatticePlaquette.linkOffset`);
* **the stress density** `𝔰_{σρ}(p) = ∑_{ℓ ⊂ ∂p} a⁻¹ (x_ℓ - x_p)_σ 𝔡_{ℓ,p,ρ}` (`stressDensity`),
  a function of the holonomies of `p` and of the plaquettes `p(ℓ, ±ρ)` sharing a link with it:
  a corner functional of pairs of plaquettes in different planes.

**The off-diagonal tensor vertex** ([CA] Definition 10.4:def-typed-families, (10.4:eq-typed-
families-6)) `A⁶(k, U) = ∑_p ∑_{σ ≠ ρ} k(p)_{σρ} 𝔰_{σρ}(p)` for a tensor weight `k` on the
plaquettes (`offDiagonalStressVertex`). As the vertex `A³` of `CouplingSlot.lean`, it reads the
weight linearly (`offDiagonalStressVertex_add`, `offDiagonalStressVertex_smul`) and through its
supremum: `|A⁶(k, U)| ≤ sup |k| ∑_p ∑_{σ ≠ ρ} |𝔰_{σρ}(p)|` (`abs_offDiagonalStressVertex_le`).

**Not here.** The bound `|𝔰_{σρ}(p)| ≤ 4 ∑_{p' ∈ N(p)} a_{p'}` on `SU(2)` and the covariance of
`𝔰` as a rank-two tensor density under the symmetries of the lattice ([CA] Definition
10.1:def-orbital-spin-densities (a), (b)); the identification with the lattice stress tensor of
LGT (`latticeStressTensor`, `spinInsertion`), whose definitions read these objects on the torus.
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace LatticeGauge

variable {X ι G : Type*} [AddCommGroup X] [LinearOrder ι] [Group G] (e : ι → X)

/-! ### Boundary links and the holonomies read from them -/

namespace LatticePlaquette

/-- **The boundary links** of `p = {x; α, β}`, in the order of its boundary path:
`(x, α)`, `(x + e_α, β)`, `(x + e_β, α)` (reversed), `(x, β)` (reversed). -/
def boundaryLink (p : LatticePlaquette X ι) : Fin 4 → LatticeLink X ι
  | 0 => ⟨p.site, p.dir1⟩
  | 1 => ⟨p.site + e p.dir1, p.dir2⟩
  | 2 => ⟨p.site + e p.dir2, p.dir1⟩
  | 3 => ⟨p.site, p.dir2⟩

/-- **The holonomy of `p` read from its boundary link `k`**: the loop around `∂p` starting at the
initial point of the link `k` and traversing it first, in its own direction. -/
def holonomyAt (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) : Fin 4 → G
  | 0 => U (p.boundaryLink e 0) * U (p.boundaryLink e 1) * (U (p.boundaryLink e 2))⁻¹ *
      (U (p.boundaryLink e 3))⁻¹
  | 1 => U (p.boundaryLink e 1) * (U (p.boundaryLink e 2))⁻¹ * (U (p.boundaryLink e 3))⁻¹ *
      U (p.boundaryLink e 0)
  | 2 => U (p.boundaryLink e 2) * (U (p.boundaryLink e 1))⁻¹ * (U (p.boundaryLink e 0))⁻¹ *
      U (p.boundaryLink e 3)
  | 3 => U (p.boundaryLink e 3) * U (p.boundaryLink e 2) * (U (p.boundaryLink e 1))⁻¹ *
      (U (p.boundaryLink e 0))⁻¹

/-- The holonomy read from the first boundary link is the plaquette holonomy. -/
theorem holonomyAt_zero (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    p.holonomyAt e U 0 = plaquetteHolonomy e U p :=
  rfl

/-- The holonomies read from the four boundary links are conjugate to the plaquette holonomy (or
to its inverse, from the two reversed links): from the second link it is a cyclic rotation. -/
theorem holonomyAt_one (U : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    p.holonomyAt e U 1 =
      (U (p.boundaryLink e 0))⁻¹ * plaquetteHolonomy e U p * U (p.boundaryLink e 0) := by
  simp only [holonomyAt, plaquetteHolonomy, squareHolonomy, boundaryLink]
  group

variable [DecidableEq X] {n : Type*} [Fintype n] [DecidableEq n] (ρ : G →* Matrix n n ℂ)

/-- **The colour component** `w^Y_{ℓ,p} = -Re tr (Y ρ(W_{ℓ,p}))` of the holonomy of `p` read from
its boundary link `ℓ`, and `0` off `∂p`. -/
def colourComponent (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (p : LatticePlaquette X ι)
    (U : LatticeLink X ι → G) : ℝ :=
  ∑ k : Fin 4, if p.boundaryLink e k = ℓ then -(trace (Y * ρ (p.holonomyAt e U k))).re else 0

/-- The colour component is real-linear in the generator. -/
theorem colourComponent_smul (c : ℝ) (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι)
    (p : LatticePlaquette X ι) (U : LatticeLink X ι → G) :
    p.colourComponent e ρ ((c : ℂ) • Y) ℓ U = c * p.colourComponent e ρ Y ℓ U := by
  simp only [colourComponent, Finset.mul_sum, smul_mul_assoc, trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, mul_ite, mul_zero, mul_neg]

/-- **The offset of the boundary link `k` from the barycentre**, in units of the spacing:
`-½ e_β`, `½ e_α`, `½ e_β`, `-½ e_α`. -/
def linkOffset (p : LatticePlaquette X ι) : Fin 4 → ι → ℝ
  | 0 => (-1 / 2 : ℝ) • Pi.single p.dir2 1
  | 1 => (1 / 2 : ℝ) • Pi.single p.dir1 1
  | 2 => (1 / 2 : ℝ) • Pi.single p.dir2 1
  | 3 => (-1 / 2 : ℝ) • Pi.single p.dir1 1

end LatticePlaquette

/-! ### The plaquettes spanned by a link and a transverse direction -/

namespace LatticeLink

/-- The plaquette `p(ℓ, ρ)` spanned by the link `ℓ = (x, μ)` and `+e_ρ`, `ρ ≠ μ`, based at `x`. -/
def plaquettePos (ℓ : LatticeLink X ι) (ρ : ι) (h : ℓ.dir ≠ ρ) : LatticePlaquette X ι :=
  if hlt : ℓ.dir < ρ then ⟨ℓ.site, ℓ.dir, ρ, hlt⟩
  else ⟨ℓ.site, ρ, ℓ.dir, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h)⟩

/-- The plaquette `p(ℓ, -ρ)` spanned by the link `ℓ = (x, μ)` and `-e_ρ`, `ρ ≠ μ`, based at
`x - e_ρ`. -/
def plaquetteNeg (ℓ : LatticeLink X ι) (ρ : ι) (h : ℓ.dir ≠ ρ) : LatticePlaquette X ι :=
  if hlt : ℓ.dir < ρ then ⟨ℓ.site - e ρ, ℓ.dir, ρ, hlt⟩
  else ⟨ℓ.site - e ρ, ρ, ℓ.dir, lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h)⟩

end LatticeLink

/-! ### The densities -/

section Densities

variable [DecidableEq X] {n B : Type*} [Fintype n] [DecidableEq n] [Fintype B]
  (ρ : G →* Matrix n n ℂ)

/-- **The vector `u^Y_{ℓ,ρ}`** of the displacement derivation:
`-½ (w^Y_{ℓ,p(ℓ,ρ)} - w^Y_{ℓ,p(ℓ,-ρ)})` for `ρ ≠ μ(ℓ)`, and `0` along `ℓ`. -/
def displacementVector (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (σ : ι)
    (U : LatticeLink X ι → G) : ℝ :=
  if h : ℓ.dir = σ then 0
  else -((ℓ.plaquettePos σ h).colourComponent e ρ Y ℓ U -
    (ℓ.plaquetteNeg e σ h).colourComponent e ρ Y ℓ U) / 2

/-- **The elementary density** `𝔡_{ℓ,p,σ} = ∑_b u^{Y_b}_{ℓ,σ} w^{Y_b}_{ℓ,p}`. -/
def elementaryDensity (Y : B → Matrix n n ℂ) (ℓ : LatticeLink X ι) (p : LatticePlaquette X ι)
    (σ : ι) (U : LatticeLink X ι → G) : ℝ :=
  ∑ b, displacementVector e ρ (Y b) ℓ σ U * p.colourComponent e ρ (Y b) ℓ U

/-- **The lattice stress density** `𝔰_{σρ}(p) = ∑_{ℓ ⊂ ∂p} a⁻¹ (x_ℓ - x_p)_σ 𝔡_{ℓ,p,ρ}`. -/
def stressDensity (Y : B → Matrix n n ℂ) (p : LatticePlaquette X ι) (σ τ : ι)
    (U : LatticeLink X ι → G) : ℝ :=
  ∑ k : Fin 4, p.linkOffset k σ * elementaryDensity e ρ Y (p.boundaryLink e k) p τ U

/-- The displacement vector is real-linear in the generator. -/
theorem displacementVector_smul (c : ℝ) (Y : Matrix n n ℂ) (ℓ : LatticeLink X ι) (σ : ι)
    (U : LatticeLink X ι → G) :
    displacementVector e ρ ((c : ℂ) • Y) ℓ σ U = c * displacementVector e ρ Y ℓ σ U := by
  unfold displacementVector
  split_ifs
  · simp
  · simp only [LatticePlaquette.colourComponent_smul]
    ring

/-- **The stress density is quadratic in the generators**: `𝔰^{cY} = c² 𝔰^Y`. -/
theorem stressDensity_smul (c : ℝ) (Y : B → Matrix n n ℂ) (p : LatticePlaquette X ι) (σ τ : ι)
    (U : LatticeLink X ι → G) :
    stressDensity e ρ (fun b ↦ (c : ℂ) • Y b) p σ τ U = c ^ 2 * stressDensity e ρ Y p σ τ U := by
  simp only [stressDensity, elementaryDensity, displacementVector_smul,
    LatticePlaquette.colourComponent_smul, Finset.mul_sum]
  refine sum_congr rfl fun k _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

end Densities

/-! ### The off-diagonal tensor vertex -/

section Vertex

variable [DecidableEq X] {n B : Type*} [Fintype n] [DecidableEq n] [Fintype B] [Fintype ι]
  [Fintype (LatticePlaquette X ι)]
  (ρ : G →* Matrix n n ℂ) (Y : B → Matrix n n ℂ)

/-- **The off-diagonal tensor vertex** `A⁶(k, U) = ∑_p ∑_{σ ≠ τ} k(p)_{στ} 𝔰_{στ}(p)` of a tensor
weight `k` on the plaquettes. -/
def offDiagonalStressVertex (k : LatticePlaquette X ι → Matrix ι ι ℂ) (U : LatticeLink X ι → G) :
    ℂ :=
  ∑ p, ∑ σ, ∑ τ, if σ = τ then 0 else k p σ τ * (stressDensity e ρ Y p σ τ U : ℂ)

/-- The off-diagonal vertex is additive in the weight. -/
theorem offDiagonalStressVertex_add (k k' : LatticePlaquette X ι → Matrix ι ι ℂ)
    (U : LatticeLink X ι → G) :
    offDiagonalStressVertex e ρ Y (k + k') U =
      offDiagonalStressVertex e ρ Y k U + offDiagonalStressVertex e ρ Y k' U := by
  simp only [offDiagonalStressVertex, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ ?_
  split_ifs <;> simp [add_mul]

/-- The off-diagonal vertex is homogeneous in the weight. -/
theorem offDiagonalStressVertex_smul (c : ℂ) (k : LatticePlaquette X ι → Matrix ι ι ℂ)
    (U : LatticeLink X ι → G) :
    offDiagonalStressVertex e ρ Y (c • k) U = c * offDiagonalStressVertex e ρ Y k U := by
  simp only [offDiagonalStressVertex, mul_sum]
  refine sum_congr rfl fun p _ ↦ sum_congr rfl fun σ _ ↦ sum_congr rfl fun τ _ ↦ ?_
  split_ifs <;> simp [mul_assoc]

/-- **The off-diagonal vertex reads the weight through its supremum**: if `|k(p)_{στ}| ≤ K`
off the diagonal, `|A⁶(k, U)| ≤ K ∑_p ∑_{σ ≠ τ} |𝔰_{στ}(p)|`. -/
theorem abs_offDiagonalStressVertex_le {k : LatticePlaquette X ι → Matrix ι ι ℂ} {K : ℝ}
    (hk : ∀ p σ τ, σ ≠ τ → ‖k p σ τ‖ ≤ K) (U : LatticeLink X ι → G) :
    ‖offDiagonalStressVertex e ρ Y k U‖ ≤
      K * ∑ p, ∑ σ, ∑ τ, if σ = τ then 0 else |stressDensity e ρ Y p σ τ U| := by
  simp only [offDiagonalStressVertex, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ ↦ ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun σ _ ↦ ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum fun τ _ ↦ ?_)
  split_ifs with h
  · simp
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hk p σ τ h) (abs_nonneg _)

end Vertex

end LatticeGauge
