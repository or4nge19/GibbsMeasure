/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# Covariant differences on a region with the zero-extension convention

`YM3/YM3_main.tex` @5d883a6 (YM3), the operators of the constrained systems on the region
`Y = Ω₀` (L17937–17948: "Scalar fields and bond fields are extended by zero; `∇_ν` is
`ξ⁻¹(T_ν - I)` on these extensions, with its output restricted to the corresponding inner index
set"; L19256–19277 at a complex configuration `𝐔`, `𝖴_ν(x) = Ad 𝐔(⟨x, x + ξ e_ν⟩)`, "A term
evaluated outside its index set is zero and uses no transport"). The fields take values in the
complex matrices (YM3's `𝔤^c`-valued fields are the traceless ones); `Ad(V) X = V X V⁻¹`.

* `IsInnerLink e Y b`: both end points of `b` lie in `Y` (an inner bond, YM3 L1217, L3530);
* `regionGradient e Y ξ U f`: `D f`, `(D f)(b) = ξ⁻¹ (Ad 𝐔(b) f(b₊) - f(b₋))` on the inner bonds,
  `0` elsewhere;
* `regionDivergence e Y ξ U A`: `Dᵀ A = ∑_μ ∇ᵀ_μ A_μ` on the sites of `Y`,
  `∇ᵀ_μ g(x) = ξ⁻¹ (Ad 𝐔(⟨x - e_μ, μ⟩)⁻¹ g(x - e_μ) - g(x))` on the zero extension of the inner
  components;
* `regionLaplacian e Y ξ U f`: the Dirichlet Laplacian `Δ°` of (I-63-28) with its full diagonal
  `2 d` (`6` at the source's `d = 3`) and the zero-extension terms at the boundary.

`sum_trace_regionGradient_mul`: on a finite lattice, `Dᵀ` is the transpose of `D` for the trace
pairings (YM3's pairings `½ tr(XY)` with the common weight `ξ³`, L17926–17928).
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {X ι n : Type*} [AddCommGroup X] [Fintype ι] [Fintype n] [DecidableEq n] (e : ι → X)

/-- **An inner link of a set of sites `Y`**: both of its end points lie in `Y` (YM3 L1217:
"an inner bond has both endpoints in" the region). -/
def IsInnerLink (Y : Set X) (b : LatticeLink X ι) : Prop :=
  b.site ∈ Y ∧ b.site + e b.dir ∈ Y

open Classical in
/-- **The covariant gradient on a region** `D` (YM3 L19256–19268, L17944–17945): on an inner
link `b` of `Y`, `(D f)(b) = ξ⁻¹ (Ad 𝐔(b) f(b₊) - f(b₋))`, `Ad(V) X = V X V⁻¹`; `0` on the other
links (the output restricted to the inner index set). -/
noncomputable def regionGradient (Y : Set X) (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (f : X → Matrix n n ℂ) (b : LatticeLink X ι) : Matrix n n ℂ :=
  if IsInnerLink e Y b then
    ξ⁻¹ • ((U b : Matrix n n ℂ) * f (b.site + e b.dir) * (↑(U b)⁻¹ : Matrix n n ℂ) - f b.site)
  else 0

open Classical in
/-- **The covariant divergence on a region** `Dᵀ A = ∑_μ ∇ᵀ_μ A_μ` (YM3 L19260–19268): on a site
`x` of `Y`, `ξ⁻¹ ∑_μ (Ad 𝐔(⟨x - e_μ, μ⟩)⁻¹ Ã_μ(x - e_μ) - Ã_μ(x))`, `Ã_μ` the component of `A`
extended by zero off the inner links; `0` off `Y`. -/
noncomputable def regionDivergence (Y : Set X) (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (A : LatticeLink X ι → Matrix n n ℂ) (x : X) : Matrix n n ℂ :=
  if x ∈ Y then
    ξ⁻¹ • ∑ μ, ((if IsInnerLink e Y ⟨x - e μ, μ⟩ then
        (↑(U ⟨x - e μ, μ⟩)⁻¹ : Matrix n n ℂ) * A ⟨x - e μ, μ⟩ * (U ⟨x - e μ, μ⟩ : Matrix n n ℂ)
      else 0) - if IsInnerLink e Y ⟨x, μ⟩ then A ⟨x, μ⟩ else 0)
  else 0

open Classical in
/-- **The Dirichlet Laplacian on a region** `Δ°` (YM3 (I-63-28), L19269–19275): on a site `x` of
`Y`, `ξ⁻² (2 d f(x) - ∑_ν [Ad 𝐔(⟨x, ν⟩) f̃(x + e_ν) + Ad 𝐔(⟨x - e_ν, ν⟩)⁻¹ f̃(x - e_ν)])`, `f̃` the
extension of `f` by zero off `Y`, with its full diagonal `2 d` (`d = card ι`; `6` in YM3); `0`
off `Y`. -/
noncomputable def regionLaplacian (Y : Set X) (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ)
    (f : X → Matrix n n ℂ) (x : X) : Matrix n n ℂ :=
  if x ∈ Y then
    (ξ ^ 2)⁻¹ • ((2 * Fintype.card ι) • f x - ∑ ν, ((if x + e ν ∈ Y then
        (U ⟨x, ν⟩ : Matrix n n ℂ) * f (x + e ν) * (↑(U ⟨x, ν⟩)⁻¹ : Matrix n n ℂ) else 0) +
      if x - e ν ∈ Y then
        (↑(U ⟨x - e ν, ν⟩)⁻¹ : Matrix n n ℂ) * f (x - e ν) * (U ⟨x - e ν, ν⟩ : Matrix n n ℂ)
      else 0))
  else 0

/-- **`Dᵀ` is the transpose of `D`** for the trace pairings on a finite lattice:
`∑_b tr((D f)(b) A(b)) = ∑_x tr(f(x) (Dᵀ A)(x))` (YM3's pairings `½ tr(XY)` with the common weight
`ξ³`, L17926–17928; `Ad(V)ᵀ = Ad(V⁻¹)` by the cyclicity of the trace). -/
theorem sum_trace_regionGradient_mul [Fintype X] (Y : Set X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : X → Matrix n n ℂ)
    (A : LatticeLink X ι → Matrix n n ℂ) :
    ∑ b, (regionGradient e Y ξ U f b * A b).trace =
      ∑ x, (f x * regionDivergence e Y ξ U A x).trace := by
  classical
  set P : LatticeLink X ι → ℂ := fun b ↦ if IsInnerLink e Y b then
    (f (b.site + e b.dir) * (↑(U b)⁻¹ : Matrix n n ℂ) * A b * (U b : Matrix n n ℂ)).trace
    else 0 with hP
  set M : LatticeLink X ι → ℂ := fun b ↦ if IsInnerLink e Y b then (f b.site * A b).trace
    else 0 with hM
  have hlhs (b : LatticeLink X ι) :
      (regionGradient e Y ξ U f b * A b).trace = ξ⁻¹ • (P b - M b) := by
    simp only [regionGradient, hP, hM]
    split_ifs with h
    · rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.sub_mul, Matrix.trace_sub]
      congr 2
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    · simp
  have hrhs (x : X) : (f x * regionDivergence e Y ξ U A x).trace =
      ξ⁻¹ • ∑ μ, (P ⟨x - e μ, μ⟩ - M ⟨x, μ⟩) := by
    simp only [regionDivergence]
    split_ifs with hx
    · rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
      congr 1
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      simp only [hP, hM, sub_add_cancel]
      rw [Matrix.mul_sub, Matrix.trace_sub]
      congr 1
      · split_ifs <;> simp [Matrix.mul_assoc]
      · split_ifs <;> simp
    · have h0 (μ : ι) : P ⟨x - e μ, μ⟩ - M ⟨x, μ⟩ = 0 := by
        simp [hP, hM, IsInnerLink, hx]
      simp [h0]
  have hL (g : LatticeLink X ι → ℂ) : ∑ b, g b = ∑ μ, ∑ x, g ⟨x, μ⟩ := by
    rw [← LatticeLink.equivProd.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  rw [Finset.sum_congr rfl fun b _ ↦ hlhs b, Finset.sum_congr rfl fun x _ ↦ hrhs x,
    ← Finset.smul_sum, ← Finset.smul_sum, hL, Finset.sum_comm (γ := X)]
  congr 1
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  congr 1
  exact ((Equiv.subRight (e μ)).sum_comp (fun x ↦ P ⟨x, μ⟩)).symm

open Classical in
/-- **The number of inner neighbours** `n(x)` of a site in `Y` (YM3 L27833–27834): the directions
`μ` with `x + e_μ ∈ Y` plus those with `x - e_μ ∈ Y`. -/
noncomputable def innerNeighbourCount (Y : Set X) (x : X) : ℕ :=
  (univ.filter fun μ ↦ x + e μ ∈ Y).card + (univ.filter fun μ ↦ x - e μ ∈ Y).card

open Classical in
/-- **The boundary term of the region Laplacian** (YM3 L27830–27834): at a site `x` of `Y`,
`(Δ° - Dᵀ D) f(x) = ξ⁻² (2 d - n(x)) f(x)`, `n(x)` the number of inner neighbours (YM3's
`6 - n(x)` at `d = 3`); both sides vanish off `Y`. -/
theorem regionLaplacian_sub_regionDivergence_regionGradient (Y : Set X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (f : X → Matrix n n ℂ) (x : X) :
    regionLaplacian e Y ξ U f x - regionDivergence e Y ξ U (regionGradient e Y ξ U f) x =
      if x ∈ Y then
        (ξ ^ 2)⁻¹ • ((2 * Fintype.card ι) • f x - innerNeighbourCount e Y x • f x)
      else 0 := by
  by_cases hx : x ∈ Y
  swap
  · simp [regionLaplacian, regionDivergence, hx]
  have hconj (V : (Matrix n n ℂ)ˣ) (F G : Matrix n n ℂ) :
      (↑V⁻¹ : Matrix n n ℂ) * ((V : Matrix n n ℂ) * F * (↑V⁻¹ : Matrix n n ℂ) - G) *
          (V : Matrix n n ℂ) =
        F - (↑V⁻¹ : Matrix n n ℂ) * G * (V : Matrix n n ℂ) := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    simp [Matrix.mul_assoc]
  have hterm (μ : ι) :
      ((if IsInnerLink e Y ⟨x - e μ, μ⟩ then
          (↑(U ⟨x - e μ, μ⟩)⁻¹ : Matrix n n ℂ) * regionGradient e Y ξ U f ⟨x - e μ, μ⟩ *
            (U ⟨x - e μ, μ⟩ : Matrix n n ℂ) else 0) -
        if IsInnerLink e Y ⟨x, μ⟩ then regionGradient e Y ξ U f ⟨x, μ⟩ else 0) =
      ξ⁻¹ • (((if x - e μ ∈ Y then f x else 0) + if x + e μ ∈ Y then f x else 0) -
        ((if x + e μ ∈ Y then
            (U ⟨x, μ⟩ : Matrix n n ℂ) * f (x + e μ) * (↑(U ⟨x, μ⟩)⁻¹ : Matrix n n ℂ) else 0) +
          if x - e μ ∈ Y then (↑(U ⟨x - e μ, μ⟩)⁻¹ : Matrix n n ℂ) * f (x - e μ) *
            (U ⟨x - e μ, μ⟩ : Matrix n n ℂ) else 0)) := by
    have h1 : IsInnerLink e Y ⟨x - e μ, μ⟩ ↔ x - e μ ∈ Y := by simp [IsInnerLink, hx]
    have h2 : IsInnerLink e Y ⟨x, μ⟩ ↔ x + e μ ∈ Y := by simp [IsInnerLink, hx]
    simp only [regionGradient, h1, h2, sub_add_cancel]
    split_ifs <;>
      (try simp only [Matrix.mul_smul, Matrix.smul_mul, hconj]) <;>
      (try simp only [smul_sub, smul_add, smul_zero]) <;> abel
  have hcount (p : ι → Prop) [DecidablePred p] :
      (∑ μ, if p μ then f x else 0) = (univ.filter p).card • f x := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]
  rw [regionLaplacian, regionDivergence, ite_eq_left hx, ite_eq_left hx, ite_eq_left hx,
    Finset.sum_congr rfl fun μ _ ↦ hterm μ, ← Finset.smul_sum, smul_smul, ← mul_inv, ← sq,
    Finset.sum_sub_distrib]
  simp only [Finset.sum_add_distrib, hcount]
  rw [innerNeighbourCount, add_smul, ← smul_sub]
  congr 1
  abel

end LatticeGauge.LargeField
