/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.PolarizationMoment
public import GibbsMeasure.Model.LatticeGauge.CouplingIncrement
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower

/-!
# Polarisation kernels: the identities CMP 109 (5.7)–(5.9)

A family `K_{μν}(x)` on a lattice `X` with unit steps `e` is a **polarisation kernel**
(`IsPolarizationKernel`) if it satisfies the three linear identities of the vacuum polarisation of
a gauge invariant, Euclidean invariant functional (T. Bałaban, CMP 109 (1987), (5.7)–(5.9)):

* the lattice Ward identity (5.9), `∑_μ (K_{μν}(x − e_μ) − K_{μν}(x)) = 0`;
* the reflection of all the directions ((5.7) at `ε = −1`), `K_{μν}(−x − e_μ + e_ν) = K_{μν}(x)`;
* the bond exchange (5.8), `K_{μν}(−x) = K_{νμ}(x)`.

The identities are linear and finitely supported, so they are stable under additive maps of the
values (`IsPolarizationKernel.map`), under additive maps of the lattice carrying the unit steps
(`IsPolarizationKernel.comap`; the reduction `ℤ^ι → (ℤ/N)^ι` reads a torus kernel on `ℤ^ι`), and
under pointwise limits (`IsPolarizationKernel.of_tendsto`). In particular a pointwise limit on
`ℤ^ι` of torus polarisation kernels as the tori grow is a polarisation kernel
(`IsPolarizationKernel.of_tendsto_torus`).

On `ℤ^ι`, with finite third moments, a real polarisation kernel has `m₀ = 0`, `m₁ = 0` and a
transversal symmetric second-moment tensor (`IsPolarizationKernel.isTransversalSymbol_moment2`),
so the typed coefficient of `GibbsMeasure.Model.LatticeGauge.PolarizationMoment` applies to it.

**The kernel of a decaying localised family** (`CouplingIncrement.lean`). For a family `Q` with
`HessianDecay Q C κ m`, the kernel `Π_{μν}(u) = Π((u, μ), (0, ν))` of `hessianKernel` has finite
third moments (`HessianDecay.hasMoments3_hessianKernel`), and its second-moment entry at
`(μ, ν, μ, ν)` is the coupling increment `couplingIncrement` (`moment2_hessianKernel_apply_self`).
That this kernel is a polarisation kernel is the limit statement above for the torus kernels of
`GibbsMeasure.Model.LatticeGauge.BackgroundField.PolarizationKernel`; the identification of the
limit with `hessianKernel` is the localised representation of the effective action (CMP 109
Theorem 3), not proved here.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology

namespace LatticeGauge

variable {X ι : Type*} [AddCommGroup X] [Fintype ι]

/-- **A polarisation kernel** on the lattice `X` with unit steps `e` (CMP 109 (5.7)–(5.9)): the
lattice Ward identity, the reflection of all the directions, and the bond exchange. -/
structure IsPolarizationKernel {R : Type*} [AddCommGroup R] (e : ι → X) (K : ι → ι → X → R) :
    Prop where
  /-- The lattice Ward identity (5.9): `∑_μ (K_{μν}(x − e_μ) − K_{μν}(x)) = 0`. -/
  ward : ∀ ν x, ∑ μ, (K μ ν (x - e μ) - K μ ν x) = 0
  /-- The reflection of all the directions ((5.7), `ε = −1`). -/
  reflect : ∀ μ ν x, K μ ν (-x - e μ + e ν) = K μ ν x
  /-- The bond exchange (5.8). -/
  exchange : ∀ μ ν x, K μ ν (-x) = K ν μ x

namespace IsPolarizationKernel

variable {R R' : Type*} [AddCommGroup R] [AddCommGroup R'] {e : ι → X} {K : ι → ι → X → R}

/-- An additive map of the values carries polarisation kernels to polarisation kernels. -/
theorem map (h : IsPolarizationKernel e K) (f : R →+ R') :
    IsPolarizationKernel e fun μ ν x ↦ f (K μ ν x) where
  ward ν x := by simpa only [map_sub, map_sum, map_zero] using congrArg f (h.ward ν x)
  reflect μ ν x := by rw [h.reflect]
  exchange μ ν x := by rw [h.exchange]

/-- An additive map of the lattices carrying the unit steps pulls polarisation kernels back. -/
theorem comap {Y : Type*} [AddCommGroup Y] {e' : ι → Y} {K : ι → ι → Y → R}
    (h : IsPolarizationKernel e' K) (g : X →+ Y) (hg : ∀ i, g (e i) = e' i) :
    IsPolarizationKernel e fun μ ν x ↦ K μ ν (g x) where
  ward ν x := by simpa only [map_sub, hg] using h.ward ν (g x)
  reflect μ ν x := by simpa only [map_add, map_sub, map_neg, hg] using h.reflect μ ν (g x)
  exchange μ ν x := by simpa only [map_neg] using h.exchange μ ν (g x)

/-- **Pointwise limits of polarisation kernels are polarisation kernels.** -/
theorem of_tendsto [TopologicalSpace R] [IsTopologicalAddGroup R] [T2Space R] {α : Type*}
    {l : Filter α} [l.NeBot] {K : α → ι → ι → X → R} {K₀ : ι → ι → X → R}
    (h : ∀ a, IsPolarizationKernel e (K a))
    (hK : ∀ μ ν x, Tendsto (fun a ↦ K a μ ν x) l (𝓝 (K₀ μ ν x))) :
    IsPolarizationKernel e K₀ where
  ward ν x := by
    have hs : Tendsto (fun a ↦ ∑ μ, (K a μ ν (x - e μ) - K a μ ν x)) l
        (𝓝 (∑ μ, (K₀ μ ν (x - e μ) - K₀ μ ν x))) :=
      tendsto_finsetSum _ fun μ _ ↦ (hK μ ν _).sub (hK μ ν x)
    refine tendsto_nhds_unique hs ?_
    simp only [fun a ↦ (h a).ward ν x]
    exact tendsto_const_nhds
  reflect μ ν x := tendsto_nhds_unique
    ((hK μ ν _).congr fun a ↦ (h a).reflect μ ν x) (hK μ ν x)
  exchange μ ν x := tendsto_nhds_unique
    ((hK μ ν _).congr fun a ↦ (h a).exchange μ ν x) (hK ν μ x)

variable [DecidableEq ι]

/-- **The infinite-volume limit of torus polarisation kernels** is a polarisation kernel on
`ℤ^ι`: if `K_a` is a polarisation kernel on the torus `(ℤ/N_a)^ι` for every `a` and
`K_a(x mod N_a) → K₀(x)` for every `x ∈ ℤ^ι`, then `K₀` is a polarisation kernel. -/
theorem of_tendsto_torus [TopologicalSpace R] [IsTopologicalAddGroup R] [T2Space R] {α : Type*}
    {l : Filter α} [l.NeBot] {N : α → ℕ} {K : (a : α) → ι → ι → (ι → ZMod (N a)) → R}
    {K₀ : ι → ι → (ι → ℤ) → R} (h : ∀ a, IsPolarizationKernel (Pi.single · 1) (K a))
    (hK : ∀ μ ν x, Tendsto (fun a ↦ K a μ ν (ZMod.torusCast (ι := ι) (N a) x)) l (𝓝 (K₀ μ ν x))) :
    IsPolarizationKernel (Pi.single · 1) K₀ :=
  of_tendsto (fun a ↦ (h a).comap (ZMod.torusCast (ι := ι) (N a)) (ZMod.torusCast_single (N a))) hK

/-! ### The moments on `ℤ^ι` -/

variable {K : ι → ι → (ι → ℤ) → ℝ}

/-- **The Ward identity kills the zeroth moment** of a polarisation kernel. -/
theorem moment0_eq_zero (h : IsPolarizationKernel (Pi.single · 1) K) (hK : HasMoments3 K)
    (κ ν : ι) : moment0 K κ ν = 0 :=
  LatticeGauge.moment0_eq_zero hK h.ward κ ν

/-- **The reflection kills the first moment** of a polarisation kernel. -/
theorem moment1_eq_zero (h : IsPolarizationKernel (Pi.single · 1) K) (hK : HasMoments3 K)
    (μ ν κ : ι) : moment1 K μ ν κ = 0 :=
  LatticeGauge.moment1_eq_zero hK h.ward h.reflect μ ν κ

/-- **The second moments of a polarisation kernel form a transversal symmetric symbol.** -/
theorem isTransversalSymbol_moment2 (h : IsPolarizationKernel (Pi.single · 1) K)
    (hK : HasMoments3 K) : SignedPerm.IsTransversalSymbol (moment2 K) :=
  LatticeGauge.isTransversalSymbol_moment2 hK h.ward h.reflect h.exchange

end IsPolarizationKernel

/-! ### The kernel of a decaying localised family -/

section Hessian

variable [DecidableEq ι]

omit [DecidableEq ι] in
/-- `1 + t ≤ (1 + 1/a) e^{a t}` for `a > 0`, `t ≥ 0`. -/
theorem one_add_le_mul_exp {a t : ℝ} (ha : 0 < a) (ht : 0 ≤ t) :
    1 + t ≤ (1 + 1 / a) * Real.exp (a * t) := by
  have h1 : 1 ≤ Real.exp (a * t) := Real.one_le_exp (by positivity)
  have h2 : 1 + a * t ≤ Real.exp (a * t) := by linarith [Real.add_one_le_exp (a * t)]
  have h3 : (1 + a * t) / a ≤ Real.exp (a * t) / a := div_le_div_of_nonneg_right h2 ha.le
  have h4 : (1 + a * t) / a = 1 / a + t := by field_simp
  have h5 : 0 < 1 / a := by positivity
  rw [h4] at h3
  calc 1 + t ≤ Real.exp (a * t) + Real.exp (a * t) / a := by linarith
    _ = (1 + 1 / a) * Real.exp (a * t) := by ring

omit [DecidableEq ι] in
/-- `(1 + t)³ e^{-(m/2) t} ≤ (1 + 12/m)³ e^{-(m/4) t}` for `m > 0`, `t ≥ 0`. -/
theorem one_add_pow_three_mul_exp_neg_le {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    (1 + t) ^ 3 * Real.exp (-(m / 2) * t) ≤ (1 + 12 / m) ^ 3 * Real.exp (-(m / 4) * t) := by
  have h := one_add_le_mul_exp (a := m / 12) (by positivity) ht
  have h' : 1 / (m / 12) = 12 / m := by field_simp
  rw [h'] at h
  have h3 : (1 + t) ^ 3 ≤ ((1 + 12 / m) * Real.exp (m / 12 * t)) ^ 3 :=
    pow_le_pow_left₀ (by positivity) h 3
  calc (1 + t) ^ 3 * Real.exp (-(m / 2) * t)
      ≤ ((1 + 12 / m) * Real.exp (m / 12 * t)) ^ 3 * Real.exp (-(m / 2) * t) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    _ = (1 + 12 / m) ^ 3 * Real.exp (-(m / 4) * t) := by
        rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        ring

omit [DecidableEq ι] in
theorem latticeWeight_eq_one_add_oneNorm (u : ι → ℤ) : latticeWeight u = 1 + oneNorm u :=
  rfl

/-- **The kernel of a decaying localised family has finite third moments**:
`∑_u |Π((u, μ), (0, ν))| (1 + |u|₁)³ < ∞`. -/
theorem HessianDecay.hasMoments3_hessianKernel [Nonempty ι] {M : ℕ} {Q : LocalHessian ι} {C κ m : ℝ}
    (h : HessianDecay Q C κ m)
    (hκ : 3 ^ Fintype.card ι * (2 * Real.log (2 * Fintype.card ι) + 1) ≤ κ) (hm : 0 < m) :
    HasMoments3 fun μ ν u ↦ hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩ := by
  intro μ ν
  set A : ℝ := C * domainCountConst ι * (∑' w : ι → ℤ, Real.exp (-(m / 2) * oneNorm w))
  have hA₀ : 0 ≤ A := mul_nonneg (mul_nonneg h.nonneg domainCountConst_nonneg)
    (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
  refine Summable.of_nonneg_of_le
    (fun u ↦ mul_nonneg (abs_nonneg _) (pow_nonneg (zero_le_one.trans (one_le_latticeWeight u)) 3))
    (fun u ↦ ?_)
    (((summable_exp_neg_mul_oneNorm (ι := ι) (m := m / 4) (by linarith)).mul_left
      ((1 + 12 / m) ^ 3)).mul_left A)
  have hK := h.abs_hessianKernel_le (M := M) hκ hm ⟨u, μ⟩ ⟨0, ν⟩
  simp only [sub_zero] at hK
  rw [latticeWeight_eq_one_add_oneNorm]
  calc |hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩| * (1 + oneNorm u) ^ 3
      ≤ A * Real.exp (-(m / 2) * oneNorm u) * (1 + oneNorm u) ^ 3 :=
        mul_le_mul_of_nonneg_right hK (pow_nonneg (by linarith [oneNorm_nonneg u]) 3)
    _ = A * ((1 + oneNorm u) ^ 3 * Real.exp (-(m / 2) * oneNorm u)) := by ring
    _ ≤ A * ((1 + 12 / m) ^ 3 * Real.exp (-(m / 4) * oneNorm u)) :=
        mul_le_mul_of_nonneg_left (one_add_pow_three_mul_exp_neg_le hm (oneNorm_nonneg u)) hA₀

omit [Fintype ι] in
/-- The second-moment entry `(μ, ν, μ, ν)` of the kernel of a localised family is its coupling
increment. -/
theorem moment2_hessianKernel_apply_self (M : ℕ) (Q : LocalHessian ι) (μ ν : ι) :
    moment2 (fun μ ν u ↦ hessianKernel M Q ⟨u, μ⟩ ⟨0, ν⟩) μ ν μ ν =
      couplingIncrement M Q μ ν := by
  simp only [moment2, couplingIncrement, mul_assoc]

end Hessian

end LatticeGauge
