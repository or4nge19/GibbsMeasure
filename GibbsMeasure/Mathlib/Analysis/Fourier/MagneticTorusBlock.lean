/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorusCovariant
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.BlockBloch

/-!
# Magnetic periodizations: kernels carried by a box, and the chart of the blocks

Two facts about the magnetic periodizations and the magnetically covariant matrices of
`MagneticTorus` and `MagneticTorusCovariant`.

**Kernels carried by a box.** A kernel on `ℤ^ι` that vanishes outside the box `|v_a| ≤ R` folds
onto a torus of side `N > 2 R` without summation:

* `toTorus_valMinAbs`: the centred representatives `(u a).valMinAbs` are a section of the
  projection `ℤ^ι → (ℤ/N)^ι`;
* `torusFold_eq_apply_valMinAbs`: the fold at `u` is the value of the kernel at the centred
  representative of `u`;
* `magneticPeriodize_apply_eq_apply_valMinAbs`: so the entries of its magnetic periodization are
  `e^{iθ(x - y, y)} k(v)_{ij}`, `v` the centred representative of `x - y`;
* `exists_forall_abs_le_of_ne_zero`, `exists_forall_torusFold_finsupp_eq_apply_valMinAbs`: every
  finitely supported kernel is carried by a box, so that both statements hold for it on all
  large tori.

**The chart of the blocks.** A matrix on the fine torus `(ℤ/ℓN)^ι` that satisfies the covariance
law only for the translations by multiples of `ℓ` is, on the chart `x = ℓ z + r` of the blocks of
side `ℓ` (`ZMod.fineEquiv`) and after a diagonal change of gauge, magnetically covariant on the
coarse torus `(ℤ/N)^ι` for the phase `ℓ² θ`:

* `phase_sq_smul`, `IsTorusQuantized.sq_smul`: the phase of `ℓ² θ` is that of `θ` at the points
  multiplied by `ℓ`, and it is quantized on `(ℤ/N)^ι` when `θ` is quantized on `(ℤ/ℓN)^ι`;
* `toTorus_sub`, `toTorus_smul_torusLift_add`, `toTorus_smul_torusLift`,
  `IsTorusQuantized.phase_smul_torusLift_add`, `IsTorusQuantized.phase_smul_eq_of_toTorus_eq`: the
  chart on the representatives; the gauge `e^{iθ(v, ℓ w)}` depends only on the class of `w` in
  `(ℤ/N)^ι`, so it is the same at the lift `ZMod.torusLift` and at the centred representatives;
* `IsTorusQuantized.isMagneticCovariant_blockChart`: for `θ` quantized on the fine torus
  `(ℤ/ℓN)^ι` and a matrix that satisfies the law of the fine torus for the translations by `ℓ w`,
  **the block chart with the diagonal gauge `D(z, r) = e^{iθ(r̃, ℓ z̃)}` is magnetically
  covariant on the coarse torus** for `ℓ² θ`, the case `ρ (r, i) = r̃` of the chart with offsets
  below (the flat analogue, with no phase and no gauge, is
  `ZMod.isTorusInvariant_submatrix_fineEquiv`);
* `IsTorusQuantized.isMagneticCovariant_blockChart_of_isMagneticCovariant`,
  `IsTorusQuantized.isMagneticCovariant_blockChart_magneticPeriodize`: for `θ` quantized on
  `(ℤ/ℓN)^ι`, the hypothesis holds for the matrices covariant on the fine torus, in particular
  for every magnetic periodization.
* `IsTorusQuantized.isMagneticCovariant_offset`: **the chart with offsets**: for `θ` quantized on
  the fine torus `(ℤ/ℓN)^ι`, a matrix on the coarse torus whose fibre indices sit at arbitrary
  offsets `ρ f` of the fine lattice and which
  satisfies the law of the fine torus at the points `ℓ z̃ + ρ f` is magnetically covariant for
  `ℓ² θ` in the diagonal gauge `e^{iθ(ρ f, ℓ z̃)}`; the fine fields of the block chart have the
  offsets `r̃`, the sites of a coarser lattice embedded at `ℓ z̃ + c` the constant offset `c`, and
  one fibre can hold both (fields and multipliers of a saddle-point matrix).

**Determinants on the chart.** `IsMagneticCovariant.det_toSquareBlock_eq_of_section`: if `x` maps
the fields `(ℤ/N)^ι × F` of the torus bijectively onto the block `b = a` of a square matrix `Ξ`
and the chart `φ(c)⁻¹ Ξ (x c) (x c') φ(c')` in a diagonal gauge with no zero entry is
magnetically covariant, then for every section `s` of the projection `ℤ^ι → (ℤ/N)^ι` the block
has the determinant of the magnetic periodization of the column of the chart unwrapped at `s`, a
finitely supported kernel with values in the matrices on one cell `F`: neither the reindexing nor
the gauge changes the determinant. `IsMagneticCovariant.det_toSquareBlock_eq` is the case of the
lift `ZMod.torusLift`; at the centred section (`toTorus_valMinAbs`) a column carried by the box
`|v_a| ≤ R`, `2 R < N`, is the kernel itself (`torusFold_eq_apply_valMinAbs`).

Searched: Mathlib at the pin and on master (no magnetic periodization; `ZMod.valMinAbs_spec`,
`ZMod.coe_valMinAbs`, `tsum_eq_single` used); open Mathlib pull requests (none on magnetic
translations or periodizations); the carrier: `torusFold`, `magneticPeriodize`, `torusPhase`,
`IsTorusQuantized.phase_eq`, `IsTorusQuantized.torusPhase_toTorus`, `IsTorusQuantized.mul`
(`MagneticTorus`, `MagneticPerSite`), `torusFold_mapDomain` (`MagneticTorusCovariant`: the fold
of a kernel carried by a system of representatives), `ZMod.piBlockEquiv`, `ZMod.fineEquiv`,
`ZMod.piBlockEquiv_symm_add`, `ZMod.isTorusInvariant_submatrix_fineEquiv` (`FiniteAbelian/
BlockBloch`: the chart and the case `θ = 0`), `MagneticKernel.periodize_blockKernel`
(`FiniteAbelian/BlockKernel`: stencils on the chart, `θ = 0`); no fold formula for a kernel
carried by a box and no statement on the chart of the blocks for a nonzero phase. For the
determinants on the chart: Mathlib at the pin and on master (`Matrix.det_reindex_self`,
`Matrix.det_mul_row`, `Matrix.det_mul_column` used; `Matrix.equiv_block_det` and
`Matrix.det_toSquareBlock_id` are the only determinants of single blocks; none through a
bijection from another index type); open Mathlib pull requests (none); the carrier
(`Matrix.det_diagonal_inv_mul_mul_diagonal`, a model file outside this import closure, the
diagonal step for unit diagonals; not imported, and no copy is made here). For the section form
and the centred section: the carrier (`IsMagneticCovariant.magneticPeriodize_mapDomain_eq` takes
any section; no determinant statement at a section other than `ZMod.torusLift`, no lemma on
`toTorus` of the centred representatives besides the step inside `torusFold_eq_apply_valMinAbs`);
Mathlib at the pin (`ZMod.coe_valMinAbs` used).

## References

* J. Zak, *Magnetic translation group*, Phys. Rev. 134 (1964), A1602–A1606.
-/

@[expose] public section

namespace MagneticKernel

/-! ### The fold of a kernel carried by a box -/

section Local

variable {ι : Type*} {N : ℕ} {n : Type*} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- **The centred representatives are a section of the torus**: `toTorus N` maps the family of
the centred representatives `(u a).valMinAbs` back to `u` (`ZMod.coe_valMinAbs`). -/
theorem toTorus_valMinAbs (u : ι → ZMod N) : toTorus N (fun a ↦ (u a).valMinAbs) = u :=
  funext fun a ↦ ZMod.coe_valMinAbs (u a)

/-- **The fold of a kernel carried by a box smaller than the torus**: if `k` vanishes outside the
box `|v_a| ≤ R` and `2 R < N`, the fold of `k` onto `(ℤ/N)^ι` at `u` is the value of `k` at the
centred representative of `u` (`ZMod.valMinAbs`), with no sum. -/
theorem torusFold_eq_apply_valMinAbs [Fintype ι] [NeZero N] {k : (ι → ℤ) → Matrix n n ℂ}
    {R : ℕ} (hR : 2 * R < N) (hk : ∀ v, k v ≠ 0 → ∀ a, |v a| ≤ R) (u : ι → ZMod N) :
    torusFold N k u = k fun a ↦ (u a).valMinAbs := by
  have hc : toTorus N (fun a ↦ (u a).valMinAbs) = u :=
    funext fun a ↦ ZMod.coe_valMinAbs (u a)
  unfold torusFold
  refine (tsum_eq_single (fun a ↦ (u a).valMinAbs) fun v hv ↦ ?_).trans
    (by rw [ite_eq_left hc])
  by_cases h : toTorus N v = u
  · rw [ite_eq_left h]
    by_contra hne
    refine hv (funext fun a ↦ ?_)
    have hb := abs_le.1 (hk v hne a)
    refine ((ZMod.valMinAbs_spec (u a) (v a)).2 ⟨(congrFun h a).symm, ?_⟩).symm
    rw [Set.mem_Ioc]
    constructor <;> omega
  · exact ite_eq_right h


/-- **The magnetic periodization of a kernel carried by a box smaller than the torus has the
entries of the kernel**: if `k` vanishes outside the box `|v_a| ≤ R` and `2 R < N`, then
`T_N(k) (x, i) (y, j) = e^{iθ(x - y, y)} k(v)_{ij}`, `v` the centred representative of `x - y`.
No sum over the periods remains. -/
theorem magneticPeriodize_apply_eq_apply_valMinAbs [Fintype ι] [NeZero N]
    {k : (ι → ℤ) → Matrix n n ℂ} {R : ℕ} (hR : 2 * R < N)
    (hk : ∀ v, k v ≠ 0 → ∀ a, |v a| ≤ R) (x y : ι → ZMod N) (i j : n) :
    magneticPeriodize N θ k (x, i) (y, j) =
      torusPhase N θ (x - y) y * k (fun a ↦ ((x - y) a).valMinAbs) i j := by
  rw [magneticPeriodize_apply, torusFold_eq_apply_valMinAbs hR hk]

/-- **A finitely supported kernel is carried by a box**: there is `R` with `|v_a| ≤ R` at every
point `v` where the kernel does not vanish. -/
theorem exists_forall_abs_le_of_ne_zero [Finite ι] (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    ∃ R : ℕ, ∀ v, k v ≠ 0 → ∀ a, |v a| ≤ R := by
  cases nonempty_fintype ι
  refine ⟨k.support.sup fun v ↦ Finset.univ.sup fun a ↦ (v a).natAbs, fun v hv a ↦ ?_⟩
  rw [Int.abs_eq_natAbs, Nat.cast_le]
  exact (Finset.le_sup (f := fun a ↦ (v a).natAbs) (Finset.mem_univ a)).trans
    (Finset.le_sup (f := fun v : ι → ℤ ↦ Finset.univ.sup fun a ↦ (v a).natAbs)
      (Finsupp.mem_support_iff.2 hv))


/-- **Every finitely supported kernel is carried by a box smaller than all large tori**: there
is `R` such that on every torus of side `N > 2 R` the fold of `k` is its value at the centred
representative and the entries of its magnetic periodization are the phase times that value: the
hypotheses of `torusFold_eq_apply_valMinAbs` and `magneticPeriodize_apply_eq_apply_valMinAbs`
hold together. -/
theorem exists_forall_torusFold_finsupp_eq_apply_valMinAbs [Fintype ι]
    (k : (ι → ℤ) →₀ Matrix n n ℂ) :
    ∃ R : ℕ, ∀ (N : ℕ) [NeZero N], 2 * R < N →
      (∀ u : ι → ZMod N, torusFold N ⇑k u = k fun a ↦ (u a).valMinAbs) ∧
      ∀ (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (x y : ι → ZMod N) (i j : n),
        magneticPeriodize N θ ⇑k (x, i) (y, j) =
          torusPhase N θ (x - y) y * k (fun a ↦ ((x - y) a).valMinAbs) i j := by
  obtain ⟨R, hR⟩ := exists_forall_abs_le_of_ne_zero k
  exact ⟨R, fun N _ hN ↦ ⟨fun u ↦ torusFold_eq_apply_valMinAbs hN hR u,
    fun _ x y i j ↦ magneticPeriodize_apply_eq_apply_valMinAbs hN hR x y i j⟩⟩

end Local

/-! ### Covariance on the chart of the blocks -/

section Block

variable {ι : Type*} {ℓ N : ℕ} {κ κ' : Type*} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

theorem toTorus_sub (v w : ι → ℤ) : toTorus N (v - w) = toTorus N v - toTorus N w := by
  funext a
  simp [toTorus]

/-- The phase of `ℓ² θ` is the phase of `θ` at the points multiplied by `ℓ`. -/
theorem phase_sq_smul {G : Type*} [AddCommGroup G] (θ : G →+ G →+ ℝ) (ℓ : ℕ) (v w : G) :
    phase (((ℓ : ℝ) ^ 2) • θ) v w = phase θ ((ℓ : ℤ) • v) ((ℓ : ℤ) • w) := by
  have e : (((ℓ : ℝ) ^ 2) • θ) v w = θ ((ℓ : ℤ) • v) ((ℓ : ℤ) • w) := by
    rw [map_zsmul θ (ℓ : ℤ), AddMonoidHom.zsmul_apply, map_zsmul (θ v) (ℓ : ℤ),
      AddMonoidHom.smul_apply, AddMonoidHom.smul_apply]
    generalize θ v w = x
    simp only [smul_eq_mul, zsmul_eq_mul]
    push_cast
    ring
  rw [phase, phase, e]

/-- **Quantization of the coarse flux**: if the phase of `θ` is quantized on `(ℤ/ℓN)^ι`, the
phase of `ℓ² θ` is quantized on `(ℤ/N)^ι`. -/
theorem IsTorusQuantized.sq_smul (hq : IsTorusQuantized (ℓ * N) θ) :
    IsTorusQuantized N (((ℓ : ℝ) ^ 2) • θ) := by
  intro v w
  have e : (ℓ : ℤ) • ((N : ℤ) • w) = ((ℓ * N : ℕ) : ℤ) • w := by rw [smul_smul, Nat.cast_mul]
  rw [phase_sq_smul, phase_sq_smul, e]
  exact hq ((ℓ : ℤ) • v) w


/-- **The chart of the blocks on the representatives**: the point `(z, r)` of the block chart of
the fine torus (`ZMod.piBlockEquiv`) is the class of `ℓ z̃ + r̃`, `z̃` and `r̃` the lifts. -/
theorem toTorus_smul_torusLift_add [NeZero ℓ] [NeZero N] (z : ι → ZMod N) (r : ι → ZMod ℓ) :
    toTorus (ℓ * N) ((ℓ : ℤ) • ZMod.torusLift z + ZMod.torusLift r) =
      (ZMod.piBlockEquiv ℓ N ι).symm (z, r) := by
  funext μ
  have e : ((ℓ : ℤ) • ZMod.torusLift z + ZMod.torusLift r) μ =
      ((ℓ * (z μ).val + (r μ).val : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul]
    rfl
  exact (congrArg (Int.cast : ℤ → ZMod (ℓ * N)) e).trans (Int.cast_natCast _)

/-- The fine translation `ℓ w` of a coarse translation `w` is the class of `ℓ w̃`. -/
theorem toTorus_smul_torusLift (w : ι → ZMod N) :
    toTorus (ℓ * N) ((ℓ : ℤ) • ZMod.torusLift w) =
      fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N)) := by
  funext μ
  have e : ((ℓ : ℤ) • ZMod.torusLift w) μ = ((ℓ * (w μ).val : ℕ) : ℤ) := by
    rw [Nat.cast_mul]
    rfl
  exact (congrArg (Int.cast : ℤ → ZMod (ℓ * N)) e).trans (Int.cast_natCast _)


/-- **The gauge of the block chart under a coarse translation**: if the phase of `θ` is quantized
on `(ℤ/ℓN)^ι`, then `e^{iθ(v, ℓ (z + w)~)} = e^{iθ(v, ℓ z̃)} e^{iθ(v, ℓ w̃)}` for coarse sites
`z`, `w` (the lifts of `z + w` and of `z`, `w` differ by a multiple of `N`). -/
theorem IsTorusQuantized.phase_smul_torusLift_add [NeZero N] (hq : IsTorusQuantized (ℓ * N) θ)
    (v : ι → ℤ) (z w : ι → ZMod N) :
    phase θ v ((ℓ : ℤ) • ZMod.torusLift (z + w)) =
      phase θ v ((ℓ : ℤ) • ZMod.torusLift z) * phase θ v ((ℓ : ℤ) • ZMod.torusLift w) := by
  obtain ⟨c, hc⟩ := exists_eq_add_smul_of_toTorus_eq (N := N) (v := ZMod.torusLift (z + w))
    (v' := ZMod.torusLift z + ZMod.torusLift w)
    (by rw [toTorus_add, toTorus_torusLift, toTorus_torusLift, toTorus_torusLift])
  have e : (ℓ : ℤ) • ZMod.torusLift z + (ℓ : ℤ) • ZMod.torusLift w =
      (ℓ : ℤ) • ZMod.torusLift (z + w) + ((ℓ * N : ℕ) : ℤ) • c := by
    rw [← smul_add, hc, smul_add, smul_smul, Nat.cast_mul]
  rw [← phase_add_right, e, phase_add_right, (hq v c).1, mul_one]

/-- **The gauge of the block chart at any representative**: if the phase of `θ` is quantized on
the fine torus `(ℤ/ℓN)^ι`, then `e^{iθ(v, ℓ w)}` depends only on the class of `w` in `(ℤ/N)^ι`;
in particular it is the same at the lift `ZMod.torusLift z` (values in `[0, N)^ι`) and at the
centred representatives `(z a).valMinAbs` (`toTorus_torusLift`, `toTorus_valMinAbs`). It is
`IsTorusQuantized.phase_eq` at the side `ℓ N`: `ℓ w` and `ℓ w'` have the same class modulo `ℓ N`. -/
theorem IsTorusQuantized.phase_smul_eq_of_toTorus_eq (hq : IsTorusQuantized (ℓ * N) θ)
    (v : ι → ℤ) {w w' : ι → ℤ} (h : toTorus N w = toTorus N w') :
    phase θ v ((ℓ : ℤ) • w') = phase θ v ((ℓ : ℤ) • w) := by
  refine hq.phase_eq rfl ?_
  obtain ⟨c, rfl⟩ := exists_eq_add_smul_of_toTorus_eq h
  rw [smul_add, smul_smul, ← Nat.cast_mul, toTorus_add]
  have h0 : toTorus (ℓ * N) (((ℓ * N : ℕ) : ℤ) • c) = 0 := by
    funext a
    simp only [toTorus, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast,
      ZMod.natCast_self, zero_mul, Pi.zero_apply]
  rw [h0, add_zero]


/-- **Covariance of a matrix on the coarse torus whose fibre indices sit at offsets of the fine
torus.** Let the phase of `θ` be quantized on the fine torus `(ℤ/ℓN)^ι`, let `ρ : F → ℤ^ι`,
`ρ' : F' → ℤ^ι` place the fibre indices in the fine lattice, and let a matrix `M` on the coarse
torus `(ℤ/N)^ι` with fibres `F`, `F'` satisfy the law of the fine torus at the points
`ℓ z̃ + ρ f` under the coarse translations:
`M (z + w, f) (z' + w, f') = e^{iθ(ℓ (z̃ - z̃') + ρ f - ρ' f', ℓ w̃)} M (z, f) (z', f')`.
Then `M̃ (p, q) = D(p)⁻¹ M (p, q) D'(q)` with the diagonal gauges `D(z, f) = e^{iθ(ρ f, ℓ z̃)}`,
`D'(z', f') = e^{iθ(ρ' f', ℓ z̃')}` is magnetically covariant on `(ℤ/N)^ι` for the phase `ℓ² θ`.
The offsets are arbitrary: the fine fields of the block chart have `ρ (r, i) = r̃`
(`IsTorusQuantized.isMagneticCovariant_blockChart`), the sites of a coarser lattice embedded at
the points `ℓ z̃ + c` have the constant offset `c`, and both can share one fibre. -/
theorem IsTorusQuantized.isMagneticCovariant_offset [NeZero N]
    (hq : IsTorusQuantized (ℓ * N) θ) {F F' : Type*} (ρ : F → ι → ℤ) (ρ' : F' → ι → ℤ)
    {M : Matrix ((ι → ZMod N) × F) ((ι → ZMod N) × F') ℂ}
    (hM : ∀ (w : ι → ZMod N) z z' f f', M (z + w, f) (z' + w, f') =
      phase θ ((ℓ : ℤ) • (ZMod.torusLift z - ZMod.torusLift z') + (ρ f - ρ' f'))
        ((ℓ : ℤ) • ZMod.torusLift w) * M (z, f) (z', f')) :
    IsMagneticCovariant N (((ℓ : ℝ) ^ 2) • θ)
      (Matrix.of fun (p : (ι → ZMod N) × F) (q : (ι → ZMod N) × F') ↦
        (phase θ (ρ p.2) ((ℓ : ℤ) • ZMod.torusLift p.1))⁻¹ * M p q *
          phase θ (ρ' q.2) ((ℓ : ℤ) • ZMod.torusLift q.1)) := by
  have alg : ∀ a b a' b' Pf Pc m : ℂ, b ≠ 0 → Pf * b' = Pc * b →
      (a * b)⁻¹ * (Pf * m) * (a' * b') = Pc * (a⁻¹ * m * a') := by
    intro a b a' b' Pf Pc m hb h
    have h' : b⁻¹ * (Pf * b') = Pc := by rw [h, mul_comm Pc, inv_mul_cancel_left₀ hb]
    rw [mul_inv]
    linear_combination (a⁻¹ * m * a') * h'
  rintro z z' w f f'
  have hc : torusPhase N (((ℓ : ℝ) ^ 2) • θ) (z - z') w =
      phase θ ((ℓ : ℤ) • (ZMod.torusLift z - ZMod.torusLift z'))
        ((ℓ : ℤ) • ZMod.torusLift w) := by
    have h1 := hq.sq_smul.torusPhase_toTorus (ZMod.torusLift z - ZMod.torusLift z')
      (ZMod.torusLift w)
    rw [toTorus_sub, toTorus_torusLift, toTorus_torusLift, toTorus_torusLift] at h1
    rw [h1, phase_sq_smul]
  have hP : phase θ ((ℓ : ℤ) • (ZMod.torusLift z - ZMod.torusLift z') + (ρ f - ρ' f'))
        ((ℓ : ℤ) • ZMod.torusLift w) * phase θ (ρ' f') ((ℓ : ℤ) • ZMod.torusLift w) =
      phase θ ((ℓ : ℤ) • (ZMod.torusLift z - ZMod.torusLift z'))
          ((ℓ : ℤ) • ZMod.torusLift w) *
        phase θ (ρ f) ((ℓ : ℤ) • ZMod.torusLift w) := by
    rw [← phase_add_left, ← phase_add_left]
    refine congrArg (fun v ↦ phase θ v ((ℓ : ℤ) • ZMod.torusLift w)) ?_
    abel
  have hb : phase θ (ρ f) ((ℓ : ℤ) • ZMod.torusLift w) ≠ 0 := fun h0 ↦ by
    have hn := norm_phase θ (ρ f) ((ℓ : ℤ) • ZMod.torusLift w)
    rw [h0, _root_.norm_zero] at hn
    exact zero_ne_one hn
  simp only [Matrix.of_apply]
  rw [hM w z z' f f', hc, hq.phase_smul_torusLift_add (ρ f) z w,
    hq.phase_smul_torusLift_add (ρ' f') z' w]
  exact alg _ _ _ _ _ _ _ hb hP

/-- **Covariance under the translations of the blocks is magnetic covariance on the coarse torus,
after a diagonal change of gauge.** Let the phase of `θ` be quantized on the fine torus
`(ℤ/ℓN)^ι` and let `M` satisfy the covariance law for the translations by `ℓ w`, `w` a coarse
translation: `M (x + ℓ w, i) (y + ℓ w, j) = e^{iθ(x - y, ℓ w)} M (x, i) (y, j)`. On the chart
`x = ℓ z + r` of the blocks (`ZMod.fineEquiv`), the matrix
`M̃ ((z, r, i), (z', r', j)) = D(z, r)⁻¹ M ((ℓ z + r, i), (ℓ z' + r', j)) D(z', r')` with the
diagonal gauge `D(z, r) = e^{iθ(r̃, ℓ z̃)}` is magnetically covariant on the coarse torus
`(ℤ/N)^ι`, with fibres `(ℤ/ℓ)^ι × κ`, `(ℤ/ℓ)^ι × κ'` and the phase `ℓ² θ`. It is the case
`ρ (r, i) = r̃` of `IsTorusQuantized.isMagneticCovariant_offset`, in whose proof the phase of
the law splits into the coarse phase and the factor `e^{iθ(r̃, ℓ w̃)} e^{-iθ(r̃', ℓ w̃)}` of the
fibre indices, which the gauge absorbs. -/
theorem IsTorusQuantized.isMagneticCovariant_blockChart [NeZero ℓ] [NeZero N]
    (hq : IsTorusQuantized (ℓ * N) θ)
    {M : Matrix ((ι → ZMod (ℓ * N)) × κ) ((ι → ZMod (ℓ * N)) × κ') ℂ}
    (hM : ∀ (w : ι → ZMod N) x y i j,
      M (x + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), i)
          (y + (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))), j) =
        torusPhase (ℓ * N) θ (x - y) (fun μ ↦ ((ℓ * (w μ).val : ℕ) : ZMod (ℓ * N))) *
          M (x, i) (y, j)) :
    IsMagneticCovariant N (((ℓ : ℝ) ^ 2) • θ)
      (Matrix.of fun (p : (ι → ZMod N) × ((ι → ZMod ℓ) × κ))
          (q : (ι → ZMod N) × ((ι → ZMod ℓ) × κ')) ↦
        (phase θ (ZMod.torusLift p.2.1) ((ℓ : ℤ) • ZMod.torusLift p.1))⁻¹ *
          M ((ZMod.fineEquiv ℓ N ι κ).symm p) ((ZMod.fineEquiv ℓ N ι κ').symm q) *
          phase θ (ZMod.torusLift q.2.1) ((ℓ : ℤ) • ZMod.torusLift q.1)) := by
  refine hq.isMagneticCovariant_offset (fun f : (ι → ZMod ℓ) × κ ↦ ZMod.torusLift f.1)
    (fun f : (ι → ZMod ℓ) × κ' ↦ ZMod.torusLift f.1)
    (M := Matrix.of fun p q ↦
      M ((ZMod.fineEquiv ℓ N ι κ).symm p) ((ZMod.fineEquiv ℓ N ι κ').symm q)) ?_
  rintro w z z' ⟨r, i⟩ ⟨r', j⟩
  simp only [Matrix.of_apply, ZMod.fineEquiv_symm_apply, ZMod.piBlockEquiv_symm_add]
  rw [hM w _ _ i j]
  congr 1
  rw [← toTorus_smul_torusLift_add, ← toTorus_smul_torusLift_add, ← toTorus_sub,
    ← toTorus_smul_torusLift (ℓ := ℓ) w, hq.torusPhase_toTorus]
  refine congrArg (fun v ↦ phase θ v ((ℓ : ℤ) • ZMod.torusLift w)) ?_
  rw [smul_sub]
  abel


/-- A matrix magnetically covariant on the fine torus satisfies the hypothesis of
`IsTorusQuantized.isMagneticCovariant_blockChart` (the law at the translations `ℓ w`): its block
chart with the diagonal gauge is magnetically covariant on the coarse torus for `ℓ² θ`. -/
theorem IsTorusQuantized.isMagneticCovariant_blockChart_of_isMagneticCovariant [NeZero ℓ]
    [NeZero N] (hq : IsTorusQuantized (ℓ * N) θ)
    {M : Matrix ((ι → ZMod (ℓ * N)) × κ) ((ι → ZMod (ℓ * N)) × κ') ℂ}
    (hM : IsMagneticCovariant (ℓ * N) θ M) :
    IsMagneticCovariant N (((ℓ : ℝ) ^ 2) • θ)
      (Matrix.of fun (p : (ι → ZMod N) × ((ι → ZMod ℓ) × κ))
          (q : (ι → ZMod N) × ((ι → ZMod ℓ) × κ')) ↦
        (phase θ (ZMod.torusLift p.2.1) ((ℓ : ℤ) • ZMod.torusLift p.1))⁻¹ *
          M ((ZMod.fineEquiv ℓ N ι κ).symm p) ((ZMod.fineEquiv ℓ N ι κ').symm q) *
          phase θ (ZMod.torusLift q.2.1) ((ℓ : ℤ) • ZMod.torusLift q.1)) :=
  hq.isMagneticCovariant_blockChart fun _ x y i j ↦ hM x y _ i j

/-- **Joint witness of `IsTorusQuantized.isMagneticCovariant_blockChart`**: for every kernel `k`
and every phase quantized on the fine torus, the magnetic periodization `T_{ℓN}(k)` on the chart
of the blocks, with the diagonal gauge, is magnetically covariant on the coarse torus for
`ℓ² θ`. -/
theorem IsTorusQuantized.isMagneticCovariant_blockChart_magneticPeriodize [Fintype ι]
    [NeZero ℓ] [NeZero N] (hq : IsTorusQuantized (ℓ * N) θ) (k : (ι → ℤ) → Matrix κ κ ℂ) :
    IsMagneticCovariant N (((ℓ : ℝ) ^ 2) • θ)
      (Matrix.of fun (p : (ι → ZMod N) × ((ι → ZMod ℓ) × κ))
          (q : (ι → ZMod N) × ((ι → ZMod ℓ) × κ)) ↦
        (phase θ (ZMod.torusLift p.2.1) ((ℓ : ℤ) • ZMod.torusLift p.1))⁻¹ *
          magneticPeriodize (ℓ * N) θ k ((ZMod.fineEquiv ℓ N ι κ).symm p)
            ((ZMod.fineEquiv ℓ N ι κ).symm q) *
          phase θ (ZMod.torusLift q.2.1) ((ℓ : ℤ) • ZMod.torusLift q.1)) :=
  hq.isMagneticCovariant_blockChart_of_isMagneticCovariant
    (hq.isMagneticCovariant_magneticPeriodize k)

end Block

/-! ### Determinants on the chart -/

section BlockDeterminant

variable {ι : Type*} {N : ℕ} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- **The determinant of a diagonal block whose chart is magnetically covariant, unwrapped at any
section of the torus**: let `x` map the fields `(ℤ/N)^ι × F` of the torus bijectively onto the
block `b = a` of a square matrix `Ξ`, and let the chart `M (c, c') = φ(c)⁻¹ Ξ (x c) (x c') φ(c')`
in a diagonal gauge `φ` with no zero entry be magnetically covariant. Then for every section `s`
of the projection `ℤ^ι → (ℤ/N)^ι` (`toTorus N (s u) = u`) the block has the determinant of the
magnetic periodization of the column of `M` unwrapped at `s`, the finitely supported kernel on
`ℤ^ι` with the value `M (u, ·) (0, ·)` at `s u`
(`IsMagneticCovariant.magneticPeriodize_mapDomain_eq`): neither the reindexing
(`Matrix.det_reindex_self`) nor the gauge (`Matrix.det_mul_row`, `Matrix.det_mul_column`) changes
the determinant. The centred section `u ↦ fun a ↦ (u a).valMinAbs`
is one (`ZMod.coe_valMinAbs`), the lift `ZMod.torusLift` another. -/
theorem IsMagneticCovariant.det_toSquareBlock_eq_of_section [Fintype ι] [DecidableEq ι]
    [NeZero N] {F m β : Type*} [Fintype F] [DecidableEq F]
    (Ξ : Matrix m m ℂ) (b : m → β) (a : β)
    [Fintype {i // b i = a}] [DecidableEq {i // b i = a}] {x : (ι → ZMod N) × F → m}
    (hx : Set.BijOn x Set.univ {i | b i = a}) {φ : (ι → ZMod N) × F → ℂ} (hφ : ∀ c, φ c ≠ 0)
    {M : Matrix ((ι → ZMod N) × F) ((ι → ZMod N) × F) ℂ}
    (hMφ : M = Matrix.of fun c c' ↦ (φ c)⁻¹ * Ξ (x c) (x c') * φ c')
    (hM : IsMagneticCovariant N θ M) {s : (ι → ZMod N) → ι → ℤ}
    (hs : ∀ u, toTorus N (s u) = u) :
    (Ξ.toSquareBlock b a).det = (magneticPeriodize N θ ⇑(Finsupp.mapDomain s
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)))).det := by
  rw [hM.magneticPeriodize_mapDomain_eq hs, hMφ]
  let σ : (ι → ZMod N) × F ≃ {i // b i = a} :=
    Equiv.ofBijective (fun c ↦ ⟨x c, hx.mapsTo (Set.mem_univ c)⟩)
      ⟨fun c c' h ↦ hx.injOn (Set.mem_univ c) (Set.mem_univ c') (congrArg Subtype.val h),
        fun i ↦ (hx.surjOn (show (i : m) ∈ {j | b j = a} from i.2)).imp fun _ hc ↦
          Subtype.ext hc.2⟩
  have h1 : (Ξ.toSquareBlock b a).det = (Matrix.of fun c c' ↦ Ξ (x c) (x c')).det :=
    (Matrix.det_reindex_self σ.symm (Ξ.toSquareBlock b a)).symm
  have e : (Matrix.of fun c c' ↦ (φ c)⁻¹ * Ξ (x c) (x c') * φ c') =
      Matrix.of fun c c' ↦ φ c' * (Matrix.of fun c c' ↦
        (φ c)⁻¹ * (Matrix.of fun c c' ↦ Ξ (x c) (x c')) c c') c c' := by
    ext c c'
    simp only [Matrix.of_apply]
    ring
  rw [h1, e, Matrix.det_mul_row, Matrix.det_mul_column, ← mul_assoc, ← Finset.prod_mul_distrib,
    Finset.prod_eq_one fun c _ ↦ mul_inv_cancel₀ (hφ c), one_mul]

/-- **The determinant of a diagonal block whose chart is magnetically covariant after a diagonal
change of gauge**: let `x` map the fields `(ℤ/N)^ι × F` of the torus bijectively onto the block
`b = a` of a square matrix `Ξ`, and let the chart `M (c, c') = φ(c)⁻¹ Ξ (x c) (x c') φ(c')` in a
diagonal gauge `φ` with no zero entry be magnetically covariant. Then the block has the
determinant of the magnetic periodization of the unwrapped column of `M`, the finitely supported
kernel on `ℤ^ι` with values in the matrices on one cell `F`
unwrapped at the lift `ZMod.torusLift`: the case `s = ZMod.torusLift` of
`IsMagneticCovariant.det_toSquareBlock_eq_of_section` (`toTorus_torusLift`). -/
theorem IsMagneticCovariant.det_toSquareBlock_eq [Fintype ι] [DecidableEq ι] [NeZero N]
    {F m β : Type*} [Fintype F] [DecidableEq F]
    (Ξ : Matrix m m ℂ) (b : m → β) (a : β)
    [Fintype {i // b i = a}] [DecidableEq {i // b i = a}] {x : (ι → ZMod N) × F → m}
    (hx : Set.BijOn x Set.univ {i | b i = a}) {φ : (ι → ZMod N) × F → ℂ} (hφ : ∀ c, φ c ≠ 0)
    {M : Matrix ((ι → ZMod N) × F) ((ι → ZMod N) × F) ℂ}
    (hMφ : M = Matrix.of fun c c' ↦ (φ c)⁻¹ * Ξ (x c) (x c') * φ c')
    (hM : IsMagneticCovariant N θ M) :
    (Ξ.toSquareBlock b a).det = (magneticPeriodize N θ ⇑(Finsupp.mapDomain ZMod.torusLift
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j)))).det := by
  exact IsMagneticCovariant.det_toSquareBlock_eq_of_section Ξ b a hx hφ hMφ hM toTorus_torusLift

end BlockDeterminant

end MagneticKernel

/-! ### Axiom guards -/

/-- info:
'MagneticKernel.torusFold_eq_apply_valMinAbs' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.torusFold_eq_apply_valMinAbs

/-- info:
'MagneticKernel.magneticPeriodize_apply_eq_apply_valMinAbs' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.magneticPeriodize_apply_eq_apply_valMinAbs

/-- info:
'MagneticKernel.toTorus_sub' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.toTorus_sub

/-- info:
'MagneticKernel.phase_sq_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.phase_sq_smul

/-- info:
'MagneticKernel.IsTorusQuantized.sq_smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.sq_smul

/-- info:
'MagneticKernel.toTorus_smul_torusLift_add' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.toTorus_smul_torusLift_add

/-- info:
'MagneticKernel.toTorus_smul_torusLift' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.toTorus_smul_torusLift

/-- info:
'MagneticKernel.IsTorusQuantized.phase_smul_torusLift_add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.phase_smul_torusLift_add

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_blockChart' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_blockChart

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_blockChart_of_isMagneticCovariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_blockChart_of_isMagneticCovariant

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_blockChart_magneticPeriodize' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_blockChart_magneticPeriodize

/-- info:
'MagneticKernel.exists_forall_abs_le_of_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_forall_abs_le_of_ne_zero

/-- info:
'MagneticKernel.exists_forall_torusFold_finsupp_eq_apply_valMinAbs' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.exists_forall_torusFold_finsupp_eq_apply_valMinAbs

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_offset' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_offset

/-- info:
'MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq

/-- info:
'MagneticKernel.toTorus_valMinAbs' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.toTorus_valMinAbs

/-- info:
'MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq_of_section' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.det_toSquareBlock_eq_of_section

/-- info:
'MagneticKernel.IsTorusQuantized.phase_smul_eq_of_toTorus_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.phase_smul_eq_of_toTorus_eq
