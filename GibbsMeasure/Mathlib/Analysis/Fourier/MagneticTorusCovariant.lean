/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.Fourier.MagneticTorus
public import GibbsMeasure.Mathlib.Analysis.Fourier.FiniteAbelian.Bloch

/-!
# Magnetically covariant matrices on the torus

A matrix on the fields of the discrete torus `(ℤ/N)^ι` with fibres `n`, `n'` is *magnetically
covariant* for a phase `θ` (`MagneticKernel.IsMagneticCovariant`) if
`M (x + u, i) (y + u, j) = e^{iθ(x - y, u)} M (x, i) (y, j)` for every translation `u`. It is the
law of the magnetic periodizations `T_N(k)` of `MagneticTorus` under torus quantization, in the
gauge `θ(x - y, y)` of the twisted convolution; for `θ = 0` it is `Matrix.IsTorusInvariant`. In
the literature it is the commutation with the magnetic translations (J. Zak, *Magnetic
translation group*, Phys. Rev. 134 (1964), A1602); the translation operators themselves are not
introduced here.

* `IsMagneticCovariant.apply_eq`: a covariant matrix is determined by its column at `0`,
  `M (x, i) (y, j) = e^{iθ(x - y, y)} M (x - y, i) (0, j)`;
* `IsMagneticCovariant.magneticPeriodize_eq`: **a covariant matrix is the magnetic periodization
  of every kernel that folds to its column at `0`**; no quantization is used;
* `torusFold_mapDomain`: the fold of the push-forward `Finsupp.mapDomain s r` of a function `r`
  on the torus along a section `s` of the reduction `ℤ^ι → (ℤ/N)^ι` is `r`;
  `IsMagneticCovariant.magneticPeriodize_mapDomain_eq`: hence **a covariant matrix is the
  periodization of its unwrapped column**, for every section (the lift `ZMod.torusLift` to
  `[0, N)^ι`, or the centred lift);
* `IsTorusQuantized.isMagneticCovariant_magneticPeriodize`: **the converse**: under torus
  quantization every magnetic periodization is covariant;
* `IsTorusQuantized.isMagneticCovariant_iff`: under torus quantization the covariant matrices are
  exactly the periodizations of the finitely supported kernels;
* `IsTorusQuantized.isMagneticCovariant_mul`: products of covariant matrices are covariant under
  torus quantization; `IsMagneticCovariant.fromBlocks`: a matrix on the fibre `n ⊕ m` whose four
  blocks are covariant is covariant (the form of a saddle-point matrix on fields and multipliers);
* `isMagneticCovariant_zero_iff`: for `θ = 0` covariance is torus invariance.
* `IsMagneticCovariant.add`, `IsMagneticCovariant.smul`: sums and scalar multiples of covariant
  matrices are covariant; `IsTorusQuantized.isMagneticCovariant_conjTranspose`: under torus
  quantization so is the conjugate transpose, by `IsTorusQuantized.torusPhase_neg_left`;
  `IsTorusQuantized.isMagneticCovariant_transpose`: the transpose is covariant for the opposite
  phase `-θ`.
* `phase_neg_flip`, `IsTorusQuantized.neg_flip`,
  `IsTorusQuantized.isMagneticCovariant_neg_flip_iff`: **the sector law**: under torus
  quantization of `θ` the form `-θ.flip`, `(v, w) ↦ -θ(w, v)`, is quantized, and a matrix is
  covariant for it if and only if it intertwines the translations twisted by the diagonal phases
  `e^{iθ(u, ·)}`: `e^{iθ(u, x)} M (x + u, i) (y + u, j) = e^{iθ(u, y)} M (x, i) (y, j)`.
* `smul_neg_flip_smul_smul_intPhase`: **the sector form of an integer phase**: for a real matrix
  `Θ` and reals `c`, `q`, `s`, `c (-(q s θ_Θ).flip) = s θ_{Θ'}` with `Θ' a b = -c q Θ b a`; with
  `c = L^{2k}` and a charge `q` it writes the form of the block chart of a charge sector as the
  phase `s • intPhase Θ'` of the per-site expansion.

Searched: Mathlib at the pin and on master (no magnetic or twisted periodization and no magnetic
translation; `Finsupp.mapDomain`, `Finsupp.mapDomain_apply_of_injective`,
`Finsupp.mapDomain_of_notMem_range`, `Finsupp.equivFunOnFinite` used); open Mathlib pull requests
(none on magnetic translations or periodizations); the carrier: `Matrix.IsTorusInvariant`,
`Matrix.IsTorusInvariant.apply_eq`, `isTorusInvariant_periodize` (the flat case,
`FiniteAbelian/Bloch`), `magneticPeriodize`, `torusFold`, `torusPhase`,
`IsTorusQuantized.torusPhase_add_right`, `IsTorusQuantized.magneticPeriodize_tconv`
(`MagneticTorus`), `ZMod.torusLift`, `ZMod.torusCast_valMinAbs` (`Data/ZMod/TorusLift`),
`Matrix.periodize` (`LinearAlgebra/Matrix/Periodize`: periodization along finite fibres, another
object); no covariance statement for `magneticPeriodize` and no right inverse of `torusFold`.
For the sector form of an integer phase: Mathlib at the pin (`AddMonoidHom.flip_apply`,
`Finset.sum_comm` used; no integer phase); the carrier (`intPhase_apply`; `intPhase_sq_smul`
scales the arguments, not the form; no statement on the flip of `intPhase`).
-/

@[expose] public section

open Complex Finset
open scoped Matrix Matrix.Norms.L2Operator NNReal

namespace MagneticKernel

/-! ### Magnetically covariant matrices -/

section Covariant

variable {ι : Type*} {N : ℕ} {n n' n'' : Type*} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- A matrix on the fields of the discrete torus `(ℤ/N)^ι` with fibres `n`, `n'` is
**magnetically covariant** for the phase `θ`, in the gauge `θ(x - y, y)` of the twisted
convolution, if `M (x + u, i) (y + u, j) = e^{iθ(x - y, u)} M (x, i) (y, j)` for every
translation `u`, the phase being the phase on the torus (`torusPhase`). -/
def IsMagneticCovariant (N : ℕ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ)
    (M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ) : Prop :=
  ∀ x y u i j, M (x + u, i) (y + u, j) = torusPhase N θ (x - y) u * M (x, i) (y, j)

/-- A magnetically covariant matrix is determined by its column at `0`:
`M (x, i) (y, j) = e^{iθ(x - y, y)} M (x - y, i) (0, j)`. -/
theorem IsMagneticCovariant.apply_eq {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ}
    (hM : IsMagneticCovariant N θ M) (x y : ι → ZMod N) (i : n) (j : n') :
    M (x, i) (y, j) = torusPhase N θ (x - y) y * M (x - y, i) (0, j) := by
  have h := hM (x - y) 0 y i j
  rwa [sub_add_cancel, zero_add, sub_zero] at h

/-- For the phase `0`, magnetic covariance is torus invariance (`Matrix.IsTorusInvariant`). -/
theorem isMagneticCovariant_zero_iff {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ} :
    IsMagneticCovariant N (0 : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) M ↔ M.IsTorusInvariant := by
  simp [IsMagneticCovariant, Matrix.IsTorusInvariant, torusPhase, phase]

/-- **Products of magnetically covariant matrices are covariant** under torus quantization, by the
additivity of the torus phase in its first argument:
`e^{iθ(x - z, u)} e^{iθ(z - y, u)} = e^{iθ(x - y, u)}`. -/
theorem IsTorusQuantized.isMagneticCovariant_mul [Fintype ι] [DecidableEq ι] [NeZero N]
    [Fintype n'] (hq : IsTorusQuantized N θ)
    {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ}
    {M' : Matrix ((ι → ZMod N) × n') ((ι → ZMod N) × n'') ℂ} (hM : IsMagneticCovariant N θ M)
    (hM' : IsMagneticCovariant N θ M') : IsMagneticCovariant N θ (M * M') := by
  intro x y u i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine (Fintype.sum_equiv (Equiv.addRight u) _ _ fun z ↦ ?_).symm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  change _ = M (x + u, i) (z + u, l) * M' (z + u, l) (y + u, j)
  rw [hM x z u i l, hM' z y u l j, ← sub_add_sub_cancel x z y, hq.torusPhase_add_left]
  ring

/-- **A block matrix with magnetically covariant blocks is covariant**: the matrix on the fibres
`n ⊕ m`, `n' ⊕ m'` with the blocks `A`, `B`, `C`, `D` (`Matrix.fromBlocks` reindexed by
`Equiv.prodSumDistrib`), the form of a saddle-point matrix on fields and multipliers. -/
theorem IsMagneticCovariant.fromBlocks {m m' : Type*}
    {A : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ}
    {B : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × m') ℂ}
    {C : Matrix ((ι → ZMod N) × m) ((ι → ZMod N) × n') ℂ}
    {D : Matrix ((ι → ZMod N) × m) ((ι → ZMod N) × m') ℂ} (hA : IsMagneticCovariant N θ A)
    (hB : IsMagneticCovariant N θ B) (hC : IsMagneticCovariant N θ C)
    (hD : IsMagneticCovariant N θ D) :
    IsMagneticCovariant N θ ((Matrix.fromBlocks A B C D).submatrix
      (Equiv.prodSumDistrib (ι → ZMod N) n m) (Equiv.prodSumDistrib (ι → ZMod N) n' m')) := by
  rintro x y u (i | i) (j | j)
  · exact hA x y u i j
  · exact hB x y u i j
  · exact hC x y u i j
  · exact hD x y u i j

end Covariant

/-! ### Closure of the covariant matrices under the linear operations and the adjoint -/

section Closure

open scoped ComplexConjugate

variable {ι : Type*} {N : ℕ} {n n' : Type*} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- Under torus quantization the torus phase of the opposite displacement is the conjugate:
`e^{iθ(-d, u)} = conj e^{iθ(d, u)}`. -/
theorem IsTorusQuantized.torusPhase_neg_left [NeZero N] (hq : IsTorusQuantized N θ)
    (d u : ι → ZMod N) : torusPhase N θ (-d) u = conj (torusPhase N θ d u) := by
  have h1 := hq.torusPhase_add_left d (-d) u
  rw [add_neg_cancel, torusPhase_zero_left] at h1
  have hn : ‖torusPhase N θ d u‖ = 1 := norm_phase θ _ _
  have hinv : torusPhase N θ (-d) u = (torusPhase N θ d u)⁻¹ :=
    eq_inv_of_mul_eq_one_right h1.symm
  rw [hinv, Complex.inv_def, Complex.normSq_eq_norm_sq, hn]
  simp

/-- **The conjugate transpose of a magnetically covariant matrix is covariant** under torus
quantization, for the same phase. -/
theorem IsTorusQuantized.isMagneticCovariant_conjTranspose [NeZero N]
    (hq : IsTorusQuantized N θ) {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ}
    (hM : IsMagneticCovariant N θ M) : IsMagneticCovariant N θ Mᴴ := by
  intro x y u i j
  simp only [Matrix.conjTranspose_apply]
  rw [hM y x u j i, star_mul', show y - x = -(x - y) by abel, hq.torusPhase_neg_left]
  simp [RCLike.star_def]

/-- **The transpose of a magnetically covariant matrix is covariant for the opposite phase**
`-θ` under torus quantization of `θ`. -/
theorem IsTorusQuantized.isMagneticCovariant_transpose [NeZero N] (hq : IsTorusQuantized N θ)
    {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ} (hM : IsMagneticCovariant N θ M) :
    IsMagneticCovariant N (-θ) Mᵀ := by
  intro x y u i j
  simp only [Matrix.transpose_apply]
  rw [hM y x u j i, show y - x = -(x - y) by abel, hq.torusPhase_neg_left]
  congr 1
  simp only [torusPhase, phase, AddMonoidHom.neg_apply, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring


/-- Sums of magnetically covariant matrices are covariant. -/
theorem IsMagneticCovariant.add {M M' : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ}
    (hM : IsMagneticCovariant N θ M) (hM' : IsMagneticCovariant N θ M') :
    IsMagneticCovariant N θ (M + M') := fun x y u i j ↦ by
  rw [Matrix.add_apply, Matrix.add_apply, hM x y u i j, hM' x y u i j, mul_add]


/-- Scalar multiples of magnetically covariant matrices are covariant. -/
theorem IsMagneticCovariant.smul (c : ℂ) {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ}
    (hM : IsMagneticCovariant N θ M) : IsMagneticCovariant N θ (c • M) := fun x y u i j ↦ by
  rw [Matrix.smul_apply, Matrix.smul_apply, hM x y u i j, smul_eq_mul, smul_eq_mul,
    mul_left_comm]

end Closure

/-! ### The flipped form and the sector law -/

section Sector

variable {ι : Type*} {N : ℕ} {n n' : Type*} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- The phase of minus the flipped form is the inverse of the phase at the swapped pair:
`e^{-iθ(w, v)} = (e^{iθ(w, v)})⁻¹`. -/
theorem phase_neg_flip {G : Type*} [AddCommGroup G] (θ : G →+ G →+ ℝ) (v w : G) :
    phase (-θ.flip) v w = (phase θ w v)⁻¹ := by
  simp only [phase, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply, Complex.ofReal_neg, neg_mul,
    Complex.exp_neg]


/-- **Quantization of the flipped form**: if the phase of `θ` is quantized on `(ℤ/N)^ι`, so is
the phase of `-θ.flip`, the form `(v, w) ↦ -θ(w, v)`. -/
theorem IsTorusQuantized.neg_flip (hq : IsTorusQuantized N θ) :
    IsTorusQuantized N (-θ.flip) := fun v w ↦ by
  rw [phase_neg_flip, phase_neg_flip, (hq v w).1, (hq v w).2, inv_one]
  exact ⟨rfl, rfl⟩


/-- **The sector law**: under torus quantization of `θ`, a matrix is magnetically covariant for
the form `-θ.flip` if and only if it intertwines the translations twisted by the diagonal phases
`e^{iθ(u, ·)}`: `e^{iθ(u, x)} M (x + u, i) (y + u, j) = e^{iθ(u, y)} M (x, i) (y, j)` for all
`x`, `y`, `u` (the torus phase is additive in its second argument). -/
theorem IsTorusQuantized.isMagneticCovariant_neg_flip_iff [NeZero N] (hq : IsTorusQuantized N θ)
    {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n') ℂ} :
    IsMagneticCovariant N (-θ.flip) M ↔ ∀ x y u i j,
      torusPhase N θ u x * M (x + u, i) (y + u, j) = torusPhase N θ u y * M (x, i) (y, j) := by
  have hne : ∀ a b : ι → ZMod N, torusPhase N θ a b ≠ 0 := fun a b ↦
    norm_ne_zero_iff.1 (by rw [torusPhase, norm_phase]; exact one_ne_zero)
  have key : ∀ x y u : ι → ZMod N,
      torusPhase N (-θ.flip) (x - y) u * torusPhase N θ u x = torusPhase N θ u y := by
    intro x y u
    have hflip : torusPhase N (-θ.flip) (x - y) u = (torusPhase N θ u (x - y))⁻¹ :=
      phase_neg_flip θ _ _
    have hadd := hq.torusPhase_add_right u (x - y) y
    rw [sub_add_cancel] at hadd
    rw [hflip, hadd]
    exact inv_mul_cancel_left₀ (hne u (x - y)) _
  constructor
  · intro hM x y u i j
    rw [hM x y u i j, ← key x y u]
    ring
  · intro h x y u i j
    refine mul_left_cancel₀ (hne u x) ((h x y u i j).trans ?_)
    rw [← key x y u]
    ring

/-- **The sector form of an integer phase is an integer phase**: for a real matrix `Θ` and reals
`c`, `q`, `s`, the form `c (-(q s θ_Θ).flip)`, `(v, w) ↦ -c q s θ_Θ(w, v)`, is `s θ_{Θ'}` for the
transposed scaled matrix `Θ' a b = -c q Θ b a` (`intPhase_apply`, `Finset.sum_comm`). With
`c = L^{2k}` and `q` a charge it is the form of the block chart of a charge sector
(`IsTorusQuantized.isMagneticCovariant_offset`), written as the phase `s • intPhase Θ'` that the
per-site expansion reads (`HasTwistedJet.exists_torus_det_expansion`). -/
theorem smul_neg_flip_smul_smul_intPhase [Fintype ι] (Θ : ι → ι → ℝ) (c q s : ℝ) :
    c • -(q • (s • intPhase Θ)).flip = s • intPhase (fun a b ↦ -(c * q) * Θ b a) := by
  refine AddMonoidHom.ext fun v ↦ AddMonoidHom.ext fun w ↦ ?_
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.neg_apply, AddMonoidHom.flip_apply,
    intPhase_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  ring

end Sector

/-! ### Covariant matrices and magnetic periodizations -/

section Periodize

variable {ι : Type*} {N : ℕ} {n : Type*} {θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ}

/-- **Magnetic periodizations are magnetically covariant** under torus quantization:
`T_N(k) (x + u, i) (y + u, j) = e^{iθ(x - y, u)} T_N(k) (x, i) (y, j)`, by the additivity of the
torus phase in its second argument. -/
theorem IsTorusQuantized.isMagneticCovariant_magneticPeriodize [Fintype ι] [NeZero N]
    (hq : IsTorusQuantized N θ) (k : (ι → ℤ) → Matrix n n ℂ) :
    IsMagneticCovariant N θ (magneticPeriodize N θ k) := by
  intro x y u i j
  rw [magneticPeriodize_apply, magneticPeriodize_apply, add_sub_add_right_eq_sub,
    hq.torusPhase_add_right]
  ring

/-- **A magnetically covariant matrix is the magnetic periodization of every kernel that folds
to its column at `0`.** No quantization is used: the periodization is
`e^{iθ(x - y, y)} k̄(x - y)` by definition, and a covariant matrix is given by the same formula
with its column at `0` in place of the fold (`IsMagneticCovariant.apply_eq`). -/
theorem IsMagneticCovariant.magneticPeriodize_eq [Fintype ι]
    {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n) ℂ} (hM : IsMagneticCovariant N θ M)
    {k : (ι → ℤ) → Matrix n n ℂ} (hk : ∀ u i j, torusFold N k u i j = M (u, i) (0, j)) :
    magneticPeriodize N θ k = M := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [magneticPeriodize_apply, hk, hM.apply_eq x y i j]

/-- **The fold of a kernel carried by a system of representatives**: for a section `s` of the
reduction `ℤ^ι → (ℤ/N)^ι` and a finitely supported function `r` on the torus, the push-forward
`Finsupp.mapDomain s r` (the kernel on `ℤ^ι` with the value `r u` at the representative `s u` and
`0` elsewhere) folds to `r`. -/
theorem torusFold_mapDomain [Fintype ι] {s : (ι → ZMod N) → ι → ℤ}
    (hs : ∀ u, toTorus N (s u) = u) (r : (ι → ZMod N) →₀ Matrix n n ℂ) (u : ι → ZMod N) :
    torusFold N ⇑(Finsupp.mapDomain s r) u = r u := by
  have hinj : Function.Injective s := fun a b h ↦ by rw [← hs a, h, hs b]
  unfold torusFold
  refine (tsum_eq_single (s u) fun v hv ↦ ?_).trans ?_
  · by_cases h : toTorus N v = u
    · rw [ite_eq_left h]
      by_cases hr : v ∈ Set.range s
      · obtain ⟨u', rfl⟩ := hr
        rw [hs u'] at h
        exact absurd (congrArg s h) hv
      · exact Finsupp.mapDomain_of_notMem_range _ _ hr
    · exact ite_eq_right h
  · rw [ite_eq_left (hs u), Finsupp.mapDomain_apply_of_injective hinj]

/-- **A magnetically covariant matrix is the magnetic periodization of its unwrapped column**:
for every section `s` of the reduction `ℤ^ι → (ℤ/N)^ι` (the lift `ZMod.torusLift` to `[0, N)^ι`,
the centred lift), `M = T_N(k)` for the finitely supported kernel `k` with the value
`M (u, ·) (0, ·)` at the representative `s u` and `0` elsewhere. -/
theorem IsMagneticCovariant.magneticPeriodize_mapDomain_eq [Fintype ι] [NeZero N]
    {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n) ℂ} (hM : IsMagneticCovariant N θ M)
    {s : (ι → ZMod N) → ι → ℤ} (hs : ∀ u, toTorus N (s u) = u) :
    magneticPeriodize N θ ⇑(Finsupp.mapDomain s
      (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ M (u, i) (0, j))) = M :=
  hM.magneticPeriodize_eq fun u i j ↦ congrFun (congrFun (torusFold_mapDomain hs _ u) i) j

/-- **The magnetically covariant matrices are the magnetic periodizations**: under torus
quantization, `M` is covariant iff `M = T_N(k)` for a finitely supported kernel `k`
(`IsMagneticCovariant.magneticPeriodize_mapDomain_eq` at the lift `ZMod.torusLift`,
`IsTorusQuantized.isMagneticCovariant_magneticPeriodize`). -/
theorem IsTorusQuantized.isMagneticCovariant_iff [Fintype ι] [NeZero N]
    (hq : IsTorusQuantized N θ) {M : Matrix ((ι → ZMod N) × n) ((ι → ZMod N) × n) ℂ} :
    IsMagneticCovariant N θ M ↔
      ∃ k : (ι → ℤ) →₀ Matrix n n ℂ, magneticPeriodize N θ ⇑k = M :=
  ⟨fun hM ↦ ⟨_, hM.magneticPeriodize_mapDomain_eq toTorus_torusLift⟩,
    fun ⟨k, hk⟩ ↦ hk ▸ hq.isMagneticCovariant_magneticPeriodize ⇑k⟩

end Periodize

end MagneticKernel

/-! ### Axiom guards -/

/-- info:
'MagneticKernel.IsMagneticCovariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant

/-- info:
'MagneticKernel.IsMagneticCovariant.apply_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.apply_eq

/-- info:
'MagneticKernel.isMagneticCovariant_zero_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.isMagneticCovariant_zero_iff

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_mul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_mul

/-- info:
'MagneticKernel.IsMagneticCovariant.fromBlocks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.fromBlocks

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_magneticPeriodize' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_magneticPeriodize

/-- info:
'MagneticKernel.IsMagneticCovariant.magneticPeriodize_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.magneticPeriodize_eq

/-- info:
'MagneticKernel.torusFold_mapDomain' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.torusFold_mapDomain

/-- info:
'MagneticKernel.IsMagneticCovariant.magneticPeriodize_mapDomain_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.magneticPeriodize_mapDomain_eq

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_iff

/-- info:
'MagneticKernel.IsTorusQuantized.torusPhase_neg_left' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.torusPhase_neg_left

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_conjTranspose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_conjTranspose

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_transpose' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_transpose

/-- info:
'MagneticKernel.IsMagneticCovariant.add' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.add

/-- info:
'MagneticKernel.IsMagneticCovariant.smul' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsMagneticCovariant.smul

/-- info:
'MagneticKernel.phase_neg_flip' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.phase_neg_flip

/-- info:
'MagneticKernel.IsTorusQuantized.neg_flip' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.neg_flip

/-- info:
'MagneticKernel.IsTorusQuantized.isMagneticCovariant_neg_flip_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.IsTorusQuantized.isMagneticCovariant_neg_flip_iff

/-- info:
'MagneticKernel.smul_neg_flip_smul_smul_intPhase' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms MagneticKernel.smul_neg_flip_smul_smul_intPhase
