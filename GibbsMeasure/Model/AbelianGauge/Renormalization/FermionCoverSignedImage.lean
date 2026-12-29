/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.PeriodizeSupport
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FermionCoverRows
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverRowWitnessCover
public import GibbsMeasure.Model.ChamberDirac.ConnectionGain
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparedDomains

/-!
# The signed image of the fermion top rows of the supported-rows lemma

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13124), proof l.13158–13161: "In
eq:rgcov-signed-image-kernel any surviving column image must belong to the same copy; separation
leaves only the original column, with sign one", for the fermion kernels `H_k`, `Γ_k` of
eq:local-coarse-families (l.7747–7752). The projected kernel eq:rgcov-signed-image-kernel
(l.12963–12966) of a top kernel `A` at a row lift `σ`, a column projection `πc` and a weight `w`
is `Matrix.periodize σ πc w A`, `(i, f) ↦ ∑_{πc e = f} w e A(σ i, e)`; the columns of `H_k` and
`Γ_k` are unit blocks with a spin, projected by a block map `bp`. No entry of either kernel is
shown non-zero here or in the files this one imports: every identity below may be `0 = 0`.

* `AbelianGauge.OddCover.add_two_mul_add_le_of_admissible`: the admissibility of `Ỹ` with
  `j ≤ 5 d` leaves the span of `Ỹ` with margin `2 j + 1`;
* `AbelianGauge.OddCover.eq_of_torusReduce_eq_of_mem_enlargedCopy`: the reduction of the cubes
  is injective on the copy of `Ỹ^{~j}` (eq:rgcov-lift-separation);
* `AbelianGauge.OddCover.div_eq_div_of_mod_div_eq`: the arithmetic of nested aligned blocks;
* `AbelianGauge.OddCover.injOn_blockMap_of_mem_enlargedCopy`,
  `AbelianGauge.OddCover.injOn_blockColumn_of_mem_enlargedCopy`: the block map is injective on
  the unit blocks with a site in a cube of the copy of `Ỹ^{~j}`;
* `AbelianGauge.OddCover.exists_mem_enlargedCopy_of_weakenedCovariance_apply_ne_zero`: the
  columns of the top row of `Γ_k`;
* `AbelianGauge.OddCover.periodize_weakenedMeanField_apply_eq_singleCopy_of_rowSupport`,
  `AbelianGauge.OddCover.periodize_weakenedMeanField_apply_eq_zero_of_rowSupport`: the signed
  image of a top row of `H_k`;
* `AbelianGauge.OddCover.periodize_weakenedCovariance_apply_eq_singleCopy_of_rowSupport`,
  `AbelianGauge.OddCover.periodize_weakenedCovariance_apply_eq_zero_of_rowSupport`: the signed
  image of a top row of `Γ_k`.
-/

@[expose] public section

open Finset Function LatticeGauge AffineSignedPerm

namespace AbelianGauge.OddCover

section Separation

variable {ι : Type*}

/-- The admissibility `sc (y_μ - y'_μ + 1) ≤ N₁ - 14 (2L+1) sc` at `N₁ = sc K₁` (QED3.tex 31a47c5
l.13060–13067) and `j ≤ 5 (2L+1)` (l.13116) give the span of `Ỹ` in cubes with margin `2 j + 1`. -/
theorem add_two_mul_add_le_of_admissible {L sc K₁ N₁ j : ℕ} (hsc : 0 < sc)
    (hN₁ : sc * K₁ = N₁) (hj : j ≤ 5 * (2 * L + 1)) {Yt : Finset (ι → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc) :
    ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * j + 1 : ℕ) : ℤ) ≤ K₁ := by
  intro y hy y' hy' μ
  have h1 := hadm y hy y' hy' μ
  have h2 : (sc : ℤ) * (y μ - y' μ + 1) ≤ sc * (K₁ - 14 * (2 * L + 1)) := by
    have he : (sc : ℤ) * (K₁ - 14 * (2 * L + 1)) =
        ((sc * K₁ : ℕ) : ℤ) - 14 * (2 * L + 1) * sc := by
      push_cast
      ring
    rw [he, hN₁]
    exact h1
  have h3 := le_of_mul_le_mul_left h2 (by exact_mod_cast hsc)
  have hj' : (j : ℤ) ≤ 5 * (2 * L + 1) := by exact_mod_cast hj
  have hL0 : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  push_cast
  linarith

/-- **The reduction of the cubes is injective on the copy of `Ỹ^{~j}`** (QED3.tex 31a47c5
eq:rgcov-lift-separation l.13081–13084, "Thus projection is injective"): if `Ỹ ⊆ ℤ^ι` spans with
margin `2 j + 1` in the smaller torus of cubes `(ℤ/K₁)^ι`, two cubes of the top torus `(ℤ/K)^ι`,
`K₁ ∣ K`, within sup distance `j` of the copy of `Ỹ` with one reduction are equal. -/
theorem eq_of_torusReduce_eq_of_mem_enlargedCopy {K₁ K j : ℕ} (hK : K₁ ∣ K)
    {Yt : Finset (ι → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * j + 1 : ℕ) : ℤ) ≤ K₁)
    {c c' : ι → ZMod K}
    (hc : ∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c)
    (hc' : ∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c')
    (h : LatticeGauge.Abelian.torusReduce ι hK c = LatticeGauge.Abelian.torusReduce ι hK c') :
    c = c' := by
  obtain ⟨y, ⟨y₀, hy₀, hyy₀⟩, rfl⟩ := hc
  obtain ⟨y', ⟨y₀', hy₀', hyy₀'⟩, rfl⟩ := hc'
  rw [torusReduce_latticeProj, torusReduce_latticeProj] at h
  refine congrArg (latticeProj K) (funext fun μ ↦ ?_)
  have h1 : ((y μ : ℤ) : ZMod K₁) = ((y' μ : ℤ) : ZMod K₁) := congrFun h μ
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have ha := hadm y₀ hy₀ y₀' hy₀' μ
  have hb := hadm y₀' hy₀' y₀ hy₀ μ
  obtain ⟨h2, h3⟩ := abs_le.1 (hyy₀ μ)
  obtain ⟨h4, h5⟩ := abs_le.1 (hyy₀' μ)
  push_cast at ha hb
  have hlt : |y' μ - y μ| < K₁ := by
    rw [abs_lt]
    constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ hlt
  linarith

/-- **Nested aligned blocks**: for `ℓ ∣ s` and `s ∣ N₁`, two numbers in one interval of length
`s` whose residues modulo `N₁` lie in one interval of length `ℓ` lie in one interval of length
`ℓ`. -/
theorem div_eq_div_of_mod_div_eq {a a' ℓ sc N₁ : ℕ} (hℓ : ℓ ∣ sc) (hsc : sc ∣ N₁)
    (h1 : a / sc = a' / sc) (h2 : a % N₁ / ℓ = a' % N₁ / ℓ) : a / ℓ = a' / ℓ := by
  obtain ⟨m, rfl⟩ := hℓ
  have e1 : a % (ℓ * m) / ℓ = a / ℓ % m := Nat.mod_mul_right_div_self a ℓ m
  have e1' : a' % (ℓ * m) / ℓ = a' / ℓ % m := Nat.mod_mul_right_div_self a' ℓ m
  have e2 : a % N₁ % (ℓ * m) = a % (ℓ * m) := Nat.mod_mod_of_dvd a hsc
  have e2' : a' % N₁ % (ℓ * m) = a' % (ℓ * m) := Nat.mod_mod_of_dvd a' hsc
  have e3 : a % N₁ % (ℓ * m) / ℓ = a % N₁ / ℓ % m := Nat.mod_mul_right_div_self _ ℓ m
  have e3' : a' % N₁ % (ℓ * m) / ℓ = a' % N₁ / ℓ % m := Nat.mod_mul_right_div_self _ ℓ m
  have hq : a / ℓ % m = a' / ℓ % m := by
    rw [← e1, ← e1', ← e2, ← e2', e3, e3', h2]
  have hd : a / ℓ / m = a' / ℓ / m := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, h1]
  calc a / ℓ = m * (a / ℓ / m) + a / ℓ % m := (Nat.div_add_mod _ _).symm
    _ = m * (a' / ℓ / m) + a' / ℓ % m := by rw [hd, hq]
    _ = a' / ℓ := Nat.div_add_mod _ _

end Separation

section Blocks

variable {n : ℕ} {N K sc : ℕ} [NeZero N] {B₁ : Type*} {ℓ₁ : ℕ}
  {β₁ : (Fin (n + 1) → ZMod N) → B₁}

/-- **The block map is injective on the unit blocks of the copy of `Ỹ^{~j}`** (QED3.tex 31a47c5
l.13160–13161, "separation leaves only the original column"; eq:rgcov-lift-separation
l.13081–13084): let the top torus `(ℤ/N)^{n+1}`, `N = sc K`, and the smaller torus `(ℤ/N₁)^{n+1}`,
`N₁ = sc K₁`, `K₁ ∣ K`, carry aligned unit blocks `β₁`, `β₁'` of side `ℓ₁ ∣ sc`, and let
`bp` be the block map, `β₁' ∘ p = bp ∘ β₁`. If `Ỹ` spans with margin `2 j + 1` in the cubes of the
smaller torus, `bp` is injective on the unit blocks with a site in a cube of the copy of
`Ỹ^{~j}`. -/
theorem injOn_blockMap_of_mem_enlargedCopy {K₁ N₁ : ℕ} [NeZero N₁] (hn : sc * K = N)
    (hN₁ : sc * K₁ = N₁) (hK : K₁ ∣ K) (hdvd : N₁ ∣ N) (hℓ : ℓ₁ ∣ sc)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) {B₁' : Type*} {β₁' : (Fin (n + 1) → ZMod N₁) → B₁'}
    (hβ₁' : IsTorusBlocks ℓ₁ β₁') {bp : B₁ → B₁'}
    (hbp : ∀ x, β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd x) = bp (β₁ x))
    {Yt : Finset (Fin (n + 1) → ℤ)} {j : ℕ}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * j + 1 : ℕ) : ℤ) ≤ K₁) :
    Set.InjOn bp {b | ∃ d, β₁ d = b ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K d} := by
  rintro _ ⟨d, rfl, hd⟩ _ ⟨d', rfl, hd'⟩ h
  have h' : β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd d) =
      β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd d') := by
    rw [hbp, hbp]
    exact h
  have hc := cubeIndex_eq_of_block_eq (K := K₁) hℓ hβ₁' h'
  rw [cubeIndex_torusReduce hdvd hK hN₁, cubeIndex_torusReduce hdvd hK hN₁] at hc
  have hcube := eq_of_torusReduce_eq_of_mem_enlargedCopy hK hadm hd hd' hc
  refine (hβ₁.2 d d').2 fun ν ↦ div_eq_div_of_mod_div_eq hℓ ⟨K₁, hN₁.symm⟩
    ((LatticeGauge.LargeField.cubeIndex_eq_iff hn.symm).1 hcube ν) ?_
  have e1 := LatticeGauge.Abelian.val_torusReduce hdvd d ν
  have e2 := LatticeGauge.Abelian.val_torusReduce hdvd d' ν
  rw [← e1, ← e2]
  exact (hβ₁'.2 _ _).1 h' ν

/-- **The column projection is injective on the columns of the copy of `Ỹ^{~j}`**: the form of
`injOn_blockMap_of_mem_enlargedCopy` on unit blocks with a spin, `(e, σ) ↦ (bp e, σ)`. -/
theorem injOn_blockColumn_of_mem_enlargedCopy {s : Type*} {K₁ N₁ : ℕ} [NeZero N₁]
    (hn : sc * K = N) (hN₁ : sc * K₁ = N₁) (hK : K₁ ∣ K) (hdvd : N₁ ∣ N) (hℓ : ℓ₁ ∣ sc)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) {B₁' : Type*} {β₁' : (Fin (n + 1) → ZMod N₁) → B₁'}
    (hβ₁' : IsTorusBlocks ℓ₁ β₁') {bp : B₁ → B₁'}
    (hbp : ∀ x, β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd x) = bp (β₁ x))
    {Yt : Finset (Fin (n + 1) → ℤ)} {j : ℕ}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((2 * j + 1 : ℕ) : ℤ) ≤ K₁) :
    Set.InjOn (fun e : B₁ × s ↦ (bp e.1, e.2)) {e | ∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K d} := by
  intro e he e' he' h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  exact Prod.ext (injOn_blockMap_of_mem_enlargedCopy hn hN₁ hK hdvd hℓ hβ₁ hβ₁' hbp hadm he he'
    h1) h2

end Blocks

section Rows

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **The signed image of a top row of `H_k`: only the original column, with its weight**
(QED3.tex 31a47c5 prop:rgcov-supported-rows l.13114–13121, proof l.13158–13161; the projected
kernel eq:rgcov-signed-image-kernel l.12963–12966 as `Matrix.periodize`). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no entry of either side is shown non-zero at any datum (a zero row of
`H(t₁)` makes the identity `0 = 0`). The sentence "In eq:rgcov-signed-image-kernel any surviving
column image must belong to the same copy; separation leaves only the original column, with sign
one" (l.13158–13161) for the rows of `H_k`: its first two clauses, at ONE connection (the data
`z`, `ψ` of the top torus on both sides) and at a general column weight `wt`; its third clause as
the factor `wt e`, which is one at `wt = 1` (the carrier's gauge, in which the block fields of the
cover are plain pullbacks along `bp`). NOT STATED: the connection radius `Ỹ^{~(j+d)}` and the
agreement at two admissible connections (l.13119–13121); the polymer rows. HYPOTHESES OF THE
CARRIER, NOT OF THE PRINT: `hA`, `hR` as in `weakenedMeanField_apply_eq_singleCopy_of_rowSupport`;
aligned unit blocks `β₁`, `β₁'` of side `ℓ₁ ∣ sc` on the two tori with a block map `bp`,
`β₁' ∘ p = bp ∘ β₁` (the print's unit blocks and their projection); `N₁ ∣ N`, implied by the other
sizes, is the type of the reduction `p`. THE PRINT'S HYPOTHESES: those of
`weakenedMeanField_apply_eq_singleCopy_of_rowSupport` at the row `σ i` (`σ` lifts the rows of the
smaller torus, l.12963–12966; the row `σ i` has support in the copy of `Ỹ^{~j}`, `j ≤ 5d`); the
column `e` has a site of its unit block in a cube of the copy of `Ỹ^{~j}` (every non-zero column of
the row is one: `exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero`). CONCLUSION:
the entry of the signed image of `H(p^* t)` at `(i, (bp e.1, e.2))` is `wt e H(t₁)(σ i, e)`. -/
theorem periodize_weakenedMeanField_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} [NeZero N₁]
    (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁) (hdvd : N₁ ∣ N) (hℓ : ℓ₁ ∣ sc)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) {B₁' : Type*} [DecidableEq B₁']
    {β₁' : (Fin (n + 1) → ZMod N₁) → B₁'} (hβ₁' : IsTorusBlocks ℓ₁ β₁') {bp : B₁ → B₁'}
    (hbp : ∀ x, β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd x) = bp (β₁ x))
    {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c', t₁ c' ≠ 0 → c' ∈ Yt.image (latticeProj K))
    (hcom : ∀ c' ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c') = t₁ c')
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ : Type*}
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1) (wt : B₁ × s → ℂ) {e : B₁ × s}
    (he : ∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i (bp e.1, e.2) =
      wt e * weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t₁ (σ i) e := by
  have hrow' := fun e' ↦ weakenedMeanField_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁ M Γ
    π ψL a b z ψ hn hsc hA hR hK hN₁ hadm hzero₀ hzero hcom hj hrow e'
  refine Matrix.periodize_apply_eq_of_injOn σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt hrow'
    (S := {e' | ∃ d, β₁ d = e'.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d}) (fun e' h ↦ ?_)
    (injOn_blockColumn_of_mem_enlargedCopy hn hN₁ hK hdvd hℓ hβ₁ hβ₁' hbp
      (add_two_mul_add_le_of_admissible hsc hN₁ hj hadm)) he
  rw [← hrow' e'] at h
  obtain ⟨d, hd, hdY⟩ := exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero γ w ρ p
    L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc hA hR hK hN₁ hadm hzero₀ hj hrow h
  refine ⟨d.1.1, ?_, hdY⟩
  by_contra hne
  exact hd (by rw [blockLiftUnits_apply, ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hne h'.1)])

/-- **The signed image of a top row of `H_k` vanishes at the other columns** (QED3.tex 31a47c5
l.13158–13160, "any surviving column image must belong to the same copy"). WHAT OF THE PRINT IT
IS (first): NOT WITNESSED (no entry is shown non-zero); the first clause of that sentence for the
rows of `H_k` at one connection and a general weight. Under the hypotheses of
`exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero` at the row `σ i`, the entry of
the signed image of `H(p^* t)` at a column `f` of the smaller torus that is not the image
`(bp e.1, e.2)` of a column `e` with a site of its unit block in a cube of the copy of `Ỹ^{~j}` is
zero. No block hypothesis enters. -/
theorem periodize_weakenedMeanField_apply_eq_zero_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ : Type*}
    (σ : ι₁ → ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s) {i : ι₁}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K (σ i).1.1) {B₁' : Type*} [DecidableEq B₁']
    (bp : B₁ → B₁') (wt : B₁ × s → ℂ) {f : B₁' × s}
    (hf : ∀ e : B₁ × s, (∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K d) →
        (bp e.1, e.2) ≠ f) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i f = 0 := by
  rw [Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  by_cases h : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
      (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c')) (σ i) e' = 0
  · rw [h, mul_zero]
  exfalso
  obtain ⟨d, hd, hdY⟩ := exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero γ w ρ p
    L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc hA hR hK hN₁ hadm hzero₀ hj hrow h
  refine hf e' ⟨d.1.1, ?_, hdY⟩ (Finset.mem_filter.1 he').2
  by_contra hne
  exact hd (by rw [blockLiftUnits_apply, ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hne h'.1)])

/-- **prop:rgcov-supported-rows for `Γ_k`: the columns of the top row at the pulled-back
parameters** (QED3.tex 31a47c5 l.13117–13118, l.13127–13145). WHAT OF THE PRINT IT IS (first):
the column range of the row of `Γ(p^* t)` on the top torus, in a SMALLER set than the print's
`Ỹ^{~(j+2L)}`: under the hypotheses of `weakenedCovariance_apply_eq_singleCopy_of_rowSupport` for
`p^* t` alone, a non-zero entry `(y₀, y')` has a site `v` in the coarse block of `y'` whose cube is
in the copy of `Ỹ^{~j}` (either `y'` is in the coarse block of `y₀`, by the block-local term `𝓑`,
or it is reached from a chamber site under a cutoff whose `□_k^{~1}` lies in that copy). NOT
WITNESSED: no datum with a non-zero entry is compiled. -/
theorem exists_mem_enlargedCopy_of_weakenedCovariance_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v') {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {y₀ : B₁ × s}
    (hrow : ∃ v : Fin (n + 1) → ZMod N, π (β₁ v) = π y₀.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v) {y' : B₁ × s}
    (h : weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ
        (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c')) y₀ y' ≠ 0) :
    ∃ v : Fin (n + 1) → ZMod N, π (β₁ v) = π y'.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y'' ∈ Yt, ∀ μ, |y μ - y'' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₁, ⟨y₁, hy₁, fun μ ↦ by simp⟩, rfl⟩
  obtain ⟨v, hv, y, hy, hyv⟩ := hrow
  rcases exists_cubeNeighbours_subset_of_weakenedCovariance_apply_ne_zero γ w ρ p L ℓ₁ β₁ M Γ π
      ψL a b c z ψ hn hsc hA hR
      (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
        latticeProj K y = c')
      (fun c' hc' c'' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
        (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀
          (t₁ := fun _ : Fin (n + 1) → ZMod K ↦ (0 : ℂ)) (fun _ h ↦ (h rfl).elim)
          (Finset.mem_filter.1 hc').2 hadj (Or.inl hact))⟩)
      (fun x hx k hk ↦ by
        rw [Matrix.mul_apply] at hx
        obtain ⟨e', -, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
        have h1 : π y₀.1 = π e'.1 := by
          by_contra h
          exact left_ne_zero_of_mul he' (coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 h)
        have h2 : β₁ x.1.1 = e'.1 := by
          by_contra h
          refine right_ne_zero_of_mul he' ?_
          rw [blockAverageUnits_apply]
          exact ite_eq_right_iff.2 fun h' ↦ absurd h'.1 h
        have hx' : cubeIndex sc K x.1.1 = cubeIndex sc K v :=
          hblk _ _ ((congrArg π h2).trans (h1.symm.trans hv.symm))
        exact ⟨cubeIndex sc K x.1.1, Finset.mem_inter.2
          ⟨cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk,
            Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hyv.trans hx'.symm⟩⟩⟩) h with
    h𝓑 | ⟨x', y'', hx', h𝓑, k, hkY, hk⟩
  · have h1 : π y₀.1 = π y'.1 := by
      by_contra hne
      exact h𝓑 (coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 hne)
    exact ⟨v, hv.trans h1, y, hy, hyv⟩
  · have h1 : π y''.1 = π y'.1 := by
      by_contra hne
      exact h𝓑 (coarsePenaltyInverse_apply_eq_zero Γ π ψL b c 0 hne)
    have h2 : β₁ x'.1.1 = y''.1 := by
      by_contra hne
      refine hx' ?_
      rw [Matrix.smul_apply, blockLiftUnits_apply,
        ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hne h'.1), smul_zero]
    exact ⟨x'.1.1, (congrArg π h2).trans h1, (Finset.mem_filter.1
      (hkY (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk))).2⟩

/-- **The signed image of a top row of `Γ_k`: only the original column, with its weight**
(QED3.tex 31a47c5 prop:rgcov-supported-rows l.13114–13121, proof l.13158–13161; the projected
kernel eq:rgcov-signed-image-kernel l.12963–12966 as `Matrix.periodize`). WHAT OF THE PRINT IT IS
(first): NOT WITNESSED, no entry of either side is shown non-zero at any datum. The first two
clauses of the sentence of l.13158–13161 for the rows of `Γ_k`, at ONE connection and a general
column weight `wt`; its third clause ("with sign one") as the factor `wt e`, one at `wt = 1`. NOT
STATED: the connection radius and the agreement at two admissible connections (l.13119–13121).
HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: `hA`, `hR`, `hblk` as in
`weakenedCovariance_apply_eq_singleCopy_of_rowSupport`; every unit block has a site (`hs`); the
blocks and the block map of `periodize_weakenedMeanField_apply_eq_singleCopy_of_rowSupport`.
THE PRINT'S HYPOTHESES: those of `weakenedCovariance_apply_eq_singleCopy_of_rowSupport` at the row
`σ i` (`σ` lifts the unit blocks of the smaller torus); the column `e` has a site of its unit block
in a cube of the copy of `Ỹ^{~j}` (every non-zero column of the row is one, by
`exists_mem_enlargedCopy_of_weakenedCovariance_apply_ne_zero` and `hblk`). CONCLUSION: the entry
of the signed image of `Γ(p^* t)` at `(i, (bp e.1, e.2))` is `wt e Γ(t₁)(σ i, e)`. -/
theorem periodize_weakenedCovariance_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v') (hs : Surjective β₁) {K₁ N₁ : ℕ} [NeZero N₁]
    (hK : K₁ ∣ K) (hN₁ : sc * K₁ = N₁) (hdvd : N₁ ∣ N) (hℓ : ℓ₁ ∣ sc)
    (hβ₁ : IsTorusBlocks ℓ₁ β₁) {B₁' : Type*} [DecidableEq B₁']
    {β₁' : (Fin (n + 1) → ZMod N₁) → B₁'} (hβ₁' : IsTorusBlocks ℓ₁ β₁') {bp : B₁ → B₁'}
    (hbp : ∀ x, β₁' (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hdvd x) = bp (β₁ x))
    {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c', t₁ c' ≠ 0 → c' ∈ Yt.image (latticeProj K))
    (hcom : ∀ c' ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c') = t₁ c')
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ : Type*} (σ : ι₁ → B₁ × s) {i : ι₁}
    (hrow : ∃ v : Fin (n + 1) → ZMod N, π (β₁ v) = π (σ i).1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v)
    (wt : B₁ × s → ℂ) {e : B₁ × s}
    (he : ∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i (bp e.1, e.2) =
      wt e * weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t₁ (σ i)
        e := by
  have hrow' := fun e' ↦ weakenedCovariance_apply_eq_singleCopy_of_rowSupport γ w ρ p L ℓ₁ β₁ M
    Γ π ψL a b c z ψ hn hsc hA hR hblk hK hN₁ hadm hzero₀ hzero hcom hj hrow e'
  refine Matrix.periodize_apply_eq_of_injOn σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt hrow'
    (S := {e' | ∃ d, β₁ d = e'.1 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K d}) (fun e' h ↦ ?_)
    (injOn_blockColumn_of_mem_enlargedCopy hn hN₁ hK hdvd hℓ hβ₁ hβ₁' hbp
      (add_two_mul_add_le_of_admissible hsc hN₁ hj hadm)) he
  rw [← hrow' e'] at h
  obtain ⟨v, hv, hvY⟩ := exists_mem_enlargedCopy_of_weakenedCovariance_apply_ne_zero γ w ρ p L ℓ₁
    β₁ M Γ π ψL a b c z ψ hn hsc hA hR hblk hK hN₁ hadm hzero₀ hj hrow h
  obtain ⟨d, hd⟩ := hs e'.1
  refine ⟨d, hd, ?_⟩
  rw [hblk d v (by rw [hd, hv])]
  exact hvY

/-- **The signed image of a top row of `Γ_k` vanishes at the other columns** (QED3.tex 31a47c5
l.13158–13160). WHAT OF THE PRINT IT IS (first): NOT WITNESSED; the first clause of that sentence
for the rows of `Γ_k` at one connection and a general weight. Under the hypotheses of
`exists_mem_enlargedCopy_of_weakenedCovariance_apply_ne_zero` at the row `σ i` and `hs`, the entry
of the signed image of `Γ(p^* t)` at a column `f` of the smaller torus that is not the image
`(bp e.1, e.2)` of a column `e` with a site of its unit block in a cube of the copy of `Ỹ^{~j}` is
zero. -/
theorem periodize_weakenedCovariance_apply_eq_zero_of_rowSupport (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v') (hs : Surjective β₁) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {ι₁ : Type*} (σ : ι₁ → B₁ × s) {i : ι₁}
    (hrow : ∃ v : Fin (n + 1) → ZMod N, π (β₁ v) = π (σ i).1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v)
    {B₁' : Type*} [DecidableEq B₁'] (bp : B₁ → B₁') (wt : B₁ × s → ℂ) {f : B₁' × s}
    (hf : ∀ e : B₁ × s, (∃ d, β₁ d = e.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K d) →
        (bp e.1, e.2) ≠ f) :
    Matrix.periodize σ (fun e' : B₁ × s ↦ (bp e'.1, e'.2)) wt
        (weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ
          (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c'))) i f = 0 := by
  rw [Matrix.periodize_apply]
  refine Finset.sum_eq_zero fun e' he' ↦ ?_
  by_cases h : weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ
      (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c')) (σ i) e' = 0
  · rw [h, mul_zero]
  exfalso
  obtain ⟨v, hv, hvY⟩ := exists_mem_enlargedCopy_of_weakenedCovariance_apply_ne_zero γ w ρ p L ℓ₁
    β₁ M Γ π ψL a b c z ψ hn hsc hA hR hblk hK hN₁ hadm hzero₀ hj hrow h
  obtain ⟨d, hd⟩ := hs e'.1
  refine hf e' ⟨d, hd, ?_⟩ (Finset.mem_filter.1 he').2
  rw [hblk d v (by rw [hd, hv])]
  exact hvY

end Rows

end AbelianGauge.OddCover
