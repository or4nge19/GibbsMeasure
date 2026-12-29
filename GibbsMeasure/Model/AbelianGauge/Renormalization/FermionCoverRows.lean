/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedLocality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.DiracPrimitiveContour
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSupported

/-!
# The fermion rows of the supported-rows lemma: the top rows on the cover

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13124), for the fermion kernels `H_k`, `Γ_k`
of eq:local-coarse-families (l.7747–7755). The print's proof (l.13127–13161) first restricts a row
to the component of its partition cubes on ONE torus (l.13127–13145), puts that component in one
period copy by the separation eq:rgcov-lift-separation (l.13081–13084, l.13146–13155), and then:
"The global pullback parameters and the single-copy parameters agree in this component, as do the
connections on which these rows depend, so their top rows coincide" (l.13155–13158). That step is
an identity on the top torus alone; no cover identity of the weakened walk expansion enters (the
projected kernel is defined as the signed image of the top kernel at the pulled-back parameters,
eq:rgcov-signed-image-kernel l.12963–12966).

The parameters of `H_k`, `Γ_k` are indexed by the partition cubes (`X'_k = □_k^{~1}`), so "parameter
cubes in `Ỹ`" are the cubes of `Ỹ`: `t` on the cubes of the smaller torus vanishes off the reduction
of `Ỹ`, `t₁` on the cubes of the top torus vanishes off the copy of `Ỹ`, with common values on the
copy (l.13114–13116); `p^* t = t ∘ torusReduce`.

* `AbelianGauge.OddCover.latticeProj_mem_image_of_torusReduce_mem`: the separation at cube level;
* `AbelianGauge.OddCover.mem_image_latticeProj_of_cubeWallGraph_adj`: an active cube
  wall-adjacent to the copy of `Ỹ^{~j}` lies in the copy of `Ỹ`;
* `AbelianGauge.OddCover.torusReduce_eq_of_mem_enlargedCopy`: `p^* t = t₁` on the copy of `Ỹ^{~j}`;
* `AbelianGauge.OddCover.weakenedMeanField_apply_eq_singleCopy_of_rowSupport`: the top rows of
  `H_k`;
* `AbelianGauge.OddCover.exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero`: their
  columns;
* `AbelianGauge.OddCover.weakenedCovariance_apply_eq_singleCopy_of_rowSupport`: the top rows of
  `Γ_k`.
-/

@[expose] public section

open Finset Function LatticeGauge AffineSignedPerm

namespace AbelianGauge.OddCover

section Separation

variable {ι : Type*} [Fintype ι]

/-- **The period copies are separated, at cube level** (QED3.tex 31a47c5 eq:rgcov-lift-separation
l.13081–13084, l.13150–13153): let the cubes `Ỹ ⊆ ℤ^ι` span less than the side `K₁` of the smaller
torus of cubes with margin `r`, `y_μ - y'_μ + 1 + r ≤ K₁`. A cube `p z` of the top torus `(ℤ/K)^ι`,
`K₁ ∣ K`, with `z` within `r` of a point of `Ỹ` in every direction, whose reduction lies in the
reduction of `Ỹ`, lies in the copy of `Ỹ`. -/
theorem latticeProj_mem_image_of_torusReduce_mem {K₁ K r : ℕ} (hK : K₁ ∣ K)
    {Yt : Finset (ι → ℤ)} (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + r ≤ K₁)
    {y'' u : ι → ℤ} (hy'' : y'' ∈ Yt) (hu : ∀ μ, |u μ - y'' μ| ≤ r)
    (hred : LatticeGauge.Abelian.torusReduce ι hK (latticeProj K u) ∈
      Yt.image (latticeProj K₁)) :
    latticeProj K u ∈ Yt.image (latticeProj K) := by
  rw [torusReduce_latticeProj] at hred
  obtain ⟨y₀, hy₀, h⟩ := Finset.mem_image.1 hred
  refine Finset.mem_image.2 ⟨y₀, hy₀, congrArg (latticeProj K) (funext fun μ ↦ ?_)⟩
  have h1 : ((y₀ μ : ℤ) : ZMod K₁) = ((u μ : ℤ) : ZMod K₁) := congrFun h μ
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  have ha := hadm y'' hy'' y₀ hy₀ μ
  have hb := hadm y₀ hy₀ y'' hy'' μ
  obtain ⟨hu1, hu2⟩ := abs_le.1 (hu μ)
  have hlt : |u μ - y₀ μ| < K₁ := by
    rw [abs_lt]
    constructor <;> linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ hlt
  linarith

omit [Fintype ι] in
/-- The admissibility `sc (y_μ - y'_μ + 1) ≤ N₁ - 14 (2L+1) sc` at `N₁ = sc K₁` and `j ≤ 5 (2L+1)`
give the span of `Ỹ` in cubes with margin `j + 1`. -/
theorem add_add_le_of_admissible {L sc K₁ N₁ j : ℕ} (hsc : 0 < sc) (hN₁ : sc * K₁ = N₁)
    (hj : j ≤ 5 * (2 * L + 1)) {Yt : Finset (ι → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc) :
    ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((j + 1 : ℕ) : ℤ) ≤ K₁ := by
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

/-- **The pulled-back parameters are the single-copy parameters on the copy of `Ỹ^{~j}`**
(QED3.tex 31a47c5 l.13155–13156, "the global pullback parameters and the single-copy parameters
agree in this component"): under the vanishing of `t`, `t₁` off the reduction and the copy of `Ỹ`
(l.13115–13116) and the common values on the copy (l.13114–13115), with `Ỹ` spanning with margin
`j + 1`, `t (p c) = t₁ c` at every cube `c` of the copy of `Ỹ^{~j}`. -/
theorem torusReduce_eq_of_mem_enlargedCopy {R : Type*} [Zero R] {K₁ K j : ℕ} (hK : K₁ ∣ K)
    {Yt : Finset (ι → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((j + 1 : ℕ) : ℤ) ≤ K₁)
    {t : (ι → ZMod K₁) → R} {t₁ : (ι → ZMod K) → R}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K), t (LatticeGauge.Abelian.torusReduce ι hK c) = t₁ c)
    {c : ι → ZMod K}
    (hc : ∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c) :
    t (LatticeGauge.Abelian.torusReduce ι hK c) = t₁ c := by
  by_cases hc' : c ∈ Yt.image (latticeProj K)
  · exact hcom c hc'
  obtain ⟨y, ⟨y', hy', hyy'⟩, rfl⟩ := hc
  have h1 : t₁ (latticeProj K y) = 0 := by
    by_contra h
    exact hc' (hzero _ h)
  have h2 : t (LatticeGauge.Abelian.torusReduce ι hK (latticeProj K y)) = 0 := by
    by_contra h
    refine hc' (latticeProj_mem_image_of_torusReduce_mem hK (r := j + 1) hadm hy' (fun μ ↦ ?_)
      (hzero₀ _ h))
    have h3 := hyy' μ
    push_cast
    linarith
  rw [h1, h2]

variable [DecidableEq ι] {R : Type*} [Zero R]

/-- **An active cube next to the copy of `Ỹ^{~j}` lies in the copy of `Ỹ`** (QED3.tex 31a47c5
l.13150–13153, "an extra adjacent cube would have a lift in this enlargement and hence could not
belong to another period copy"): let `t` vanish off the reduction of `Ỹ` on the smaller torus of
cubes `(ℤ/K₁)^ι` and `t₁` off the copy of `Ỹ` on the top torus `(ℤ/K)^ι` (l.13115–13116), and let
`Ỹ` span with margin `j + 1`. A cube `c'` wall-adjacent to a cube of the copy of `Ỹ^{~j}` (the cubes
within sup distance `j` of `Ỹ`) and active at `p^* t` or at `t₁` lies in the copy of `Ỹ`. -/
theorem mem_image_latticeProj_of_cubeWallGraph_adj {K₁ K j : ℕ} (hK : K₁ ∣ K)
    {Yt : Finset (ι → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, y μ - y' μ + 1 + ((j + 1 : ℕ) : ℤ) ≤ K₁)
    {t : (ι → ZMod K₁) → R} {t₁ : (ι → ZMod K) → R}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K)) {c c' : ι → ZMod K}
    (hc : ∃ y : ι → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c)
    (hadj : (SimpleGraph.cubeWallGraph ι (ZMod K)).Adj c c')
    (hact : t (LatticeGauge.Abelian.torusReduce ι hK c') ≠ 0 ∨ t₁ c' ≠ 0) :
    c' ∈ Yt.image (latticeProj K) := by
  rcases hact with hact | hact
  · obtain ⟨y, ⟨y', hy', hyy'⟩, rfl⟩ := hc
    obtain ⟨u, hu, rfl⟩ : ∃ u : ι → ℤ, (∀ μ, |u μ - y μ| ≤ 1) ∧ latticeProj K u = c' := by
      obtain ⟨i, hi | hi⟩ := (SimpleGraph.cubeWallGraph_adj_iff.1 hadj).2
      · refine ⟨y + Pi.single i 1, fun μ ↦ ?_, ?_⟩
        · rcases eq_or_ne μ i with rfl | hμ
          · simp
          · simp [hμ]
        · rw [latticeProj_add, latticeProj_single, hi]
      · refine ⟨y - Pi.single i 1, fun μ ↦ ?_, ?_⟩
        · rcases eq_or_ne μ i with rfl | hμ
          · simp
          · simp [hμ]
        · refine add_right_cancel (b := Pi.single i 1) ?_
          rw [← hi, ← latticeProj_single K i, ← latticeProj_add, sub_add_cancel]
    refine latticeProj_mem_image_of_torusReduce_mem hK (r := j + 1) hadm hy' (fun μ ↦ ?_)
      (hzero₀ _ hact)
    have h1 := abs_sub_le (u μ) (y μ) (y' μ)
    have h2 := hu μ
    have h3 := hyy' μ
    push_cast
    linarith
  · exact hzero c' hact

end Separation

section Rows

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ) {N K : ℕ} [NeZero N]
  [NeZero K] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)) {B₁ Bc : Type*}
  [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc] (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁]
  (β₁ : (Fin (n + 1) → ZMod N) → B₁) (M : ℝ) {sc : ℕ} (Γ : Matrix s s ℂ) (π : B₁ → Bc)
  (ψL : B₁ → ℂˣ) (a b c : ℝ) (z : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
  (ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ)

/-- **prop:rgcov-supported-rows for `H_k`: the top rows at the pulled-back parameters are the
single-copy rows** (QED3.tex 31a47c5 l.13114–13121, proof l.13127–13158). WHAT OF THE PRINT IT IS
(first): the step "their top rows coincide" (l.13155–13158) for the rows of the weakened mean field
`H_k(t) = a b S_∞(t) 𝒬♯` (`weakenedMeanField`, eq:local-coarse-families l.7748) on the top torus, at
one connection. NOT STATED here: the signed image to the smaller torus ("separation leaves only the
original column, with sign one", l.13158–13161); the connection radius `Ỹ^{~(j+d)}` (the connection
form is `weakenedMeanField_apply_congr_of_cubeSites`); `Γ_k` and the polymer rows. HYPOTHESES OF THE
CARRIER, NOT OF THE PRINT: the sup range `R`, `2 R ≤ sc`, of the penalized operator (`hA`, `hR`, the
carrier's form of the locality of `F_∞`). THE PRINT'S HYPOTHESES: `Ỹ` a set of partition cubes
(`Yt`, cube coordinates in `ℤ^{n+1}`), admissible, `diam Ỹ ≤ ℓ₁ - 14 d M`, `d = 2L+1`
(l.13060–13067, as `sc (y_μ - y'_μ + 1) ≤ N₁ - 14 (2L+1) sc` with the print's period
`ℓ₁ = N₁ = sc K₁` and partition side `M = sc`; the carrier's `ℓ₁` is the unit block side); the
parameters vanish off `Ỹ` on each torus (l.13115–13116: `t` off the reduction of `Ỹ` on the cubes of
the smaller torus, `t₁` off the copy on the cubes of the top torus `(ℤ/K)^{n+1}`, `K₁ ∣ K`) with
common values on the copy (l.13114–13115); a row with support in `Ỹ^{~j}`, `j ≤ 5d` (l.13116–13117:
the cube of the row's site is in the copy of `Ỹ^{~j}`). CONCLUSION: the row `x` of `H(p^* t)` is the
row `x` of `H(t₁)` at every column. NOT WITNESSED: no datum is compiled at which either side is
nonzero. -/
theorem weakenedMeanField_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N) (hsc : 0 < sc)
    {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c, t₁ c ≠ 0 → c ∈ Yt.image (latticeProj K))
    (hcom : ∀ c ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c) = t₁ c)
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K x.1.1) (e : B₁ × s) :
    weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
        (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) x e =
      weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ t₁ x e := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  refine weakenedMeanField_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc hA hR
    (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c') (fun c' hc' c'' hadj hact ↦ ?_) (fun c' hc' ↦ ?_) (fun k hk ↦ ?_) e
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj hact)⟩
  · exact torusReduce_eq_of_mem_enlargedCopy hK hadm' hzero₀ hzero hcom
      (Finset.mem_filter.1 hc').2
  · obtain ⟨y, hy, hyx⟩ := hrow
    exact ⟨cubeIndex sc K x.1.1, Finset.mem_inter.2
      ⟨cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hyx⟩⟩⟩

/-- **prop:rgcov-supported-rows for `H_k`: the columns of the top row at the pulled-back
parameters** (QED3.tex 31a47c5 l.13117–13118 and l.13127–13145). WHAT OF THE PRINT IT IS (first):
the column range of the row of `H(p^* t)` on the top torus, in a SMALLER set than the print's
`Ỹ^{~(j+2L)}`: under the hypotheses of `weakenedMeanField_apply_eq_singleCopy_of_rowSupport`, a
nonzero entry `(x, e)` has a chamber site `d` of the unit block of `e` (`𝒬♯(d, e) ≠ 0`) whose cube
is in the copy of `Ỹ^{~j}`. NOT STATED here: the signed image to the smaller torus (l.13158–13161).
The carrier's hypotheses `hA`, `hR` as there. NOT WITNESSED: no datum with a nonzero entry is
compiled. -/
theorem exists_blockLiftUnits_ne_zero_of_weakenedMeanField_apply_ne_zero (hn : sc * K = N)
    (hsc : 0 < sc) {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (fun _ ↦ ((a * b : ℝ) : ℂ)) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc) {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} (hzero₀ : ∀ c, t c ≠ 0 → c ∈ Yt.image (latticeProj K₁))
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1))
    {x : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s}
    (hrow : ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = cubeIndex sc K x.1.1) {e : B₁ × s}
    (h : weakenedMeanField γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b z ψ
        (fun c ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c)) x e ≠ 0) :
    ∃ d, blockLiftUnits (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ d e
        ≠ 0 ∧ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
          latticeProj K y = cubeIndex sc K d.1.1 := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₀, hy₀, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₀, ⟨y₀, hy₀, fun μ ↦ by simp⟩, rfl⟩
  obtain ⟨d, hd, k, hkY, hk⟩ := exists_cubeNeighbours_subset_of_weakenedMeanField_apply_ne_zero
    γ w ρ p L ℓ₁ β₁ M Γ π ψL a b z ψ hn hsc hA hR
    (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c')
    (fun c' hc' c'' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀
        (t₁ := fun _ : Fin (n + 1) → ZMod K ↦ (0 : ℂ)) (fun _ h ↦ (h rfl).elim)
        (Finset.mem_filter.1 hc').2 hadj (Or.inl hact))⟩)
    (fun k hk ↦ by
      obtain ⟨y, hy, hyx⟩ := hrow
      exact ⟨cubeIndex sc K x.1.1, Finset.mem_inter.2
        ⟨cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hyx⟩⟩⟩) h
  exact ⟨d, hd, (Finset.mem_filter.1
    (hkY (cubeIndex_mem_cubeNeighbours_of_cosCubePartition_ne_zero hn hsc hk))).2⟩

/-- **prop:rgcov-supported-rows for `Γ_k`: the top rows at the pulled-back parameters are the
single-copy rows** (QED3.tex 31a47c5 l.13114–13121, proof l.13127–13158). WHAT OF THE PRINT IT IS
(first): the step "their top rows coincide" (l.13155–13158) for the rows of the weakened coarse
covariance `Γ_k(t) = 𝓑 + a b² 𝓑 𝒬 S_0^{sy}(t) 𝒬♯ 𝓑` (`weakenedCovariance`, eq:local-coarse-families
l.7750–7752) on the top torus, at one connection. NOT STATED here: the signed image to the smaller
torus (l.13158–13161); the column range and the connection radius; `H_k` is
`weakenedMeanField_apply_eq_singleCopy_of_rowSupport`. NOT WITNESSED: no datum is compiled at which
either side is nonzero. HYPOTHESES OF THE CARRIER, NOT OF THE PRINT: the sup range `R`, `2 R ≤ sc`,
of the penalized operator at the coefficients of `F_0` (`hA`, `hR`); the coarse blocks lie in the
partition cubes (`hblk`), the carrier's form of "The block-local term of `Γ_k` preserves the same
union" (l.13144). THE PRINT'S HYPOTHESES: those of
`weakenedMeanField_apply_eq_singleCopy_of_rowSupport` (admissible `Ỹ`, l.13060–13067; parameters
vanishing off `Ỹ` on each torus with common values on the copy, l.13114–13116; `j ≤ 5d`); a row with
support in `Ỹ^{~j}` (l.13116–13117): the coarse block of the unit block `y₀` has a site in a cube of
the copy of `Ỹ^{~j}`. CONCLUSION: the row `y₀` of `Γ(p^* t)` is the row `y₀` of `Γ(t₁)` at every
column. -/
theorem weakenedCovariance_apply_eq_singleCopy_of_rowSupport (hn : sc * K = N) (hsc : 0 < sc)
    {R : ℕ}
    (hA : ∀ d e, penalizedOperatorC γ w ρ p β₁ M Γ π ψL z ψ (blockPenaltyCoeffs a b c 0) d e ≠ 0 →
      ZMod.torusSupDist d.1.1 e.1.1 ≤ R) (hR : 2 * R ≤ sc)
    (hblk : ∀ v v' : Fin (n + 1) → ZMod N, π (β₁ v) = π (β₁ v') →
      cubeIndex sc K v = cubeIndex sc K v') {K₁ N₁ : ℕ} (hK : K₁ ∣ K)
    (hN₁ : sc * K₁ = N₁) {Yt : Finset (Fin (n + 1) → ℤ)}
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (sc : ℤ) * (y μ - y' μ + 1) ≤ N₁ - 14 * (2 * L + 1) * sc)
    {t : (Fin (n + 1) → ZMod K₁) → ℂ} {t₁ : (Fin (n + 1) → ZMod K) → ℂ}
    (hzero₀ : ∀ c', t c' ≠ 0 → c' ∈ Yt.image (latticeProj K₁))
    (hzero : ∀ c', t₁ c' ≠ 0 → c' ∈ Yt.image (latticeProj K))
    (hcom : ∀ c' ∈ Yt.image (latticeProj K),
      t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c') = t₁ c')
    {j : ℕ} (hj : j ≤ 5 * (2 * L + 1)) {y₀ : B₁ × s}
    (hrow : ∃ v : Fin (n + 1) → ZMod N, π (β₁ v) = π y₀.1 ∧ ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = cubeIndex sc K v)
    (y' : B₁ × s) :
    weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ
        (fun c' ↦ t (LatticeGauge.Abelian.torusReduce (Fin (n + 1)) hK c')) y₀ y' =
      weakenedCovariance γ w ρ p L ℓ₁ β₁ M sc Γ cubeNeighbours π ψL a b c z ψ t₁ y₀ y' := by
  classical
  have hadm' := add_add_le_of_admissible hsc hN₁ hj hadm
  have hsub : ∀ c' ∈ Yt.image (latticeProj K), ∃ y : Fin (n + 1) → ℤ,
      (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧ latticeProj K y = c' := fun c' hc' ↦ by
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.1 hc'
    exact ⟨y₁, ⟨y₁, hy₁, fun μ ↦ by simp⟩, rfl⟩
  refine weakenedCovariance_apply_congr γ w ρ p L ℓ₁ β₁ M Γ π ψL a b c z ψ hn hsc hA hR
    (Y := univ.filter fun c' ↦ ∃ y : Fin (n + 1) → ℤ, (∃ y' ∈ Yt, ∀ μ, |y μ - y' μ| ≤ j) ∧
      latticeProj K y = c') (fun c' hc' c'' hadj hact ↦ ?_) (fun c' hc' ↦ ?_) y₀
    (fun x hx k hk ↦ ?_) y'
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hsub _
      (mem_image_latticeProj_of_cubeWallGraph_adj hK hadm' hzero₀ hzero
        (Finset.mem_filter.1 hc').2 hadj hact)⟩
  · exact torusReduce_eq_of_mem_enlargedCopy hK hadm' hzero₀ hzero hcom
      (Finset.mem_filter.1 hc').2
  · obtain ⟨v, hv, y, hy, hyv⟩ := hrow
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
        Finset.mem_filter.2 ⟨Finset.mem_univ _, y, hy, hyv.trans hx'.symm⟩⟩⟩

end Rows

end AbelianGauge.OddCover
