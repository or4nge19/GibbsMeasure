/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverAdmissible

/-!
# The separation of the period copies and the root side of the row's component

QED3.tex 31a47c5, proof of prop:rgcov-supported-rows (l.13146–13158): the row neighbourhood's
one-layer enlargement lies in `N(Ỹ)`, and by the separation eq:rgcov-lift-separation
(l.13080–13084) "an extra adjacent cube would have a lift in this enlargement and hence could not
belong to another period copy"; "the global pullback parameters and the single-copy parameters
agree in this component". The separation holds for an admissible `Ỹ`, `diam Ỹ ≤ ℓ₁ - 14 d M`
(l.13060–13067, `d = 2L + 1`), and the parameter cubes that are linked lie within `4LM < 2dM`
(l.13087–13090).

* `LatticeGauge.inParamCube_torusReduce`: the reduction of a site of a parameter cube to a smaller
  torus lies in the parameter cube of the reduced cube;
* `LatticeGauge.circleDist_sub_le_two_mul_of_inParamCube`: two sites of one parameter cube of
  half-side `s` are within `2 s`;
* `AbelianGauge.OddCover.cubeIndex_mem_image_of_circleDist_le`: the period copies are separated —
  a site of the cover within `2 d M'` of a lift of a point of `N(Ỹ)`, whose reduction to the base
  torus lies in a cube of the reduction of `Ỹ`, lies in a cube of the copy of `Ỹ`;
* `LatticeGauge.Abelian.forall_cubeIndex_mem_of_paramLinkGraph_adj`: a root parameter cube linked
  to a root parameter cube of the copy of `Ỹ` and active at the pullback parameters or at the
  single-copy parameters is a root parameter cube of the copy;
* `LatticeGauge.Abelian.periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing`: the
  supported rows at the pullback parameters with the root side of the row's component derived from
  the print's hypotheses on both tori.

The minimiser side of the component (`Y₀`, its closure, `s₀ = s₁` on it, the active corners of the
lifted row) and the bridge stay hypotheses.
-/

@[expose] public section

open Finset Function Matrix

namespace LatticeGauge

variable {ι : Type*}

/-- **The reduction of a parameter cube**: if the cubes of side `s` tile the torus `(ℤ/T_b)^ι`
(`s K = T_b`), `T_b ∣ T` and `K ∣ K'`, the reduction to `(ℤ/T_b)^ι` of a site of the parameter
cube of half-side `s` of the cube `c` of `(ℤ/T)^ι` lies in the parameter cube of the reduction of
`c`. -/
theorem inParamCube_torusReduce {s T Tb K K' : ℕ} [NeZero Tb] [NeZero K'] (hdvd : Tb ∣ T)
    (hK : K ∣ K') (hTb : s * K = Tb) {c : ι → ZMod K'} {x : ι → ZMod T}
    (h : InParamCube s c x) :
    InParamCube s (Abelian.torusReduce ι hK c) (Abelian.torusReduce ι hdvd x) := by
  intro μ
  have hc : cubeCorner s Tb (ZMod.castHom hK (ZMod K) (c μ)) =
      ZMod.castHom hdvd (ZMod Tb) (cubeCorner s T (c μ)) := by
    subst hTb
    simp only [cubeCorner]
    rw [map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
      ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  have e : Abelian.torusReduce ι hdvd x μ -
      (cubeCorner s Tb (Abelian.torusReduce ι hK c μ) + ((s / 2 : ℕ) : ZMod Tb)) =
      ZMod.castHom hdvd (ZMod Tb) (x μ - (cubeCorner s T (c μ) + ((s / 2 : ℕ) : ZMod T))) := by
    rw [Abelian.torusReduce_apply, Abelian.torusReduce_apply, hc, map_sub, map_add, map_natCast]
  rw [e]
  exact (ZMod.natAbs_valMinAbs_castHom_le hdvd _).trans (h μ)

/-- **Two sites of one parameter cube are within twice its half-side**: if `x` and `x'` lie in the
parameter cube of half-side `s` of `c`, their circle distance in every direction is at most
`2 s`. -/
theorem circleDist_sub_le_two_mul_of_inParamCube {s n K : ℕ} {c : ι → ZMod K}
    {x x' : ι → ZMod n} (hx : InParamCube s c x) (hx' : InParamCube s c x') (μ : ι) :
    circleDist (x' μ - x μ) ≤ 2 * s := by
  have h := circleDist_sub_le (x' μ) (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n)) (x μ)
  have h1 : circleDist (x' μ - (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n))) ≤ s := hx' μ
  have h2 : circleDist (cubeCorner s n (c μ) + ((s / 2 : ℕ) : ZMod n) - x μ) ≤ s := by
    rw [← circleDist_neg, neg_sub]
    exact hx μ
  omega

end LatticeGauge

namespace AbelianGauge.OddCover

variable {ι : Type*}

/-- **The period copies are separated** (QED3.tex 31a47c5 eq:rgcov-lift-separation l.13080–13084,
l.13150–13153): let `Ỹ` be a nonempty set of `M'`-cubes of `ℤ^ι`, admissible at the side
`T_b = M' n_b` of the base torus, `M' (y_μ - y'_μ + 1) ≤ T_b - 14 d_U M'` (`diam Ỹ ≤ ℓ₁ - 14 d M`,
l.13060–13067). On the cover `(ℤ/T)^ι`, `T = M' n_c`, `T_b ∣ T`, let `x` be the reduction of a
point of `N(Ỹ)` and let `x'` be within circle distance `2 d_U M'` of `x` in every direction. If
the reduction of `x'` to the base torus lies in a cube of the reduction of `Ỹ` (in some period
copy), then `x'` lies in a cube of the copy of `Ỹ` on the cover. -/
theorem cubeIndex_mem_image_of_circleDist_le [Fintype ι] {T Tb M' nc nb dU : ℕ} [NeZero nc]
    [NeZero nb] (hdvd : Tb ∣ T) (hT : M' * nc = T) (hTb : M' * nb = Tb) (hM' : 0 < M')
    {Y : Finset (ι → ℤ)} (hne : Y.Nonempty)
    (hadm : ∀ y ∈ Y, ∀ y' ∈ Y, ∀ μ, (M' : ℤ) * (y μ - y' μ + 1) ≤ Tb - 14 * dU * M')
    {x x' : ι → ZMod T}
    (hx : x ∈ latticeProj T '' comparisonNeighborhood (fun μ ↦ (M' : ℤ) * Y.inf' hne (· μ))
      (fun μ ↦ (M' : ℤ) * (Y.sup' hne (· μ) + 1)) dU M')
    (hd : ∀ μ, LatticeGauge.circleDist (x' μ - x μ) ≤ 2 * dU * M')
    (hx' : LatticeGauge.cubeIndex M' nb (LatticeGauge.Abelian.torusReduce ι hdvd x') ∈
      Y.image (latticeProj nb)) :
    LatticeGauge.cubeIndex M' nc x' ∈ Y.image (latticeProj nc) := by
  subst hT hTb
  have hadm' := isAdmissibleComparisonBox_inf'_sup' (ℓ := M' * nb) (dU := dU) hne hadm
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨z, hzx', hzu⟩ : ∃ z : ι → ℤ, latticeProj (M' * nc) z = x' ∧
      ∀ μ, |z μ - u μ| ≤ 2 * dU * M' := by
    refine ⟨fun μ ↦ u μ + (x' μ - latticeProj (M' * nc) u μ).valMinAbs, funext fun μ ↦ ?_,
      fun μ ↦ ?_⟩
    · simp only [latticeProj, Int.cast_add, ZMod.coe_valMinAbs]
      abel
    · have h : (x' μ - latticeProj (M' * nc) u μ).valMinAbs.natAbs ≤ 2 * dU * M' := hd μ
      have he : u μ + (x' μ - latticeProj (M' * nc) u μ).valMinAbs - u μ =
          (x' μ - latticeProj (M' * nc) u μ).valMinAbs := by ring
      rw [he, Int.abs_eq_natAbs]
      exact_mod_cast h
  obtain ⟨y', hy', hy'x⟩ := Finset.mem_image.1 hx'
  obtain ⟨u', hu', hu'x⟩ := exists_latticeProj_eq_of_cubeIndex_eq rfl hM' hy'x.symm
  have hred : latticeProj (M' * nb) z = latticeProj (M' * nb) u' := by
    rw [hu'x, ← hzx', torusReduce_latticeProj]
  have hu'N := mem_comparisonNeighborhood_inf'_sup' (dU := dU) hne hy' hu'
  have hzN := mem_of_latticeProj_mem_comparisonNeighborhood hadm' Set.Subset.rfl hu hzu
    ⟨u', hu'N, hred.symm⟩
  have hzeq := eq_of_latticeProj_eq_of_mem_comparisonNeighborhood hadm' hzN hu'N hred
  refine Finset.mem_image.2 ⟨y', hy', ?_⟩
  have : NeZero M' := ⟨hM'.ne'⟩
  rw [← hzx', hzeq]
  change latticeProj nc y' = EuclideanSpace.torusCoarse M' nc (latticeProj (M' * nc) u')
  rw [torusCoarse_latticeProj]
  refine congrArg (latticeProj nc) (funext fun μ ↦ ?_)
  obtain ⟨h1, h2⟩ := hu' μ
  simp only [latticeCoarse]
  exact ((Int.ediv_eq_iff_of_pos (by exact_mod_cast hM')).2 ⟨by linarith, by linarith⟩).symm

end AbelianGauge.OddCover

namespace LatticeGauge.Abelian

section RootCubes

variable {ι : Type*}

/-- **A root parameter cube linked to the copy lies in the copy** (QED3.tex 31a47c5 l.13150–13158,
with the separation eq:rgcov-lift-separation l.13080–13084 and the radius of linked cubes,
l.13087–13090): let `Ỹ` be a nonempty admissible set of `M'`-cubes of `ℤ^ι`, `M' (y_μ - y'_μ + 1) ≤
L N - 14 (2L+1) M'` (l.13060–13067 at `ℓ₁ = L N`, `M = M'`), and set the parameters to zero off `Ỹ`
on each torus (l.13115–13116): `s'` on the base torus `(ℤ/L N)^ι` vanishes except on root cubes
whose parameter cube lies in the cubes of the reduction of `Ỹ`, and `s₁'` on the cover `(ℤ/L P)^ι`
vanishes except on root cubes whose parameter cube lies in the cubes of the copy of `Ỹ`. Then a root
cube `c'` linked to a root cube `c` of the copy, and active at the pullback `p^* s'` or at `s₁'`,
has its parameter cube in the cubes of the copy. -/
theorem forall_cubeIndex_mem_of_paramLinkGraph_adj [Fintype ι] {L N P M' K₂ K₂' nc nb : ℕ}
    [NeZero L] [NeZero N] [NeZero K₂'] [NeZero nc] [NeZero nb] (h : N ∣ P) (hK₂ : K₂ ∣ K₂')
    (hN₂ : M' * K₂ = N) (hnc : M' * nc = L * P) (hnb : M' * nb = L * N) (hM' : 0 < M')
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    {s' : (ι → ZMod K₂) → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    (hzero₀ : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    {c c' : ι → ZMod K₂'}
    (hc : ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (hadj : (paramLinkGraph ι (L * P) (L * M') K₂').Adj c c')
    (hact : s' (torusReduce ι hK₂ c') ≠ 0 ∨ s₁' c' ≠ 0) :
    ∀ x : ι → ZMod (L * P), InParamCube (L * M') c' x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
  intro x hx
  rcases hact with hact | hact
  · obtain ⟨-, x₀, hcx₀, hc'x₀⟩ := hadj
    have hx₀ := AbelianGauge.OddCover.mem_image_comparisonNeighborhood_of_cubeIndex_mem
      (dU := 2 * L + 1) hnc hM' hne (Finset.mem_image.1 (hc x₀ hcx₀))
    have hd : ∀ μ, circleDist (x μ - x₀ μ) ≤ 2 * (2 * L + 1) * M' := fun μ ↦
      (circleDist_sub_le_two_mul_of_inParamCube hc'x₀ hx μ).trans
        (by rw [← mul_assoc]; exact Nat.mul_le_mul (by omega) le_rfl)
    exact AbelianGauge.OddCover.cubeIndex_mem_image_of_circleDist_le (mul_dvd_mul_left L h) hnc
      hnb hM' hne (fun y hy y' hy' μ ↦ by have := hadm y hy y' hy' μ; push_cast; linarith) hx₀
      hd (hzero₀ _ hact _
        (inParamCube_torusReduce (mul_dvd_mul_left L h) hK₂ (by rw [mul_assoc, hN₂]) hx))
  · exact hzero c' hact x hx

end RootCubes

section Rows

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **prop:rgcov-supported-rows for the photon fluctuation field at the pullback parameters, with
the root side of the row's component derived** (QED3.tex 31a47c5 l.13114–13121, proof l.13146–13158;
odd `n ≠ 1`). At the row parameters `s = s₁ = 1` its premises hold only on the one-copy cover once
the pulled-back root parameters are nonzero somewhere; the statement with content on a genuine
cover is `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport`. At `s = s₁ = 1`
on a cover with `P > N` the hypotheses force `s' = 0`. WEAKER THAN THE PRINT (first): the minimiser
side of the component stays a hypothesis
— `Y₀` closed under linked minimiser cubes active at `p^* s` or `s₁`, `p^* s = s₁` on `Y₀`, the
active corners of `σ₁ l` in `Y₀` — and so does the bridge `hbr`, here in the form "a root cube
active at a site of a block whose centre lies in a minimiser cube of `Y₀` has its parameter cube in
the cubes of the copy of `Ỹ`"; the photon fluctuation field only. DERIVED: the root side — the root
cubes whose parameter cube lies in the cubes of the copy of `Ỹ` are closed under linked root cubes
active at `p^* s'` or `s₁'` (`forall_cubeIndex_mem_of_paramLinkGraph_adj`, by the separation of the
period copies, l.13150–13153). THE PRINT'S HYPOTHESES: `Ỹ` nonempty and admissible, `M' (y_μ - y'_μ
+ 1) ≤ L N - 14 (2L+1) M'` (l.13060–13067 at `ℓ₁ = L N`, `M = M'`); the parameters vanish off `Ỹ` on
each torus (l.13115–13116: `s'` off the root cubes whose parameter cube lies in the cubes of the
reduction of `Ỹ`, `s₁'` off those of the copy); common values on the root cubes of the copy, `s'(p
c) = s₁'(c)` (l.13114–13115). NOT USED: `ℓ₁ > (31L+16)M` (l.13059) and `j ≤ 5d` (l.13116).
CONCLUSION: for every column `Υ` with its sites in cubes of the copy of `Ỹ`, the entry `(l, ρ Υ)` of
the projected composite `H̃(s) (C E)_N C̃(s')` is the covering row `𝒵(s₁, s₁')(σ₁ l, Υ)`. -/
theorem periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing [Nonempty ι]
    (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n) (hM : Odd M)
    (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P) (hL : Odd L)
    (hM' : Odd M') (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') {nc nb : ℕ} [NeZero nc] [NeZero nb]
    (hnc : M' * nc = L * P) (hnb : M' * nb = L * N) (h : N ∣ P) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (s : (ι → ZMod K₁) → ℂ)
    (s' : (ι → ZMod K₂) → ℂ) {s₁ : (ι → ZMod K₁') → ℂ} {s₁' : (ι → ZMod K₂') → ℂ}
    {Y₀ : Finset (ι → ZMod K₁')}
    (hY₀ : ∀ c ∈ Y₀, ∀ c', (paramLinkGraph ι (n * (L * P)) (n * M) K₁').Adj c c' →
      s (torusReduce ι hK₁ c') ≠ 0 ∨ s₁ c' ≠ 0 → c' ∈ Y₀)
    (hs₀ : ∀ c ∈ Y₀, s (torusReduce ι hK₁ c) = s₁ c)
    {Yt : Finset (ι → ℤ)} (hne : Yt.Nonempty)
    (hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M')
    (hzero₀ : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb))
    (hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (hs : ∀ c, (∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s' (torusReduce ι hK₂ c) = s₁' c)
    (hbr : ∀ c₀ ∈ Y₀, ∀ y : ι → ZMod (L * P),
      InParamCube (n * M) c₀ (torusBlockCenter n (L * P) y) → ∀ x : ι → ZMod (L * P),
        torusBlockIndex L P x = torusBlockIndex L P y → ∀ c, InParamCube (L * M') c x →
          s' (torusReduce ι hK₂ c) ≠ 0 ∨ s₁' c ≠ 0 → ∀ x' : ι → ZMod (L * P),
            InParamCube (L * M') c x' →
              cubeIndex M' nc x' ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
    (hσ₁ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l).site,
      (σ₁ l).dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l)
    (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    (hσ₂ : ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) (l : LatticeLink (ι → ZMod (n * (L * N))) ι)
    (hl : ∀ c, linkCutoff n M c (σ₁ l) ≠ 0 → s (torusReduce ι hK₁ c) ≠ 0 ∨ s₁ c ≠ 0 → c ∈ Y₀)
    {Υ : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P}
    (hΥ : ∀ x ∈ sliceBasisSites L P Υ,
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) :
    (periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
          (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
            LatticeLink (ι → ZMod (L * N)) ι)) 1
          (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
        (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
        periodize σ₂ (sliceIndexReduce κ hL h) 1
          (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
        (sliceIndexReduce κ hL h Υ) =
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) Υ := by
  classical
  exact periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_admissible hn1 hN₁ hP₁ hn hM
    hK₁' hK₁ hN₂ hP₂ hL hM' hK₂' hK₂ hnc h k b s s'
    (Y := univ.filter fun c ↦ ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc))
    hY₀ hs₀
    (fun c hc c' hadj hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      forall_cubeIndex_mem_of_paramLinkGraph_adj h hK₂ hN₂ hnc hnb hM'.pos hne hadm hzero₀ hzero
        (Finset.mem_filter.1 hc).2 hadj hact⟩)
    (fun c hc ↦ hs c (Finset.mem_filter.1 hc).2)
    (fun c₀ hc₀ y hy x hx c hcx hact ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hbr c₀ hc₀ y hy x hx c hcx hact⟩)
    σ₁ hσ₁ σ₂ hσ₂ l hl hne hadm hzero hΥ

end Rows

end LatticeGauge.Abelian
