/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverComponent
public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverRowWitness
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuationLocalEntry

/-!
# The supported photon rows on a cover with several period copies, with a nonzero row

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13121) at the print's datum, "give parameter
cubes in an admissible `Ỹ` common values and set the other parameters to zero on each torus"
(l.13115–13116), on a cover `P = J N` with `J ≥ 3`, where the covering row is nonzero.

* `AbelianGauge.OddCover.exists_abs_le_latticeProj_eq_cubeIndex_of_circleDist_le`: a site within
  circle distance `R m` of the origin lies in the reduction of an `m`-cube `y` with `|y_μ| ≤ R`;
* `AbelianGauge.OddCover.circleDist_le_of_cubeIndex_eq_latticeProj`: conversely, a site in the
  reduction of a cube `y` with `|y_μ| ≤ r` is within `(r + 1) m` of the origin;
* `AbelianGauge.OddCover.circleDist_torusBlockCenter_le`: the centre of the block of `y` is within
  `n |y_μ| + n / 2` of the origin;
* `AbelianGauge.OddCover.eq_of_latticeProj_eq_of_abs_le`: the reduction is injective on boxes of
  total width below the period;
* `AbelianGauge.OddCover.exists_torusReduce_eq_of_inParamCube_torusReduce`: the parameter cube of
  the reduction of a cube is the reduction of its parameter cube;
* `AbelianGauge.OddCover.cubeIndex_torusReduce`: the cube of a reduced site is the reduced cube;
* `AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce`: a parameter cube in the cubes of
  the copy of `Ỹ` reduces into the cubes of the reduction of `Ỹ`;
* `AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce_of_injOn`: inside the copy of `Ỹ`,
  a parameter cube whose reduction lies in the cubes of the reduction of `Ỹ'` lies in the cubes of
  the copy of `Ỹ'`, when the reduction is injective on `Ỹ × Ỹ'`;
* `exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness` (namespace
  `LatticeGauge.Abelian`): an application at a datum with a non-zero value.
-/

@[expose] public section

open Finset Function

namespace AbelianGauge.OddCover

variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
/-- **A site near the origin lies in a cube of a box**: on `(ℤ/T)^ι`, `T = m n_c`, a site within
circle distance `R m` of `0` in every direction lies in the reduction of an `m`-cube `y` of `ℤ^ι`
with `|y_μ| ≤ R`. -/
theorem exists_abs_le_latticeProj_eq_cubeIndex_of_circleDist_le {T m nc R : ℕ} [NeZero nc]
    (hT : m * nc = T) (hm : 0 < m) {z : ι → ZMod T}
    (hz : ∀ μ, LatticeGauge.circleDist (z μ) ≤ R * m) :
    ∃ y : ι → ℤ, (∀ μ, |y μ| ≤ R) ∧ latticeProj nc y = LatticeGauge.cubeIndex m nc z := by
  subst hT
  have : NeZero m := ⟨hm.ne'⟩
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  refine ⟨latticeCoarse m fun μ ↦ (z μ).valMinAbs, fun μ ↦ ?_, ?_⟩
  · have h0 : (z μ).valMinAbs.natAbs ≤ R * m := hz μ
    have h1 : |(z μ).valMinAbs| ≤ (R : ℤ) * m := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h0
    obtain ⟨hv1, hv2⟩ := abs_le.1 h1
    have hq1 := Int.ediv_mul_le (z μ).valMinAbs hm'.ne'
    have hq2 := Int.lt_ediv_add_one_mul_self (z μ).valMinAbs hm'
    have hR1 : (z μ).valMinAbs / m ≤ R := le_of_mul_le_mul_right (hq1.trans hv2) hm'
    have hR2 : -(R : ℤ) < (z μ).valMinAbs / m + 1 :=
      lt_of_mul_lt_mul_right (by linarith) hm'.le
    change |(z μ).valMinAbs / (m : ℤ)| ≤ R
    exact abs_le.2 ⟨Int.lt_add_one_iff.1 hR2, hR1⟩
  · have hv : latticeProj (m * nc) (fun μ ↦ (z μ).valMinAbs) = z :=
      funext fun μ ↦ ZMod.coe_valMinAbs (z μ)
    have h := torusCoarse_latticeProj (L := m) (N' := nc) fun μ ↦ (z μ).valMinAbs
    rw [hv] at h
    exact h.symm

omit [Fintype ι] in
/-- **A site in a cube of a box is near the origin**: on `(ℤ/T)^ι`, `T = m n_c`, if the `m`-cube
of `x` is the reduction of a cube `y` of `ℤ^ι` with `|y_μ| ≤ r`, then `x` is within circle
distance `(r + 1) m` of `0` in every direction. -/
theorem circleDist_le_of_cubeIndex_eq_latticeProj {T m nc r : ℕ} [NeZero T] [NeZero nc]
    (hT : m * nc = T) (hm : 0 < m) {x : ι → ZMod T} {y : ι → ℤ}
    (h : LatticeGauge.cubeIndex m nc x = latticeProj nc y) (hy : ∀ μ, |y μ| ≤ r) (μ : ι) :
    LatticeGauge.circleDist (x μ) ≤ (r + 1) * m := by
  obtain ⟨u, hu, hux⟩ := exists_latticeProj_eq_of_cubeIndex_eq hT hm h
  have hxμ : ((u μ : ℤ) : ZMod T) = x μ := congrFun hux μ
  have h1 : (x μ).valMinAbs.natAbs ≤ (u μ).natAbs :=
    ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hxμ
  obtain ⟨hu1, hu2⟩ := hu μ
  obtain ⟨hy1, hy2⟩ := abs_le.1 (hy μ)
  have hm' : (0 : ℤ) ≤ m := by positivity
  have e1 := mul_le_mul_of_nonneg_left hy1 hm'
  have e2 := mul_le_mul_of_nonneg_left hy2 hm'
  have h2 : ((u μ).natAbs : ℤ) ≤ ((r + 1) * m : ℕ) := by
    rw [Int.natCast_natAbs, abs_le]
    push_cast
    constructor <;> linarith
  exact h1.trans (by exact_mod_cast h2)

omit [Fintype ι] in
/-- **The centre of a block is near the origin**: on `(ℤ/n T)^ι`, the centre of the block of `y`
is within circle distance `n |y_μ| + ⌊n / 2⌋` of `0` in the direction `μ`. -/
theorem circleDist_torusBlockCenter_le {n T : ℕ} [NeZero n] [NeZero T] (y : ι → ZMod T)
    (μ : ι) : LatticeGauge.circleDist (LatticeGauge.torusBlockCenter n T y μ) ≤
      n * LatticeGauge.circleDist (y μ) + n / 2 := by
  have hT : ((y μ).valMinAbs : ZMod T) = (((y μ).val : ℤ) : ZMod T) := by
    rw [ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hT
  have e : LatticeGauge.torusBlockCenter n T y μ =
      (((n * (y μ).val + n / 2 : ℕ) : ℤ) : ZMod (n * T)) := by
    rw [Int.cast_natCast, ← LatticeGauge.val_torusBlockCenter, ZMod.natCast_zmod_val]
  have hc : (((n : ℤ) * (y μ).valMinAbs + ((n / 2 : ℕ) : ℤ) : ℤ) : ZMod (n * T)) =
      LatticeGauge.torusBlockCenter n T y μ := by
    rw [e, ZMod.intCast_eq_intCast_iff_dvd_sub]
    exact ⟨k, by push_cast; linear_combination (n : ℤ) * hk⟩
  refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hc).trans ?_
  refine (Int.natAbs_add_le _ _).trans ?_
  rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  exact le_rfl

omit [Fintype ι] in
/-- **The reduction is injective on boxes narrower than the period**: if `|y_μ| ≤ R`,
`|y'_μ| ≤ R'` and `R + R' < n_b`, equal reductions modulo `n_b` force `y = y'`. -/
theorem eq_of_latticeProj_eq_of_abs_le {nb R R' : ℕ} {y y' : ι → ℤ} (hy : ∀ μ, |y μ| ≤ R)
    (hy' : ∀ μ, |y' μ| ≤ R') (hR : R + R' < nb) (h : latticeProj nb y = latticeProj nb y') :
    y = y' := by
  funext μ
  have hμ : ((y μ : ℤ) : ZMod nb) = ((y' μ : ℤ) : ZMod nb) := congrFun h μ
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hμ
  have hR' : (R : ℤ) + R' < nb := by exact_mod_cast hR
  obtain ⟨h1, h2⟩ := abs_le.1 (hy μ)
  obtain ⟨h3, h4⟩ := abs_le.1 (hy' μ)
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨k, hk⟩ (abs_lt.2 ⟨by linarith, by linarith⟩)
  linarith

omit [Fintype ι] in
/-- **The parameter cube of a reduced cube is the reduction of its parameter cube**: if the cubes
of side `s` tile `(ℤ/T_b)^ι` (`s K = T_b`), `T_b ∣ T` and `K ∣ K'`, every site of the parameter
cube of half-side `s` of the reduction of `c` is the reduction of a site of the parameter cube of
`c`. -/
theorem exists_torusReduce_eq_of_inParamCube_torusReduce {s T Tb K K' : ℕ} [NeZero T]
    [NeZero Tb] [NeZero K'] (hdvd : Tb ∣ T) (hK : K ∣ K') (hTb : s * K = Tb) {c : ι → ZMod K'}
    {x : ι → ZMod Tb}
    (h : LatticeGauge.InParamCube s (LatticeGauge.Abelian.torusReduce ι hK c) x) :
    ∃ x' : ι → ZMod T, LatticeGauge.Abelian.torusReduce ι hdvd x' = x ∧
      LatticeGauge.InParamCube s c x' := by
  have hc : ∀ μ, LatticeGauge.cubeCorner s Tb (ZMod.castHom hK (ZMod K) (c μ)) =
      ZMod.castHom hdvd (ZMod Tb) (LatticeGauge.cubeCorner s T (c μ)) := fun μ ↦ by
    subst hTb
    simp only [LatticeGauge.cubeCorner]
    rw [map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
      ZMod.natCast_eq_natCast_iff', Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, Nat.mod_mod]
  obtain ⟨x', hx'⟩ : ∃ x' : ι → ZMod T, ∀ μ, x' μ = LatticeGauge.cubeCorner s T (c μ) +
      ((s / 2 : ℕ) : ZMod T) + (((x μ - (LatticeGauge.cubeCorner s Tb
        (LatticeGauge.Abelian.torusReduce ι hK c μ) + ((s / 2 : ℕ) : ZMod Tb))).valMinAbs : ℤ) :
          ZMod T) := ⟨_, fun μ ↦ rfl⟩
  refine ⟨x', funext fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [LatticeGauge.Abelian.torusReduce_apply, hx' μ, map_add, map_add, map_natCast,
      map_intCast, ZMod.coe_valMinAbs, LatticeGauge.Abelian.torusReduce_apply, ← hc μ]
    abel
  · rw [hx' μ, show ∀ a w : ZMod T, a + w - a = w from fun a w ↦ by abel]
    have h1 : LatticeGauge.circleDist ((((x μ - (LatticeGauge.cubeCorner s Tb
        (LatticeGauge.Abelian.torusReduce ι hK c μ) + ((s / 2 : ℕ) : ZMod Tb))).valMinAbs : ℤ) :
          ZMod T)) ≤ LatticeGauge.circleDist (x μ - (LatticeGauge.cubeCorner s Tb
            (LatticeGauge.Abelian.torusReduce ι hK c μ) + ((s / 2 : ℕ) : ZMod Tb))) :=
      ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq rfl
    exact h1.trans (h μ)

omit [Fintype ι] in
/-- **The cube of a reduced site is the reduced cube**: for `T_b = m n_b ∣ T` and `n_b ∣ n_c`, the
`m`-cube of the reduction of `x` is the reduction modulo `n_b` of the `m`-cube of `x`. -/
theorem cubeIndex_torusReduce {T Tb m nc nb : ℕ} [NeZero T] (hdvd : Tb ∣ T) (hn : nb ∣ nc)
    (hb : m * nb = Tb) (x : ι → ZMod T) :
    LatticeGauge.cubeIndex m nb (LatticeGauge.Abelian.torusReduce ι hdvd x) =
      LatticeGauge.Abelian.torusReduce ι hn (LatticeGauge.cubeIndex m nc x) := by
  subst hb
  funext μ
  simp only [LatticeGauge.cubeIndex, LatticeGauge.Abelian.torusReduce_apply]
  rw [map_natCast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast,
    Nat.mod_mul_right_div_self, ZMod.natCast_mod]

/-- **A parameter cube in the copy of `Ỹ` reduces into the reduction of `Ỹ`**: if every site of
the parameter cube of half-side `s` of `c` on `(ℤ/T)^ι` lies in an `m`-cube of the copy of `Ỹ`
(`T = m n_c`), every site of the parameter cube of the reduction of `c` on `(ℤ/T_b)^ι`
(`T_b = m n_b = s K ∣ T`, `n_b ∣ n_c`, `K ∣ K'`) lies in an `m`-cube of the reduction of `Ỹ`. -/
theorem forall_cubeIndex_mem_of_torusReduce {s T Tb K K' m nc nb : ℕ} [NeZero T] [NeZero Tb]
    [NeZero K'] (hdvd : Tb ∣ T) (hK : K ∣ K') (hTb : s * K = Tb) (hn : nb ∣ nc)
    (hb : m * nb = Tb) {Y : Finset (ι → ℤ)} {c : ι → ZMod K'}
    (hc : ∀ x : ι → ZMod T, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex m nc x ∈ Y.image (latticeProj nc)) (x : ι → ZMod Tb)
    (hx : LatticeGauge.InParamCube s (LatticeGauge.Abelian.torusReduce ι hK c) x) :
    LatticeGauge.cubeIndex m nb x ∈ Y.image (latticeProj nb) := by
  obtain ⟨x', rfl, hx'⟩ := exists_torusReduce_eq_of_inParamCube_torusReduce hdvd hK hTb hx
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hc x' hx')
  refine Finset.mem_image.2 ⟨y, hy, ?_⟩
  rw [cubeIndex_torusReduce hdvd hn hb, ← hyx, torusReduce_latticeProj]

/-- **Inside the copy of `Ỹ`, a parameter cube whose reduction lies in the reduction of `Ỹ'` lies
in the copy of `Ỹ'`**, when the reduction modulo `n_b` is injective on `Ỹ × Ỹ'` (the separation of
the period copies; sizes as in `forall_cubeIndex_mem_of_torusReduce`). -/
theorem forall_cubeIndex_mem_of_torusReduce_of_injOn {s T Tb K K' m nc nb : ℕ} [NeZero T]
    [NeZero Tb] [NeZero K'] (hdvd : Tb ∣ T) (hK : K ∣ K') (hTb : s * K = Tb) (hn : nb ∣ nc)
    (hb : m * nb = Tb) {Y Y' : Finset (ι → ℤ)}
    (hinj : ∀ y ∈ Y, ∀ y' ∈ Y', latticeProj nb y = latticeProj nb y' → y = y')
    {c : ι → ZMod K'}
    (hc : ∀ x : ι → ZMod T, LatticeGauge.InParamCube s c x →
      LatticeGauge.cubeIndex m nc x ∈ Y.image (latticeProj nc))
    (hc' : ∀ x : ι → ZMod Tb,
      LatticeGauge.InParamCube s (LatticeGauge.Abelian.torusReduce ι hK c) x →
        LatticeGauge.cubeIndex m nb x ∈ Y'.image (latticeProj nb)) (x : ι → ZMod T)
    (hx : LatticeGauge.InParamCube s c x) :
    LatticeGauge.cubeIndex m nc x ∈ Y'.image (latticeProj nc) := by
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hc x hx)
  obtain ⟨y', hy', hy'x⟩ := Finset.mem_image.1
    (hc' _ (LatticeGauge.inParamCube_torusReduce hdvd hK hTb hx))
  have hyy : latticeProj nb y = latticeProj nb y' := by
    rw [hy'x, cubeIndex_torusReduce hdvd hn hb, ← hyx, torusReduce_latticeProj]
  rw [hinj y hy y' hy' hyy] at hyx
  exact Finset.mem_image.2 ⟨y', hy', hyx⟩

end AbelianGauge.OddCover


namespace LatticeGauge

/-- The circle distance from `0` is at most the distance to `b` plus the distance of `b`. -/
theorem circleDist_le_circleDist_sub_add {n : ℕ} (a b : ZMod n) :
    circleDist a ≤ circleDist (a - b) + circleDist b := by
  simpa using circleDist_sub_le a b 0

/-- The circle distance from `0` is subadditive. -/
theorem circleDist_add_le {n : ℕ} (a b : ZMod n) :
    circleDist (a + b) ≤ circleDist a + circleDist b :=
  (ZMod.natAbs_valMinAbs_add_le a b).trans (Int.natAbs_add_le _ _)

/-- The circle distance is symmetric. -/
theorem circleDist_sub_comm {n : ℕ} (a b : ZMod n) : circleDist (a - b) = circleDist (b - a) := by
  rw [← circleDist_neg, neg_sub]

/-- The cast of a natural number `q` is within circle distance `q` of `0`. -/
theorem circleDist_natCast_le {n : ℕ} [NeZero n] (q : ℕ) : circleDist (q : ZMod n) ≤ q := by
  have h := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (n := n) (a := (q : ZMod n))
    (k := (q : ℤ)) (Int.cast_natCast q)
  rwa [Int.natAbs_natCast] at h

/-- The coordinates of a unit vector are within circle distance `1` of `0`. -/
theorem circleDist_pi_single_le {ι : Type*} [DecidableEq ι] {n : ℕ} [NeZero n] (d μ : ι) :
    circleDist ((Pi.single d (1 : ZMod n) : ι → ZMod n) μ) ≤ 1 := by
  rcases eq_or_ne μ d with rfl | h
  · rw [Pi.single_eq_same]
    have h1 := circleDist_natCast_le (n := n) 1
    rwa [Nat.cast_one] at h1
  · simp [h, circleDist]

end LatticeGauge

namespace LatticeGauge.Abelian

section Geometry

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The links on the straight lines of a coarse link are near it**: if `Q(b', l) ≠ 0` for the
straight-line average `Q` of side `n` and `b'.site` is within circle distance `D₀` of `0` in
every direction, then `l.site` is within `n D₀ + 3 n`. -/
theorem circleDist_site_le_of_toMatrix'_torusLineAverage_apply_ne_zero {n T : ℕ} [NeZero n]
    [NeZero T] {b' : LatticeLink (ι → ZMod T) ι} {l : LatticeLink (ι → ZMod (n * T)) ι}
    (hl : LinearMap.toMatrix' (torusLineAverage (ι := ι) n T) b' l ≠ 0) {D₀ : ℕ}
    (hb' : ∀ μ, circleDist (b'.site μ) ≤ D₀) (ν : ι) :
    circleDist (l.site ν) ≤ n * D₀ + 3 * n := by
  obtain ⟨m, hm, j, hj, rfl⟩ := exists_eq_of_toMatrix'_torusLineAverage_apply_ne_zero hl
  obtain ⟨hm1, hm2⟩ := mem_blockOffsets.1 hm ν
  have e1 := AbelianGauge.OddCover.circleDist_torusBlockCenter_le (n := n) b'.site ν
  have e2 : ((m ν : ℤ) : ZMod (n * T)).valMinAbs.natAbs ≤ (m ν).natAbs :=
    ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq rfl
  have e2' : (m ν).natAbs ≤ n := by
    rw [← Int.ofNat_le, Int.natCast_natAbs, abs_le]
    constructor <;> omega
  have e2'' : circleDist ((m ν : ℤ) : ZMod (n * T)) ≤ n := e2.trans e2'
  have e3 : circleDist ((j • Pi.single b'.dir (1 : ZMod (n * T)) : ι → ZMod (n * T)) ν) ≤ n := by
    rw [Pi.smul_apply]
    rcases eq_or_ne ν b'.dir with rfl | hne
    · rw [Pi.single_eq_same, nsmul_eq_mul, mul_one]
      exact (circleDist_natCast_le j).trans hj.le
    · simp [hne, circleDist]
  have e4 := Nat.mul_le_mul_left n (hb' ν)
  have e5 := Nat.div_le_self n 2
  have f1 := circleDist_add_le (torusBlockCenter n T b'.site ν + ((m ν : ℤ) : ZMod (n * T)))
    ((j • Pi.single b'.dir (1 : ZMod (n * T)) : ι → ZMod (n * T)) ν)
  have f2 := circleDist_add_le (torusBlockCenter n T b'.site ν) ((m ν : ℤ) : ZMod (n * T))
  change circleDist (torusBlockCenter n T b'.site ν + ((m ν : ℤ) : ZMod (n * T)) +
    (j • Pi.single b'.dir (1 : ZMod (n * T)) : ι → ZMod (n * T)) ν) ≤ n * D₀ + 3 * n
  linarith

/-- **A coarse link of the coordinate map is near the points of its column**: if
`(C E)(b', Υ') ≠ 0` and `x` is a point of `Υ'`, then `b'.site` is within circle distance
`|x| + L + 1` of `0` in every direction (the block of `x` is that of an end of `b'`). -/
theorem circleDist_site_le_of_sliceCoordinate_mul_sliceBasis_ne_zero {L N : ℕ} [NeZero L]
    [NeZero N] {κ : Type*} [Fintype κ] (hL : Odd L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) {b' : LatticeLink (ι → ZMod (L * N)) ι}
    {Υ' : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N}
    (hC : (sliceCoordinate ι L N * sliceBasis N b) b' Υ' ≠ 0) {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisPoints L N Υ') (μ : ι) :
    circleDist (b'.site μ) ≤ circleDist (x μ) + L + 1 := by
  have h2 := circleDist_le_circleDist_sub_add (b'.site μ) (x μ)
  rw [circleDist_sub_comm] at h2
  rcases torusBlockIndex_eq_or_of_sliceCoordinate_mul_sliceBasis_ne_zero hL b hC hx with he | he
  · have h1 := natAbs_valMinAbs_sub_le_mul_torusBlockIndex x b'.site μ
    rw [he, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, mul_zero, zero_add] at h1
    have h1' : circleDist (x μ - b'.site μ) ≤ L := h1.trans (Nat.sub_le L 1)
    linarith
  · have h1 := natAbs_valMinAbs_sub_le_mul_torusBlockIndex x (b'.site + Pi.single b'.dir 1) μ
    rw [he, sub_self, ZMod.valMinAbs_zero, Int.natAbs_zero, mul_zero, zero_add] at h1
    have h1' : circleDist (x μ - (b'.site + Pi.single b'.dir (1 : ZMod (L * N)) :
        ι → ZMod (L * N)) μ) ≤ L := h1.trans (Nat.sub_le L 1)
    have h4 : circleDist ((b'.site + Pi.single b'.dir (1 : ZMod (L * N)) : ι → ZMod (L * N)) μ -
        b'.site μ) ≤ 1 := by
      rw [Pi.add_apply, add_sub_cancel_left]
      exact circleDist_pi_single_le b'.dir μ
    have h5 := circleDist_sub_le (x μ)
      ((b'.site + Pi.single b'.dir (1 : ZMod (L * N)) : ι → ZMod (L * N)) μ) (b'.site μ)
    linarith

/-- **The parameter cubes of a column are near the row and the column**: if `χ_c(l) ≠ 0`,
`a ∈ P'(c, b'')`, `l.site` is within circle distance `D` of `0` and `b''.site` within `D₀`, every
site of the parameter cube of `a` (half-side `n M`) is within
`4 n M + 2 D + n (D₀ + 1) + ⌊n / 2⌋` of `0`. -/
theorem circleDist_le_of_mem_minimizerParams {n N M K : ℕ} [NeZero n] [NeZero N] [NeZero K]
    (hM : 0 < M) {c : ι → ZMod K} {l : LatticeLink (ι → ZMod (n * N)) ι}
    (hc : linkCutoff n M c l ≠ 0) {b'' : LatticeLink (ι → ZMod N) ι} {a : ι → ZMod K}
    (ha : a ∈ minimizerParams n M K c b'') {D D₀ : ℕ} (hl : ∀ ν, circleDist (l.site ν) ≤ D)
    (hb'' : ∀ ν, circleDist (b''.site ν) ≤ D₀) {z' : ι → ZMod (n * N)}
    (hz' : InParamCube (n * M) a z') (ν : ι) :
    circleDist (z' ν) ≤ 4 * (n * M) + 2 * D + (n * (D₀ + 1) + n / 2) := by
  have hcl := (inParamCube_of_linkCutoff_ne_zero hM hc).1
  have hp : ∀ ν, circleDist (fineCenter (N := N) n M c ν) ≤ n * M + D := fun ν ↦ by
    have h1 : circleDist (l.site ν - fineCenter (N := N) n M c ν) ≤ n * M := hcl ν
    have h2 := circleDist_le_circleDist_sub_add (fineCenter (N := N) n M c ν) (l.site ν)
    rw [circleDist_sub_comm] at h2
    have h3 := hl ν
    linarith
  have hbc : ∀ y : ι → ZMod N, (∀ ν, circleDist (y ν) ≤ D₀ + 1) →
      ∀ ν, circleDist (torusBlockCenter n N y ν) ≤ n * (D₀ + 1) + n / 2 := fun y hy ν ↦
    (AbelianGauge.OddCover.circleDist_torusBlockCenter_le (n := n) y ν).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left n (hy ν)) _)
  have hS : ∀ y : ι → ZMod N, (∀ ν, circleDist (y ν) ≤ D₀ + 1) →
      ∀ z ∈ rectilinearPath (fineCenter (N := N) n M c) (fun ν ↦
        (torusBlockCenter n N y ν - fineCenter (N := N) n M c ν).valMinAbs),
        ∀ ν, circleDist (z ν) ≤ (n * (D₀ + 1) + n / 2) + 2 * (n * M + D) := by
    intro y hy z hz ν
    have hw : ∀ ν, |(torusBlockCenter n N y ν - fineCenter (N := N) n M c ν).valMinAbs| ≤
        (((n * (D₀ + 1) + n / 2) + (n * M + D) : ℕ) : ℤ) := by
      intro ν
      have h1 := circleDist_sub_le (torusBlockCenter n N y ν) 0 (fineCenter (N := N) n M c ν)
      rw [sub_zero, zero_sub, circleDist_neg] at h1
      have h2 := hbc y hy ν
      have h3 := hp ν
      have h4 : circleDist (torusBlockCenter n N y ν - fineCenter (N := N) n M c ν) ≤
          (n * (D₀ + 1) + n / 2) + (n * M + D) := by linarith
      rw [Int.abs_eq_natAbs]
      exact_mod_cast h4
    have h5 := circleDist_sub_le_of_mem_rectilinearPath hw hz ν
    have h6 := circleDist_le_circleDist_sub_add (z ν) (fineCenter (N := N) n M c ν)
    have h7 := hp ν
    linarith
  rw [minimizerParams, mem_paramCubesMeeting] at ha
  obtain ⟨z, hz, haz⟩ := ha
  have hzb : circleDist (z ν) ≤ (n * (D₀ + 1) + n / 2) + 2 * (n * M + D) := by
    rcases Finset.mem_union.1 hz with hz | hz
    · exact hS b''.site (fun ν ↦ (hb'' ν).trans (Nat.le_add_right D₀ 1)) z hz ν
    · refine hS _ (fun ν ↦ ?_) z hz ν
      rw [Pi.add_apply]
      exact (circleDist_add_le _ _).trans (Nat.add_le_add (hb'' ν) (circleDist_pi_single_le _ _))
  have h1 := circleDist_sub_le_two_mul_of_inParamCube haz hz' ν
  have h2 := circleDist_le_circleDist_sub_add (z' ν) (z ν)
  linarith

/-- **The parameter cubes of a column lie in the copy of a box**: under the bounds of
`circleDist_le_of_mem_minimizerParams` and `4 n M + 2 D + n (D₀ + 1) + ⌊n / 2⌋ ≤ R m`, every site
of the parameter cube of `a ∈ P'(c, b'')` lies in an `m`-cube that is the reduction of a cube of
`Ỹ ⊇ [-R, R]^ι` (`m n_c = n N`). -/
theorem cubeIndex_mem_image_of_mem_minimizerParams {n N M K m nc D D₀ R : ℕ} [NeZero n]
    [NeZero N] [NeZero K] [NeZero nc] (hM : 0 < M) (hm : 0 < m) (hT : m * nc = n * N)
    {Y : Finset (ι → ℤ)} (hY : ∀ y : ι → ℤ, (∀ μ, |y μ| ≤ R) → y ∈ Y)
    (hR : 4 * (n * M) + 2 * D + (n * (D₀ + 1) + n / 2) ≤ R * m) {c : ι → ZMod K}
    {l : LatticeLink (ι → ZMod (n * N)) ι} (hc : linkCutoff n M c l ≠ 0)
    (hl : ∀ ν, circleDist (l.site ν) ≤ D) {b'' : LatticeLink (ι → ZMod N) ι}
    (hb'' : ∀ ν, circleDist (b''.site ν) ≤ D₀) {a : ι → ZMod K}
    (ha : a ∈ minimizerParams n M K c b'') (z' : ι → ZMod (n * N))
    (hz' : InParamCube (n * M) a z') :
    cubeIndex m nc z' ∈ Y.image (AbelianGauge.OddCover.latticeProj nc) := by
  obtain ⟨y, hy, hyx⟩ :=
    AbelianGauge.OddCover.exists_abs_le_latticeProj_eq_cubeIndex_of_circleDist_le hT hm
      fun ν ↦ (circleDist_le_of_mem_minimizerParams hM hc ha hl hb'' hz' ν).trans hR
  exact Finset.mem_image.2 ⟨y, hY y hy, hyx⟩

omit [LinearOrder ι] in
/-- **The parameter cube of the root cube `0` lies in the cubes of `[-3L, 3L]^ι`**: on
`(ℤ/L N)^ι`, `L N = M' n_b`, every site of the parameter cube of half-side `L M'` of the cube `0`
lies in an `M'`-cube that is the reduction of a cube of `Ỹ' ⊇ [-3L, 3L]^ι`. -/
theorem cubeIndex_mem_image_of_inParamCube_zero {L N M' K nb : ℕ} [NeZero L] [NeZero N]
    [NeZero nb] (hnb : M' * nb = L * N) (hM' : 0 < M') {Y : Finset (ι → ℤ)}
    (hY : ∀ y : ι → ℤ, (∀ μ, |y μ| ≤ ((3 * L : ℕ) : ℤ)) → y ∈ Y) {x : ι → ZMod (L * N)}
    (hx : InParamCube (L * M') (0 : ι → ZMod K) x) :
    cubeIndex M' nb x ∈ Y.image (AbelianGauge.OddCover.latticeProj nb) := by
  obtain ⟨y, hy, hyx⟩ :=
    AbelianGauge.OddCover.exists_abs_le_latticeProj_eq_cubeIndex_of_circleDist_le (R := 3 * L)
      hnb hM' (z := x) fun μ ↦ by
        have h1 : circleDist (x μ - ((L * M' / 2 : ℕ) : ZMod (L * N))) ≤ L * M' := by
          have h2 := hx μ
          rwa [Pi.zero_apply, cubeCorner, ZMod.val_zero, mul_zero, Nat.cast_zero,
            zero_add] at h2
        have h3 := circleDist_le_circleDist_sub_add (x μ) ((L * M' / 2 : ℕ) : ZMod (L * N))
        have h4 := circleDist_natCast_le (n := L * N) (L * M' / 2)
        have h5 := Nat.div_le_self (L * M') 2
        linarith
  exact Finset.mem_image.2 ⟨y, hY y hy, hyx⟩

omit [LinearOrder ι] in
/-- **A period translate of the root cube `0` is not in the copy of `[-3L, 3L]^ι`**: on the cover
`(ℤ/L P)^ι`, `P = J M' K₂` with `J ≥ 3` and `K₂ ≥ 4`, `L P = M' n_c`, the parameter cube of the
root cube `(K₂, …, K₂)` (the translate of `0` by the base period) has a site outside the cubes of
the copy of any `Ỹ' ⊆ [-3L, 3L]^ι`. -/
theorem not_forall_cubeIndex_mem_of_inParamCube_natCast [Nonempty ι] {L P M' K₂ K₂' nc J : ℕ}
    [NeZero L] [NeZero P] [NeZero K₂'] [NeZero nc] (hM' : 0 < M') (hK₂' : K₂' = J * K₂)
    (hP : P = J * (M' * K₂)) (hnc : M' * nc = L * P) (hJ : 3 ≤ J) (hK₂ : 4 ≤ K₂)
    {Y : Finset (ι → ℤ)} (hY : ∀ y ∈ Y, ∀ μ, |y μ| ≤ 3 * L) :
    ¬ ∀ x : ι → ZMod (L * P), InParamCube (L * M') (fun _ : ι ↦ (K₂ : ZMod K₂')) x →
      cubeIndex M' nc x ∈ Y.image (AbelianGauge.OddCover.latticeProj nc) := by
  intro hall
  obtain ⟨μ₀⟩ := ‹Nonempty ι›
  have hL0 : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hK₂0 : 0 < K₂ := by omega
  have hncJ : nc = L * J * K₂ := by
    refine Nat.eq_of_mul_eq_mul_left hM' ?_
    rw [hnc, hP]
    ring
  have hval : ((K₂ : ZMod K₂')).val = K₂ :=
    ZMod.val_natCast_of_lt (by rw [hK₂']; linarith [Nat.mul_le_mul_right K₂ hJ])
  have hin : InParamCube (L * M') (fun _ : ι ↦ (K₂ : ZMod K₂'))
      (fun _ ↦ cubeCorner (L * M') (L * P) (K₂ : ZMod K₂')) := fun μ ↦ by
    change circleDist (cubeCorner (L * M') (L * P) (K₂ : ZMod K₂') -
      (cubeCorner (L * M') (L * P) (K₂ : ZMod K₂') + ((L * M' / 2 : ℕ) : ZMod (L * P)))) ≤
        L * M'
    rw [show ∀ a w : ZMod (L * P), a - (a + w) = -w from fun a w ↦ by abel, circleDist_neg]
    exact (circleDist_natCast_le _).trans (Nat.div_le_self _ _)
  obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hall _ hin)
  have hcc : (cubeCorner (L * M') (L * P) (K₂ : ZMod K₂')).val = L * M' * K₂ := by
    rw [cubeCorner, hval]
    refine ZMod.val_natCast_of_lt ?_
    have hpos : 0 < L * M' * K₂ := Nat.mul_pos (Nat.mul_pos hL0 hM') hK₂0
    rw [hP]
    linarith [Nat.mul_le_mul_right (L * M' * K₂) hJ]
  have hq : L * M' * K₂ / M' = L * K₂ := by
    rw [show L * M' * K₂ = M' * (L * K₂) by ring, Nat.mul_div_cancel_left _ hM']
  have h1 : ((y μ₀ : ℤ) : ZMod nc) = (((L * K₂ : ℕ) : ℤ) : ZMod nc) := by
    have h2 : ((y μ₀ : ℤ) : ZMod nc) = (((cubeCorner (L * M') (L * P)
        (K₂ : ZMod K₂')).val / M' : ℕ) : ZMod nc) := congrFun hyx μ₀
    rw [h2, hcc, hq, Int.cast_natCast]
  obtain ⟨k', hk'⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h1
  obtain ⟨hy1, hy2⟩ := abs_le.1 (hY y hy μ₀)
  have hL1 : (1 : ℤ) ≤ L := by exact_mod_cast hL0
  have hJ' : (3 : ℤ) ≤ J := by exact_mod_cast hJ
  have hK4 : (4 : ℤ) ≤ K₂ := by exact_mod_cast hK₂
  have hLK : (4 : ℤ) * L ≤ L * K₂ := by
    have := mul_le_mul_of_nonneg_left hK4 (by positivity : (0 : ℤ) ≤ L)
    linarith
  have hLK0 : (0 : ℤ) ≤ L * K₂ := by positivity
  have hJK : (3 : ℤ) * (L * K₂) ≤ J * (L * K₂) := mul_le_mul_of_nonneg_right hJ' hLK0
  have hpos : (0 : ℤ) < ((L * K₂ : ℕ) : ℤ) - y μ₀ := by push_cast; linarith
  have hlt : ((L * K₂ : ℕ) : ℤ) - y μ₀ < nc := by
    rw [hncJ]
    push_cast
    linarith
  have h0 := Int.eq_zero_of_abs_lt_dvd ⟨k', hk'⟩ (by rw [abs_of_pos hpos]; exact hlt)
  linarith

end Geometry

section Witness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {n M K₁ K₁' M' K₂ K₂' : ℕ} [NeZero n] [NeZero K₁']
  [NeZero K₂']

/-- **The supported photon rows on a cover with `J ≥ 3` period copies, with a nonzero row**
(QED3.tex 31a47c5 l.13114–13121, l.13060–13067). Label RV145-n: APPLICATION at a datum given by
equations, with a non-zero value; not a witness. The sizes, the basis `b` and the index `i : κ` are
hypotheses; the row `l` and the sections `σ₁`, `σ₂` are bound existentially; the hypotheses of
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport` other than the two section
properties (`Ỹ` nonempty and admissible, the vanishing and the common values of the four parameter
families, `j = 0`, the row support, the column support) are derived in the proof and are not
conjuncts. THE STATEMENT STATES: the two section properties; the equation of that theorem at the row
`l` and the column `e_i^0`; that the covering entry is non-zero; that the pulled-back root parameter
is `1` and the single-copy root parameter is `0` at one root cube. THE SIZES are not shown to exist
here. By hand they do: `ι = Fin 3`, `L = 3`, `n = 3`, `M = M' = 1`, `N = 71`, `J = 3` (`P = 213`,
`K₁ = 213`, `K₁' = 639`, `K₂ = 71`, `K₂' = 213`, `nb = 213`, `nc = 639`; `209 ≤ 213`), `κ = Fin 28`;
and with the print's standing data (odd `L ≥ 5`, `M = L^m ≥ L²`, `ℓ_i/(LM)` odd, `J_c` odd;
l.10242–10243, l.12925–12926): `L = 5`, `n = 5`, `M = M' = 25`, `N = 1575`, `J = 3` (`7825 ≤ 7875`).
At `L = 1`, and when `ι` has one element, `blockAxialKernel ι L` is zero
(`finrank_blockAxialKernel`, `card_blockBonds`): there is no `i : κ` and the statement says nothing.
It does NOT show (first): which row carries the entry beyond a straight line of a coarse link near
the block column `e_i^0` (the row `l₁` is taken from
`exists_weakenedFluctuation_apply_ne_zero_of_forall_eq_one` by `obtain`); that `κ` is nonempty
(`i : κ` is a binder); the fermion and polymer rows; a row support beyond `Ỹ` (here `j = 0`); the
print's sizes (it needs `(52 L + 53) M' ≤ L N`, which `ℓ₁ > (31L+16)M` does not give); the root
parameters are `1` only on the root cubes in the cubes of `Ỹ' = [-3L, 3L]^ι`, a subset of `Ỹ`, and
`0` on the other root cubes of `Ỹ` (common values on `Ỹ`, which the print leaves free). THE PROOF
DERIVES, on the cover `P = J N`, `J ≥ 3`: the cube box `Ỹ = [-(12L+19), 12L+19]^ι` is nonempty and
admissible; with the row parameters `s`, `s₁` equal to `1` on the minimiser cubes whose fine
parameter cube lies in the fine cubes of the reduction (base) or of the copy (cover) of `Ỹ`, `0`
elsewhere, and the root parameters `s'`, `s₁'` equal to `1` on the root cubes whose parameter cube
lies in the cubes of the reduction or of the copy of `Ỹ'`, `0` elsewhere,
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport` applies at the reduction `l`
of `l₁`, the column `e_i^0` and sections `σ₁`, `σ₂` with `σ₁ l = l₁`, every hypothesis discharged;
the covering entry `𝒵(s₁, s₁')(σ₁ l, e_i^0)` is nonzero; and the separation is exercised: the root
cube `c* = (K₂, …, K₂)` of another period copy has pulled-back parameter `s'(p c*) = 1` and
single-copy parameter `s₁'(c*) = 0`. -/
theorem exists_periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_ne_zero_witness
    [Nonempty ι] (hn1 : n ≠ 1) (hN₁ : M * K₁ = L * N) (hP₁ : M * K₁' = L * P) (hn : Odd n)
    (hM : Odd M) (hK₁' : Odd K₁') (hK₁ : K₁ ∣ K₁') (hN₂ : M' * K₂ = N) (hP₂ : M' * K₂' = P)
    (hL : Odd L) (hM' : Odd M') (hK₂' : Odd K₂') (hK₂ : K₂ ∣ K₂') (hMM' : M = M') {nc nb : ℕ}
    [NeZero nc] [NeZero nb] (hnc : M' * nc = L * P) (hnb : M' * nb = L * N) (h : N ∣ P)
    {J : ℕ} (hJ : P = J * N) (hJ3 : 3 ≤ J) (hsize : (52 * L + 53) * M' ≤ L * N) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (i : κ) {Yt Yi : Finset (ι → ℤ)}
    (hYt : Yt = Fintype.piFinset fun _ ↦ Finset.Icc (-(12 * L + 19 : ℤ)) (12 * L + 19))
    (hYi : Yi = Fintype.piFinset fun _ ↦ Finset.Icc (-(3 * L : ℤ)) (3 * L))
    {s : (ι → ZMod K₁) → ℂ} {s₁ : (ι → ZMod K₁') → ℂ} {s' : (ι → ZMod K₂) → ℂ}
    {s₁' : (ι → ZMod K₂') → ℂ}
    (hs : s = fun c ↦ if ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) then 1 else 0)
    (hs₁ : s₁ = fun c ↦ if ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) then 1 else 0)
    (hs' : s' = fun c ↦ if ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nb) then 1 else 0)
    (hs₁' : s₁' = fun c ↦ if ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc) then 1 else 0) :
    ∃ (σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι → LatticeLink (ι → ZMod (n * (L * P))) ι)
      (σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
      (l : LatticeLink (ι → ZMod (n * (L * N))) ι),
      (∀ l', (⟨torusReduce ι (mul_dvd_mul_left n (mul_dvd_mul_left L h)) (σ₁ l').site,
        (σ₁ l').dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι) = l') ∧
      (∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ) ∧
      (Matrix.periodize σ₁ (fun t : LatticeLink (ι → ZMod (L * P)) ι ↦
            (⟨torusReduce ι (mul_dvd_mul_left L h) t.site, t.dir⟩ :
              LatticeLink (ι → ZMod (L * N)) ι)) 1
            (weakenedLineMinimizer n M K₁' (fun x ↦ s (torusReduce ι hK₁ x))) *
          (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
          Matrix.periodize σ₂ (sliceIndexReduce κ hL h) 1
            (weakenedSliceCovarianceRoot L M' K₂' k b (fun x ↦ s' (torusReduce ι hK₂ x)))) l
          (sliceIndexReduce κ hL h (Sum.inl (0, i))) =
        weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) (Sum.inl (0, i)) ∧
      weakenedFluctuation n L M K₁' M' K₂' k b s₁ s₁' (σ₁ l) (Sum.inl (0, i)) ≠ 0 ∧
      s' (torusReduce ι hK₂ fun _ ↦ (K₂ : ZMod K₂')) = 1 ∧ s₁' (fun _ ↦ (K₂ : ZMod K₂')) = 0 := by
  classical
  have hM'0 : 0 < M' := hM'.pos
  have hn0 : 0 < n := hn.pos
  have h2 : 2 ≤ n * M := le_trans (by omega) (Nat.le_mul_of_pos_right n hM.pos)
  have hLP : L * N ≤ L * P := Nat.mul_le_mul_left L (Nat.le_of_dvd (NeZero.pos P) h)
  have hK : 2 ≤ K₁' := by
    by_contra hcon
    have h1 : M * K₁' ≤ M * 1 := Nat.mul_le_mul_left M (by omega)
    rw [hP₁, hMM', mul_one] at h1
    have h4 : 53 * M' ≤ (52 * L + 53) * M' := Nat.mul_le_mul_right M' (by omega)
    linarith
  have hnbR : 52 * L + 53 ≤ nb :=
    Nat.le_of_mul_le_mul_right (by rw [mul_comm nb, hnb]; exact hsize) hM'0
  have hncb : nc = J * nb := by
    refine Nat.eq_of_mul_eq_mul_left hM'0 ?_
    rw [hnc, hJ, show M' * (J * nb) = J * (M' * nb) by ring, hnb]
    ring
  have hdn : nb ∣ nc := ⟨J, by rw [hncb, mul_comm]⟩
  have hmemt : ∀ z : ι → ℤ, z ∈ Yt ↔ ∀ μ, |z μ| ≤ 12 * L + 19 := fun z ↦ by
    rw [hYt, Fintype.mem_piFinset]
    exact forall_congr' fun μ ↦ by rw [Finset.mem_Icc, abs_le]
  have hmemi : ∀ z : ι → ℤ, z ∈ Yi ↔ ∀ μ, |z μ| ≤ 3 * L := fun z ↦ by
    rw [hYi, Fintype.mem_piFinset]
    exact forall_congr' fun μ ↦ by rw [Finset.mem_Icc, abs_le]
  have hsub : Yi ⊆ Yt := fun z hz ↦
    (hmemt z).2 fun μ ↦ ((hmemi z).1 hz μ).trans (by omega)
  have hne : Yt.Nonempty := ⟨0, (hmemt 0).2 fun μ ↦ by rw [Pi.zero_apply, abs_zero]; omega⟩
  have hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M' := by
    intro y hy y' hy' μ
    obtain ⟨h1, h2⟩ := abs_le.1 ((hmemt y).1 hy μ)
    obtain ⟨h3, h4⟩ := abs_le.1 ((hmemt y').1 hy' μ)
    have hs0 : ((52 * L + 53) * M' : ℤ) ≤ L * N := by exact_mod_cast hsize
    have hM0 : (0 : ℤ) ≤ M' := by positivity
    have h5 := mul_le_mul_of_nonneg_left (show y μ - y' μ + 1 ≤ 24 * L + 39 by linarith) hM0
    linarith
  have hinj : ∀ y ∈ Yt, ∀ y' ∈ Yi, AbelianGauge.OddCover.latticeProj nb y =
      AbelianGauge.OddCover.latticeProj nb y' → y = y' := fun y hy y' hy' ↦
    AbelianGauge.OddCover.eq_of_latticeProj_eq_of_abs_le (R := 12 * L + 19) (R' := 12 * L + 19)
      (fun μ ↦ by exact_mod_cast (hmemt y).1 hy μ)
      (fun μ ↦ by exact_mod_cast (hmemt y').1 (hsub hy') μ) (by omega)
  have hdM : n * (L * N) ∣ n * (L * P) := mul_dvd_mul_left n (mul_dvd_mul_left L h)
  have hdR : L * N ∣ L * P := mul_dvd_mul_left L h
  have hTbM : n * M * K₁ = n * (L * N) := by rw [mul_assoc, hN₁]
  have hTbR : L * M' * K₂ = L * N := by rw [mul_assoc, hN₂]
  have hbM : n * M' * nb = n * (L * N) := by rw [mul_assoc, hnb]
  have hcM : n * M' * nc = n * (L * P) := by rw [mul_assoc, hnc]
  have hzeroM₀ : ∀ c, s c ≠ 0 → ∀ x : ι → ZMod (n * (L * N)), InParamCube (n * M) c x →
      cubeIndex (n * M') nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) := by
    intro c hc
    simp only [hs] at hc
    split_ifs at hc with hcond
    · exact hcond
    · exact absurd rfl hc
  have hzeroM : ∀ c, s₁ c ≠ 0 → ∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro c hc
    simp only [hs₁] at hc
    split_ifs at hc with hcond
    · exact hcond
    · exact absurd rfl hc
  have hsM : ∀ c, (∀ x : ι → ZMod (n * (L * P)), InParamCube (n * M) c x →
      cubeIndex (n * M') nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s (torusReduce ι hK₁ c) = s₁ c := by
    intro c hc
    simp only [hs, hs₁]
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc), ite_eq_left_of_eq_true _ _ (eq_true
      (AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce hdM hK₁ hTbM hdn hbM hc))]
  have hzero₀ : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) := by
    intro c hc x hx
    simp only [hs'] at hc
    split_ifs at hc with hcond
    · exact Finset.image_subset_image hsub (hcond x hx)
    · exact absurd rfl hc
  have hzero : ∀ c, s₁' c ≠ 0 → ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro c hc x hx
    simp only [hs₁'] at hc
    split_ifs at hc with hcond
    · exact Finset.image_subset_image hsub (hcond x hx)
    · exact absurd rfl hc
  have hsR : ∀ c, (∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc)) →
        s' (torusReduce ι hK₂ c) = s₁' c := by
    intro c hc
    by_cases hci : ∀ x : ι → ZMod (L * P), InParamCube (L * M') c x →
        cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc)
    · simp only [hs', hs₁']
      rw [ite_eq_left_of_eq_true _ _ (eq_true hci), ite_eq_left_of_eq_true _ _ (eq_true
        (AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce hdR hK₂ hTbR hdn hnb hci))]
    · have hbi : ¬ ∀ x : ι → ZMod (L * N), InParamCube (L * M') (torusReduce ι hK₂ c) x →
          cubeIndex M' nb x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nb) := fun hb ↦
        hci (AbelianGauge.OddCover.forall_cubeIndex_mem_of_torusReduce_of_injOn hdR hK₂ hTbR
          hdn hnb hinj hc hb)
      simp only [hs', hs₁']
      rw [ite_eq_right_of_eq_false _ _ (eq_false hci), ite_eq_right_of_eq_false _ _ (eq_false hbi)]
  have hroot1 : ∀ a ∈ rootParams L M' K₂'
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) (Sum.inl (0, i)),
      s₁' a = 1 := by
    intro a ha
    have hca : ∀ x : ι → ZMod (L * P), InParamCube (L * M') a x →
        cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc) := fun x hx ↦ by
      obtain ⟨y, hy, hyx⟩ :=
        exists_abs_le_latticeProj_eq_cubeIndex_of_mem_rootParams_inl_zero hL hnc hM'0 i ha hx
      exact Finset.mem_image.2 ⟨y, (hmemi y).2 fun μ ↦ abs_le.2 (hy μ), hyx⟩
    simp only [hs₁']
    exact ite_eq_left_of_eq_true _ _ (eq_true hca)
  have hΥprod : ∏ a ∈ rootParams L M' K₂'
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P) (Sum.inl (0, i)),
      s₁' a ≠ 0 := by
    rw [Finset.prod_eq_one hroot1]
    exact one_ne_zero
  have hΥcol : ∀ x ∈ sliceBasisSites L P
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
      cubeIndex M' nc x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nc) := by
    intro x hx
    refine Finset.mem_image.2 ⟨fun μ ↦ (((x μ).val / M' : ℕ) : ℤ), (hmemt _).2 fun μ ↦ ?_, ?_⟩
    · have hv := val_lt_of_mem_sliceBasisSites_inl_zero i hx μ
      have hd : (x μ).val / M' ≤ (x μ).val := Nat.div_le_self _ _
      rw [abs_le]
      generalize (x μ).val / M' = q at hd ⊢
      constructor <;> omega
    · funext μ
      simp only [AbelianGauge.OddCover.latticeProj, cubeIndex, Int.cast_natCast]
  obtain ⟨G, hGdef⟩ : ∃ G : Set (LatticeLink (ι → ZMod (L * P)) ι),
      G = {b' | ∀ μ, circleDist (b'.site μ) ≤ (3 * L + 1) * M' + L + 1} := ⟨_, rfl⟩
  have hD0 : ∀ b' ∈ G, ∀ μ, circleDist (b'.site μ) ≤ (3 * L + 1) * M' + L + 1 := by
    intro b' hb'
    rw [hGdef] at hb'
    exact hb'
  have hG : ∀ (b' : LatticeLink (ι → ZMod (L * P)) ι)
      (Υ' : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P),
      (sliceCoordinate ι L P * sliceBasis P b) b' Υ' ≠ 0 →
        (∀ a ∈ rootParams L M' K₂' Υ' (Sum.inl (0, i)), s₁' a ≠ 0) → b' ∈ G := by
    intro b' Υ' hC hR
    obtain ⟨x, hx, a, hxa, ha⟩ := exists_mem_rootParams_inParamCube (L := L) hP₂ hM'0 Υ'
      (Sum.inl (0, i) : (ι → ZMod P) × κ ⊕ NoncentralFace ι L P)
    have hcond : ∀ x : ι → ZMod (L * P), InParamCube (L * M') a x →
        cubeIndex M' nc x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nc) := by
      have h0 := hR a ha
      simp only [hs₁'] at h0
      split_ifs at h0 with hc
      · exact hc
      · exact absurd rfl h0
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hcond x hxa)
    rw [hGdef]
    intro μ
    have h3 := AbelianGauge.OddCover.circleDist_le_of_cubeIndex_eq_latticeProj (r := 3 * L) hnc
      hM'0 hyx.symm (fun μ ↦ by exact_mod_cast (hmemi y).1 hy μ) μ
    have h4 := circleDist_site_le_of_sliceCoordinate_mul_sliceBasis_ne_zero hL b hC hx μ
    linarith
  have hX : n * L ≤ n * L * M' := Nat.le_mul_of_pos_right _ hM'0
  have hY : n ≤ n * M' := Nat.le_mul_of_pos_right _ hM'0
  have hn2 := Nat.div_le_self n 2
  have hRb : 4 * (n * M) + 2 * (n * ((3 * L + 1) * M' + L + 1) + 3 * n) +
      (n * ((3 * L + 1) * M' + L + 1 + 1) + n / 2) ≤ (12 * L + 19) * (n * M') := by
    rw [hMM']
    linarith
  have hDb : n * ((3 * L + 1) * M' + L + 1) + 3 * n ≤ (12 * L + 19) * (n * M') := by
    linarith [Nat.zero_le (n * L * M'), Nat.zero_le (n * M'), Nat.zero_le (n * L)]
  have hYt' : ∀ y : ι → ℤ, (∀ μ, |y μ| ≤ ((12 * L + 19 : ℕ) : ℤ)) → y ∈ Yt := fun y hy ↦
    (hmemt y).2 fun μ ↦ by exact_mod_cast hy μ
  have hsG : ∀ b' ∈ G, ∀ l : LatticeLink (ι → ZMod (n * (L * P))) ι,
      LinearMap.toMatrix' (torusLineAverage (ι := ι) n (L * P)) b' l ≠ 0 →
        ∀ c, linkCutoff n M c l ≠ 0 → ∀ b'' ∈ G, ∀ a ∈ minimizerParams n M K₁' c b'',
          s₁ a = 1 := by
    intro b' hb' l hl c hc b'' hb'' a ha
    have hz' := cubeIndex_mem_image_of_mem_minimizerParams hM.pos (Nat.mul_pos hn0 hM'0) hcM
      hYt' hRb hc (circleDist_site_le_of_toMatrix'_torusLineAverage_apply_ne_zero hl
        (hD0 b' hb')) (hD0 b'' hb'') ha
    simp only [hs₁]
    exact ite_eq_left_of_eq_true _ _ (eq_true hz')
  obtain ⟨b', hb'G, l₁, hQl, hl₁ne⟩ := exists_weakenedFluctuation_apply_ne_zero_of_forall_eq_one
    (M' := M') hL hn1 hP₁ h2 hK k b s₁ s₁' (Sum.inl (0, i)) hΥprod G hG hsG
  obtain ⟨y₁, hy₁, hy₁x⟩ :=
    AbelianGauge.OddCover.exists_abs_le_latticeProj_eq_cubeIndex_of_circleDist_le
      (R := 12 * L + 19) hcM (Nat.mul_pos hn0 hM'0) (z := l₁.site) fun ν ↦
        (circleDist_site_le_of_toMatrix'_torusLineAverage_apply_ne_zero hQl (hD0 b' hb'G)
          ν).trans hDb
  have hsurj := torusReduce_surjective (ι := ι) hdM
  obtain ⟨lb, hlb⟩ : ∃ lb : LatticeLink (ι → ZMod (n * (L * N))) ι,
      lb = ⟨torusReduce ι hdM l₁.site, l₁.dir⟩ := ⟨_, rfl⟩
  obtain ⟨σ₁, hσ₁l, hσ₁⟩ : ∃ σ₁ : LatticeLink (ι → ZMod (n * (L * N))) ι →
      LatticeLink (ι → ZMod (n * (L * P))) ι, σ₁ lb = l₁ ∧
        ∀ l', (⟨torusReduce ι hdM (σ₁ l').site, (σ₁ l').dir⟩ :
          LatticeLink (ι → ZMod (n * (L * N))) ι) = l' := by
    refine ⟨fun l' ↦ if l' = lb then l₁ else ⟨surjInv hsurj l'.site, l'.dir⟩, by simp,
      fun l' ↦ ?_⟩
    by_cases hl' : l' = lb
    · simp only [hl', ↓reduceIte]
      exact hlb.symm
    · simp only [hl', ↓reduceIte]
      rw [surjInv_eq hsurj]
  obtain ⟨σ₂, hσ₂⟩ : ∃ σ₂ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N →
      (ι → ZMod P) × κ ⊕ NoncentralFace ι L P, ∀ Υ, sliceIndexReduce κ hL h (σ₂ Υ) = Υ :=
    ⟨surjInv (sliceIndexReduce_surjective (κ := κ) hL h),
      surjInv_eq (sliceIndexReduce_surjective (κ := κ) hL h)⟩
  have hPJ : P = J * (M' * K₂) := by rw [hJ, hN₂]
  refine ⟨σ₁, σ₂, lb, hσ₁, hσ₂, ?_, by rw [hσ₁l]; exact hl₁ne, ?_, ?_⟩
  · exact periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport hn1 hN₁ hP₁ hn
      hM hK₁' hK₁ hN₂ hP₂ hL hM' hK₂' hK₂ hMM' hnc hnb h k b s s' hne hadm hzeroM₀ hzeroM hsM
      hzero₀ hzero hsR σ₁ hσ₁ σ₂ hσ₂ lb (j := 0) (Nat.zero_le _)
      ⟨y₁, ⟨y₁, hYt' y₁ hy₁, fun μ ↦ by simp⟩, by rw [hσ₁l]; exact hy₁x⟩ hΥcol
  · have h0 : torusReduce ι hK₂ (fun _ : ι ↦ (K₂ : ZMod K₂')) = 0 := funext fun μ ↦ by
      rw [torusReduce_apply, map_natCast, ZMod.natCast_self, Pi.zero_apply]
    have hc0 : ∀ x : ι → ZMod (L * N), InParamCube (L * M')
        (torusReduce ι hK₂ (fun _ : ι ↦ (K₂ : ZMod K₂'))) x →
          cubeIndex M' nb x ∈ Yi.image (AbelianGauge.OddCover.latticeProj nb) := by
      rw [h0]
      exact fun x hx ↦ cubeIndex_mem_image_of_inParamCube_zero hnb hM'0
        (fun y hy ↦ (hmemi y).2 fun μ ↦ by exact_mod_cast hy μ) hx
    simp only [hs']
    exact ite_eq_left_of_eq_true _ _ (eq_true hc0)
  · have hK₂'J : K₂' = J * K₂ := by
      refine Nat.eq_of_mul_eq_mul_left hM'0 ?_
      rw [hP₂, hPJ]
      ring
    have hLK : 52 * L + 53 ≤ L * K₂ := by
      refine Nat.le_of_mul_le_mul_right (?_ : (52 * L + 53) * M' ≤ L * K₂ * M') hM'0
      calc (52 * L + 53) * M' ≤ L * N := hsize
        _ = L * K₂ * M' := by rw [← hN₂]; ring
    have hK4 : 4 ≤ K₂ := by
      by_contra hc
      have : L * K₂ ≤ L * 3 := Nat.mul_le_mul_left L (by omega)
      linarith
    simp only [hs₁']
    exact ite_eq_right_of_eq_false _ _ (eq_false
      (not_forall_cubeIndex_mem_of_inParamCube_natCast hM'0 hK₂'J hPJ hnc hJ3 hK4
        (fun y hy μ ↦ (hmemi y).1 hy μ)))

end Witness

end LatticeGauge.Abelian
