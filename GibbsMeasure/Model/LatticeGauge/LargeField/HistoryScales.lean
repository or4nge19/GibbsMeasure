/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower

/-!
# The thresholds and the partitions of the history decomposition

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-decomposition: the scales of II-1-11
(L33547–33558) and the partitions of L33573–33586, at generic dimension (the type `ι` of
directions; YM4's layer (B) reads the same thresholds and partitions, `lanes/spec-ym3/r13`
rows B3–B4). The couplings are the inverse couplings `x₀, …, x_K`, a sequence `x : ℕ → ℝ` of
which only the first `K + 1` values are read; `g_j = x_j^{-1/2}`, `y_j = log x_j`.

* `prefixMin x j`: `x̌_j = min_{i ≤ j} x_i` (L33556).
* `BalabanParameters.isLeast_lengthR`: the carrier's `lengthR` is the source's
  `R(x) = min{L^a : a ∈ ℤ_{≥0}, L^a ≥ (log x)^r}` (L33555; II-203-9, L62824–62825).
* `ConstructionData.cellLength D x j`: `Ř_j = R(x̌_j)` (L33557).
* `ConstructionData.collarThreshold D g`: `δ^♭ = δ/(4Θ₁)` at the coupling `g` (L33553), next to the
  carrier's `ε = smallFieldThreshold`, `δ = fluctuationThreshold` (L33551–33552) and
  `𝔟 = δ/g` (L33554, `stepThreshold`).
* The partitions of the bare torus `(ℤ/n)^ι`, lengths in bare units (level `j` has spacing `L^j`),
  as cell maps of the carrier's `physicalCell` at the cell parameter `Ř`:
  * `ConstructionData.coarseCell D x n t`: the coarse partition `𝒫_t` of step `t`, side
    `W_t = L M Ř_t` in level-`(t - 1)` units, i.e. `M Ř_t L^t` (L33573–33574);
  * `ConstructionData.densityCube D x n j`: the density cubes of level `j`, side `L M₂ Ř_j` in
    level-`j` units, i.e. `M₂ Ř_j L^{j+1}` (L33578–33579); a test cube of step `t` is a density
    cube of level `t` (L33575–33576, L33580);
  * `ConstructionData.densityLayer D x n j`: the cubes of side `M₂ Ř_j` (level-`j` units) of the
    layers of the enlargements of the density cubes (L33576–33579).
  `□^{∼a}` of a density cube `□` adds `a` layers of these cubes (`densityNbhd`); `X^{∼a}` of a
  coarse region adds `a` layers of coarse cubes (`cubeNbhd`, L33583–33584).

**The partitions are standard** (L33580–33582: "all these are standard torus partitions",
`π[r]` centred at the sites of `rℤ³`, L13710–13711; `standardCubeIndex`). The carrier's tower has
corner blocks `⌊x/L⌋` (`levelAverage`, `torusBlockCenter`), so its coordinates are the source's
translated by `τ_A = ⌊L^A/2⌋`: for odd `L` this one translation carries every standard partition
of side `L^b`, `b ≤ A`, onto the corner partition of that side (`cubeIndex_add_half_pow`). The
cell maps below are corner partitions of sides powers of `L` (`coarseSide_eq_pow`, …), hence the
source's standard partitions in the translated coordinates (`coarseCell_add_half_pow`,
`densityCube_add_half_pow`, `densityLayer_add_half_pow`).
-/

@[expose] public section

open Set

namespace LatticeGauge

/-! ### The length `R(x)` -/

namespace BalabanParameters

/-- **The length is the least admissible power** (YM3_main.tex L33555, II-203-9 L62824–62825):
`R(x) = min{L^a : a ∈ ℤ_{≥0}, L^a ≥ (log x)^r}` is the carrier's `lengthR`. -/
theorem isLeast_lengthR (𝔭 : BalabanParameters) {L : ℕ} (hL : 1 < L) (x : ℝ) :
    IsLeast {y : ℕ | ∃ a : ℕ, y = L ^ a ∧ Real.log x ^ 𝔭.r ≤ (L ^ a : ℕ)} (𝔭.lengthR L x) := by
  refine ⟨⟨_, rfl, 𝔭.le_lengthR hL x⟩, ?_⟩
  rintro y ⟨a, rfl, ha⟩
  exact Nat.pow_le_pow_right (by omega) (Nat.clog_le_of_le_pow (Nat.ceil_le.2 ha))

end BalabanParameters

namespace LargeField

/-! ### The running minimum of the couplings -/

/-- **The running minimum** `x̌_j = min_{i ≤ j} x_i` of a coupling sequence (YM3_main.tex
L33556). -/
noncomputable def prefixMin (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  (Finset.Iic j).inf' Finset.nonempty_Iic x

theorem prefixMin_le (x : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) : prefixMin x j ≤ x i :=
  Finset.inf'_le x (Finset.mem_Iic.2 hij)

theorem le_prefixMin_iff {x : ℕ → ℝ} {j : ℕ} {a : ℝ} : a ≤ prefixMin x j ↔ ∀ i ≤ j, a ≤ x i := by
  simp [prefixMin, Finset.le_inf'_iff]

theorem prefixMin_zero (x : ℕ → ℝ) : prefixMin x 0 = x 0 :=
  le_antisymm (prefixMin_le x le_rfl) (le_prefixMin_iff.2 fun i hi ↦ by rw [Nat.le_zero.1 hi])

theorem prefixMin_succ (x : ℕ → ℝ) (j : ℕ) :
    prefixMin x (j + 1) = min (prefixMin x j) (x (j + 1)) := by
  refine le_antisymm (le_min (le_prefixMin_iff.2 fun i hi ↦ prefixMin_le x (by omega))
    (prefixMin_le x le_rfl)) (le_prefixMin_iff.2 fun i hi ↦ ?_)
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hi) with hi | rfl
  · exact (min_le_left _ _).trans (prefixMin_le x (Nat.lt_succ_iff.1 hi))
  · exact min_le_right _ _

/-- **The running minimum decreases.** -/
theorem antitone_prefixMin (x : ℕ → ℝ) : Antitone (prefixMin x) :=
  fun _ _ hij ↦ le_prefixMin_iff.2 fun _ hi ↦ prefixMin_le x (hi.trans hij)

/-- **The running minimum is attained.** -/
theorem exists_prefixMin_eq (x : ℕ → ℝ) (j : ℕ) : ∃ i ≤ j, prefixMin x j = x i := by
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_inf' Finset.nonempty_Iic x (s := Finset.Iic j)
  exact ⟨i, Finset.mem_Iic.1 hi, h⟩

/-! ### The standard partitions and the common translation -/

section Standard

variable {ι : Type*} {m : ℕ}

/-- **The standard partition** `π[s]` of the torus `(ℤ/m)^ι` (YM3_main.tex L13710–13711: "the
standard partition into cubes of side `r` centered at the sites of `rℤ³` modulo the periods";
the partitions of the history decomposition are standard, L33580–33582): the label
`⌊(x + ⌊s/2⌋)/s⌋` of the cube of side `s` (odd) centred at a multiple of `s` containing `x`. -/
def standardCubeIndex (s N : ℕ) (x : ι → ZMod m) : ι → ZMod N :=
  cubeIndex s N (x + fun _ ↦ ((s / 2 : ℕ) : ZMod m))

/-- `⌊L^A/2⌋ = ⌊L^b/2⌋ + L^b ⌊L^{A-b}/2⌋` for odd `L` and `b ≤ A`. -/
theorem pow_div_two_eq {L A b : ℕ} (hL : Odd L) (hb : b ≤ A) :
    L ^ A / 2 = L ^ b / 2 + L ^ b * (L ^ (A - b) / 2) := by
  obtain ⟨r, hr⟩ := hL.pow (n := b)
  obtain ⟨q, hq⟩ := hL.pow (n := A - b)
  have hA : L ^ A = L ^ b * L ^ (A - b) := by rw [← pow_add, Nat.add_sub_cancel' hb]
  have h1 : (2 * q + 1) / 2 = q := by omega
  have h2 : (2 * r + 1) / 2 = r := by omega
  have e : (2 * r + 1) * (2 * q + 1) = 2 * (r + (2 * r + 1) * q) + 1 := by ring
  rw [hA, hr, hq, h1, h2, e]
  generalize (2 * r + 1) * q = P
  omega

/-- **The common translation** (`SeparatedTower`, "The source reading"): for odd `L`, the corner
partition of side `L^b` (`cubeIndex`) read at `x + ⌊L^A/2⌋` is the standard partition `π[L^b]`
read at `x`, its labels translated by `⌊L^{A-b}/2⌋` (`b ≤ A`, `m = L^b N`). One translation
`τ_A = ⌊L^A/2⌋` thus carries every standard partition of side `L^b`, `b ≤ A`, onto the corner
partition of that side; the carrier's tower (corner blocks `⌊x/L⌋`, `levelAverage`) and the cell
maps of the history decomposition (`coarseCell`, `densityCube`, `densityLayer`, `levelCell`,
`topCell`, `levelBlock`, all corner partitions of sides powers of `L`) are the source's centred
objects in the coordinates translated by `τ_A` (`coarseCell_add_half_pow`, …). -/
theorem cubeIndex_add_half_pow [NeZero m] {L N A b : ℕ} (hL : Odd L) (hb : b ≤ A)
    (hm : m = L ^ b * N) (x : ι → ZMod m) :
    cubeIndex (L ^ b) N (x + fun _ ↦ ((L ^ A / 2 : ℕ) : ZMod m)) =
      standardCubeIndex (L ^ b) N x + fun _ ↦ ((L ^ (A - b) / 2 : ℕ) : ZMod N) := by
  funext μ
  have hpos : (0 : ℤ) < (L ^ b : ℕ) := by exact_mod_cast pow_pos hL.pos b
  have hlift (c : ℕ) : ((((x μ).val : ℤ) + (c : ℤ) : ℤ) : ZMod m) =
      ((x + fun _ ↦ ((c : ℕ) : ZMod m)) : ι → ZMod m) μ := by
    simp only [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, Pi.add_apply]
  rw [Pi.add_apply, standardCubeIndex,
    cubeIndex_apply_eq_intCast hm _ μ (hlift (L ^ A / 2)),
    cubeIndex_apply_eq_intCast hm _ μ (hlift (L ^ b / 2)),
    pow_div_two_eq hL hb, Nat.cast_add, ← add_assoc, Nat.cast_mul,
    Int.add_mul_ediv_left _ _ hpos.ne', Int.cast_add, Int.cast_natCast]

/-- **The corner partition is the translate of the standard one**: two points lie in the same
corner cube of side `L^b` after the translation `τ_A` exactly when they lie in the same cube of
`π[L^b]`. -/
theorem cubeIndex_add_half_pow_eq_iff [NeZero m] {L N A b : ℕ} (hL : Odd L) (hb : b ≤ A)
    (hm : m = L ^ b * N) (x y : ι → ZMod m) :
    cubeIndex (L ^ b) N (x + fun _ ↦ ((L ^ A / 2 : ℕ) : ZMod m)) =
        cubeIndex (L ^ b) N (y + fun _ ↦ ((L ^ A / 2 : ℕ) : ZMod m)) ↔
      standardCubeIndex (L ^ b) N x = standardCubeIndex (L ^ b) N y := by
  rw [cubeIndex_add_half_pow hL hb hm, cubeIndex_add_half_pow hL hb hm, add_left_inj]

end Standard

namespace ConstructionData

variable {ι n : Type*} (D : ConstructionData ι n)

/-! ### Thresholds and lengths -/

/-- **The collar threshold** `δ^♭ = δ/(4Θ₁)` at the coupling `g` (YM3_main.tex II-1-11, L33553:
`δ_j^♭ = δ_j/(4Θ₁)`), `δ = fluctuationThreshold A₀ A₁ 𝔭₀ g` (L33552). It is the threshold of the
narrower bond test `χ_b^0` (L33727) and of the collar tier (L46268–46270). -/
noncomputable def collarThreshold (g : ℝ) : ℝ :=
  fluctuationThreshold D.A₀ D.A₁ D.p₀ g / (4 * D.Θ₁)

/-- The collar threshold is positive with the fluctuation threshold (`Θ₁ ≥ 1`). -/
theorem collarThreshold_pos {g : ℝ} (h : 0 < fluctuationThreshold D.A₀ D.A₁ D.p₀ g) :
    0 < D.collarThreshold g :=
  div_pos h (by linarith [D.one_le_Θ₁])

/-- **The collar threshold is at most a quarter of the fluctuation threshold** (`Θ₁ ≥ 1`). -/
theorem collarThreshold_le {g : ℝ} (h : 0 ≤ fluctuationThreshold D.A₀ D.A₁ D.p₀ g) :
    D.collarThreshold g ≤ fluctuationThreshold D.A₀ D.A₁ D.p₀ g / 4 :=
  div_le_div_of_nonneg_left h (by norm_num) (by linarith [D.one_le_Θ₁])

/-- **The cell length** `Ř_j = R(x̌_j)` of a coupling sequence (YM3_main.tex L33557). -/
noncomputable def cellLength (x : ℕ → ℝ) (j : ℕ) : ℕ :=
  D.lengthR D.L (prefixMin x j)

/-! ### The partitions -/

/-- **The coarse partition** `𝒫_t` of step `t` of the bare torus `(ℤ/n)^ι` (YM3_main.tex
L33573–33574): cubes of side `W_t = L M Ř_t` in level-`(t - 1)` units, `M Ř_t L^t` in bare units
(`physicalCell` at the cell parameter `Ř`). Coarse regions of step `t` are sets of its cells. -/
noncomputable def coarseCell (x : ℕ → ℝ) (n t : ℕ) :
    (ι → ZMod n) → (ι → ZMod (cubeCount n (D.M * D.cellLength x t) D.L t)) :=
  physicalCell n D.M D.L (D.cellLength x) t

/-- **The density cubes of level `j`** of the bare torus (YM3_main.tex L33578–33580): side
`L M₂ Ř_j` in level-`j` units, `M₂ Ř_j L^{j+1}` in bare units. The test cubes of step `t` (side
`L² M₂ Ř_t` in level-`(t - 1)` units) are the density cubes of level `t` (L33575–33576). -/
noncomputable def densityCube (x : ℕ → ℝ) (n j : ℕ) :
    (ι → ZMod n) → (ι → ZMod (cubeCount n (D.L * D.M₂ * D.cellLength x j) D.L j)) :=
  physicalCell n (D.L * D.M₂) D.L (D.cellLength x) j

/-- **The layer cubes of level `j`** (YM3_main.tex L33576–33579): side `M₂ Ř_j` in level-`j`
units, `M₂ Ř_j L^j` in bare units; the enlargements of the density cubes of level `j` add layers
of these cubes. -/
noncomputable def densityLayer (x : ℕ → ℝ) (n j : ℕ) :
    (ι → ZMod n) → (ι → ZMod (cubeCount n (D.M₂ * D.cellLength x j) D.L j)) :=
  physicalCell n D.M₂ D.L (D.cellLength x) j

/-- **The enlargement `□^{∼a}` of a density cube** of level `j` (YM3_main.tex L33576–33579), as a
set of sites of the bare torus: the sites whose layer cube lies within `a` layers of a layer cube
of `□`. -/
noncomputable def densityNbhd (x : ℕ → ℝ) (n j a : ℕ)
    (c : ι → ZMod (cubeCount n (D.L * D.M₂ * D.cellLength x j) D.L j)) : Set (ι → ZMod n) :=
  D.densityLayer x n j ⁻¹' cubeNbhd a (D.densityLayer x n j '' (D.densityCube x n j ⁻¹' {c}))

/-- **A density cube lies in its enlargements.** -/
theorem preimage_densityCube_subset_densityNbhd (x : ℕ → ℝ) (n j a : ℕ)
    (c : ι → ZMod (cubeCount n (D.L * D.M₂ * D.cellLength x j) D.L j)) :
    D.densityCube x n j ⁻¹' {c} ⊆ D.densityNbhd x n j a c :=
  fun y hy ↦ subset_cubeNbhd a _ ⟨y, hy, rfl⟩

/-- **The enlargements increase with the number of layers.** -/
theorem densityNbhd_mono (x : ℕ → ℝ) (n j : ℕ) {a b : ℕ} (hab : a ≤ b)
    (c : ι → ZMod (cubeCount n (D.L * D.M₂ * D.cellLength x j) D.L j)) :
    D.densityNbhd x n j a c ⊆ D.densityNbhd x n j b c :=
  Set.preimage_mono (cubeNbhd_mono_left hab _)

/-! ### The history partitions are standard -/

/-- The exponent `log_L Ř_j` of the cell length (`Ř_j = L^{log_L Ř_j}`, `lengthR`). -/
noncomputable def cellExponent (x : ℕ → ℝ) (j : ℕ) : ℕ :=
  Nat.clog D.L ⌈Real.log (prefixMin x j) ^ D.r⌉₊

theorem cellLength_eq_pow (x : ℕ → ℝ) (j : ℕ) : D.cellLength x j = D.L ^ D.cellExponent x j :=
  rfl

/-- The bare side `M Ř_t L^t` of the coarse partition `𝒫_t` is a power of `L`. -/
theorem coarseSide_eq_pow (x : ℕ → ℝ) (t : ℕ) :
    D.M * D.cellLength x t * D.L ^ t = D.L ^ (D.m' + D.cellExponent x t + t) := by
  rw [M_eq, cellLength_eq_pow]
  ring

/-- The bare side `L M₂ Ř_j L^j` of the density cubes of level `j` is a power of `L`. -/
theorem densitySide_eq_pow (x : ℕ → ℝ) (j : ℕ) :
    D.L * D.M₂ * D.cellLength x j * D.L ^ j =
      D.L ^ (1 + (2 + D.m₁') + D.cellExponent x j + j) := by
  rw [M₂_eq, cellLength_eq_pow]
  ring

/-- The bare side `M₂ Ř_j L^j` of the layer cubes of level `j` is a power of `L`. -/
theorem layerSide_eq_pow (x : ℕ → ℝ) (j : ℕ) :
    D.M₂ * D.cellLength x j * D.L ^ j = D.L ^ ((2 + D.m₁') + D.cellExponent x j + j) := by
  rw [M₂_eq, cellLength_eq_pow]
  ring

/-- **The coarse partition `𝒫_t` is standard** (L33580–33582, L13710–13711): at the bare point
`y + τ_A` its cell is the cell of `y` in the standard partition `π[M Ř_t L^t]`, translated
(`cubeIndex_add_half_pow`; `M Ř_t L^t ∣ n`, odd `L`, `A` at least the exponent of the side). -/
theorem coarseCell_add_half_pow (hL : Odd D.L) (x : ℕ → ℝ) {n' t A : ℕ} [NeZero n']
    (hA : D.m' + D.cellExponent x t + t ≤ A) (hn : D.M * D.cellLength x t * D.L ^ t ∣ n')
    (y : ι → ZMod n') :
    D.coarseCell x n' t (y + fun _ ↦ ((D.L ^ A / 2 : ℕ) : ZMod n')) =
      standardCubeIndex (D.M * D.cellLength x t * D.L ^ t) _ y +
        fun _ ↦ ((D.L ^ (A - (D.m' + D.cellExponent x t + t)) / 2 : ℕ) : ZMod _) := by
  have hm : n' = D.L ^ (D.m' + D.cellExponent x t + t) *
      cubeCount n' (D.M * D.cellLength x t) D.L t := by
    rw [cubeCount, ← coarseSide_eq_pow, Nat.mul_div_cancel' hn]
  simp only [coarseCell, physicalCell]
  rw [coarseSide_eq_pow]
  exact cubeIndex_add_half_pow hL hA hm y

/-- **The density cubes are standard** (L33578–33582): at `y + τ_A` the density cube of level `j`
is the cube of `y` in `π[L M₂ Ř_j L^j]`, translated. -/
theorem densityCube_add_half_pow (hL : Odd D.L) (x : ℕ → ℝ) {n' j A : ℕ} [NeZero n']
    (hA : 1 + (2 + D.m₁') + D.cellExponent x j + j ≤ A)
    (hn : D.L * D.M₂ * D.cellLength x j * D.L ^ j ∣ n') (y : ι → ZMod n') :
    D.densityCube x n' j (y + fun _ ↦ ((D.L ^ A / 2 : ℕ) : ZMod n')) =
      standardCubeIndex (D.L * D.M₂ * D.cellLength x j * D.L ^ j) _ y +
        fun _ ↦ ((D.L ^ (A - (1 + (2 + D.m₁') + D.cellExponent x j + j)) / 2 : ℕ) : ZMod _) := by
  have hm : n' = D.L ^ (1 + (2 + D.m₁') + D.cellExponent x j + j) *
      cubeCount n' (D.L * D.M₂ * D.cellLength x j) D.L j := by
    rw [cubeCount, ← densitySide_eq_pow, Nat.mul_div_cancel' hn]
  simp only [densityCube, physicalCell]
  rw [densitySide_eq_pow]
  exact cubeIndex_add_half_pow hL hA hm y

/-- **The layer cubes are standard** (L33576–33579): at `y + τ_A` the layer cube of level `j` is
the cube of `y` in `π[M₂ Ř_j L^j]`, translated. -/
theorem densityLayer_add_half_pow (hL : Odd D.L) (x : ℕ → ℝ) {n' j A : ℕ} [NeZero n']
    (hA : (2 + D.m₁') + D.cellExponent x j + j ≤ A)
    (hn : D.M₂ * D.cellLength x j * D.L ^ j ∣ n') (y : ι → ZMod n') :
    D.densityLayer x n' j (y + fun _ ↦ ((D.L ^ A / 2 : ℕ) : ZMod n')) =
      standardCubeIndex (D.M₂ * D.cellLength x j * D.L ^ j) _ y +
        fun _ ↦ ((D.L ^ (A - ((2 + D.m₁') + D.cellExponent x j + j)) / 2 : ℕ) : ZMod _) := by
  have hm : n' = D.L ^ ((2 + D.m₁') + D.cellExponent x j + j) *
      cubeCount n' (D.M₂ * D.cellLength x j) D.L j := by
    rw [cubeCount, ← layerSide_eq_pow, Nat.mul_div_cancel' hn]
  simp only [densityLayer, physicalCell]
  rw [layerSide_eq_pow]
  exact cubeIndex_add_half_pow hL hA hm y

end ConstructionData

end LargeField

end LatticeGauge
