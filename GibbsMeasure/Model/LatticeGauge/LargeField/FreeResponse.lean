/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.BlockAverage
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface

/-!
# The free Landau response on the infinite fine lattice

`YM3/YM3_main.tex` @5d883a6 (YM3), §"The quadratic coefficient of the local output",
L42624–42669 (and the uniqueness argument L42813–42870). Lengths are measured at level `j`: the
coarse lattice `ℤ^ι` has spacing one, the fine lattice spacing `ξ = L^{-j}` (`levelSpacing L j`);
a fine site or bond is indexed by its integer fine coordinates (a fine bond and a coarse bond have
the same Lean type `LatticeLink (ι → ℤ) ι`, read at their own scales). The block `B^j(y)` of a
coarse site `y` is the set of fine sites `L^j y + m`, `m ∈ blockOffsets (L^j)` (centred for odd
`L`).

* `fineGradient`, `fineDivergence`, `fineLaplacian`, `fineCurl`, `fineCurlTranspose`: YM3's site
  gradient `d = ∇^ξ`, its transpose `d*` (L19260–19265 at the flat field), `Δ = d* d`, the fine
  curl `D` ((I-2-4) at the flat field) and its transpose `Dᵀ` ((I-2-5) at the flat field), all at
  the spacing `ξ`;
* `straightAverage`, `scalarAverage`: the straight averages `Q` and `Q'` (L42640–42643, `L^{-3j}`
  read as `L^{-dj}`, `d = card ι`, the block size; equal at the source's `d = 3`);
  `straightAverage_fineGradient`: the printed identity `Q d = ∂ Q'` (L42645);
* `straightAverageTranspose`: the explicit formula of `Qᵀ` for the fine weight `ξ³` and the coarse
  weight `1` (L42644), through the block partition of the fine sites (`intBlockIndex`);
  `tsum_straightAverage_mul`: its pairing identity `∑_c (Q h)(c) ω(c) = ξ³ ∑_b h(b) (Qᵀ ω)(b)`
  for finitely supported `h`, through the reindexing `straightPathEquiv` of the straight paths;
* `IsFreeResponseColumn L j c h ω`: `(h, ω)` solves (I-82-31) on the infinite lattice,
  `Dᵀ D h = Qᵀ ω`, `Q h = δ_c`, `(d* h, Δ χ)_ξ = 0` for every `χ` supported in one fine block with
  zero sum there, and `h` decays exponentially (the class of the uniqueness argument,
  L42833–42851); at the scalar source `Y = 1` (the coefficients are scalar in colour, L42859–42860);
* `freeResponseKernel L j c b`: the real kernel `𝔨^c(b)` (II-56-6), the unique such column;
  `freeResponseInfinite D j B`: `(H^{[j]} B)(b) = ∑_{c>0} 𝔨^c(b) B(c)` (II-56-6, rs113 §9 Lane B
  export), with its domain `freeResponseDefined`.

Witness: on a lattice without directions the column exists and is unique and the response is
defined (`existsUnique_isFreeResponseColumn_of_isEmpty`, `freeResponseDefined_of_isEmpty`).

NOT here (owed, lgt Divergences YM3-FREE-RESPONSE): the existence and uniqueness of the column at
`ι = Fin 3` (YM3 L42800–42860, from (I-93-47) and the positivity of `DᵀD + dRd* + QᵀaQ`), the
bounds (II-56-6) and the summability of the response; the identification of the matrix column
`h_{c,Y}` with `𝔨^c Y`; the periodization (eq:coefficient-response-periodization).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The fine operators at the flat field -/

section Operators

variable (L j : ℕ)

/-- **The fine site gradient** `d = ∇^ξ` at level `j` (YM3 L42638, L19260–19262 at the flat
field): `(dφ)(⟨x, μ⟩) = ξ⁻¹ (φ(x + e_μ) - φ(x))`, `ξ = L^{-j}`. -/
noncomputable def fineGradient (φ : (ι → ℤ) → ℝ) (b : LatticeLink (ι → ℤ) ι) : ℝ :=
  (levelSpacing L j)⁻¹ * Abelian.gradient (Pi.single · 1) φ b

/-- **The transpose of the fine gradient** `d* = Dᵀ` on one-forms (YM3 L19262–19265 at the flat
field): `(d* h)(x) = ξ⁻¹ ∑_μ (h(⟨x - e_μ, μ⟩) - h(⟨x, μ⟩))`. -/
noncomputable def fineDivergence (h : LatticeLink (ι → ℤ) ι → ℝ) (x : ι → ℤ) : ℝ :=
  (levelSpacing L j)⁻¹ * ∑ μ, (h ⟨x - Pi.single μ 1, μ⟩ - h ⟨x, μ⟩)

/-- **The fine Laplacian** `Δ = d* d` (YM3 L42638). -/
noncomputable def fineLaplacian (φ : (ι → ℤ) → ℝ) (x : ι → ℤ) : ℝ :=
  fineDivergence L j (fineGradient L j φ) x

/-- **The fine curl** `D` ((I-2-4) at the flat field, YM3 L2871–2874): on the plaquette
`p_{μν}(x)`, `μ < ν`, `ξ⁻¹ (h(b₁) + h(b₂) - h(b₃) - h(b₄))`. -/
noncomputable def fineCurl (h : LatticeLink (ι → ℤ) ι → ℝ) (p : LatticePlaquette (ι → ℤ) ι) :
    ℝ :=
  (levelSpacing L j)⁻¹ * Abelian.curl (Pi.single · 1) h p

/-- **The transpose of the fine curl** `Dᵀ` ((I-2-5) at the flat field, YM3 L2877–2882):
`(Dᵀ F)_μ(x) = ξ⁻¹ ∑_{ν ≠ μ} (F_{μν}(x) - F_{μν}(x - e_ν))`, `F_{μν} = -F_{νμ}`, `F_{μν}` for
`μ < ν` the value on the plaquette `p_{μν}`. -/
noncomputable def fineCurlTranspose (F : LatticePlaquette (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) : ℝ :=
  (levelSpacing L j)⁻¹ * ∑ ν, if h : b.dir < ν then
      F ⟨b.site, b.dir, ν, h⟩ - F ⟨b.site - Pi.single ν 1, b.dir, ν, h⟩
    else if h' : ν < b.dir then
      F ⟨b.site - Pi.single ν 1, ν, b.dir, h'⟩ - F ⟨b.site, ν, b.dir, h'⟩
    else 0

/-- **The straight average** `Q` (YM3 L42640–42641) on the coarse bond `c = ⟨y, μ⟩`:
`ξ L^{-dj} ∑_{x ∈ B^j(y)} ∑_{b ∈ [x, x + L^j e_μ]} h(b)`, the inner sum over the `L^j` fine bonds
of the straight path. -/
noncomputable def straightAverage (h : LatticeLink (ι → ℤ) ι → ℝ) (c : LatticeLink (ι → ℤ) ι) :
    ℝ :=
  levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ *
    ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), ∑ k ∈ range (L ^ j),
      h ⟨((L ^ j : ℕ) : ℤ) • c.site + m + (k : ℤ) • Pi.single c.dir 1, c.dir⟩

/-- **The scalar average** `Q'` (YM3 L42642–42643): `L^{-dj} ∑_{x ∈ B^j(y)} φ(x)`. -/
noncomputable def scalarAverage (φ : (ι → ℤ) → ℝ) (y : ι → ℤ) : ℝ :=
  ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ *
    ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), φ (((L ^ j : ℕ) : ℤ) • y + m)

/-- The coarse site whose block `B^j` contains the fine site `x`, for blocks of side `S`
(`x - S y ∈ blockOffsets S`): `y_μ = ⌊(x_μ + ⌊S/2⌋) / S⌋`. -/
def intBlockIndex (S : ℕ) (x : ι → ℤ) : ι → ℤ :=
  fun μ ↦ (x μ + (S / 2 : ℕ)) / S

/-- **The transpose of the straight average** `Qᵀ` for the fine weight `ξ³` and the coarse weight
`1` (YM3 L42644): `(Qᵀ ω)(⟨u, μ⟩) = ξ⁻³ ξ L^{-dj} ∑_{0 ≤ k < L^j} ω(⟨y_k, μ⟩)`, `y_k` the coarse
site whose block contains `u - k e_μ` (the fine bond `⟨u, μ⟩` lies on the straight path of
`⟨y, μ⟩` from `x ∈ B^j(y)` exactly when `x = u - k e_μ`, `0 ≤ k < L^j`); the pairing identity is
`tsum_straightAverage_mul`. -/
noncomputable def straightAverageTranspose (ω : LatticeLink (ι → ℤ) ι → ℝ)
    (b : LatticeLink (ι → ℤ) ι) : ℝ :=
  (levelSpacing L j ^ 3)⁻¹ * (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) *
    ∑ k ∈ range (L ^ j),
      ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1), b.dir⟩

/-- **`Q d = ∂ Q'`** (YM3 L42645): the straight average of a fine gradient is the coarse gradient
of the scalar average (the straight path sums telescope). -/
theorem straightAverage_fineGradient [NeZero L] (φ : (ι → ℤ) → ℝ) (c : LatticeLink (ι → ℤ) ι) :
    straightAverage L j (fineGradient L j φ) c =
      scalarAverage L j φ (c.site + Pi.single c.dir 1) - scalarAverage L j φ c.site := by
  have hξ : levelSpacing L j ≠ 0 := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j).ne'
  have htel (m : ι → ℤ) :
      ∑ k ∈ range (L ^ j), Abelian.gradient (Pi.single · 1) φ
          ⟨((L ^ j : ℕ) : ℤ) • c.site + m + (k : ℤ) • Pi.single c.dir 1, c.dir⟩ =
        φ (((L ^ j : ℕ) : ℤ) • (c.site + Pi.single c.dir 1) + m) -
          φ (((L ^ j : ℕ) : ℤ) • c.site + m) := by
    set f : ℕ → ℝ := fun k ↦
      φ (((L ^ j : ℕ) : ℤ) • c.site + m + (k : ℤ) • Pi.single c.dir 1) with hf
    have hk (k : ℕ) : Abelian.gradient (Pi.single · 1) φ
        ⟨((L ^ j : ℕ) : ℤ) • c.site + m + (k : ℤ) • Pi.single c.dir 1, c.dir⟩ =
          f (k + 1) - f k := by
      simp only [Abelian.gradient_apply, LatticeLink.target, hf]
      congr 2
      push_cast
      rw [add_smul, one_smul]
      abel
    rw [Finset.sum_congr rfl fun k _ ↦ hk k, Finset.sum_range_sub]
    simp only [hf]
    congr 1
    · congr 1
      rw [smul_add]
      abel
    · simp
  simp only [straightAverage, fineGradient, scalarAverage, ← Finset.mul_sum, htel,
    Finset.sum_sub_distrib]
  field_simp

/-- **`intBlockIndex` inverts the block decomposition**: the site `S y + m`, `m` a block offset,
lies in the block of `y`. -/
theorem intBlockIndex_smul_add {S : ℕ} (hS : 0 < S) (y m : ι → ℤ)
    (hm : m ∈ (blockOffsets S : Finset (ι → ℤ))) : intBlockIndex S ((S : ℤ) • y + m) = y := by
  funext μ
  have h := mem_blockOffsets.1 hm μ
  have hS' : (S : ℤ) ≠ 0 := by exact_mod_cast hS.ne'
  simp only [intBlockIndex, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (S : ℤ) * y μ + m μ + ((S / 2 : ℕ) : ℤ) =
      (m μ + ((S / 2 : ℕ) : ℤ)) + (S : ℤ) * y μ by ring,
    Int.add_mul_ediv_left _ _ hS', Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]

/-- **Every fine site lies in the block of its `intBlockIndex`**: `x - S · intBlockIndex S x` is a
block offset. -/
theorem sub_smul_intBlockIndex_mem {S : ℕ} (hS : 0 < S) (x : ι → ℤ) :
    x - (S : ℤ) • intBlockIndex S x ∈ (blockOffsets S : Finset (ι → ℤ)) := by
  refine mem_blockOffsets.2 fun μ ↦ ?_
  have hS' : (0 : ℤ) < S := by exact_mod_cast hS
  have h1 := Int.emod_nonneg (x μ + ((S / 2 : ℕ) : ℤ)) hS'.ne'
  have h2 := Int.emod_lt_of_pos (x μ + ((S / 2 : ℕ) : ℤ)) hS'
  have h3 := Int.emod_add_mul_ediv (x μ + ((S / 2 : ℕ) : ℤ)) S
  simp only [intBlockIndex, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  constructor <;> linarith

/-- **The fine bonds of the straight paths**: `(c, m, k) ↦ (⟨S c + m + k e_μ, μ⟩, k)` (`μ` the
direction of `c`, `m` a block offset, `0 ≤ k < S`) is a bijection onto the pairs of a fine bond
and a step `k`; its inverse reads `c` and `m` from the block of the site `u - k e_μ`. -/
def straightPathEquiv {S : ℕ} (hS : 0 < S) :
    LatticeLink (ι → ℤ) ι × ↥(blockOffsets S : Finset (ι → ℤ)) × Fin S ≃
      LatticeLink (ι → ℤ) ι × Fin S where
  toFun p := (⟨(S : ℤ) • p.1.site + p.2.1.1 + ((p.2.2 : ℕ) : ℤ) • Pi.single p.1.dir 1, p.1.dir⟩,
    p.2.2)
  invFun q := (⟨intBlockIndex S (q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1), q.1.dir⟩,
    ⟨q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1 -
      (S : ℤ) • intBlockIndex S (q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1),
      sub_smul_intBlockIndex_mem hS _⟩, q.2)
  left_inv := by
    rintro ⟨⟨y, μ⟩, ⟨m, hm⟩, k⟩
    simp only [add_sub_cancel_right, intBlockIndex_smul_add hS y m hm, add_sub_cancel_left]
  right_inv := by
    rintro ⟨⟨x, μ⟩, k⟩
    simp only [Prod.mk.injEq, and_true]
    congr 1
    abel

/-- The coarse-bond summand of the straight-average pairing as a sum over the straight paths of
`c` (`straightPathEquiv`), for the summand `G (b, k) = h(b) ω(⟨y_k, μ⟩)`. -/
theorem straightAverage_mul_eq_tsum_straightPathEquiv [NeZero L] (hS : 0 < L ^ j)
    (G : LatticeLink (ι → ℤ) ι × Fin (L ^ j) → ℝ) (h ω : LatticeLink (ι → ℤ) ι → ℝ)
    (hG : G = fun q ↦ h q.1 *
      ω ⟨intBlockIndex (L ^ j) (q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1), q.1.dir⟩)
    (c : LatticeLink (ι → ℤ) ι) :
    straightAverage L j h c * ω c = levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ *
      ∑' q, (G ∘ straightPathEquiv (ι := ι) hS) (c, q) := by
  rw [tsum_fintype, Fintype.sum_prod_type, straightAverage, mul_assoc, Finset.sum_mul,
    ← Finset.sum_coe_sort (blockOffsets (L ^ j))]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hG, Function.comp_apply]
  simp only [straightPathEquiv, Equiv.coe_fn_mk, add_sub_cancel_right,
    intBlockIndex_smul_add hS c.site m.1 m.2]

/-- **The pairing identity of `Qᵀ`** (YM3 L42644): for a finitely supported fine field `h`,
`∑_c (Q h)(c) ω(c) = ξ³ ∑_b h(b) (Qᵀ ω)(b)`, the coarse weight `1` and the fine weight `ξ³`. -/
theorem tsum_straightAverage_mul [NeZero L] (h ω : LatticeLink (ι → ℤ) ι → ℝ)
    (hh : (Function.support h).Finite) :
    ∑' c, straightAverage L j h c * ω c =
      levelSpacing L j ^ 3 * ∑' b, h b * straightAverageTranspose L j ω b := by
  have hS : 0 < L ^ j := pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j
  have hξ : levelSpacing L j ≠ 0 := (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) j).ne'
  obtain ⟨G, hG⟩ : ∃ G : LatticeLink (ι → ℤ) ι × Fin (L ^ j) → ℝ, G = fun q ↦ h q.1 *
      ω ⟨intBlockIndex (L ^ j) (q.1.site - ((q.2 : ℕ) : ℤ) • Pi.single q.1.dir 1), q.1.dir⟩ :=
    ⟨_, rfl⟩
  have hGs : Summable G := by
    refine summable_of_hasFiniteSupport ((hh.prod (Set.finite_univ (α := Fin (L ^ j)))).subset ?_)
    intro q hq
    exact ⟨fun h0 ↦ hq (by rw [hG]; simp [h0]), trivial⟩
  have hFs : Summable (G ∘ straightPathEquiv (ι := ι) hS) :=
    (straightPathEquiv (ι := ι) hS).summable_iff.2 hGs
  have h1 : ∑' c, straightAverage L j h c * ω c =
      levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ *
        ∑' c, ∑' q, (G ∘ straightPathEquiv (ι := ι) hS) (c, q) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun c ↦ straightAverage_mul_eq_tsum_straightPathEquiv L j hS G h ω hG c
  have h2 : ∑' c, ∑' q, (G ∘ straightPathEquiv (ι := ι) hS) (c, q) =
      ∑' b, ∑' k, G (b, k) := by
    have hT : ∑' p, (G ∘ straightPathEquiv (ι := ι) hS) p = ∑' q, G q :=
      (straightPathEquiv (ι := ι) hS).tsum_eq G
    rw [← hFs.tsum_prod' fun c ↦ hFs.comp_injective (Prod.mk_right_injective c), hT]
    exact hGs.tsum_prod' fun b ↦ hGs.comp_injective (Prod.mk_right_injective b)
  have key (x y : ℝ) : levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ * (x * y) =
      levelSpacing L j ^ 3 * (x * ((levelSpacing L j ^ 3)⁻¹ *
        (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) * y)) := by
    rw [show levelSpacing L j ^ 3 * (x * ((levelSpacing L j ^ 3)⁻¹ *
        (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹) * y)) =
        levelSpacing L j ^ 3 * (levelSpacing L j ^ 3)⁻¹ *
          (levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ * (x * y)) by ring,
      mul_inv_cancel₀ (pow_ne_zero 3 hξ), one_mul]
  have h3 (b : LatticeLink (ι → ℤ) ι) :
      levelSpacing L j * ((L : ℝ) ^ (j * Fintype.card ι))⁻¹ * ∑' k, G (b, k) =
        levelSpacing L j ^ 3 * (h b * straightAverageTranspose L j ω b) := by
    have hk : ∑ k : Fin (L ^ j), G (b, k) = ∑ k ∈ range (L ^ j), h b *
        ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1), b.dir⟩ := by
      rw [hG]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ h b *
        ω ⟨intBlockIndex (L ^ j) (b.site - (k : ℤ) • Pi.single b.dir 1), b.dir⟩) (L ^ j)
    rw [tsum_fintype, hk, straightAverageTranspose]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ key _ _
  rw [h1, h2, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr h3

end Operators

/-! ### The column and the response -/

section Response

variable (L j : ℕ)

/-- **The free Landau response column at the scalar source** (YM3 (I-82-31) on the infinite
lattice, L42652–42656; the class of the uniqueness argument, L42833–42851) for the coarse bond
`c`: `h` decays exponentially, `Dᵀ D h = Qᵀ ω`, `Q h = δ_c`, and `(d* h, Δ χ)_ξ = 0` (weight
`ξ³`) for every `χ` supported in one fine block `B^j(y)` with zero sum there. The source column
at `Y` is `h Y` (the coefficients are scalar in colour, L42859–42860). -/
def IsFreeResponseColumn (c : LatticeLink (ι → ℤ) ι) (h ω : LatticeLink (ι → ℤ) ι → ℝ) : Prop :=
  (∃ C δ : ℝ, 0 < δ ∧ ∀ b : LatticeLink (ι → ℤ) ι, |h b| ≤ C * Real.exp (-δ * ‖b.site‖)) ∧
    (∀ b, fineCurlTranspose L j (fineCurl L j h) b = straightAverageTranspose L j ω b) ∧
    (∀ c', straightAverage L j h c' = if c' = c then 1 else 0) ∧
    ∀ (y : ι → ℤ) (χ : (ι → ℤ) → ℝ),
      (∀ x, χ x ≠ 0 → x - ((L ^ j : ℕ) : ℤ) • y ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ))) →
      ∑ m ∈ (blockOffsets (L ^ j) : Finset (ι → ℤ)), χ (((L ^ j : ℕ) : ℤ) • y + m) = 0 →
        levelSpacing L j ^ 3 * ∑' x, fineDivergence L j h x * fineLaplacian L j χ x = 0

open Classical in
/-- **The real kernel** `𝔨^c(b)` of the infinite free response (YM3 (II-56-6), L42660–42669):
the value at the fine bond `b` of the unique column of `c` (`IsFreeResponseColumn`), `0` when
the column is not unique. -/
noncomputable def freeResponseKernel (c b : LatticeLink (ι → ℤ) ι) : ℝ :=
  if hc : ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2 then hc.exists.choose.1 b else 0

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The domain of the infinite free response** at the coarse field `B`: every column exists
and is unique, and the sum `∑_c 𝔨^c(b) B(c)` is summable at every fine bond. -/
def freeResponseDefined (B : LatticeLink (ι → ℤ) ι → tracelessSubmodule n) : Prop :=
  (∀ c, ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2) ∧
    ∀ b, Summable fun c ↦ freeResponseKernel L j c b • B c

/-- **The infinite free Landau response** `H^{[j]}` (YM3 (II-56-6), L42660–42669; rs113 §9
Lane B export) of a coarse field `B` of traceless matrices: `(H^{[j]} B)(b) = ∑_{c>0} 𝔨^c(b) B(c)`
at the blocking factor `D.L`. A total `tsum`; the source value on `freeResponseDefined`. -/
noncomputable def freeResponseInfinite (D : ConstructionData ι n) (j : ℕ)
    (B : LatticeLink (ι → ℤ) ι → tracelessSubmodule n) :
    LatticeLink (ι → ℤ) ι → tracelessSubmodule n :=
  fun b ↦ ∑' c, freeResponseKernel D.L j c b • B c

/-- **Witness of the column**: on a lattice without directions (no bonds) the column exists and
is unique. -/
theorem existsUnique_isFreeResponseColumn_of_isEmpty [IsEmpty ι]
    (c : LatticeLink (ι → ℤ) ι) :
    ∃! hω : (LatticeLink (ι → ℤ) ι → ℝ) × (LatticeLink (ι → ℤ) ι → ℝ),
      IsFreeResponseColumn L j c hω.1 hω.2 := by
  have hl : IsEmpty (LatticeLink (ι → ℤ) ι) := ⟨fun l ↦ isEmptyElim l.dir⟩
  refine ⟨(0, 0), ⟨⟨0, 1, one_pos, fun b ↦ isEmptyElim b⟩, fun b ↦ isEmptyElim b,
    fun c' ↦ isEmptyElim c', fun y χ _ _ ↦ ?_⟩, fun hω _ ↦ Prod.ext ?_ ?_⟩
  · simp [fineDivergence]
  · funext b
    exact isEmptyElim b
  · funext b
    exact isEmptyElim b

omit [DecidableEq n] in
/-- **Witness of the domain of the response**: on a lattice without directions. -/
theorem freeResponseDefined_of_isEmpty [IsEmpty ι]
    (B : LatticeLink (ι → ℤ) ι → tracelessSubmodule n) : freeResponseDefined L j B := by
  have hl : IsEmpty (LatticeLink (ι → ℤ) ι) := ⟨fun l ↦ isEmptyElim l.dir⟩
  exact ⟨fun c ↦ existsUnique_isFreeResponseColumn_of_isEmpty L j c, fun b ↦ isEmptyElim b⟩

end Response

end LatticeGauge.LargeField
