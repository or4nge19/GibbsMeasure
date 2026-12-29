/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineBlockGaussian
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineIterate

/-!
# The downward photon tower

Above the terminal torus `(ℤ/N)^ι`, `k` straight-line block steps of odd side `L` lead to the fine
torus `(ℤ/L^k N)^ι`. A terminal field `A` and one fluctuation field `ζᵢ` on the links of each unit
torus `(ℤ/L^{i+1} N)^ι` (`TowerFluct`; `i = 0` is the top step) determine the fine field by the
downward recursion of [TP1] `eq:term-downward-recursion`,

  `A_k = A`, `A_j = A^min_j (A_{j+1}) + Sq_j ζ_j`  (`towerField`),

with the block minimiser `blockMinimizer` and the fluctuation map `sliceSqrt` of one block step.

* `towerField_add`, `towerField_smul`, `towerField_zero`: the tower is linear in its data.
* `iterLineAverage_towerField`: `Q_k` of the tower is the terminal field.
* `sum_sq_curl_towerField` (**the exact energy identity**, [TP1] `eq:term-tower-energy`):
  `‖curl A_0‖² = ‖curl H_k A‖² + ∑ᵢ ‖Pᵢ ζᵢ‖²` (`towerEnergy`), from the one-step decomposition
  `dotProduct_blockMinimizer_add_sliceSqrt`.
* `IsTowerGauge`: the fine fields whose block fields satisfy the averaged axial gauge `τ = 0` at
  every level below the top (`Ax_k` of [TP1] §3.1); `isTowerGauge_towerField` and
  `exists_eq_towerField` (**the tower is onto `Ax_k`**): every such field is the tower of its
  terminal field `Q_k A_0` and some fluctuations (`exists_sliceSqrt_mulVec_eq`: `Sq` maps onto the
  slice `{Q Z = 0, τ Z = 0}`).
* `exists_isTowerGauge_sub_gradient`: every fine field is gauge equivalent, by a potential of zero
  `k`-step average, to a field of `Ax_k`.

## References

* [TP1] *Terminal measure and pressure* (`QED3/Submanuscripts/Terminal measure and pressure
  (TP1)/TPM1.tex`), §3.1, `eq:term-downward-recursion`, Proposition 3.1 `prop:term-photon-tower`.
* MBM1 (QED3, Maxwell block analysis), §3.2–3.4: the one-step minimiser and fluctuation map.
-/

@[expose] public section

noncomputable section

open Matrix Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Transport lemmas -/

section Transport

omit [Fintype ι] [LinearOrder ι] in
theorem linkTransport_linkTransport_symm {M M' : ℕ} (h : M = M')
    (A : LatticeLink (ι → ZMod M') ι → ℝ) : linkTransport h (linkTransport h.symm A) = A := by
  subst h
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem linkTransport_symm_linkTransport {M M' : ℕ} (h : M = M')
    (A : LatticeLink (ι → ZMod M) ι → ℝ) : linkTransport h.symm (linkTransport h A) = A := by
  subst h
  rfl

variable {L : ℕ} [NeZero L]

omit [LinearOrder ι] in
/-- The projection energy `‖P x‖²` does not depend on the labelling of the torus side. -/
theorem dotProduct_sliceProjection_linkTransport [LinearOrder ι] {M M' : ℕ} [NeZero M]
    [NeZero M'] (h : M = M') (h' : L * M = L * M') (x : LatticeLink (ι → ZMod (L * M)) ι → ℝ) :
    (sliceProjection ι L M' *ᵥ linkTransport h' x) ⬝ᵥ
        (sliceProjection ι L M' *ᵥ linkTransport h' x) =
      (sliceProjection ι L M *ᵥ x) ⬝ᵥ (sliceProjection ι L M *ᵥ x) := by
  subst h
  rw [linkTransport_self]

end Transport

/-! ### The fluctuation map is onto the slice -/

section SliceOnto

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **`Sq_k` maps onto the slice** `{Q Z = 0, τ Z = 0}`. -/
theorem exists_sliceSqrt_mulVec_eq (hL : Odd L) (k : ℕ)
    {Z : LatticeLink (ι → ZMod (L * N)) ι → ℝ} (hQ : torusLineAverage L N Z = 0)
    (hτ : torusAxialAverage L N Z = 0) : ∃ ζ, sliceSqrt ι L N k *ᵥ ζ = Z := by
  obtain ⟨hc, hτw, hCw⟩ := sliceCoordinate_one_sub_centralProjection_mulVec hL hQ hτ
  set w := (1 - centralProjection ι L N) *ᵥ Z
  have hPw : sliceProjection ι L N *ᵥ w = w :=
    (sliceProjection_mulVec_eq_self_iff hL w).2 ⟨hc, hτw⟩
  set P := sliceProjection ι L N
  set A := sliceForm ι L N k
  set R := compressionInvSqrt P A
  set T := compression P A
  have hc0 := sliceCurlConstant_nonneg (L := L) (Fintype.card ι)
  have hRRT : R * R * T = 1 := compressionInvSqrt_mul_self_mul_compression
    (transpose_sliceProjection (L := L) (N := N)) (sliceProjection_mul_self hL)
    (transpose_sliceForm (L := L) (N := N) k)
    (t₀ := (sliceCurlConstant L (Fintype.card ι) + 1)⁻¹) (by positivity)
    (inv_mul_dotProduct_le_dotProduct_sliceForm_mulVec hL k)
  have hRT : R * T = T * R := (Commute.cfc_real (Commute.refl T) _).eq
  have hPT : P * T = T * P := (commute_compression (sliceProjection_mul_self hL)).eq.symm
  have hRP : R * P = P * R := commute_compressionInvSqrt (sliceProjection_mul_self hL)
  have hmat : R * P * T * R = R * T * R * P := by
    calc R * P * T * R = R * (P * T) * R := by simp only [Matrix.mul_assoc]
      _ = R * (T * P) * R := by rw [hPT]
      _ = R * T * (P * R) := by simp only [Matrix.mul_assoc]
      _ = R * T * (R * P) := by rw [hRP]
      _ = R * T * R * P := by simp only [Matrix.mul_assoc]
  have hRTR : R * T * R = 1 := by
    calc R * T * R = R * (T * R) := Matrix.mul_assoc _ _ _
      _ = R * (R * T) := by rw [hRT]
      _ = R * R * T := (Matrix.mul_assoc _ _ _).symm
      _ = 1 := hRRT
  have hroot : sliceCovarianceRoot ι L N k *ᵥ (T *ᵥ (R *ᵥ w)) = w := by
    rw [sliceCovarianceRoot, mulVec_mulVec, mulVec_mulVec]
    change (R * P * T * R) *ᵥ w = w
    rw [hmat, hRTR, Matrix.one_mul, hPw]
  set s : ℝ := ((L : ℝ) ^ k) ^ 4 / ((L : ℝ) ^ k) ^ Fintype.card ι
  have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) k
  have hs : 0 < √s := Real.sqrt_pos.2 (by positivity)
  refine ⟨(√s)⁻¹ • (T *ᵥ (R *ᵥ w)), ?_⟩
  rw [mulVec_smul, sliceSqrt, smul_mulVec, ← mulVec_mulVec, hroot, hCw, smul_smul,
    inv_mul_cancel₀ hs.ne', one_smul]

end SliceOnto

/-! ### The tower -/

section Tower

variable {L : ℕ} [NeZero L]

variable (ι L) in
/-- **The fluctuation coordinates of a `k`-level tower** above `(ℤ/N)^ι`: a field on the links of
each unit torus `(ℤ/L^{i+1} N)^ι`, `i < k`; `i = 0` is the top step. -/
abbrev TowerFluct (N k : ℕ) : Type _ :=
  ∀ i : Fin k, LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → ℝ

/-- The fluctuation of the top step, on the links of `(ℤ/L N)^ι`. -/
def TowerFluct.head {N k : ℕ} (ζ : TowerFluct ι L N (k + 1)) :
    LatticeLink (ι → ZMod (L * N)) ι → ℝ :=
  ζ 0

/-- The fluctuations below the top step, on the tower above `(ℤ/L N)^ι`. -/
def TowerFluct.tail {N k : ℕ} (ζ : TowerFluct ι L N (k + 1)) : TowerFluct ι L (L * N) k :=
  fun i ↦ linkTransport (towerSize_succ' (i + 1)) (ζ i.succ)

/-- The tower fluctuations from a top field and the fluctuations below it. -/
def TowerFluct.cons {N k : ℕ} (ζ₀ : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (ζ : TowerFluct ι L (L * N) k) : TowerFluct ι L N (k + 1) :=
  Fin.cons (α := fun i : Fin (k + 1) ↦ LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → ℝ) ζ₀
    fun i ↦ linkTransport (towerSize_succ' (i + 1)).symm (ζ i)

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
@[simp]
theorem TowerFluct.head_cons {N k : ℕ} (ζ₀ : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (ζ : TowerFluct ι L (L * N) k) : (TowerFluct.cons ζ₀ ζ).head = ζ₀ := rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
@[simp]
theorem TowerFluct.tail_cons {N k : ℕ} (ζ₀ : LatticeLink (ι → ZMod (L * N)) ι → ℝ)
    (ζ : TowerFluct ι L (L * N) k) : (TowerFluct.cons ζ₀ ζ).tail = ζ := by
  funext i
  simp only [TowerFluct.tail, TowerFluct.cons]
  exact linkTransport_linkTransport_symm _ _

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
theorem TowerFluct.head_add {N k : ℕ} (ζ ξ : TowerFluct ι L N (k + 1)) :
    (ζ + ξ).head = ζ.head + ξ.head := rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
theorem TowerFluct.head_smul {N k : ℕ} (c : ℝ) (ζ : TowerFluct ι L N (k + 1)) :
    (c • ζ).head = c • ζ.head := rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
theorem TowerFluct.head_zero {N k : ℕ} : (0 : TowerFluct ι L N (k + 1)).head = 0 := rfl

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
theorem TowerFluct.tail_add {N k : ℕ} (ζ ξ : TowerFluct ι L N (k + 1)) :
    (ζ + ξ).tail = ζ.tail + ξ.tail := by
  funext i
  simp [TowerFluct.tail]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
theorem TowerFluct.tail_smul {N k : ℕ} (c : ℝ) (ζ : TowerFluct ι L N (k + 1)) :
    (c • ζ).tail = c • ζ.tail := by
  funext i
  simp [TowerFluct.tail]

omit [Fintype ι] [LinearOrder ι] [NeZero L] in
theorem TowerFluct.tail_zero {N k : ℕ} : (0 : TowerFluct ι L N (k + 1)).tail = 0 := by
  funext i
  simp [TowerFluct.tail]

variable (ι L) in
/-- **The downward photon tower** ([TP1] `eq:term-downward-recursion`): the fine field
`A_0 = A_0^↓ (A, ζ)` of the terminal field `A` on `(ℤ/N)^ι` and the fluctuations `ζ`,
`A_k = A`, `A_j = A^min_j (A_{j+1}) + Sq_j ζ_j`. -/
def towerField : (k N : ℕ) → [NeZero N] → (LatticeLink (ι → ZMod N) ι → ℝ) →
    TowerFluct ι L N k → LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ
  | 0, _, _, A, _ => A
  | k + 1, N, _, A, ζ => linkTransport (towerSize_succ' k).symm
      (towerField k (L * N) (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ ζ.head) ζ.tail)

omit [LinearOrder ι] in
theorem towerField_zero_levels [LinearOrder ι] {N : ℕ} [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N 0) :
    towerField ι L 0 N A ζ = A := rfl

omit [LinearOrder ι] in
theorem towerField_succ [LinearOrder ι] (k : ℕ) {N : ℕ} [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N (k + 1)) :
    towerField ι L (k + 1) N A ζ = linkTransport (towerSize_succ' k).symm
      (towerField ι L k (L * N) (blockMinimizer L N k A + sliceSqrt ι L N k *ᵥ ζ.head) ζ.tail) :=
  rfl

/-- **The tower is additive.** -/
theorem towerField_add : ∀ (k N : ℕ) [NeZero N] (A B : LatticeLink (ι → ZMod N) ι → ℝ)
    (ζ ξ : TowerFluct ι L N k),
    towerField ι L k N (A + B) (ζ + ξ) = towerField ι L k N A ζ + towerField ι L k N B ξ
  | 0, _, _, _, _, _, _ => rfl
  | k + 1, N, _, A, B, ζ, ξ => by
    rw [towerField_succ, towerField_succ, towerField_succ, ← map_add, map_add,
      TowerFluct.head_add, mulVec_add, TowerFluct.tail_add, add_add_add_comm,
      towerField_add k (L * N)]

/-- **The tower is homogeneous.** -/
theorem towerField_smul : ∀ (k N : ℕ) [NeZero N] (c : ℝ) (A : LatticeLink (ι → ZMod N) ι → ℝ)
    (ζ : TowerFluct ι L N k), towerField ι L k N (c • A) (c • ζ) = c • towerField ι L k N A ζ
  | 0, _, _, _, _, _ => rfl
  | k + 1, N, _, c, A, ζ => by
    rw [towerField_succ, towerField_succ, ← map_smul, map_smul, TowerFluct.head_smul,
      mulVec_smul, TowerFluct.tail_smul, ← smul_add, towerField_smul k (L * N)]

/-- The tower of zero data is zero. -/
theorem towerField_zero (k N : ℕ) [NeZero N] :
    towerField ι L k N (0 : LatticeLink (ι → ZMod N) ι → ℝ) 0 = 0 := by
  simpa using towerField_smul (L := L) k N 0 (0 : LatticeLink (ι → ZMod N) ι → ℝ) 0

/-- **`Q_k` of the tower is its terminal field.** -/
theorem iterLineAverage_towerField (hL : Odd L) : ∀ (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N k),
    iterLineAverage L N k (towerField ι L k N A ζ) = A
  | 0, _, _, _, _ => rfl
  | k + 1, N, _, A, ζ => by
    rw [iterLineAverage_succ_eq, towerField_succ, linkTransport_linkTransport_symm,
      iterLineAverage_towerField hL k (L * N), map_add,
      (torusLineAverage_blockMinimizer k A).1, (sliceSqrt_mulVec_mem_slice hL k ζ.head).1,
      add_zero]

variable (ι L) in
/-- **The fluctuation energy** `∑ᵢ ‖Pᵢ ζᵢ‖²` of the tower, `Pᵢ` the orthogonal projection onto the
coordinate space of the `i`-th step (`sliceProjection`). -/
def towerEnergy (N k : ℕ) [NeZero N] (ζ : TowerFluct ι L N k) : ℝ :=
  ∑ i : Fin k, (sliceProjection ι L (towerSize L N i) *ᵥ ζ i) ⬝ᵥ
    (sliceProjection ι L (towerSize L N i) *ᵥ ζ i)

theorem towerEnergy_succ {N : ℕ} [NeZero N] (k : ℕ) (ζ : TowerFluct ι L N (k + 1)) :
    towerEnergy ι L N (k + 1) ζ =
      (sliceProjection ι L N *ᵥ ζ.head) ⬝ᵥ (sliceProjection ι L N *ᵥ ζ.head) +
        towerEnergy ι L (L * N) k ζ.tail := by
  rw [towerEnergy, Fin.sum_univ_succ, towerEnergy]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (dotProduct_sliceProjection_linkTransport (towerSize_succ' (N := N) i) _ _).symm

omit [LinearOrder ι] in
theorem towerEnergy_zero_fluct [LinearOrder ι] {N : ℕ} [NeZero N] (k : ℕ) :
    towerEnergy ι L N k 0 = 0 := by
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  change (sliceProjection ι L (towerSize L N i) *ᵥ 0) ⬝ᵥ
    (sliceProjection ι L (towerSize L N i) *ᵥ 0) = 0
  rw [mulVec_zero, dotProduct_zero]

theorem towerEnergy_nonneg {N : ℕ} [NeZero N] (k : ℕ) (ζ : TowerFluct ι L N k) :
    0 ≤ towerEnergy ι L N k ζ :=
  Finset.sum_nonneg fun _ _ ↦ dotProduct_self_star_nonneg _

/-- **The exact energy identity of the photon tower** ([TP1] `eq:term-tower-energy`):
`‖curl A_0^↓(A, ζ)‖² = ‖curl H_k A‖² + ∑ᵢ ‖Pᵢ ζᵢ‖²`. -/
theorem sum_sq_curl_towerField (hL : Odd L) : ∀ (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N k),
    ∑ p, curl (Pi.single · 1) (towerField ι L k N A ζ) p ^ 2 =
      ∑ p, curl (Pi.single · 1) (lineLandauMinimizer L N k A) p ^ 2 + towerEnergy ι L N k ζ
  | 0, N, _, A, ζ => by
    have h0 : towerEnergy ι L N 0 ζ = 0 := by simp [towerEnergy]
    rw [h0, add_zero, lineLandauMinimizer_zero]
    rfl
  | k + 1, N, _, A, ζ => by
    rw [towerField_succ, sum_sq_curl_linkTransport, sum_sq_curl_towerField hL k (L * N),
      towerEnergy_succ]
    have h := dotProduct_blockMinimizer_add_sliceSqrt hL k A ζ.head
    rw [dotProduct_lineCoarseForm_mulVec] at h
    simp only [← sq] at h
    rw [h]
    ring

variable (ι L) in
/-- **The tower gauge** `Ax_k` ([TP1] §3.1): the block fields of the fine field satisfy the
averaged axial gauge `τ = 0` at every level below the top. -/
def IsTowerGauge : (k N : ℕ) → [NeZero N] →
    (LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) → Prop
  | 0, _, _, _ => True
  | k + 1, N, _, A₀ =>
    torusAxialAverage L N (iterLineAverage L (L * N) k (linkTransport (towerSize_succ' k) A₀)) = 0 ∧
      IsTowerGauge k (L * N) (linkTransport (towerSize_succ' k) A₀)

/-- **The tower lies in the tower gauge.** -/
theorem isTowerGauge_towerField (hL : Odd L) : ∀ (k N : ℕ) [NeZero N]
    (A : LatticeLink (ι → ZMod N) ι → ℝ) (ζ : TowerFluct ι L N k),
    IsTowerGauge ι L k N (towerField ι L k N A ζ)
  | 0, _, _, _, _ => trivial
  | k + 1, N, _, A, ζ => by
    refine ⟨?_, ?_⟩
    · rw [towerField_succ, linkTransport_linkTransport_symm,
        iterLineAverage_towerField hL k (L * N), map_add,
        (torusLineAverage_blockMinimizer k A).2, (sliceSqrt_mulVec_mem_slice hL k ζ.head).2,
        add_zero]
    · rw [towerField_succ, linkTransport_linkTransport_symm]
      exact isTowerGauge_towerField hL k (L * N) _ _

/-- **The tower is onto the tower gauge** ([TP1] Proposition 3.1, the first bijection): every
fine field of `Ax_k` is the tower of its terminal field `Q_k A_0` and some fluctuations. -/
theorem exists_eq_towerField (hL : Odd L) : ∀ (k N : ℕ) [NeZero N]
    (A₀ : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ), IsTowerGauge ι L k N A₀ →
    ∃ ζ : TowerFluct ι L N k, A₀ = towerField ι L k N (iterLineAverage L N k A₀) ζ
  | 0, _, _, A₀, _ => ⟨fun i ↦ i.elim0, rfl⟩
  | k + 1, N, _, A₀, ⟨hτ, hY⟩ => by
    set Y := linkTransport (towerSize_succ' k) A₀
    obtain ⟨ζ', hζ'⟩ := exists_eq_towerField hL k (L * N) Y hY
    set B := iterLineAverage L (L * N) k Y
    set A := torusLineAverage L N B
    obtain ⟨hQm, hτm⟩ := torusLineAverage_blockMinimizer (L := L) k A
    obtain ⟨ζ₀, hζ₀⟩ := exists_sliceSqrt_mulVec_eq (N := N) hL k
      (Z := B - blockMinimizer L N k A) (by rw [map_sub, hQm, sub_self])
      (by rw [map_sub, hτ, hτm, sub_self])
    refine ⟨TowerFluct.cons ζ₀ ζ', ?_⟩
    have hA : iterLineAverage L N (k + 1) A₀ = A := iterLineAverage_succ_eq k A₀
    rw [hA, towerField_succ, TowerFluct.head_cons, TowerFluct.tail_cons, hζ₀, add_sub_cancel,
      ← hζ', linkTransport_symm_linkTransport]

/-- **Gauge fixing to the tower gauge**: every fine field is `∇χ` away from a field of `Ax_k`,
with a potential `χ` of zero `k`-step average. -/
theorem exists_isTowerGauge_sub_gradient : ∀ (k N : ℕ) [NeZero N]
    (A₀ : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ),
    ∃ χ, iterSiteAverage L N k χ = 0 ∧
      IsTowerGauge ι L k N (A₀ - gradient (Pi.single · 1) χ)
  | 0, _, _, _ => ⟨0, rfl, trivial⟩
  | k + 1, N, _, A₀ => by
    set Y := linkTransport (towerSize_succ' k) A₀
    set B := iterLineAverage L (L * N) k Y
    set μ := axialGaugePotential L N B
    obtain ⟨χ₁, hχ₁⟩ := iterSiteAverage_surjective (ι := ι) (L := L) (N := L * N) k μ
    obtain ⟨χ₂, hχ₂, hY⟩ := exists_isTowerGauge_sub_gradient k (L * N)
      (Y - gradient (Pi.single · 1) χ₁)
    refine ⟨siteTransport (towerSize_succ' k).symm (χ₁ + χ₂), ?_, ?_⟩
    · rw [iterSiteAverage_succ_eq]
      have e : siteTransport (towerSize_succ' (L := L) (N := N) k)
          (siteTransport (towerSize_succ' k).symm (χ₁ + χ₂)) = χ₁ + χ₂ := by
        rw [siteTransport_siteTransport, siteTransport_self]
      rw [e, map_add, hχ₁, hχ₂, add_zero, torusSiteAverage_axialGaugePotential]
    · have e : linkTransport (towerSize_succ' k)
          (A₀ - gradient (Pi.single · 1) (siteTransport (towerSize_succ' k).symm (χ₁ + χ₂))) =
          Y - gradient (Pi.single · 1) χ₁ - gradient (Pi.single · 1) χ₂ := by
        rw [gradient_siteTransport, map_sub, linkTransport_linkTransport_symm, map_add,
          sub_add_eq_sub_sub]
      refine ⟨?_, by rw [e]; exact hY⟩
      have hB := torusAxialAverage_sub_gradient_axialGaugePotential (L := L) (N := N) B
      rw [e]
      simp only [map_sub, iterLineAverage_gradient, hχ₁, hχ₂, map_zero, sub_zero] at hB ⊢
      exact hB

end Tower

end LatticeGauge.Abelian
