/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineIterate

/-!
# The straight-line averages compose for every block side; the `k`-step minimiser

Averaging over blocks of side `b` and then over blocks of side `a` is averaging over blocks of
side `a b`, after relabelling `(ℤ/(a b) N)^ι` as `(ℤ/b (a N))^ι`, for all `a, b ≥ 1`
(`torusLineAverage_torusLineAverage_of_pos`, `torusSiteAverage_torusSiteAverage_of_pos`). The
block of `z` is `{a z + r : r ∈ [0, a)^ι}` whatever the parity of the side; the composed
offsets `b r + r'` run once over `[0, a b)^ι` (`sum_box_mul_add`), and the centred offsets of
`blockOffsets` are the box shifted by `⌊a/2⌋` (`sum_blockOffsets_eq_sum_box`). Hence, for every
`L ≥ 1`, the `k`-step averages are the one-step averages of side `L^k`
(`iterLineAverage_eq_torusLineAverage_pow`, `iterSiteAverage_eq_torusSiteAverage_pow`), and the
`k`-step straight-line minimiser `H_k` is the one-step minimiser of side `L^k`, relabelled
(`lineLandauMinimizer_eq_linkTransport`; pointwise `lineLandauMinimizer_apply_eq`).
-/
@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### Boxes -/

section Box

variable {R : Type*} [AddCommMonoid R]

/-- The box `[0, L)^ι` of integer offsets from the corner of a block. -/
def cornerBox (L : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun _ ↦ Ico (0 : ℤ) L

theorem mem_cornerBox {L : ℕ} {r : ι → ℤ} : r ∈ cornerBox L ↔ ∀ σ, 0 ≤ r σ ∧ r σ < L := by
  simp [cornerBox, Fintype.mem_piFinset]

/-- **The centred offsets are the box shifted by `⌊L/2⌋`.** -/
theorem sum_blockOffsets_eq_sum_box (L : ℕ) (G : (ι → ℤ) → R) :
    ∑ n ∈ blockOffsets (ι := ι) L, G (fun σ ↦ ((L / 2 : ℕ) : ℤ) + n σ) =
      ∑ r ∈ cornerBox L, G r := by
  refine sum_nbij' (fun n σ ↦ ((L / 2 : ℕ) : ℤ) + n σ) (fun r σ ↦ r σ - ((L / 2 : ℕ) : ℤ))
    (fun n hn ↦ ?_) (fun r hr ↦ ?_) (fun n _ ↦ ?_) (fun r _ ↦ ?_) (fun _ _ ↦ rfl)
  · rw [mem_blockOffsets] at hn
    rw [mem_cornerBox]
    intro σ
    have := hn σ
    constructor <;> omega
  · rw [mem_cornerBox] at hr
    rw [mem_blockOffsets]
    intro σ
    have := hr σ
    constructor <;> omega
  · funext σ
    ring
  · funext σ
    ring

/-- **The composed offsets** `b r + r'`, `r ∈ [0, a)^ι`, `r' ∈ [0, b)^ι`, run once over
`[0, a b)^ι`. -/
theorem sum_box_mul_add {a b : ℕ} (hb : 0 < b) (G : (ι → ℤ) → R) :
    ∑ r ∈ cornerBox (ι := ι) a, ∑ r' ∈ cornerBox (ι := ι) b, G (fun σ ↦ (b : ℤ) * r σ + r' σ) =
      ∑ R ∈ cornerBox (ι := ι) (a * b), G R := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  rw [← sum_product']
  refine sum_nbij' (fun p σ ↦ (b : ℤ) * p.1 σ + p.2 σ)
    (fun R ↦ (fun σ ↦ R σ / b, fun σ ↦ R σ % b)) (fun p hp ↦ ?_) (fun R hR ↦ ?_)
    (fun p hp ↦ ?_) (fun R _ ↦ ?_) (fun _ _ ↦ rfl)
  · obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_cornerBox] at h1 h2
    rw [mem_cornerBox]
    intro σ
    obtain ⟨h1a, h1b⟩ := h1 σ
    obtain ⟨h2a, h2b⟩ := h2 σ
    push_cast
    constructor
    · positivity
    · nlinarith
  · rw [mem_cornerBox] at hR
    rw [mem_product, mem_cornerBox, mem_cornerBox]
    refine ⟨fun σ ↦ ⟨Int.ediv_nonneg (hR σ).1 hb'.le, ?_⟩, fun σ ↦
      ⟨Int.emod_nonneg _ hb'.ne', Int.emod_lt_of_pos _ hb'⟩⟩
    rw [Int.ediv_lt_iff_lt_mul hb']
    have := (hR σ).2
    push_cast at this
    linarith
  · obtain ⟨-, h2⟩ := mem_product.1 hp
    rw [mem_cornerBox] at h2
    refine Prod.ext (funext fun σ ↦ ?_) (funext fun σ ↦ ?_)
    · simp only
      rw [add_comm, Int.add_mul_ediv_left _ _ hb'.ne', Int.ediv_eq_zero_of_lt (h2 σ).1 (h2 σ).2,
        zero_add]
    · simp only
      rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (h2 σ).1 (h2 σ).2]
  · funext σ
    exact Int.mul_ediv_add_emod (R σ) b

/-- **The composed centred offsets**: `b (⌊a/2⌋ + n) + ⌊b/2⌋ + n'` runs once over the box of side
`a b`, as `⌊ab/2⌋ + m` does, for all `a`, `b ≥ 1`. -/
theorem sum_blockOffsets_mul_add_shift {a b : ℕ} (hb : 0 < b)
    (G : (ι → ℤ) → R) :
    ∑ n ∈ blockOffsets (ι := ι) a, ∑ n' ∈ blockOffsets (ι := ι) b,
        G (fun σ ↦ (b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) + (((b / 2 : ℕ) : ℤ) + n' σ)) =
      ∑ m ∈ blockOffsets (ι := ι) (a * b), G (fun σ ↦ ((a * b / 2 : ℕ) : ℤ) + m σ) := by
  rw [sum_blockOffsets_eq_sum_box (a * b) G, ← sum_box_mul_add hb G,
    ← sum_blockOffsets_eq_sum_box a (fun r ↦ ∑ r' ∈ cornerBox b,
      G (fun σ ↦ (b : ℤ) * r σ + r' σ))]
  refine sum_congr rfl fun n _ ↦ ?_
  exact sum_blockOffsets_eq_sum_box b (fun r' ↦ G (fun σ ↦ (b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) +
    r' σ))

end Box

/-! ### Composition for every side -/

section Compose

variable {a b N : ℕ}

/-- **The straight-line averages compose for every side**: `Q_a Q_b = Q_{ab}` after relabelling
`(ℤ/(a b) N)^ι` as `(ℤ/b (a N))^ι`. -/
theorem torusLineAverage_torusLineAverage_of_pos [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (A : LatticeLink (ι → ZMod (a * b * N)) ι → ℝ) :
    torusLineAverage a N (torusLineAverage b (a * N)
        (linkTransport (by ring : a * b * N = b * (a * N)) A)) =
      torusLineAverage (a * b) N A := by
  have : NeZero a := ⟨ha.ne'⟩
  ext ⟨z, μ⟩
  set c : ℝ := (((a * b : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ with hc
  set F : (ι → ℤ) → ℕ → ℝ := fun m t ↦ A ⟨fun σ ↦
    ((((a * b * (z σ).val : ℕ) : ℤ) + m σ +
      t * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod (a * b * N)), μ⟩ with hF
  have hL : torusLineAverage a N (torusLineAverage b (a * N)
      (linkTransport (by ring : a * b * N = b * (a * N)) A)) ⟨z, μ⟩ =
      ∑ n ∈ blockOffsets a, ∑ j ∈ range a, ∑ n' ∈ blockOffsets b, ∑ i ∈ range b,
        c * F (fun σ ↦ (b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) + (((b / 2 : ℕ) : ℤ) + n' σ))
          (b * j + i) := by
    simp only [torusLineAverage_apply, pathSum_replicate, mul_sum]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun j _ ↦ sum_congr rfl fun n' _ ↦
      sum_congr rfl fun i _ ↦ ?_
    rw [linkTransport_apply, torusBlockCenter_eq_intCast a N z, intCast_add_sum_zsmul,
      intCast_add_nsmul_single, torusBlockCenter_intCast, intCast_add_sum_zsmul,
      intCast_add_nsmul_single, hc, hF]
    simp only [map_intCast]
    have hpt : (fun σ ↦ (((b : ℤ) * (((a * (z σ).val + a / 2 : ℕ) : ℤ) + n σ +
          j * (Pi.single μ (1 : ℤ) : ι → ℤ) σ) + (b / 2 : ℕ) + n' σ +
            i * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod (a * b * N))) =
        fun σ ↦ ((((a * b * (z σ).val : ℕ) : ℤ) +
          ((b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) + (((b / 2 : ℕ) : ℤ) + n' σ)) +
          ((b * j + i : ℕ) : ℤ) * (Pi.single μ (1 : ℤ) : ι → ℤ) σ : ℤ) : ZMod (a * b * N)) := by
      funext σ
      congr 1
      push_cast
      ring
    rw [hpt, Nat.cast_mul, mul_pow, mul_inv]
    ring
  have hR : torusLineAverage (a * b) N A ⟨z, μ⟩ =
      ∑ m ∈ blockOffsets (a * b), ∑ t ∈ range (a * b),
        c * F (fun σ ↦ ((a * b / 2 : ℕ) : ℤ) + m σ) t := by
    simp only [torusLineAverage_apply, pathSum_replicate, mul_sum]
    refine sum_congr rfl fun m _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [torusBlockCenter_eq_intCast, intCast_add_sum_zsmul, intCast_add_nsmul_single, hc, hF]
    simp only
    congr 3
    funext σ
    congr 1
    push_cast
    ring
  rw [hL, hR, ← sum_blockOffsets_mul_add_shift hb (fun m ↦ ∑ t ∈ range (a * b), c * F m t)]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun n' _ ↦ sum_range_sum_range_mul_add (fun t ↦ c * F
    (fun σ ↦ (b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) + (((b / 2 : ℕ) : ℤ) + n' σ)) t) a b

/-- **The scalar block averages compose for every side**: `Q_a Q_b = Q_{ab}` after relabelling. -/
theorem torusSiteAverage_torusSiteAverage_of_pos [NeZero N] (ha : 0 < a) (hb : 0 < b)
    (χ : (ι → ZMod (a * b * N)) → ℝ) :
    torusSiteAverage a N (torusSiteAverage b (a * N)
        (siteTransport (by ring : a * b * N = b * (a * N)) χ)) =
      torusSiteAverage (a * b) N χ := by
  have : NeZero a := ⟨ha.ne'⟩
  funext z
  set c : ℝ := (((a * b : ℕ) : ℝ) ^ Fintype.card ι)⁻¹ with hc
  set G : (ι → ℤ) → ℝ := fun m ↦ χ fun σ ↦
    ((((a * b * (z σ).val : ℕ) : ℤ) + m σ : ℤ) : ZMod (a * b * N)) with hG
  have hL : torusSiteAverage a N (torusSiteAverage b (a * N)
      (siteTransport (by ring : a * b * N = b * (a * N)) χ)) z =
      ∑ n ∈ blockOffsets a, ∑ n' ∈ blockOffsets b,
        c * G (fun σ ↦ (b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) + (((b / 2 : ℕ) : ℤ) + n' σ)) := by
    simp only [torusSiteAverage_apply, mul_sum]
    refine sum_congr rfl fun n _ ↦ sum_congr rfl fun n' _ ↦ ?_
    rw [siteTransport_apply, torusBlockCenter_eq_intCast a N z, intCast_add_sum_zsmul,
      torusBlockCenter_intCast, intCast_add_sum_zsmul, hc, hG]
    simp only [map_intCast]
    have hpt : (fun σ ↦ (((b : ℤ) * (((a * (z σ).val + a / 2 : ℕ) : ℤ) + n σ) +
          (b / 2 : ℕ) + n' σ : ℤ) : ZMod (a * b * N))) =
        fun σ ↦ ((((a * b * (z σ).val : ℕ) : ℤ) +
          ((b : ℤ) * (((a / 2 : ℕ) : ℤ) + n σ) + (((b / 2 : ℕ) : ℤ) + n' σ)) : ℤ) :
          ZMod (a * b * N)) := by
      funext σ
      congr 1
      push_cast
      ring
    rw [hpt, Nat.cast_mul, mul_pow, mul_inv]
    ring
  have hR : torusSiteAverage (a * b) N χ z =
      ∑ m ∈ blockOffsets (a * b), c * G (fun σ ↦ ((a * b / 2 : ℕ) : ℤ) + m σ) := by
    simp only [torusSiteAverage_apply]
    refine sum_congr rfl fun m _ ↦ ?_
    rw [torusBlockCenter_eq_intCast, intCast_add_sum_zsmul, hc, hG]
    simp only
    congr 2
    funext σ
    congr 1
    push_cast
    ring
  rw [hL, hR]
  exact sum_blockOffsets_mul_add_shift hb (fun m ↦ c * G m)

end Compose

/-! ### The `k`-step averages for every side -/

section Iterate

variable {L : ℕ} [NeZero L]

/-- **The `k`-step straight-line average is the one-step average of side `L^k`**, for every
`L ≥ 1`. -/
theorem iterLineAverage_eq_torusLineAverage_pow (k : ℕ) {N : ℕ} [NeZero N]
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    iterLineAverage L N k A = torusLineAverage (L ^ k) N (linkTransport (towerSize_eq k) A) := by
  induction k generalizing N with
  | zero =>
    rw [torusLineAverage_congr_left (pow_zero L), torusLineAverage_one,
      linkTransport_linkTransport, linkTransport_linkTransport]
    exact (linkTransport_self _ A).symm
  | succ k ih =>
    have h4 : towerSize L N (k + 1) = L * L ^ k * N := by rw [towerSize_eq, pow_succ']
    have e1 := iterLineAverage_succ_eq k A
    have e2 := ih (N := L * N) (linkTransport (towerSize_succ' k) A)
    have e3 : linkTransport (towerSize_eq k) (linkTransport (towerSize_succ' k) A) =
        linkTransport (by ring : L * L ^ k * N = L ^ k * (L * N)) (linkTransport h4 A) := by
      rw [linkTransport_linkTransport, linkTransport_linkTransport]
    have e4 := torusLineAverage_torusLineAverage_of_pos (N := N) (NeZero.pos L)
      (pow_pos (NeZero.pos L) k) (linkTransport h4 A)
    have e5 := torusLineAverage_congr_left (N := N) (pow_succ' L k)
      (linkTransport (towerSize_eq (k + 1)) A)
    rw [linkTransport_linkTransport] at e5
    rw [e1, e2, e3, e4, e5]

/-- **The `k`-step scalar average is the one-step average of side `L^k`**, for every `L ≥ 1`. -/
theorem iterSiteAverage_eq_torusSiteAverage_pow (k : ℕ) {N : ℕ} [NeZero N]
    (χ : (ι → ZMod (towerSize L N k)) → ℝ) :
    iterSiteAverage L N k χ = torusSiteAverage (L ^ k) N (siteTransport (towerSize_eq k) χ) := by
  induction k generalizing N with
  | zero =>
    rw [torusSiteAverage_congr_left (pow_zero L), torusSiteAverage_one,
      siteTransport_siteTransport, siteTransport_siteTransport]
    exact (siteTransport_self _ χ).symm
  | succ k ih =>
    have h4 : towerSize L N (k + 1) = L * L ^ k * N := by rw [towerSize_eq, pow_succ']
    have e1 := iterSiteAverage_succ_eq k χ
    have e2 := ih (N := L * N) (siteTransport (towerSize_succ' k) χ)
    have e3 : siteTransport (towerSize_eq k) (siteTransport (towerSize_succ' k) χ) =
        siteTransport (by ring : L * L ^ k * N = L ^ k * (L * N)) (siteTransport h4 χ) := by
      rw [siteTransport_siteTransport, siteTransport_siteTransport]
    have e4 := torusSiteAverage_torusSiteAverage_of_pos (N := N) (NeZero.pos L)
      (pow_pos (NeZero.pos L) k) (siteTransport h4 χ)
    have e5 := torusSiteAverage_congr_left (N := N) (pow_succ' L k)
      (siteTransport (towerSize_eq (k + 1)) χ)
    rw [siteTransport_siteTransport] at e5
    rw [e1, e2, e3, e4, e5]

/-- **The `k`-step straight-line minimiser is the one-step minimiser of side `L^k`**, for every
`L ≥ 1`: `H_k B` is `H_1 B` for blocks of side `L^k`, relabelled from `(ℤ/L^k N)^ι` to
`(ℤ/towerSize L N k)^ι`. The three Euler conditions (`eq_lineLandauMinimizer_iff_forall`) are
carried by the relabelling. -/
theorem lineLandauMinimizer_eq_linkTransport {N : ℕ} [NeZero N] (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L N k B =
      linkTransport (towerSize_eq_towerSize_pow k).symm (lineLandauMinimizer (L ^ k) N 1 B) := by
  set A₁ := lineLandauMinimizer (L ^ k) N 1 B with hA₁
  have hQ : ∀ A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ,
      iterLineAverage L N k A =
        iterLineAverage (L ^ k) N 1 (linkTransport (towerSize_eq_towerSize_pow k) A) :=
    fun A ↦ iterLineAverage_eq_torusLineAverage_pow k A
  have hS : ∀ χ : (ι → ZMod (towerSize L N k)) → ℝ,
      iterSiteAverage L N k χ =
        iterSiteAverage (L ^ k) N 1 (siteTransport (towerSize_eq_towerSize_pow k) χ) :=
    fun χ ↦ iterSiteAverage_eq_torusSiteAverage_pow k χ
  obtain ⟨h1, h2, h3⟩ := (eq_lineLandauMinimizer_iff_forall 1 B A₁).1 rfl
  refine ((eq_lineLandauMinimizer_iff_forall k B _).2
    ⟨?_, fun A' hA' ↦ ?_, fun χ hχ ↦ ?_⟩).symm
  · rw [hQ, linkTransport_linkTransport, linkTransport_self]
    exact h1
  · have key := sum_curl_mul_curl_linkTransport
      (towerSize_eq_towerSize_pow (L := L) (N := N) k).symm A₁
      (linkTransport (towerSize_eq_towerSize_pow k) A')
    rw [linkTransport_linkTransport, linkTransport_self] at key
    rw [key]
    exact h2 _ (by rw [← hQ]; exact hA')
  · rw [sum_divergence_mul_linkTransport]
    exact h3 _ (by rw [← hS]; exact hχ)

/-- **`H_k` in coordinates**: `H_k B (x, μ) = H_1 B (x, μ)` for blocks of side `L^k`,
the site `x` of `(ℤ/towerSize L N k)^ι` read in `(ℤ/L^k N)^ι`. -/
theorem lineLandauMinimizer_apply_eq {N : ℕ} [NeZero N] (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) (x : ι → ZMod (towerSize L N k)) (μ : ι) :
    lineLandauMinimizer L N k B ⟨x, μ⟩ = lineLandauMinimizer (L ^ k) N 1 B
      ⟨fun σ ↦ ZMod.ringEquivCongr (towerSize_eq_towerSize_pow k) (x σ), μ⟩ := by
  rw [lineLandauMinimizer_eq_linkTransport, linkTransport_apply]

end Iterate

end LatticeGauge.Abelian
