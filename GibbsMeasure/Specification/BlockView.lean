/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Specification.ReflectionPositivity

/-!
# Coarse-graining into blocks: the chessboard estimate for functions of blocks

The torus `(ℤ/2Nℓ)ᵈ` is tiled by the `(2N)ᵈ` blocks `ℓ ι + {0, …, ℓ - 1}ᵈ`, `ι ∈ (ℤ/2N)ᵈ`. The
site `ℓ ι + r` is `blockSite`, and `blockView ω ι` is the configuration of `ω` on the block `ι`,
read through `r ↦ ℓ ι + r`. The reflection `x_k ↦ -1 - x_k` between the sites of the fine torus
maps the block `ι` onto the block `-1 - ι_k` with `r_k ↦ ℓ - 1 - r_k` (`neg_one_sub_blockSite`),
and the shift by `ℓ j` maps the block `ι` onto `ι + j` (`blockSite_sub_blockShift`). So the
coarse-grained measure `μ.map blockView` inherits periodicity, reflection invariance and
reflection positivity from `μ`, with the block reflection `blockReflAt ℓ τ k` (`r_k ↦ ℓ - 1 - r_k`
followed by `τ_k` at every site) as spin involution, and Georgii's Theorem (17.11) applies to it:
`abs_integral_prod_blockView_pow_le` is the chessboard estimate for functions of the blocks. This
is the analogue, for the reflections `r_k` between the sites, of Georgii's coarse-graining
(17.12)–(17.17) by the elementary cubes for the reflections `r̂_k` through the sites.
-/

@[expose] public section

open MeasureTheory Set

noncomputable section

namespace MeasureTheory.GibbsMeasure

variable {E : Type*} [MeasurableSpace E] {N ℓ d : ℕ}

/-! ### Blocks of the fine torus -/

/-- The site `ℓ ι + r` of `ℤ/2Nℓ`: the position `r` in the block `ι`. -/
def blockSite (N ℓ : ℕ) (ι : ZMod (2 * N)) (r : Fin ℓ) : ZMod (2 * (N * ℓ)) :=
  ((ℓ * ι.val + r.val : ℕ) : ZMod (2 * (N * ℓ)))

/-- The shift of `(ℤ/2Nℓ)ᵈ` by `ℓ j`, which moves every block by `j`. -/
def blockShift (ℓ : ℕ) (j : Fin d → ZMod (2 * N)) : Fin d → ZMod (2 * (N * ℓ)) :=
  fun k ↦ ((ℓ * (j k).val : ℕ) : ZMod (2 * (N * ℓ)))

/-- **Coarse-graining into blocks.** The configuration of `ω` on the block `ι`, read through
`r ↦ ℓ ι + r`. -/
def blockView (ω : (Fin d → ZMod (2 * (N * ℓ))) → E) (ι : Fin d → ZMod (2 * N)) :
    (Fin d → Fin ℓ) → E :=
  fun r ↦ ω fun k ↦ blockSite N ℓ (ι k) (r k)

/-- The reflection `r_k ↦ ℓ - 1 - r_k` of the positions in a block. -/
def blockPosReflAt (ℓ : ℕ) (k : Fin d) : (Fin d → Fin ℓ) ≃ (Fin d → Fin ℓ) :=
  Function.Involutive.toPerm (fun r ↦ Function.update r k (Fin.rev (r k))) fun r ↦ by
    simp [Function.update_idem]

/-- The block reflection: reflect the positions of a block in direction `k` and apply `τ k` at
every site. It is the spin involution of the coarse-grained measure. -/
def blockReflAt (ℓ : ℕ) (τ : Fin d → E ≃ᵐ E) (k : Fin d) :
    ((Fin d → Fin ℓ) → E) ≃ᵐ ((Fin d → Fin ℓ) → E) :=
  MeasurableEquiv.arrowCongr' (blockPosReflAt ℓ k) (τ k)

lemma blockReflAt_apply (τ : Fin d → E ≃ᵐ E) (k : Fin d) (ζ : (Fin d → Fin ℓ) → E)
    (r : Fin d → Fin ℓ) :
    blockReflAt ℓ τ k ζ r = τ k (ζ (Function.update r k (Fin.rev (r k)))) := rfl

lemma blockReflAt_blockReflAt {τ : Fin d → E ≃ᵐ E} (hτ : ∀ k x, τ k (τ k x) = x) (k : Fin d)
    (ζ : (Fin d → Fin ℓ) → E) : blockReflAt ℓ τ k (blockReflAt ℓ τ k ζ) = ζ := by
  funext r
  simp [blockReflAt_apply, hτ, Function.update_idem]

variable [NeZero N]

lemma val_blockSite (ι : ZMod (2 * N)) (r : Fin ℓ) :
    (blockSite N ℓ ι r).val = ℓ * ι.val + r.val := by
  have hι := ι.val_lt
  have hr := r.isLt
  refine ZMod.val_natCast_of_lt ?_
  calc ℓ * ι.val + r.val < ℓ * (ι.val + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ ℓ * (2 * N) := Nat.mul_le_mul_left _ hι
    _ = 2 * (N * ℓ) := by ring

/-- A block of the positive half `ι_k < N` lies in the positive half `x_k < Nℓ`. -/
lemma val_blockSite_lt {ι : ZMod (2 * N)} (hι : ι.val < N) (r : Fin ℓ) :
    (blockSite N ℓ ι r).val < N * ℓ := by
  have hr := r.isLt
  rw [val_blockSite]
  calc ℓ * ι.val + r.val < ℓ * (ι.val + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ ℓ * N := Nat.mul_le_mul_left _ hι
    _ = N * ℓ := mul_comm _ _

/-- A site is the block site of its cell at its position `y mod ℓ`. -/
theorem blockSite_cellOf [NeZero ℓ] (y : ZMod (2 * (N * ℓ))) :
    blockSite N ℓ (((y.val / ℓ : ℕ) : ZMod (2 * N)))
      ⟨y.val % ℓ, Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))⟩ = y := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hlt : y.val / ℓ < 2 * N := by
    rw [Nat.div_lt_iff_lt_mul hℓ]
    have := ZMod.val_lt y
    linarith [show 2 * (N * ℓ) = 2 * N * ℓ by ring]
  simp only [blockSite, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  rw [Nat.div_add_mod, ZMod.natCast_zmod_val]

/-- `(x + a) mod ℓ` on `ℤ/2Nℓ` is `(x + a) mod ℓ` on `ℕ`. -/
theorem val_add_natCast_mod [NeZero ℓ] (x : ZMod (2 * (N * ℓ))) (a : ℕ) :
    (x + (a : ZMod (2 * (N * ℓ)))).val % ℓ = (x.val + a) % ℓ := by
  have hdvd : ℓ ∣ 2 * (N * ℓ) := ⟨2 * N, by ring⟩
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod,
    Nat.mod_mod_of_dvd _ hdvd, ← Nat.add_mod]

/-- The reflection `x ↦ -1 - x` of `ℤ/2Nℓ` maps the block `ι` onto the block `-1 - ι`, reversing
the positions. -/
lemma neg_one_sub_blockSite (ι : ZMod (2 * N)) (r : Fin ℓ) :
    -1 - blockSite N ℓ ι r = blockSite N ℓ (-1 - ι) (Fin.rev r) := by
  have hι := ι.val_lt
  have hr := r.isLt
  have h₀ : ((2 * (N * ℓ) : ℕ) : ZMod (2 * (N * ℓ))) = 0 := ZMod.natCast_self _
  simp only [blockSite, val_neg_one_sub, Fin.val_rev]
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub (show ι.val ≤ 2 * N - 1 by omega), Nat.cast_sub (show 1 ≤ 2 * N by omega),
    Nat.cast_sub (show r.val + 1 ≤ ℓ by omega)]
  push_cast at h₀ ⊢
  linear_combination (-1 : ZMod (2 * (N * ℓ))) * h₀

/-- The shift by `ℓ j` maps the block `ι` onto the block `ι - j`, keeping the positions. -/
lemma blockSite_sub_blockShift (ι j : ZMod (2 * N)) (r : Fin ℓ) :
    blockSite N ℓ ι r - ((ℓ * j.val : ℕ) : ZMod (2 * (N * ℓ))) = blockSite N ℓ (ι - j) r := by
  have h₀ : ((2 * (N * ℓ) : ℕ) : ZMod (2 * (N * ℓ))) = 0 := ZMod.natCast_self _
  have hval : ι.val = ((ι - j).val + j.val) % (2 * N) := by
    rw [← ZMod.val_add, sub_add_cancel]
  have hq := Nat.mod_add_div ((ι - j).val + j.val) (2 * N)
  rw [← hval] at hq
  have hq' : ((ι.val + 2 * N * (((ι - j).val + j.val) / (2 * N)) : ℕ) :
      ZMod (2 * (N * ℓ))) = (((ι - j).val + j.val : ℕ) : ZMod (2 * (N * ℓ))) := by rw [hq]
  simp only [blockSite]
  push_cast at h₀ hq' ⊢
  linear_combination (ℓ : ZMod (2 * (N * ℓ))) * hq' -
    ((((ι - j).val + j.val) / (2 * N) : ℕ) : ZMod (2 * (N * ℓ))) * h₀

/-! ### The coarse-grained measure -/

omit [NeZero N] in
lemma measurable_blockView : Measurable (blockView (E := E) (N := N) (ℓ := ℓ) (d := d)) :=
  Measurable.of_eval fun _ ↦ Measurable.of_eval fun _ ↦ measurable_pi_apply _

/-- The coarse-graining intertwines the reflections: `(r_k ω)* = r̃_k (ω*)` for the reflection
`r_k` of the fine torus with the spin involution `τ_k` and the block reflection. -/
lemma blockView_genReflectionAt (τ : Fin d → E ≃ᵐ E) (k : Fin d)
    (ω : (Fin d → ZMod (2 * (N * ℓ))) → E) :
    blockView ((genReflectionAt (N * ℓ) τ k).toFun ω) =
      (genReflectionAt N (blockReflAt ℓ τ) k).toFun (blockView ω) := by
  funext ι r
  simp only [blockView, genReflectionAt_toFun_apply, blockReflAt_apply]
  congr 2
  funext m
  by_cases hm : m = k
  · subst hm
    simp [neg_one_sub_blockSite]
  · simp [torusReflAt_apply_of_ne hm, hm]

/-- The coarse-graining intertwines the shifts: the shift by `ℓ j` of the fine torus is the shift
by `j` of the blocks. -/
lemma blockView_shift (j : Fin d → ZMod (2 * N)) (ω : (Fin d → ZMod (2 * (N * ℓ))) → E) :
    blockView ((shift E (blockShift ℓ j)).toFun ω) = (shift _ j).toFun (blockView ω) := by
  funext ι r
  simp only [blockView, shift_toFun_apply]
  congr 1
  funext m
  exact blockSite_sub_blockShift (ι m) (j m) (r m)

lemma measurable_blockView_cylinderEvents (k : Fin d) :
    Measurable[cylinderEvents (X := fun _ : Fin d → ZMod (2 * (N * ℓ)) ↦ E)
        (torusPosAt (N * ℓ) k),
      cylinderEvents (X := fun _ : Fin d → ZMod (2 * N) ↦ (Fin d → Fin ℓ) → E) (torusPosAt N k)]
      (blockView (E := E) (N := N) (ℓ := ℓ) (d := d)) := by
  let : MeasurableSpace ((Fin d → ZMod (2 * (N * ℓ))) → E) :=
    cylinderEvents (X := fun _ : Fin d → ZMod (2 * (N * ℓ)) ↦ E) (torusPosAt (N * ℓ) k)
  refine measurable_cylinderEvents_iff.2 fun ι hι ↦ Measurable.of_eval fun r ↦ ?_
  exact measurable_cylinderEvent_apply (X := fun _ : Fin d → ZMod (2 * (N * ℓ)) ↦ E)
    (show (fun m ↦ blockSite N ℓ (ι m) (r m)) ∈ torusPosAt (N * ℓ) k from
      val_blockSite_lt (mem_torusPosAt.1 hι) (r k))

variable {μ : Measure ((Fin d → ZMod (2 * (N * ℓ))) → E)} {τ : Fin d → E ≃ᵐ E}

lemma measurePreserving_shift_map_blockView
    (hper : ∀ j, MeasurePreserving (shift E j).toFun μ μ) (j : Fin d → ZMod (2 * N)) :
    MeasurePreserving (shift ((Fin d → Fin ℓ) → E) j).toFun (μ.map blockView)
      (μ.map blockView) :=
  (hper (blockShift ℓ j)).map_of_comp_eq measurable_blockView measurable_blockView
    (Transformation.measurable_toFun _) (funext fun ω ↦ (blockView_shift j ω).symm)

lemma measurePreserving_genReflectionAt_map_blockView
    (hrefl : ∀ k, MeasurePreserving (genReflectionAt (N * ℓ) τ k).toFun μ μ) (k : Fin d) :
    MeasurePreserving (genReflectionAt N (blockReflAt ℓ τ) k).toFun (μ.map blockView)
      (μ.map blockView) :=
  (hrefl k).map_of_comp_eq measurable_blockView measurable_blockView
    (Transformation.measurable_toFun _) (funext fun ω ↦ (blockView_genReflectionAt τ k ω).symm)

lemma isReflectionPositive_map_blockView
    (hpos : ∀ k, IsReflectionPositive (torusPosAt (N * ℓ) k) (genReflectionAt (N * ℓ) τ k) μ)
    (k : Fin d) :
    IsReflectionPositive (torusPosAt N k) (genReflectionAt N (blockReflAt ℓ τ) k)
      (μ.map blockView) :=
  (hpos k).map measurable_blockView (measurable_blockView_cylinderEvents k)
    fun ω ↦ (blockView_genReflectionAt τ k ω).symm

/-- **The chessboard estimate for functions of blocks.** Let `μ` be a finite measure on
`E^{(ℤ/2Nℓ)^d}`, `d ≥ 1`, which is periodic and, for every coordinate direction `k`, invariant
under and positive for the reflection `r̃_k` between the sites built from a measurable
involution `τ_k` of `E`. Then for bounded measurable functions `f_ι` of the configuration in the
block `ι`,
`|μ(∏_ι f_ι(ω*_ι))|^{(2N)^d} ≤ ∏_j μ(∏_ι f_j(τ^ι ω*_ι))`, where `ω*_ι = blockView ω ι` and `τ^ι`
iterates the block reflections `blockReflAt ℓ τ` (Georgii (17.10)). -/
theorem abs_integral_prod_blockView_pow_le {μ : Measure ((Fin (d + 1) → ZMod (2 * (N * ℓ))) → E)}
    [IsFiniteMeasure μ] {τ : Fin (d + 1) → E ≃ᵐ E} (hτ : ∀ k x, τ k (τ k x) = x)
    (hper : ∀ j, MeasurePreserving (shift E j).toFun μ μ)
    (hrefl : ∀ k, MeasurePreserving (genReflectionAt (N * ℓ) τ k).toFun μ μ)
    (hpos : ∀ k, IsReflectionPositive (torusPosAt (N * ℓ) k) (genReflectionAt (N * ℓ) τ k) μ)
    {f : (Fin (d + 1) → ZMod (2 * N)) → ((Fin (d + 1) → Fin ℓ) → E) → ℝ}
    (hf : ∀ i, Measurable (f i)) {C : ℝ} (hC : ∀ i x, |f i x| ≤ C) :
    |∫ ω, ∏ i, f i (blockView ω i) ∂μ| ^ ((2 * N) ^ (d + 1)) ≤
      ∏ j, ∫ ω, ∏ i, f j (tauPow (blockReflAt ℓ τ) i (blockView ω i)) ∂μ := by
  have h := abs_integral_prod_pow_le_pi (μ := μ.map blockView) (τ := blockReflAt ℓ τ)
    (fun k ζ ↦ blockReflAt_blockReflAt hτ k ζ) (measurePreserving_shift_map_blockView hper)
    (measurePreserving_genReflectionAt_map_blockView hrefl)
    (isReflectionPositive_map_blockView hpos) hf hC
  have hint {g : ((Fin (d + 1) → ZMod (2 * N)) → (Fin (d + 1) → Fin ℓ) → E) → ℝ}
      (hg : Measurable g) : ∫ ω', g ω' ∂(μ.map blockView) = ∫ ω, g (blockView ω) ∂μ :=
    integral_map measurable_blockView.aemeasurable hg.aestronglyMeasurable
  rwa [hint (g := fun ω' ↦ ∏ i, f i (ω' i))
      (Finset.measurable_prod _ fun i _ ↦ (hf i).comp (measurable_pi_apply i)),
    Finset.prod_congr rfl fun j _ ↦
      hint (g := fun ω' ↦ ∏ i, f j (tauPow (blockReflAt ℓ τ) i (ω' i))) (Finset.measurable_prod _
        fun i _ ↦ (hf j).comp ((measurable_tauPow _ i).comp (measurable_pi_apply i)))] at h

end MeasureTheory.GibbsMeasure

end
