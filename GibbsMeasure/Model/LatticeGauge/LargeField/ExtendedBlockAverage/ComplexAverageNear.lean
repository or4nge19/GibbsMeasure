/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ExtendedBlockAverage.ComplexDomain

/-!
# The complex block average near the straight transport

`norm_coe_complexBlockAverage_sub_one_le_of_loops`: the complex branch of the block average is
near `1` when its loops and its straight transport are.
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

/-- **The complex block average from its loops and its straight transport**: if every loop `W_x`
of the block of `c` is within `t < 1` of `1` and the straight transport of `L` steps along `c`
is within `b` of `1`, the average on `c` is within `e^{t/(1-t)} (1 + b) - 1` of `1`. -/
theorem norm_coe_complexBlockAverage_sub_one_le_of_loops
    {U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ} {b t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1)
    (c : LatticeLink (ι → ZMod N) ι)
    (hW : ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m - 1‖ ≤ t)
    (hS : ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) : Aˣ) : A) - 1‖ ≤ b) :
    ‖(complexBlockAverage L N U c : A) - 1‖ ≤ Real.exp (t / (1 - t)) * (1 + b) - 1 := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  have hlog (m : ι → ℤ) (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      ‖seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m)‖ ≤
        t / (1 - t) := by
    have hWm := hW m hm
    refine (norm_seriesLog_le (𝕂 := ℂ) (hWm.trans_lt ht1)).trans ?_
    have hx := norm_nonneg
      (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m - 1)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have ht0' : 0 ≤ t / (1 - t) := div_nonneg ht0 (by linarith)
  have hZn : ‖((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m)‖ ≤
        t / (1 - t) := norm_inv_pow_smul_sum_blockOffsets_le ht0' hlog
  have hE := (norm_exp_sub_one_le (((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), seriesLog ℂ
      (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m))).trans
        (sub_le_sub_right (Real.exp_le_exp.2 hZn) 1)
  have hval : (complexBlockAverage L N U c : A) = exp (((L : ℝ) ^ Fintype.card ι)⁻¹ •
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), seriesLog ℂ
        (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m)) *
      ((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
        (List.replicate L (c.dir, true)) : Aˣ) : A) := by
    simp only [complexBlockAverage, Units.val_mul, coe_expUnit]
  rw [hval]
  exact (norm_mul_sub_one_le_mul_one_add hE hS).trans (le_of_eq (by ring))

end LatticeGauge

/-- info:
'LatticeGauge.norm_coe_complexBlockAverage_sub_one_le_of_loops'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.norm_coe_complexBlockAverage_sub_one_le_of_loops
