/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.SourceFreezing

/-!
# Witnesses for source freezing on the full barycentre reader

The complete finite image of plaquettes meeting a cube hull contains two distinct adjacent
barycentre coordinates. A nonzero, nonconstant affine source on this image satisfies the
local source class and the barycentre freezing estimate for an evaluation observable.
The metric image uses the first coordinate in real space.
-/

@[expose] public section

noncomputable section

open LatticeGauge LatticeGauge.LargeField Set Metric EuclideanSpace
open scoped NNReal Real


namespace ReaderWitness

/-- The full coarse torus includes every periodic lift of each unit cube. -/
theorem mem_cubeHull_univ (z : EuclideanSpace ℝ (Fin 2)) :
    z ∈ cubeHull 1 (Finset.univ : Finset (Fin 2 → ZMod 1)) := by
  let m : Fin 2 → ℤ := fun i ↦ ⌊z i⌋
  have hz : z ∈ unitCube m := fun i ↦ ⟨Int.floor_le _, (Int.lt_floor_add_one _).le⟩
  exact ⟨m, m, Finset.mem_univ _, ⟨z, hz, hz⟩, z, hz, by simp⟩

/-- Every fine plaquette meets that hull at its actual barycentre. -/
theorem mem_reader (p : LatticePlaquette (Fin 2 → ZMod 2) (Fin 2)) :
    p ∈ plaquettesMeeting (N := 1) (ℓ := 1) 1
      (cubeHull 1 (Finset.univ : Finset (Fin 2 → ZMod 1))) := by
  refine ⟨WithLp.toLp 2 (rectBarycentre (𝔫 := fun _ ↦ 2) 1 p), ?_, mem_cubeHull_univ _⟩
  refine ⟨1 / 2, by norm_num, 1 / 2, by norm_num, 0, fun i ↦ ?_⟩
  simp only [rectBarycentre, Pi.zero_apply, Int.cast_zero, mul_zero,
    add_zero, one_mul]
  ring

open scoped Classical in
/-- The complete printed reader image, in the first physical coordinate. -/
def reader : Finset ℝ :=
  (Finset.univ.filter fun p : LatticePlaquette (Fin 2 → ZMod 2) (Fin 2) ↦
    p ∈ plaquettesMeeting (N := 1) (ℓ := 1) 1
      (cubeHull 1 (Finset.univ : Finset (Fin 2 → ZMod 1)))).image
    (fun p ↦ (WithLp.toLp 2 (rectBarycentre (𝔫 := fun _ ↦ 2) 1 p) :
      EuclideanSpace ℝ (Fin 2)) 0)

/-- Two distinct reader points are supplied by adjacent actual plaquettes. -/
theorem one_two_mem : (1 : ℝ) ∈ reader ∧ (2 : ℝ) ∈ reader := by
  classical
  let p₀ := LatticePlaquette.ofNe (0 : Fin 2 → ZMod 2) (by decide : (0 : Fin 2) ≠ 1)
  let p₁ := LatticePlaquette.ofNe (Pi.single 0 1 : Fin 2 → ZMod 2)
    (by decide : (0 : Fin 2) ≠ 1)
  constructor
  · exact Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_reader _⟩,
      by norm_num [p₀, rectBarycentre, LatticePlaquette.ofNe]⟩
  · exact Finset.mem_image.mpr ⟨p₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_reader _⟩,
      by norm_num [p₁, rectBarycentre, LatticePlaquette.ofNe, ZMod.cast_eq_val,
        ZMod.val_one_eq_one_mod]⟩

/-- All points of the full image obey a uniform coordinate bound. -/
theorem reader_bound {x : ℝ} (hx : x ∈ reader) : |x| ≤ 3 := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hx
  have hval : (p.site 0).val < 2 := ZMod.val_lt _
  have hval' : (0 : ℝ) ≤ (p.site 0).val := Nat.cast_nonneg _
  have hval'' : ((p.site 0).val : ℝ) ≤ 1 := by exact_mod_cast (Nat.le_of_lt_succ hval)
  simp only [rectBarycentre, one_mul]
  split_ifs <;> rw [abs_of_nonneg (by positivity)] <;> linarith

local notation "P" => {x : ℝ // x ∈ reader}
def c₀ : P := ⟨1, one_two_mem.1⟩
def c₁ : P := ⟨2, one_two_mem.2⟩
local notation "w₀" => (fun p : P ↦ ((p : ℝ) : ℂ) / 1000)
local notation "F₁" => (fun v : P → ℂ ↦ v c₁)

/-- A nonzero nonconstant source on the complete printed reader image. -/
theorem source_mem : w₀ ∈ sourceClass 4 1 1 1 1 1 := by
  refine ⟨?_, (1 / 1000 : NNReal), by norm_num [sourceLipschitzRadius], ?_⟩
  · rw [show sourceRadius 4 1 1 1 = 5 / 4 by norm_num [sourceRadius]]
    apply (pi_norm_lt_iff (by norm_num : (0 : ℝ) < 5 / 4)).mpr
    rintro ⟨p, hp⟩
    simp only [norm_div, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    linarith [reader_bound hp]
  · apply LipschitzWith.of_dist_le_mul
    intro p q
    change dist (((p : ℝ) : ℂ) / 1000) (((q : ℝ) : ℂ) / 1000) ≤
      (1 / 1000 : ℝ) * dist (p : ℝ) (q : ℝ)
    rw [dist_eq_norm, ← sub_div, norm_div]
    simp only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
    norm_num
    ring_nf
    exact le_rfl

/-- The actual printed-reader adapter freezes a nonconstant observable at a nonzero source. -/
theorem reader_freezing_witness :
    w₀ c₀ ≠ 0 ∧ w₀ c₀ ≠ w₀ c₁ ∧ F₁ w₀ ≠ F₁ (Function.const P (w₀ c₀)) ∧
      ‖F₁ w₀ - F₁ (Function.const P (w₀ c₀))‖ ≤
        2 * sourceRadius 4 1 1 0 * 4 ^ (((0 : ℝ) - 1) / 2) *
          (1 + (4 * Metric.diam (univ : Set P)) / (10 : ℝ)) := by
  refine ⟨by norm_num [c₀], by norm_num [c₀, c₁], by norm_num [c₀, c₁], ?_⟩
  have hf : AnalyticOnNhd ℂ F₁ (sourceClass 4 1 1 1 1 0) :=
    fun v _ ↦ (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : P ↦ ℂ) c₁).analyticAt v
  have hb : ∀ v ∈ sourceClass 4 1 1 1 1 0, ‖F₁ v‖ ≤ sourceRadius 4 1 1 0 :=
    fun v hv ↦ (norm_le_pi_norm v c₁).trans hv.1.le
  have h : ‖F₁ w₀ - F₁ (Function.const P (w₀ c₀))‖ ≤
      2 * sourceRadius 4 1 1 0 * 4 ^ ((((0 : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / 2) *
        (1 + (4 ^ (((1 : ℕ) : ℝ) - ((0 : ℕ) : ℝ)) * Metric.diam (univ : Set P)) /
          (10 * (1 : ℝ))) :=
    norm_sub_le_of_sourceClass_barycentres (E := ℂ) (d := 1) (N := 1) (ℓ := 1) (Q := 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) 1 1
      (Finset.univ : Finset (Fin 2 → ZMod 1))
      (L := 4) (ρ := 1) (M := 1) (by norm_num) (by norm_num) (by norm_num)
      1 (j := 0) (k := 1) (K' := 1) (by omega) (by omega) hf hb source_mem c₀
  simpa only [Nat.cast_zero, Nat.cast_one, sub_zero, Real.rpow_one, mul_one] using h

end ReaderWitness
