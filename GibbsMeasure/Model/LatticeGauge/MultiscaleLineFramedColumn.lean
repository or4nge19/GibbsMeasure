/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineExactColumn
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchLine
public import GibbsMeasure.Model.LatticeGauge.MultiscaleSliceGauge

/-!
# A framed column read by the covariant line sums inside a box

On the torus `(ℤ/n)^ι`, the covariant model of the line sums `Q_i(U)` (`levelLineSum`, the
transported sums of T. Bałaban, CMP 99 (1985), 389, (3.15), normalised as sums; ANOTHER OBJECT
than the print's chain of averaging operations) at a gauge field `U` with small plaquettes. A real
`1`-form profile `Ψ` with a colour vector `e`, transported back from a gauge `g` in which the
links of a box are near `1` (the column `g⁻¹ (Ψ ⊗ e)`), is read by every row whose block lies in
the box as `g(y)⁻¹` times its flat reading:

* `norm_levelLineSum_gaugeField_inv_sub_le_of_box`: if every link of `U^g` in the box
  `b + [0, R)^d` (`R ≤ n`) is within `η` of `1` and the block of the corner `y` lies at offsets
  `offset + 2 L^i ≤ R` from `b`, then
  `‖Q_i(U)(g⁻¹ (Ψ ⊗ e))(y, μ) - g(y)⁻¹ ((∑_{B_i(y)} ∑_{t < L^i} Ψ) e)‖ ≤
  (d + 1) L^i η (∑_{B_i(y)} ∑_{t < L^i} |Ψ|) ‖e‖` (from the covariance `levelLineSum_gaugeLink`,
  the box bound of the transports `norm_blockTransport_mul_lineTransport_sub_one_le_of_box` and
  `norm_blockLineSum_sub_levelLineSum_le`);
* `exists_gaugeTransform_norm_sub_one_le_of_box`: the gauge: if every plaquette has
  `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²` and every site of the box `b + [0, R)^d` (`R ≤ n`) has layer at least
  `j - 1`, the axial gauge of the box (`exists_cornerBoxAxialGauge`) puts every interior link of
  the box within `d R L² κ₀ / (L^j)²` of `1` (`norm_sub_one_le_of_cornerBoxTransport_eq_one`). Only
  this lower bound of the layers is used. The proof is that of
  `exists_gaugeTransform_norm_sub_one_le_of_isAdmissiblePatch`, whose cube
  `nearBase + [0, 4 L^j)^d` carries both layer bounds; at `R = 4 L^j` the two bounds agree;
* `norm_levelLineSum_gaugeField_liftExactProfile_sub_le`: **the framed exact column read by a
  row**: for the exact column `J_c` (`liftExactProfile`) and a row `c'` of the levels whose block
  lies in the box whenever it reads a link of `J_c` (`exists_box_of_reads_liftProfile_ne_zero`),
  `‖Q_i(U)(g⁻¹ (J_c ⊗ e))(c') - g(y')⁻¹ (m_c^{d+2} δ_{c c'} e)‖ ≤
  (d + 1) L^i η (∑_{B_i(y')} ∑_{t < L^i} |J_c|) ‖e‖`; a row that reads no link of `J_c` reads
  `0`, and then `c' ≠ c`.
-/

@[expose] public section

open Finset

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {L : ℕ}

section Gauge

variable {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- **The axial gauge of a box whose sites have layer at least `j - 1`**: on a geometry, at a
gauge field with `‖U(∂p) - 1‖ ≤ κ₀ ℓ(p)⁻²`, for a box `b + [0, R)^d` with `R ≤ n` all of whose
sites `y` have `j ≤ layer(y) + 1`, there is a gauge `g` in which every interior link of the box is
within `d R L² κ₀ / (L^j)²` of `1`. -/
theorem exists_gaugeTransform_norm_sub_one_le_of_box {A : Type*} [CStarAlgebra A]
    (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    {U : LatticeLink (ι → ZMod n) ι → unitary A} {κ₀ : ℝ} (hκ₀ : 0 ≤ κ₀)
    (hU : ∀ p : LatticePlaquette (ι → ZMod n) ι,
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
        κ₀ / layerScale L k Ω p.site ^ 2)
    {R : ℕ} (hRn : R ≤ n) (b : ι → ZMod n) {j : ℕ}
    (hlay : ∀ y : ι → ZMod n, (∀ μ, (y μ - b μ).val < R) → j ≤ layer k Ω y + 1) :
    ∃ g : (ι → ZMod n) → unitary A, ∀ (x : ι → ZMod n) (μ : ι),
      (∀ ν, (x ν - b ν).val < R) → (x μ - b μ).val + 1 < R →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U ⟨x, μ⟩ :
        unitary A) : A) - 1‖ ≤ Fintype.card ι * R * ((L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ j) ^ 2) := by
  have hL : 0 < L := hgeom.one_le
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  obtain ⟨g, -, hg⟩ := exists_cornerBoxAxialGauge ho ho' hRn b U
  refine ⟨g, fun x μ hx hxμ ↦ ?_⟩
  set δ : ℝ := (L : ℝ) ^ 2 * κ₀ / ((L : ℝ) ^ j) ^ 2 with hδ
  have hδ0 : 0 ≤ δ := by positivity
  have hbox : ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox b R →
      ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g U) p :
          unitary A) : A) - 1‖ ≤ δ := by
    rintro p ⟨i, hi, -, -⟩
    rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]
    refine (hU p).trans ?_
    have hval : ∀ ν, (p.site ν - b ν).val < R := fun ν ↦ by
      rw [← hi]
      simp only [cornerBoxSite, add_sub_cancel_left, ZMod.val_natCast]
      exact (Nat.mod_le _ _).trans_lt (i ν).2
    have hlj := hlay p.site hval
    have hℓ : (L : ℝ) ^ j ≤ L * layerScale L k Ω p.site := by
      rw [layerScale, ← pow_succ']
      exact pow_le_pow_right₀ hL1 hlj
    have hℓ0 : 0 < layerScale L k Ω p.site := layerScale_pos hL _
    have hLj : (0 : ℝ) < (L : ℝ) ^ j := by positivity
    rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
    have h2 : ((L : ℝ) ^ j) ^ 2 ≤ (L : ℝ) ^ 2 * layerScale L k Ω p.site ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hLj.le hℓ 2
    nlinarith [mul_le_mul_of_nonneg_left h2 hκ₀]
  set i : ι → Fin R := fun ν ↦ ⟨(x ν - b ν).val, hx ν⟩ with hi
  have hsite : cornerBoxSite b i = x := by
    funext ν
    simp [cornerBoxSite, hi]
  have h := norm_sub_one_le_of_cornerBoxTransport_eq_one ho ho' hbox hδ0 hg i (μ := μ) hxμ
  rwa [hsite] at h

end Gauge

section Column

variable {κ : Type*} [Fintype κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **A framed column read by a row inside a box**: if every link of `U^g` in the box
`b + [0, R)^d` (`R ≤ n`) is within `η` of `1` and the block of the corner `y` lies at offsets
`offset + 2 L^i ≤ R` from `b`, then the covariant line sum of level `i` reads the column
`g⁻¹ (Ψ ⊗ e)` (`gaugeField` of the inverse frame applied to the real profile `Ψ` with the colour
`e`) as `g(y)⁻¹` times the flat line sum of `Ψ` times `e`, up to
`(d + 1) L^i η (∑_{B_i(y)} ∑_{t < L^i} |Ψ|) ‖e‖`. -/
theorem norm_levelLineSum_gaugeField_inv_sub_le_of_box {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hL : 0 < L) {i : ℕ}
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {η : ℝ} (hη : 0 ≤ η)
    {b : ι → ZMod n} {R : ℕ} (hRn : R ≤ n)
    (hV : ∀ (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b ν).val < R) → (z μ - b μ).val + 1 < R →
      ‖((gaugeLink g U ⟨z, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    {y : ι → ZMod n} (hb : ∀ ν, (y ν - b ν).val + 2 * L ^ i ≤ R)
    (Ψ : ι → (ι → ZMod n) → ℝ) (e : 𝔼) (μ : ι) :
    ‖levelLineSum o L i U (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹)
        (fun p ↦ (Ψ p.1.2 p.1.1 : ℂ) * e p.2)) y μ -
      (((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (((blockLineSum L i Ψ μ y : ℝ) : ℂ) • e)‖ ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ i * η *
        ((∑ x ∈ univ.filter (fun x ↦ blockCorner L i x = y), ∑ t ∈ range (L ^ i),
          |Ψ μ (x + t • (Pi.single μ 1 : ι → ZMod n))|) * ‖e‖) := by
  set w : ((ι → ZMod n) × ι) × κ → ℂ := fun p ↦ (Ψ p.1.2 p.1.1 : ℂ) * e p.2 with hw
  have hew : ∀ (z : ι → ZMod n) (ν : ι), euclideanField w (z, ν) = (Ψ ν z : ℂ) • e :=
    fun z ν ↦ by
      ext a
      simp [hw, euclideanField]
  have hgw : gaugeField (fun p : (ι → ZMod n) × ι ↦ g p.1)
      (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹) w) = w := by
    funext p
    change ((g p.1.1 : 𝔼 →L[ℂ] 𝔼)
      (euclideanField (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹) w) p.1)) p.2 = w p
    rw [euclideanField_gaugeField, coe_unitary_apply_inv_apply]
    rfl
  have hcov := levelLineSum_gaugeLink (L := L) ho ho' i g U
    (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹) w) y μ
  rw [hgw] at hcov
  have hQ : levelLineSum o L i U (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹) w) y μ =
      (((g y)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) (levelLineSum o L i (gaugeLink g U) w y μ) := by
    rw [hcov, coe_unitary_inv_apply_apply]
  have hflat : blockLineSum L i (fun μ x ↦ euclideanField w (x, μ)) μ y =
      ((blockLineSum L i Ψ μ y : ℝ) : ℂ) • e := by
    unfold blockLineSum
    simp only [hew, ← sum_smul, Complex.ofReal_sum]
  have hε : ∀ x, blockCorner L i x = y → ∀ t < L ^ i,
      ‖((blockTransport o L i (gaugeLink g U) x * lineTransport (gaugeLink g U) x μ t :
        unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ (Fintype.card ι + 1) * (L : ℝ) ^ i * η :=
    fun x hx t ht ↦ norm_blockTransport_mul_lineTransport_sub_one_le_of_box hL ho hη hRn hV
      (fun ν ↦ by rw [hx]; exact hb ν) μ ht
  have hcmp := norm_blockLineSum_sub_levelLineSum_le (o := o) (V := gaugeLink g U) w y μ hε
  rw [hflat] at hcmp
  rw [hQ, ← map_sub, ContinuousLinearMap.norm_map_of_mem_unitary ((g y)⁻¹).2, norm_sub_rev]
  refine hcmp.trans (le_of_eq ?_)
  simp only [hew, norm_smul, Complex.norm_real, Real.norm_eq_abs, ← sum_mul]

/-- **The framed exact column read by a row of the levels**: under the separation
`ϱ > 2 d (L + 2) + 2`, if every link of `U^g` in the box `b + [0, R)^d` (`R ≤ n`) is within `η`
of `1`, and the row `c'` (level `i`, corner `y'`, direction `μ`) has its block in the box with a
margin of two blocks whenever it reads a link of `Ψ_c` or of `Ψ_r` for a bond `r` one level above
`c` whose line sum of `Ψ_c` does not vanish, then the covariant line sum of level `i` reads the
framed exact column `g⁻¹ (J_c ⊗ e)` as `g(y')⁻¹ ((m_c^{d+2} δ_{c c'}) e)` up to
`(d + 1) L^i η (∑_{B_i(y')} ∑_{t < L^i} |J_c|) ‖e‖`. -/
theorem norm_levelLineSum_gaugeField_liftExactProfile_sub_le {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) {k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} (hgeom : IsMultiscaleGeometry L k Ω)
    {ϱ : ℝ} (hϱ : 2 * Fintype.card ι * ((L : ℝ) + 2) + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod n)) : SimpleGraph (ι → ZMod n)).dist x y : ℝ))
    (c c' : LevelBond (univ : Finset (ι → ZMod n)) L k Ω)
    {g : (ι → ZMod n) → unitary (𝔼 →L[ℂ] 𝔼)}
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {η : ℝ} (hη : 0 ≤ η)
    {b : ι → ZMod n} {R : ℕ} (hRn : R ≤ n)
    (hV : ∀ (z : ι → ZMod n) (μ : ι), (∀ ν, (z ν - b ν).val < R) → (z μ - b μ).val + 1 < R →
      ‖((gaugeLink g U ⟨z, μ⟩ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤ η)
    (hbox : ∀ (x : ι → ZMod n) (t : ℕ), blockCorner L c'.1.1.1 x = c'.1.1.2 →
      t < L ^ (c'.1.1.1 : ℕ) →
      (liftProfile L k Ω c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0 ∨
        ∃ r : LevelBond (univ : Finset (ι → ZMod n)) L k Ω, (c.1.1.1 : ℕ) + 1 = r.1.1.1 ∧
          blockLineSum L r.1.1.1 (liftProfile L k Ω c) r.1.2 r.1.1.2 ≠ 0 ∧
          liftProfile L k Ω r c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0) →
      ∀ ν, (c'.1.1.2 ν - b ν).val + 2 * L ^ (c'.1.1.1 : ℕ) ≤ R)
    (e : 𝔼) :
    ‖levelLineSum o L c'.1.1.1 U (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹)
        (fun p ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) * e p.2)) c'.1.1.2 c'.1.2 -
      (((g c'.1.1.2)⁻¹ : unitary (𝔼 →L[ℂ] 𝔼)) : 𝔼 →L[ℂ] 𝔼)
        ((((if c' = c then ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) else 0 : ℝ)) : ℂ) •
          e)‖ ≤
      (Fintype.card ι + 1) * (L : ℝ) ^ (c'.1.1.1 : ℕ) * η *
        ((∑ x ∈ univ.filter (fun x ↦ blockCorner L c'.1.1.1 x = c'.1.1.2),
          ∑ t ∈ range (L ^ (c'.1.1.1 : ℕ)),
            |liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n))|) * ‖e‖) := by
  have hL : 0 < L := hgeom.one_le
  rw [← blockLineSum_liftExactProfile o hgeom hϱ hsep c c']
  by_cases hread : ∃ x t, blockCorner L c'.1.1.1 x = c'.1.1.2 ∧ t < L ^ (c'.1.1.1 : ℕ) ∧
      liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) ≠ 0
  · obtain ⟨x, t, hx, ht, hJ⟩ := hread
    exact norm_levelLineSum_gaugeField_inv_sub_le_of_box ho ho' hL hη hRn hV
      (hbox x t hx ht (liftProfile_ne_zero_or_exists_of_liftExactProfile_ne_zero c hJ))
      (liftExactProfile c) e c'.1.2
  · have hz : ∀ x, blockCorner L c'.1.1.1 x = c'.1.1.2 → ∀ t, t < L ^ (c'.1.1.1 : ℕ) →
        liftExactProfile c c'.1.2 (x + t • (Pi.single c'.1.2 1 : ι → ZMod n)) = 0 :=
      fun x hx t ht ↦ by_contra fun h ↦ hread ⟨x, t, hx, ht, h⟩
    have hB : blockLineSum L c'.1.1.1 (liftExactProfile c) c'.1.2 c'.1.1.2 = 0 := by
      unfold blockLineSum
      exact sum_eq_zero fun x hx ↦ sum_eq_zero fun t ht ↦
        hz x (mem_filter.1 hx).2 t (mem_range.1 ht)
    have hQ : levelLineSum o L c'.1.1.1 U (gaugeField (fun p : (ι → ZMod n) × ι ↦ (g p.1)⁻¹)
        (fun p ↦ (liftExactProfile c p.1.2 p.1.1 : ℂ) * e p.2)) c'.1.1.2 c'.1.2 = 0 := by
      have hew : ∀ (z : ι → ZMod n) (ν : ι), euclideanField (fun p : ((ι → ZMod n) × ι) × κ ↦
          (liftExactProfile c p.1.2 p.1.1 : ℂ) * e p.2) (z, ν) =
          (liftExactProfile c ν z : ℂ) • e := fun z ν ↦ by
        ext a
        simp [euclideanField]
      unfold levelLineSum
      refine sum_eq_zero fun x hx ↦ sum_eq_zero fun t ht ↦ ?_
      rw [euclideanField_gaugeField, hew, hz x (mem_filter.1 hx).2 t (mem_range.1 ht),
        Complex.ofReal_zero, zero_smul, map_zero, map_zero]
    rw [hQ, hB, Complex.ofReal_zero, zero_smul, map_zero, sub_zero, norm_zero]
    positivity

end Column

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.exists_gaugeTransform_norm_sub_one_le_of_box'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.exists_gaugeTransform_norm_sub_one_le_of_box

/-- info:
'LatticeGauge.Multiscale.norm_levelLineSum_gaugeField_inv_sub_le_of_box'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_levelLineSum_gaugeField_inv_sub_le_of_box

/-- info:
'LatticeGauge.Multiscale.norm_levelLineSum_gaugeField_liftExactProfile_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.norm_levelLineSum_gaugeField_liftExactProfile_sub_le
