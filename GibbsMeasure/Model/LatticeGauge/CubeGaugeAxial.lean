/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.CornerBox

/-!
# The cube gauge condition from plaquette bounds

T. Bałaban, CMP 109 (1987), (1.12), in the reading of [CA] Def. 4.4, on the torus `(ℤ/n)^ι`: if
the plaquettes of the enlargement by one link of every box of span `s ≤ side` are within `δ` of
`1`, the axial gauge of the enlarged box (`exists_cornerBoxAxialGauge`) brings the links meeting
the box within `D = d (side + 3) δ` of `1` (`norm_sub_one_le_of_cornerBoxTransport_eq_one`), and
the arguments `Y = ξ⁻¹ arg (U^u)` of the gauge-transformed links satisfy the cube gauge condition
`HasCubeGauge` with any `b > (π / 2) D / |ξ|, π D / ξ²` (`hasCubeGauge_of_plaquette_le`). The gauge
is `G`-valued for a `G`-valued field: the axial gauge is built in `G`. The potentials lie in the
Lie algebra of `G` when `(π / 2) D < ε` for a radius `ε` below which every `x` with `exp x ∈ G`
lies in the Lie algebra; in finite dimension such an `ε > 0` exists
(`Unitary.exists_forall_norm_lt_exp_mem_imp_mem_lieAlgebra`, Cartan).

**The enlargement and the lift.** The links meeting a box (`LatticeLink.Meets`) have both end
points in its enlargement by one link (`exists_cornerBoxSite_of_meets`): the corner box of side
`s + 3` (number of sites; `latticeBox` has span `s`, that is `s + 1` sites per side) with corner
`x₀ - ∑ eᵢ`. Its axial gauge needs `s + 3 ≤ n`, the injectivity of its coordinates: on a whole
periodic cycle a flat field with holonomy `-1` around the cycle has no small potential (rs19
§17.4, (E5)).

## Source

Codex research note rs19 (`solution-r2.md` §5.2, (R4)–(R7), §17.4); harvest rs19–rs20 row K2.
The constants are those of `norm_sub_one_le_of_cornerBoxTransport_eq_one` (`d ℓ δ` for a box of
side `ℓ`) and of the argument (`‖arg u‖ ≤ (π/2) ‖u - 1‖`), not the (R6)–(R7) constants of the
logarithm series with the exchange count `(d - 1) s`.
-/

@[expose] public section

open scoped Real

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {n : ℕ}

/-- A sum of coordinate vectors with natural coefficients, evaluated at a direction. -/
theorem sum_nsmul_single_one_apply (t : ι → ℕ) (ν : ι) :
    (∑ i, t i • (Pi.single i 1 : ι → ZMod n)) ν = (t ν : ZMod n) := by
  simp [Finset.sum_apply, Pi.single_apply]

/-- **The links meeting a box lie in its enlargement**: a link meeting the box of span `s` with
corner `x₀` starts at a site of the corner box of side `s + 3` with corner `x₀ - ∑ eᵢ` and
does not leave it along its direction. -/
theorem exists_cornerBoxSite_of_meets {x₀ : ι → ZMod n} {s : ℕ} {l : LatticeLink (ι → ZMod n) ι}
    (hl : l.Meets (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ s)) :
    ∃ i : ι → Fin (s + 3), cornerBoxSite (x₀ - ∑ μ, Pi.single μ 1) i = l.site ∧
      (i l.dir : ℕ) + 1 < s + 3 := by
  have hc (ν : ι) : (x₀ - ∑ μ, (Pi.single μ 1 : ι → ZMod n)) ν = x₀ ν - 1 := by
    simp [Finset.sum_apply, Pi.single_apply]
  rcases hl with ⟨t₀, ht₀, hx⟩ | ⟨t₀, ht₀, hx⟩
  · refine ⟨fun ν ↦ ⟨t₀ ν + 1, by have := ht₀ ν; omega⟩, ?_, by have := ht₀ l.dir; simp; omega⟩
    funext ν
    rw [cornerBoxSite, hc, hx, Pi.add_apply, sum_nsmul_single_one_apply]
    push_cast
    ring
  · refine ⟨fun ν ↦ ⟨t₀ ν + 1 - if ν = l.dir then 1 else 0, by have := ht₀ ν; split <;> omega⟩,
      ?_, by have := ht₀ l.dir; simp; omega⟩
    funext ν
    have hxν := congrFun hx ν
    simp only [Pi.add_apply, sum_nsmul_single_one_apply, Pi.single_apply] at hxν
    rw [cornerBoxSite, hc]
    by_cases hν : ν = l.dir
    · subst hν
      simp only [ite_true, Nat.add_sub_cancel] at hxν ⊢
      linear_combination -hxν
    · simp only [hν, ite_false, Nat.sub_zero, add_zero] at hxν ⊢
      push_cast
      linear_combination -hxν

/-- **The cube gauge condition from plaquette bounds** (CMP 109 (1.12) in the reading of [CA]
Def. 4.4; rs19 (R4)–(R7)): on the torus `(ℤ/n)^ι` with `side + 3 ≤ n`, if the plaquettes of the
enlargement by one link of every box of span `s ≤ side` in `Ξ` are within `δ` of `1`, then with
`D = d (side + 3) δ < 2` the axial gauge of the enlarged box (built in `G`) and the potentials
`Y = ξ⁻¹ arg (U^u)` satisfy the cube gauge condition with any `b > (π / 2) D / |ξ|, π D / ξ²`,
provided `(π / 2) D < ε` for a radius `ε` of Cartan's theorem for `G` (`hε`; one exists in finite
dimension: `Unitary.exists_forall_norm_lt_exp_mem_imp_mem_lieAlgebra`). -/
theorem hasCubeGauge_of_plaquette_le [NeZero n] {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {ε : ℝ}
    (hε : ∀ x : A, ‖x‖ < ε → NormedSpace.exp x ∈ (↑) '' (G : Set (unitary A)) →
      x ∈ Unitary.lieAlgebra G hG)
    {Ξ : Set (ι → ZMod n)} {ξ : ℝ} (hξ : ξ ≠ 0) {side : ℕ} (hside : side + 3 ≤ n) {δ b : ℝ}
    {U : LatticeLink (ι → ZMod n) ι → unitary A} (hUG : ∀ l, U l ∈ G) (hδ0 : 0 ≤ δ)
    (hδ : ∀ (x₀ : ι → ZMod n) (s : ℕ), s ≤ side → latticeBox (Pi.single · 1) x₀ s ⊆ Ξ →
      ∀ p : LatticePlaquette (ι → ZMod n) ι, p.InCornerBox (x₀ - ∑ μ, Pi.single μ 1) (s + 3) →
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤ δ)
    (hD : Fintype.card ι * (side + 3) * δ < 2)
    (hDε : π / 2 * (Fintype.card ι * (side + 3) * δ) < ε)
    (hb₁ : π / 2 * (Fintype.card ι * (side + 3) * δ) < |ξ| * b)
    (hb₂ : π * (Fintype.card ι * (side + 3) * δ) < ξ ^ 2 * b) :
    HasCubeGauge (Pi.single · 1) G hG Ξ ξ side b U := by
  intro x₀ s hs hB
  obtain ⟨D, hD'⟩ : ∃ D : ℝ, D = Fintype.card ι * (side + 3) * δ := ⟨_, rfl⟩
  rw [← hD'] at hD hDε hb₁ hb₂
  obtain ⟨c, hc⟩ : ∃ c : ι → ZMod n, c = x₀ - ∑ μ, Pi.single μ 1 := ⟨_, rfl⟩
  have hnd : (Finset.univ : Finset ι).toList.Nodup := Finset.nodup_toList _
  have hmem (μ : ι) : μ ∈ (Finset.univ : Finset ι).toList :=
    Finset.mem_toList.2 (Finset.mem_univ μ)
  -- the axial gauge of the enlarged box, built in `G`
  obtain ⟨v, -, hv⟩ := exists_cornerBoxAxialGauge (G := G) hnd hmem (ℓ := s + 3) (by omega) c
    (fun l ↦ ⟨U l, hUG l⟩)
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod n) → unitary A, u = fun x ↦ (v x : unitary A) := ⟨_, rfl⟩
  have hV : gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U =
      G.subtype ∘ gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) v
        (fun l ↦ ⟨U l, hUG l⟩) := by
    funext l
    simp [hu, gaugeTransform_apply]
  have hT (i : ι → Fin (s + 3)) : cornerBoxTransport (Finset.univ : Finset ι).toList
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) c i = 1 := by
    rw [hV, cornerBoxTransport, ← map_pathHolonomy]
    have h := hv i
    rw [cornerBoxTransport] at h
    rw [h, map_one]
  have hUV (p : LatticePlaquette (ι → ZMod n) ι) (hp : p.InCornerBox c (s + 3)) :
      ‖((plaquetteHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p :
          unitary A) : A) - 1‖ ≤ δ := by
    rw [norm_plaquetteHolonomy_gaugeTransform_sub_one]
    exact hδ x₀ s hs hB p (hc ▸ hp)
  -- the links meeting the box
  have hlink (l : LatticeLink (ι → ZMod n) ι)
      (hl : l.Meets (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ s)) :
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :
        unitary A) : A) - 1‖ ≤ D := by
    obtain ⟨i, hi, hiμ⟩ := exists_cornerBoxSite_of_meets hl
    have h := norm_sub_one_le_of_cornerBoxTransport_eq_one hnd hmem hUV hδ0 hT i hiμ
    rw [hc, hi] at h
    refine h.trans ?_
    rw [hD']
    have hs' : (s : ℝ) ≤ side := by exact_mod_cast hs
    gcongr
    push_cast
    linarith
  have hξ0 : 0 < |ξ| := abs_pos.2 hξ
  have hY (l : LatticeLink (ι → ZMod n) ι)
      (hl : l.Meets (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ s)) :
      ‖((ξ⁻¹ • Unitary.argSelfAdjoint
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l) :
            selfAdjoint A) : A)‖ ≤ |ξ|⁻¹ * (π / 2 * D) := by
    rw [selfAdjoint.val_smul, norm_smul, Real.norm_eq_abs, abs_inv]
    gcongr
    exact (Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
      (mul_le_mul_of_nonneg_left (hlink l hl) (by positivity))
  refine ⟨u, fun l ↦ ξ⁻¹ • Unitary.argSelfAdjoint
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l), fun x ↦ ?_,
    fun l hl ↦ ⟨?_, ?_, ?_⟩, fun l ν hl ↦ ?_⟩
  · rw [hu]
    exact (v x).2
  · simp only [smul_smul, mul_inv_cancel₀ hξ, one_smul]
    exact (expUnitary_argSelfAdjoint ((hlink l hl).trans_lt hD)).symm
  · refine (hY l hl).trans_lt ?_
    rw [inv_mul_lt_iff₀ hξ0]
    exact hb₁
  · -- `i arg (U^u)` is small and exponentiates into `G`: Cartan
    set W := gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l
    have hW : W ∈ G := by
      simp only [W, gaugeTransform_apply, hu]
      exact G.mul_mem (G.mul_mem (v _).2 (hUG l)) (G.inv_mem (v _).2)
    have harg : Complex.I • ((Unitary.argSelfAdjoint W : selfAdjoint A) : A) ∈
        Unitary.lieAlgebra G hG := by
      refine hε _ ?_ ⟨W, hW, ?_⟩
      · rw [norm_smul, Complex.norm_I, one_mul]
        exact ((Unitary.norm_argSelfAdjoint_le_mul_norm_sub_one _).trans
          (mul_le_mul_of_nonneg_left (hlink l hl) (by positivity))).trans_lt hDε
      · rw [← selfAdjoint.expUnitary_coe, expUnitary_argSelfAdjoint ((hlink l hl).trans_lt hD)]
    rw [selfAdjoint.val_smul, smul_comm]
    exact (Unitary.lieAlgebra G hG).smul_mem ξ⁻¹ harg
  · have h₁ := hY _ hl.2.1
    have h₂ := hY l hl.1
    rw [latticeGrad_apply, norm_smul, Real.norm_eq_abs, abs_inv]
    calc |ξ|⁻¹ * ‖_‖ ≤ |ξ|⁻¹ * (|ξ|⁻¹ * (π / 2 * D) + |ξ|⁻¹ * (π / 2 * D)) := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add h₁ h₂)
      _ = π * D / ξ ^ 2 := by
          have hξ1 : |ξ| ≠ 0 := hξ0.ne'
          rw [← sq_abs ξ]
          field_simp
          ring
      _ < b := by
          have hξ2 : 0 < ξ ^ 2 := by
            rw [← sq_abs]
            exact pow_pos hξ0 2
          rw [div_lt_iff₀ hξ2]
          linarith

end LatticeGauge
