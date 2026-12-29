/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualChainTrace
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CollarTranslate
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.SlabMirror
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.SigmaBlock

/-!
# The reflection of the dual slab operators

A level `o'` of a chain with no photon site (`h x ≠ o'`, a link plane of a coordinate chain) is
crossed only by bonds of type `n + 1`: the crossing modes of the level are the pairs of a site of
key `2 o' - 1` and its neighbour of type `n + 1` of key `2 o' + 1`, at the heights `o' ∓ 1`, along
the unit normal (`crossing_of_chamberKey_link`). In the trivial field their crossing coefficients
are `(w_{n+1}/2)(ρ - j_σ)` upwards and `-(w_{n+1}/2)(ρ + j_σ)` downwards for equal spins
(`slabCross_link_apply`), of sign `-j_σ` for `w ≥ 0`, `|ρ| ≤ 1` (`slabCross_link_eq_mul_norm`),
and a weighted pair is a mirror pair of every reflection carrying the lower photon site moved by
the normal to the lower site read in the slab (`chamberReflect_link_of_slabCross_ne_zero`).

Hence **[LP1] `eq:slab-matrix-adjoint` across a link level**
(`symSlabFock_reflectLinkField_translate_link`): the slab from a site level to a link level and
the slab from that link level to the next site level, reflected into one another in the link
level, have adjoint symmetric slab Fock matrices `β 𝔑 α`, with the weights `α = √|c|`,
`β = -j_σ √|c|` of the trivial field at both levels.

**The reflection rule of a chain of two slabs** (`dualEntry_one_eq_conj`,
`dualKernel_one_eq_conjTranspose`, `transferOp_dualKernel_one_eq_adjoint`, [LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`): for a reflection `θ` of the cylinder carrying the
second slab of a chain onto the first (`h (θ x) = 2a - h x`), which carries the cells in the two
levels onto one another with orientation `1`, whose symmetric slab transfer matrices are adjoint and
which exchanges the Gram vectors of both levels (`upperGram_eq_lowerGram_slabMirrorVar` when it
fixes the cut cells of a level with orientation `-1`), the slab operator of the second slab on the
dual mirror spaces is the adjoint of that of the first. The fold of a coordinate chain at a link
plane (`AbelianGauge.transferOp_dualKernel_axisLink_one`) is an instance. With a sign `ε` of modulus
`1` on the Fock states of the closing level, the second slab operator is `U 𝔖₀⋆` for a unitary
`U` (`exists_transferOp_dualKernel_one_eq_comp_adjoint`).

**The twisted reflection rule** (`dualEntry_shear`, `exists_transferOp_dualKernel_shear`): for a
chain whose closing step is sheared, `s₂ - s₁ = v' + d` with `d` of height `0`, the reflected
variables of the second slab are those of the first with the closing mirror variables translated
by `d` (`slabMirrorVar_dualSlab_shear`, `slabWeight_slabMirrorVar_shear`; the collar and Gram
variables read through the translation, `dualMirrorTranslate`, `gramTranslate`,
`lowerGram_add_step`), and the second slab operator is `U 𝔖₀⋆`, `U` unitary (signs `σ`, a relabeling
`f` of the Fock states and the translation by `d`). The rules above are its instances with `d = 0`
(`dualEntry_one_eq_conj`, `exists_transferOp_dualKernel_one_eq_comp_adjoint`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §2.3 (`eq:reg-crossing-modes`), §4.2 (`eq:slab-matrix-adjoint`,
  `eq:slab-operator-rules`).
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell ExteriorAlgebra

namespace AffineSignedPerm

/-! ### The crossings of a link level -/

section Link

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
  {o' : ℤ} (hodd : ∀ x, h x ≠ o')

omit [AddCommGroup X] in
/-- An integer vector of square norm `1` with first coordinate `1` is the first unit vector. -/
theorem eq_single_zero_of_dotProduct_self_eq_one {w : Fin (n + 1) → ℤ} (hw : w ⬝ᵥ w = 1)
    (hw0 : w 0 = 1) : w = Pi.single 0 1 := by
  have hs : ∑ k : Fin n, w k.succ * w k.succ = 0 := by
    have := hw
    rw [dotProduct, Fin.sum_univ_succ, hw0] at this
    linarith
  have hz : ∀ k : Fin n, w k.succ = 0 := fun k ↦ by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_self_nonneg (w k.succ)).1 hs k
      (Finset.mem_univ k)
    exact mul_self_eq_zero.1 this
  funext k
  cases k using Fin.cases with
  | zero => simp [hw0]
  | succ k => simp [hz k]

include hm hh hodd in
/-- **The bonds crossing a link level are of type `n + 1` along the normal**: at a level `o'`
with no photon site, a bond from a chamber site of key `2 o' - 1` to one of key `2 o' + 1` is of
type `n + 1`, starts at the height `o' - 1`, and its site sees the normal as the first unit
vector (`r⁻¹ m = -wallNormal (n + 1)`, so the normal is axial). -/
theorem crossing_of_chamberKey_link {z z' : X × SignedPerm (Fin (n + 1))}
    (hz : chamberKey h m z = 2 * o' - 1) (hz' : chamberKey h m z' = 2 * o' + 1)
    {i : Fin (n + 2)} (hi : chamberNeighbor p z i = z') :
    i = Fin.last (n + 1) ∧ h z.1 = o' - 1 ∧
      z.2⁻¹ • m = (((-1 : ℤˣ) : ℤ)) • wallNormal (Fin.last (n + 1)) := by
  subst hi
  have hls := leadSign_inv_smul_eq_one_or hm z.2
  have hil : i = Fin.last (n + 1) := by
    by_contra hil
    have hfst := chamberNeighbor_fst_of_ne p z hil
    have hls' := leadSign_inv_smul_eq_one_or hm (chamberNeighbor p z i).2
    rw [chamberKey, hfst] at hz'
    rw [chamberKey] at hz
    exact hodd z.1 (by omega)
  subst hil
  have happ := inv_smul_chamberNeighbor_last_apply p z m
  have hfst : h (chamberNeighbor p z (Fin.last (n + 1))).1 =
      h z.1 + 2 / (m ⬝ᵥ m) * (z.2⁻¹ • m) 0 := by
    rw [chamberNeighbor_last_fst_eq, map_add, hh, dotProduct_smul_single_zero]
  have hw : (z.2⁻¹ • m) ⬝ᵥ (z.2⁻¹ • m) = m ⬝ᵥ m := SignedPerm.dotProduct_smul_smul _ _ _
  have hw0 := coord_eq_of_dotProduct_self_dvd (hw ▸ hm) 0
  have hc : (m ⬝ᵥ m = 1 ∧ 2 / (m ⬝ᵥ m) = 2) ∨ (m ⬝ᵥ m = 2 ∧ 2 / (m ⬝ᵥ m) = 1) := by
    rcases dotProduct_self_eq_one_or_two hm with h' | h' <;> simp [h']
  by_cases h0 : (z.2⁻¹ • m) 0 = 0
  · have hside : (chamberNeighbor p z (Fin.last (n + 1))).2⁻¹ • m = z.2⁻¹ • m := by
      ext k
      rw [happ]
      split_ifs with hk
      · rw [hk, h0, neg_zero]
      · rfl
    rw [chamberKey, hside, hfst, h0, mul_zero, add_zero] at hz'
    rw [chamberKey] at hz
    omega
  · have hs1 : leadSign (z.2⁻¹ • m) = (z.2⁻¹ • m) 0 :=
      leadSign_eq_of h0 fun k hk ↦ absurd hk (Fin.not_lt_zero k)
    have hs2 : leadSign ((chamberNeighbor p z (Fin.last (n + 1))).2⁻¹ • m) =
        -(z.2⁻¹ • m) 0 := by
      rw [leadSign_eq_of (j := 0) (by rw [happ, ite_eq_left rfl]; exact neg_ne_zero.2 h0)
        fun k hk ↦ absurd hk (Fin.not_lt_zero k), happ, ite_eq_left rfl]
    rw [chamberKey, hs2, hfst] at hz'
    rw [chamberKey, hs1] at hz
    have key : m ⬝ᵥ m = 1 ∧ (z.2⁻¹ • m) 0 = 1 ∧ h z.1 = o' - 1 := by
      rcases hw0 with h3 | h3 | h3
      · exact absurd h3 h0
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h3] at hz' <;> rw [h3] at hz <;>
          refine ⟨?_, h3, ?_⟩ <;> omega
      · rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h2, h3] at hz' <;> rw [h3] at hz <;> omega
    refine ⟨rfl, key.2.2, ?_⟩
    rw [eq_single_zero_of_dotProduct_self_eq_one (hw.trans key.1) key.2.1, wallNormal_last]
    funext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [hk]

variable [DecidableEq X] {Sp : Type*} [DecidableEq Sp] {γ : Fin (n + 1) → Matrix Sp Sp ℂ}
  {j : Sp → ℂ} (hJ : spinMatrix γ (unitNormal m) = diagonal j) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

include hm hh hodd hJ in
/-- **The crossing entries upwards across a link level**, in the trivial field: between a site of
key `2 o' - 1` and one of key `2 o' + 1`, `-(w_{n+1}/2)(ρ - j_σ)` for equal spins if the bond of
type `n + 1` joins them, and `0` otherwise. -/
theorem chamberDirac_siteAdd_crossing_up_link (v : X)
    {z z' : (X × SignedPerm (Fin (n + 1))) × Sp} (hz : chamberKey h m z.1 = 2 * o' - 1)
    (hz' : chamberKey h m z'.1 = 2 * o' + 1) :
    chamberDirac p γ w ρ M (fun _ ↦ 1) (siteAdd z v) (siteAdd z' v) =
      -if chamberNeighbor p z.1 (Fin.last (n + 1)) = z'.1 then
        ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * (if z.2 = z'.2 then (ρ : ℂ) - j z.2 else 0)
      else 0 := by
  rw [chamberDirac_apply,
    ite_eq_right (siteAdd_ne_of_chamberKey v (by rw [hz, hz']; omega)), zero_sub]
  congr 1
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · by_cases hc : chamberNeighbor p z.1 (Fin.last (n + 1)) = z'.1
    · obtain ⟨-, -, hσ⟩ := crossing_of_chamberKey_link hm hh hodd hz hz' hc
      rw [ite_eq_left ((chamberNeighbor_siteAdd_iff v z z' _).2 hc), ite_eq_left hc]
      have hph : bondPhase p (fun _ ↦ 1) (siteAdd z v).1 (Fin.last (n + 1)) = 1 := by
        simp [bondPhase]
      have hdir : bondDirection z.1.2 (Fin.last (n + 1)) = unitNormal m := by
        rw [bondDirection_eq_of_inv_smul_eq hσ]
        simp
      rw [hph, bondHopping_eq_spinMatrix]
      change (((1 : Circle) : ℂ)) * (((w _ / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 -
        spinMatrix γ (bondDirection z.1.2 _))) z.2 z'.2 = _
      rw [hdir, hJ]
      by_cases hs : z.2 = z'.2
      · rw [ite_eq_left hs, ← hs]
        simp
      · rw [ite_eq_right hs]
        simp [diagonal_apply_ne _ hs, one_apply_ne hs]
    · rw [ite_eq_right (fun h' ↦ hc ((chamberNeighbor_siteAdd_iff v z z' _).1 h')),
        ite_eq_right hc]
  · intro i _ hi
    exact ite_eq_right fun h' ↦ hi (crossing_of_chamberKey_link hm hh hodd hz hz'
      ((chamberNeighbor_siteAdd_iff v z z' i).1 h')).1
  · exact fun h' ↦ absurd (Finset.mem_univ _) h'

include hm hh hodd hJ in
/-- **The crossing entries downwards across a link level**, in the trivial field:
`-(w_{n+1}/2)(ρ + j_σ)` for equal spins if the bond of type `n + 1` joins the pair. -/
theorem chamberDirac_siteAdd_crossing_down_link (v : X)
    {z z' : (X × SignedPerm (Fin (n + 1))) × Sp} (hz : chamberKey h m z.1 = 2 * o' - 1)
    (hz' : chamberKey h m z'.1 = 2 * o' + 1) :
    chamberDirac p γ w ρ M (fun _ ↦ 1) (siteAdd z' v) (siteAdd z v) =
      -if chamberNeighbor p z.1 (Fin.last (n + 1)) = z'.1 then
        ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) * (if z.2 = z'.2 then (ρ : ℂ) + j z.2 else 0)
      else 0 := by
  rw [chamberDirac_apply,
    ite_eq_right (siteAdd_ne_of_chamberKey v (by rw [hz, hz']; omega)), zero_sub]
  congr 1
  have hsymm : ∀ i, chamberNeighbor p z'.1 i = z.1 ↔ chamberNeighbor p z.1 i = z'.1 := fun i ↦
    ⟨fun h' ↦ by rw [← h', chamberNeighbor_chamberNeighbor],
      fun h' ↦ by rw [← h', chamberNeighbor_chamberNeighbor]⟩
  rw [Finset.sum_eq_single (Fin.last (n + 1))]
  · by_cases hc : chamberNeighbor p z.1 (Fin.last (n + 1)) = z'.1
    · obtain ⟨-, -, hσ⟩ := crossing_of_chamberKey_link hm hh hodd hz hz' hc
      rw [ite_eq_left ((chamberNeighbor_siteAdd_iff v z' z _).2 ((hsymm _).2 hc)),
        ite_eq_left hc]
      have hph : bondPhase p (fun _ ↦ 1) (siteAdd z' v).1 (Fin.last (n + 1)) = 1 := by
        simp [bondPhase]
      have hdir : bondDirection z'.1.2 (Fin.last (n + 1)) = -unitNormal m := by
        rw [← hc, chamberNeighbor_snd, bondDirection_mul_wallReflection_right,
          bondDirection_eq_of_inv_smul_eq hσ]
        simp
      rw [hph, bondHopping_eq_spinMatrix]
      change (((1 : Circle) : ℂ)) * (((w _ / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 -
        spinMatrix γ (bondDirection z'.1.2 _))) z'.2 z.2 = _
      rw [hdir, spinMatrix_neg, hJ]
      by_cases hs : z.2 = z'.2
      · rw [ite_eq_left hs, ← hs]
        simp
      · rw [ite_eq_right hs]
        simp [diagonal_apply_ne _ (Ne.symm hs), one_apply_ne (Ne.symm hs)]
    · rw [ite_eq_right (fun h' ↦ hc ((hsymm _).1 ((chamberNeighbor_siteAdd_iff v z' z _).1 h'))),
        ite_eq_right hc]
  · intro i _ hi
    exact ite_eq_right fun h' ↦ hi (crossing_of_chamberKey_link hm hh hodd hz hz'
      ((hsymm i).1 ((chamberNeighbor_siteAdd_iff v z' z i).1 h'))).1
  · exact fun h' ↦ absurd (Finset.mem_univ _) h'

include hm hh hodd hJ in
/-- **The crossing coefficients of a link level in the trivial field** ([LP1]
`eq:reg-crossing-modes`): for the pair `(zl, zu)` of a site of key `2 o' - 1` and one of key
`2 o' + 1`, `(w_{n+1}/2)(ρ - j_σ)` for the mode `ε = 0` and `-(w_{n+1}/2)(ρ + j_σ)` for `ε = 1`,
if the bond of type `n + 1` joins the pair and the spins are equal, and `0` otherwise, at every
translation. -/
theorem slabCross_link_apply (v : X) (zl : keySite h m Sp (2 * o' - 1))
    (zu : keySite h m Sp (2 * o' + 1)) (ε : Fin 2) :
    slabCross h m p γ w ρ M (fun _ ↦ 1) v (toLex (toLex (zl, zu), ε)) =
      if ε = 0 then (if chamberNeighbor p zl.1.1 (Fin.last (n + 1)) = zu.1.1 then
          ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) *
            (if zl.1.2 = zu.1.2 then (ρ : ℂ) - j zl.1.2 else 0) else 0)
      else -(if chamberNeighbor p zl.1.1 (Fin.last (n + 1)) = zu.1.1 then
          ((w (Fin.last (n + 1)) / 2 : ℝ) : ℂ) *
            (if zl.1.2 = zu.1.2 then (ρ : ℂ) + j zl.1.2 else 0) else 0) := by
  simp only [slabCross, crossCoeff, ofLex_toLex]
  rw [chamberDirac_siteAdd_crossing_up_link hm hh hodd hJ w ρ M v zl.2 zu.2,
    chamberDirac_siteAdd_crossing_down_link hm hh hodd hJ w ρ M v zl.2 zu.2, neg_neg]
  split_ifs with hε <;> simp only [hε, ↓reduceIte]

include hm hh hodd hJ in
/-- **The crossing coefficients of a link level in the trivial field do not depend on the
translation.** -/
theorem slabCross_link_eq (v v' : X) :
    slabCross h m p γ w ρ M (fun _ ↦ 1) v (o' := o') =
      slabCross (Sp := Sp) h m p γ w ρ M (fun _ ↦ 1) v' := by
  funext q
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [slabCross_link_apply hm hh hodd hJ w ρ M, slabCross_link_apply hm hh hodd hJ w ρ M]

include hm hh hodd hJ in
/-- **The sign of a crossing coefficient of a link level is the sign of its upper spin**
([LP1] `eq:reg-crossing-modes`, positive `ω`): in the trivial field, for `w_{n+1} ≥ 0`,
`|ρ| ≤ 1` and `j_σ = ± 1`, `c = -j_{σᵤ} |c|`. -/
theorem slabCross_link_eq_mul_norm (hw : 0 ≤ w (Fin.last (n + 1))) (hρ : |ρ| ≤ 1)
    (hj : ∀ σ, j σ = 1 ∨ j σ = -1) (v : X) (q : chainMode h m Sp o' ×ₗ Fin 2) :
    slabCross h m p γ w ρ M (fun _ ↦ 1) v q =
      -j (ofLex (ofLex q).1).2.1.2 * (‖slabCross h m p γ w ρ M (fun _ ↦ 1) v q‖ : ℂ) := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [slabCross_link_apply hm hh hodd hJ w ρ M]
  simp only [ofLex_toLex]
  set W : ℝ := w (Fin.last (n + 1)) / 2 with hW
  have hW0 : 0 ≤ W := div_nonneg hw zero_le_two
  have hρ' := abs_le.1 hρ
  have hgen : ∀ r s : ℝ, (s = 1 ∨ s = -1) → 0 ≤ s * r → ∀ c : ℂ, c = (r : ℂ) →
      c = (s : ℂ) * (‖c‖ : ℂ) := fun r s hs hsr c hc ↦ by
    subst hc
    rw [Complex.norm_real, Real.norm_eq_abs]
    rcases hs with rfl | rfl
    · rw [one_mul] at hsr
      rw [abs_of_nonneg hsr]
      simp
    · rw [abs_of_nonpos (by linarith)]
      push_cast
      ring
  by_cases hb : chamberNeighbor p zl.1.1 (Fin.last (n + 1)) = zu.1.1
  · by_cases hs : zl.1.2 = zu.1.2
    · simp only [hb, hs, ↓reduceIte]
      rcases hj zu.1.2 with hjσ | hjσ <;> rw [hjσ] <;> split_ifs
      · exact (hgen (W * (ρ - 1)) (-1) (Or.inr rfl) (by nlinarith) _ (by push_cast; ring)).trans
          (by norm_num)
      · exact (hgen (-(W * (ρ + 1))) (-1) (Or.inr rfl) (by nlinarith) _
          (by push_cast; ring)).trans (by norm_num)
      · exact (hgen (W * (ρ + 1)) 1 (Or.inl rfl) (by nlinarith) _ (by push_cast; ring)).trans
          (by norm_num)
      · exact (hgen (-(W * (ρ - 1))) 1 (Or.inl rfl) (by nlinarith) _
          (by push_cast; ring)).trans (by norm_num)
    · simp only [hb, hs, ↓reduceIte, mul_zero, ite_self, neg_zero, norm_zero,
        Complex.ofReal_zero]
  · simp only [hb, ↓reduceIte, ite_self, neg_zero, norm_zero, Complex.ofReal_zero, mul_zero]

include hm hh hodd hJ in
/-- **A weighted crossing mode of a link level is a mirror pair** of every reflection `θ` with
linear part the reflection in the normal that carries the lower photon sites moved by the normal
to the lower photon sites moved by `v''` (`θ (x + p m) = x + v''` at the height `o' - 1`): if its
crossing coefficient in the trivial field does not vanish, the reflection of its upper site is its
lower site moved by `v''`, with the same spin. -/
theorem chamberReflect_link_of_slabCross_ne_zero
    {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
    (hθ : θ.signedPerm = SignedPerm.reflection m hm) {v'' : X}
    (hθl : ∀ x, h x = o' - 1 → θ.toFun (x + p m) = x + v'') (v : X)
    {q : chainMode h m Sp o' ×ₗ Fin 2} (hq : slabCross h m p γ w ρ M (fun _ ↦ 1) v q ≠ 0) :
    ((chamberReflect θ (ofLex (ofLex q).1).2.1.1, (ofLex (ofLex q).1).2.1.2) :
      (X × SignedPerm (Fin (n + 1))) × Sp) = siteAdd (ofLex (ofLex q).1).1.1 v'' := by
  obtain ⟨⟨μ, ε⟩, rfl⟩ := toLex.surjective q
  obtain ⟨⟨zl, zu⟩, rfl⟩ := toLex.surjective μ
  rw [slabCross_link_apply hm hh hodd hJ w ρ M] at hq
  simp only [ofLex_toLex]
  have hjoin : chamberNeighbor p zl.1.1 (Fin.last (n + 1)) = zu.1.1 := by
    by_contra hc
    apply hq
    simp [hc]
  have hs : zl.1.2 = zu.1.2 := by
    by_contra hc
    apply hq
    simp [hc]
  obtain ⟨-, hzl, hσ⟩ := crossing_of_chamberKey_link hm hh hodd zl.2 zu.2 hjoin
  have hm1 : zl.1.1.2 • (Pi.single 0 1 : Fin (n + 1) → ℤ) = m := by
    have h1 : zl.1.1.2⁻¹ • m = Pi.single 0 1 := by
      rw [hσ, wallNormal_last]
      funext k
      by_cases hk : k = 0
      · subst hk
        simp
      · simp [hk]
    rw [← h1, smul_inv_smul]
  have hR := reflection_mul_eq_mul_wallReflection_right hm hσ
  have hflip : zl.1.1.2 * (wallReflection (Fin.last (n + 1))).right *
      (wallReflection (Fin.last (n + 1))).right = zl.1.1.2 := by
    have := congrArg Prod.snd (chamberNeighbor_chamberNeighbor p zl.1.1 (Fin.last (n + 1)))
    simpa only [chamberNeighbor_snd] using this
  rw [← hjoin, ← hs]
  change (chamberReflect θ (chamberNeighbor p zl.1.1 (Fin.last (n + 1))), zl.1.2) =
    ((zl.1.1.1 + v'', zl.1.1.2), zl.1.2)
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · rw [chamberReflect_fst, chamberNeighbor_last_fst_eq, hm1, hθl _ hzl]
  · rw [chamberReflect_snd, chamberNeighbor_snd, ← mul_assoc, hθ, hR, hflip]

end Link

/-! ### The reflection of a slab from a site level to a link level -/

section LinkReflect

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (hm : m ⬝ᵥ m ∣ 2) {p : (Fin (n + 1) → ℤ) →+ X} (hh : ∀ v, h (p v) = 2 / (m ⬝ᵥ m) * (m ⬝ᵥ v))
  (hp : Function.Surjective p) {θ : LatticeReflection fun μ ↦ p (Pi.single μ 1)}
  (hθ : θ.signedPerm = SignedPerm.reflection m hm) (hθ0 : ∀ x, h x = 0 → θ.toFun x = x)
  [DecidableEq X] {Sp : Type*} [Fintype Sp] [DecidableEq Sp]
  {γ : Fin (n + 1) → Matrix Sp Sp ℂ} (hγ : ∀ μ, (γ μ).IsHermitian)
  (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) {j : Sp → ℂ}
  (hJ : spinMatrix γ (unitNormal m) = diagonal j) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]

include hm hh hp hθ hθ0 hγ hγγ hJ in
/-- **[LP1] `eq:slab-matrix-adjoint` across a link level, with the symmetric weights**: for the
slab from the site level `0` to the link level `a'` above `H = h v + a'` (no photon site at the
height `a'`) and the slab from `a'` to the site level `0` above `H' = h v'`, reflected into one
another by `θ_{v'} = θ + v'` (`θ` fixing the height `0`, `θ (x + v') = θ x - v'`,
`a' + H = h v'`) with `θ_{v'} (x + p m) = x + v` at the height `a' - 1`, the symmetric slab Fock
matrices `β 𝔑 α` with `α = √|c|`, `β = -j_σ √|c|` at both levels (`c` the crossing coefficients
of the level in the trivial field) of the reflected link field and of the link field are
adjoint. -/
theorem symSlabFock_reflectLinkField_translate_link (hj : ∀ σ, j σ = 1 ∨ j σ = -1) {v v' : X}
    (hv' : ∀ x, θ.toFun (x + v') = θ.toFun x - v') {a' H H' : ℤ} (hodd : ∀ x, h x ≠ a')
    (hθl : ∀ x, h x = a' - 1 → (θ.translate v' hv').toFun (x + p m) = x + v)
    (hH : H = h v + a') (hgap : 0 < H) (hH' : H' = h v' + 0) (hgap' : a' < H')
    (hc : a' + H = h v') [Fintype (chainBlockSite h m Sp 0 H)]
    [Fintype (chainBlockSite h m Sp a' H')] (u : CubicalCell X (Fin (n + 1)) 1 → Circle) :
    fockWeight (fun q : chainMode h m Sp a' ×ₗ Fin 2 ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M (reflectLinkField (θ.translate v' hv') u)
          a' H') 1 v' hH' hgap' *
        fockWeight (fun q : chainMode h m Sp 0 ×ₗ Fin 2 ↦
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) =
      (fockWeight (fun q : chainMode h m Sp 0 ×ₗ Fin 2 ↦ -j (ofLex (ofLex q).1).2.1.2 *
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)) *
        slabFock h m (slabBlockMatrix h m p γ w ρ M u 0 H) 1 v hH hgap *
        fockWeight (fun q : chainMode h m Sp a' ×ₗ Fin 2 ↦
          (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ)))ᴴ := by
  have hθv : (θ.translate v' hv').signedPerm = SignedPerm.reflection m hm := by
    rw [LatticeReflection.signedPerm_translate, hθ]
  have hθh : ∀ x, h ((θ.translate v' hv').toFun x) = h v' - h x := fun x ↦ by
    rw [LatticeReflection.translate_toFun, map_add,
      height_toFun_of_level hm hh hp hθ ⟨0, map_zero h⟩ hθ0]
    ring
  have hjj : ∀ σ, j σ * j σ = 1 := fun σ ↦ by rcases hj σ with h' | h' <;> rw [h'] <;> norm_num
  have hstar : ∀ σ, star (j σ) = j σ := fun σ ↦ by
    rcases hj σ with h' | h' <;> rw [h'] <;> simp
  have hroot : ∀ {o' : ℤ} (q : chainMode h m Sp o' ×ₗ Fin 2),
      (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ) ≠ 0 →
        slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q ≠ 0 :=
    fun q hq hc ↦ hq (by rw [hc, norm_zero, Real.sqrt_zero, Complex.ofReal_zero])
  refine fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight hm hθv hθh Sp hγ hγγ hJ w ρ M
    hjj (a := 0) (b := H) (a' := a') (b' := H') (by omega) (by omega) hH hgap hH' hgap' u 1 1
    (slabReflectIns_one hm hθv hθh Sp _ _).symm ?_ ?_ ?_ ?_
  · intro q
    simp only [Complex.star_def, Complex.conj_ofReal]
    linear_combination (√‖slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q‖ : ℂ) * hjj _
  · intro q
    by_cases hc : slabCross h m p γ w ρ M (fun _ ↦ 1) 0 q = 0
    · simp [hc]
    · have hq := eq_chamberReflect_of_slabCross_ne_zero hm hh hp hθ ⟨0, map_zero h⟩ hθ0 hJ w ρ M _
        0 hc
      have hs : (ofLex (ofLex q).1).2.1.2 = (ofLex (ofLex q).1).1.1.2 := by rw [hq]
      simp only [star_mul', star_neg, hstar, Complex.star_def, Complex.conj_ofReal, hs]
      ring
  · intro q hq
    refine Subtype.ext ?_
    rw [chainBlockReflect_apply]
    exact chamberReflect_link_of_slabCross_ne_zero hm hh hodd hJ w ρ M hθv hθl 0 (hroot q hq)
  · intro q hq
    have hq' := eq_chamberReflect_of_slabCross_ne_zero hm hh hp hθ ⟨0, map_zero h⟩ hθ0 hJ w ρ M _ 0
      (hroot q (by rintro h0; exact hq (by rw [h0, mul_zero])))
    refine Subtype.ext ?_
    rw [chainBlockReflect_apply]
    change (chamberReflect (θ.translate v' hv') ((ofLex (ofLex q).1).1.1.1.1 + v',
      (ofLex (ofLex q).1).1.1.1.2), (ofLex (ofLex q).1).1.1.2) = (ofLex (ofLex q).1).2.1
    rw [hq']
    simp [chamberReflect, hv']

end LinkReflect

end AffineSignedPerm

/-! ### The reflection rule of a chain of two slabs -/

namespace AbelianGauge

open AffineSignedPerm

section Gram

variable {X ι : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [Fintype ι]
  {h : X →+ ℤ} {e : ι → X} {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {k : ℕ}
  (θ : LatticeReflection e) (r : ℝ) {a : ℤ} (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)

include hθ in
/-- **The Gram vectors of a level are exchanged by a reflection fixing its cut cells**: if the
reflection carries every cell `v + σ` cut by the upper level of the slab below (read through `v`)
to the cell `σ` cut by the lower level of the slab above, with orientation `-1`, and the reversal
indicator of the window of the slab below is closed at `v + σ`
(`CubicalCochain.coboundary_reversalIndicator_eq_zero`), the Gram vector of the slab above
at its lower level is that of the reflected variables at the upper level of the slab below, with
the same charge. -/
theorem upperGram_eq_lowerGram_slabMirrorVar {v : X} {o o' H' : ℤ} (hoH : o + H' = 2 * a)
    (hHo : h v + o' + o' = 2 * a)
    (hcut : ∀ n, ∀ σ ∈ cutCells e hfin o' n, θ.cellMap (cellTranslate v σ) = σ ∧
      cellSign θ (cellTranslate v σ) = -1)
    (hface : ∀ σ ∈ cutCells e hfin o' (k + 1),
      coboundary e k (reversalIndicator hfin θ 0 o (h v + o') k) (cellTranslate v σ) = 0)
    (c : cutCells e hfin o' k → ℤ) (D : SlabCellVar e hfin 0 ℝ ℤ k o' H')
    (η : GramVar e hfin o' k) :
    upperGram e hfin r c D η =
      lowerGram e hfin r v o' c (slabMirrorVar θ r hθ hoH hHo D) η := by
  unfold upperGram lowerGram
  rw [cutLower_slabMirrorVar_fst θ r hθ hoH hHo (hcut _) hface D,
    cutLower_slabMirrorVar_snd θ r hθ hoH hHo (hcut _) D]

end Gram

/-! ### The Gram vectors of a level translated along the mirrors -/

section GramReindex

variable {S C L S' C' L' : Type*} [Fintype S] [Fintype C] [Fintype L] [Fintype S'] [Fintype C']
  [Fintype L'] {r : ℝ}

/-- **The Gaussian of a flux configuration is invariant under a relabeling of the plaquettes.** -/
theorem gramTerm_comp (eS : S' ≃ S) (t : S → ℝ) (z : S → ℤ) (s : S → ℝ) :
    gramTerm r (t ∘ eS) (z ∘ eS) (s ∘ eS) = gramTerm r t z s := by
  unfold gramTerm
  exact Equiv.prod_comp eS fun σ ↦ ENNReal.ofReal (Real.exp (-(t σ + r * z σ - s σ) ^ 2))

/-- **The Gram vector of one half is invariant under a relabeling** of the plaquettes and cubes
compatible with the incidence matrix. -/
theorem crossingGram_submatrix (eC : C' ≃ C) (eS : S' ≃ S) (D : Matrix C S ℤ) (t : S → ℝ)
    (κ : C → ℤ) (s : S → ℝ) (w : C → ℤ) :
    crossingGram r (D.submatrix eC eS) (t ∘ eS) (κ ∘ eC) (s ∘ eS) (w ∘ eC) =
      crossingGram r D t κ s w := by
  unfold crossingGram
  rw [← (Equiv.arrowCongr eS.symm (Equiv.refl ℤ)).tsum_eq]
  refine tsum_congr fun z ↦ ?_
  have hz : (Equiv.arrowCongr eS.symm (Equiv.refl ℤ)) z = z ∘ eS := rfl
  have hzz : (z ∘ eS) ∘ eS.symm = z := funext fun x ↦ by simp
  rw [hz, Matrix.submatrix_mulVec_equiv, hzz, gramTerm_comp]
  have hiff : κ ∘ eC + (D *ᵥ z) ∘ eC = w ∘ eC ↔ κ + D *ᵥ z = w := by
    refine ⟨fun h ↦ funext fun c ↦ ?_, fun h ↦ by rw [← h]; rfl⟩
    simpa using congrFun h (eC.symm c)
  simp only [hiff]

/-- **The Gram vector of one half of the charged crossing is invariant under a relabeling** of
the cut links, plaquettes and cubes compatible with the two incidence matrices. -/
theorem chargedGram_submatrix (eL : L' ≃ L) (eS : S' ≃ S) (eC : C' ≃ C) (D₁ : Matrix S L ℤ)
    (D₂ : Matrix C S ℤ) (c : L → ℤ) (t : S → ℝ) (κ : C → ℤ) (s : S → ℝ) (w : C → ℤ) :
    chargedGram r (D₁.submatrix eS eL) (D₂.submatrix eC eS) (c ∘ eL) (t ∘ eS) (κ ∘ eC)
        (s ∘ eS) (w ∘ eC) =
      chargedGram r D₁ D₂ c t κ s w := by
  unfold chargedGram
  set Φ : (L → ℝ) ≃ᵐ (L' → ℝ) := MeasurableEquiv.arrowCongr' eL.symm (MeasurableEquiv.refl ℝ)
  have hΦ : MeasurePreserving Φ volume volume :=
    measurePreserving_arrowCongr' (fun _ ↦ volume) (fun _ ↦ volume) eL.symm
      (MeasurableEquiv.refl ℝ) fun _ ↦ MeasurePreserving.id _
  have hΦa : ∀ a, Φ a = a ∘ eL := fun a ↦ rfl
  have hpre : Φ ⁻¹' (Set.univ.pi fun _ : L' ↦ Set.Ioc (-(r / 2)) (-(r / 2) + r)) =
      Set.univ.pi fun _ : L ↦ Set.Ioc (-(r / 2)) (-(r / 2) + r) := by
    ext a
    simp only [Set.mem_preimage, Set.mem_univ_pi, hΦa, Function.comp_apply]
    exact ⟨fun h b ↦ by simpa using h (eL.symm b), fun h b' ↦ h (eL b')⟩
  rw [← hΦ.setIntegral_preimage_emb Φ.measurableEmbedding, hpre]
  congr 1
  funext a
  have hsum : ∑ b, ((c ∘ eL) b : ℝ) * (Φ a) b = ∑ b, (c b : ℝ) * a b :=
    Equiv.sum_comp eL fun b ↦ (c b : ℝ) * a b
  have hmul : (D₁.submatrix eS eL).map (Int.cast : ℤ → ℝ) *ᵥ Φ a =
      ((D₁.map (Int.cast : ℤ → ℝ)) *ᵥ a) ∘ eS := by
    rw [← Matrix.submatrix_map, Matrix.submatrix_mulVec_equiv, hΦa]
    congr 2
    funext x
    simp
  rw [hsum, hmul, show t ∘ eS + ((D₁.map (Int.cast : ℤ → ℝ)) *ᵥ a) ∘ eS =
    (t + (D₁.map (Int.cast : ℤ → ℝ)) *ᵥ a) ∘ eS from rfl, crossingGram_submatrix]

end GramReindex

section GramTranslate

variable {X ι : Type*} [AddCommGroup X] [Fintype ι] {h : X →+ ℤ} {e : ι → X}
  {hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite} {w : X} (hw : h w = 0)

variable (e hfin) in
/-- **The Gram variables of a level read through the translation of its cut cells by `-w`**
(`w` of height `0`): `η ↦ η ∘ τ_{-w}`. -/
def gramTranslate (a : ℤ) (k : ℕ) : GramVar e hfin a k ≃ᵐ GramVar e hfin a k :=
  (MeasurableEquiv.arrowCongr' (cutCellTranslate e hfin hw a (k + 1))
    (MeasurableEquiv.refl ℝ)).prodCongr
    (MeasurableEquiv.arrowCongr' (cutCellTranslate e hfin hw a (k + 2))
      (MeasurableEquiv.refl ℤ))

theorem gramTranslate_apply {a : ℤ} {k : ℕ} (η : GramVar e hfin a k) :
    gramTranslate e hfin hw a k η =
      (η.1 ∘ (cutCellTranslate e hfin hw a (k + 1)).symm,
        η.2 ∘ (cutCellTranslate e hfin hw a (k + 2)).symm) :=
  rfl

/-- **The translation of the Gram variables preserves the Gram measure.** -/
theorem measurePreserving_gramTranslate (q : ℝ) (a : ℤ) (k : ℕ) :
    MeasurePreserving (gramTranslate e hfin hw a k) (gramMeasure e hfin q a k)
      (gramMeasure e hfin q a k) := by
  unfold gramMeasure
  refine MeasurePreserving.smul_measure ?_ _
  rw [volume_pi, Measure.restrict_pi_pi]
  exact (measurePreserving_arrowCongr' _ _ _ _ fun _ ↦ MeasurePreserving.id _).prod
    (MeasurableEquiv.measurePreserving_count _)

/-- **The translation by `0` fixes the Gram variables.** -/
theorem gramTranslate_zero_apply (a : ℤ) (k : ℕ) (η : GramVar e hfin a k) :
    gramTranslate e hfin (map_zero h) a k η = η := by
  rw [gramTranslate_apply, cutCellTranslate_zero, cutCellTranslate_zero]
  rfl

variable [LinearOrder ι] [DecidableEq X]

/-- **The Gram vector of a slab with the step `v + w` at its upper level** is that of the slab
with the step `v` at the charge and the Gram variables translated by `w` (`w` of height `0`). -/
theorem lowerGram_add_step (q : ℝ) (v : X) (a : ℤ) {o H : ℤ} {k : ℕ}
    (c : cutCells e hfin a k → ℤ) (D : SlabCellVar e hfin 0 ℝ ℤ k o H) (η : GramVar e hfin a k) :
    lowerGram e hfin q (v + w) a c D η =
      lowerGram e hfin q v a (c ∘ (cutCellTranslate e hfin hw a k).symm) D
        (gramTranslate e hfin hw a k η) := by
  unfold lowerGram
  rw [cutLower_add_step hw, cutLower_add_step hw, gramTranslate_apply]
  conv_rhs => rw [← chargedGram_submatrix (cutCellTranslate e hfin hw a k)
    (cutCellTranslate e hfin hw a (k + 1)) (cutCellTranslate e hfin hw a (k + 2))]
  rw [cellIncidence_submatrix_cutCellTranslate hw, cellIncidence_submatrix_cutCellTranslate hw]
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

end GramTranslate

/-! ### The sheared closing slab: the photon side -/

section Shear

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} (p : (Fin (n + 1) → ℤ) →+ X)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {s : Fin (0 + 2 + 1) → X} {O : Type*}
  (ofs : O → ℤ) {q : Fin (0 + 2 + 1) → O} {d : X} (hd : h d = 0)

/-- **The dual mirror variables translated by `d`** (of height `0`): the cells in the level and
the Gram variables of the cells cut by it read through the translation by `-d`. -/
noncomputable def dualMirrorTranslate (c : O) :
    DualMirrorVar p hfin ofs c ≃ᵐ DualMirrorVar p hfin ofs c :=
  (collarTranslate (fun i ↦ p (Pi.single i 1)) hfin 0 hd ℝ ℤ 1 (ofs c)).prodCongr
    (gramTranslate (fun i ↦ p (Pi.single i 1)) hfin hd (ofs c) 1)

/-- **The translation of the dual mirror variables preserves the dual mirror measure.** -/
theorem measurePreserving_dualMirrorTranslate (c : O) :
    MeasurePreserving (dualMirrorTranslate p hfin ofs hd c) (dualMirrorMeasure p hfin r ofs c)
      (dualMirrorMeasure p hfin r ofs c) :=
  (measurePreserving_collarTranslate hd (boxReal r 0) (Measure.count : Measure ℤ) (ofs c)).prod
    (measurePreserving_gramTranslate hd r (ofs c) 1)

/-- **The translation by `0` fixes the dual mirror variables.** -/
theorem dualMirrorTranslate_zero_apply (c : O) (ξ : DualMirrorVar p hfin ofs c) :
    dualMirrorTranslate p hfin ofs (map_zero h) c ξ = ξ :=
  Prod.ext (collarTranslate_zero_apply (ofs c) ξ.1) (gramTranslate_zero_apply (ofs c) 1 ξ.2)

variable (θ : LatticeReflection fun i ↦ p (Pi.single i 1)) {a : ℤ}
  (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)
  (hoH : ofs (q 0) + (chainHeight (h := h) s 1 + ofs (q 2)) = 2 * a)
  (hHo : chainHeight (h := h) s 0 + ofs (q 1) + ofs (q 1) = 2 * a)

/-- **The reflected variables of the sheared second slab** (step `s₂ - s₁ = v' + d`), assembled
from the dual mirror variables: if the reflection carries the cells in the lower level of the
first slab to their translates by `v'` and the cells in its upper level, read from the first slab,
to themselves, with orientation `1`, the reflected variables of the second slab are those of the
first assembled from the exchanged mirror variables, the closing one translated by `d`, and the
reflected interior. -/
theorem slabMirrorVar_dualSlab_shear (hq : q (Fin.last (0 + 2)) = q 0)
    (hgap : ∀ j : Fin (0 + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    {v' : X} (hs2 : s 2 - s 1 = v' + d)
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate v' c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (ξl : DualMirrorVar p hfin ofs (q 1))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q 1))
      (chainHeight (h := h) s 1 + ofs (q 2)))
    (ξs : DualMirrorVar p hfin ofs (q 0)) :
    slabMirrorVar θ r hθ hoH hHo (dualSlab p hfin ofs (s := s) (q := q) 1 ξl y ξs) =
      dualSlab p hfin ofs (s := s) (q := q) 0 (dualMirrorTranslate p hfin ofs hd (q 0) ξs)
        (mirrorInterior θ r hθ hoH hHo y) ξl := by
  have h0 : h (s 0) + ofs (q 0) + 2 < h (s 1) + ofs (q 1) := hgap 0
  have h1 : h (s 1) + ofs (q 1) + 2 < h (s 2) + ofs (q 2) := hgap 1
  have hq2 : ofs (q 2) = ofs (q 0) := by rw [show (2 : Fin (0 + 2 + 1)) = Fin.last _ from rfl, hq]
  have hv' : h v' = h (s 2 - s 1) := by rw [hs2, map_add, hd, add_zero]
  have key : ∀ v'' : X, v'' = v' + d →
      slabMirrorVar θ r hθ hoH hHo (slabAssemble (fun i ↦ p (Pi.single i 1)) hfin 0 v''
        (ofs (q 1)) (ofs (q 0)) (chainHeight (h := h) s 1 + ofs (q 2)) ξl.1 y ξs.1) =
      dualSlab p hfin ofs (s := s) (q := q) 0 (dualMirrorTranslate p hfin ofs hd (q 0) ξs)
        (mirrorInterior θ r hθ hoH hHo y) ξl := by
    rintro _ rfl
    refine (congrArg (slabMirrorVar θ r hθ hoH hHo)
      (slabAssemble_add_step hd v' _ _ _ ξl.1 y ξs.1)).trans ?_
    exact slabMirrorVar_slabAssemble θ r hθ le_rfl (Or.inl rfl) (v := s 1 - s 0) (v' := v')
      (o := ofs (q 0)) (o' := ofs (q 1)) rfl (by rw [hq2, hv']; rfl) hoH hHo
      (by rw [map_sub]; omega) (by rw [hv', map_sub]; omega) hcol hcol' ξl.1 y _
  exact key _ hs2

include hd in
/-- **The slab weight of the reflected variables of the sheared second slab** is its own slab
weight: the slab weight does not see the translation `d` of the upper collar. -/
theorem slabWeight_slabMirrorVar_shear (hq : q (Fin.last (0 + 2)) = q 0)
    (hgap : ∀ j : Fin (0 + 2),
      h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))
    {v' : X} (hs2 : s 2 - s 1 = v' + d)
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate v' c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (D : ChainSlabVar p ofs hfin 0 s q 1) :
    slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) (s 1 - s 0) (ofs (q 1))
        (slabMirrorVar θ r hθ hoH hHo D) =
      slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) (s 2 - s 1) (ofs (q 0))
        D := by
  have h0 : h (s 0) + ofs (q 0) + 2 < h (s 1) + ofs (q 1) := hgap 0
  have hq2 : ofs (q 2) = ofs (q 0) := by rw [show (2 : Fin (0 + 2 + 1)) = Fin.last _ from rfl, hq]
  have hv' : h v' = h (s 2 - s 1) := by rw [hs2, map_add, hd, add_zero]
  rw [hs2, slabWeight_add_step hd r (fun _ ↦ 1 / 4) (fun _ ↦ rfl) v' (ofs (q 0)) D]
  exact slabWeight_slabMirrorVar θ r hθ le_rfl (v := s 1 - s 0) (v' := v') (o := ofs (q 0))
    (o' := ofs (q 1)) rfl (by rw [hq2, hv']; rfl) hoH hHo (by rw [map_sub]; omega)
    (fun c hc ↦ (hcol 2 c hc).1) (fun c hc ↦ (hcol' 2 c hc).1) hcube hcube' D

end Shear



section TwoSlabRule

open scoped ComplexConjugate

variable {n : ℕ} {X T : Type*} [AddCommGroup X] [AddCommGroup T] {h : X →+ ℤ}
  {m : Fin (n + 1) → ℤ} (p : (Fin (n + 1) → ℤ) →+ X) (π : X →+ T)
  (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) {s : Fin (0 + 2 + 1) → X}
  {O : Type*} [DecidableEq O] (ofs : O → ℤ) {q : Fin (0 + 2 + 1) → O} {d : X} (hd : h d = 0)
  [DecidableEq X] {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ)
  (w : Fin (n + 2) → ℝ) (ρ M : ℝ) (τ : CubicalCell T (Fin (n + 1)) 1 → Circle)
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  [∀ j, Fintype (chainBlockSite h m Sp (ofs (q j.castSucc))
    (chainHeight (h := h) s j + ofs (q j.succ)))]
  (α β : (o : O) → chainMode h m Sp (ofs o) ×ₗ Fin 2 → ℂ)
  (θ : LatticeReflection fun i ↦ p (Pi.single i 1)) {a : ℤ}
  (hθ : ∀ x, h (θ.toFun x) = 2 * a - h x)
  (hoH : ofs (q 0) + (chainHeight (h := h) s 1 + ofs (q 2)) = 2 * a)
  (hHo : chainHeight (h := h) s 0 + ofs (q 1) + ofs (q 1) = 2 * a)
  (hq : q (Fin.last (0 + 2)) = q 0)
  (hgap : ∀ j : Fin (0 + 2),
    h (s j.castSucc) + ofs (q j.castSucc) + 2 < h (s j.succ) + ofs (q j.succ))

/-- **The twisted reflection rule of the dual slab entries of a chain of two slabs** (reduction
of [LP1] `eq:slab-operator-rules`, sheared form: the reflection composed with the translation by
`d`, to `hF`, `hG₁`, `hG₂`): for a chain whose
closing step is sheared, `s₂ - s₁ = v' + d` (`h d = 0`), a reflection `θ` carrying the cells in
the levels as in `slabMirrorVar_dualSlab_shear`, with no cube in a level, the symmetric slab
transfer matrix of the second slab with its even Grassmann insertion `G₁` `σ` times the conjugate
of that of the first with `G₀` at the reflected variables and the relabeled Fock states `f K'`
(`hF`; for `G₁ = Θ G₀`, `slabReflectIns`, this is the content of
`fockWeight_mul_slabFock_reflectLinkField_mul_fockWeight`), the Gram vectors of the shared level
exchanged (`hG₁`) and those of the closing level exchanged up to the translation of the Gram
variables by `d` (`hG₂`), the entry of the second dual slab kernel between `K` and `K'` at
`ξ_l, y, ξ_s` is `σ(K')` times the conjugate of the entry of the first between `f K'` and `K` at
`ξ_s` translated by `d`, `Θ y` and `ξ_l`. -/
theorem dualEntry_shear {v' : X} (hs2 : s 2 - s 1 = v' + d)
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate v' c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (f : (c : O) → Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2) ≃
      Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
    (σ : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) → ℂ)
    (G : (l : Fin (0 + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (hF : ∀ (D : ChainSlabVar p ofs hfin 0 s q 1)
      (K : Finset (chainMode h m Sp (ofs (q 1)) ×ₗ Fin 2))
      (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2)),
      chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 1 D (G 1 D) ⟨q 1, K⟩ ⟨q 0, K'⟩ =
        σ ⟨q 0, K'⟩ * conj (chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 0
          (slabMirrorVar θ r hθ hoH hHo D) (G 0 (slabMirrorVar θ r hθ hoH hHo D))
          ⟨q 0, f (q 0) K'⟩ ⟨q 1, K⟩))
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 1)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 1)) 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 1 - s 0) (ofs (q 1)) c
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (D : ChainSlabVar p ofs hfin 0 s q 1)
      (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2))
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 0)) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 2 - s 1) (ofs (q 0))
          (fockCharge h m p hfin K') D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin (f (q 0) K'))
          (slabMirrorVar θ r hθ hoH hHo D)
          (gramTranslate (fun i ↦ p (Pi.single i 1)) hfin hd (ofs (q 0)) 1 η))
    (ξl : DualMirrorVar p hfin ofs (q 1))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q 1))
      (chainHeight (h := h) s 1 + ofs (q 2)))
    (ξs : DualMirrorVar p hfin ofs (q 0))
    (K : Finset (chainMode h m Sp (ofs (q 1)) ×ₗ Fin 2))
    (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2)) :
    dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
      G 1 ξl y ξs K K' =
      σ ⟨q 0, K'⟩ * conj (dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
        G 0
        (dualMirrorTranslate p hfin ofs hd (q 0) ξs) (mirrorInterior θ r hθ hoH hHo y) ξl
        (f (q 0) K') K) := by
  have hD := slabMirrorVar_dualSlab_shear p hfin r ofs hd θ hθ hoH hHo hq hgap hs2 hcol hcol' ξl
    y ξs
  set D := dualSlab p hfin ofs (s := s) (q := q) 1 ξl y ξs with hDdef
  have e1 : slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) (s 2 - s 1)
      (ofs (q 0)) D =
      slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4) (s 1 - s 0) (ofs (q 1))
        (slabMirrorVar θ r hθ hoH hHo D) := by
    rw [slabWeight_slabMirrorVar_shear p hfin r ofs hd θ hθ hoH hHo hq hgap hs2 hcol hcol' hcube
      hcube' D]
  have e2 := hF D K K'
  have e3 := hG₁ (fockCharge h m p hfin K) D ξl.2
  have e4 := hG₂ D K' ξs.2
  have key : ∀ (a₁ a₀ : ℝ) (b₁ b₀ c₁ c₀ e₁ e₀ x : ℂ), a₁ = a₀ → b₁ = x * conj b₀ → c₁ = e₀ →
      e₁ = c₀ → (a₁ : ℂ) * b₁ * c₁ * conj e₁ = x * conj ((a₀ : ℂ) * b₀ * c₀ * conj e₀) := by
    intro a₁ a₀ b₁ b₀ c₁ c₀ e₁ e₀ x ha hb hc he
    rw [ha, hb, hc, he, map_mul, map_mul, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  unfold dualEntry
  rw [← hD]
  exact key _ _ _ _ _ _ _ _ _ e1 e2 e3 e4

/-- **The reflection rule of the dual slab entries of a chain of two slabs** (reduction of [LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, at the level of the entries, to `hF`, `hG₁`, `hG₂`;
`dualEntry_shear` with `d = 0`): for a reflection `θ` of the cylinder carrying the second slab
onto the first (`h (θ x) = 2a - h x`), which carries the cells in the two levels as in
`slabMirrorVar_dualSlab_shear` with `d = 0`, with no plaquette in a level, whose
symmetric slab transfer matrices with the insertions `G₁` and `G₀` at the reflected variables are
adjoint (`hF`) and which exchanges the Gram vectors of both levels (`hG₁` at the shared level,
`hG₂` at the closing level), the entry of the second dual slab kernel between the
Fock states `K` and `K'` at the mirror variables `ξ_l, y, ξ_s` is the conjugate of the entry of
the first between `K'` and `K` at `ξ_s, Θ y, ξ_l`. -/
theorem dualEntry_one_eq_conj
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate (s 2 - s 1) c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (G : (l : Fin (0 + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (hF : ∀ D : ChainSlabVar p ofs hfin 0 s q 1,
      chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 1 D (G 1 D) =
        (chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 0
          (slabMirrorVar θ r hθ hoH hHo D) (G 0 (slabMirrorVar θ r hθ hoH hHo D)))ᴴ)
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 1)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 1)) 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 1 - s 0) (ofs (q 1)) c
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 0)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 0)) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 2 - s 1) (ofs (q 0)) c D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r c (slabMirrorVar θ r hθ hoH hHo D) η)
    (ξl : DualMirrorVar p hfin ofs (q 1))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q 1))
      (chainHeight (h := h) s 1 + ofs (q 2)))
    (ξs : DualMirrorVar p hfin ofs (q 0))
    (K : Finset (chainMode h m Sp (ofs (q 1)) ×ₗ Fin 2))
    (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2)) :
    dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
      G 1 ξl y ξs K K' =
      conj (dualEntry h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
        G 0 ξs
        (mirrorInterior θ r hθ hoH hHo y) ξl K' K) := by
  have hE := dualEntry_shear p π hfin r ofs (map_zero h) γ w ρ M τ α β θ hθ hoH hHo hq hgap
    (add_zero (s 2 - s 1)).symm hcol hcol' hcube hcube' (fun _ ↦ Equiv.refl _) (fun _ ↦ 1) G
    (fun D K K' ↦ by rw [hF D, conjTranspose_apply, one_mul]; rfl) hG₁
    (fun D K' η ↦ by rw [gramTranslate_zero_apply]; exact hG₂ _ D η) ξl y ξs K K'
  rwa [one_mul, dualMirrorTranslate_zero_apply] at hE

/-- **The dual slab kernels of the two slabs of a chain are adjoint at the reflected interior**,
as matrices of the Fock states, under the hypotheses of `dualEntry_one_eq_conj`. -/
theorem dualKernel_one_eq_conjTranspose
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate (s 2 - s 1) c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (G : (l : Fin (0 + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (hF : ∀ D : ChainSlabVar p ofs hfin 0 s q 1,
      chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 1 D (G 1 D) =
        (chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 0
          (slabMirrorVar θ r hθ hoH hHo D) (G 0 (slabMirrorVar θ r hθ hoH hHo D)))ᴴ)
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 1)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 1)) 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 1 - s 0) (ofs (q 1)) c
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 0)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 0)) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 2 - s 1) (ofs (q 0)) c D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r c (slabMirrorVar θ r hθ hoH hHo D) η)
    (ξl : DualMirrorVar p hfin ofs (q 1))
    (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs (q 1))
      (chainHeight (h := h) s 1 + ofs (q 2)))
    (ξs : DualMirrorVar p hfin ofs (q 0)) :
    dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
      G 1 ξl y ξs =
      (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
        G 0 ξs
        (mirrorInterior θ r hθ hoH hHo y) ξl)ᴴ := by
  unfold dualKernel
  rw [transpose_conjTranspose, ← conjTranspose_transpose, conjTranspose_sigmaBlock]
  refine congrArg Matrix.transpose (congrArg (Matrix.sigmaBlock _ _) (Matrix.ext fun K K' ↦ ?_))
  exact dualEntry_one_eq_conj p π hfin r ofs γ w ρ M τ α β θ hθ hoH hHo hq hgap hcol hcol' hcube
    hcube' G hF hG₁ hG₂ ξl y ξs K K'

/-- **The reflection rule of the slab operators of a chain of two slabs** (reduction of [LP1]
`eq:slab-operator-rules`, `𝔖[Θ G] = 𝔖[G]⋆`, to `hF`, `hG₁`, `hG₂`): under the hypotheses of
`dualEntry_one_eq_conj` and for measurable insertions whose coefficients on the first slab are
dominated by the slab Gaussian (`hGm`, `hG0`), the slab operator of the second slab on the dual
mirror spaces is the adjoint of the slab
operator of the first (`MeasureTheory.transferOp_sigmaKernel_eq_adjoint`). -/
theorem transferOp_dualKernel_one_eq_adjoint [Finite O] (hr : 0 < r)
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate (s 2 - s 1) c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (G : (l : Fin (0 + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (hF : ∀ D : ChainSlabVar p ofs hfin 0 s q 1,
      chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 1 D (G 1 D) =
        (chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 0
          (slabMirrorVar θ r hθ hoH hHo D) (G 0 (slabMirrorVar θ r hθ hoH hHo D)))ᴴ)
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 1)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 1)) 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 1 - s 0) (ofs (q 1)) c
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 0)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 0)) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 2 - s 1) (ofs (q 0)) c D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r c (slabMirrorVar θ r hθ hoH hHo D) η)
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG0 : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q (Fin.castSucc 0)))
      (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0))) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G 0 D) S‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
      (s 1 - s 0) (ofs (q 1)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) (ofs (q 1)) D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    transferOp (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs (q (Fin.castSucc 1))) (chainHeight (h := h) s 1 + ofs (q (Fin.succ 1))))
      (Measure.sigma (dualMirrorMeasure p hfin r ofs))
      (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q (Fin.castSucc 1))
        (q (finRotate (0 + 2) 1).castSucc)
        (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
          G 1)) =
      ContinuousLinearMap.adjoint (transferOp (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0
          1 (boxReal r 0) Measure.count (ofs (q (Fin.castSucc 0)))
          (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0))))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q (Fin.castSucc 0))
          (q (finRotate (0 + 2) 0).castSucc)
          (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
            G 0))) := by
  have hθm : MeasurePreserving (mirrorInteriorEquiv θ r hθ hoH hHo)
      (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs (q (Fin.castSucc 1))) (chainHeight (h := h) s 1 + ofs (q (Fin.succ 1))))
      (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs (q (Fin.castSucc 0))) (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0)))) := by
    rw [coe_mirrorInteriorEquiv]
    exact measurePreserving_mirrorInterior θ r hθ hoH hHo
  exact transferOp_sigmaKernel_eq_adjoint _ _ hθm
    (fun z x z' I' I ↦ by
      rw [dualKernel_one_eq_conjTranspose p π hfin r ofs γ w ρ M τ α β θ hθ hoH hHo hq hgap hcol
        hcol' hcube hcube' G hF hG₁ hG₂ z x z']
      rfl)
    (measurable_dualKernel_apply p π hfin r ofs γ w ρ M τ α β hq hgap _ hGm 0)
    (lintegral_dualKernel_sq_ne_top (m := m) p π hfin r ofs γ w ρ M τ α β hr hq hgap _ G hκ hCG 0
      hG0)

/-- **The twisted reflection rule of the slab operators of a chain of two slabs** (reduction of
[LP1] `eq:slab-operator-rules`, sheared form: the reflection composed with the translation by `d`,
to `hF`, `hG₁`, `hG₂`; the instances are `exists_transferOp_dualKernel_axisLink_shear` and
`exists_transferOp_dualKernel_diagMinusChain_shear`): under the
hypotheses of `dualEntry_shear` with `|σ| = 1`, the slab operator of the second slab on the dual
mirror spaces is `U 𝔖₀⋆`, `𝔖₀` the slab operator of the first and `U` unitary (the signs `σ` times
the relabeling `f` and the translation by `d` of the closing mirror;
`MeasureTheory.exists_transferOp_sigmaKernel_eq_comp_adjoint`). -/
theorem exists_transferOp_dualKernel_shear [Finite O] (hr : 0 < r) {v' : X}
    (hs2 : s 2 - s 1 = v' + d)
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate v' c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (f : (c : O) → Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2) ≃
      Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))
    (σ : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) → ℂ)
    (G : (l : Fin (0 + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (hF : ∀ (D : ChainSlabVar p ofs hfin 0 s q 1)
      (K : Finset (chainMode h m Sp (ofs (q 1)) ×ₗ Fin 2))
      (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2)),
      chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 1 D (G 1 D) ⟨q 1, K⟩ ⟨q 0, K'⟩ =
        σ ⟨q 0, K'⟩ * conj (chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 0
          (slabMirrorVar θ r hθ hoH hHo D) (G 0 (slabMirrorVar θ r hθ hoH hHo D))
          ⟨q 0, f (q 0) K'⟩ ⟨q 1, K⟩))
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 1)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 1)) 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 1 - s 0) (ofs (q 1)) c
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (D : ChainSlabVar p ofs hfin 0 s q 1)
      (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2))
      (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 0)) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 2 - s 1) (ofs (q 0))
          (fockCharge h m p hfin K') D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r (fockCharge h m p hfin (f (q 0) K'))
          (slabMirrorVar θ r hθ hoH hHo D)
          (gramTranslate (fun i ↦ p (Pi.single i 1)) hfin hd (ofs (q 0)) 1 η))
    (hσ : ∀ x, ‖σ x‖ = 1)
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG0 : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q (Fin.castSucc 0)))
      (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0))) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G 0 D) S‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
      (s 1 - s 0) (ofs (q 1)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) (ofs (q 1)) D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))))),
      transferOp (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
          Measure.count (ofs (q (Fin.castSucc 1)))
          (chainHeight (h := h) s 1 + ofs (q (Fin.succ 1))))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q (Fin.castSucc 1))
          (q (finRotate (0 + 2) 1).castSucc)
          (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
            G 1)) =
        U ∘L ContinuousLinearMap.adjoint (transferOp (interiorMeasure
            (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
            (ofs (q (Fin.castSucc 0))) (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0))))
          (Measure.sigma (dualMirrorMeasure p hfin r ofs))
          (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q (Fin.castSucc 0))
            (q (finRotate (0 + 2) 0).castSucc)
            (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4) G 0))) := by
  have hθm : MeasurePreserving (mirrorInteriorEquiv θ r hθ hoH hHo)
      (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs (q (Fin.castSucc 1))) (chainHeight (h := h) s 1 + ofs (q (Fin.succ 1))))
      (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
        (ofs (q (Fin.castSucc 0))) (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0)))) := by
    rw [coe_mirrorInteriorEquiv]
    exact measurePreserving_mirrorInterior θ r hθ hoH hHo
  exact exists_transferOp_sigmaKernel_eq_comp_adjoint (dualMirrorMeasure p hfin r ofs) _ hθm
    (dualMirrorTranslate p hfin ofs hd) (measurePreserving_dualMirrorTranslate p hfin r ofs hd) f
    (fun c K ↦ σ ⟨c, K⟩) (fun c K ↦ hσ ⟨c, K⟩)
    (fun z x z' K K'' ↦ dualEntry_shear p π hfin r ofs hd γ w ρ M τ α β θ hθ hoH hHo hq hgap hs2
      hcol hcol' hcube hcube' f σ G hF hG₁ hG₂ z x z' K K'')
    (measurable_dualKernel_apply p π hfin r ofs γ w ρ M τ α β hq hgap _ hGm 0)
    (lintegral_dualKernel_sq_ne_top (m := m) p π hfin r ofs γ w ρ M τ α β hr hq hgap _ G hκ hCG 0
      hG0)

/-- **The signed reflection rule of the slab operators of a chain of two slabs**: under the
hypotheses of `dualEntry_one_eq_conj`, but with the entries of the symmetric slab transfer matrix
of the second slab the conjugate entries of the first times a sign `ε`, `|ε| = 1`, on the Fock
states of the closing level (e.g. the closing parity of a periodic closing, which no seam
cancels), the slab operator of the second slab is `U 𝔖₀⋆` for a unitary `U`, `𝔖₀` the slab
operator of the first: the twisted rule `exists_transferOp_dualKernel_shear` with no shear. -/
theorem exists_transferOp_dualKernel_one_eq_comp_adjoint [Finite O] (hr : 0 < r)
    (hcol : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) k,
      θ.cellMap c = cellTranslate (s 2 - s 1) c ∧ cellSign θ c = 1)
    (hcol' : ∀ k, ∀ c ∈ collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) k,
      θ.cellMap (cellTranslate (s 1 - s 0) c) = c ∧ cellSign θ c = 1)
    (hcube : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 0)) 3 = ∅)
    (hcube' : collarCells (fun i ↦ p (Pi.single i 1)) hfin 0 (ofs (q 1)) 3 = ∅)
    (ε : (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)) → ℂ)
    (G : (l : Fin (0 + 2)) → ChainSlabVar p ofs hfin 0 s q l → ExteriorAlgebra ℂ
      (chainBlockSite h m Sp (ofs (q l.castSucc)) (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ
        Fin 2 → ℂ))
    (hF : ∀ (D : ChainSlabVar p ofs hfin 0 s q 1)
      (K : Finset (chainMode h m Sp (ofs (q 1)) ×ₗ Fin 2))
      (K' : Finset (chainMode h m Sp (ofs (q 0)) ×ₗ Fin 2)),
      chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 1 D (G 1 D) ⟨q 1, K⟩ ⟨q 0, K'⟩ =
        conj (chainSymFock h m p π hfin 0 r γ w ρ M τ α β hq hgap 0
          (slabMirrorVar θ r hθ hoH hHo D) (G 0 (slabMirrorVar θ r hθ hoH hHo D))
          ⟨q 0, K'⟩ ⟨q 1, K⟩) * ε ⟨q 0, K'⟩)
    (hG₁ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 1)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 1)) 1),
      upperGram (fun i ↦ p (Pi.single i 1)) hfin r c D η =
        lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 1 - s 0) (ofs (q 1)) c
          (slabMirrorVar θ r hθ hoH hHo D) η)
    (hG₂ : ∀ (c : cutCells (fun i ↦ p (Pi.single i 1)) hfin (ofs (q 0)) 1 → ℤ)
      (D : ChainSlabVar p ofs hfin 0 s q 1) (η : GramVar (fun i ↦ p (Pi.single i 1)) hfin
        (ofs (q 0)) 1),
      lowerGram (fun i ↦ p (Pi.single i 1)) hfin r (s 2 - s 1) (ofs (q 0)) c D η =
        upperGram (fun i ↦ p (Pi.single i 1)) hfin r c (slabMirrorVar θ r hθ hoH hHo D) η)
    (hε : ∀ x, ‖ε x‖ = 1)
    (hGm : ∀ l S, Measurable fun D ↦ (Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q l.castSucc))
      (chainHeight (h := h) s l + ofs (q l.succ)) ×ₗ Fin 2)).ExteriorAlgebra.repr (G l D) S)
    {κ CG : ℝ} (hκ : 0 < κ) (hCG : 0 ≤ CG)
    (hG0 : ∀ D S, ‖(Pi.basisFun ℂ (chainBlockSite h m Sp (ofs (q (Fin.castSucc 0)))
      (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0))) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (G 0 D) S‖ * slabWeight (fun i ↦ p (Pi.single i 1)) hfin 0 r (fun _ ↦ 1 / 4)
      (s 1 - s 0) (ofs (q 1)) D ≤
        CG * slabGauss (fun i ↦ p (Pi.single i 1)) hfin 0 r κ (s 1 - s 0) (ofs (q 1)) D)
    [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
    [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))] :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
        Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
          (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))))),
      transferOp (interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
          Measure.count (ofs (q (Fin.castSucc 1)))
          (chainHeight (h := h) s 1 + ofs (q (Fin.succ 1))))
        (Measure.sigma (dualMirrorMeasure p hfin r ofs))
        (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q (Fin.castSucc 1))
          (q (finRotate (0 + 2) 1).castSucc)
          (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4)
            G 1)) =
        U ∘L ContinuousLinearMap.adjoint (transferOp (interiorMeasure
            (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0) Measure.count
            (ofs (q (Fin.castSucc 0))) (chainHeight (h := h) s 0 + ofs (q (Fin.succ 0))))
          (Measure.sigma (dualMirrorMeasure p hfin r ofs))
          (sigmaKernel (Z := DualMirrorVar p hfin ofs) (q (Fin.castSucc 0))
            (q (finRotate (0 + 2) 0).castSucc)
            (dualKernel h m p π hfin r ofs γ w ρ M τ α β hq hgap (fun _ ↦ 1 / 4) G 0))) :=
  exists_transferOp_dualKernel_shear p π hfin r ofs (map_zero h) γ w ρ M τ α β θ hθ hoH hHo hq
    hgap hr (add_zero (s 2 - s 1)).symm hcol hcol' hcube hcube' (fun _ ↦ Equiv.refl _) ε G
    (fun D K K' ↦ by rw [hF D K K', mul_comm]; rfl) hG₁
    (fun D K' η ↦ by rw [gramTranslate_zero_apply]; exact hG₂ _ D η) hε hGm hκ hCG hG0

end TwoSlabRule

end AbelianGauge
