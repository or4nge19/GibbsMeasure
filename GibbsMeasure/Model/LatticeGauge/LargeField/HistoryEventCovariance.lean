/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryBackgroundCovariance
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.ArgAnalytic

/-!
# Gauge covariance of the collared background, the bond tests and the history events

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-tests-proof, L33937–33950: "The fluctuation
logarithm transforms by `Ad s_k(b_-)`, with its domain unchanged. [...] All outcome tests of step
`t ≤ n` are therefore invariant."

* `datumGaugeHomeomorph`: the gauge transform of the data is a homeomorphism.
* The collared background `V_k^{bg◇}` (II-10-34, L33698–33707):
  `isCollaredBackground_datumGaugeTransform`, `collaredBackgroundDefined_datumGaugeTransform_iff`,
  `collaredBackground_datumGaugeTransform` — under a gauge of level `t = k + 1` it transforms as a
  configuration on the bonds incident to `Ω_t`, given the inner-bond premises of the collared label
  (`hblk`, `hP`, `hS`, as in `gaugeTransform_criticalBackground`).
* `gaugeTransform_mem_bondPass_iff`: **the bond tests `1{|𝒜_k(b)| < δ}` at the bonds `b` incident
  to `Ω_t` are invariant** (II-11-8: the relative bond is conjugated by `s_k(b_-)`, the principal
  argument commutes with conjugation, `Unitary.coe_argSelfAdjoint_conj`).
-/

@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

section Datum

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L N K : ℕ}
  [NeZero L] [NeZero N]

variable (L N K) in
/-- **The gauge transform of the data is a homeomorphism** (YM3_main.tex L33948: "The gauge
transformations are homeomorphisms"), with inverse the transform by `u⁻¹`. -/
noncomputable def datumGaugeHomeomorph (R : RowFamily ι L N K)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) :
    ((i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ) ≃ₜ
      ((i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ) where
  toFun := datumGaugeTransform L N K u
  invFun := datumGaugeTransform L N K u⁻¹
  left_inv V := datumGaugeTransform_inv u V
  right_inv V := by simpa using datumGaugeTransform_inv u⁻¹ V
  continuous_toFun := by
    refine continuous_pi fun i ↦ continuous_pi fun b ↦ ?_
    have h : Continuous fun V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ ↦
        V i b := (continuous_apply b).comp (continuous_apply i)
    exact (continuous_const.mul h).mul continuous_const
  continuous_invFun := by
    refine continuous_pi fun i ↦ continuous_pi fun b ↦ ?_
    have h : Continuous fun V : (i : Fin (K + 1)) → ↥(R i) → Matrix.specialUnitaryGroup n ℂ ↦
        V i b := (continuous_apply b).comp (continuous_apply i)
    exact (continuous_const.mul h).mul continuous_const

end Datum

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-! ### The collared background -/

/-- **The collared background transforms as a configuration** (YM3_main.tex L33944–33950): a
defining representative of `V_k^{bg◇}(V)` gives one of `V_k^{bg◇}(g·V)`, `g = s ∘ ⌊·⌋` a gauge of
level `t = k + 1`, restricted to the bonds incident to `Y` and transformed by `s_k`
(`gaugeTransform_criticalBackground`); under the inner-bond premises of the label: the reduced rows
(`hblk`), the blocks of the top sites of `Y` (`hP`) and the two blocks of the bonds incident to `Y`
(`hS`), and the I-3-37 instance at `ω_M` (`hT`). -/
theorem isCollaredBackground_datumGaugeTransform
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k < K)
    {Ω : ℕ → Finset (BareSite ι D.L N K)} {Y : Set (D.HistoryCell x N K (k + 1))}
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K Ω i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hP : ∀ y, D.topCell x N K k y ∈ Y → ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hS : ∀ b ∈ incidentLinks (D.levelCell x N K k ⁻¹' Y),
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {W : LevelField ι n D.L N (K - k)} (h : D.IsCollaredBackground x N K k Ω Y V W) :
    D.IsCollaredBackground x N K k Ω Y
      (datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - (k + 1))) V)
      ((incidentLinks (D.levelCell x N K k ⁻¹' Y)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N (K - k) (K - (k + 1))) W)) := by
  classical
  obtain ⟨U, hU, hax, rfl⟩ := h
  obtain ⟨h1, h2, h3⟩ := D.gaugeTransform_criticalBackground N K hT hk hblk
    (P := univ.filter fun y ↦ D.topCell x N K k y ∈ Y)
    (S := incidentLinks (D.levelCell x N K k ⁻¹' Y))
    (fun y hy l hl1 hl2 ↦ hP y (Finset.mem_filter.1 hy).2 l hl1 hl2) hS s hU (by convert hax)
  exact ⟨_, h1, by convert h2, h3.symm⟩

/-- A defining representative of a collared background is restricted to the bonds incident to
`Y`. -/
theorem mulIndicator_eq_of_isCollaredBackground {k : ℕ} {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {Y : Set (D.HistoryCell x N K (k + 1))}
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    {W : LevelField ι n D.L N (K - k)} (h : D.IsCollaredBackground x N K k Ω Y V W) :
    (incidentLinks (D.levelCell x N K k ⁻¹' Y)).mulIndicator W = W := by
  obtain ⟨U, -, -, rfl⟩ := h
  rw [Set.mulIndicator_mulIndicator, Set.inter_self]

/-- **The domain of the collared background is gauge invariant** (YM3_main.tex L33944–33949):
the minimal orbit of the transformed datum exists iff that of the datum does, and the defining
representatives correspond (`isCollaredBackground_datumGaugeTransform` with `s` and `s⁻¹`). -/
theorem collaredBackgroundDefined_datumGaugeTransform_iff
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k < K)
    {Ω : ℕ → Finset (BareSite ι D.L N K)} {Y : Set (D.HistoryCell x N K (k + 1))}
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K Ω i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hP : ∀ y, D.topCell x N K k y ∈ Y → ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hS : ∀ b ∈ incidentLinks (D.levelCell x N K k ⁻¹' Y),
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ) :
    D.collaredBackgroundDefined x N K k Ω Y
        (datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - (k + 1))) V) ↔
      D.collaredBackgroundDefined x N K k Ω Y V := by
  have hinv : datumGaugeTransform D.L N K (s⁻¹ ∘ towerIndex D.L N K (K - (k + 1)))
      (datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - (k + 1))) V) = V :=
    datumGaugeTransform_inv _ V
  have he : s⁻¹ ∘ towerIndex D.L N (K - k) (K - (k + 1)) =
      (s ∘ towerIndex D.L N (K - k) (K - (k + 1)))⁻¹ := rfl
  unfold collaredBackgroundDefined
  refine and_congr (isMinimalOrbit_datumGaugeTransform_iff
      (fun j u U ↦ D.stepMean_gaugeTransform N hT j u U) (D.stepMean_apply_congr N) hblk _ _ _)
    (existsUnique_iff_of_inverse
    (fun W ↦ (incidentLinks (D.levelCell x N K k ⁻¹' Y)).mulIndicator
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s⁻¹ ∘ towerIndex D.L N (K - k) (K - (k + 1))) W))
    (fun W ↦ (incidentLinks (D.levelCell x N K k ⁻¹' Y)).mulIndicator
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N (K - k) (K - (k + 1))) W))
    (fun W hW ↦ ?_)
    (fun W hW ↦ D.isCollaredBackground_datumGaugeTransform x N K hT hk hblk hP hS s hW)
    (fun W hW ↦ ?_) (fun W hW ↦ ?_))
  · have h := D.isCollaredBackground_datumGaugeTransform x N K hT hk hblk hP hS s⁻¹ hW
    rwa [hinv] at h
  · rw [mulIndicator_gaugeTransform_mulIndicator, he, ← gaugeTransform_mul, mul_inv_cancel,
      gaugeTransform_one, D.mulIndicator_eq_of_isCollaredBackground x N K hW]
  · rw [mulIndicator_gaugeTransform_mulIndicator, he, gaugeTransform_inv_gaugeTransform,
      D.mulIndicator_eq_of_isCollaredBackground x N K hW]

/-- The collared background is a defining representative on its domain. -/
theorem isCollaredBackground_collaredBackground {k : ℕ} {Ω : ℕ → Finset (BareSite ι D.L N K)}
    {Y : Set (D.HistoryCell x N K (k + 1))}
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    (h : D.collaredBackgroundDefined x N K k Ω Y V) :
    D.IsCollaredBackground x N K k Ω Y V (D.collaredBackground x N K k Ω Y V) := by
  simp only [collaredBackground, h, ↓reduceDIte]
  exact h.2.exists.choose_spec

/-- **The collared background transforms as a configuration** (YM3_main.tex L33947–33949): on its
domain, `V_k^{bg◇}(g·V)` is `V_k^{bg◇}(V)` transformed by `s_k` on the bonds incident to `Y`. -/
theorem collaredBackground_datumGaugeTransform
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k < K)
    {Ω : ℕ → Finset (BareSite ι D.L N K)} {Y : Set (D.HistoryCell x N K (k + 1))}
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K Ω i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hP : ∀ y, D.topCell x N K k y ∈ Y → ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (hS : ∀ b ∈ incidentLinks (D.levelCell x N K k ⁻¹' Y),
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (Ω 0))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    {V : (i : Fin (K + 1)) → ↥(reducedRows D.L N K Ω i) → Matrix.specialUnitaryGroup n ℂ}
    (hV : D.collaredBackgroundDefined x N K k Ω Y V) :
    D.collaredBackground x N K k Ω Y
        (datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - (k + 1))) V) =
      (incidentLinks (D.levelCell x N K k ⁻¹' Y)).mulIndicator
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N (K - k) (K - (k + 1))) (D.collaredBackground x N K k Ω Y V)) := by
  have hV' := (D.collaredBackgroundDefined_datumGaugeTransform_iff x N K hT hk hblk hP hS s V).2 hV
  exact hV'.2.unique (D.isCollaredBackground_collaredBackground x N K hV')
    (D.isCollaredBackground_datumGaugeTransform x N K hT hk hblk hP hS s
      (D.isCollaredBackground_collaredBackground x N K hV))

/-! ### The bond tests -/

omit [Fintype ι] [LinearOrder ι] in
/-- Unitary conjugation does not move a matrix onto `-1` (or off it). -/
theorem coe_mul_mul_inv_specialUnitary_eq_neg_one_iff (a r : Matrix.specialUnitaryGroup n ℂ) :
    ((a * r * a⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = -1 ↔
      (r : Matrix n n ℂ) = -1 := by
  have h1 : star (a : Matrix n n ℂ) * a = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Matrix.specialUnitaryGroup_le_unitaryGroup a.2)
  have h2 : (a : Matrix n n ℂ) * star (a : Matrix n n ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Matrix.specialUnitaryGroup_le_unitaryGroup a.2)
  rw [coe_mul_mul_inv_specialUnitary]
  constructor
  · intro h
    calc (r : Matrix n n ℂ) = star (a : Matrix n n ℂ) * ((a : Matrix n n ℂ) * r *
          star (a : Matrix n n ℂ)) * a := by
          rw [show star (a : Matrix n n ℂ) * ((a : Matrix n n ℂ) * r * star (a : Matrix n n ℂ)) *
              a = (star (a : Matrix n n ℂ) * a) * r * (star (a : Matrix n n ℂ) * a) by
            simp only [mul_assoc], h1, one_mul, mul_one]
      _ = -1 := by rw [h, mul_neg_one, neg_mul, h1]
  · intro h
    rw [h, mul_neg_one, neg_mul, h2]

omit [Fintype ι] [LinearOrder ι] in
/-- **The principal argument of a conjugate has the norm of the argument**
(`Unitary.coe_argSelfAdjoint_conj`). -/
theorem norm_argSelfAdjoint_toUnitary_mul_mul_inv (a r : Matrix.specialUnitaryGroup n ℂ) :
    ‖((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary (a * r * a⁻¹)) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ =
      ‖((Unitary.argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary r) :
        selfAdjoint (Matrix n n ℂ)) : Matrix n n ℂ)‖ := by
  rw [map_mul, map_mul, map_inv, Unitary.coe_argSelfAdjoint_conj, mul_assoc,
    CStarRing.norm_coe_unitary_mul, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary]

/-- **The bond tests at the bonds incident to `Ω_t` are invariant under the gauges of level
`t = k + 1`** (YM3_main.tex II-11-8, L33708–33718, and L33947–33949: "The fluctuation logarithm
transforms by `Ad s_k(b_-)`, with its domain unchanged"): the actual datum is transformed
(`datumGaugeTransform_finestAverage`), the collared background transforms as a configuration
(`collaredBackground_datumGaugeTransform`) on a stable domain mapped to itself by a homeomorphism
(`datumGaugeHomeomorph`), so the relative bond `V_k(b) V_k^{bg◇}(b)⁻¹` is conjugated by `s_k(b_-)`;
under the inner-bond premises of the collared label `collaredDomains h k` (`hblk`, `hP`, `hS`) and
the I-3-37 instance at `ω_M` (`hT`). -/
theorem gaugeTransform_mem_bondPass_iff
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k < K)
    (h : D.HistoryRecord x N K)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K (D.collaredDomains x N K h k) i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h k 0))
    (hP : ∀ y, D.topCell x N K k y ∈ D.historyDomain x N K h k →
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y →
      l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h k 0))
    (hS : ∀ b ∈ incidentLinks (D.levelCell x N K k ⁻¹' D.historyDomain x N K h k),
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h k 0))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N K) {b : D.HistoryBond N K k}
    (hb : b ∈ incidentLinks (D.levelCell x N K k ⁻¹' D.historyDomain x N K h k)) (δ : ℝ) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N K (K - (k + 1))) U ∈ D.bondPass x N K h k b δ ↔
      U ∈ D.bondPass x N K h k b δ := by
  set Ω := D.collaredDomains x N K h k with hΩ
  set Y := D.historyDomain x N K h k with hY
  set S := incidentLinks (D.levelCell x N K k ⁻¹' Y) with hS'
  set sk := s ∘ towerIndex D.L N (K - k) (K - (k + 1)) with hsk
  have hdat : D.actualDatum N K Ω (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U) =
      datumGaugeTransform D.L N K (s ∘ towerIndex D.L N K (K - (k + 1)))
        (D.actualDatum N K Ω U) :=
    datumGaugeTransform_finestAverage (fun j u U ↦ D.stepMean_gaugeTransform N hT j u U)
      (reducedRows D.L N K Ω) _ U
  have hV0 : D.blockField N K k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) sk
        (D.blockField N K k U) := by
    rw [D.blockField_gaugeTransform N K hT, D.comp_towerIndex_comp_towerLift N K hk s]
  have hstab := isStablyDefinedAt_homeomorph_iff
    (datumGaugeHomeomorph D.L N K (reducedRows D.L N K Ω) (s ∘ towerIndex D.L N K (K - (k + 1))))
    (dom := {V | D.collaredBackgroundDefined x N K k Ω Y V})
    (f := D.collaredBackground x N K k Ω Y) (x := D.actualDatum N K Ω U)
    (fun V ↦ D.collaredBackgroundDefined_datumGaugeTransform_iff x N K hT hk hblk hP hS s V)
    (continuous_mulIndicator_gaugeTransform _ _ sk S)
    (continuous_mulIndicator_gaugeTransform _ _ (s⁻¹ ∘ towerIndex D.L N (K - k) (K - (k + 1))) S)
    (fun z hz ↦ D.collaredBackground_datumGaugeTransform x N K hT hk hblk hP hS s hz)
    (fun z hz ↦ D.collaredBackground_datumGaugeTransform x N K hT hk hblk hP hS s⁻¹ hz)
  have hrel : D.collaredBackgroundDefined x N K k Ω Y (D.actualDatum N K Ω U) →
      D.relativeBond x N K h k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U) b =
        sk b.site * D.relativeBond x N K h k U b * (sk b.site)⁻¹ := by
    intro hdef
    unfold relativeBond
    rw [← hΩ, ← hY, hdat, hV0,
      D.collaredBackground_datumGaugeTransform x N K hT hk hblk hP hS s hdef,
      Set.mulIndicator_of_mem hb, gaugeTransform_apply, gaugeTransform_apply]
    simp only [LatticeLink.target, ← hsk]
    group
  have hfd : D.fluctuationDefined x N K h k (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (s ∘ towerIndex D.L N K (K - (k + 1))) U) b ↔
      D.fluctuationDefined x N K h k U b := by
    unfold fluctuationDefined
    rw [← hΩ, ← hY, hdat]
    change IsStablyDefinedAt _ _ (datumGaugeHomeomorph D.L N K (reducedRows D.L N K Ω)
      (s ∘ towerIndex D.L N K (K - (k + 1))) (D.actualDatum N K Ω U)) ∧ _ ↔ _
    rw [hstab]
    refine and_congr_right fun h1 ↦ ?_
    rw [hrel (setOf_isStablyDefinedAt_subset {V | D.collaredBackgroundDefined x N K k Ω Y V}
      (D.collaredBackground x N K k Ω Y) h1), Ne, Ne,
      coe_mul_mul_inv_specialUnitary_eq_neg_one_iff]
  simp only [bondPass, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := hfd.1 h1
    refine ⟨h1', ?_⟩
    have hdef := setOf_isStablyDefinedAt_subset {V | D.collaredBackgroundDefined x N K k Ω Y V}
      (D.collaredBackground x N K k Ω Y) h1'.1
    unfold fluctuationField at h2 ⊢
    rwa [hrel hdef, norm_argSelfAdjoint_toUnitary_mul_mul_inv] at h2
  · rintro ⟨h1, h2⟩
    refine ⟨hfd.2 h1, ?_⟩
    have hdef := setOf_isStablyDefinedAt_subset {V | D.collaredBackgroundDefined x N K k Ω Y V}
      (D.collaredBackground x N K k Ω Y) h1.1
    unfold fluctuationField at h2 ⊢
    rwa [hrel hdef, norm_argSelfAdjoint_toUnitary_mul_mul_inv]

/-! ### The bonds read by the bond tests -/

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The coarse partition `𝒫_t` refines the layer cubes of level `t`**: when `M₂ ∣ M` and the
layer side divides the torus, the coarse cell of a site is the cell of its layer cube in the
partition of the layer labels into blocks of `M / M₂` (`cubeIndex_cubeIndex`). -/
theorem coarseCell_eq_comp_densityLayer {n' t : ℕ} [NeZero n'] (hdvd : D.M₂ ∣ D.M)
    (hn : D.M₂ * D.cellLength x t * D.L ^ t ∣ n') :
    D.coarseCell x n' t = cubeIndex (D.M / D.M₂) _ ∘ D.densityLayer x n' t := by
  funext y
  have hm : n' ≤ D.M₂ * D.cellLength x t * D.L ^ t *
      cubeCount n' (D.M₂ * D.cellLength x t) D.L t := by
    rw [cubeCount, Nat.mul_div_cancel' hn]
  simp only [coarseCell, densityLayer, physicalCell, Function.comp_apply]
  rw [cubeIndex_cubeIndex hm]
  congr 1
  obtain ⟨q, hq⟩ := hdvd
  have hM : 0 < D.M₂ := Nat.pos_of_ne_zero fun h ↦ NeZero.ne n' (by simpa [h] using hn)
  rw [hq, Nat.mul_div_cancel_left _ hM]
  ring

omit [Fintype n] [DecidableEq n] in
/-- **The bonds of a test cube of `Ω_t^{∼-1}` are incident to `Ω_t`** (YM3_main.tex L33720–33740:
the cube tests `χ^{(k)}(□′)` of the cubes of `Ω_t^{∼-1}` read the bonds `(□′^{∼2})^{(k)*}`, and the
fluctuation field is read on `𝔛₀`): a site of `□′^{∼2}` lies in a coarse cell touching the cell of
`□′` (`cubeIndex_image_cubeNbhd_subset`, the layer side being at most half the coarse side), which
lies in `Ω_t^{∼-1}`; at the admitted constants and `M Ř_t L^t ∣ L^K N`. -/
theorem testCubeBonds_subset_incidentLinks (hD : D.HistoryAdmission) {k : ℕ} (hk : k < K)
    (hn : D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K)
    {Y : Set (D.HistoryCell x N K (k + 1))} {q : D.HistoryCube x N K (k + 1)}
    (hq : q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
      (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 Y)) :
    D.testCubeBonds x N K k q ⊆ incidentLinks (D.levelCell x N K k ⁻¹' Y) := by
  have hL : 2 ≤ D.L := by linarith [hD.thirteen_le_L]
  have hM₂ : D.M₂ ∣ D.M := (dvd_mul_left _ _).trans (hD.dvd_M D)
  have hside : D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K :=
    (mul_dvd_mul_right (mul_dvd_mul_right hM₂ _) _).trans hn
  have hcomp := D.coarseCell_eq_comp_densityLayer x hM₂ hside
  have hM₂pos : 0 < D.M₂ := by rw [M₂_eq]; positivity
  have hℓ : 2 ≤ D.M / D.M₂ := by
    rw [Nat.le_div_iff_mul_le hM₂pos]
    have h1 : D.L ^ 4 * D.L ^ D.m₁' ≤ D.M := hD.M₁_le_M
    have h2 : 2 * D.M₂ ≤ D.L ^ 4 * D.L ^ D.m₁' := by
      rw [M₂_eq, show D.L ^ 4 = D.L ^ 2 * D.L ^ 2 by ring, mul_assoc]
      exact Nat.mul_le_mul_right _ (by nlinarith)
    linarith
  have hm : cubeCount (towerSize D.L N K) (D.M₂ * D.cellLength x (k + 1)) D.L (k + 1) =
      D.M / D.M₂ * cubeCount (towerSize D.L N K) (D.M * D.cellLength x (k + 1)) D.L (k + 1) := by
    obtain ⟨c, hc⟩ := hn
    obtain ⟨ℓ, hℓM⟩ := id hM₂
    have hpos : 0 < D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) := by
      rw [cellLength_eq_pow]; positivity
    have hpos' : 0 < D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) := by
      rw [cellLength_eq_pow, M_eq]; positivity
    have hdiv : D.M / D.M₂ = ℓ := by rw [hℓM, Nat.mul_div_cancel_left _ hM₂pos]
    simp only [cubeCount]
    rw [hdiv, hc, Nat.mul_div_cancel_left _ hpos']
    refine Nat.div_eq_of_eq_mul_left hpos ?_
    rw [hℓM]
    ring
  have : NeZero (cubeCount (towerSize D.L N K) (D.M₂ * D.cellLength x (k + 1)) D.L (k + 1)) :=
    ⟨Nat.pos_iff_ne_zero.1 (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) hside)
      (by rw [cellLength_eq_pow]; positivity))⟩
  have hstep := cubeIndex_image_cubeNbhd_subset (ι := ι) (by omega : 0 < D.M / D.M₂) hm 2
    (D.densityLayer x (towerSize D.L N K) (k + 1) '' D.densityCube x (towerSize D.L N K) (k + 1) ⁻¹'
      {q})
  have hdiv : (2 + D.M / D.M₂ - 1) / (D.M / D.M₂) = 1 := by
    rw [show 2 + D.M / D.M₂ - 1 = 1 * (D.M / D.M₂) + 1 by omega,
      Nat.add_div_of_dvd_right (dvd_mul_left _ _), Nat.mul_div_cancel _ (by omega),
      Nat.div_eq_of_lt (by omega)]
  rw [hdiv] at hstep
  intro b hb
  obtain ⟨y, hy, hyS⟩ := hb.1
  refine ⟨y, hy, ?_⟩
  change D.levelCell x N K k y ∈ Y
  rw [← D.coarseCell_levelEmbedN x N K hk.le y, hcomp, Function.comp_apply]
  obtain ⟨t, ht, hct⟩ := hstep ⟨_, hyS, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hct
  have hwY : D.coarseCell x (towerSize D.L N K) (k + 1) w ∈ cubeInterior 1 Y := hq hw
  rw [hcomp, Function.comp_apply] at hwY
  have := hwY (fun i ↦ -t i) (fun i ↦ by rw [abs_neg]; exact ht i)
  rw [he] at this
  convert this using 1
  funext i
  simp

/-! ### The outcome events and the history events -/

omit [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [NeZero D.L] [NeZero N] in
/-- **The fluctuation factor reads its tests only on its index sets**: two fields passing the same
cube tests of `R`, bond tests on `𝔘(R) ∪ I`, narrow bond tests on `E^T ∪ I` and rim tests on
`E^H ∪ 𝖱^lo` lie in the same event `χ^∧(Ξ)` (II-11-11). -/
theorem mem_explorationEvent_congr {Ω T B C : Type*} {passK : T → Set Ω} {inR : Set T}
    {pass pass0 : B → Set Ω} {passLo : C → Set Ω} {U ET I : Set B} {EH Rlo : Set C} {ω ω' : Ω}
    (hK : ∀ q ∈ inR, ω ∈ passK q ↔ ω' ∈ passK q)
    (hp : ∀ b ∈ U ∪ I, ω ∈ pass b ↔ ω' ∈ pass b)
    (hp0 : ∀ b ∈ ET ∪ I, ω ∈ pass0 b ↔ ω' ∈ pass0 b)
    (hlo : ∀ c ∈ EH ∪ Rlo, ω ∈ passLo c ↔ ω' ∈ passLo c) :
    ω ∈ explorationEvent passK inR pass pass0 passLo U ET I EH Rlo ↔
      ω' ∈ explorationEvent passK inR pass pass0 passLo U ET I EH Rlo := by
  simp only [explorationEvent, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff]
  refine and_congr (and_congr (and_congr (and_congr (and_congr ?_ ?_) ?_) ?_) ?_) ?_
  · exact forall₂_congr fun q hq ↦ not_congr (hK q hq)
  · exact forall₂_congr fun b hb ↦ hp b (Or.inl hb.1)
  · exact forall₂_congr fun b hb ↦ by
      rw [Set.mem_sdiff, Set.mem_sdiff, hp b (Or.inr hb), hp0 b (Or.inr hb)]
  · exact forall₂_congr fun b hb ↦ hp0 b (Or.inl hb.1)
  · exact forall₂_congr fun c hc ↦ not_congr (hlo c (Or.inr hc))
  · exact forall₂_congr fun c hc ↦ hlo c (Or.inl hc.1)

/-- **The outcome event of a step is invariant under the gauges of its level** (YM3_main.tex
L33937–33950, "All outcome tests of step `t ≤ n` are therefore invariant"): at step `t = k + 1`, a
gauge `s` of level `t` read on the bare lattice leaves invariant the `P`-tests
(`gaugeTransform_mem_testPPass_iff`), the bare tests (`gaugeTransform_mem_barePass_iff`), the
`Q`-tests (`gaugeTransform_mem_testQPass_iff`) and the bond, cube and rim tests of the fluctuation
factor (`gaugeTransform_mem_bondPass_iff`; their bonds are incident to `Ω_t`:
`testCubeBonds_subset_incidentLinks`, `exploredBondSet_subset_unexploredBonds`, `rimStar`).
**Reduction**: under the inner-bond premises `hblk`, `hP`, `hS` of the collared label
`collaredDomains h k` (owed: the history-domain geometry, Divergences YM3-HIST-GEOMETRY), the
admission, the I-3-37 instance at `ω_M` (`hT`), `M Ř_t L^t ∣ L^K N`, and the admissibility of the
outcome. -/
theorem gaugeTransform_mem_outcomeEvent_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k < K)
    (hn : D.M * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K)
    (h : D.HistoryRecord x N K)
    (hR : (h.outcome k).failedR ⊆ partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
      (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 (D.historyDomain x N K h k)))
    (hadm : IsAdmissibleOutcome (D.stepCollar x N K k (D.historyRegions x N K h k).1)
      (D.stepRim x N K k (D.historyRegions x N K h k).1)
      (D.stepHit x N K k (D.historyRegions x N K h k).1)
      (D.historyRegions x N K h k).1 (D.testHull x N K k (h.outcome k).failedR)
      (h.outcome k).bonds (h.outcome k).rims)
    (hblk : ∀ (i : Fin (K + 1)) (c : ↥(reducedRows D.L N K (D.collaredDomains x N K h k) i))
      (l : LatticeLink (BareSite ι D.L N K) ι),
      (towerIndex D.L N K i l.site = c.1.site ∨
        towerIndex D.L N K i l.site = c.1.site + Pi.single c.1.dir 1) →
      (towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site ∨
        towerIndex D.L N K i (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h k 0))
    (hP : ∀ y, D.topCell x N K k y ∈ D.historyDomain x N K h k →
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      towerIndex D.L N K (K - (k + 1)) l.site = y →
      towerIndex D.L N K (K - (k + 1)) (l.site + Pi.single l.dir 1) = y →
      l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h k 0))
    (hS : ∀ b ∈ incidentLinks (D.levelCell x N K k ⁻¹' D.historyDomain x N K h k),
      ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      (towerIndex D.L N K (K - k) l.site = b.site ∨
        towerIndex D.L N K (K - k) l.site = b.site + Pi.single b.dir 1) →
      (towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site ∨
        towerIndex D.L N K (K - k) (l.site + Pi.single l.dir 1) = b.site + Pi.single b.dir 1) →
      l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h k 0))
    (s : (ι → ZMod (towerSize D.L N (K - (k + 1)))) → Matrix.specialUnitaryGroup n ℂ)
    (U : LevelField ι n D.L N K) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N K (K - (k + 1))) U ∈ D.outcomeEvent x N K h k ↔
      U ∈ D.outcomeEvent x N K h k := by
  have hM₂ : D.M₂ ∣ D.M := (dvd_mul_left _ _).trans (hD.dvd_M D)
  have hside : D.M₂ * D.cellLength x (k + 1) * D.L ^ (k + 1) ∣ towerSize D.L N K :=
    (mul_dvd_mul_right (mul_dvd_mul_right hM₂ _) _).trans hn
  have h𝔐 : D.𝔐 ∣ towerSize D.L N K := by
    refine (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _).trans hn
    rw [𝔐_eq, M_eq]
    have h1 := D.𝔐'_le_m₁' hD
    have hL : 1 < D.L := by linarith [hD.thirteen_le_L]
    have h2 : D.L ^ (4 + D.m₁') ≤ D.L ^ D.m' := by
      rw [pow_add, ← M_eq]
      exact hD.M₁_le_M
    exact pow_dvd_pow D.L (by have := (Nat.pow_le_pow_iff_right hL).1 h2; omega)
  have hbond : ∀ b ∈ incidentLinks (D.levelCell x N K k ⁻¹' D.historyDomain x N K h k),
      ∀ δ, gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N K (K - (k + 1))) U ∈ D.bondPass x N K h k b δ ↔
        U ∈ D.bondPass x N K h k b δ :=
    fun b hb δ ↦ D.gaugeTransform_mem_bondPass_iff x N K hT hk h hblk hP hS s U hb δ
  have hcube : ∀ q ∈ partitionCellsIn (D.densityCube x (towerSize D.L N K) (k + 1))
      (D.coarseCell x (towerSize D.L N K) (k + 1)) (cubeInterior 1 (D.historyDomain x N K h k)),
      ∀ b ∈ D.testCubeBonds x N K k q, ∀ δ,
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (s ∘ towerIndex D.L N K (K - (k + 1))) U ∈ D.bondPass x N K h k b δ ↔
          U ∈ D.bondPass x N K h k b δ :=
    fun q hq b hb δ ↦ hbond b (D.testCubeBonds_subset_incidentLinks x N K hD hk hn hq hb) δ
  have hU : ∀ b ∈ D.unexploredBonds x N K h k, ∀ δ,
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (s ∘ towerIndex D.L N K (K - (k + 1))) U ∈ D.bondPass x N K h k b δ ↔
        U ∈ D.bondPass x N K h k b δ := by
    intro b hb δ
    obtain ⟨q, hq, hbq⟩ := Set.mem_iUnion₂.1 hb
    exact hcube q hq.1 b hbq δ
  have hET := D.exploredBondSet_subset_unexploredBonds x N K hD hk hn h (h.outcome k).bonds
    (h.outcome k).rims
  unfold outcomeEvent
  simp only [Set.mem_inter_iff]
  refine and_congr (and_congr (and_congr ?_ ?_) ?_) ?_
  · exact mem_selectorEvent_congr (fun q ↦
      D.gaugeTransform_mem_testPPass_iff N K hD hT h𝔐 x k q _ U) _ _
  · split_ifs
    · exact mem_selectorEvent_congr (fun q ↦ D.gaugeTransform_mem_barePass_iff x N K _ U q) _ _
    · exact Iff.rfl
  · exact mem_selectorEvent_congr (fun q ↦
      D.gaugeTransform_mem_testQPass_iff N K hD hT h𝔐 x hk hside q s U) _ _
  · refine mem_explorationEvent_congr (fun q hq ↦ ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
      (fun c _ ↦ ?_)
    · simp only [cubeBondPass, Set.mem_iInter]
      exact forall₂_congr fun b hb ↦ hcube q (hR hq) b hb _
    · rcases hb with hb | hb
      · exact hU b hb _
      · exact hU b (hET (hadm.1 hb)) _
    · rcases hb with hb | hb
      · exact hU b (hET hb) _
      · exact hU b (hET (hadm.1 hb)) _
    · simp only [rimPass, Set.mem_iInter]
      exact forall₂_congr fun b hb ↦ hbond b hb.2.1 _

/-- **A residual gauge of step `j + 1` is a gauge of level `i + 1` read on the bare lattice**, for
`i < j` (YM3_main.tex L33938–33943: "For a test of step `t ≤ n`, `s_k` is constant on every block
centered at level `t`"): it reads a bare site only through its block of level `j`, which contains
its block of level `i + 1`. -/
theorem residualGauge_eq_comp_towerIndex {i j : ℕ} (hij : i < j) (hj : j < K)
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) :
    D.residualGauge N K j P v = (D.residualGauge N K j P v ∘
      towerLift D.L N K (K - (i + 1))) ∘ towerIndex D.L N K (K - (i + 1)) := by
  funext z
  simp only [Function.comp_apply]
  refine D.residualGauge_eq_of_towerIndex_eq N K j P v ?_
  rw [towerIndex_towerLift_of_le (by omega) (by omega),
    LargeField.towerIndex_towerIndex (by omega) (by omega)]

/-- **The history events are invariant under the residual gauges** (YM3_main.tex L33937–33950,
"All outcome tests of step `t ≤ n` are therefore invariant"): the residual gauge of step `j + 1`
is, at every step `i + 1 ≤ j`, a gauge of level `i + 1` (`residualGauge_eq_comp_towerIndex`), which
leaves the outcome event of that step invariant (`gaugeTransform_mem_outcomeEvent_iff`).
**Reduction** to the inner-bond premises of the collared labels of the steps `i < j` (`hgeom`;
owed: the history-domain geometry, Divergences YM3-HIST-GEOMETRY), under the admission, the
I-3-37 instance at `ω_M` (`hT`) and `M Ř_{i+1} L^{i+1} ∣ L^K N`. -/
theorem gaugeTransform_mem_historyEvent_residualGauge_iff (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {j : ℕ} (hj : j < K)
    (hn : ∀ i < j, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    {h' : D.HistoryRecord x N K} (hh : D.IsHistory x N K j h')
    (hgeom : ∀ i < j,
      (∀ (r : Fin (K + 1)) (c : ↥(reducedRows D.L N K (D.collaredDomains x N K h' i) r))
          (l : LatticeLink (BareSite ι D.L N K) ι),
          (towerIndex D.L N K r l.site = c.1.site ∨
            towerIndex D.L N K r l.site = c.1.site + Pi.single c.1.dir 1) →
          (towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)) ∧
      (∀ y, D.topCell x N K i y ∈ D.historyDomain x N K h' i →
          ∀ l : LatticeLink (BareSite ι D.L N K) ι,
          towerIndex D.L N K (K - (i + 1)) l.site = y →
          towerIndex D.L N K (K - (i + 1)) (l.site + Pi.single l.dir 1) = y →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)) ∧
      (∀ b ∈ incidentLinks (D.levelCell x N K i ⁻¹' D.historyDomain x N K h' i),
          ∀ l : LatticeLink (BareSite ι D.L N K) ι,
          (towerIndex D.L N K (K - i) l.site = b.site ∨
            towerIndex D.L N K (K - i) l.site = b.site + Pi.single b.dir 1) →
          (towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) = b.site ∨
            towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) =
              b.site + Pi.single b.dir 1) →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)))
    (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
    (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
      Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K) :
    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
      U ∈ D.historyEvent x N K h' j := by
  simp only [historyEvent, Set.mem_iInter, Finset.mem_range]
  refine forall₂_congr fun i hi ↦ ?_
  obtain ⟨hblk, hP, hS⟩ := hgeom i hi
  rw [D.residualGauge_eq_comp_towerIndex N K hi hj P v]
  exact D.gaugeTransform_mem_outcomeEvent_iff x N K hD hT (by omega) (hn i hi) h'
    (hh.2.2 i hi).2.2.1 (hh.2.2 i hi).2.2.2 hblk hP hS _ U

/-- **The premise `hE` of (II-5-73), reduced to the history-domain geometry**
(YM3_main.tex L33937–33950): for every `j < k`, every `h′ ∈ ℋ_j`, every residual gauge of step
`j + 1` and every bare field, `U^r ∈ 𝟏_{h′} ↔ U ∈ 𝟏_{h′}` — the exact form of the premise `hE` of
`sum_historyComplexMeasure_eq_of_historyEvent`; from the inner-bond premises of the collared labels
(`hgeom`, owed), the admission, the I-3-37 instance at `ω_M` (`hT`) and `M Ř_{i+1} L^{i+1} ∣ L^K N`
for `i < k`. -/
theorem historyEvent_residualGauge_iff_of_collaredGeometry (hD : D.HistoryAdmission)
    (hT : IsLieMeanThreshold ι n D.L (meanThreshold D.L)) {k : ℕ} (hk : k ≤ K)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    (hgeom : ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' → ∀ i < j,
      (∀ (r : Fin (K + 1)) (c : ↥(reducedRows D.L N K (D.collaredDomains x N K h' i) r))
          (l : LatticeLink (BareSite ι D.L N K) ι),
          (towerIndex D.L N K r l.site = c.1.site ∨
            towerIndex D.L N K r l.site = c.1.site + Pi.single c.1.dir 1) →
          (towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)) ∧
      (∀ y, D.topCell x N K i y ∈ D.historyDomain x N K h' i →
          ∀ l : LatticeLink (BareSite ι D.L N K) ι,
          towerIndex D.L N K (K - (i + 1)) l.site = y →
          towerIndex D.L N K (K - (i + 1)) (l.site + Pi.single l.dir 1) = y →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)) ∧
      (∀ b ∈ incidentLinks (D.levelCell x N K i ⁻¹' D.historyDomain x N K h' i),
          ∀ l : LatticeLink (BareSite ι D.L N K) ι,
          (towerIndex D.L N K (K - i) l.site = b.site ∨
            towerIndex D.L N K (K - i) l.site = b.site + Pi.single b.dir 1) →
          (towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) = b.site ∨
            towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) =
              b.site + Pi.single b.dir 1) →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0))) :
    ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' →
      ∀ (P : Finset (ι → ZMod (towerSize D.L N (K - (j + 1)))))
        (v : noncentralSites D.L (towerSize D.L N (K - (j + 1))) P →
          Matrix.specialUnitaryGroup n ℂ) (U : LevelField ι n D.L N K),
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (D.residualGauge N K j P v) U ∈ D.historyEvent x N K h' j ↔
        U ∈ D.historyEvent x N K h' j :=
  fun j hj h' hh P v U ↦ D.gaugeTransform_mem_historyEvent_residualGauge_iff x N K hD hT
    (by omega) (fun i hi ↦ hn i (by omega)) hh (hgeom j hj h' hh) P v U

end ConstructionData

namespace ConstructionData

open Classical in
/-- **(II-5-73) at `SU(2)`, `d ≤ 3`, reduced to the history-domain geometry and the domain check**
(YM3_main.tex (II-5-73), L33857–33866): `sum_historyComplexMeasure_eq_of_historyEvent_fin_two` with
its premise `hE` PROVED from the inner-bond premises of the collared labels
(`historyEvent_residualGauge_iff_of_collaredGeometry`). Owed: `hgeom` (the history-domain geometry,
eq:history-step-domain / eq:history-first-domain, L33677–33694, L33896–33912) and `hdom` (the domain
check, L34082–34093), Divergences YM3-HIST-GEOMETRY. **Reduction** of (II-5-73), not the source
statement (the source's hypothesis `ε_j ≤ c₂^SO` enters through `hdom`). -/
theorem sum_historyComplexMeasure_eq_of_collaredGeometry_fin_two {ι : Type*} [Fintype ι]
    [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L]
    [NeZero N] (hd : Fintype.card ι ≤ 3) (hD : D.HistoryAdmission) {k : ℕ} (hk : k ≤ K)
    (hx : ∀ i < k, 1 < x i)
    (hn : ∀ i < k, D.M * D.cellLength x (i + 1) * D.L ^ (i + 1) ∣ towerSize D.L N K)
    (hfin : ∀ j ≤ k, {h : D.HistoryRecord x N K | D.IsHistory x N K j h}.Finite)
    (hgeom : ∀ j < k, ∀ h' : D.HistoryRecord x N K, D.IsHistory x N K j h' → ∀ i < j,
      (∀ (r : Fin (K + 1)) (c : ↥(reducedRows D.L N K (D.collaredDomains x N K h' i) r))
          (l : LatticeLink (BareSite ι D.L N K) ι),
          (towerIndex D.L N K r l.site = c.1.site ∨
            towerIndex D.L N K r l.site = c.1.site + Pi.single c.1.dir 1) →
          (towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site ∨
            towerIndex D.L N K r (l.site + Pi.single l.dir 1) = c.1.site + Pi.single c.1.dir 1) →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)) ∧
      (∀ y, D.topCell x N K i y ∈ D.historyDomain x N K h' i →
          ∀ l : LatticeLink (BareSite ι D.L N K) ι,
          towerIndex D.L N K (K - (i + 1)) l.site = y →
          towerIndex D.L N K (K - (i + 1)) (l.site + Pi.single l.dir 1) = y →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)) ∧
      (∀ b ∈ incidentLinks (D.levelCell x N K i ⁻¹' D.historyDomain x N K h' i),
          ∀ l : LatticeLink (BareSite ι D.L N K) ι,
          (towerIndex D.L N K (K - i) l.site = b.site ∨
            towerIndex D.L N K (K - i) l.site = b.site + Pi.single b.dir 1) →
          (towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) = b.site ∨
            towerIndex D.L N K (K - i) (l.site + Pi.single l.dir 1) =
              b.site + Pi.single b.dir 1) →
          l ∈ innerBonds (Pi.single · 1) (D.collaredDomains x N K h' i 0)))
    (hdom : ∀ j < k, ∀ h : D.HistoryRecord x N K, D.IsHistory x N K (j + 1) h →
      ∀ U ∈ D.historyEvent x N K h j, U ∈ D.plaquettePartEvent x N K (h.stepPart j) j →
      ∀ y ∈ noncentralSites D.L (towerSize D.L N (K - (j + 1))) (D.gaugeSites x N K h j),
        HasUniqueGroupMean (blockContours D.L (towerSize D.L N (K - (j + 1)))
          (stepField D.L N K j (D.blockField N K j U)) y))
    (ς : LevelField ι (Fin 2) D.L N K → ℂ) (hςm : Measurable ς) (hςb : ∃ C, ∀ U, ‖ς U‖ ≤ C)
    (hςu : ∀ (u : BareSite ι D.L N K → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (U : LevelField ι (Fin 2) D.L N K),
      ς (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) = ς U) :
    ∑ h ∈ (hfin k le_rfl).toFinset, D.historyComplexMeasure x N K h k ς =
      ((Measure.pi fun _ : LatticeLink (BareSite ι D.L N K) ι ↦
        specialUnitaryHaar (Fin 2)).withDensityᵥ ς).map (D.blockField N K k) :=
  D.sum_historyComplexMeasure_eq_of_historyEvent_fin_two x N K hd hD hk hx hn hfin
    (D.historyEvent_residualGauge_iff_of_collaredGeometry x N K hD
      (isLieMeanThreshold_meanThreshold_fin_two hd) hk hn hgeom) hdom ς hςm hςb hςu

end ConstructionData

end LatticeGauge.LargeField
