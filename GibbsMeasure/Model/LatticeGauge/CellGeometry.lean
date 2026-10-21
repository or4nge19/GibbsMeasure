/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.CellAverage
public import GibbsMeasure.Mathlib.Analysis.InnerProductSpace.GridReflection

/-!
# The lattice in the continuum torus: plaquette squares and the cells

The sites `y ∈ (ℤ/2Nℓ)^d` of the lattice of spacing `ε` sit at `ε (y + ½)` in the continuum torus
of period `2Nℓε` ([Y] §3.1: the bare lattice `εℤ⁴ + ε/2 (1,1,1,1)`; [Y]'s centred torus
`[-L^m, L^m]` differs by the translation by `Nℓε`, which preserves the grid of the cells). A
plaquette is the closed square `ε (y + ½ + s e_α + t e_β)`, `s, t ∈ [0, 1]`, in all periodic lifts
(`LatticeGauge.plaquetteSquare`); the cells of side `ℓ` are the open boxes of side `εℓ`
(`EuclideanSpace.gridOpenCell (ε ℓ)`), whose closures carry the sites `cellCore ℓ 0 c`.

* `LatticeGauge.corners_eq`: the corners of a plaquette are `y, y + e_α, y + e_β, y + e_α + e_β`.
* `LatticeGauge.not_corners_subset_cellCore_of_mem`: **a plaquette whose square meets the open cell
  `c` lies at no depth in another cell**: its corners are not all sites of a cell `c' ≠ c`.
* `LatticeGauge.re_sum_cellConj_eq_re_sum_periodisedWeight_of_subset`: the cell average
  ([Y] (3.18), (6.18)) for domains with hulls `X⁺ ⊂ c°` and the locality (d1) on `plaq(X⁺)`, the
  plaquettes whose squares meet `X⁺` ([Y]'s `𝒳_c` and `plaq`): the hypothesis `h𝒳` of
  `re_sum_cellConj_eq_re_sum_periodisedWeight` is a theorem.

## References

* [Y] the Yang–Mills Theorem 0 manuscript, §3.1, §3.5, §3.6 (Lemma 3.13 (ii), (3.18)).
-/

@[expose] public section

open MeasureTheory Set EuclideanSpace
open scoped ComplexConjugate

namespace LatticeGauge

variable {d N ℓ : ℕ}

/-- **The corners of a plaquette** at `y` spanned by `α < β`:
`y, y + e_α, y + e_β, y + e_α + e_β`. -/
theorem corners_eq {X ι : Type*} [AddCommGroup X] [LinearOrder ι] [DecidableEq X] (e : ι → X)
    (p : LatticePlaquette X ι) :
    p.corners e = {p.site, p.site + e p.dir1, p.site + e p.dir2, p.site + e p.dir1 + e p.dir2} := by
  ext z
  simp only [LatticePlaquette.corners, LatticePlaquette.mem_links, mem_ofPred_eq, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨l, hl, hz⟩
    rcases hl with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl <;> simp [add_right_comm]
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨⟨p.site, p.dir1⟩, .inl rfl, .inl rfl⟩
    · exact ⟨⟨p.site, p.dir1⟩, .inl rfl, .inr rfl⟩
    · exact ⟨⟨p.site, p.dir2⟩, .inr (.inr (.inr rfl)), .inr rfl⟩
    · exact ⟨⟨p.site + e p.dir1, p.dir2⟩, .inr (.inl rfl), .inr rfl⟩

/-- **The square of a plaquette** in the continuum torus of spacing `ε` and period `2Nℓε`, in all
periodic lifts: `ε (y + ½ + s e_α + t e_β)`, `s, t ∈ [0, 1]`. -/
def plaquetteSquare (ε : ℝ) (p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, ∃ k : Fin d → ℤ, ∀ μ,
    x μ = ε * ((p.site μ).val + 1 / 2 + (if μ = p.dir1 then s else 0) +
      (if μ = p.dir2 then t else 0) + 2 * N * ℓ * k μ)}

/-- `plaq(Y)`: the plaquettes whose squares meet `Y`. -/
def plaquettesMeeting (ε : ℝ) (Y : Set (EuclideanSpace ℝ (Fin d))) :
    Set (LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)) :=
  {p | (plaquetteSquare ε p ∩ Y).Nonempty}

variable [NeZero N] [NeZero ℓ]

omit [NeZero ℓ] in
/-- The positions of the sites of a cell: `ℓ c ≤ y < ℓ c + ℓ`. -/
theorem val_mem_of_mem_cellCore {D : ℕ} {c : Fin d → ZMod (2 * N)}
    {z : Fin d → ZMod (2 * (N * ℓ))} (hz : z ∈ cellCore ℓ D c) (μ : Fin d) :
    ℓ * (c μ).val ≤ (z μ).val ∧ (z μ).val + 1 ≤ ℓ * (c μ).val + ℓ := by
  obtain ⟨r, -, rfl⟩ := hz
  rw [MeasureTheory.GibbsMeasure.val_blockSite]
  have := (r μ).isLt
  omega

/-- A step `y ↦ y + 1` inside one cell does not wrap around the torus. -/
theorem val_add_one_of_mem {c : ZMod (2 * N)} {y : ZMod (2 * (N * ℓ))}
    (hy : ℓ * c.val ≤ y.val ∧ y.val + 1 ≤ ℓ * c.val + ℓ)
    (hy' : ℓ * c.val ≤ (y + 1).val ∧ (y + 1).val + 1 ≤ ℓ * c.val + ℓ) :
    (y + 1).val = y.val + 1 := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have h2 : 1 < 2 * (N * ℓ) := by nlinarith
  have : Fact (1 < 2 * (N * ℓ)) := ⟨h2⟩
  have hval : (y + 1).val = (y.val + 1) % (2 * (N * ℓ)) := by rw [ZMod.val_add, ZMod.val_one]
  have hlt := ZMod.val_lt y
  rcases Nat.lt_or_ge (y.val + 1) (2 * (N * ℓ)) with h | h
  · rw [hval]
    exact Nat.mod_eq_of_lt h
  · -- wrap-around: then `(y + 1).val = 0`, so `c = 0` and `y < ℓ < 2Nℓ - 1`
    exfalso
    have he : y.val + 1 = 2 * (N * ℓ) := by omega
    rw [hval, he, Nat.mod_self] at hy'
    have hc : c.val = 0 := by
      rcases Nat.eq_zero_or_pos c.val with h0 | h0
      · exact h0
      · nlinarith [hy'.1]
    rw [hc] at hy
    nlinarith [hy.2]

/-- **A plaquette whose square meets the open cell `c` lies in no other cell**: its corners are not
all sites of a cell `c' ≠ c`, at any depth. -/
theorem not_corners_subset_cellCore_of_mem {ε : ℝ} (hε : 0 < ε)
    {p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ plaquetteSquare ε p) {c c' : Fin d → ZMod (2 * N)}
    (hc : x ∈ gridOpenCell (ε * ℓ) c) (hcc' : c' ≠ c) (D : ℕ) :
    ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c' := by
  intro hsub
  have hsub0 : p.corners (Pi.single · 1) ⊆ cellCore ℓ 0 c' :=
    hsub.trans (cellCore_mono (Nat.zero_le D) c')
  obtain ⟨μ, hμ⟩ : ∃ μ, c' μ ≠ c μ := by
    by_contra h
    push Not at h
    exact hcc' (funext h)
  obtain ⟨s, hs, t, ht, k, hxk⟩ := hx
  obtain ⟨j, hj, hj1, hj2⟩ := hc μ
  have hcorner : ∀ z ∈ p.corners (Pi.single · 1),
      ℓ * (c' μ).val ≤ (z μ).val ∧ (z μ).val + 1 ≤ ℓ * (c' μ).val + ℓ := fun z hz ↦
    val_mem_of_mem_cellCore (hsub0 hz) μ
  rw [corners_eq] at hcorner
  have hy := hcorner p.site (by simp)
  set v := (p.site μ).val with hv
  set σ : ℝ := (if μ = p.dir1 then s else 0) + (if μ = p.dir2 then t else 0) with hσ
  have hne : p.dir1 ≠ p.dir2 := p.dir1_lt_dir2.ne
  -- the square stays inside the closed cell `c'` in the direction `μ`
  have hlow : (ℓ * (c' μ).val : ℝ) ≤ v := by exact_mod_cast hy.1
  have hupp : (v : ℝ) + σ + 1 ≤ ℓ * (c' μ).val + ℓ := by
    by_cases h1 : μ = p.dir1
    · have h2 : μ ≠ p.dir2 := h1 ▸ hne
      have hz := hcorner (p.site + Pi.single p.dir1 (1 : ZMod (2 * (N * ℓ)))) (by simp)
      have hcoord : (p.site + Pi.single p.dir1 (1 : ZMod (2 * (N * ℓ))) :
          Fin d → ZMod (2 * (N * ℓ))) μ = p.site μ + 1 := by
        rw [Pi.add_apply, h1, Pi.single_eq_same]
      rw [hcoord] at hz
      rw [val_add_one_of_mem hy hz] at hz
      have : ((v + 1 + 1 : ℕ) : ℝ) ≤ ((ℓ * (c' μ).val + ℓ : ℕ) : ℝ) := by exact_mod_cast hz.2
      push_cast at this
      have hσv : σ = s := by rw [hσ, ite_eq_left h1, ite_eq_right h2, add_zero]
      rw [hσv]
      linarith [hs.2]
    · by_cases h2 : μ = p.dir2
      · have hz := hcorner (p.site + Pi.single p.dir2 (1 : ZMod (2 * (N * ℓ)))) (by simp)
        have hcoord : (p.site + Pi.single p.dir2 (1 : ZMod (2 * (N * ℓ))) :
            Fin d → ZMod (2 * (N * ℓ))) μ = p.site μ + 1 := by
          rw [Pi.add_apply, h2, Pi.single_eq_same]
        rw [hcoord] at hz
        rw [val_add_one_of_mem hy hz] at hz
        have : ((v + 1 + 1 : ℕ) : ℝ) ≤ ((ℓ * (c' μ).val + ℓ : ℕ) : ℝ) := by exact_mod_cast hz.2
        push_cast at this
        have hσv : σ = t := by rw [hσ, ite_eq_right h1, ite_eq_left h2, zero_add]
        rw [hσv]
        linarith [ht.2]
      · have : ((v + 1 : ℕ) : ℝ) ≤ ((ℓ * (c' μ).val + ℓ : ℕ) : ℝ) := by exact_mod_cast hy.2
        push_cast at this
        have hσv : σ = 0 := by rw [hσ, ite_eq_right h1, ite_eq_right h2, add_zero]
        rw [hσv]
        linarith
  have hσ0 : 0 ≤ σ := by
    simp only [hσ]
    split_ifs <;> linarith [hs.1, ht.1]
  -- compare the cell `j` of `x` with the cell `c' + 2N k` of the square
  have hxμ : x μ = ε * (v + 1 / 2 + σ + 2 * N * ℓ * k μ) := by
    rw [hxk μ, hσ]
    ring
  set K : ℤ := (c' μ).val + 2 * N * k μ with hK
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
  have hA1 : (ℓ : ℝ) * j < v + 1 / 2 + σ + 2 * N * ℓ * k μ := by
    have h := hj1
    rw [hxμ, show ε * ℓ * j = ε * (ℓ * j) by ring] at h
    exact lt_of_mul_lt_mul_left h hε.le
  have hA2 : v + 1 / 2 + σ + 2 * N * ℓ * k μ < (ℓ : ℝ) * (j + 1) := by
    have h := hj2
    rw [hxμ, show ε * ℓ * (j + 1) = ε * (ℓ * (j + 1)) by ring] at h
    exact lt_of_mul_lt_mul_left h hε.le
  have e1 : (ℓ : ℝ) * j < ℓ * (K + 1) := by
    simp only [hK]
    push_cast
    nlinarith
  have e2 : (ℓ : ℝ) * K < ℓ * (j + 1) := by
    simp only [hK]
    push_cast
    nlinarith
  have f1 : j < K + 1 := by exact_mod_cast lt_of_mul_lt_mul_left e1 hℓ.le
  have f2 : K < j + 1 := by exact_mod_cast lt_of_mul_lt_mul_left e2 hℓ.le
  have hjK : j = K := by omega
  apply hμ
  rw [← hj, hjK, hK]
  push_cast
  rw [ZMod.natCast_zmod_val, show ((2 : ZMod (2 * N)) * N) = ((2 * N : ℕ) : ZMod (2 * N)) by
    push_cast; ring, ZMod.natCast_self, zero_mul, add_zero]

/-- The plaquettes meeting a subset of the open cell `c` lie in no other cell. -/
theorem not_corners_subset_cellCore_of_subset {ε : ℝ} (hε : 0 < ε)
    {Y : Set (EuclideanSpace ℝ (Fin d))} {c : Fin d → ZMod (2 * N)}
    (hY : Y ⊆ gridOpenCell (ε * ℓ) c)
    {p : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d)}
    (hp : p ∈ plaquettesMeeting (N := N) (ℓ := ℓ) ε Y) {c' : Fin d → ZMod (2 * N)} (hcc' : c' ≠ c)
    (D : ℕ) : ¬ p.corners (Pi.single · 1) ⊆ cellCore ℓ D c' := by
  obtain ⟨x, hxp, hxY⟩ := hp
  exact not_corners_subset_cellCore_of_mem hε hxp (hY hxY) hcc' D

/-- **The cell average of the bulk energies for domains with hulls in the cells** ([Y] (3.18),
(6.18)): with `𝒳 c` the domains whose hull `X⁺` lies in the open cell `c` and the locality (d1) of
the local terms on `plaq(X⁺)`, the real part of the re-centred bulk counterterm is the real part of
the bulk energy of the periodised weight. -/
theorem re_sum_cellConj_eq_re_sum_periodisedWeight_of_subset {𝔇 : Type*}
    {𝒳 : (Fin d → ZMod (2 * N)) → Finset 𝔇} {Xplus : 𝔇 → Set (EuclideanSpace ℝ (Fin d))}
    {E : 𝔇 → (LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ) → ℂ} {ε : ℝ}
    (hε : 0 < ε)
    (hE : ∀ X v v', (∀ p ∈ plaquettesMeeting (N := N) (ℓ := ℓ) ε (Xplus X), v p = v' p) →
      E X v = E X v')
    (h𝒳 : ∀ c, ∀ X ∈ 𝒳 c, Xplus X ⊆ gridOpenCell (ε * ℓ) c) {c₀ : Fin d → ZMod (2 * N)} {D : ℕ}
    {w : LatticePlaquette (Fin d → ZMod (2 * (N * ℓ))) (Fin d) → ℂ}
    (hw : ∀ p, w p ≠ 0 → p.corners (Pi.single · 1) ⊆ cellCore ℓ D c₀) :
    (∑ c, if Even (∑ k, (c k - c₀ k).val) then ∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w)
      else conj (∑ X ∈ 𝒳 c, E X (cellWeightCopy ℓ c₀ c w))).re =
      (∑ c, ∑ X ∈ 𝒳 c, E X (periodisedWeight ℓ c₀ w)).re :=
  re_sum_cellConj_eq_re_sum_periodisedWeight hE
    (fun c X hX _p hp _c' hc' ↦ not_corners_subset_cellCore_of_subset hε (h𝒳 c X hX) hp hc' D) hw

end LatticeGauge
