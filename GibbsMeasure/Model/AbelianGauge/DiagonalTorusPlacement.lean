/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AmplifiedTilt
public import GibbsMeasure.Model.AbelianGauge.ArrayTiltTranslate

/-!
# Translations of the diagonal torus and the placement of a box

[LP1, §8.3] places the support box of a local integrand inside one coarse diagonal cell by
choosing the coarse offsets `c'_± ∈ c_± + hℤ`, `c'_3 ∈ c_3 + hℤ` per box
(`eq:diag-coarse-center`). Here the integrand moves instead: a translation `τ_v` with `h ∣ n_a · v`
keeps the fine cell structure aligned (`A' = A + 2 n·v ≡ A mod 2h`), carries the array tilt to the
array tilt of the translated exponents, and moves the seam background by a gauge. The placement of
the box itself is the compatible data of `CubicalCochain.exists_compatibleData` (CompatibleTori),
used in DiagonalAmplification.

* `AffineSignedPerm.pullbackLinkField_translate_add`, `pullbackLinkField_translate_zero`:
  translations compose on link fields.
* `AbelianGauge.exp_lift_arrayTilt_torusPull_translation`: the exponential of the array tilt of a
  translated field is that of the translated exponents, `A' = A + 2 n·v`.
* `LatticeGauge.pullbackLinkField_translate_antidiagStep_antidiagCoordSeam`: the translation by
  `g (e_τ + e_σ)` moves the antidiagonal seam by a level gauge (and keeps the diagonal and the
  transverse seams); `AbelianGauge.pullbackLinkField_translate_antidiagStep_diagTorusBackground`:
  the same for the seam background of `D(a, b, c)`.
* `CubicalCochain.add_site_mem_boxCells`: a translation moves the cells of a box of a frame into
  the box moved by the doubled heights `2 n·v`;
  `AbelianGauge.diagTorusCellLocal_shiftAut_of_isLocalIns`: an insertion local in the torus image
  of a box that a translation carries into an open coarse cell of `(diagFrame, (0, 0, -1), 2H)`
  moves into the open cell of the frame of `D(a, b, 2m)`.
* `AffineSignedPerm.l1Norm_tiltTranslate`: translated exponents keep `|O|₁`. The amplification for
  an insertion anywhere is
  `AbelianGauge.norm_chamberFunctional_arrayTilt_coverTwist_div_le_of_numerator`
  (DiagonalAmplification).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §8.3, eq:diag-coarse-widths, eq:diag-coarse-center, thm:diag-amplification,
  eq:diag-amplified-power.
-/

@[expose] public section

noncomputable section

open MeasureTheory Matrix CubicalCochain CubicalCell ExteriorAlgebra AffineSignedPerm RandomField

/-! ### Translations of link fields -/

namespace AffineSignedPerm

section Translate

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}

open LatticeGauge

/-- **Translations compose on link fields**: `τ_{a + a'}* = τ_a* τ_{a'}*`. -/
theorem pullbackLinkField_translate_add (a a' : (Fin (n + 1) → ℤ) ⧸ Γ)
    (u : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (a + a')) u =
      pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ a)
        (pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
          (LatticeIsometry.translate _ a') u) := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, pullbackLinkField_translate_linkEquiv,
    pullbackLinkField_translate_linkEquiv, add_assoc]

theorem pullbackLinkField_translate_zero
    (u : CubicalCell ((Fin (n + 1) → ℤ) ⧸ Γ) (Fin (n + 1)) 1 → Circle) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
      (LatticeIsometry.translate _ 0) u = u := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, add_zero]

end Translate

end AffineSignedPerm

/-! ### The array tilt of a translated field -/

namespace AbelianGauge

open LatticeGauge

section Transport

variable {d : ℕ} {α : Type*} {nf : α → Fin (d + 1) → ℤ} {per : α → ℤ} {A A' : α → ℤ} {W : ℤ}
  {v : Fin (d + 1) → ℤ}

/-- **The exponential of the array tilt of a translated field** ([LP1, eq:slab-two-arrays] with
the coarse offsets of §8.3): `e^{t V_{(n,A,W)}[O]}(τ_v* u) = e^{t V_{(n,A',W)}[O ∘ τ_v*]}(u)`,
`A' = A + 2 n·v`. -/
theorem exp_lift_arrayTilt_torusPull_translation [Fintype (torusWallGroup nf A W per)]
    [Fintype (torusWallGroup nf A' W per)] (hA : ∀ a, A' a = A a + 2 * dotInt (nf a) v)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (Fin (d + 1) → ℤ) (Fin (d + 1)) 2 →₀ ℝ)) (t : ℝ)
    (u : CubicalCell ((Fin (d + 1) → ℤ) ⧸ frameLattice nf per) (Fin (d + 1)) 2 → ℝ) :
    NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt nf A W per 2 cO))
        (torusPull (frameLattice nf per) (translation v) (translation_right_smul_mem _ v) 2 u) =
      NormedSpace.exp ((t : ℂ) • AddMonoidAlgebra.lift ℂ _ _ charMonoidHom
        (arrayTilt nf A' W per 2 (tiltTranslate v 2 cO))) u := by
  rw [BoundedContinuousFunction.exp_apply, BoundedContinuousFunction.exp_apply,
    BoundedContinuousFunction.smul_apply, BoundedContinuousFunction.smul_apply,
    lift_arrayTilt_torusPull_translation hA]

end Transport

end AbelianGauge

/-! ### The antidiagonal step and the seams -/

namespace LatticeGauge

open AffineSignedPerm

variable {n : ℕ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {τ σ : Fin (n + 1)}

/-- The translation by `g (e_τ + e_σ)` keeps the diagonal seam. -/
theorem pullbackLinkField_translate_antidiagStep_diagCoordSeam (hτσ : τ ≠ σ) {m : ℕ}
    (hd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ - γ σ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ
          ((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1)))) (diagCoordSeam τ σ hd) =
      diagCoordSeam τ σ hd := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, diagCoordSeam_linkEquiv, diagCoordSeam_linkEquiv,
    QuotientAddGroup.mk'_apply, diagCoord_add_mk]
  simp [hτσ, hτσ.symm]

/-- The translation by `g (e_τ + e_σ)` keeps the seam of a transverse coordinate. -/
theorem pullbackLinkField_translate_antidiagStep_axisCoordSeam {μ : Fin (n + 1)} (hμτ : μ ≠ τ)
    (hμσ : μ ≠ σ) {c : ℕ} (hΓ : ∀ γ ∈ Γ, (c : ℤ) ∣ γ μ) (g : ℕ) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ
          ((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1)))) (axisCoordSeam μ hΓ) =
      axisCoordSeam μ hΓ := by
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, axisCoordSeam_linkEquiv, axisCoordSeam_linkEquiv,
    QuotientAddGroup.mk'_apply, axisCoord_add_mk]
  simp [hμτ, hμσ]

/-- **The translation by `g (e_τ + e_σ)` moves the antidiagonal seam by a level gauge**: the gauge
`-1` on the `2g` levels of `x_τ + x_σ mod 2m` below `0`. -/
theorem pullbackLinkField_translate_antidiagStep_antidiagCoordSeam (hτσ : τ ≠ σ) {m : ℕ}
    (hadd : ∀ γ ∈ Γ, (2 * m : ℤ) ∣ γ τ + γ σ) {g : ℕ} (hg : g < m) :
    pullbackLinkField (p := QuotientAddGroup.mk' Γ) (p' := QuotientAddGroup.mk' Γ)
        (LatticeIsometry.translate _ (QuotientAddGroup.mk' Γ
          ((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1)))) (antidiagCoordSeam τ σ hadd) =
      antidiagCoordSeam τ σ hadd * gaugeLinkField (QuotientAddGroup.mk' Γ)
        (fun x ↦ if 2 * m ≤ (antidiagCoord τ σ 0 hadd x).val + 2 * g then -1 else 1) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  funext l
  obtain ⟨⟨x, ν⟩, rfl⟩ := linkEquiv.surjective l
  rw [pullbackLinkField_translate_linkEquiv, Pi.mul_apply, gaugeLinkField_linkEquiv,
    antidiagCoordSeam_linkEquiv, antidiagCoordSeam_linkEquiv, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.mk'_apply, antidiagCoord_add_mk, antidiagCoord_add_mk]
  have hv : ((((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) τ +
      ((g : ℤ) • (Pi.single τ 1 + Pi.single σ 1) : Fin (n + 1) → ℤ) σ : ℤ) : ZMod (2 * m)) =
      ((2 * g : ℕ) : ZMod (2 * m)) := by
    simp [hτσ, Ne.symm hτσ]
    ring
  rw [hv]
  set z := antidiagCoord τ σ 0 hadd x
  have hz := z.val_lt
  have hG : ((2 * g : ℕ) : ZMod (2 * m)).val = 2 * g := ZMod.val_natCast_of_lt (by omega)
  have hzG : (z + ((2 * g : ℕ) : ZMod (2 * m))).val =
      if z.val + 2 * g < 2 * m then z.val + 2 * g else z.val + 2 * g - 2 * m := by
    split_ifs with h
    · rw [ZMod.val_add_of_lt (by rw [hG]; exact h), hG]
    · rw [ZMod.val_add_of_le (by rw [hG]; omega), hG]
  have : Fact (1 < 2 * m) := ⟨by omega⟩
  have hn1 : (-1 : ZMod (2 * m)).val = 2 * m - 1 := by
    rw [ZMod.neg_val, ite_eq_right one_ne_zero, ZMod.val_one]
  have e1 : z + ((2 * g : ℕ) : ZMod (2 * m)) = -1 ↔
      (z + ((2 * g : ℕ) : ZMod (2 * m))).val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have e2 : z = -1 ↔ z.val = 2 * m - 1 := by
    rw [← hn1]; exact (ZMod.val_injective _).eq_iff.symm
  have hstep : ((((Pi.single ν 1 : Fin (n + 1) → ℤ) τ + (Pi.single ν 1 : Fin (n + 1) → ℤ) σ :
      ℤ) : ZMod (2 * m))) = if ν = τ ∨ ν = σ then 1 else 0 := by
    rcases eq_or_ne ν τ with rfl | hντ
    · simp [hτσ.symm]
    rcases eq_or_ne ν σ with rfl | hνσ
    · simp [hντ]
    · simp [hντ, hνσ, Ne.symm hντ, Ne.symm hνσ]
  rw [hstep]
  by_cases hν : ν = τ ∨ ν = σ
  · simp only [hν, true_and, ite_true, e1, e2, hzG, ZMod.val_add_one_eq_ite]
    split_ifs <;> first | omega | simp
  · simp only [hν, false_and, ite_false, add_zero, inv_mul_cancel, mul_one]

end LatticeGauge

/-! ### The seam background of `D(a, b, 2m)` under the translations of the frame lattice -/

namespace AbelianGauge

open LatticeGauge

section Background

variable (a b : ℕ)

/-- **The translation by `g e₊` moves the seam background of `D(a, b, c)` by a level gauge** (for
`eb = 1`): the gauge `-1` on the `2g` levels of `ℓ₊` below `0`. -/
theorem pullbackLinkField_translate_antidiagStep_diagTorusBackground (c : ℕ) (ea ec : ℤ) {g : ℕ}
    (hg : g < b) :
    pullbackLinkField (p := QuotientAddGroup.mk' (diagTorus a b c))
        (p' := QuotientAddGroup.mk' (diagTorus a b c)) (LatticeIsometry.translate _
          (QuotientAddGroup.mk' (diagTorus a b c) ((g : ℤ) • (Pi.single 0 1 + Pi.single 1 1))))
        (diagTorusBackground a b c ea 1 ec) =
      diagTorusBackground a b c ea 1 ec * gaugeLinkField (QuotientAddGroup.mk' (diagTorus a b c))
        (fun x ↦ if 2 * b ≤ (antidiagCoord 0 1 0 (dvd_add_of_mem_diagTorus a b c) x).val + 2 * g
          then -1 else 1) := by
  simp only [diagTorusBackground, zpow_one]
  rw [pullbackLinkField_mul, pullbackLinkField_mul, pullbackLinkField_zpow,
    pullbackLinkField_zpow, pullbackLinkField_translate_antidiagStep_diagCoordSeam (by decide),
    pullbackLinkField_translate_antidiagStep_axisCoordSeam (by decide) (by decide),
    pullbackLinkField_translate_antidiagStep_antidiagCoordSeam (by decide) _ hg]
  ac_rfl

end Background

end AbelianGauge

/-! ### A translated box of the diagonal frame in a coarse cell -/

namespace CubicalCochain

variable {ι : Type*} [Fintype ι] {k : ℕ}

theorem cellMin_add_site (w v : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMin w (⟨c.site + v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k) = cellMin w c + dotInt w v := by
  simp only [cellMin, dotInt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

theorem cellMax_add_site (w v : ι → ℤ) (c : CubicalCell (ι → ℤ) ι k) :
    cellMax w (⟨c.site + v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k) = cellMax w c + dotInt w v := by
  simp only [cellMax, dotInt, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

/-- **A translated box**: the translation by `v` carries the cells strictly inside the box
`(lo, hi)` of a frame into the box moved by the doubled heights `2 n·v`. -/
theorem add_site_mem_boxCells {α : Type*} {n : α → ι → ℤ} {lo hi : α → ℤ}
    {c : CubicalCell (ι → ℤ) ι k} (hc : c ∈ boxCells n lo hi k) (v : ι → ℤ) :
    (⟨c.site + v, c.dirs⟩ : CubicalCell (ι → ℤ) ι k) ∈
      boxCells n (fun a ↦ lo a + 2 * dotInt (n a) v) (fun a ↦ hi a + 2 * dotInt (n a) v) k :=
  fun a ↦ by
    obtain ⟨h1, h2⟩ := hc a
    refine ⟨?_, ?_⟩
    · rw [cellMin_add_site]
      linarith
    · rw [cellMax_add_site]
      linarith

end CubicalCochain

namespace AbelianGauge

open LatticeGauge

section Placement

variable {a b m : ℕ} {g N : Fin 3 → ℕ} {s : Type*} [Fintype s] [DecidableEq s] {r : ℝ}
  [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)]

omit [Fintype ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ))]
  [LinearOrder ((((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) × SignedPerm (Fin 3)) × s)] in
/-- The chamber sites over a point of an open cell of the frame are in the open cell. -/
theorem mem_diagTorusCellSites_of_mem_diagTorusCellCells {j₀ j₁ j₂ : ℕ}
    {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) 0}
    (hc : c ∈ diagTorusCellCells a b m g j₀ j₁ j₂) (π : SignedPerm (Fin 3)) :
    (c.site, π) ∈ diagTorusCellSites a b m g j₀ j₁ j₂ := by
  have hd : (c.dirs : Finset (Fin 3)) = ∅ :=
    Finset.card_eq_zero.1 (Set.powersetCard.card_eq c.dirs)
  obtain ⟨⟨⟨i, hi1, hih, hA⟩, ⟨i', hi1', hih', hB⟩⟩, ⟨i'', hih'', hC⟩⟩ := hc
  simp only [hd, Finset.notMem_empty, ite_false, add_zero] at hih hih' hih'' hA
  exact ⟨⟨⟨i, hi1, hih, hA⟩, ⟨i', hi1', hih', hB⟩⟩, ⟨i'', hih'', hC⟩⟩

omit [DecidableEq s] in
open Classical in
/-- **An insertion local in the torus image of a box moves into an open cell of the frame**: if
the translation by `v` carries the box `(lo, hi)` of the diagonal frame into the open cell `κ` of
`(diagFrame, (0, 0, -1), 2H)`, an even insertion local in the torus image of the box (its links,
its plaquettes and the chamber sites over its points), translated by `v`, is local in the open
cell `κ mod 2N` of the frame of `D(a, b, 2m)`. -/
theorem diagTorusCellLocal_shiftAut_of_isLocalIns {H : ℕ} (h0 : 2 * g 0 = H) (h1 : 2 * g 1 = H)
    (h2 : g 2 = H) (ha : a = N 0 * (2 * g 0)) (hb : b = N 1 * (2 * g 1)) (hm : m = N 2 * g 2)
    {κ : Fin 3 → ℤ} {j : Fin 3 → ℕ}
    (hj : ∀ i, ((κ i : ℤ) : ZMod (2 * N i)) = (j i : ZMod (2 * N i))) {lo hi : Fin 3 → ℤ}
    {v : Fin 3 → ℤ} (hv : ∀ {k : ℕ} (c : CubicalCell (Fin 3 → ℤ) (Fin 3) k),
      c ∈ boxCells diagFrame lo hi k → (⟨c.site + v, c.dirs⟩ : CubicalCell (Fin 3 → ℤ) (Fin 3) k) ∈
        frameCell diagFrame ![0, 0, -1] (2 * H) κ k)
    {G : ConfigEven s (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) r}
    (hG : IsLocalIns
      (torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) 1 ''
        boxCells diagFrame lo hi 1)
      (torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) 2 ''
        boxCells diagFrame lo hi 2)
      {x | ∃ c ∈ boxCells diagFrame lo hi 0,
        x.1 = QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) c.site} G) :
    DiagTorusCellLocal a b m g s r (j 0) (j 1) (j 2)
      (shiftAut (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v) G) := by
  have hcell {k : ℕ} {c : CubicalCell ((Fin 3 → ℤ) ⧸ diagTorus a b ((2 * m : ℕ) : ℤ)) (Fin 3) k}
      (hc : c ∈ shiftCells (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v)
        (torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k ''
          boxCells diagFrame lo hi k)) :
      c ∈ diagTorusCellCells a b m g (j 0) (j 1) (j 2) := by
    obtain ⟨c₀, hc₀, he⟩ := hc
    have e : c = torusCell (QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ))) k
        ⟨c₀.site + v, c₀.dirs⟩ := by
      obtain ⟨x, I⟩ := c
      simp only [torusCell, CubicalCell.mk.injEq] at he ⊢
      refine ⟨?_, he.2.symm⟩
      rw [map_add, he.1, sub_add_cancel]
    rw [e]
    exact torusCell_mem_diagTorusCellCells h0 h1 h2 ha hb hm hj (hv c₀ hc₀)
  refine (IsLocalIns.shiftAut hG _).mono (fun c hc ↦ hcell hc) (fun c hc ↦ hcell hc)
    (fun x hx ↦ ?_)
  obtain ⟨c₀, hc₀, he⟩ := hx
  have hx1 : x.1 - QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) v =
      QuotientAddGroup.mk' (diagTorus a b ((2 * m : ℕ) : ℤ)) c₀.site := by
    simpa [siteShift, sub_eq_add_neg] using he
  have h := hcell (k := 0) (c := ⟨x.1, c₀.dirs⟩) ⟨c₀, hc₀, by
    simp only [torusCell, CubicalCell.mk.injEq, and_true]
    exact hx1.symm⟩
  exact mem_diagTorusCellSites_of_mem_diagTorusCellCells h x.2

end Placement

end AbelianGauge

/-! ### The amplified bound for an insertion anywhere -/

namespace AffineSignedPerm

/-- The translated exponents have the coefficient sum of the exponents. -/
theorem l1Norm_tiltTranslate {ι : Type*} [LinearOrder ι] (v : ι → ℤ) (k : ℕ)
    (cO : AddMonoidAlgebra ℂ (CubicalCell (ι → ℤ) ι k →₀ ℝ)) :
    AddMonoidAlgebra.l1Norm (tiltTranslate v k cO) = AddMonoidAlgebra.l1Norm cO := by
  rw [AddMonoidAlgebra.l1Norm, AddMonoidAlgebra.l1Norm, coeff_tiltTranslate,
    Finsupp.sum_equivMapDomain]

end AffineSignedPerm
