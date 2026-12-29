/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingDifferences
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningCovariance
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionDomain

/-!
# Locality and gauge covariance of the straightened iterates

YM3/YM3_main.tex @5d883a6, proof of Proposition I-87-84 (L26819–26833): "Pulling back by `u`
gives the actual recursion at every point of `𝒰_c`: its first input is `ξA`, and (I-10-60) and
(eq:straightening-covariance) identify each successive contour, endpoint correction and series
logarithm. Unitary conjugation preserves their domains. Block nesting keeps all inputs within
`𝖯_c`. Different covering pieces consequently evaluate the same recursion, since their ungauged
initial data and successive operations coincide. This also proves locality on `𝖯_c`."

* `straighteningStep_congr_field`: `𝒬¹(W, a)(c)` and its domain read the field `W` and the form
  `a` only on the links of the block average on `c` (`blockAverageReadLinks`);
* `straightenedIterate_congr_field`: the iterates `𝒬_k(U; a)(c)` of eq:flat-straightened-recursion
  and their domain read `U` and `a` only on the determining links `𝖣_k(c)` (`determiningLinks`,
  the links with both end points in the double block of `c`, YM3's `𝖯_c`);
* `levelEmbedN_add_succ`: the iterated block centres from level `m` (`levelEmbedN`) one level
  further;
* `straightenedIterate_gaugeTransform`: on the domain, for a unitary gauge `h` of the sites of
  level `m + k`, the transformed iterates are defined and
  `𝒬_k(U^h; Ad(h) a)(c) = Ad(h(x_c)) 𝒬_k(U; a)(c)`, `x_c` the iterated block centre of `c₋`
  (eq:straightening-covariance at every step, with I-3-55 for the bases).
-/

@[expose] public section

open NormedSpace Finset

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

section Step

variable (L : ℕ) {N : ℕ} [NeZero L] [NeZero N]

/-- **`𝒬¹(W, a)(c)` and its domain read `W` and `a` only on the links of the block average on
`c`** (YM3 L18727–18739, L26829–26833): fields and forms agreeing on `blockAverageReadLinks`
give the same one-step straightened average on `c`, defined on the same domain. -/
theorem straighteningStep_congr_field
    {W W' : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ}
    {a a' : Form ι n (ι → ZMod (L * N))} {c : LatticeLink (ι → ZMod N) ι}
    (hW : ∀ l ∈ blockAverageReadLinks L N c, W l = W' l)
    (ha : ∀ l ∈ blockAverageReadLinks L N c, a l = a' l) :
    straighteningStep L N W a c = straighteningStep L N W' a' c ∧
      (straighteningStepDefined L N W a c ↔ straighteningStepDefined L N W' a' c) := by
  have hU : ∀ l ∈ blockAverageReadLinks L N c,
      (expField (fun l ↦ (a l : Matrix n n ℂ)) * W) l =
        (expField (fun l ↦ (a' l : Matrix n n ℂ)) * W') l := fun l hl ↦ by
    simp only [Pi.mul_apply, expField, ha l hl, hW l hl]
  have hcm (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) (m : ι → ℤ)
      (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) :
      complexContourMean (Pi.single · 1) (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
          (torusBlockCenter L N y) m =
        complexContourMean (Pi.single · 1) (expField (fun l ↦ (a' l : Matrix n n ℂ)) * W')
          (torusBlockCenter L N y) m ∧
      complexContourMean (Pi.single · 1) W (torusBlockCenter L N y) m =
        complexContourMean (Pi.single · 1) W' (torusBlockCenter L N y) m := by
    rcases hy with rfl | rfl
    · exact ⟨complexContourMean_congr fun Γ hΓ l hl ↦
          hU l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl),
        complexContourMean_congr fun Γ hΓ l hl ↦
          hW l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl)⟩
    · rw [torusBlockCenter_add_single]
      exact ⟨complexContourMean_congr fun Γ hΓ l hl ↦
          hU l (mem_blockAverageReadLinks_of_mem_contourFamily_add hm hΓ hl),
        complexContourMean_congr fun Γ hΓ l hl ↦
          hW l (mem_blockAverageReadLinks_of_mem_contourFamily_add hm hΓ hl)⟩
  have hv (y : ι → ZMod N) (hy : y = c.site ∨ y = c.site + Pi.single c.dir 1) :
      straighteningVertex L N W a y = straighteningVertex L N W' a' y := by
    have hs : ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W a y m =
        ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), straighteningAngle L N W' a' y m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [straighteningAngle, (hcm y hy m hm).1, (hcm y hy m hm).2]
    simp only [straighteningVertex, hs]
  have hM := complexBlockAverage_congr_of_readLinks hW
  have hM' := complexBlockAverage_congr_of_readLinks hU
  refine ⟨?_, ?_⟩
  · unfold straighteningStep
    rw [hv _ (Or.inl rfl), hv _ (Or.inr rfl), hM, hM']
  · unfold straighteningStepDefined
    rw [mem_complexBlockAverageDomain_congr_of_readLinks hW,
      mem_complexBlockAverageDomain_congr_of_readLinks hU, hv _ (Or.inl rfl), hv _ (Or.inr rfl),
      hM, hM']
    refine and_congr_right' (and_congr_right' (and_congr_left' ?_))
    refine forall₂_congr fun y hy ↦ forall₂_congr fun m hm ↦ ?_
    have hy' : y = c.site ∨ y = c.site + Pi.single c.dir 1 := by
      rcases hy with hy | hy
      · exact Or.inl hy
      · exact Or.inr (Set.mem_singleton_iff.1 hy)
    rw [(hcm y hy' m hm).1, (hcm y hy' m hm).2]

end Step

section Tower

variable {L N : ℕ} [NeZero L] [NeZero N]

/-- **The straightened iterates and their domain read `U` and `a` only on `𝖣_k(c)`** (YM3
L26829–26833, "Block nesting keeps all inputs within `𝖯_c` … This also proves locality on
`𝖯_c`"): fields and forms of level `m + k` agreeing on the determining links of `c` give the same
iterates `𝒬_k(U; a)(c)`, defined on the same domain. -/
theorem straightenedIterate_congr_field (m : ℕ) : ∀ (k : ℕ)
    {U U' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {a a' : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    (∀ l ∈ determiningLinks L N m k c, U l = U' l) →
    (∀ l ∈ determiningLinks L N m k c, a l = a' l) →
    straightenedIterate L N m k U a c = straightenedIterate L N m k U' a' c ∧
      (straightenedIterateDefined L N m k U a c ↔ straightenedIterateDefined L N m k U' a' c)
  | 0, _, _, _, _, c, _, ha => ⟨ha c (mem_determiningLinks.2
      ⟨Or.inl (towerIndex_self (k := m) c.site), Or.inr (towerIndex_self (k := m) _)⟩), Iff.rfl⟩
  | k + 1, U, U', a, a', c, hU, ha => by
    have hstep (l' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)
        (hl' : l' ∈ determiningLinks L N m k c) :=
      straighteningStep_congr_field L (W := U) (W' := U') (a := a) (a' := a') (c := l')
        (fun l hl ↦ hU l (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl' hl))
        (fun l hl ↦ ha l (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl' hl))
    have hM : ∀ l' ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) U l' =
          complexBlockAverage L (towerSize L N (m + k)) U' l' := fun l' hl' ↦
      complexBlockAverage_congr_of_readLinks fun l hl ↦
        hU l (mem_determiningLinks_succ_of_mem_blockAverageReadLinks m k hl' hl)
    have ih := straightenedIterate_congr_field m k hM fun l' hl' ↦ (hstep l' hl').1
    refine ⟨ih.1, ?_⟩
    change ((∀ l ∈ determiningLinks L N m k c,
        straighteningStepDefined L (towerSize L N (m + k)) U a l) ∧
        straightenedIterateDefined L N m k (complexBlockAverage L (towerSize L N (m + k)) U)
          (straighteningStep L (towerSize L N (m + k)) U a) c) ↔
      ((∀ l ∈ determiningLinks L N m k c,
        straighteningStepDefined L (towerSize L N (m + k)) U' a' l) ∧
        straightenedIterateDefined L N m k (complexBlockAverage L (towerSize L N (m + k)) U')
          (straighteningStep L (towerSize L N (m + k)) U' a') c)
    exact and_congr (forall₂_congr fun l' hl' ↦ (hstep l' hl').2) ih.2

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **The iterated block centres one level further**: the centre of the block of level
`m + (k + 1)` of the iterated block centre of a site of level `m`. -/
theorem levelEmbedN_add_succ (m k : ℕ) (z : ι → ZMod (towerSize L N m)) :
    levelEmbedN L N (m + (k + 1)) m z =
      torusBlockCenter L (towerSize L N (m + k)) (levelEmbedN L N (m + k) m z) := by
  rw [levelEmbedN_of_le (by omega), levelEmbedN_of_le (by omega)]
  exact levelEmbed_castSucc_apply (m + k) ⟨m, by omega⟩ z

variable [Nonempty n]

/-- **eq:straightening-covariance along the straightened iterates** (YM3 L26819–26827,
lem:one-step-straightening L18905–18917 at every step and I-3-55 for the bases): on the domain
`straightenedIterateDefined`, for a unitary gauge `h` of the sites of level `m + k`, the iterates
of `(U^h, Ad(h) a)` are defined and `𝒬_k(U^h; Ad(h) a)(c) = Ad(h(x_c)) 𝒬_k(U; a)(c)`, `x_c` the
iterated block centre of `c₋` (`levelEmbedN`). -/
theorem straightenedIterate_gaugeTransform (m : ℕ) : ∀ (k : ℕ)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    {U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ}
    {a : Form ι n (ι → ZMod (towerSize L N (m + k)))}
    {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
    straightenedIterateDefined L N m k U a c →
    straightenedIterateDefined L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c ∧
      straightenedIterate L N m k (gaugeTransform LatticeLink.site
        (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U)
        (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c =
      tracelessConj n (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ)
        (straightenedIterate L N m k U a c)
  | 0, h, U, a, c, _ => by
    refine ⟨trivial, ?_⟩
    change tracelessConj n (h c.site : Matrix n n ℂ) (a c) =
      tracelessConj n (h (levelEmbedN L N m m c.site) : Matrix n n ℂ) (a c)
    rw [levelEmbedN_self]
  | k + 1, h, U, a, c, hdef => by
    obtain ⟨hst, hdef'⟩ := hdef
    have hM : ∀ l ∈ determiningLinks L N m k c,
        complexBlockAverage L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U) l =
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ fun y ↦ h (torusBlockCenter L (towerSize L N (m + k)) y))
          (complexBlockAverage L (towerSize L N (m + k)) U) l := fun l hl ↦ by
      refine (complexBlockAverage_gaugeTransform_unitary h (hst l hl).1).2.trans ?_
      rw [gaugeTransform_apply]
      simp only [Function.comp_apply, LatticeLink.target, torusBlockCenter_add_single]
      rfl
    have hS : ∀ l ∈ determiningLinks L N m k c,
        straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U)
          (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) l =
        tracelessConj n (h (torusBlockCenter L (towerSize L N (m + k)) l.site) : Matrix n n ℂ)
          (straighteningStep L (towerSize L N (m + k)) U a l) := fun l hl ↦
      (straighteningStep_gaugeTransform L h (hst l hl)).2
    have hc := straightenedIterate_congr_field m k hM hS
    have ih := straightenedIterate_gaugeTransform m k
      (fun y ↦ h (torusBlockCenter L (towerSize L N (m + k)) y)) hdef'
    refine ⟨⟨fun l hl ↦ (straighteningStep_gaugeTransform L h (hst l hl)).1, hc.2.2 ih.1⟩, ?_⟩
    change straightenedIterate L N m k (complexBlockAverage L (towerSize L N (m + k))
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Unitary.toUnits ∘ h) U))
        (straighteningStep L (towerSize L N (m + k)) (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h) U)
          (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l))) c = _
    rw [hc.1, ih.2, levelEmbedN_add_succ]
    rfl

end Tower

end LatticeGauge.LargeField
