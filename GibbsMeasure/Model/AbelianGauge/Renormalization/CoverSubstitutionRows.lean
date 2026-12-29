/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverSubstitutionColumns

/-!
# `sub_{Y,B}` of two tori along the signed generator map at the levels `k ≥ 1`

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13195 and l.13206–13210 at `k ≥ 1`
("First compare a connection pair with its global pullback ... The reconstruction formulas ...
involve only `Δ_y`, its type-`3` bonds, and the outward boundary pair. Their membership indicators
agree by common-lift separation"): the reconstruction substitutions `sub_{Y,B}` of a smaller and
a top torus are intertwined by `copyFirstAlgMap`, the form of the premise `hsub` of
`map_chamberFiniteActivity_copyLift`.

* `HolderPair.ofSites_torusReduce_snd_eq_iff`: a Hölder pair of the top torus is the boundary pair
  `(x, x^{(3)})` iff its reduction is (`2 (s_c + 1) < L^k N₁`).
* `copySign_mul_apply_eq_of_copy`, `copySign_mul_ite_eq_of_copy`: the ordinary and the Hölder
  columns of `hT` from the entries at the sites of `B` and the support of the rows.
* `mem_image_of_reconstructionInC_apply_ne_zero` and its three companions: the rows over a label
  of `B_u` whose block lies in `B` are supported on the copy of `B` (and of `Y`).
* `mem_unitLabelsOver_iff_of_block`: the unit labels over `Y₁`, `Y₂` correspond on `B_u`.
* `copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap`: `Φ ∘ sub_{Y₁,B} = sub_{Y₂,B} ∘ Φ`.

PREMISES, said first (the last statement): the gauged connections `A_i - ∇Λ_i` agree on a region
`R`; the reductions are injective on `B_u` (unit torus `N₁`) and on `B` (site torus `L^k N₁`); the
tying conditions of the common lift (ruling 322): every unit label over `Y₁` is the reduction of a
unit site of `B_u`, the blocks of those unit sites lie in `B`, `Y₂` lies in the copy of `B`, the
blocks of the sites of `B` and of their type-`3` neighbours lie in `B_u`, and the blocks of `B_u`
and the points `x^{(3)} - e_μ` lie in `R`; the memberships in `Y₁`, `Y₂` agree on the blocks of
`B_u`; the gauge phases are the antiperiodic signs on `B` and at the centres of the blocks of
`B_u`. Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm
  EuclideanSpace CubicalCell

namespace AbelianGauge.Extraction

open OddCover

/-- **A Hölder pair of the top torus is a boundary pair iff its reduction is**: for `n₁ ∣ n₂` and
`2 (s_c + 1) < n₁`, the reduction `HolderPair.ofSites (pr x) (pr x')` of a Hölder pair `(x, x')`
has second point the type-`3` neighbour of `pr x` iff `x' = x^{(3)}` (the reduction is injective
on the sup-ball of radius `s_c + 1`, `ZMod.eq_of_torusSupDist_lt_of_castHom_eq`). -/
theorem HolderPair.ofSites_torusReduce_snd_eq_iff {n₁ n₂ sc : ℕ} [NeZero n₁] [NeZero n₂]
    (hN : n₁ ∣ n₂) (hsc : 2 * (sc + 1) < n₁) (π : HolderPair n₂ sc) :
    (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN π.1.1.1, π.1.1.2)
        (torusReduce (Fin 3) hN π.1.2.1, π.1.2.2)).1.2 =
        chamberNeighbor (ZMod.torusCast n₁) (torusReduce (Fin 3) hN π.1.1.1, π.1.1.2)
          (Fin.last 3) ↔
      π.1.2 = chamberNeighbor (ZMod.torusCast n₂) π.1.1 (Fin.last 3) := by
  have h3' : 3 ≤ n₂ := (show 3 ≤ n₁ by omega).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne n₂)) hN)
  have hne : π.1.1 ≠ π.1.2 := π.2.1
  have hd : ZMod.torusSupDist π.1.1.1 π.1.2.1 ≤ sc := π.2.2
  have hd₁ : ZMod.torusSupDist (torusReduce (Fin 3) hN π.1.1.1)
      (torusReduce (Fin 3) hN π.1.2.1) ≤ sc :=
    (ZMod.torusSupDist_castHom_le hN π.1.1.1 π.1.2.1).trans hd
  have hne₁ : ((torusReduce (Fin 3) hN π.1.1.1, π.1.1.2) : ChamberSite n₁) ≠
      (torusReduce (Fin 3) hN π.1.2.1, π.1.2.2) := by
    intro he
    have hf := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    have he1 : π.1.1.1 = π.1.2.1 :=
      ZMod.eq_of_torusSupDist_lt_of_castHom_eq hN (hd.trans_lt (by omega))
        fun μ ↦ congrFun hf μ
    exact hne (Prod.ext he1 hs)
  rw [HolderPair.ofSites_of_ne hne₁ hd₁]
  have hn := torusReduce_chamberNeighbor hN π.1.1.1 π.1.1.2 (Fin.last 3)
  constructor
  · intro h
    have hb := h.trans hn.symm
    have hb1 := congrArg Prod.fst hb
    have hb2 := congrArg Prod.snd hb
    refine Prod.ext ?_ hb2
    refine ZMod.eq_of_torusSupDist_lt_of_castHom_eq hN ?_ fun μ ↦ congrFun hb1 μ
    calc ZMod.torusSupDist π.1.2.1
          (chamberNeighbor (ZMod.torusCast n₂) (π.1.1.1, π.1.1.2) (Fin.last 3)).1
        ≤ ZMod.torusSupDist π.1.2.1 π.1.1.1 + ZMod.torusSupDist π.1.1.1
          (chamberNeighbor (ZMod.torusCast n₂) (π.1.1.1, π.1.1.2) (Fin.last 3)).1 :=
          ZMod.torusSupDist_triangle _ _ _
      _ ≤ sc + 1 := add_le_add (by rw [ZMod.torusSupDist_comm]; exact hd)
          (torusSupDist_chamberNeighbor_last_le_one h3' (π.1.1.1, π.1.1.2))
      _ < n₁ := by omega
  · intro h
    rw [h]
    exact hn

variable {n₁ n₂ : ℕ} {B : Finset (Fin 3 → ℤ)} {κ₁ κ₂ s : Type*}

/-- PREMISES, said first: `hsign`, the entries at the reductions of the sites of `B` agree after
the signs; `hsupp`, the row `a'` of the top torus is supported on the copy of `B`.
**An ordinary column of the row correspondence**: `σ(x) T a (pr x, β) = σ_u S a' (x, β)` at every
chamber site `x` of the top torus (`σ = copySign`, zero off the copy of `B`). -/
theorem copySign_mul_apply_eq_of_copy (hN : n₁ ∣ n₂) (T : Matrix κ₁ (ChamberSite n₁ × s) ℂ)
    (S : Matrix κ₂ (ChamberSite n₂ × s) ℂ) (a : κ₁) (a' : κ₂) (σu : ℂ)
    (hsign : ∀ z ∈ B, ∀ g β, copySign n₁ n₂ B (latticeProj n₂ z) *
        T a ((latticeProj n₁ z, g), β) = σu * S a' ((latticeProj n₂ z, g), β))
    (hsupp : ∀ c, S a' c ≠ 0 → c.1.1 ∈ B.image (latticeProj n₂)) (x : ChamberSite n₂) (β : s) :
    copySign n₁ n₂ B x.1 * T a ((torusReduce (Fin 3) hN x.1, x.2), β) = σu * S a' (x, β) := by
  by_cases hx : x.1 ∈ B.image (latticeProj n₂)
  · obtain ⟨z, hz, hzx⟩ := mem_image.1 hx
    obtain ⟨y, g⟩ := x
    simp only at hzx ⊢
    subst hzx
    rw [torusReduce_latticeProj]
    exact hsign z hz g β
  · have hS : S a' (x, β) = 0 := by
      by_contra h
      exact hx (hsupp _ h)
    simp only [copySign, hx, ite_false, zero_mul, hS, mul_zero]

/-- PREMISES, said first: as in `copySign_mul_apply_eq_of_copy`, and `2 (s_c + 1) < n₁`.
**A Hölder-pair column of the row correspondence**: the boundary-pair entries
`[π' = (x, x^{(3)})] T a (x, β)` of the two tori agree after the signs at every Hölder pair of the
top torus and its reduction. -/
theorem copySign_mul_ite_eq_of_copy [NeZero n₁] [NeZero n₂] {sc : ℕ} (hN : n₁ ∣ n₂)
    (hsc : 2 * (sc + 1) < n₁) (T : Matrix κ₁ (ChamberSite n₁ × s) ℂ)
    (S : Matrix κ₂ (ChamberSite n₂ × s) ℂ) (a : κ₁) (a' : κ₂) (σu : ℂ)
    (hsign : ∀ z ∈ B, ∀ g β, copySign n₁ n₂ B (latticeProj n₂ z) *
        T a ((latticeProj n₁ z, g), β) = σu * S a' ((latticeProj n₂ z, g), β))
    (hsupp : ∀ c, S a' c ≠ 0 → c.1.1 ∈ B.image (latticeProj n₂)) (π : HolderPair n₂ sc)
    (β : s) :
    copySign n₁ n₂ B π.1.1.1 *
        (if (HolderPair.ofSites (sc := sc) (torusReduce (Fin 3) hN π.1.1.1, π.1.1.2)
            (torusReduce (Fin 3) hN π.1.2.1, π.1.2.2)).1.2 =
          chamberNeighbor (ZMod.torusCast n₁) (torusReduce (Fin 3) hN π.1.1.1, π.1.1.2)
            (Fin.last 3)
        then T a ((torusReduce (Fin 3) hN π.1.1.1, π.1.1.2), β) else 0) =
      σu * (if π.1.2 = chamberNeighbor (ZMod.torusCast n₂) π.1.1 (Fin.last 3)
        then S a' (π.1.1, β) else 0) := by
  rw [if_congr (HolderPair.ofSites_torusReduce_snd_eq_iff hN hsc π) rfl rfl]
  split_ifs
  · exact copySign_mul_apply_eq_of_copy hN T S a a' σu hsign hsupp π.1.1 β
  · rw [mul_zero, mul_zero]

section Support

variable {L k N : ℕ} [NeZero L] [NeZero N] [DecidableEq s] [Fintype s]
  (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod (L ^ k * N))) (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ) (Y : Set (Fin 3 → ZMod (L ^ k * N))) [DecidablePred (· ∈ Y)] {bt : Fin 3 → ℤ}

/-- A site of the block of side `L^k` of the reduction of `b̃` is the reduction of a site of
the block of `b̃`, hence of `B` when that block lies in `B`. -/
theorem mem_image_of_torusCoarse_eq (hblock : ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B)
    {v : Fin 3 → ZMod (L ^ k * N)} (hv : torusCoarse (L ^ k) N v = latticeProj N bt) :
    v ∈ B.image (latticeProj (L ^ k * N)) := by
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  obtain ⟨z, hz, hzv⟩ := exists_latticeCoarse_eq hv
  exact mem_image.2 ⟨z, hblock z hz, hzv⟩

/-- PREMISES, said first: the block of `b̃` lies in `B` and `Y` in the copy of `B`.
**The first row of `sub_{Y,B}` over `pr b̃` is supported on the copy of `B`**
(`exists_of_reconstructionInC_apply_ne_zero`). -/
theorem mem_image_of_reconstructionInC_apply_ne_zero
    (hblock : ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B)
    (hYB : ∀ y ∈ Y, y ∈ B.image (latticeProj (L ^ k * N))) (η b μ : ℝ)
    (z : CubicalCell (Fin 3 → ZMod (L ^ k * N)) (Fin 3) 1 → ℂ)
    (ψ : (Fin 3 → ZMod (L ^ k * N)) → ℂˣ) (α : s) {c : ChamberSite (L ^ k * N) × s}
    (h : reconstructionInC p γ w ρ (torusCoarse (L ^ k) N) Y η b μ z ψ (latticeProj N bt, α) c ≠
      0) : c.1.1 ∈ B.image (latticeProj (L ^ k * N)) := by
  obtain ⟨v, hv, hcv⟩ := exists_of_reconstructionInC_apply_ne_zero p γ w ρ _ Y η b μ z ψ h
  rcases hcv with hcv | hcv
  · rw [hcv]
    exact mem_image_of_torusCoarse_eq hblock hv
  · exact hYB _ hcv

/-- PREMISES, said first: the block of `b̃` lies in `B`.
**The second row of `sub_{Y,B}` over `pr b̃` is supported on the copy of `B`**
(`eq_of_reconstructionOutC_apply_ne_zero`). -/
theorem mem_image_of_reconstructionOutC_apply_ne_zero
    (hblock : ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B) (η b h : ℝ)
    (ψ : (Fin 3 → ZMod (L ^ k * N)) → ℂˣ) (α : s) {c : ChamberSite (L ^ k * N) × s}
    (hc : reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N) Y η b h ψ (latticeProj N bt, α) c ≠
      0) : c.1.1 ∈ B.image (latticeProj (L ^ k * N)) :=
  mem_image_of_torusCoarse_eq hblock
    (eq_of_reconstructionOutC_apply_ne_zero p γ w ρ _ Y η b h ψ hc)

/-- PREMISES, said first: as in `mem_image_of_reconstructionInC_apply_ne_zero`.
**The barred first row over `pr b̃` is supported on the copy of `B`**. -/
theorem mem_image_of_barRow_reconstructionInC_apply_ne_zero (C C' : Matrix s s ℂ)
    (hblock : ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B)
    (hYB : ∀ y ∈ Y, y ∈ B.image (latticeProj (L ^ k * N))) (η b μ : ℝ)
    (z : CubicalCell (Fin 3 → ZMod (L ^ k * N)) (Fin 3) 1 → ℂ)
    (ψ : (Fin 3 → ZMod (L ^ k * N)) → ℂˣ) (α : s) {c : ChamberSite (L ^ k * N) × s}
    (h : barRow C C' (reconstructionInC p γ w ρ (torusCoarse (L ^ k) N) Y η b μ z ψ)
      (latticeProj N bt, α) c ≠ 0) : c.1.1 ∈ B.image (latticeProj (L ^ k * N)) := by
  obtain ⟨α₁, α₂, h'⟩ := exists_of_barRow_apply_ne_zero C C' _ h
  exact mem_image_of_reconstructionInC_apply_ne_zero p γ w ρ Y hblock hYB η b μ z ψ α₁
    (c := (c.1, α₂)) h'

/-- PREMISES, said first: as in `mem_image_of_reconstructionOutC_apply_ne_zero`.
**The barred second row over `pr b̃` is supported on the copy of `B`**. -/
theorem mem_image_of_barRow_reconstructionOutC_apply_ne_zero (C C' : Matrix s s ℂ)
    (hblock : ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B) (η b h : ℝ)
    (ψ : (Fin 3 → ZMod (L ^ k * N)) → ℂˣ) (α : s) {c : ChamberSite (L ^ k * N) × s}
    (hc : barRow C C' (reconstructionOutC p γ w ρ (torusCoarse (L ^ k) N) Y η b h ψ)
      (latticeProj N bt, α) c ≠ 0) : c.1.1 ∈ B.image (latticeProj (L ^ k * N)) := by
  obtain ⟨α₁, α₂, h'⟩ := exists_of_barRow_apply_ne_zero C C' _ hc
  exact mem_image_of_reconstructionOutC_apply_ne_zero p γ w ρ Y hblock η b h ψ α₁
    (c := (c.1, α₂)) h'

end Support

/-- PREMISE, said first: the memberships of the reductions of the sites of the block of `b̃` in
`Y₁`, `Y₂` agree. **The unit labels over `Y₁`, `Y₂` correspond at `b̃`**:
`(pr b̃, β)` is over `Y₁` iff it is over `Y₂`. -/
theorem mem_unitLabelsOver_iff_of_block [Fintype s] {L k N₁ N₂ : ℕ} [NeZero L] [NeZero N₁]
    [NeZero N₂]
    {Y₁ : Set (Fin 3 → ZMod (L ^ k * N₁))} {Y₂ : Set (Fin 3 → ZMod (L ^ k * N₂))}
    [DecidablePred (· ∈ Y₁)] [DecidablePred (· ∈ Y₂)] {bt : Fin 3 → ℤ}
    (hY : ∀ z, latticeCoarse (L ^ k) z = bt →
      (latticeProj (L ^ k * N₁) z ∈ Y₁ ↔ latticeProj (L ^ k * N₂) z ∈ Y₂)) (β : s) :
    (latticeProj N₁ bt, β) ∈ unitLabelsOver (s := s) Y₁ ↔
      (latticeProj N₂ bt, β) ∈ unitLabelsOver (s := s) Y₂ := by
  have : NeZero (L ^ k) := ⟨pow_ne_zero _ (NeZero.ne L)⟩
  simp only [unitLabelsOver, mem_filter, mem_univ, true_and]
  constructor
  · intro h c hc
    obtain ⟨z, hz, rfl⟩ := exists_latticeCoarse_eq hc
    exact (hY z hz).1 (h _ (by rw [torusCoarse_latticeProj, hz]))
  · intro h c hc
    obtain ⟨z, hz, rfl⟩ := exists_latticeCoarse_eq hc
    exact (hY z hz).2 (h _ (by rw [torusCoarse_latticeProj, hz]))

/-- PREMISES, said first: the gauged connections `A_i - ∇Λ_i` agree on a region `R`; the
reductions are injective on `B_u` and on `B`; the tying conditions of the common lift (ruling 322:
every unit label over `Y₁` is the reduction of a unit site of `B_u` whose block lies in `B`; `Y₂`
lies in the copy of `B`; the blocks of the sites of `B` and of their type-`3` neighbours are in
`B_u`; the blocks of `B_u` and the points `x^{(3)} - e_μ` of `B` lie in `R`); the memberships in
`Y₁`, `Y₂` agree on the blocks of `B_u`; the gauge phases are the antiperiodic signs on `B` and at
the centres of the blocks of `B_u` (the seam potentials); `2 (s_c + 1) < L^k N₁`.
**`sub_{Y,B}` of two tori is intertwined by the signed generator map** (QED3.tex 31a47c5, proof of
thm:rgcov-step-comparison l.13195, l.13206–13210 at `k ≥ 1`): for every `x`,
`Φ (map (id × sub_{Y₁,B}) x) = map (id × sub_{Y₂,B}) (Φ x)` with `Φ = copyFirstAlgMap`, at the
reconstruction rows of the connections `A₁`, `A₂` (the form of the premise `hsub` of
`map_chamberFiniteActivity_copyLift`). -/
theorem copyFirstAlgMap_map_prodMap_reconstructionSubstitutionMap {L k N₁ N₂ sc : ℕ} [NeZero L]
    [NeZero N₁] [NeZero N₂] {s : Type*} [DecidableEq s] [Fintype s]
    [LinearOrder (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁))]
    [LinearOrder (FirstLeg (L ^ k * N₂) sc s (Fin 3 → ZMod N₂))]
    (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ) (C C' : Matrix s s ℂ) (hL : Odd L)
    (hN : N₁ ∣ N₂) (hsc : 2 * (sc + 1) < L ^ k * N₁) (Y₁ : Set (Fin 3 → ZMod (L ^ k * N₁)))
    (Y₂ : Set (Fin 3 → ZMod (L ^ k * N₂))) [DecidablePred (· ∈ Y₁)] [DecidablePred (· ∈ Y₂)]
    (b μ h q : ℝ) {A₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ}
    {A₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ}
    {Λ₁ : (Fin 3 → ZMod (L ^ k * N₁)) → ℝ} {Λ₂ : (Fin 3 → ZMod (L ^ k * N₂)) → ℝ}
    {R : Set (Fin 3 → ℤ)}
    (hC : ∀ z ∈ R, ∀ ν, (A₁ - fun l ↦ (gradient (Pi.single · 1) Λ₁ l : ℂ))
        ⟨ZMod.torusCast (L ^ k * N₁) z, ν⟩ =
      (A₂ - fun l ↦ (gradient (Pi.single · 1) Λ₂ l : ℂ)) ⟨ZMod.torusCast (L ^ k * N₂) z, ν⟩)
    {Bu B : Finset (Fin 3 → ℤ)} (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hU : ∀ a ∈ unitLabelsOver (s := s) Y₁, ∃ bt ∈ Bu, latticeProj N₁ bt = a.1)
    (hblock : ∀ bt ∈ Bu, ∀ β : s, (latticeProj N₁ bt, β) ∈ unitLabelsOver (s := s) Y₁ →
      ∀ z, latticeCoarse (L ^ k) z = bt → z ∈ B)
    (hYB : ∀ y ∈ Y₂, y ∈ B.image (latticeProj (L ^ k * N₂)))
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu)
    (hBBu₃ : ∀ z ∈ B, ∀ g : SignedPerm (Fin 3),
      latticeCoarse (L ^ k) (z + g • translationPart (wallReflection (Fin.last 3))) ∈ Bu)
    (hR : ∀ z, latticeCoarse (L ^ k) z ∈ Bu → z ∈ R)
    (hR₃ : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) ν,
      z + g • translationPart (wallReflection (Fin.last 3)) - Pi.single ν 1 ∈ R)
    (hYc : ∀ z, latticeCoarse (L ^ k) z ∈ Bu →
      (ZMod.torusCast (L ^ k * N₁) z ∈ Y₁ ↔ ZMod.torusCast (L ^ k * N₂) z ∈ Y₂))
    (hΛ₁ : ∀ z ∈ B, (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) z)) : ℂ) =
      latticeFermionSign (L ^ k * N₁) z)
    (hΛ₂ : ∀ z ∈ B, (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) z)) : ℂ) =
      latticeFermionSign (L ^ k * N₂) z)
    (hΛb₁ : ∀ bt ∈ Bu,
      (Circle.exp (q * Λ₁ (ZMod.torusCast (L ^ k * N₁) (blockCenter (L ^ k) bt))) : ℂ) =
        latticeFermionSign N₁ bt)
    (hΛb₂ : ∀ bt ∈ Bu,
      (Circle.exp (q * Λ₂ (ZMod.torusCast (L ^ k * N₂) (blockCenter (L ^ k) bt))) : ℂ) =
        latticeFermionSign N₂ bt)
    (x : ExteriorAlgebra ℂ ((((Fin 3 → ZMod N₁) × s) ×ₗ Fin 2 → ℂ) ×
      (FirstLeg (L ^ k * N₁) sc s (Fin 3 → ZMod N₁) ×ₗ Fin 2 → ℂ))) :
    copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s
        (map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
          (ZMod.torusCast (L ^ k * N₁)) γ w ρ C C' Y₁ b μ h q
            fun y ↦ A₁ (LatticeLink.equivCubicalCell.symm y))) x) =
      map (LinearMap.prodMap LinearMap.id (reconstructionSubstitutionMap (sc := sc)
          (ZMod.torusCast (L ^ k * N₂)) γ w ρ C C' Y₂ b μ h q
            fun y ↦ A₂ (LatticeLink.equivCubicalCell.symm y)))
        (copyFirstAlgMap (mul_dvd_mul_left (L ^ k) hN) hN Bu B sc s x) := by
  have hN' := mul_dvd_mul_left (L ^ k) hN
  have hxR : ∀ z ∈ B, ∀ z', blockIndex (L ^ k) z' = blockIndex (L ^ k) z → z' ∈ R :=
    fun z hz z' hz' ↦ hR z' (by
      rw [show latticeCoarse (L ^ k) z' = latticeCoarse (L ^ k) z from hz']
      exact hBBu z hz)
  have hx₃R : ∀ z ∈ B, ∀ (g : SignedPerm (Fin 3)) z', blockIndex (L ^ k) z' =
      blockIndex (L ^ k) (z + g • translationPart (wallReflection (Fin.last 3))) → z' ∈ R :=
    fun z hz g z' hz' ↦ hR z' (by
      rw [show latticeCoarse (L ^ k) z' = latticeCoarse (L ^ k)
        (z + g • translationPart (wallReflection (Fin.last 3))) from hz']
      exact hBBu₃ z hz g)
  have hP : ∀ j l, copyFirstLegMap hN' hN Bu B sc s (Pi.single (toLex (j, 0)) 1)
      (toLex (l, 0)) ≠ 0 → (j ∈ (unitLabelsOver (s := s) Y₁).map Function.Embedding.inl ↔
        l ∈ (unitLabelsOver (s := s) Y₂).map Function.Embedding.inl) := by
    intro j l hjl
    rw [copyFirstLegMap_apply] at hjl
    have h1 := left_ne_zero_of_mul hjl
    have h2 := right_ne_zero_of_mul hjl
    rw [Pi.single_apply] at h2
    have hr := (ite_ne_right_iff.1 h2).1
    rw [toLex_inj, Prod.mk.injEq] at hr
    rcases l with ⟨u, β⟩ | ξ
    · simp only [Sum.elim_inl, Sum.map_inl] at h1 hr
      obtain ⟨bt, hbt, hbte⟩ := mem_image.1 (mem_of_copySign_ne_zero h1)
      rw [← hr.1]
      subst hbte
      change Function.Embedding.inl _ ∈ _ ↔ Function.Embedding.inl _ ∈ _
      rw [Finset.mem_map', Finset.mem_map', torusReduce_latticeProj]
      exact mem_unitLabelsOver_iff_of_block (fun z hz ↦ hYc z (hz ▸ hbt)) β
    · simp only [Sum.map_inr] at hr
      rw [← hr.1]
      simp
  unfold reconstructionSubstitutionMap
  refine copyFirstAlgMap_map_prodMap_localSubstitutionMap hN' hN _ _ _ _ _ _ _ _ _ _ _ _ hP
    ?_ ?_ x
  · refine substitutionRows_mul_transpose_copyFirstLegMap_eq hN' hN _ _ _ _ _ _ _ hBu hU ?_ ?_
    · intro a ha bt hbt hba y β
      obtain ⟨a₁, α⟩ := a
      simp only at hba
      subst hba
      refine copySign_mul_apply_eq_of_copy hN' _ _ _ _ _ (fun z hz g β' ↦ ?_) (fun c hc ↦ ?_) y β
      · exact copySign_mul_reconstructionInC_eq γ w ρ Y₁ Y₂ _ b μ q hL hN hC hBu hB g hbt hz
          (hBBu z hz) (hBBu₃ z hz g) (hxR z hz) (hx₃R z hz g) (hR₃ z hz g)
          (hYc z (hBBu z hz)) (hYc _ (hBBu₃ z hz g)) (hΛ₁ z hz) (hΛ₂ z hz) (hΛb₁ bt hbt)
          (hΛb₂ bt hbt) α β'
      · exact mem_image_of_reconstructionInC_apply_ne_zero _ γ w ρ Y₂ (hblock bt hbt α ha) hYB
          _ b μ _ _ α hc
    · intro a ha bt hbt hba π β
      obtain ⟨a₁, α⟩ := a
      simp only at hba
      subst hba
      refine copySign_mul_ite_eq_of_copy hN' hsc _ _ _ _ _ (fun z hz g β' ↦ ?_)
        (fun c hc ↦ ?_) π β
      · exact copySign_mul_reconstructionOutC_eq γ w ρ Y₁ Y₂ _ b h q hL hN hC hBu hB g hbt hz
          (hBBu z hz) (hxR z hz) (hYc _ (hBBu₃ z hz g)) (hΛ₁ z hz) (hΛ₂ z hz) (hΛb₁ bt hbt)
          (hΛb₂ bt hbt) α β'
      · exact mem_image_of_reconstructionOutC_apply_ne_zero _ γ w ρ Y₂ (hblock bt hbt α ha)
          _ b h _ α hc
  · refine substitutionRows_mul_transpose_copyFirstLegMap_eq hN' hN _ _ _ _ _ _ _ hBu hU ?_ ?_
    · intro a ha bt hbt hba y β
      obtain ⟨a₁, α⟩ := a
      simp only at hba
      subst hba
      refine copySign_mul_apply_eq_of_copy hN' _ _ _ _ _ (fun z hz g β' ↦ ?_) (fun c hc ↦ ?_) y β
      · exact copySign_mul_barRow_reconstructionInC_eq γ w ρ Y₁ Y₂ _ b μ q C C' hL hN hC hBu hB
          g hbt hz (hBBu z hz) (hBBu₃ z hz g) (hxR z hz) (hx₃R z hz g) (hR₃ z hz g)
          (hYc z (hBBu z hz)) (hYc _ (hBBu₃ z hz g)) (hΛ₁ z hz) (hΛ₂ z hz) (hΛb₁ bt hbt)
          (hΛb₂ bt hbt) α β'
      · exact mem_image_of_barRow_reconstructionInC_apply_ne_zero _ γ w ρ Y₂ C C'
          (hblock bt hbt α ha) hYB _ b μ _ _ α hc
    · intro a ha bt hbt hba π β
      obtain ⟨a₁, α⟩ := a
      simp only at hba
      subst hba
      refine copySign_mul_ite_eq_of_copy hN' hsc _ _ _ _ _ (fun z hz g β' ↦ ?_)
        (fun c hc ↦ ?_) π β
      · exact copySign_mul_barRow_reconstructionOutC_eq γ w ρ Y₁ Y₂ _ b h q C C' hL hN hC hBu
          hB g hbt hz (hBBu z hz) (hxR z hz) (hYc _ (hBBu₃ z hz g)) (hΛ₁ z hz) (hΛ₂ z hz)
          (hΛb₁ bt hbt) (hΛb₂ bt hbt) α β'
      · exact mem_image_of_barRow_reconstructionOutC_apply_ne_zero _ γ w ρ Y₂ C C'
          (hblock bt hbt α ha) _ b h _ α hc

end AbelianGauge.Extraction
