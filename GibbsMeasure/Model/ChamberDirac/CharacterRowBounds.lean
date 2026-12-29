/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.ZeroRowBounds
public import GibbsMeasure.Model.ChamberDirac.BlockedGauge
public import GibbsMeasure.Model.AbelianGauge.QuasiPeriodic
public import GibbsMeasure.Mathlib.Analysis.Matrix.Covering
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverBlockIntertwining

/-!
# The zero-field blocked operators at every unitary character

QED3.tex 31a47c5 runs FBM1's chamber analysis on the torus "with any unitary character"
(l.6427–6430), and the constants of `prop:zero-blocked-inverse` are "uniform in `k, R`, the
character, `μ`, and `y`": "the argument uses only periodic moduli and so applies to every unitary
character" (l.6956, l.7058). On the torus `X = (ℤ/R)^(n+1)` the character `χ_μ = e^{i α_μ}` is the
flat seam link field `e^{i α_μ}` on the links crossing a hyperplane (`CubicalCochain.seam`), and
FBM1's `F_y(0)` at `χ` is the blocked operator at that link field with the means at phase one, the
seam placed on the boundaries of the blocks.

This file proves the periodic-moduli argument for eq:zero-row-bounds (both bounds at every depth
`k ≥ 1`, and level zero) in the carrier's `ℓ¹`-weighted row norms. On the `q`-fold cover
`Y = (ℤ/qR)^(n+1)` (reduction `ZMod.castHom`), the operator of the pulled-back data is the image
of weight one of the operator on `X`
(`Matrix.IsWeightedImage`; `isWeightedImage_blockedChamberDirac_of_map_add`, with the carrier's
`isWeightedImage_blockMean`), so `F_X` is invertible when `F_Y` is and `F_X⁻¹` is the image of
`F_Y⁻¹` (`Matrix.IsWeightedImage.isUnit`, `.inv`), with row norms at most those on `Y`
(`Matrix.IsWeightedImage.weightedRowNorm_le`). For `χ^q = 1` the pulled-back seam is a pure gauge,
constant on the blocks (`exp_seam_add_castHom_eq_gaugeLinkField`,
`exp_sum_val_div_eq_of_isTorusBlocks`), so `F_Y` is the zero-field operator conjugated by a
diagonal unitary (`blockedChamberDirac_mul_gaugeLinkField`), and the zero-field theorem applies on
`Y` with its torus-independent constants. The characters of finite order are dense
(`dense_setOf_exists_exp_mul_eq_one`), the operator is continuous in `α`, and the bounds pass to
every character (`Matrix.isUnit_of_dense`, `Matrix.weightedRowNorm_le_of_dense`).

## Main results

* `isWeightedImage_hoppingMatrix`, `isWeightedImage_chamberDirac_of_map_add`,
  `isWeightedImage_blockedChamberDirac_of_map_add`: the chamber Dirac matrix and the blocked
  operator of a covering torus are images of weight one, for site maps `π` with
  `π (y + p_Y v) = π y + p_X v` and link fields pulled back by `π`.
* `torusDist_castHom_le`, `bijOn_castHom_isTorusBlocks`: the reduction does not increase the
  `ℓ¹` torus distance and maps translated aligned blocks bijectively onto blocks.
* `exp_seam_castHom_eq_gaugeLinkField`, `exp_seam_add_castHom_eq_gaugeLinkField`: the seam pulled
  back to a `q`-fold cover is a pure gauge when `χ^q = 1`.
* `continuous_exp_seam`, `dense_setOf_exists_exp_mul_eq_one`: continuity in the character, and
  density of the characters of finite order.
* `exists_weightedRowNorm_blockedChamberDirac_seam_inv_le_of_pow`: the first bound at the
  characters of finite order; `exists_weightedRowNorm_blockedChamberDirac_seam_inv_le`: at every
  unitary character, with the constants of the zero-field theorem (FBM1 eq:zero-row-bounds, first
  bound, `k ≥ 1`, in the carrier's `ℓ¹`-weighted row norm).
* `exp_mul_val_intCast_div`, `exp_sum_congr`: the seam phase of a lifted pair.
* `exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le_of_pow`,
  `exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le`: the Hölder bound
  `N(δ_{α,B_χ} F_y(B_χ)⁻¹) ≤ C ℓ₁` (three dimensions) with the seam transport of each pair, at
  the characters of finite order and at every unitary character, with the constants of the
  zero-field Hölder theorem.

* `exists_weightedRowNorm_levelZeroDirac_seam_inv_le_of_pow`,
  `exists_weightedRowNorm_levelZeroDirac_seam_inv_le`: level zero, `N(F_y(B_χ)⁻¹) ≤ G₀ (1+|y|)⁻¹`,
  at the characters of finite order and at every unitary character, with the constants of the
  zero-field level-zero theorem.

* `exists_zeroRowBounds_pos_level`, `exists_zeroRowBounds_levelZero`: eq:zero-row-bounds in the
  component norm at every unitary character and every translate of the blocks (the operators of
  `IsZeroRowConstant`), with the constants of the zero-field theorems;
  `exists_isZeroRowConstant`: FBM1's zero-row constants in the printed `N_γ`, uniform in the
  character (`weightedRowNorm_blockNorm_piEuclidean_le_two_mul`).

The operators of the finals of FBM1 Propositions 6.1–6.2 at the seam connection are those of
`IsZeroRowConstant`: cornered, `ChamberDirac/CharacterDeterminant` (the nested phases and the
coarse transports of the seam vanish, `nestedPhaseMap_seam_eq_zero`,
`coarseTransportMap_seam_eq_zero`).

Home (later): `isWeightedImage_hoppingMatrix` next to `hoppingMatrix`
(`Mathlib/LinearAlgebra/Matrix/Hopping`); `prodMap_chamberNeighbor`, `bondPhase_eq_of_map_add`
generalize `chamberNeighbor_map`, `bondPhase_map` of `AbelianGauge/ChamberTransport` (`π = p`,
cover `ℤ^(n+1)`); `bijOn_castHom_isTorusBlocks` generalizes `OddCover.bijOn_siteProj_blockIndex`
(translated blocks, any divisor); `val_castHom`, `torusDist_castHom_le` next to
`ZMod.torusSupDist_castHom_le` (`Mathlib/Data/ZMod/TorusSupDist`); `blockMean_mul_of_forall_eq`
next to `blockMean_mul_comp` (`ChamberDirac/BlockMean`).

## References

* QED3.tex 31a47c5, l.6427–6430, `prop:zero-blocked-inverse` l.6942–6956 and its proof
  l.6958–7058.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix LatticeGauge CubicalCochain CubicalCell EuclideanSpace
open scoped Kronecker NNReal

namespace AffineSignedPerm

/-! ### Descent of the blocked operator along a covering map -/

section Descent

/-- **A hopping matrix is the image of weight one of a hopping matrix** along a map of the sites
that commutes with the hops and carries the hopping blocks. -/
theorem isWeightedImage_hoppingMatrix {S S' s R : Type*} [Fintype S] [Fintype s]
    [DecidableEq S] [DecidableEq S'] [DecidableEq s] [CommRing R] {f : S → S'} {N : S → S}
    {N' : S' → S'} {B : S → Matrix s s R} {B' : S' → Matrix s s R}
    (hN : ∀ x, f (N x) = N' (f x)) (hB : ∀ x, B x = B' (f x)) :
    IsWeightedImage (Prod.map f id) 1 (hoppingMatrix N B) (hoppingMatrix N' B') := by
  intro a b
  simp only [Pi.one_apply, mul_one, one_mul, hoppingMatrix_apply]
  rw [Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_eq_single (N a.1) (fun c _ hc ↦ by simp [Ne.symm hc]) (by simp)]
  simp only [ite_true, Prod.map, id, hN, ← hB a.1]
  by_cases h : N' (f a.1) = b.1
  · rw [ite_eq_left h, Finset.sum_eq_single b.2 (fun σ _ hσ ↦ by simp [Prod.ext_iff, hσ])
      (by simp)]
    simp [h]
  · rw [ite_eq_right h]
    exact Finset.sum_eq_zero fun σ _ ↦ by simp [Prod.ext_iff, h]

variable {n : ℕ} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] [DecidableEq X] [DecidableEq Y]
  {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [DecidableEq X] [DecidableEq Y] in
theorem prodMap_chamberNeighbor {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X}
    {π : Y → X} (hπ : ∀ y v, π (y + p v) = π y + p' v) (x : Y × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    Prod.map π id (chamberNeighbor p x i) = chamberNeighbor p' (Prod.map π id x) i := by
  simp only [chamberNeighbor, chamberAct, Prod.map, id, hπ]

omit [DecidableEq X] [DecidableEq Y] in
theorem bondPhase_eq_of_map_add {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X}
    {π : Y → X} (hπ : ∀ y v, π (y + p v) = π y + p' v)
    {u : CubicalCell Y (Fin (n + 1)) 1 → Circle} {u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ y μ, u (linkEquiv (y, μ)) = u' (linkEquiv (π y, μ)))
    (x : Y × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondPhase p u x i = bondPhase p' u' (Prod.map π id x) i := by
  have hsub : ∀ y v, π (y - p v) = π y - p' v := fun y v ↦ by
    rw [eq_sub_iff_add_eq, ← hπ, sub_add_cancel]
  simp only [bondPhase, Prod.map, id, hu, hsub]

/-- **The chamber Dirac matrix of a covering torus is the image of weight one of the chamber Dirac
matrix of the base**: for a site map with `π (y + p v) = π y + p' v` and the link field pulled back
by `π`, `𝒟_Y (v ∘ π) = (𝒟_X v) ∘ π`. -/
theorem isWeightedImage_chamberDirac_of_map_add [Finite X] [Fintype Y] [Fintype s]
    {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X} {π : Y → X}
    (hπ : ∀ y v, π (y + p v) = π y + p' v) (M : ℝ)
    {u : CubicalCell Y (Fin (n + 1)) 1 → Circle} {u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ y μ, u (linkEquiv (y, μ)) = u' (linkEquiv (π y, μ))) :
    IsWeightedImage (Prod.map (Prod.map π id) id) 1 (chamberDirac p γ w ρ M u)
      (chamberDirac p' γ w ρ M u') := by
  have := Fintype.ofFinite X
  rw [chamberDirac, chamberDirac]
  refine (IsWeightedImage.one.smul _).sub (IsWeightedImage.sum _ fun i _ ↦ ?_)
  refine isWeightedImage_hoppingMatrix (f := Prod.map π id) (N := (chamberNeighbor p · i))
    (N' := (chamberNeighbor p' · i)) (fun x ↦ prodMap_chamberNeighbor hπ x i) fun x ↦ ?_
  rw [bondPhase_eq_of_map_add hπ hu]
  rfl

/-- **The blocked chamber operator of a covering torus is the image of weight one of the blocked
operator of the base**, when the chamber Dirac matrix is (`isWeightedImage_chamberDirac_of_map_add`)
and the two means are (`isWeightedImage_blockMean`): the penalty pieces are
(`Matrix.IsWeightedImage.penaltyPiece`, `isWeightedImage_one_kronecker`). -/
theorem isWeightedImage_blockedChamberDirac_of_map_add [Fintype X] [Fintype Y] [Fintype s]
    {p : (Fin (n + 1) → ℤ) →+ Y} {p' : (Fin (n + 1) → ℤ) →+ X} {π : Y → X}
    (hπ : ∀ y v, π (y + p v) = π y + p' v) (M : ℝ)
    {u : CubicalCell Y (Fin (n + 1)) 1 → Circle} {u' : CubicalCell X (Fin (n + 1)) 1 → Circle}
    (hu : ∀ y μ, u (linkEquiv (y, μ)) = u' (linkEquiv (π y, μ))) (Γ : Matrix s s ℂ)
    {P₁ P_L : Matrix ((Y × SignedPerm (Fin (n + 1))) × s) ((Y × SignedPerm (Fin (n + 1))) × s) ℂ}
    {P₁' P_L' : Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ}
    (h₁ : IsWeightedImage (Prod.map (Prod.map π id) id) 1 P₁ P₁')
    (hL : IsWeightedImage (Prod.map (Prod.map π id) id) 1 P_L P_L') (c : Bool × Bool → ℂ) :
    IsWeightedImage (Prod.map (Prod.map π id) id) 1
      (blockedChamberDirac γ w ρ p M u (1 ⊗ₖ Γ) P₁ P_L c)
      (blockedChamberDirac γ w ρ p' M u' (1 ⊗ₖ Γ) P₁' P_L' c) := by
  rw [blockedChamberDirac, blockedChamberDirac]
  exact (isWeightedImage_chamberDirac_of_map_add γ w ρ hπ M hu).add (IsWeightedImage.sum _
    fun a _ ↦ (IsWeightedImage.penaltyPiece
      (isWeightedImage_one_kronecker (Prod.map π id) 1 Γ) h₁ hL a).smul _)

end Descent

/-! ### The covering torus -/

section Cover

variable {n M M' : ℕ} [NeZero M] [NeZero M'] (h : M ∣ M')

omit [NeZero M] in
theorem val_castHom (a : ZMod M') : (ZMod.castHom h (ZMod M) a).val = a.val % M := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]

omit [NeZero M'] in
/-- **Reduction does not increase the `ℓ¹` torus distance.** -/
theorem torusDist_castHom_le {ι : Type*} [Fintype ι] (x y : ι → ZMod M') :
    torusDist (fun μ ↦ ZMod.castHom h (ZMod M) (x μ)) (fun μ ↦ ZMod.castHom h (ZMod M) (y μ)) ≤
      torusDist x y := by
  refine Finset.sum_le_sum fun ν _ ↦ ?_
  rw [← map_sub]
  exact_mod_cast ZMod.natAbs_valMinAbs_castHom_le h (x ν - y ν)

/-- **Reduction maps the aligned blocks of a covering torus bijectively onto the aligned blocks**:
for blocks of side `b ∣ M` of `(ℤ/M')^(n+1)` and of `(ℤ/M)^(n+1)`, both translated by `τ`, the
reduction mod `M` maps the block of `y` bijectively onto the block of its reduction. -/
theorem bijOn_castHom_isTorusBlocks {b : ℕ} (hb : 0 < b) {B B' : Type*} [DecidableEq B]
    [DecidableEq B'] {G : (Fin (n + 1) → ZMod M') → B'} {G' : (Fin (n + 1) → ZMod M) → B}
    (hG : IsTorusBlocks b G) (hG' : IsTorusBlocks b G') (τ y : Fin (n + 1) → ZMod M') :
    Set.BijOn (fun (z : Fin (n + 1) → ZMod M') (μ : Fin (n + 1)) ↦ ZMod.castHom h (ZMod M) (z μ))
      (↑(univ.filter fun y' ↦ G (y' + τ) = G (y + τ)) : Set (Fin (n + 1) → ZMod M'))
      (↑(univ.filter fun x ↦ G' (x + fun μ ↦ ZMod.castHom h (ZMod M) (τ μ)) =
        G' ((fun μ ↦ ZMod.castHom h (ZMod M) (y μ)) + fun μ ↦ ZMod.castHom h (ZMod M) (τ μ))) :
        Set (Fin (n + 1) → ZMod M)) := by
  set πc : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod M :=
    fun z μ ↦ ZMod.castHom h (ZMod M) (z μ) with hπc
  have hadd : ∀ y y', πc y + πc y' = πc (y + y') := fun y y' ↦ funext fun μ ↦ by
    simp only [hπc, Pi.add_apply, map_add]
  obtain ⟨⟨c, hc⟩, hG'b⟩ := hG'
  have hmod : ∀ v : ℕ, v % M / b = v / b % c := fun v ↦ by
    rw [hc, Nat.mod_mul_right_div_self]
  have hmap : Set.MapsTo πc ↑(univ.filter fun y' ↦ G (y' + τ) = G (y + τ))
      ↑(univ.filter fun x ↦ G' (x + πc τ) = G' (πc y + πc τ)) := fun y' hy' ↦ by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy' ⊢
    rw [hG'b, hadd, hadd]
    intro ν
    have := (hG.2 _ _).1 hy' ν
    simp only [hπc, val_castHom, hmod, this]
  have hinj : Set.InjOn πc ↑(univ.filter fun y' ↦ G (y' + τ) = G (y + τ)) :=
    fun y₁ hy₁ y₂ hy₂ he ↦ by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hy₁ hy₂
    have h12 := (hG.2 _ _).1 (hy₁.trans hy₂.symm)
    refine add_right_cancel (b := τ) (funext fun ν ↦ ZMod.val_injective _ ?_)
    have hv : ((y₁ + τ) ν).val % M = ((y₂ + τ) ν).val % M := by
      have h1 := congrFun he ν
      simp only [hπc] at h1
      have h2 : ZMod.castHom h (ZMod M) ((y₁ + τ) ν) = ZMod.castHom h (ZMod M) ((y₂ + τ) ν) := by
        simp only [Pi.add_apply, map_add, h1]
      rw [← val_castHom h, ← val_castHom h, h2]
    have hb' : b ∣ M := ⟨c, hc⟩
    calc ((y₁ + τ) ν).val = b * (((y₁ + τ) ν).val / b) + ((y₁ + τ) ν).val % b :=
          (Nat.div_add_mod _ _).symm
      _ = b * (((y₂ + τ) ν).val / b) + ((y₂ + τ) ν).val % b := by
          rw [h12 ν, ← Nat.mod_mod_of_dvd _ hb', hv, Nat.mod_mod_of_dvd _ hb']
      _ = ((y₂ + τ) ν).val := Nat.div_add_mod _ _
  have hY : #(univ.filter fun y' ↦ G (y' + τ) = G (y + τ)) = b ^ (n + 1) := by
    rw [← hG.card_filter hb (fun μ ↦ ZMod.torusCast_single M' μ) (y + τ)]
    exact Finset.card_equiv (Equiv.addRight τ) fun z' ↦ by simp
  have hX : #(univ.filter fun x ↦ G' (x + πc τ) = G' (πc y + πc τ)) = b ^ (n + 1) := by
    rw [← IsTorusBlocks.card_filter (β := G') hb (fun μ ↦ ZMod.torusCast_single M μ)
      ⟨⟨c, hc⟩, hG'b⟩ (πc y + πc τ)]
    exact Finset.card_equiv (Equiv.addRight (πc τ)) fun z' ↦ by simp
  refine ⟨hmap, hinj, surjOn_of_injOn_of_card_le πc hmap hinj ?_⟩
  exact (hX.trans hY.symm).le

/-- **The seam pulled back to a `q`-fold cover is a pure gauge** when `χ^q = 1`: the link field
`e^{i α_μ}` on the links `x_μ = -1 → 0` of `(ℤ/M)^(n+1)`, read on `(ℤ/qM)^(n+1)` through the
reduction, is `dg` for `g(y) = exp (i ∑_ν α_ν ⌊y_ν / M⌋)`: `⌊·/M⌋` jumps by one across the
pulled-back seams, and by `1 - q` across the seam of the cover, where `χ^q = 1`. -/
theorem exp_seam_castHom_eq_gaugeLinkField {q : ℕ} (hM' : M' = M * q)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hq : ∀ ν, Circle.exp (q * α (Set.powersetCard.ofSingleton ν)) = 1)
    (y : Fin (n + 1) → ZMod M') (μ : Fin (n + 1)) :
    Circle.exp (seam (n := fun _ ↦ M) α
        (linkEquiv (fun ν ↦ ZMod.castHom h (ZMod M) (y ν), μ))) =
      gaugeLinkField (ZMod.torusCast M') (fun z ↦ Circle.exp
        (∑ ν, α (Set.powersetCard.ofSingleton ν) * (((z ν).val / M : ℕ) : ℝ)))
        (linkEquiv (y, μ)) := by
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · exact absurd (hM'.trans (by rw [h0, mul_zero])) (NeZero.ne M')
    · exact h0
  have hM0 : 0 < M := NeZero.pos M
  rw [gaugeLinkField_linkEquiv, ← Circle.exp_neg, ← Circle.exp_add, CubicalCochain.seam_linkEquiv]
  have hsum : -(∑ ν, α (Set.powersetCard.ofSingleton ν) * (((y ν).val / M : ℕ) : ℝ)) +
      ∑ ν, α (Set.powersetCard.ofSingleton ν) *
        ((((y + ZMod.torusCast M' (Pi.single μ 1)) ν).val / M : ℕ) : ℝ) =
      α (Set.powersetCard.ofSingleton μ) *
        (((((y μ + 1).val / M : ℕ) : ℝ)) - (((y μ).val / M : ℕ) : ℝ)) := by
    rw [neg_add_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single μ]
    · simp only [Pi.add_apply, ZMod.torusCast_apply, Pi.single_eq_same, Int.cast_one]
      ring
    · intro ν _ hν
      simp only [Pi.add_apply, ZMod.torusCast_apply, Pi.single_eq_of_ne hν, Int.cast_zero,
        add_zero, sub_self]
    · simp
  rw [hsum]
  by_cases hy : y μ = -1
  · have hc : ZMod.castHom h (ZMod M) (y μ) = -1 := by rw [hy, map_neg, map_one]
    rw [ite_eq_left hc, hy, neg_add_cancel, ZMod.val_zero, Nat.zero_div, ZMod.val_neg_one_eq,
      show (M' - 1) / M = q - 1 from ?_]
    · rw [Nat.cast_zero, zero_sub, Nat.cast_sub (by omega), Nat.cast_one,
        show α (Set.powersetCard.ofSingleton μ) * -((q : ℝ) - 1) =
          α (Set.powersetCard.ofSingleton μ) - q * α (Set.powersetCard.ofSingleton μ) by ring,
        Circle.exp_sub, hq, div_one]
    · refine Nat.div_eq_of_lt_le ?_ ?_ <;> rw [hM'] <;>
        [skip; skip] <;> nlinarith [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hq0.ne'),
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hM0 hq0).ne')]
  · have hv : (y μ + 1).val = (y μ).val + 1 := by
      have := ZMod.val_add_one_add_ite (y μ)
      rw [ite_eq_right hy, add_zero] at this
      exact_mod_cast this
    have hiff : ZMod.castHom h (ZMod M) (y μ) = -1 ↔ M ∣ (y μ).val + 1 := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ← ZMod.natCast_eq_zero_iff, Nat.cast_add,
        Nat.cast_one, add_eq_zero_iff_eq_neg]
    rw [hv]
    by_cases hd : M ∣ (y μ).val + 1
    · rw [ite_eq_left (hiff.2 hd), Nat.succ_div_of_dvd hd, Nat.cast_add, Nat.cast_one,
        add_sub_cancel_left, mul_one]
    · rw [ite_eq_right (mt hiff.1 hd), Nat.succ_div_of_not_dvd hd, sub_self, mul_zero]

omit [NeZero M] [NeZero M'] in
/-- **The seam gauge is constant on the blocks of side `b ∣ M`** (translated by `τ`). -/
theorem exp_sum_val_div_eq_of_isTorusBlocks {b : ℕ} (hbM : b ∣ M) {B' : Type*}
    {G : (Fin (n + 1) → ZMod M') → B'} (hG : IsTorusBlocks b G)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (τ : Fin (n + 1) → ZMod M')
    {y y' : Fin (n + 1) → ZMod M'} (hyy : G (y + τ) = G (y' + τ)) :
    Circle.exp (∑ ν, α (Set.powersetCard.ofSingleton ν) * ((((y + τ) ν).val / M : ℕ) : ℝ)) =
      Circle.exp (∑ ν, α (Set.powersetCard.ofSingleton ν) * ((((y' + τ) ν).val / M : ℕ) : ℝ)) := by
  obtain ⟨c, hc⟩ := hbM
  have h1 := (hG.2 _ _).1 hyy
  refine congrArg Circle.exp (Finset.sum_congr rfl fun ν _ ↦ ?_)
  rw [hc, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h1 ν]

/-- **The pulled-back translated seam is a pure gauge** on the `q`-fold cover when `χ^q = 1`
(`exp_seam_castHom_eq_gaugeLinkField` at `y + τ`). -/
theorem exp_seam_add_castHom_eq_gaugeLinkField {q : ℕ} (hM' : M' = M * q)
    (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ)
    (hq : ∀ ν, Circle.exp (q * α (Set.powersetCard.ofSingleton ν)) = 1)
    (τ : Fin (n + 1) → ZMod M') :
    (fun e : CubicalCell (Fin (n + 1) → ZMod M') (Fin (n + 1)) 1 ↦ Circle.exp
        (seam (n := fun _ ↦ M) α ⟨(fun μ ↦ ZMod.castHom h (ZMod M) (e.site μ)) +
          fun μ ↦ ZMod.castHom h (ZMod M) (τ μ), e.dirs⟩)) =
      gaugeLinkField (ZMod.torusCast M') (fun y ↦ Circle.exp
        (∑ ν, α (Set.powersetCard.ofSingleton ν) * ((((y + τ) ν).val / M : ℕ) : ℝ))) := by
  funext e
  obtain ⟨⟨y, μ⟩, rfl⟩ := linkEquiv.surjective e
  have hy : (⟨(fun ν ↦ ZMod.castHom h (ZMod M) ((linkEquiv (y, μ) :
      CubicalCell (Fin (n + 1) → ZMod M') (Fin (n + 1)) 1).site ν)) +
        fun ν ↦ ZMod.castHom h (ZMod M) (τ ν), (linkEquiv (y, μ) :
      CubicalCell (Fin (n + 1) → ZMod M') (Fin (n + 1)) 1).dirs⟩ :
        CubicalCell (Fin (n + 1) → ZMod M) (Fin (n + 1)) 1) =
      linkEquiv (fun ν ↦ ZMod.castHom h (ZMod M) ((y + τ) ν), μ) := by
    simp only [linkEquiv_apply, Pi.add_apply, map_add]
    rfl
  rw [hy, exp_seam_castHom_eq_gaugeLinkField h hM' α hq, gaugeLinkField_linkEquiv,
    gaugeLinkField_linkEquiv, add_right_comm]

omit [NeZero M] in
/-- **The seam phase of a residue mod `qM` is the phase of the integer** when `e^{i q a} = 1`:
`⌊(z mod qM) / M⌋ ≡ ⌊z / M⌋ (mod q)`. -/
theorem exp_mul_val_intCast_div {q : ℕ} [NeZero M] [NeZero q] (hM' : M' = M * q) (a : ℝ)
    (ha : Circle.exp (q * a) = 1) (z : ℤ) :
    Circle.exp (a * ((((z : ZMod M').val / M : ℕ) : ℤ) : ℝ)) =
      Circle.exp (a * ((z / (M : ℤ) : ℤ) : ℝ)) := by
  have hM : (0 : ℤ) < M := by exact_mod_cast NeZero.pos M
  have hq : (0 : ℤ) < q := by exact_mod_cast NeZero.pos q
  have hMq : (0 : ℤ) < ((M * q : ℕ) : ℤ) := by push_cast; positivity
  set k := z / (M : ℤ) with hk
  set r := z % (M : ℤ) with hr
  have hr0 : 0 ≤ r := Int.emod_nonneg _ hM.ne'
  have hrM : r < M := Int.emod_lt_of_pos _ hM
  have hkq0 : 0 ≤ k % q := Int.emod_nonneg _ hq.ne'
  have hkq : k % q < q := Int.emod_lt_of_pos _ hq
  have hmod : z % ((M * q : ℕ) : ℤ) = M * (k % q) + r := by
    refine ((Int.ediv_emod_unique (q := k / q) hMq).2 ⟨?_, by positivity, ?_⟩).2
    · have h1 := Int.emod_add_mul_ediv z (M : ℤ)
      have h2 := Int.emod_add_mul_ediv k (q : ℤ)
      push_cast
      rw [← hr, ← hk] at h1
      calc (M : ℤ) * (k % q) + r + M * q * (k / q) = M * (k % q + q * (k / q)) + r := by ring
        _ = z := by rw [h2]; linarith
    · push_cast
      nlinarith
  have hval : ((((z : ZMod M').val / M : ℕ) : ℤ)) = k % q := by
    rw [Int.natCast_ediv, ZMod.val_intCast, hM', hmod, add_comm,
      Int.add_mul_ediv_left _ _ hM.ne', Int.ediv_eq_zero_of_lt hr0 hrM, zero_add]
  rw [hval]
  have hk' : (k : ℝ) = ((k % q : ℤ) : ℝ) + ((k / q : ℤ) : ℝ) * q := by
    have := Int.emod_add_mul_ediv k (q : ℤ)
    exact_mod_cast (by linarith : k = k % q + k / q * q)
  rw [hk', mul_add, Circle.exp_add, show a * (((k / q : ℤ) : ℝ) * q) = (k / q : ℤ) • (q * a) by
    rw [zsmul_eq_mul]; ring, Circle.exp_zsmul, ha, _root_.one_zpow, mul_one]

omit [NeZero M] [NeZero M'] in
/-- Termwise equal phases give equal phases of the sum. -/
theorem exp_sum_congr {ι : Type*} (S : Finset ι) {f f' : ι → ℝ}
    (hf : ∀ i ∈ S, Circle.exp (f i) = Circle.exp (f' i)) :
    Circle.exp (∑ i ∈ S, f i) = Circle.exp (∑ i ∈ S, f' i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Circle.exp_add, Circle.exp_add,
      hf a (Finset.mem_insert_self _ _), ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

end Cover

/-! ### Continuity in the link field -/

section Continuity

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] (p : (Fin (n + 1) → ℤ) →+ X)
  {s : Type*} [DecidableEq s] (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
  {T : Type*} [TopologicalSpace T]

/-- **The seam link field is continuous in the coefficients.** -/
theorem continuous_exp_seam {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ι → ℕ}
    (σ : CubicalCell (∀ i, ZMod (m i)) ι 1) :
    Continuous fun α : Set.powersetCard ι 1 → ℝ ↦ Circle.exp (seam (n := m) α σ) := by
  refine Circle.exp.continuous.comp ?_
  simp only [seam_apply]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

/-- **The characters of finite order are dense**: the coefficients `α` with
`e^{i q α_j} = 1` for some `q > 0` are dense (`α_j ≈ 2π ⌊q α_j / 2π⌋ / q`). -/
theorem dense_setOf_exists_exp_mul_eq_one {J : Type*} [Finite J] :
    Dense {α : J → ℝ | ∃ q : ℕ, 0 < q ∧ ∀ j, Circle.exp (q * α j) = 1} := by
  have := Fintype.ofFinite J
  refine Metric.dense_iff.2 fun α r hr ↦ ?_
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * Real.pi / r)
  have hq0 : (0 : ℝ) < q := lt_trans (by positivity) hq
  have hπ : (0 : ℝ) < 2 * Real.pi := by positivity
  have hr' : 2 * Real.pi / q < r := by
    rw [div_lt_iff₀ hq0]
    rw [div_lt_iff₀ hr] at hq
    linarith
  refine ⟨fun j ↦ 2 * Real.pi * ⌊q * α j / (2 * Real.pi)⌋ / q, ?_,
    ⟨q, by exact_mod_cast hq0, fun j ↦ ?_⟩⟩
  · rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    set x := (q : ℝ) * α j / (2 * Real.pi) with hx
    have h1 := Int.floor_le x
    have h2 := Int.lt_floor_add_one x
    have key : 2 * Real.pi * ⌊x⌋ / q - α j = -(2 * Real.pi * (x - ⌊x⌋) / q) := by
      rw [hx]
      field_simp
      ring
    rw [Real.dist_eq, key, abs_neg, abs_of_nonneg (by have := sub_nonneg.2 h1; positivity)]
    refine lt_of_lt_of_le ?_ hr'.le
    rw [div_lt_div_iff_of_pos_right hq0]
    nlinarith
  · rw [show (q : ℝ) * (2 * Real.pi * ⌊q * α j / (2 * Real.pi)⌋ / q) =
      2 * Real.pi * ⌊q * α j / (2 * Real.pi)⌋ by field_simp]
    exact Circle.exp_two_pi_mul_int _

end Continuity

/-! ### The zero-field blocked operator at a character of finite order -/

section Character

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

omit [Fintype s] in
/-- **Phases constant on the blocks cancel from the block mean.** -/
theorem blockMean_mul_of_forall_eq {V B : Type*} [Fintype V] [DecidableEq B] (β : V → B)
    (φ ψ : V → Circle) (hψ : ∀ v v', β v = β v' → ψ v = ψ v') :
    blockMean (s := s) β (fun v ↦ φ v * ψ v) = blockMean β φ := by
  have h : ∀ v, ψ v = Function.extend β ψ 1 (β v) := fun v ↦
    (Function.FactorsThrough.extend_apply (fun a b hab ↦ hψ a b hab) 1 v).symm
  calc blockMean (s := s) β (fun v ↦ φ v * ψ v) =
      blockMean β (fun v ↦ φ v * Function.extend β ψ 1 (β v)) :=
        congrArg (blockMean β) (funext fun v ↦ congrArg (φ v * ·) (h v))
    _ = blockMean β φ := blockMean_mul_comp β φ _

omit [DecidableEq s] [Fintype s] in
theorem bijOn_prodMap_filter {A A' C B B' : Type*} [Fintype A] [Fintype A'] [DecidableEq B]
    [DecidableEq B'] {f : A → A'} {β : A → B} {β' : A' → B'}
    (h : ∀ a, Set.BijOn f ↑(univ.filter fun a' ↦ β a' = β a)
      ↑(univ.filter fun x ↦ β' x = β' (f a))) (v : A × C) :
    Set.BijOn (Prod.map f id) {v' : A × C | β v'.1 = β v.1}
      {x : A' × C | β' x.1 = β' (Prod.map f id v).1} := by
  have e1 : {v' : A × C | β v'.1 = β v.1} =
      (↑(univ.filter fun a' ↦ β a' = β v.1) : Set A) ×ˢ Set.univ := by
    ext x
    simp
  have e2 : {x : A' × C | β' x.1 = β' (Prod.map f id v).1} =
      (↑(univ.filter fun x ↦ β' x = β' (f v.1)) : Set A') ×ˢ Set.univ := by
    ext x
    simp
  rw [e1, e2]
  exact (h v.1).prodMap (Set.bijOn_id _)

/-- **FBM1 (zero-row-bounds), first bound, at a character of finite order** (QED3.tex 31a47c5
l.6427–6430 and the periodic-moduli argument of l.7058; the zero-field `F_y(0)` at the character
`χ_μ = e^{i α_μ}` with `χ^q = 1`): on the torus `(ℤ/ℓ₁ L N')^(n+1)` with the unit blocks
translated by `t₀`, the `L`-blocks of those translated by `t₁`, and the seam link field
`e^{i α_μ}` on the links `(x + t₀ + ℓ₁ t₁)_μ = -1 → 0` (the boundaries of the `L`-blocks), the
blocked operator with the means at phase one is invertible and its inverse has weighted row norm
at most `2 C ℓ₁`, with the constants of the zero-field theorem
(`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small` at `δ = 0`): the operator descends
from the `q`-fold cover (`blockedChamberDirac_mul_one_submatrix_eq`), where the pulled-back seam
is a pure gauge (`exp_seam_add_castHom_eq_gaugeLinkField`, constant on the blocks) and the
operator is the zero-field one conjugated by a diagonal unitary
(`blockedChamberDirac_mul_gaugeLinkField`). -/
theorem exists_weightedRowNorm_blockedChamberDirac_seam_inv_le_of_pow (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧
      ∀ (ℓ₁ N' : ℕ) [NeZero ℓ₁] [NeZero N'] (t₀ t₁ : ℕ) (Γ : Matrix s s ℂ), Γ.IsHermitian →
      Γ * Γ = 1 → ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ → ∀ (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (q : ℕ),
      0 < q → (∀ ν, Circle.exp (q * α (Set.powersetCard.ofSingleton ν)) = 1) →
      let β₁ : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) → Fin (n + 1) → ZMod (L * N') :=
        fun x ↦ torusCoarse ℓ₁ (L * N') (x + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))))
      let F := blockedChamberDirac γ w ρ (ZMod.torusCast (ℓ₁ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
        (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α
          ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩))
        (1 ⊗ₖ Γ)
        (blockMean (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) 1)
        (blockMean (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse L N' (β₁ v.1 + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1) c
      IsUnit F ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1)) F⁻¹ : ℝ) ≤ 2 * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, -, H⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small
    γ w ρ hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, fun ℓ₁ N' _ _ t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α q hq0 hq ↦
    ?_⟩
  have : NeZero q := ⟨hq0.ne'⟩
  set M := ℓ₁ * (L * N') with hMdef
  set M' := ℓ₁ * (L * (N' * q)) with hM'def
  have hdvd : M ∣ M' := Nat.mul_dvd_mul_left ℓ₁ (Nat.mul_dvd_mul_left L (dvd_mul_right N' q))
  have hM' : M' = M * q := by rw [hMdef, hM'def]; ring
  set πc : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod M :=
    fun y μ ↦ ZMod.castHom hdvd (ZMod M) (y μ) with hπc
  have hπint : ∀ a : ℕ, πc (fun _ ↦ ((a : ℤ) : ZMod M')) = fun _ ↦ ((a : ℤ) : ZMod M) :=
    fun a ↦ funext fun _ ↦ map_intCast _ _
  have hπadd : ∀ y y', πc (y + y') = πc y + πc y' := fun y y' ↦ funext fun μ ↦ map_add _ _ _
  have hπ : ∀ y v, πc (y + ZMod.torusCast M' v) = πc y + ZMod.torusCast M v := fun y v ↦
    funext fun μ ↦ by simp only [hπc, Pi.add_apply, map_add, ZMod.torusCast_apply, map_intCast]
  have hsurj : Surjective πc := fun x ↦ ⟨fun μ ↦ ((x μ).val : ZMod M'), funext fun μ ↦ by
    simp only [hπc, ZMod.castHom_apply, ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]⟩
  -- the blocks of the cover and of the torus
  set τ₀ : Fin (n + 1) → ZMod M' := fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M') with hτ₀
  set τ₂ : Fin (n + 1) → ZMod M' := (fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M')) +
    fun _ ↦ (((ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M') with hτ₂
  set β₁Y : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod (L * (N' * q)) :=
    fun y ↦ torusCoarse ℓ₁ (L * (N' * q)) (y + τ₀) with hβ₁Y
  set βY : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod (N' * q) :=
    fun y ↦ torusCoarse L (N' * q) (β₁Y y + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q))))
    with hβY
  intro β₁ F
  set βX : (Fin (n + 1) → ZMod M) → Fin (n + 1) → ZMod N' :=
    fun x ↦ torusCoarse L N' (β₁ x + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N'))) with hβX
  have hGY := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) ℓ₁ L (N' * q)
  have hGX := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) ℓ₁ L N'
  have hβYeq : ∀ y, βY y = torusCoarse L (N' * q) (torusCoarse ℓ₁ (L * (N' * q)) (y + τ₂)) :=
    fun y ↦ by rw [hτ₂, ← add_assoc, torusCoarse_add_mul_natCast]
  have hβXeq : ∀ x, βX x = torusCoarse L N' (torusCoarse ℓ₁ (L * N') (x + πc τ₂)) := fun x ↦ by
    rw [hτ₂, hπadd, hπint, hπint, ← add_assoc, torusCoarse_add_mul_natCast]
  -- blocks map bijectively onto blocks
  have hb₁ : ∀ v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)), Set.BijOn
      (Prod.map πc id) {v' : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) |
        β₁Y v'.1 = β₁Y v.1}
      {x : (Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1)) |
        β₁ x.1 = β₁ (Prod.map πc id v).1} := by
    refine bijOn_prodMap_filter (fun y ↦ ?_)
    have := bijOn_castHom_isTorusBlocks hdvd (NeZero.pos ℓ₁)
      (isTorusBlocks_torusCoarse ℓ₁ (L * (N' * q))) (isTorusBlocks_torusCoarse ℓ₁ (L * N')) τ₀ y
    rwa [show (fun μ ↦ ZMod.castHom hdvd (ZMod M) (τ₀ μ)) = fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M)
      from hπint t₀] at this
  have hb₂ : ∀ v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)), Set.BijOn
      (Prod.map πc id) {v' : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) |
        βY v'.1 = βY v.1}
      {x : (Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1)) |
        βX x.1 = βX (Prod.map πc id v).1} := by
    refine bijOn_prodMap_filter (fun y ↦ ?_)
    have := bijOn_castHom_isTorusBlocks hdvd (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) hGY hGX
      τ₂ y
    simp only [← hβYeq] at this
    convert this using 3 with x
    rw [hβXeq, hβXeq]
  -- the zero-field operator on the cover
  obtain ⟨hU, hrow, -⟩ := H M' (ZMod.torusCast M') (fun μ ↦ ZMod.torusCast_single M' μ) ℓ₁ βY
    (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦ hGY.exists_photonCube
      (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₂
      (β' := βY) hβYeq x) β₁Y
    (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦
      (isTorusBlocks_torusCoarse ℓ₁ (L * (N' * q))).exists_photonCube (NeZero.pos ℓ₁)
        (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₀ (β' := β₁Y) (fun _ ↦ rfl) x)
    (fun x x' hx ↦ congrArg (fun z ↦ torusCoarse L (N' * q)
      (z + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q))))) hx) 1
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ β₁Y v.1)
      fun z ↦ torusCoarse L (N' * q) (z + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q)))))
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 (fun _ ↦ 1) 1 1 0 le_rfl (by simp) (by simp)
    (by simp) (by norm_num)
  -- the seam gauge on the cover
  set g : (Fin (n + 1) → ZMod M') → Circle := fun y ↦ Circle.exp
    (∑ ν, α (Set.powersetCard.ofSingleton ν) * ((((y + τ₂) ν).val / M : ℕ) : ℝ)) with hg
  have hg₂ : ∀ y y', βY y = βY y' → g y = g y' := fun y y' hyy ↦
    exp_sum_val_div_eq_of_isTorusBlocks (M := M) ⟨N', by rw [hMdef]; ring⟩ hGY α τ₂
      (by rwa [hβYeq, hβYeq] at hyy)
  have hg₁ : ∀ y y', β₁Y y = β₁Y y' → g y = g y' := fun y y' hyy ↦
    hg₂ y y' (by simp only [hβY, hyy])
  set uY : CubicalCell (Fin (n + 1) → ZMod M') (Fin (n + 1)) 1 → Circle := fun e ↦
    Circle.exp (seam (n := fun _ ↦ M) α
      ⟨πc e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M), e.dirs⟩) with huYdef
  have hτX : (fun μ ↦ ZMod.castHom hdvd (ZMod M) (τ₂ μ)) =
      fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M) := by
    funext μ
    simp only [hτ₂, Pi.add_apply, map_add, map_intCast]
    push_cast
    rfl
  have huY : uY = (fun _ ↦ 1) * gaugeLinkField (ZMod.torusCast M') g := by
    funext e
    rw [Pi.mul_apply, one_mul,
      ← congrFun (exp_seam_add_castHom_eq_gaugeLinkField hdvd hM' α hq τ₂) e, hτX]
  set F₀ := blockedChamberDirac γ w ρ (ZMod.torusCast M') (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
    (1 ⊗ₖ Γ) (blockMean (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ β₁Y v.1) 1)
    (blockMean (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1) c
    with hF₀
  set FY := blockedChamberDirac γ w ρ (ZMod.torusCast M') (m + ρ / 2 * ∑ i, w i) uY
    (1 ⊗ₖ Γ) (blockMean (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ β₁Y v.1) 1)
    (blockMean (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1) c
    with hFYdef
  have hFY : FY = (diagonal fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
      (g a.1.1 : ℂ))ᴴ * F₀ *
        diagonal fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          (g a.1.1 : ℂ) := by
    rw [hFYdef, huY, ← blockMean_mul_of_forall_eq (s := s)
      (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ β₁Y v.1) 1 (fun v ↦ g v.1)
      fun v v' h ↦ hg₁ _ _ h, ← blockMean_mul_of_forall_eq (s := s)
      (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1 (fun v ↦ g v.1)
      fun v v' h ↦ hg₂ _ _ h]
    exact blockedChamberDirac_mul_gaugeLinkField (ZMod.torusCast M') γ w ρ
      (fun v ↦ βY v.1) (fun v ↦ β₁Y v.1) _ (fun _ ↦ 1) g Γ 1 1 c
  -- descent from the cover
  have hdesc : IsWeightedImage (Prod.map (Prod.map πc id) id) 1 FY F := by
    refine isWeightedImage_blockedChamberDirac_of_map_add γ w ρ hπ _ (fun y μ ↦ rfl) Γ ?_ ?_ c
    · have := isWeightedImage_blockMean (s := s) (Prod.map πc id) hb₁ (σ := 1)
        (fun _ ↦ mul_one 1) (φ₂ := 1) (φ₁ := 1) 1 fun _ ↦ by simp
      exact this
    · have := isWeightedImage_blockMean (s := s) (Prod.map πc id) hb₂ (σ := 1)
        (fun _ ↦ mul_one 1) (φ₂ := 1) (φ₁ := 1) 1 fun _ ↦ by simp
      exact this
  have hsurj' : Surjective (Prod.map (Prod.map πc id) id :
      ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s →
        ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s) :=
    (hsurj.prodMap surjective_id).prodMap surjective_id
  have hd : ∀ a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s,
      ‖(g a.1.1 : ℂ)‖ = 1 := fun a ↦ Circle.norm_coe _
  have hUY : IsUnit FY := by
    rw [hFY]
    exact (isUnit_conj_diagonal_iff (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦
      g v.1) F₀).2 hU
  have hw : ∀ a b : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s,
      expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) (Prod.map (Prod.map πc id) id a) (Prod.map (Prod.map πc id) id b) ≤
      expWeight (ϑ / ℓ₁) (fun x x' : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) a b := fun a b ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_castHom_le hdvd _ _)
      (div_nonneg hϑ.le (Nat.cast_nonneg _))
  have h1 : ∀ a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s,
      (1 : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s → ℂ) a ≠ 0 :=
    fun _ ↦ one_ne_zero
  refine ⟨hdesc.isUnit hsurj' h1 hUY, ?_⟩
  calc _ ≤ (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) FY⁻¹ : ℝ) :=
        NNReal.coe_le_coe.2 ((hdesc.inv hsurj' h1 hUY).weightedRowNorm_le hsurj' hw)
    _ = (weightedRowNorm (expWeight (ϑ / ℓ₁)
        (fun x x' : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) F₀⁻¹ : ℝ) := by
        rw [hFY, inv_conj_diagonal (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦
          g v.1) F₀, weightedRowNorm_conj_diagonal hd]
    _ ≤ 2 * (C * ℓ₁) := hrow

/-- **FBM1 (zero-row-bounds), first bound, at every unitary character** (QED3.tex 31a47c5
l.6427–6430: "with any unitary character"; l.6956: "uniform in `k, R`, the character, `μ`, and
`y`"; l.7058: "the argument uses only periodic moduli and so applies to every unitary
character"): on the torus `(ℤ/ℓ₁ L N')^(n+1)` with the unit blocks translated by `t₀`, the
`L`-blocks of those translated by `t₁`, and the seam link field `e^{i α_μ}` on the links
`(x + t₀ + ℓ₁ t₁)_μ = -1 → 0` (the boundaries of the `L`-blocks; the character
`χ_μ = e^{i α_μ}`, every real `α`), the blocked operator with the means at phase one is
invertible and its inverse has weighted row norm at most `2 C ℓ₁`, with `ϑ`, `C` independent of
the torus, the blocks, the penalties, the mass and the character. Proof: the characters of finite
order (`exists_weightedRowNorm_blockedChamberDirac_seam_inv_le_of_pow`) are dense
(`dense_setOf_exists_exp_mul_eq_one`), the operator is continuous in `α`
(`continuous_chamberDirac`, `continuous_exp_seam`), and invertibility with bounded inverse and
the row bound pass to the closure (`Matrix.isUnit_of_dense`, `Matrix.weightedRowNorm_le_of_dense`).
-/
theorem exists_weightedRowNorm_blockedChamberDirac_seam_inv_le (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧
      ∀ (ℓ₁ N' : ℕ) [NeZero ℓ₁] [NeZero N'] (t₀ t₁ : ℕ) (Γ : Matrix s s ℂ), Γ.IsHermitian →
      Γ * Γ = 1 → ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ → ∀ α : Set.powersetCard (Fin (n + 1)) 1 → ℝ,
      let β₁ : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) → Fin (n + 1) → ZMod (L * N') :=
        fun x ↦ torusCoarse ℓ₁ (L * N') (x + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))))
      let F := blockedChamberDirac γ w ρ (ZMod.torusCast (ℓ₁ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
        (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α
          ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩))
        (1 ⊗ₖ Γ)
        (blockMean (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) 1)
        (blockMean (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
          torusCoarse L N' (β₁ v.1 + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1) c
      IsUnit F ∧
        (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1)) F⁻¹ : ℝ) ≤ 2 * (C * ℓ₁) := by
  obtain ⟨ϑ, hϑ, C, hC, H⟩ := exists_weightedRowNorm_blockedChamberDirac_seam_inv_le_of_pow γ w ρ
    hn hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, fun ℓ₁ N' _ _ t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α ↦ ?_⟩
  intro β₁ F
  set Fα : (Set.powersetCard (Fin (n + 1)) 1 → ℝ) → Matrix
      (((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s) ℂ :=
    fun α' ↦ blockedChamberDirac γ w ρ (ZMod.torusCast (ℓ₁ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
      (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α'
        ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩))
      (1 ⊗ₖ Γ)
      (blockMean (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
        β₁ v.1) 1)
      (blockMean (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
        torusCoarse L N' (β₁ v.1 + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1) c with hFα
  have hcont : Continuous Fα := by
    simp only [hFα, blockedChamberDirac]
    refine ((continuous_chamberDirac _ γ w ρ _).comp (continuous_pi fun e ↦
      continuous_exp_seam _)).add continuous_const
  set ω := expWeight (ϑ / ℓ₁)
    (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hω
  have hω1 : ∀ i j, 1 ≤ ω i j := fun i j ↦
    one_le_expWeight (div_nonneg hϑ.le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hD := dense_setOf_exists_exp_mul_eq_one (J := Set.powersetCard (Fin (n + 1)) 1)
  have hrat : ∀ α' ∈ {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ |
      ∃ q : ℕ, 0 < q ∧ ∀ j, Circle.exp (q * α j) = 1},
      IsUnit (Fα α') ∧ (weightedRowNorm ω (Fα α')⁻¹ : ℝ) ≤ 2 * (C * ℓ₁) := by
    rintro α' ⟨q, hq0, hq⟩
    exact H ℓ₁ N' t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α' q hq0 fun ν ↦ hq _
  have hU : ∀ α', IsUnit (Fα α') := Matrix.isUnit_of_dense hD hcont (b := 2 * (C * ℓ₁))
    fun α' hα' ↦ ⟨(hrat α' hα').1, fun i j ↦ by
      have h1 := mul_nnnorm_le_weightedRowNorm (w := ω) (A := (Fα α')⁻¹) i j
      have h2 : ‖(Fα α')⁻¹ i j‖₊ ≤ weightedRowNorm ω (Fα α')⁻¹ :=
        (le_mul_of_one_le_left zero_le (hω1 i j)).trans h1
      exact (NNReal.coe_le_coe.2 h2).trans (hrat α' hα').2⟩
  refine ⟨hU α, ?_⟩
  have hle := Matrix.weightedRowNorm_le_of_dense hD (continuous_inv_of_forall_isUnit hcont hU) ω
    (c := (2 * (C * ℓ₁)).toNNReal) (fun α' hα' ↦ (Real.le_toNNReal_iff_coe_le
      (by positivity)).2 (hrat α' hα').2) α
  exact (Real.le_toNNReal_iff_coe_le (by positivity)).1 hle

/-- **FBM1 (zero-row-bounds) at level zero, at a character of finite order** (QED3.tex 31a47c5
eq:zero-row-bounds l.7155–7157 at `k = 0`, `w_0(y) = (1 + |y|)⁻¹`, the character `χ_μ = e^{i α_μ}`
with `χ^q = 1`, l.6427–6430 and l.7058): on the torus `(ℤ/ℓ₁ L N')^(n+1)` with the `L`-blocks of
side `L ℓ₁` translated by `t₀ + ℓ₁ t₁` and the seam link field `e^{i α_μ}` on their boundaries,
the level-zero operator `D_{B_χ} + b_L Π_L(1) + i y Γ` is invertible and its inverse has weighted
row norm at most `G₀ (1 + |y|)⁻¹`, with the constants of the zero-field level-zero theorem
(`exists_weightedRowNorm_levelZeroDirac_inv_le`), through the `q`-fold cover as in
`exists_weightedRowNorm_blockedChamberDirac_seam_inv_le_of_pow`. -/
theorem exists_weightedRowNorm_levelZeroDirac_seam_inv_le_of_pow (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ az > 0, ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ (N' : ℕ) [NeZero N'] (t₀ t₁ : ℕ) (m : ℝ), 0 ≤ m →
      ∀ (y : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ) (q : ℕ), 0 < q →
      (∀ ν, Circle.exp (q * α (Set.powersetCard.ofSingleton ν)) = 1) →
      let F := chamberDirac (ZMod.torusCast (ℓ₁ * (L * N'))) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α
            ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩)) +
        (bL : ℂ) • blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse ℓ₁ (L * N')
              (v.1 + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))) +
                fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ)
      IsUnit F ∧
        (weightedRowNorm (expWeight az
          (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1)) F⁻¹ : ℝ) ≤ G₀ * (1 + |y|)⁻¹ := by
  obtain ⟨G₀, hG₀, az, haz, H⟩ := exists_weightedRowNorm_levelZeroDirac_inv_le γ w ρ hγ hγγ hρ hw0
    (L * ℓ₁) hbL (s := s)
  refine ⟨G₀, hG₀, az, haz, fun Γ hΓ hΓΓ hanti N' _ t₀ t₁ m hm y α q hq0 hq ↦ ?_⟩
  have : NeZero q := ⟨hq0.ne'⟩
  set M := ℓ₁ * (L * N') with hMdef
  set M' := ℓ₁ * (L * (N' * q)) with hM'def
  have hdvd : M ∣ M' := Nat.mul_dvd_mul_left ℓ₁ (Nat.mul_dvd_mul_left L (dvd_mul_right N' q))
  have hM' : M' = M * q := by rw [hMdef, hM'def]; ring
  set πc : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod M :=
    fun y μ ↦ ZMod.castHom hdvd (ZMod M) (y μ) with hπc
  have hπint : ∀ a : ℕ, πc (fun _ ↦ ((a : ℤ) : ZMod M')) = fun _ ↦ ((a : ℤ) : ZMod M) :=
    fun a ↦ funext fun _ ↦ map_intCast _ _
  have hπadd : ∀ y y', πc (y + y') = πc y + πc y' := fun y y' ↦ funext fun μ ↦ map_add _ _ _
  have hπ : ∀ y v, πc (y + ZMod.torusCast M' v) = πc y + ZMod.torusCast M v := fun y v ↦
    funext fun μ ↦ by simp only [hπc, Pi.add_apply, map_add, ZMod.torusCast_apply, map_intCast]
  have hsurj : Surjective πc := fun x ↦ ⟨fun μ ↦ ((x μ).val : ZMod M'), funext fun μ ↦ by
    simp only [hπc, ZMod.castHom_apply, ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]⟩
  -- the blocks of the cover and of the torus
  set τ₀ : Fin (n + 1) → ZMod M' := fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M') with hτ₀
  set τ₂ : Fin (n + 1) → ZMod M' := (fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M')) +
    fun _ ↦ (((ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M') with hτ₂
  set β₁Y : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod (L * (N' * q)) :=
    fun y ↦ torusCoarse ℓ₁ (L * (N' * q)) (y + τ₀) with hβ₁Y
  set βY : (Fin (n + 1) → ZMod M') → Fin (n + 1) → ZMod (N' * q) :=
    fun y ↦ torusCoarse L (N' * q) (β₁Y y + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q))))
    with hβY
  intro F
  set βX : (Fin (n + 1) → ZMod M) → Fin (n + 1) → ZMod N' :=
    fun x ↦ torusCoarse L N' (torusCoarse ℓ₁ (L * N')
      (x + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))) +
        fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N'))) with hβX
  have hGY := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) ℓ₁ L (N' * q)
  have hGX := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin (n + 1)) ℓ₁ L N'
  have hβYeq : ∀ y, βY y = torusCoarse L (N' * q) (torusCoarse ℓ₁ (L * (N' * q)) (y + τ₂)) :=
    fun y ↦ by rw [hτ₂, ← add_assoc, torusCoarse_add_mul_natCast]
  have hβXeq : ∀ x, βX x = torusCoarse L N' (torusCoarse ℓ₁ (L * N') (x + πc τ₂)) := fun x ↦ by
    rw [hτ₂, hπadd, hπint, hπint, ← add_assoc, torusCoarse_add_mul_natCast]
  have hb₂ : ∀ v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)), Set.BijOn
      (Prod.map πc id) {v' : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) |
        βY v'.1 = βY v.1}
      {x : (Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1)) |
        βX x.1 = βX (Prod.map πc id v).1} := by
    refine bijOn_prodMap_filter (fun y ↦ ?_)
    have := bijOn_castHom_isTorusBlocks hdvd (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) hGY hGX
      τ₂ y
    simp only [← hβYeq] at this
    convert this using 3 with x
    rw [hβXeq, hβXeq]
  -- the seam gauge on the cover
  set g : (Fin (n + 1) → ZMod M') → Circle := fun y ↦ Circle.exp
    (∑ ν, α (Set.powersetCard.ofSingleton ν) * ((((y + τ₂) ν).val / M : ℕ) : ℝ)) with hg
  have hg₂ : ∀ y y', βY y = βY y' → g y = g y' := fun y y' hyy ↦
    exp_sum_val_div_eq_of_isTorusBlocks (M := M) ⟨N', by rw [hMdef]; ring⟩ hGY α τ₂
      (by rwa [hβYeq, hβYeq] at hyy)
  set uY : CubicalCell (Fin (n + 1) → ZMod M') (Fin (n + 1)) 1 → Circle := fun e ↦
    Circle.exp (seam (n := fun _ ↦ M) α
      ⟨πc e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M), e.dirs⟩) with huYdef
  have hτX : (fun μ ↦ ZMod.castHom hdvd (ZMod M) (τ₂ μ)) =
      fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M) := by
    funext μ
    simp only [hτ₂, Pi.add_apply, map_add, map_intCast]
    push_cast
    rfl
  have huY : uY = (fun _ ↦ 1) * gaugeLinkField (ZMod.torusCast M') g := by
    funext e
    rw [Pi.mul_apply, one_mul,
      ← congrFun (exp_seam_add_castHom_eq_gaugeLinkField hdvd hM' α hq τ₂) e, hτX]
  -- the zero-field level-zero operator on the cover
  obtain ⟨hU, hrow⟩ := H Γ hΓ hΓΓ hanti M' (ZMod.torusCast M') (fun μ ↦ ZMod.torusCast_single M' μ)
    βY (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦ hGY.exists_photonCube
      (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₂
      (β' := βY) hβYeq x) m hm y
  set F₀ := levelZeroDirac (ZMod.torusCast M') γ w ρ (m + ρ / 2 * ∑ i, w i) Γ
    (blockMean (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1) bL y
    with hF₀
  set FY := chamberDirac (ZMod.torusCast M') γ w ρ (m + ρ / 2 * ∑ i, w i) uY +
    (bL : ℂ) • blockMean (s := s)
      (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1 +
    ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ) with hFYdef
  have hFY : FY = (diagonal fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
      (g a.1.1 : ℂ))ᴴ * F₀ *
        diagonal fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          (g a.1.1 : ℂ) := by
    have hU' := diagonal_mul_conjTranspose_diagonal (s := s)
      fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ g v.1
    have hD : chamberDirac (ZMod.torusCast M') γ w ρ (m + ρ / 2 * ∑ i, w i) uY =
        (diagonal fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          (g a.1.1 : ℂ))ᴴ * chamberDirac (ZMod.torusCast M') γ w ρ (m + ρ / 2 * ∑ i, w i)
            (fun _ ↦ 1) * diagonal fun a ↦ (g a.1.1 : ℂ) := by
      have hstar : (star fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          (g a.1.1 : ℂ)) = fun a ↦ (((g a.1.1)⁻¹ : Circle) : ℂ) := by
        funext a
        rw [Pi.star_apply, RCLike.star_def, Circle.coe_inv_eq_conj]
      rw [huY, chamberDirac_eq_diagonal_mul_mul_diagonal _ γ w ρ _ g
        fun x i ↦ bondPhase_mul_gaugeLinkField _ (fun _ ↦ 1) g x i, diagonal_conjTranspose, hstar]
    have hP : blockMean (s := s)
        (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1 =
        (diagonal fun a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          (g a.1.1 : ℂ))ᴴ * blockMean (s := s)
            (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1 *
          diagonal fun a ↦ (g a.1.1 : ℂ) := by
      rw [← blockMean_mul_comp_fst, blockMean_mul_of_forall_eq (s := s)
        (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦ βY v.1) 1 (fun v ↦ g v.1)
        fun v v' h ↦ hg₂ _ _ h]
    rw [hFYdef, hD, hP, hF₀, levelZeroDirac]
    conv_lhs => rw [← conj_diagonal_one_kronecker g Γ]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  -- descent from the cover
  have hdesc : IsWeightedImage (Prod.map (Prod.map πc id) id) 1 FY F := by
    have hb := isWeightedImage_blockMean (s := s) (Prod.map πc id) hb₂ (σ := 1)
      (fun _ ↦ mul_one 1) (φ₂ := 1) (φ₁ := 1) 1 fun _ ↦ by simp
    exact ((isWeightedImage_chamberDirac_of_map_add γ w ρ hπ _ (fun y μ ↦ rfl)).add
      (hb.smul _)).add ((isWeightedImage_one_kronecker (Prod.map πc id) 1 Γ).smul _)
  have hsurj' : Surjective (Prod.map (Prod.map πc id) id :
      ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s →
        ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s) :=
    (hsurj.prodMap surjective_id).prodMap surjective_id
  have hd : ∀ a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s,
      ‖(g a.1.1 : ℂ)‖ = 1 := fun a ↦ Circle.norm_coe _
  have hUY : IsUnit FY := by
    rw [hFY]
    exact (isUnit_conj_diagonal_iff (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦
      g v.1) F₀).2 hU
  have hw : ∀ a b : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s,
      expWeight az (fun x x' : ((Fin (n + 1) → ZMod M) × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) (Prod.map (Prod.map πc id) id a) (Prod.map (Prod.map πc id) id b) ≤
      expWeight az (fun x x' : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
        torusDist x.1.1 x'.1.1) a b := fun a b ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (torusDist_castHom_le hdvd _ _) haz.le
  have h1 : ∀ a : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s,
      (1 : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s → ℂ) a ≠ 0 :=
    fun _ ↦ one_ne_zero
  refine ⟨hdesc.isUnit hsurj' h1 hUY, ?_⟩
  calc _ ≤ (weightedRowNorm (expWeight az
        (fun x x' : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) FY⁻¹ : ℝ) :=
        NNReal.coe_le_coe.2 ((hdesc.inv hsurj' h1 hUY).weightedRowNorm_le hsurj' hw)
    _ = (weightedRowNorm (expWeight az
        (fun x x' : ((Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1))) × s ↦
          torusDist x.1.1 x'.1.1)) (Ring.inverse F₀) : ℝ) := by
        rw [hFY, inv_conj_diagonal (fun v : (Fin (n + 1) → ZMod M') × SignedPerm (Fin (n + 1)) ↦
          g v.1) F₀, weightedRowNorm_conj_diagonal hd, nonsing_inv_eq_ringInverse]
    _ ≤ G₀ * (1 + |y|)⁻¹ := hrow

/-- **FBM1 (zero-row-bounds) at level zero, at every unitary character** (QED3.tex 31a47c5
eq:zero-row-bounds l.7155–7157 at `k = 0`, at the characters of l.6427–6430, l.6956, l.7058): the
statement of `exists_weightedRowNorm_levelZeroDirac_seam_inv_le_of_pow` for every real `α`, with the
same constants (density of the characters of finite order, `Matrix.isUnit_of_dense`,
`Matrix.weightedRowNorm_le_of_dense`). -/
theorem exists_weightedRowNorm_levelZeroDirac_seam_inv_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (hρ : 0 < ρ)
    (hw0 : ∀ i, 0 < w i) (L ℓ₁ : ℕ) [NeZero L] [NeZero ℓ₁] {bL : ℝ} (hbL : 0 < bL) :
    ∃ G₀, 0 ≤ G₀ ∧ ∃ az > 0, ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      (∀ μ, Γ * γ μ * Γ = -γ μ) → ∀ (N' : ℕ) [NeZero N'] (t₀ t₁ : ℕ) (m : ℝ), 0 ≤ m →
      ∀ (y : ℝ) (α : Set.powersetCard (Fin (n + 1)) 1 → ℝ),
      let F := chamberDirac (ZMod.torusCast (ℓ₁ * (L * N'))) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α
            ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩)) +
        (bL : ℂ) • blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse ℓ₁ (L * N')
              (v.1 + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))) +
                fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ)
      IsUnit F ∧
        (weightedRowNorm (expWeight az
          (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1)) F⁻¹ : ℝ) ≤ G₀ * (1 + |y|)⁻¹ := by
  obtain ⟨G₀, hG₀, az, haz, H⟩ := exists_weightedRowNorm_levelZeroDirac_seam_inv_le_of_pow γ w ρ hγ
    hγγ hρ hw0 L ℓ₁ hbL (s := s)
  refine ⟨G₀, hG₀, az, haz, fun Γ hΓ hΓΓ hanti N' _ t₀ t₁ m hm y α ↦ ?_⟩
  intro F
  set Fα : (Set.powersetCard (Fin (n + 1)) 1 → ℝ) → Matrix
      (((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s)
      (((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s) ℂ :=
    fun α' ↦ chamberDirac (ZMod.torusCast (ℓ₁ * (L * N'))) γ w ρ (m + ρ / 2 * ∑ i, w i)
          (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α'
            ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩)) +
        (bL : ℂ) • blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
            torusCoarse L N' (torusCoarse ℓ₁ (L * N')
              (v.1 + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))) +
                fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1 +
        ((y : ℂ) * Complex.I) • (1 ⊗ₖ Γ) with hFα
  have hcont : Continuous Fα := by
    simp only [hFα]
    exact (((continuous_chamberDirac _ γ w ρ _).comp (continuous_pi fun e ↦
      continuous_exp_seam _)).add continuous_const).add continuous_const
  set ω := expWeight az
    (fun x x' : ((Fin (n + 1) → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
      torusDist x.1.1 x'.1.1) with hω
  have hω1 : ∀ i j, 1 ≤ ω i j := fun i j ↦
    one_le_expWeight haz.le (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  have hD := dense_setOf_exists_exp_mul_eq_one (J := Set.powersetCard (Fin (n + 1)) 1)
  have hrat : ∀ α' ∈ {α : Set.powersetCard (Fin (n + 1)) 1 → ℝ |
      ∃ q : ℕ, 0 < q ∧ ∀ j, Circle.exp (q * α j) = 1},
      IsUnit (Fα α') ∧ (weightedRowNorm ω (Fα α')⁻¹ : ℝ) ≤ G₀ * (1 + |y|)⁻¹ := by
    rintro α' ⟨q, hq0, hq⟩
    exact H Γ hΓ hΓΓ hanti N' t₀ t₁ m hm y α' q hq0 fun ν ↦ hq _
  have hc0 : 0 ≤ G₀ * (1 + |y|)⁻¹ := by positivity
  have hU : ∀ α', IsUnit (Fα α') := Matrix.isUnit_of_dense hD hcont (b := G₀ * (1 + |y|)⁻¹)
    fun α' hα' ↦ ⟨(hrat α' hα').1, fun i j ↦ by
      have h1 := mul_nnnorm_le_weightedRowNorm (w := ω) (A := (Fα α')⁻¹) i j
      have h2 : ‖(Fα α')⁻¹ i j‖₊ ≤ weightedRowNorm ω (Fα α')⁻¹ :=
        (le_mul_of_one_le_left zero_le (hω1 i j)).trans h1
      exact (NNReal.coe_le_coe.2 h2).trans (hrat α' hα').2⟩
  refine ⟨hU α, ?_⟩
  have hle := Matrix.weightedRowNorm_le_of_dense hD (continuous_inv_of_forall_isUnit hcont hU) ω
    (c := (G₀ * (1 + |y|)⁻¹).toNNReal) (fun α' hα' ↦ (Real.le_toNNReal_iff_coe_le hc0).2
      (hrat α' hα').2) α
  exact (Real.le_toNNReal_iff_coe_le hc0).1 hle

end Character

/-! ### The Hölder bound at a character -/

section CharacterHolder

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ)
  (ρ : ℝ)

/-- **FBM1 (zero-row-bounds), Hölder bound, at a character of finite order** (QED3.tex 31a47c5
eq:zero-row-bounds l.7155–7157, `δ_{α,0}` of l.7131–7137 with `d_X = max(|c - c̃|_∞, a)`
(l.6781); the character `χ_μ = e^{i α_μ}` with `χ^q = 1`, l.6427–6430 and l.7058): in the setting
of `exists_weightedRowNorm_blockedChamberDirac_seam_inv_le_of_pow` (three dimensions), for every
family `Q` of pairs of chamber sites at sup distance at most `ℓ₁`, the Hölder quotient of the
inverse with the seam transport `U` of each pair (`e^{i ∑_μ α_μ ⌊(x̂_μ + d_μ)/R⌋}` for the
representative `x̂ ∈ [0, R)` of the first site translated by `t₀ + ℓ₁ t₁` and the shortest
displacement `d` to the second: the parallel transport of the flat seam connection along the
pair) has row norm, weighted by `exp ((ϑ/ℓ₁) d(fst, ·))`, at most `C ℓ₁`, with the constants of
the zero-field Hölder theorem
(`exists_weightedRowNorm_holderQuotient_supDist_mul_blockedChamberDirac_inv_le`). Proof: on the
`q`-fold cover the pairs lift with the same displacement, the quotient of `F_X⁻¹` is a fibre sum
of the quotient of `F_Y⁻¹` (`Matrix.IsWeightedImage.inv`), and the gauge carries `U` to one
(`Matrix.holderQuotient_mul_diagonal_mul`). -/
theorem exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le_of_pow
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {αh : ℝ} (hα0 : 0 ≤ αh)
    (hα1 : αh < 1) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧
      ∀ (ℓ₁ N' : ℕ) [NeZero ℓ₁] [NeZero N'] (t₀ t₁ : ℕ) (Γ : Matrix s s ℂ), Γ.IsHermitian →
      Γ * Γ = 1 → ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ → ∀ (α : Set.powersetCard (Fin 3) 1 → ℝ) (q : ℕ),
      0 < q → (∀ ν, Circle.exp (q * α (Set.powersetCard.ofSingleton ν)) = 1) →
      ∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3)),
      (∀ j, ZMod.torusSupDist (fst j).1 (snd j).1 ≤ ℓ₁) →
      let β₁ : (Fin 3 → ZMod (ℓ₁ * (L * N'))) → Fin 3 → ZMod (L * N') :=
        fun x ↦ torusCoarse ℓ₁ (L * N') (x + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))))
      let F := blockedChamberDirac γ w ρ (ZMod.torusCast (ℓ₁ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
        (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α
          ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩))
        (1 ⊗ₖ Γ)
        (blockMean (fun v : (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3) ↦ β₁ v.1) 1)
        (blockMean (fun v : (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (β₁ v.1 + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1) c
      let U : Q → ℂ := fun j ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
        ((((((fst j).1 μ + (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))).val : ℤ) +
          ((snd j).1 μ - (fst j).1 μ).valMinAbs) / ((ℓ₁ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (ℓ₁ * (L * N'))) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun j ↦ (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh) U * F⁻¹) : ℝ) ≤
        C * ℓ₁ := by
  obtain ⟨ϑ₀, -, C₀, -, CV, -, H⟩ := exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small
    γ w ρ (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  obtain ⟨ϑ, hϑ, C, hC, Hh⟩ :=
    exists_weightedRowNorm_holderQuotient_supDist_mul_blockedChamberDirac_inv_le
      γ w ρ hγ hγγ hw hρ hw0 L hb hκ (s := s) hα0 hα1
  refine ⟨ϑ, hϑ, C, hC, fun ℓ₁ N' _ _ t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α q hq0 hq ↦
    ?_⟩
  have : NeZero q := ⟨hq0.ne'⟩
  set M := ℓ₁ * (L * N') with hMdef
  set M' := ℓ₁ * (L * (N' * q)) with hM'def
  have hdvd : M ∣ M' := Nat.mul_dvd_mul_left ℓ₁ (Nat.mul_dvd_mul_left L (dvd_mul_right N' q))
  have hM' : M' = M * q := by rw [hMdef, hM'def]; ring
  set πc : (Fin 3 → ZMod M') → Fin 3 → ZMod M :=
    fun y μ ↦ ZMod.castHom hdvd (ZMod M) (y μ) with hπc
  have hπint : ∀ a : ℕ, πc (fun _ ↦ ((a : ℤ) : ZMod M')) = fun _ ↦ ((a : ℤ) : ZMod M) :=
    fun a ↦ funext fun _ ↦ map_intCast _ _
  have hπadd : ∀ y y', πc (y + y') = πc y + πc y' := fun y y' ↦ funext fun μ ↦ map_add _ _ _
  have hπ : ∀ y v, πc (y + ZMod.torusCast M' v) = πc y + ZMod.torusCast M v := fun y v ↦
    funext fun μ ↦ by simp only [hπc, Pi.add_apply, map_add, ZMod.torusCast_apply, map_intCast]
  have hsurj : Surjective πc := fun x ↦ ⟨fun μ ↦ ((x μ).val : ZMod M'), funext fun μ ↦ by
    simp only [hπc, ZMod.castHom_apply, ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]⟩
  -- the blocks of the cover and of the torus
  set τ₀ : Fin 3 → ZMod M' := fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M') with hτ₀
  set τ₂ : Fin 3 → ZMod M' := (fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M')) +
    fun _ ↦ (((ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M') with hτ₂
  set β₁Y : (Fin 3 → ZMod M') → Fin 3 → ZMod (L * (N' * q)) :=
    fun y ↦ torusCoarse ℓ₁ (L * (N' * q)) (y + τ₀) with hβ₁Y
  set βY : (Fin 3 → ZMod M') → Fin 3 → ZMod (N' * q) :=
    fun y ↦ torusCoarse L (N' * q) (β₁Y y + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q))))
    with hβY
  intro Q _ fst snd hshort β₁ F U
  set βX : (Fin 3 → ZMod M) → Fin 3 → ZMod N' :=
    fun x ↦ torusCoarse L N' (β₁ x + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N'))) with hβX
  have hGY := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) ℓ₁ L (N' * q)
  have hGX := isTorusBlocks_torusCoarse_torusCoarse (ι := Fin 3) ℓ₁ L N'
  have hβYeq : ∀ y, βY y = torusCoarse L (N' * q) (torusCoarse ℓ₁ (L * (N' * q)) (y + τ₂)) :=
    fun y ↦ by rw [hτ₂, ← add_assoc, torusCoarse_add_mul_natCast]
  have hβXeq : ∀ x, βX x = torusCoarse L N' (torusCoarse ℓ₁ (L * N') (x + πc τ₂)) := fun x ↦ by
    rw [hτ₂, hπadd, hπint, hπint, ← add_assoc, torusCoarse_add_mul_natCast]
  -- blocks map bijectively onto blocks
  have hb₁ : ∀ v : (Fin 3 → ZMod M') × SignedPerm (Fin 3), Set.BijOn
      (Prod.map πc id) {v' : (Fin 3 → ZMod M') × SignedPerm (Fin 3) |
        β₁Y v'.1 = β₁Y v.1}
      {x : (Fin 3 → ZMod M) × SignedPerm (Fin 3) |
        β₁ x.1 = β₁ (Prod.map πc id v).1} := by
    refine bijOn_prodMap_filter (fun y ↦ ?_)
    have := bijOn_castHom_isTorusBlocks hdvd (NeZero.pos ℓ₁)
      (isTorusBlocks_torusCoarse ℓ₁ (L * (N' * q))) (isTorusBlocks_torusCoarse ℓ₁ (L * N')) τ₀ y
    rwa [show (fun μ ↦ ZMod.castHom hdvd (ZMod M) (τ₀ μ)) = fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod M)
      from hπint t₀] at this
  have hb₂ : ∀ v : (Fin 3 → ZMod M') × SignedPerm (Fin 3), Set.BijOn
      (Prod.map πc id) {v' : (Fin 3 → ZMod M') × SignedPerm (Fin 3) |
        βY v'.1 = βY v.1}
      {x : (Fin 3 → ZMod M) × SignedPerm (Fin 3) |
        βX x.1 = βX (Prod.map πc id v).1} := by
    refine bijOn_prodMap_filter (fun y ↦ ?_)
    have := bijOn_castHom_isTorusBlocks hdvd (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) hGY hGX
      τ₂ y
    simp only [← hβYeq] at this
    convert this using 3 with x
    rw [hβXeq, hβXeq]
  -- the zero-field operator on the cover
  obtain ⟨hU, hrow, -⟩ := H M' (ZMod.torusCast M') (fun μ ↦ ZMod.torusCast_single M' μ) ℓ₁ βY
    (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦ hGY.exists_photonCube
      (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₂
      (β' := βY) hβYeq x) β₁Y
    (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦
      (isTorusBlocks_torusCoarse ℓ₁ (L * (N' * q))).exists_photonCube (NeZero.pos ℓ₁)
        (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₀ (β' := β₁Y) (fun _ ↦ rfl) x)
    (fun x x' hx ↦ congrArg (fun z ↦ torusCoarse L (N' * q)
      (z + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q))))) hx) 1
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ β₁Y v.1)
      fun z ↦ torusCoarse L (N' * q) (z + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q)))))
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 (fun _ ↦ 1) 1 1 0 le_rfl (by simp) (by simp)
    (by simp) (by norm_num)
  -- the seam gauge on the cover
  set g : (Fin 3 → ZMod M') → Circle := fun y ↦ Circle.exp
    (∑ ν, α (Set.powersetCard.ofSingleton ν) * ((((y + τ₂) ν).val / M : ℕ) : ℝ)) with hg
  have hg₂ : ∀ y y', βY y = βY y' → g y = g y' := fun y y' hyy ↦
    exp_sum_val_div_eq_of_isTorusBlocks (M := M) ⟨N', by rw [hMdef]; ring⟩ hGY α τ₂
      (by rwa [hβYeq, hβYeq] at hyy)
  have hg₁ : ∀ y y', β₁Y y = β₁Y y' → g y = g y' := fun y y' hyy ↦
    hg₂ y y' (by simp only [hβY, hyy])
  set uY : CubicalCell (Fin 3 → ZMod M') (Fin 3) 1 → Circle := fun e ↦
    Circle.exp (seam (n := fun _ ↦ M) α
      ⟨πc e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M), e.dirs⟩) with huYdef
  have hτX : (fun μ ↦ ZMod.castHom hdvd (ZMod M) (τ₂ μ)) =
      fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M) := by
    funext μ
    simp only [hτ₂, Pi.add_apply, map_add, map_intCast]
    push_cast
    rfl
  have huY : uY = (fun _ ↦ 1) * gaugeLinkField (ZMod.torusCast M') g := by
    funext e
    rw [Pi.mul_apply, one_mul,
      ← congrFun (exp_seam_add_castHom_eq_gaugeLinkField hdvd hM' α hq τ₂) e, hτX]
  set F₀ := blockedChamberDirac γ w ρ (ZMod.torusCast M') (m + ρ / 2 * ∑ i, w i) (fun _ ↦ 1)
    (1 ⊗ₖ Γ) (blockMean (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ β₁Y v.1) 1)
    (blockMean (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ βY v.1) 1) c
    with hF₀
  set FY := blockedChamberDirac γ w ρ (ZMod.torusCast M') (m + ρ / 2 * ∑ i, w i) uY
    (1 ⊗ₖ Γ) (blockMean (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ β₁Y v.1) 1)
    (blockMean (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ βY v.1) 1) c
    with hFYdef
  have hFY : FY = (diagonal fun a : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s ↦
      (g a.1.1 : ℂ))ᴴ * F₀ *
        diagonal fun a : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s ↦
          (g a.1.1 : ℂ) := by
    rw [hFYdef, huY, ← blockMean_mul_of_forall_eq (s := s)
      (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ β₁Y v.1) 1 (fun v ↦ g v.1)
      fun v v' h ↦ hg₁ _ _ h, ← blockMean_mul_of_forall_eq (s := s)
      (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ βY v.1) 1 (fun v ↦ g v.1)
      fun v v' h ↦ hg₂ _ _ h]
    exact blockedChamberDirac_mul_gaugeLinkField (ZMod.torusCast M') γ w ρ
      (fun v ↦ βY v.1) (fun v ↦ β₁Y v.1) _ (fun _ ↦ 1) g Γ 1 1 c
  -- descent from the cover
  have hdesc : IsWeightedImage (Prod.map (Prod.map πc id) id) 1 FY F := by
    refine isWeightedImage_blockedChamberDirac_of_map_add γ w ρ hπ _ (fun y μ ↦ rfl) Γ ?_ ?_ c
    · have := isWeightedImage_blockMean (s := s) (Prod.map πc id) hb₁ (σ := 1)
        (fun _ ↦ mul_one 1) (φ₂ := 1) (φ₁ := 1) 1 fun _ ↦ by simp
      exact this
    · have := isWeightedImage_blockMean (s := s) (Prod.map πc id) hb₂ (σ := 1)
        (fun _ ↦ mul_one 1) (φ₂ := 1) (φ₁ := 1) 1 fun _ ↦ by simp
      exact this
  have hsurj' : Surjective (Prod.map (Prod.map πc id) id :
      ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s →
        ((Fin 3 → ZMod M) × SignedPerm (Fin 3)) × s) :=
    (hsurj.prodMap surjective_id).prodMap surjective_id
  have hd : ∀ a : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s,
      ‖(g a.1.1 : ℂ)‖ = 1 := fun a ↦ Circle.norm_coe _
  have hUY : IsUnit FY := by
    rw [hFY]
    exact (isUnit_conj_diagonal_iff (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦
      g v.1) F₀).2 hU
  have h1 : ∀ a : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s,
      (1 : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s → ℂ) a ≠ 0 :=
    fun _ ↦ one_ne_zero
  have hinv := hdesc.inv hsurj' h1 hUY
  -- the lifts of the pairs
  have hπsub : ∀ y y', πc (y - y') = πc y - πc y' := fun y y' ↦ funext fun μ ↦ map_sub _ _ _
  have hτX : πc τ₂ = fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M) := by
    rw [hτ₂, hπadd, hπint, hπint]
    funext μ
    push_cast
    rfl
  set lift : (Fin 3 → ZMod M) → Fin 3 → ZMod M' := fun x ↦
    (fun μ ↦ ((((x μ + (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M)).val : ℕ) : ℤ) : ZMod M')) - τ₂
    with hlift
  set dY : Q → Fin 3 → ZMod M' := fun j μ ↦ ((((snd j).1 μ - (fst j).1 μ).valMinAbs : ℤ) : ZMod M')
    with hdY
  set fstY : Q → (Fin 3 → ZMod M') × SignedPerm (Fin 3) := fun j ↦ (lift (fst j).1, (fst j).2)
    with hfstY
  set sndY : Q → (Fin 3 → ZMod M') × SignedPerm (Fin 3) :=
    fun j ↦ (lift (fst j).1 + dY j, (snd j).2) with hsndY
  have hlift_π : ∀ x, πc (lift x) = x := fun x ↦ by
    rw [hlift, hπsub, hτX]
    funext μ
    simp only [hπc, Pi.sub_apply, Int.cast_natCast, map_natCast, ZMod.natCast_zmod_val,
      add_sub_cancel_right]
  have hdY_π : ∀ j, πc (dY j) = (snd j).1 - (fst j).1 := fun j ↦ funext fun μ ↦ by
    simp only [hdY, hπc, map_intCast, ZMod.coe_valMinAbs, Pi.sub_apply]
  have hfst : ∀ j, Prod.map πc id (fstY j) = fst j := fun j ↦ by
    simp only [hfstY, Prod.map, hlift_π, id]
    rfl
  have hsnd : ∀ j, Prod.map πc id (sndY j) = snd j := fun j ↦ by
    simp only [hsndY, Prod.map, hπadd, hlift_π, hdY_π, add_sub_cancel, id]
    rfl
  -- the seam gauge at the lifts
  have hτ₂add : ∀ x, lift x + τ₂ =
      fun μ ↦ ((((x μ + (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M)).val : ℕ) : ℤ) : ZMod M') := fun x ↦ by
    rw [hlift, sub_add_cancel]
  have hgfst : ∀ j, g (fstY j).1 = 1 := fun j ↦ by
    simp only [hg, hfstY, hτ₂add, Int.cast_natCast, ZMod.val_natCast]
    rw [← Circle.exp_zero]
    congr 1
    refine Finset.sum_eq_zero fun μ _ ↦ ?_
    rw [Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le (Nat.le_of_dvd (NeZero.pos M') hdvd)),
      Nat.div_eq_of_lt (ZMod.val_lt _)]
    simp
  have hgsnd : ∀ j, (g (sndY j).1 : ℂ) = U j := fun j ↦ by
    simp only [hg, hsndY, U]
    rw [add_right_comm, hτ₂add]
    congr 1
    refine exp_sum_congr _ fun μ _ ↦ ?_
    have := exp_mul_val_intCast_div hM' (α (Set.powersetCard.ofSingleton μ))
      (hq μ) ((((fst j).1 μ + (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod M)).val : ℤ) +
        ((snd j).1 μ - (fst j).1 μ).valMinAbs)
    rw [← this]
    simp only [hdY, Pi.add_apply, Int.cast_add, Int.cast_natCast]
  -- the pairs on the cover are short and the scales do not grow
  have hℓ₁0 : (0 : ℝ) < ℓ₁ := by exact_mod_cast NeZero.pos ℓ₁
  have hsupY : ∀ j, ZMod.torusSupDist (fstY j).1 (sndY j).1 ≤
      ZMod.torusSupDist (fst j).1 (snd j).1 := fun j ↦ by
    refine ZMod.torusSupDist_le_iff.2 fun μ ↦ ?_
    have e : (fstY j).1 μ - (sndY j).1 μ =
        -((((snd j).1 μ - (fst j).1 μ).valMinAbs : ℤ) : ZMod M') := by
      simp only [hfstY, hsndY, hdY, Pi.add_apply]
      ring
    rw [e, ZMod.natAbs_valMinAbs_neg]
    refine (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq rfl).trans ?_
    rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]
    exact ZMod.natAbs_valMinAbs_le_torusSupDist _ _ μ
  have hDY : ∀ j, (max (ZMod.torusSupDist (fstY j).1 (sndY j).1 : ℝ) 1 / ℓ₁) ^ αh ≤
      (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh := fun j ↦
    Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right
      (max_le_max (by exact_mod_cast hsupY j) le_rfl) hℓ₁0.le) hα0
  have hDY0 : ∀ j, 0 < (max (ZMod.torusSupDist (fstY j).1 (sndY j).1 : ℝ) 1 / ℓ₁) ^ αh :=
    fun j ↦ Real.rpow_pos_of_pos (div_pos (lt_max_of_lt_right one_pos) hℓ₁0) _
  -- the zero-field Hölder bound on the cover
  have hHY := Hh M' (ZMod.torusCast M') (fun μ ↦ ZMod.torusCast_single M' μ) ℓ₁ βY
    (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦ hGY.exists_photonCube
      (Nat.mul_pos (NeZero.pos L) (NeZero.pos ℓ₁)) (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₂
      (β' := βY) hβYeq x) β₁Y
    (fun x ↦ exists_photonCube_of_eq_comp_add (fun x ↦
      (isTorusBlocks_torusCoarse ℓ₁ (L * (N' * q))).exists_photonCube (NeZero.pos ℓ₁)
        (fun μ ↦ ZMod.torusCast_single M' μ) x) τ₀ (β' := β₁Y) (fun _ ↦ rfl) x)
    (fun x x' hx ↦ congrArg (fun z ↦ torusCoarse L (N' * q)
      (z + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q))))) hx) 1
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ β₁Y v.1)
      fun z ↦ torusCoarse L (N' * q) (z + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * (N' * q)))))
    Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 Q fstY sndY fun j ↦ (hsupY j).trans (hshort j)
  -- the quotient on the torus is a fibre sum of the quotient on the cover
  have hfib : ∀ r j', ∑ t with Prod.map (Prod.map πc id) id t = j',
      (Matrix.holderQuotient (s := s) fstY sndY
        (fun j ↦ (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh) U * FY⁻¹) r t =
      (Matrix.holderQuotient (s := s) fst snd
        (fun j ↦ (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh) U * F⁻¹) r j' :=
    fun r j' ↦ by
    simp only [Matrix.holderQuotient_mul_apply]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have h2 := hinv (sndY r.1, r.2) j'
    have h3 := hinv (fstY r.1, r.2) j'
    simp only [Pi.one_apply, mul_one, one_mul] at h2 h3
    rw [h2, h3, show Prod.map (Prod.map πc id) id (sndY r.1, r.2) = (snd r.1, r.2) from
      Prod.ext (hsnd r.1) rfl, show Prod.map (Prod.map πc id) id (fstY r.1, r.2) = (fst r.1, r.2)
      from Prod.ext (hfst r.1) rfl]
  have hwH : ∀ (r : Q × s) (t : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s),
      expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fst (r : Q × s).1).1
        (x' : ((Fin 3 → ZMod M) × SignedPerm (Fin 3)) × s).1.1) r
          (Prod.map (Prod.map πc id) id t) ≤
      expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fstY (r : Q × s).1).1
        (x' : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s).1.1) r t := fun r t ↦ by
    rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hϑ.le hℓ₁0.le)
    have := torusDist_castHom_le hdvd (fstY r.1).1 t.1.1
    rwa [show (fun μ ↦ ZMod.castHom hdvd (ZMod M) ((fstY r.1).1 μ)) = (fst r.1).1 from
      congrArg Prod.fst (hfst r.1)] at this
  -- the gauge carries the seam transport to one
  let : DecidableEq Q := Classical.decEq Q
  set D : Q → ℝ := fun j ↦ (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh with hD
  have hc : ∀ v : (Fin 3 → ZMod M') × SignedPerm (Fin 3), starRingEnd ℂ (g v.1 : ℂ) ≠ 0 :=
    fun v ↦ by rw [← Circle.coe_inv_eq_conj]; exact Circle.coe_ne_zero _
  have hU1 : (fun j ↦ U j * starRingEnd ℂ (g (sndY j).1 : ℂ) / starRingEnd ℂ (g (fstY j).1 : ℂ)) =
      1 := by
    funext j
    rw [← hgsnd, hgfst, Circle.coe_one, map_one, div_one, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, Pi.one_apply]
  have hstar : (star fun a : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s ↦ (g a.1.1 : ℂ)) =
      fun a ↦ starRingEnd ℂ (g a.1.1 : ℂ) := funext fun a ↦ by rw [Pi.star_apply, RCLike.star_def]
  have hgauge : Matrix.holderQuotient (s := s) fstY sndY D U * FY⁻¹ =
      diagonal (fun r : Q × s ↦ starRingEnd ℂ (g (fstY r.1).1 : ℂ)) *
        ((Matrix.holderQuotient (s := s) fstY sndY D (1 : Q → ℂ) * F₀⁻¹) *
          diagonal fun a : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s ↦ (g a.1.1 : ℂ)) := by
    rw [hFY, inv_conj_diagonal (fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ g v.1) F₀,
      diagonal_conjTranspose, hstar, Matrix.mul_assoc,
      Matrix.holderQuotient_mul_diagonal_mul fstY sndY D U
        (c := fun v : (Fin 3 → ZMod M') × SignedPerm (Fin 3) ↦ starRingEnd ℂ (g v.1 : ℂ)) hc,
      hU1, Matrix.mul_assoc]
  have hc1 : ∀ r : Q × s, ‖starRingEnd ℂ (g (fstY r.1).1 : ℂ)‖ = 1 := fun r ↦ by
    rw [RCLike.norm_conj, Circle.norm_coe]
  calc _ ≤ (weightedRowNorm (expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fstY (r : Q × s).1).1
        (x' : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s).1.1))
        (Matrix.holderQuotient (s := s) fstY sndY D U * FY⁻¹) : ℝ) :=
        NNReal.coe_le_coe.2 (weightedRowNorm_le_of_sum_fiber_eq hfib hwH)
    _ = (weightedRowNorm (expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fstY (r : Q × s).1).1
        (x' : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s).1.1))
        (Matrix.holderQuotient (s := s) fstY sndY D (1 : Q → ℂ) * F₀⁻¹) : ℝ) := by
        rw [hgauge, weightedRowNorm_diagonal_mul_mul_diagonal hc1 hd]
    _ ≤ (weightedRowNorm (expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fstY (r : Q × s).1).1
        (x' : ((Fin 3 → ZMod M') × SignedPerm (Fin 3)) × s).1.1))
        (Matrix.holderQuotient (s := s) fstY sndY
          (fun j ↦ (max (ZMod.torusSupDist (fstY j).1 (sndY j).1 : ℝ) 1 / ℓ₁) ^ αh)
            (1 : Q → ℂ) * F₀⁻¹) : ℝ) :=
        NNReal.coe_le_coe.2
          (weightedRowNorm_holderQuotient_mul_le_of_le _ fstY sndY hDY0 hDY (1 : Q → ℂ) _)
    _ ≤ C * ℓ₁ := hHY

/-- **FBM1 (zero-row-bounds), Hölder bound, at every unitary character** (QED3.tex 31a47c5
eq:zero-row-bounds l.7155–7157, at the characters of l.6427–6430, "uniform in `k, R`, the
character, `μ`, and `y`", l.6956, l.7058): the statement of
`exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le_of_pow` for every real `α`,
with the same constants. Proof: density of the characters of finite order and continuity in `α`
of the operator, of its inverse (invertible at every character,
`exists_weightedRowNorm_blockedChamberDirac_seam_inv_le`) and of the seam transport
(`Matrix.weightedRowNorm_le_of_dense`). -/
theorem exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] {b κ : ℝ} (hb : 0 ≤ b) (hκ : 0 < κ) {αh : ℝ} (hα0 : 0 ≤ αh)
    (hα1 : αh < 1) :
    ∃ ϑ > 0, ∃ C, 0 ≤ C ∧
      ∀ (ℓ₁ N' : ℕ) [NeZero ℓ₁] [NeZero N'] (t₀ t₁ : ℕ) (Γ : Matrix s s ℂ), Γ.IsHermitian →
      Γ * Γ = 1 → ∀ (c : Bool × Bool → ℂ), (∀ a, ‖c a‖ ^ 2 ≤ b / ℓ₁ * (c a).re) →
      (∀ σ, 0 ≤ (c (σ, false)).re) → (∀ σ, κ / ℓ₁ ≤ (c (σ, true)).re) →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ → ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      ∀ (Q : Type) [Fintype Q] (fst snd : Q → (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3)),
      (∀ j, ZMod.torusSupDist (fst j).1 (snd j).1 ≤ ℓ₁) →
      let β₁ : (Fin 3 → ZMod (ℓ₁ * (L * N'))) → Fin 3 → ZMod (L * N') :=
        fun x ↦ torusCoarse ℓ₁ (L * N') (x + fun _ ↦ (((t₀ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))))
      let F := blockedChamberDirac γ w ρ (ZMod.torusCast (ℓ₁ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
        (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α
          ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩))
        (1 ⊗ₖ Γ)
        (blockMean (fun v : (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3) ↦ β₁ v.1) 1)
        (blockMean (fun v : (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3) ↦
          torusCoarse L N' (β₁ v.1 + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1) c
      let U : Q → ℂ := fun j ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
        ((((((fst j).1 μ + (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))).val : ℤ) +
          ((snd j).1 μ - (fst j).1 μ).valMinAbs) / ((ℓ₁ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)
      (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun r x' ↦ torusDist (fst (r : Q × s).1).1 (x' : ((Fin 3 → ZMod (ℓ₁ * (L * N'))) ×
            SignedPerm (Fin 3)) × s).1.1))
          (Matrix.holderQuotient (s := s) fst snd
            (fun j ↦ (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh) U * F⁻¹) : ℝ) ≤
        C * ℓ₁ := by
  obtain ⟨ϑ, hϑ, C, hC, H⟩ :=
    exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le_of_pow γ w ρ hγ hγγ hw
      hρ hw0 L hb hκ (s := s) hα0 hα1
  obtain ⟨ϑ₁, -, C₁, -, H₁⟩ := exists_weightedRowNorm_blockedChamberDirac_seam_inv_le γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0 L hb hκ (s := s)
  refine ⟨ϑ, hϑ, C, hC, fun ℓ₁ N' _ _ t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α Q _ fst snd
    hshort ↦ ?_⟩
  intro β₁ F U
  set Fα : (Set.powersetCard (Fin 3) 1 → ℝ) → Matrix
      (((Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3)) × s) ℂ :=
    fun α' ↦ blockedChamberDirac γ w ρ (ZMod.torusCast (ℓ₁ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
      (fun e ↦ Circle.exp (seam (n := fun _ ↦ ℓ₁ * (L * N')) α'
        ⟨e.site + fun _ ↦ (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N'))), e.dirs⟩))
      (1 ⊗ₖ Γ)
      (blockMean (fun v : (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3) ↦ β₁ v.1) 1)
      (blockMean (fun v : (Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3) ↦
        torusCoarse L N' (β₁ v.1 + fun _ ↦ (((t₁ : ℕ) : ℤ) : ZMod (L * N')))) 1) c with hFα
  set Uα : (Set.powersetCard (Fin 3) 1 → ℝ) → Q → ℂ := fun α' j ↦
    (Circle.exp (∑ μ, α' (Set.powersetCard.ofSingleton μ) *
      ((((((fst j).1 μ + (((t₀ + ℓ₁ * t₁ : ℕ) : ℤ) : ZMod (ℓ₁ * (L * N')))).val : ℤ) +
        ((snd j).1 μ - (fst j).1 μ).valMinAbs) / ((ℓ₁ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)
    with hUα
  have hcont : Continuous Fα := by
    simp only [hFα, blockedChamberDirac]
    exact ((continuous_chamberDirac _ γ w ρ _).comp (continuous_pi fun e ↦
      continuous_exp_seam _)).add continuous_const
  have hU : ∀ α', IsUnit (Fα α') := fun α' ↦
    (H₁ ℓ₁ N' t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α').1
  have hUcont : Continuous Uα := continuous_pi fun j ↦ continuous_subtype_val.comp
    (Circle.exp.continuous.comp (continuous_finsetSum _ fun μ _ ↦
      (continuous_apply _).mul continuous_const))
  have hHcont : Continuous fun α' ↦ Matrix.holderQuotient (s := s) fst snd
      (fun j ↦ (max (ZMod.torusSupDist (fst j).1 (snd j).1 : ℝ) 1 / ℓ₁) ^ αh) (Uα α') := by
    refine continuous_pi fun r ↦ continuous_pi fun x ↦ ?_
    simp only [Matrix.holderQuotient_apply_of_scalar]
    refine Continuous.div_const (Continuous.sub ?_ continuous_const) _
    split_ifs
    · exact (continuous_apply r.1).comp hUcont
    · exact continuous_const
  have hle := Matrix.weightedRowNorm_le_of_dense dense_setOf_exists_exp_mul_eq_one
    (hHcont.matrix_mul (continuous_inv_of_forall_isUnit hcont hU))
    (expWeight (ϑ / ℓ₁) (fun r x' ↦ torusDist (fst (r : Q × s).1).1
      (x' : ((Fin 3 → ZMod (ℓ₁ * (L * N'))) × SignedPerm (Fin 3)) × s).1.1))
    (c := (C * ℓ₁).toNNReal) (fun α' ⟨q, hq0, hq⟩ ↦ (Real.le_toNNReal_iff_coe_le
      (by positivity)).2 (H ℓ₁ N' t₀ t₁ Γ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α' q hq0
        (fun ν ↦ hq _) Q fst snd hshort)) α
  exact (Real.le_toNNReal_iff_coe_le (by positivity)).1 hle

end CharacterHolder

/-! ### FBM1 (zero-row-bounds) at every unitary character, in the printed `N_γ` -/

section ZeroRowConstant

open ZMod Complex LatticeGauge.Abelian

variable (ρ : ℝ)

/-- **FBM1 (zero-row-bounds) at every level `k ≥ 1` and every unitary character, in the component
norm, at every translate of the blocks** (QED3.tex 31a47c5 eq:zero-row-bounds l.7155–7157 with
`w_k = 1`; `N_γ` l.7139–7143; `δ_{α,0}` l.7131–7137 with `d_X = max(|c - c̃|_∞, a)` (l.6781);
`F_y(0)` of eq:blocked-zero-operator l.6903–6908 at `y ∈ ℝ` and at `y = ∞`, `α_∞ = b_k`,
`β_∞ = 0`; `0 ≤ μ ≤ 1`; the characters of l.6427–6430, "uniform in `k, R`, the character, `μ`,
and `y`", l.6956): for every Hölder exponent `0 < αh < 1` there are `γ₀ > 0` and `a' ≥ 0` such
that for every rate `γ ≤ γ₀`, every translation `t` of the blocks (the unit blocks of side `L^k`
of the fine torus are `torusCoarse (L^k) (L N') (· + t k)`, the `L`-blocks of the coarse torus
`torusCoarse L N' (· + t 1)`: `t = 0` the carrier's cornered blocks, `t j = ⌊L^j/2⌋` FBM1's centred
blocks `{c : |c - L^j z|_∞ < L^j/2}` of l.6884–6887), every torus `(ℤ/L^k L N')³`, every depth
`k ≥ 1`, mass `0 ≤ m ≤ L^{-k}` (`m = μ L^{-k}` in lattice units) and character
`χ_μ = e^{i α_μ}` (the seam link field on the boundaries of the translated `L`-blocks, the means
`𝒬♯ 𝒬`, `𝒬♯ P_L 𝒬` at phase one; FBM1's penalty coefficients at the running `b_k` and
`b_L = L⁻¹`, mesh `L^{-k}`), the zero-field blocked operator `F_y(0)` is invertible,
`2 N_γ(F_y(0)⁻¹) ≤ a'`, and, for every family of pairs of chamber sites with `d_X ≤ 1`,
`2 N_γ(δ_{α,0} F_y(0)⁻¹) ≤ a'` with the seam transport of each pair (rows over the block of the
first point of the pair), for every real `y` and for `y = ∞`; physical inverse `L^{-k} F_y(0)⁻¹`.
`N_γ` takes the maximum modulus on the spin components (`2 N_γ` bounds the Euclidean `N_γ`,
`weightedRowNorm_blockNorm_piEuclidean_le_two_mul`). The constants depend only on `ρ`, `L` and
`αh`. Proof: `exists_weightedRowNorm_blockedChamberDirac_seam_inv_le` and
`exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le` (the periodic-moduli
argument) at `b = 1 ≥ b_k` and the coarse gap `(1 - L⁻¹) L⁻¹` of the penalty coefficients
(`blockPenaltyCoeffs_bounds`, `sub_le_blockPenaltyCoeff`), the identification of the means
(`blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits`, `blockedChamberDiracC_coe`), and
`weightedRowNorm_blockMajorant_torusCoarse_le`. -/
theorem exists_zeroRowBounds_pos_level (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL1 : 1 < L) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ a' : ℝ, 0 ≤ a' ∧ ∀ γd : ℝ, γd ≤ γ₀ → ∀ (t : ℕ → ℕ)
      (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
      let β₁ : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
        fun v ↦ torusCoarse (L ^ k₀) (L * N')
          (v.1 + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
      let F : (Bool × Bool → ℂ) → Matrix
          (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        fun c ↦ blockedChamberDiracC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
          ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
          (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
          (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
            ⟨b.site + fun _ ↦ (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))),
              b.dirs⟩) : ℂ))
          (1 ⊗ₖ fromBlocks 0 1 1 0)
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 * blockAverageUnits β₁ 1)
          (blockLiftUnits (s := Fin 2 ⊕ Fin 2) β₁ 1 *
            blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
              torusCoarse L N' (z + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 *
            blockAverageUnits β₁ 1) c
      let P : (Bool × Bool → ℂ) → Prop := fun c ↦ IsUnit (F c) ∧
        2 * (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockMajorant
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
            (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β₁ x.1) (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (F c)⁻¹))) : ℝ) ≤ a' ∧
        ∀ (Q : Type) [Fintype Q]
          (fst snd : Q → (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)),
          (∀ q, ZMod.torusSupDist (fst q).1 (snd q).1 ≤ L ^ k₀) →
          2 * (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
              (ZMod.torusSupDist z z' : ℝ))
            (of (blockMajorant (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ β₁ (fst r.1))
              (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ×
                (Fin 2 ⊕ Fin 2) ↦ β₁ x.1)
              (((L ^ k₀ : ℕ) : ℝ)⁻¹ • (Matrix.holderQuotient (s := Fin 2 ⊕ Fin 2) fst snd
                (fun q ↦ (max (ZMod.torusSupDist (fst q).1 (snd q).1 : ℝ) 1 / (L ^ k₀ : ℕ)) ^ αh)
                (fun q ↦ (Circle.exp (∑ μ, α (Set.powersetCard.ofSingleton μ) *
                  ((((((fst q).1 μ +
                    (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))).val : ℤ) +
                    ((snd q).1 μ - (fst q).1 μ).valMinAbs) /
                      ((L ^ k₀ * (L * N') : ℕ) : ℤ) : ℤ) : ℝ)) : ℂ)) * (F c)⁻¹)))) : ℝ) ≤ a'
      (∀ y : ℝ, P (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹ y)) ∧
        P fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ : ℝ) : ℂ) := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hLi1 : (L : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hL1'
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  set κ₀ : ℝ := (1 - (L : ℝ)⁻¹) * (L : ℝ)⁻¹ with hκ₀def
  have hκ₀ : 0 < κ₀ := mul_pos (by linarith) hLi
  obtain ⟨ϑ, hϑ, C, hC, H⟩ := exists_weightedRowNorm_blockedChamberDirac_seam_inv_le
    (n := 2) _ ![6, 6 * √2, 6 * √2, 6] ρ (by norm_num) hγ hγγ sum_smul_bondDirection_standard hρ
    standardWeights_pos L zero_le_one hκ₀ (s := Fin 2 ⊕ Fin 2)
  obtain ⟨ϑh, hϑh, Ch, hCh, Hh⟩ :=
    exists_weightedRowNorm_holderQuotient_blockedChamberDirac_seam_inv_le _
      ![6, 6 * √2, 6 * √2, 6] ρ hγ hγγ sum_smul_bondDirection_standard hρ standardWeights_pos L
      zero_le_one hκ₀ (s := Fin 2 ⊕ Fin 2) hαh0.le hαh1
  set A₁ := Real.exp ϑ * (2 / (1 - Real.exp (-(ϑ / 6)))) ^ 3 * (2 * C) with hA₁
  set A₂ := Real.exp ϑh * (2 / (1 - Real.exp (-(ϑh / 6)))) ^ 3 * Ch with hA₂
  have hr' : 0 < 1 - Real.exp (-(ϑ / 6)) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -(ϑ / 6) < 0)
    linarith
  have hrh : 0 < 1 - Real.exp (-(ϑh / 6)) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -(ϑh / 6) < 0)
    linarith
  have hA₁0 : 0 ≤ A₁ := by positivity
  have hA₂0 : 0 ≤ A₂ := by positivity
  refine ⟨min (ϑ / 2) (ϑh / 2), lt_min (by positivity) (by positivity), 2 * (A₁ + A₂),
    by positivity, fun γd hγd t N' k₀ _ hk₀ m hm0 hm1 α ↦ ?_⟩
  intro β₁ F P
  have hℓ : (0 : ℝ) < ((L ^ k₀ : ℕ) : ℝ) := by exact_mod_cast pow_pos (NeZero.pos L) k₀
  have hbk := sub_le_blockPenaltyCoeff hL1' hk₀
  have hbk1 := blockPenaltyCoeff_le_one hL1' hk₀
  have hbk0 : 0 < blockPenaltyCoeff L k₀ := lt_of_lt_of_le (by linarith) hbk
  have hN : ∀ z, #{v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) | β₁ v = z} =
      (L ^ k₀) ^ Fintype.card (Fin 3) * Fintype.card (SignedPerm (Fin 3)) := fun z ↦ by
    rw [← card_filter_torusCoarse_eq (ι := Fin 3) (L := L ^ k₀) (N' := L * N') z]
    refine (card_filter_fst_eq_mul (C := SignedPerm (Fin 3))
      fun x : Fin 3 → ZMod (L ^ k₀ * (L * N')) ↦ torusCoarse (L ^ k₀) (L * N')
        (x + fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) = z).trans ?_
    congr 1
    refine Finset.card_equiv
      (Equiv.addRight fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) fun x ↦ ?_
    simp
  have hF : ∀ c, F c = blockedChamberDirac (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
      ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N')))
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (fun b ↦ Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ k₀ * (L * N')) α
        ⟨b.site + fun _ ↦ (((t k₀ + L ^ k₀ * t 1 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))),
          b.dirs⟩))
      (1 ⊗ₖ fromBlocks 0 1 1 0) (blockMean β₁ 1)
      (blockMean (fun v ↦ torusCoarse L N' (β₁ v + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1)
      c := fun c ↦ by
    simp only [F, blockLiftUnits_mul_blockAverageUnits,
      blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _ hN]
    simp only [blockMeanUnits_one_eq_blockMean]
    exact blockedChamberDiracC_coe _ _ ρ _ _ _ _ _ _ c
  have key : ∀ c : Bool × Bool → ℂ,
      (∀ a, ‖c a‖ ^ 2 ≤ 1 / ((L ^ k₀ : ℕ) : ℝ) * (c a).re) → (∀ σ, 0 ≤ (c (σ, false)).re) →
      (∀ σ, κ₀ / ((L ^ k₀ : ℕ) : ℝ) ≤ (c (σ, true)).re) → P c := by
    intro c hdisk hfine hcoarse
    obtain ⟨hU, hrow⟩ := H (L ^ k₀) N' (t k₀) (t 1) _ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α
    have hγ₁ : γd ≤ ϑ / 2 := hγd.trans (min_le_left _ _)
    have hγ₂ : γd ≤ ϑh / 2 := hγd.trans (min_le_right _ _)
    have hinv : ∀ X : ℝ, ((L ^ k₀ : ℕ) : ℝ)⁻¹ * (X * ((L ^ k₀ : ℕ) : ℝ)) = X := fun X ↦ by
      rw [mul_comm X, inv_mul_cancel_left₀ hℓ.ne']
    simp only [P]
    rw [hF c]
    refine ⟨hU, ?_, fun Q _ fst snd hshort ↦ ?_⟩
    · have h1 := weightedRowNorm_blockMajorant_torusCoarse_le
        (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          x.1.1)
        (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          x.1.1) (fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) hϑ hγ₁ _ hrow
      rw [weightedRowNorm_of_blockMajorant_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hℓ.le)
      rw [show Real.exp ϑ * (2 / (1 - Real.exp (-(ϑ / 6)))) ^ 3 * (2 * (C * (L ^ k₀ : ℕ))) =
        A₁ * (L ^ k₀ : ℕ) by rw [hA₁]; ring, hinv] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_right hA₂0)) (by norm_num)
    · have hh := Hh (L ^ k₀) N' (t k₀) (t 1) _ hΓ hΓΓ c hdisk hfine hcoarse m hm0 hm1 α Q fst
        snd hshort
      have h1 := weightedRowNorm_blockMajorant_torusCoarse_le
        (fun r : Q × (Fin 2 ⊕ Fin 2) ↦ (fst r.1).1)
        (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦
          x.1.1) (fun _ ↦ (((t k₀ : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N')))) hϑh hγ₂ _ hh
      rw [weightedRowNorm_of_blockMajorant_smul, Real.norm_of_nonneg (inv_nonneg.2 hℓ.le)]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hℓ.le)
      rw [show Real.exp ϑh * (2 / (1 - Real.exp (-(ϑh / 6)))) ^ 3 * (Ch * (L ^ k₀ : ℕ)) =
        A₂ * (L ^ k₀ : ℕ) by rw [hA₂]; ring, hinv] at h2
      exact mul_le_mul_of_nonneg_left (h2.trans (le_add_of_nonneg_left hA₁0)) (by norm_num)
  refine ⟨fun y ↦ ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := blockPenaltyCoeffs_bounds (inv_nonneg.2 hℓ.le) hbk0 hLi y
    refine key _ (fun a ↦ ?_) h2 fun σ ↦ ?_
    · have hre : 0 ≤ (blockPenaltyCoeffs ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀)
          (L : ℝ)⁻¹ y a).re := by
        have := (sq_nonneg _).trans (h1 a)
        exact (mul_nonneg_iff_of_pos_left (mul_pos (inv_pos.2 hℓ) hbk0)).1 this
      refine (h1 a).trans ?_
      rw [one_div]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hbk1) hre
    · refine le_trans ?_ (h3 σ)
      rw [div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [le_div_iff₀ (by linarith), hκ₀def]
      nlinarith [mul_le_mul_of_nonneg_left hbk (sq_nonneg (L : ℝ)⁻¹)]
  · have hc0 : 0 ≤ ((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ :=
      (mul_pos (inv_pos.2 hℓ) hbk0).le
    refine key _ (fun a ↦ ?_) (fun σ ↦ ?_) fun σ ↦ ?_
    · rw [Complex.norm_real, Real.norm_of_nonneg hc0, Complex.ofReal_re, one_div, sq]
      refine mul_le_mul_of_nonneg_right ?_ hc0
      exact mul_le_of_le_one_right (by positivity) hbk1
    · rw [Complex.ofReal_re]
      exact hc0
    · rw [Complex.ofReal_re, div_eq_inv_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [hκ₀def]
      nlinarith

/-- **FBM1 (zero-row-bounds), first bound, at level zero and every unitary character, in the
component norm, at every translate of the blocks** (QED3.tex 31a47c5 eq:zero-row-bounds
l.7155–7157 with `w_0(y) = (1 + |y|)⁻¹`; `F_y(0) = D_0 + μ + b_L Π_L + i γ₅ y` of
eq:blocked-zero-operator l.6903–6908 at `k = 0`, `y ∈ ℝ`; the characters of l.6427–6430,
l.6956, l.7058): there are `γ₀ > 0` and `a' ≥ 0` such that for every rate `γ ≤ γ₀`, every
translation `t` of the blocks (unit blocks `torusCoarse (L^0) (L N') (· + t 0)`, `L`-blocks
`torusCoarse L N' (· + t 1)` of those; `t = 0` cornered, `t j = ⌊L^j/2⌋` FBM1's centred blocks),
every torus `(ℤ/L N')³`, mass `m ≥ 0`, real `y` and character `χ_μ = e^{i α_μ}` (the seam link
field on the boundaries of the translated `L`-blocks, the mean at phase one, `b_L = L⁻¹`), the
level-zero operator plus `i y γ₅` is invertible and `2 N_γ(F_y(0)⁻¹) ≤ a' (1 + |y|)⁻¹`, `N_γ`
with the maximum modulus on the spin components (`2 N_γ` bounds the Euclidean `N_γ`,
`weightedRowNorm_blockNorm_piEuclidean_le_two_mul`). The constants depend only on `ρ` and `L`.
Proof: `exists_weightedRowNorm_levelZeroDirac_seam_inv_le` at `ℓ₁ = L^0` (the periodic-moduli
argument), the identification of the mean (`chamberDiracC_coe`, `blockMeanUnits_one_eq_blockMean`)
and `weightedRowNorm_blockMajorant_torusCoarse_le` at `a = L^0`. -/
theorem exists_zeroRowBounds_levelZero (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL1 : 1 < L) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ a' : ℝ, 0 ≤ a' ∧ ∀ γd : ℝ, γd ≤ γ₀ →
      ∀ (t : ℕ → ℕ) (N' : ℕ) [NeZero N'] (m : ℝ), 0 ≤ m →
      ∀ (y : ℝ) (α : Set.powersetCard (Fin 3) 1 → ℝ),
      let β : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
        fun v ↦ torusCoarse (L ^ 0) (L * N')
          (v.1 + fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))))
      let F : Matrix
          (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
          (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
        chamberDiracC (torusCast (L ^ 0 * (L * N'))) (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (fun b ↦ (Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α
              ⟨b.site + fun _ ↦ (((t 0 + L ^ 0 * t 1 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))),
                b.dirs⟩) : ℂ)) +
            (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v ↦ torusCoarse L N' (β v + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
          ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0)
      IsUnit F ∧
        2 * (weightedRowNorm (expWeight γd fun z z' : Fin 3 → ZMod (L * N') ↦
            (ZMod.torusSupDist z z' : ℝ))
          (of (blockMajorant
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1)
            (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ×
              (Fin 2 ⊕ Fin 2) ↦ β x.1) F⁻¹)) : ℝ) ≤ a' * (1 + |y|)⁻¹ := by
  have hL1' : (1 : ℝ) < L := by exact_mod_cast hL1
  have hLi : (0 : ℝ) < (L : ℝ)⁻¹ := inv_pos.2 (by linarith)
  have hγ : ∀ μ, (fromBlocks (pauli μ) 0 0 (-pauli μ)).IsHermitian := fun μ ↦
    (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg
  have hγγ := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul
  have hΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ).IsHermitian :=
    IsHermitian.fromBlocks isHermitian_zero (by simp) isHermitian_zero
  have hΓΓ : (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks 0 1 1 0 = 1 := by
    simp [fromBlocks_multiply, fromBlocks_one]
  have hanti : ∀ μ, (fromBlocks 0 1 1 0 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) *
      fromBlocks (pauli μ) 0 0 (-pauli μ) * fromBlocks 0 1 1 0 =
        -fromBlocks (pauli μ) 0 0 (-pauli μ) := fun μ ↦ by
    simp [fromBlocks_multiply, fromBlocks_neg]
  obtain ⟨G₀, hG₀, az, haz, hinv⟩ := exists_weightedRowNorm_levelZeroDirac_seam_inv_le (n := 2) _
    ![6, 6 * √2, 6 * √2, 6] ρ hγ hγγ hρ standardWeights_pos L (L ^ 0) hLi (s := Fin 2 ⊕ Fin 2)
  have hr' : 0 < 1 - Real.exp (-(az / 6)) := by
    have := Real.exp_lt_one_iff.2 (by linarith : -(az / 6) < 0)
    linarith
  refine ⟨az / 2, by positivity, 2 * (Real.exp az * (2 / (1 - Real.exp (-(az / 6)))) ^ 3 * G₀),
    by positivity, fun γd hγd t N' _ m hm0 y α ↦ ?_⟩
  intro β F
  have hF : F = chamberDirac (torusCast (L ^ 0 * (L * N')))
      (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) ![6, 6 * √2, 6 * √2, 6] ρ
      (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
      (fun b ↦ Circle.exp (CubicalCochain.seam (n := fun _ ↦ L ^ 0 * (L * N')) α
        ⟨b.site + fun _ ↦ (((t 0 + L ^ 0 * t 1 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N'))), b.dirs⟩)) +
      (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMean (s := Fin 2 ⊕ Fin 2)
        (fun v ↦ torusCoarse L N' (β v + fun _ ↦ (((t 1 : ℕ) : ℤ) : ZMod (L * N')))) 1 +
      ((y : ℂ) * I) • (1 ⊗ₖ fromBlocks 0 1 1 0) := by
    simp only [F, blockMeanUnits_one_eq_blockMean]
    rw [chamberDiracC_coe]
  obtain ⟨hU, hrow⟩ := hinv _ hΓ hΓΓ hanti N' (t 0) (t 1) m hm0 y α
  rw [hF]
  refine ⟨hU, (mul_le_mul_of_nonneg_left (weightedRowNorm_blockMajorant_torusCoarse_le
    (c := G₀ * (1 + |y|)⁻¹)
    (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦ x.1.1)
    (fun x : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ↦ x.1.1)
    (fun _ ↦ (((t 0 : ℕ) : ℤ) : ZMod (L ^ 0 * (L * N')))) haz hγd _ ?_)
    (by norm_num : (0 : ℝ) ≤ 2)).trans (le_of_eq (by ring))⟩
  rw [show az / ((L ^ 0 : ℕ) : ℝ) = az by simp]
  exact hrow

/-- **FBM1's zero-row constants exist** (eq:zero-row-bounds, QED3.tex 31a47c5 l.7146–7161, at
every unitary character of l.6427–6430): for `0 < ρ`, `1 < L` and a Hölder exponent `0 < αh < 1`
there are `γ₀ > 0` and `a₀ ≥ 0` such that every rate `γd ≤ γ₀` and constant `a' ≥ a₀` are a
zero-row constant at every translation `t` of the blocks, uniformly in the character
(`exists_zeroRowBounds_levelZero`, `exists_zeroRowBounds_pos_level` in the component norm,
`weightedRowNorm_blockNorm_piEuclidean_le_two_mul`). The kernel row norm at level zero is that of
the kernel `48 F_y(0)⁻¹` of the chamber measure (l.6433–6437, l.6450–6452), at most `48 N_γ`
(`Matrix.weightedRowNorm_blockNorm_comp_symm_smul_le`): `a₀` is `48` times the level-zero
constant (and at least the depth constant), enlarged before any choice of `M`. -/
theorem exists_isZeroRowConstant (hρ : 0 < ρ) (L : ℕ) [NeZero L] (hL1 : 1 < L) {αh : ℝ}
    (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ a₀ : ℝ, 0 ≤ a₀ ∧ ∀ γd : ℝ, γd ≤ γ₀ → ∀ a' : ℝ, a₀ ≤ a' →
      ∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t := by
  obtain ⟨γ₁, hγ₁, a₁, ha₁, Z₁⟩ := exists_zeroRowBounds_levelZero ρ hρ L hL1
  obtain ⟨γ₂, hγ₂, a₂, ha₂, Z₂⟩ := exists_zeroRowBounds_pos_level ρ hρ L hL1 hαh0 hαh1
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, max (48 * a₁) a₂, le_max_of_le_left (by positivity),
    fun γd hγd a' ha' t ↦ ⟨fun N' _ m hm0 y α ↦ ?_, fun N' k₀ _ hk₀ m hm0 hm1 α ↦ ?_⟩⟩
  · obtain ⟨hU, hN⟩ := Z₁ γd (hγd.trans (min_le_left _ _)) t N' m hm0 y α
    have h48 : 48 * a₁ ≤ a' := (le_max_left _ _).trans ha'
    have hy : 0 ≤ (1 + |y|)⁻¹ := by positivity
    have hE₁ := (weightedRowNorm_blockNorm_piEuclidean_le_two_mul _ _ _ _).trans hN
    refine ⟨hU, hE₁.trans (mul_le_mul_of_nonneg_right (by linarith only [h48, ha₁]) hy),
      (weightedRowNorm_blockNorm_comp_symm_smul_le _ _ _ (48 : ℂ) _).trans ?_⟩
    rw [Complex.norm_ofNat]
    calc _ ≤ 48 * (a₁ * (1 + |y|)⁻¹) := mul_le_mul_of_nonneg_left hE₁ (by norm_num)
      _ = 48 * a₁ * (1 + |y|)⁻¹ := by ring
      _ ≤ a' * (1 + |y|)⁻¹ := mul_le_mul_of_nonneg_right h48 hy
  · have h2 : a₂ ≤ a' := (le_max_right _ _).trans ha'
    obtain ⟨hy, hinf⟩ := Z₂ γd (hγd.trans (min_le_right _ _)) t N' k₀ hk₀ m hm0 hm1 α
    exact ⟨fun y ↦ ⟨(hy y).1,
      (weightedRowNorm_blockNorm_piEuclidean_le_two_mul _ _ _ _).trans ((hy y).2.1.trans h2),
      fun Q _ fst snd hs ↦ (weightedRowNorm_blockNorm_piEuclidean_le_two_mul _ _ _ _).trans
        (((hy y).2.2 Q fst snd hs).trans h2)⟩,
      ⟨hinf.1, (weightedRowNorm_blockNorm_piEuclidean_le_two_mul _ _ _ _).trans (hinf.2.1.trans h2),
      fun Q _ fst snd hs ↦ (weightedRowNorm_blockNorm_piEuclidean_le_two_mul _ _ _ _).trans
        ((hinf.2.2 Q fst snd hs).trans h2)⟩⟩

end ZeroRowConstant

end AffineSignedPerm
