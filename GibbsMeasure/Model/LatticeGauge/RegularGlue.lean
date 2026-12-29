/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction

/-!
# Gluing regular decompositions along a read cover

The regularity conditions (i)–(iii) of T. Bałaban, CMP 109 (1987), (1.11)–(1.14), on a set of
sites `Ξ` (`IsRegularDecomposition`) are a conjunction of **reads**, each determined by the
decomposition `(U, A′, 𝐔, 𝐉)` on a finite set of links, its **read set**:

* `U l ∈ G`, for every link `l`: `U` at `l`;
* `A′ l ∈ 𝔤^c`, `𝐔 l = exp (i ξ A′ l) U l`, `|A′ l| < α₁`, `𝐉 l ∈ 𝔤^c`, `|𝐉 l| < γ₀`, for the
  links `l` meeting `Ξ`: the four components at `l`;
* the plaquette clauses of (i) and (iii), for the plaquettes `p` on `Ξ`: `U` and `𝐔` on the four
  boundary links `p.links e`;
* the cube gauge of (i), for the boxes `latticeBox e x₀ s ⊆ Ξ` with `s ≤ side`: `U` on the links
  meeting the box (the witness gauge and potential are kept);
* the covariant gradient of (ii), for the gradient cells on `Ξ` at `l` in the direction `ν`: `U` at
  `⟨l.site, ν⟩` and `A′` at `l` and `⟨l.site + e ν, l.dir⟩`.

Main results:

* `IsRegularDecompositionOn.mono` (every box policy), `IsRegularDecomposition.mono`: monotonicity
  in the domain, the cube side and the constants.
* `IsRegularDecomposition.of_read_cover`: a decomposition satisfies (i)–(iii) on `Ξ`, with any
  constants above those of a family of pieces, if every read of `Ξ` is a read of the domain of one
  piece and the decomposition agrees with that piece on the read set.
* `IsRegularDecomposition.glue_of_read_cover`: the decomposition glued from the pieces along an
  owner map of the links. A read owned by one piece is covered by that piece; a read mixed by the
  owner map is covered by a collar piece agreeing with the glued data on its read set. The
  constants are any upper bounds of those of the pieces, in particular their maxima.
* `plaquetteHolonomy_piecewise_bottom` and `not_plaquettesNearOne_piecewise_bottom`: the collar
  condition cannot be dropped. The flat field `1` and a pure gauge of it have trivial holonomy on
  every plaquette, while their cut along one link has holonomy any prescribed `z`, so the cut leaves
  the plaquette clause at every radius up to `‖z - 1‖`.

[CA] Lemma 9.1 (`9.1:lem-glued-minimisers`, III:2335–2357) asserts the regularity of the glued
base on the whole domain with the maximum of the patch radii (9.1:eq-glued-minimisers-5) from its
regularity on three regions; without the read cover the inference is false (the last item; for the
Hölder member of [CA]'s class the maximum is wrong by the sharp factor `2 ^ (1 - β)`,
`HolderOnWith.union_of_between`, `holderOnWith_union_sharp`). `glue_of_read_cover` is the repaired
step; the construction of the collar data on the actual cuts of [CA] is not formalized here.
-/

@[expose] public section

open Complex

namespace LatticeGauge

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {e : ι → X}

section Read

omit [Fintype ι] in
/-- A group homomorphism maps plaquette holonomies to plaquette holonomies. -/
theorem map_plaquetteHolonomy {G H : Type*} [Group G] [Group H] (f : G →* H)
    (V : LatticeLink X ι → G) (p : LatticePlaquette X ι) :
    f (plaquetteHolonomy e V p) = plaquetteHolonomy e (f ∘ V) p := by
  simp [plaquetteHolonomy, squareHolonomy]

omit [LinearOrder ι] in
/-- The current at `l` reads the field on the links of the staples through `l` only. -/
theorem current_congr_of_staples (proj : A →L[ℂ] A) (ξ : ℝ) {U U' : LatticeLink X ι → unitary A}
    {l : LatticeLink X ι}
    (h : ∀ ν b, ∀ m ∈ pathLinks e l.site (stapleWord l.dir ν b), U m = U' m) :
    current e proj ξ U l = current e proj ξ U' l := by
  unfold current
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  rw [pathHolonomy_congr (h ν b)]

/-- **The regularity class of a domain sequence from a read cover** (CMP 99 (1985), 75,
(1.7)–(1.9), with the current of CMP 109 (1.8)): a field is in `𝔘_K({Ω_j}, α₀')` on a region `Y`
if, for every `j ≤ K`, every plaquette meeting `Y` and `Ω_j` (all those meeting `Y` at `j = 0`)
is a plaquette meeting the region `Y'_k` and `Ω'_k j` of a piece `U k ∈ 𝔘_K({Ω'_k j}, α₀ k)` on
`Y'_k` agreeing with the field on its boundary links, and every link meeting `Y` and `Ω_j` is
such a link for a piece agreeing with the field on the staples through the link, `α₀ k ≤ α₀'`
(`mem_domainRegularSet_of_forall`; a piece's bound at its layer `j' ≥ j` is below its bound at
`j`). This is the current hypothesis of the layer lemma of [CA] (III:2320–2326) on a glued
base. -/
theorem mem_domainRegularSet_of_read_cover [DecidableEq X] {κ : Type*} (proj : A →L[ℂ] A)
    {L K : ℕ} (hL : 1 ≤ L) {Ω : ℕ → Finset X} {Y : Set X} {Ω' : κ → ℕ → Finset X}
    {Y' : κ → Set X} {α₀ : κ → ℝ} {α₀' : ℝ} (hα₀ : ∀ k, α₀ k ≤ α₀')
    {U : κ → LatticeLink X ι → unitary A}
    (hreg : ∀ k, U k ∈ domainRegularSet e
        (current e proj 1) L (fun _ ↦ α₀ k) (fun _ ↦ α₀ k) (Ω' k) K (Y' k))
    {U₀ : LatticeLink X ι → unitary A}
    (hplaq : ∀ j ≤ K, ∀ p : LatticePlaquette X ι, p.Meets e Y →
      (j = 0 ∨ p.Meets e (Ω j : Set X)) → ∃ k, p.Meets e (Y' k) ∧
        (j = 0 ∨ p.Meets e (Ω' k j : Set X)) ∧ ∀ l ∈ p.links e, U₀ l = U k l)
    (hcur : ∀ j ≤ K, ∀ l : LatticeLink X ι, l.Meets e Y →
      (j = 0 ∨ l.Meets e (Ω j : Set X)) → ∃ k, l.Meets e (Y' k) ∧
        (j = 0 ∨ l.Meets e (Ω' k j : Set X)) ∧
        ∀ ν b, ∀ m ∈ pathLinks e l.site (stapleWord l.dir ν b), U₀ m = U k m) :
    U₀ ∈ domainRegularSet e (current e proj 1) L (fun _ ↦ α₀') (fun _ ↦ α₀') Ω K Y := by
  have hL0 : 0 < L := hL
  refine mem_domainRegularSet_of_forall fun j hj ↦
    ⟨fun p hpY hpj ↦ ?_, fun l hlY hlj ↦ ?_⟩
  · obtain ⟨k, hkY, hkj, hpl⟩ := hplaq j hj p hpY hpj
    have hm : j ≤ plaquetteLayer e K (Ω' k) p := by
      rcases hkj with rfl | hkj
      · exact Nat.zero_le _
      · exact le_plaquetteLayer_of_mem e hj hkj
    have h₁ := (hreg k).1 p hkY
    have hs := pow_pos (levelSpacing_pos hL0 (plaquetteLayer e K (Ω' k) p)) 2
    have hpos : 0 ≤ α₀ k := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) hs
      linarith [norm_nonneg (((plaquetteHolonomy e (U k) p : unitary A) : A) - 1)]
    rw [plaquetteHolonomy_congr_of_links (V' := U k) hpl]
    exact (h₁.trans_le (antitone_const_mul_levelSpacing_pow hL hpos 2 hm)).trans_le
      (mul_le_mul_of_nonneg_right (hα₀ k) (sq_nonneg _))
  · obtain ⟨k, hkY, hkj, hcl⟩ := hcur j hj l hlY hlj
    have hm : j ≤ linkLayer e K (Ω' k) l := by
      rcases hkj with rfl | hkj
      · exact Nat.zero_le _
      · exact le_linkLayer_of_mem e hj hkj
    have h₁ := (hreg k).2 l hkY
    have hs := pow_pos (levelSpacing_pos hL0 (linkLayer e K (Ω' k) l)) 3
    have hpos : 0 ≤ α₀ k := by
      by_contra hneg
      have := mul_neg_of_neg_of_pos (not_le.1 hneg) hs
      linarith [norm_nonneg (current e proj 1 (U k) l)]
    rw [current_congr_of_staples proj _ hcl]
    exact (h₁.trans_le (antitone_const_mul_levelSpacing_pow hL hpos 3 hm)).trans_le
      (mul_le_mul_of_nonneg_right (hα₀ k) (pow_nonneg (levelSpacing_nonneg L j) 3))

variable {G : Subgroup (unitary A)} {hG : IsClosed (G : Set (unitary A))} {ξ : ℝ}

/-- **Regular decompositions are monotone** in the domain (restriction to a smaller set of
sites), in the cube side and in the constants, at every box policy `B`. -/
theorem IsRegularDecompositionOn.mono {B : X → ℕ → LatticeLink X ι → Prop} {Ξ Ξ' : Set X}
    {α₀ α₁ γ₀ b α₀' α₁' γ₀' b' : ℝ}
    {side side' : ℕ} {U : LatticeLink X ι → unitary A} {A' : LatticeLink X ι → A}
    {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (h : IsRegularDecompositionOn e B G hG Ξ ξ α₀ α₁ γ₀ side b U A' P) (hΞ : Ξ' ⊆ Ξ)
    (hα₀ : α₀ ≤ α₀') (hα₁ : α₁ ≤ α₁') (hγ₀ : γ₀ ≤ γ₀') (hside : side' ≤ side) (hb : b ≤ b') :
    IsRegularDecompositionOn e B G hG Ξ' ξ α₀' α₁' γ₀' side' b' U A' P := by
  obtain ⟨hU, hdec, ⟨h11, h12⟩, ⟨h13a, h13b⟩, h14, hJ⟩ := h
  have hc : α₀ * ξ ^ 2 ≤ α₀' * ξ ^ 2 := by gcongr
  refine ⟨hU, fun l hl ↦ hdec l (hl.mono hΞ),
    ⟨fun p hp ↦ (h11 p (hp.mono hΞ)).trans_le hc, fun x₀ s hs hsub ↦ ?_⟩,
    ⟨fun l hl ↦ (h13a l (hl.mono hΞ)).trans_le hα₁,
      fun l ν hl ↦ (h13b l ν (hl.mono hΞ)).trans_le hα₁⟩,
    fun p hp ↦ (h14 p (hp.mono hΞ)).trans_le hc,
    fun l hl ↦ ⟨(hJ l (hl.mono hΞ)).1, (hJ l (hl.mono hΞ)).2.trans_le hγ₀⟩⟩
  obtain ⟨v, Y, hv, hY, hgrad⟩ := h12 x₀ s (hs.trans hside) (hsub.trans hΞ)
  exact ⟨v, Y, hv, fun l hl ↦ ⟨(hY l hl).1, (hY l hl).2.1.trans_le hb, (hY l hl).2.2⟩,
    fun l ν hl ↦ (hgrad l ν hl).trans_le hb⟩

/-- **Regular decompositions are monotone** in the domain (restriction to a smaller set of
sites), in the cube side and in the constants (`IsRegularDecompositionOn.mono` at Bałaban's box
policy). -/
theorem IsRegularDecomposition.mono {Ξ Ξ' : Set X} {α₀ α₁ γ₀ b α₀' α₁' γ₀' b' : ℝ}
    {side side' : ℕ} {U : LatticeLink X ι → unitary A} {A' : LatticeLink X ι → A}
    {P : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (h : IsRegularDecomposition e G hG Ξ ξ α₀ α₁ γ₀ side b U A' P) (hΞ : Ξ' ⊆ Ξ)
    (hα₀ : α₀ ≤ α₀') (hα₁ : α₁ ≤ α₁') (hγ₀ : γ₀ ≤ γ₀') (hside : side' ≤ side) (hb : b ≤ b') :
    IsRegularDecomposition e G hG Ξ' ξ α₀' α₁' γ₀' side' b' U A' P :=
  IsRegularDecompositionOn.mono h hΞ hα₀ hα₁ hγ₀ hside hb

/-- **Regularity from a read cover.** Let the pieces `(U k, A′ k, P k)` satisfy (i)–(iii) on the
domains `Ξ' k`, with the constants `α₀ k`, `α₁ k`, `γ₀ k`, cube side `side k` and gauge bound
`b k`. A `G`-valued decomposition `(U₀, A₀, P₀)` satisfies (i)–(iii) on `Ξ`, with any constants
above those of the pieces, if every read of `Ξ` is a read of the domain of one piece and the
decomposition agrees with that piece on the read set. -/
theorem IsRegularDecomposition.of_read_cover [DecidableEq X] {κ : Type*} {Ξ : Set X}
    {Ξ' : κ → Set X} {α₀ α₁ γ₀ b : κ → ℝ} {side : κ → ℕ} {U : κ → LatticeLink X ι → unitary A}
    {A' : κ → LatticeLink X ι → A} {P : κ → (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (hreg : ∀ k, IsRegularDecomposition e G hG (Ξ' k) ξ (α₀ k) (α₁ k) (γ₀ k) (side k) (b k)
      (U k) (A' k) (P k))
    {α₀' α₁' γ₀' b' : ℝ} {side' : ℕ} (hα₀ : ∀ k, α₀ k ≤ α₀') (hα₁ : ∀ k, α₁ k ≤ α₁')
    (hγ₀ : ∀ k, γ₀ k ≤ γ₀') (hside : ∀ k, side' ≤ side k) (hb : ∀ k, b k ≤ b')
    {U₀ : LatticeLink X ι → unitary A} {A₀ : LatticeLink X ι → A}
    {P₀ : (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)} (hU : ∀ l, U₀ l ∈ G)
    (hlink : ∀ l, l.Meets e Ξ → ∃ k, l.Meets e (Ξ' k) ∧ U₀ l = U k l ∧ A₀ l = A' k l ∧
      P₀.1 l = (P k).1 l ∧ P₀.2 l = (P k).2 l)
    (hplaq : ∀ p : LatticePlaquette X ι, p.IsOn e Ξ → ∃ k, p.IsOn e (Ξ' k) ∧
      ∀ l ∈ p.links e, U₀ l = U k l ∧ P₀.1 l = (P k).1 l)
    (hbox : ∀ x₀ s, s ≤ side' → latticeBox e x₀ s ⊆ Ξ → ∃ k, latticeBox e x₀ s ⊆ Ξ' k ∧
      ∀ l, l.Meets e (latticeBox e x₀ s) → U₀ l = U k l)
    (hcell : ∀ l ν, GradCellOn e Ξ l ν → ∃ k, GradCellOn e (Ξ' k) l ν ∧
      U₀ ⟨l.site, ν⟩ = U k ⟨l.site, ν⟩ ∧ A₀ l = A' k l ∧
      A₀ ⟨l.site + e ν, l.dir⟩ = A' k ⟨l.site + e ν, l.dir⟩) :
    IsRegularDecomposition e G hG Ξ ξ α₀' α₁' γ₀' side' b' U₀ A₀ P₀ := by
  have hc (k : κ) : α₀ k * ξ ^ 2 ≤ α₀' * ξ ^ 2 := by gcongr; exact hα₀ k
  refine ⟨hU, fun l hl ↦ ?_, ⟨fun p hp ↦ ?_, fun x₀ s hs hsub ↦ ?_⟩,
    ⟨fun l hl ↦ ?_, fun l ν hl ↦ ?_⟩, fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · obtain ⟨k, hk, hU, hA, hP₁, -⟩ := hlink l hl
    obtain ⟨-, hdec, -, -, -, -⟩ := hreg k
    obtain ⟨hA𝔤, hP⟩ := hdec l hk
    refine ⟨by rw [hA]; exact hA𝔤, ?_⟩
    rw [hP₁, hP]
    simp only [twistedField, hU, hA]
  · obtain ⟨k, hk, hpl⟩ := hplaq p hp
    obtain ⟨-, -, ⟨h11, -⟩, -, -, -⟩ := hreg k
    rw [plaquetteHolonomy_congr_of_links (V' := Unitary.toUnits ∘ U k) fun l hl ↦ by
      simp [(hpl l hl).1]]
    exact (h11 p hk).trans_le (hc k)
  · obtain ⟨k, hk, hbU⟩ := hbox x₀ s hs hsub
    obtain ⟨-, -, ⟨-, h12⟩, -, -, -⟩ := hreg k
    obtain ⟨u, Y, hu, hY, hgrad⟩ := h12 x₀ s (hs.trans (hside k)) hk
    refine ⟨u, Y, hu, fun l hl ↦ ?_, fun l ν hl ↦ (hgrad l ν hl).trans_le (hb k)⟩
    have hgt : gaugeTransform LatticeLink.site (LatticeLink.target e) u U₀ l =
        gaugeTransform LatticeLink.site (LatticeLink.target e) u (U k) l := by
      simp only [gaugeTransform_apply, hbU l hl]
    exact ⟨hgt.trans (hY l hl).1, (hY l hl).2.1.trans_le (hb k), (hY l hl).2.2⟩
  · obtain ⟨k, hk, -, hA, -⟩ := hlink l hl
    obtain ⟨-, -, -, ⟨h13a, -⟩, -, -⟩ := hreg k
    rw [hA]
    exact (h13a l hk).trans_le (hα₁ k)
  · obtain ⟨k, hk, hU, hA, hA'⟩ := hcell l ν hl
    obtain ⟨-, -, -, ⟨-, h13b⟩, -, -⟩ := hreg k
    have hcg : covariantGrad e ξ U₀ A₀ ν l = covariantGrad e ξ (U k) (A' k) ν l := by
      simp only [covariantGrad_apply, hU, hA, hA']
    rw [hcg]
    exact (h13b l ν hk).trans_le (hα₁ k)
  · obtain ⟨k, hk, hpl⟩ := hplaq p hp
    obtain ⟨-, -, -, -, h14, -⟩ := hreg k
    rw [plaquetteHolonomy_congr_of_links (V' := (P k).1) fun l hl ↦ (hpl l hl).2]
    exact (h14 p hk).trans_le (hc k)
  · obtain ⟨k, hk, -, -, -, hP₂⟩ := hlink l hl
    obtain ⟨-, -, -, -, -, hJ⟩ := hreg k
    rw [hP₂]
    exact ⟨(hJ l hk).1, (hJ l hk).2.trans_le (hγ₀ k)⟩

/-- **Gluing regular decompositions along an owner map** (rs19 §4.2, (G1)–(G3)). Let the pieces
satisfy (i)–(iii) on the domains `Ξ' k` and let `o` assign each link to a piece. The glued
decomposition, taking at each link the data of its owner, satisfies (i)–(iii) on `Ξ` with any
constants above those of the pieces if every link meeting `Ξ` meets the domain of its owner, and
every plaquette, box and gradient cell of `Ξ` is one of the domain of a piece agreeing with the
glued data on its read set: the owner, if it owns the whole read set, and otherwise a collar piece
for the read mixed by `o`. -/
theorem IsRegularDecomposition.glue_of_read_cover [DecidableEq X] {κ : Type*} {Ξ : Set X}
    {Ξ' : κ → Set X} {α₀ α₁ γ₀ b : κ → ℝ} {side : κ → ℕ} {U : κ → LatticeLink X ι → unitary A}
    {A' : κ → LatticeLink X ι → A} {P : κ → (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (hreg : ∀ k, IsRegularDecomposition e G hG (Ξ' k) ξ (α₀ k) (α₁ k) (γ₀ k) (side k) (b k)
      (U k) (A' k) (P k))
    {α₀' α₁' γ₀' b' : ℝ} {side' : ℕ} (hα₀ : ∀ k, α₀ k ≤ α₀') (hα₁ : ∀ k, α₁ k ≤ α₁')
    (hγ₀ : ∀ k, γ₀ k ≤ γ₀') (hside : ∀ k, side' ≤ side k) (hb : ∀ k, b k ≤ b')
    (o : LatticeLink X ι → κ)
    (hlink : ∀ l : LatticeLink X ι, l.Meets e Ξ → l.Meets e (Ξ' (o l)))
    (hplaq : ∀ p : LatticePlaquette X ι, p.IsOn e Ξ → ∃ k, p.IsOn e (Ξ' k) ∧
      ∀ l ∈ p.links e, U (o l) l = U k l ∧ (P (o l)).1 l = (P k).1 l)
    (hbox : ∀ x₀ s, s ≤ side' → latticeBox e x₀ s ⊆ Ξ → ∃ k, latticeBox e x₀ s ⊆ Ξ' k ∧
      ∀ l, l.Meets e (latticeBox e x₀ s) → U (o l) l = U k l)
    (hcell : ∀ l ν, GradCellOn e Ξ l ν → ∃ k, GradCellOn e (Ξ' k) l ν ∧
      U (o ⟨l.site, ν⟩) ⟨l.site, ν⟩ = U k ⟨l.site, ν⟩ ∧ A' (o l) l = A' k l ∧
      A' (o ⟨l.site + e ν, l.dir⟩) ⟨l.site + e ν, l.dir⟩ = A' k ⟨l.site + e ν, l.dir⟩) :
    IsRegularDecomposition e G hG Ξ ξ α₀' α₁' γ₀' side' b' (fun l ↦ U (o l) l)
      (fun l ↦ A' (o l) l) (fun l ↦ (P (o l)).1 l, fun l ↦ (P (o l)).2 l) :=
  of_read_cover hreg hα₀ hα₁ hγ₀ hside hb (fun l ↦ by obtain ⟨hU, -⟩ := hreg (o l); exact hU l)
    (fun l hl ↦ ⟨o l, hlink l hl, rfl, rfl, rfl, rfl⟩) hplaq hbox hcell

/-- **The glued decomposition with the maxima of the constants** of finitely many pieces and the
least cube side: on the read cover, the maximum of the patch radii (the radius
`𝔯₁ = max {𝔯′_{Ξ₂}, B₃ ε₁, a_reg}` of [CA] (9.1:eq-glued-minimisers-5)) is a radius of the glued
base for conditions (i)–(iii). -/
theorem IsRegularDecomposition.glue_of_read_cover_sup' [DecidableEq X] {κ : Type*} [Fintype κ]
    [Nonempty κ] {Ξ : Set X} {Ξ' : κ → Set X} {α₀ α₁ γ₀ b : κ → ℝ} {side : κ → ℕ}
    {U : κ → LatticeLink X ι → unitary A} {A' : κ → LatticeLink X ι → A}
    {P : κ → (LatticeLink X ι → Aˣ) × (LatticeLink X ι → A)}
    (hreg : ∀ k, IsRegularDecomposition e G hG (Ξ' k) ξ (α₀ k) (α₁ k) (γ₀ k) (side k) (b k)
      (U k) (A' k) (P k))
    (o : LatticeLink X ι → κ)
    (hlink : ∀ l : LatticeLink X ι, l.Meets e Ξ → l.Meets e (Ξ' (o l)))
    (hplaq : ∀ p : LatticePlaquette X ι, p.IsOn e Ξ → ∃ k, p.IsOn e (Ξ' k) ∧
      ∀ l ∈ p.links e, U (o l) l = U k l ∧ (P (o l)).1 l = (P k).1 l)
    (hbox : ∀ x₀ s, s ≤ Finset.univ.inf' Finset.univ_nonempty side →
      latticeBox e x₀ s ⊆ Ξ → ∃ k, latticeBox e x₀ s ⊆ Ξ' k ∧
      ∀ l, l.Meets e (latticeBox e x₀ s) → U (o l) l = U k l)
    (hcell : ∀ l ν, GradCellOn e Ξ l ν → ∃ k, GradCellOn e (Ξ' k) l ν ∧
      U (o ⟨l.site, ν⟩) ⟨l.site, ν⟩ = U k ⟨l.site, ν⟩ ∧ A' (o l) l = A' k l ∧
      A' (o ⟨l.site + e ν, l.dir⟩) ⟨l.site + e ν, l.dir⟩ = A' k ⟨l.site + e ν, l.dir⟩) :
    IsRegularDecomposition e G hG Ξ ξ (Finset.univ.sup' Finset.univ_nonempty α₀)
      (Finset.univ.sup' Finset.univ_nonempty α₁) (Finset.univ.sup' Finset.univ_nonempty γ₀)
      (Finset.univ.inf' Finset.univ_nonempty side) (Finset.univ.sup' Finset.univ_nonempty b)
      (fun l ↦ U (o l) l) (fun l ↦ A' (o l) l)
      (fun l ↦ (P (o l)).1 l, fun l ↦ (P (o l)).2 l) :=
  glue_of_read_cover hreg (fun k ↦ Finset.le_sup' α₀ (Finset.mem_univ k))
    (fun k ↦ Finset.le_sup' α₁ (Finset.mem_univ k)) (fun k ↦ Finset.le_sup' γ₀ (Finset.mem_univ k))
    (fun k ↦ Finset.inf'_le side (Finset.mem_univ k)) (fun k ↦ Finset.le_sup' b (Finset.mem_univ k))
    o hlink hplaq hbox hcell

end Read

section Cut

variable [DecidableEq X]

omit [Fintype ι] [DecidableEq X] in
/-- A pure gauge of the flat field is flat. -/
theorem plaquetteHolonomy_gaugeTransform_one {G : Type*} [Group G] (u : X → G)
    (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (gaugeTransform LatticeLink.site (LatticeLink.target e) u 1) p = 1 := by
  rw [plaquetteHolonomy_gaugeTransform]
  simp [plaquetteHolonomy, squareHolonomy]

omit [Fintype ι] in
/-- **An edgewise cut of two flat fields need not be flat** (rs19 (G11)). For a plaquette `p`
with `e p.dir1 ≠ 0` and `e p.dir2 ≠ 0` and any `z`, the cut taking the pure gauge
`gaugeTransform (Pi.mulSingle p.site z) 1` on the bottom link `⟨p.site, p.dir1⟩` and the flat field
`1` on the other links has holonomy `z` on `p`. Both pieces are flat
(`plaquetteHolonomy_gaugeTransform_one`). -/
theorem plaquetteHolonomy_piecewise_bottom {G : Type*} [Group G] (p : LatticePlaquette X ι)
    (h₁ : e p.dir1 ≠ 0) (h₂ : e p.dir2 ≠ 0) (z : G) :
    plaquetteHolonomy e (Set.piecewise {⟨p.site, p.dir1⟩}
      (gaugeTransform LatticeLink.site (LatticeLink.target e) (Pi.mulSingle p.site z) 1) 1) p =
      z := by
  have hne₁ : p.site + e p.dir1 ≠ p.site := fun h ↦ h₁ (by simpa using h)
  have hne₂ : p.site + e p.dir2 ≠ p.site := fun h ↦ h₂ (by simpa using h)
  have hd : p.dir2 ≠ p.dir1 := p.dir1_lt_dir2.ne'
  simp only [plaquetteHolonomy, squareHolonomy]
  rw [Set.piecewise_eq_of_mem _ _ _ (Set.mem_singleton _),
    Set.piecewise_eq_of_notMem _ _ _ (by simp [hd]),
    Set.piecewise_eq_of_notMem _ _ _ (by simp [hne₂]),
    Set.piecewise_eq_of_notMem _ _ _ (by simp [hd])]
  simp [hne₁]

omit [Fintype ι] in
/-- **The cut of two flat fields leaves the plaquette clause** at every radius up to `‖z - 1‖`,
although both pieces satisfy it at every positive radius (`plaquettesNearOne_one`,
`plaquettesNearOne_gaugeTransform_one`). The maximum of the radii of the pieces is not a radius
of the cut. -/
theorem not_plaquettesNearOne_piecewise_bottom {p : LatticePlaquette X ι} (h₁ : e p.dir1 ≠ 0)
    (h₂ : e p.dir2 ≠ 0) {Ξ : Set X} (hp : p.IsOn e Ξ) (z : unitary A) {c : ℝ}
    (hc : c ≤ ‖(z : A) - 1‖) :
    ¬PlaquettesNearOne e Ξ c (Unitary.toUnits ∘ Set.piecewise {⟨p.site, p.dir1⟩}
      (gaugeTransform LatticeLink.site (LatticeLink.target e) (Pi.mulSingle p.site z) 1) 1) := by
  intro h
  have hp' := h p hp
  rw [← map_plaquetteHolonomy, plaquetteHolonomy_piecewise_bottom p h₁ h₂ z] at hp'
  exact lt_irrefl _ (hp'.trans_le hc)

omit [Fintype ι] [DecidableEq X] in
/-- A pure gauge of the flat field satisfies the plaquette clause at every positive radius. -/
theorem plaquettesNearOne_gaugeTransform_one {Ξ : Set X} {c : ℝ} (hc : 0 < c)
    (u : X → unitary A) :
    PlaquettesNearOne e Ξ c
      (Unitary.toUnits ∘ gaugeTransform LatticeLink.site (LatticeLink.target e) u 1) := by
  intro p _
  rw [← map_plaquetteHolonomy, plaquetteHolonomy_gaugeTransform_one, map_one]
  simpa using hc

end Cut

end LatticeGauge
