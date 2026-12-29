/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepOutcomes
public import GibbsMeasure.Model.LatticeGauge.FaceExtension
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenterConst
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.RegularPair
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataLocality
public import GibbsMeasure.Mathlib.LinearAlgebra.Complex.RealForm
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.UnitaryTraceEqCard
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitary

/-!
# Bałaban's domains of the inductive class: the tower condition (iv)

T. Bałaban, CMP 109 (1987) 249, (1.10)–(1.16): the spaces `𝒰^c_j(X, α₀, α₁)` of the
inductive class are the regularity sets of conditions (i)–(iii) (`regularDomains`) cut down by
the tower condition (iv), which reads the axial minimisers `U_n(M′(𝐔))` on the **maximal** domain
sequence `X = Ω₀ ⊇ Ω₁ ⊇ ⋯` of `X`. On the carrier this is posed on the tower (`towerSize`,
`IsDomainSequence`), with the action on `Ω₀` (`domainWilsonAction`, CMP 102b (5)), never on the
whole torus (research note RS14: the whole-torus problem has inequivalent flat minima).

* **The maximal domains** (`maximalDomains`, witness `maximalDomains_univ`) and the maximal
  subsequences `{Ω₀, …, Ω_m}` (`maximalDomainsUpTo`), whose data read only the links meeting
  `X` (DATA-X, `mixedData_maximalDomainsUpTo_congr`, for `ϱ ≥ L`).
* **The minimisers on the domain** (`IsDomainMinimiser`, `…LargeField.DomainStep`, at `Ω₀` after
  `K` steps, the constant thresholds `ε₀` and Bałaban's `D⋆ ∂U`, CMP 102b (2)) and **in the axial
  gauge** (`IsDomainAxialMinimiser`, CMP 99a (1.15)–(1.19)), with the flat witnesses
  `isDomainMinimiser_one`, `isDomainAxialMinimiser_one`; a minimiser for the flat data
  is flat on the plaquettes contained in `Ω₀` (`plaquetteHolonomy_eq_one_of_isDomainMinimiser`),
  among them the plaquettes meeting `X̃^{-2}` (`corners_subset_cubeSites_of_meets`, used by
  `one_mem_balabanSet`).
* **The bounds (1.16)** (`TowerBounds`): plaquettes and the current `current` of `G^c` on the
  plaquettes and links meeting `X̃^{-2}`; they read only the links of the plaquettes contained in
  `Ω₀` (`domainLinks Ω₀`, the links read by the action on `Ω₀`), since `Ω₀` contains the closed
  star of `X̃^{-2}` (`towerBounds_congr`).
  The current at a link is bounded by the plaquettes through its site
  (`norm_current_le_of_meets`), and vanishes if they are trivial (`current_eq_zero_of_meets`).
* **The continuation of `U_m` to complex data** (`IsAxialContinuation`): analytic along the
  twist tube `{exp (i ξ B) U}` (`twistTube`, open and convex), equal on the links of the
  plaquettes contained in `Ω₀` (`domainLinks Ω₀`) to an axial minimiser at the real points. Two
  continuations agree under the uniqueness of the real axial minimiser on these links
  (`HasUniqueAxialMinimiser`, CMP 102b Theorem 1 localised, HT-C):
  `IsAxialContinuation.eqOn_domainLinks`, by the identity theorem from the real points.
* **The tower condition** (`TowerCondition`) at a decomposition `𝐔 = exp (i ξ A′) U`: (1.16)
  for **every** continuation at `A′` and **every** real axial minimiser for the data of `U`; and
  **Bałaban's spaces** `balabanSet` (the `SL(n, ℂ)`-orbits of the pairs with a decomposition
  satisfying (i)–(iii), `IsRegularDecomposition`, and (iv) for the same `U`, `A′`), as
  `ClassDomains`: `balabanDomains`. They lie in the regularity domains
  (`balabanSet_subset_regularDomains`).
* **The literal reading** (`balabanSet_eq_balabanSetWith`): with Bałaban's functions `Φ m U`
  (continuations) and HT-C, the every-continuation reading is (1.16) for `Φ`. Its hypotheses are
  consistent (`isAxialContinuation_one_of_empty`, on `X = ∅`); on a nonempty `X` they are CMP 102b
  Theorem 1 with CMP 99a Theorem 2, owed (HT-C, N1).
* **Witness** `one_mem_balabanSet`: the flat pair lies in Bałaban's spaces.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-! ### The maximal domains -/

section Maximal

variable {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}

/-- **The maximal domains of the whole torus are the whole torus** (witness: the maximal domain
sequence is not empty). -/
theorem maximalDomains_univ (n : ℕ) :
    maximalDomains L N M ϱ (univ : Finset (ι → ZMod (towerSize L N k))) n = univ := by
  ext z
  simp only [mem_univ, iff_true]
  induction n generalizing z with
  | zero => exact mem_univ z
  | succ n ih => exact mem_maximalDomains_succ.2 fun _ _ z' hz' ↦ absurd (ih z') hz'

/-- **A set without sites has no maximal domains** (for `ϱ ≥ 0`). -/
theorem notMem_maximalDomains_of_forall_notMem (hϱ : 0 ≤ ϱ)
    {X : Finset (ι → ZMod (towerSize L N k))} (hX : ∀ x, x ∉ X) :
    ∀ j y, y ∉ maximalDomains L N M ϱ X j
  | 0, y => hX y
  | j + 1, y => fun hy ↦ by
    have h := (mem_maximalDomains_succ.1 hy) y (fun _ ↦ rfl) y
      (notMem_maximalDomains_of_forall_notMem hϱ hX j y)
    rw [SimpleGraph.dist_self] at h
    have : (0 : ℝ) ≤ ϱ * L ^ j := by positivity
    push_cast at h
    linarith

end Maximal

/-! ### Locality of the bounds (1.16) -/

section Locality

variable {X A : Type*} [AddCommGroup X] [DecidableEq X] [CStarAlgebra A] {e : ι → X}

omit [Fintype ι] in
/-- **A staple through a link meeting `Y` lies on a plaquette meeting `Y`**, hence is read by the
action on any `Ξ` containing the closed star of `Y`: the links of the elementary loop from `x`
along `μ` then `ν ≠ μ` are links of a plaquette with corners `x` and `x + e μ`, one of which lies
in `Y`. -/
theorem pathLinks_stapleWord_subset_domainLinks {Y Ξ : Set X} (hY : closedStar e Y ⊆ Ξ) {x : X}
    {μ ν : ι} (hx : x ∈ Y ∨ x + e μ ∈ Y) (hμν : μ ≠ ν) (b : Bool) :
    ∀ l ∈ pathLinks e x (stapleWord μ ν b), l ∈ domainLinks e Ξ := by
  intro l hl
  cases b <;> rcases lt_or_gt_of_ne hμν with h | h <;>
    simp only [stapleWord, pathLinks, stepLink, stepTarget, List.mem_cons, List.not_mem_nil,
      or_false, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true] at hl
  · refine LatticePlaquette.links_subset_domainLinks hY (p := ⟨x - e ν, μ, ν, h⟩)
      (hx.elim (fun hx ↦ Or.inr (Or.inr (Or.inl (by simpa using hx))))
      fun hx ↦ Or.inr (Or.inr (Or.inr (by
        change x - e ν + e μ + e ν ∈ Y
        rw [show x - e ν + e μ + e ν = x + e μ by abel]
        exact hx)))) l ?_
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp
  · refine LatticePlaquette.links_subset_domainLinks hY (p := ⟨x - e ν, ν, μ, h⟩)
      (hx.elim (fun hx ↦ Or.inr (Or.inl (by simpa using hx)))
      fun hx ↦ Or.inr (Or.inr (Or.inr (by simpa using hx)))) l ?_
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp
  · refine LatticePlaquette.links_subset_domainLinks hY (p := ⟨x, μ, ν, h⟩)
      (hx.elim Or.inl fun hx ↦ Or.inr (Or.inl hx)) l ?_
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp
  · refine LatticePlaquette.links_subset_domainLinks hY (p := ⟨x, ν, μ, h⟩)
      (hx.elim Or.inl fun hx ↦ Or.inr (Or.inr (Or.inl hx))) l ?_
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp [LatticePlaquette.mem_links, LatticeLink.ext_iff] <;> abel_nf <;> simp

omit [LinearOrder ι] in
/-- **The current at a link meeting `Y` reads only the links of the plaquettes contained in `Ξ`**,
for `Ξ` containing the closed star of `Y`, for unitary and `G^c`-valued configurations alike. -/
theorem current_congr_of_meets [LinearOrder ι] {Γ : Type*} [Group Γ] [MulAction Γ A]
    (proj : A →L[ℂ] A) (ξ : ℝ) {Y Ξ : Set X} (hY : closedStar e Y ⊆ Ξ)
    {U U' : LatticeLink X ι → Γ} (h : ∀ l ∈ domainLinks e Ξ, U l = U' l)
    {l : LatticeLink X ι} (hl : l.Meets e Y) :
    current e proj ξ U l = current e proj ξ U' l := by
  unfold current
  congr 1
  refine Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hν : l.dir = ν
  · subst hν
    rw [pathHolonomy_stapleWord_self e U, pathHolonomy_stapleWord_self e U']
  · rw [pathHolonomy_congr fun l' hl' ↦
      h l' (pathLinks_stapleWord_subset_domainLinks hY hl hν b l' hl')]

omit [Fintype ι] in
/-- **The plaquettes meeting `Y` read only the links of the plaquettes contained in `Ξ`**, for `Ξ`
containing the closed star of `Y`. -/
theorem plaquetteHolonomy_congr_of_meets_subset {G : Type*} [Group G] {Ξ Y : Set X}
    (hY : closedStar e Y ⊆ Ξ) {U U' : LatticeLink X ι → G} (h : ∀ l ∈ domainLinks e Ξ, U l = U' l)
    {p : LatticePlaquette X ι} (hp : p.Meets e Y) :
    plaquetteHolonomy e U p = plaquetteHolonomy e U' p :=
  plaquetteHolonomy_congr_of_links fun l hl ↦
    h l (LatticePlaquette.links_subset_domainLinks hY hp l hl)

omit [Fintype ι] [DecidableEq X] in
/-- **The squares through a link meeting `Ξ` are trivial** for a field whose plaquettes meeting
`Ξ` are trivial: the squares at `x` and `x - e ν` spanned by `μ` and `ν ≠ μ` have the corners `x`
and `x + e μ`. -/
theorem squareHolonomy_eq_one_of_meets {G : Type*} [Group G] {Ξ : Set X}
    {W : LatticeLink X ι → G} (hW : ∀ p : LatticePlaquette X ι, p.Meets e Ξ →
      plaquetteHolonomy e W p = 1) {x : X} {μ ν : ι} (hx : x ∈ Ξ ∨ x + e μ ∈ Ξ) (hμν : μ ≠ ν) :
    squareHolonomy e W x μ ν = 1 ∧ squareHolonomy e W (x - e ν) μ ν = 1 := by
  rcases lt_or_gt_of_ne hμν with h | h
  · refine ⟨hW ⟨x, μ, ν, h⟩ (hx.elim Or.inl fun hx ↦ Or.inr (Or.inl hx)),
      hW ⟨x - e ν, μ, ν, h⟩ (hx.elim (fun hx ↦ Or.inr (Or.inr (Or.inl (by simpa using hx))))
        fun hx ↦ Or.inr (Or.inr (Or.inr (by
          change x - e ν + e μ + e ν ∈ Ξ
          rw [show x - e ν + e μ + e ν = x + e μ by abel]
          exact hx))))⟩
  · have h₁ := hW ⟨x, ν, μ, h⟩ (hx.elim Or.inl fun hx ↦ Or.inr (Or.inr (Or.inl hx)))
    have h₂ := hW ⟨x - e ν, ν, μ, h⟩ (hx.elim (fun hx ↦ Or.inr (Or.inl (by simpa using hx)))
      fun hx ↦ Or.inr (Or.inr (Or.inr (by simpa using hx))))
    rw [squareHolonomy_swap e W x ν μ, squareHolonomy_swap e W (x - e ν) ν μ, inv_eq_one,
      inv_eq_one]
    exact ⟨h₁, h₂⟩

omit [DecidableEq X] in
/-- **The current vanishes at a link meeting `Ξ`** for a field whose plaquettes meeting `Ξ` are
trivial: its staples are conjugates of trivial squares. -/
theorem current_eq_zero_of_meets {Γ : Type*} [Group Γ] [MulAction Γ A] (proj : A →L[ℂ] A)
    (ξ : ℝ) {Ξ : Set X} {W : LatticeLink X ι → Γ} (hW : ∀ p : LatticePlaquette X ι, p.Meets e Ξ →
      plaquetteHolonomy e W p = 1) {l : LatticeLink X ι} (hl : l.Meets e Ξ) :
    current e proj ξ W l = 0 := by
  have hs (ν : ι) (b : Bool) : pathHolonomy e W l.site (stapleWord l.dir ν b) = 1 := by
    by_cases hν : l.dir = ν
    · subst hν
      exact pathHolonomy_stapleWord_self e W _ _ b
    · obtain ⟨h₁, h₂⟩ := squareHolonomy_eq_one_of_meets hW hl hν
      obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e W l.site l.dir ν
      cases b
      · rw [hf, h₂, inv_one, mul_one, inv_mul_cancel]
      · rw [ht, h₁]
  simp [current, hs, unitsImPart]

omit [DecidableEq X] in
variable (e) in
/-- **The current is bounded by the plaquettes through its link**: if the plaquettes with both
end points of `l` as corners are within `δ` of `1`, then `‖J_ξ(W)(l)‖ ≤ ξ⁻³ |ι| · 2 ‖π‖ δ` (the
staples of `l` are conjugates of such plaquettes or of their inverses, `pathHolonomy_stapleWord`,
and `‖Im w‖ ≤ ‖w - 1‖` for a unitary `w`). -/
theorem norm_current_le_of_meets (proj : A →L[ℂ] A) {ξ δ : ℝ} (hξ : 0 < ξ) (hδ : 0 ≤ δ)
    (W : LatticeLink X ι → unitary A) (l : LatticeLink X ι)
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e {l.site} → p.Meets e {l.site + e l.dir} →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) :
    ‖current e proj ξ W l‖ ≤ (ξ ^ 3)⁻¹ * (Fintype.card ι * (2 * (‖proj‖ * δ))) := by
  have hst (ν : ι) (b : Bool) :
      ‖((pathHolonomy e W l.site (stapleWord l.dir ν b) : unitary A) : A) - 1‖ ≤ δ := by
    have hsq (y : X) (hy : y = l.site ∨ y = l.site - e ν) :
        ‖((squareHolonomy e W y l.dir ν : unitary A) : A) - 1‖ ≤ δ := by
      have hm (p : LatticePlaquette X ι) (hp : p.site = y)
          (h : p.dir1 = ν ∨ p.dir2 = ν) : p.Meets e {l.site} := by
        rcases hy with rfl | rfl
        · exact Or.inl (Set.mem_singleton_iff.2 hp)
        · rcases h with h | h
          · refine Or.inr (Or.inl (Set.mem_singleton_iff.2 ?_))
            rw [hp, h, sub_add_cancel]
          · refine Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.2 ?_)))
            rw [hp, h, sub_add_cancel]
      have hm' (d₁ d₂ : ι) (hd : d₁ < d₂) (hl : d₁ = l.dir ∧ d₂ = ν ∨ d₁ = ν ∧ d₂ = l.dir) :
          (⟨y, d₁, d₂, hd⟩ : LatticePlaquette X ι).Meets e {l.site + e l.dir} := by
        rcases hy with rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr (Or.inl (Set.mem_singleton _))
        · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton _)))
        · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
        · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
      rcases lt_trichotomy l.dir ν with h | h | h
      · exact hW ⟨y, l.dir, ν, h⟩ (hm _ rfl (Or.inr rfl)) (hm' _ _ h (Or.inl ⟨rfl, rfl⟩))
      · have h1 : squareHolonomy e W y l.dir ν = 1 := by
          rw [h]
          simp [squareHolonomy]
        rw [h1, OneMemClass.coe_one, sub_self, norm_zero]
        exact hδ
      · have h1 : squareHolonomy e W y l.dir ν = (squareHolonomy e W y ν l.dir)⁻¹ := by
          simp only [squareHolonomy]
          group
        rw [h1, CStarRing.norm_coe_unitary_inv_sub_one]
        exact hW ⟨y, ν, l.dir, h⟩ (hm _ rfl (Or.inl rfl)) (hm' _ _ h (Or.inr ⟨rfl, rfl⟩))
    obtain ⟨ht, hf⟩ := pathHolonomy_stapleWord e W l.site l.dir ν
    cases b
    · rw [hf, CStarRing.norm_coe_unitary_inv_mul_mul_sub_one,
        CStarRing.norm_coe_unitary_inv_sub_one]
      exact hsq _ (Or.inr rfl)
    · rw [ht]
      exact hsq _ (Or.inl rfl)
  have hs (ν : ι) (b : Bool) :
      ‖proj (unitsImPart (A := A) (pathHolonomy e W l.site (stapleWord l.dir ν b)))‖ ≤
        ‖proj‖ * δ := by
    refine (proj.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (norm_unitsImPart_le _).trans ?_
    have h1 := hst ν b
    have h2 : ‖(((pathHolonomy e W l.site (stapleWord l.dir ν b))⁻¹ : unitary A) : A) - 1‖ ≤ δ :=
      (CStarRing.norm_coe_unitary_inv_sub_one _).trans_le h1
    simp only [Submonoid.smul_def, smul_eq_mul, mul_one]
    linarith
  rw [current, norm_smul, norm_inv, norm_pow, Real.norm_eq_abs, abs_of_pos hξ]
  gcongr
  calc ‖∑ ν, ∑ b : Bool, proj (unitsImPart (pathHolonomy e W l.site (stapleWord l.dir ν b)))‖
      ≤ ∑ ν : ι, ∑ b : Bool, ‖proj (unitsImPart (A := A)
          (pathHolonomy e W l.site (stapleWord l.dir ν b)))‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun ν _ ↦ norm_sum_le _ _)
    _ ≤ ∑ _ν : ι, ∑ _b : Bool, ‖proj‖ * δ := by
        gcongr with ν _ b _
        exact hs ν b
    _ = Fintype.card ι * (2 * (‖proj‖ * δ)) := by simp

omit [DecidableEq X] in
variable (e) in
/-- **The bounds (1.16)** of CMP 109 on a set of sites `Y`: the plaquettes with a corner in `Y`
within `c₁` of `1`, and the holomorphic current at spacing `ζ` (`current`, (1.8) with
`Im W = (W - W⁻¹)/2i`) below `c₂` on the links with an end point in `Y` (CMP 99 (1985) 75, after
(1.4): a set of sites stands for these plaquettes and links). -/
def TowerBounds (proj : A →L[ℂ] A) (ζ c₁ c₂ : ℝ) (Y : Set X) (W : LatticeLink X ι → Aˣ) : Prop :=
  (∀ p : LatticePlaquette X ι, p.Meets e Y → ‖((plaquetteHolonomy e W p : Aˣ) : A) - 1‖ < c₁) ∧
    ∀ l : LatticeLink X ι, l.Meets e Y → ‖current e proj ζ W l‖ < c₂

/-- **The bounds (1.16) on `Y` read only the links of the plaquettes contained in `Ξ`**
(`domainLinks Ξ`, the links read by the action on `Ξ`), for `Ξ` containing the closed star of
`Y`. -/
theorem towerBounds_congr (proj : A →L[ℂ] A) (ζ c₁ c₂ : ℝ) {Ξ Y : Set X}
    (hY : closedStar e Y ⊆ Ξ)
    {W W' : LatticeLink X ι → Aˣ} (h : ∀ l ∈ domainLinks e Ξ, W l = W' l) :
    TowerBounds e proj ζ c₁ c₂ Y W ↔ TowerBounds e proj ζ c₁ c₂ Y W' := by
  unfold TowerBounds
  refine and_congr (forall_congr' fun p ↦ imp_congr_right fun hp ↦ ?_)
    (forall_congr' fun l ↦ imp_congr_right fun hl ↦ ?_)
  · rw [plaquetteHolonomy_congr_of_meets_subset hY h hp]
  · rw [current_congr_of_meets proj ζ hY h hl]

omit [DecidableEq X] in
/-- **A field with trivial plaquettes meeting `Y` satisfies the bounds (1.16) on `Y`**, for positive
constants. -/
theorem towerBounds_of_flat (proj : A →L[ℂ] A) (ζ : ℝ) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    {Y : Set X} {W : LatticeLink X ι → Aˣ}
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e Y → plaquetteHolonomy e W p = 1) :
    TowerBounds e proj ζ c₁ c₂ Y W := by
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · rw [hW p hp]
    simpa using hc₁
  · rw [current_eq_zero_of_meets proj ζ hW hl, norm_zero]
    exact hc₂

end Locality

/-! ### The twist tube -/

section Tube

variable {X A : Type*} [AddCommGroup X] [NormedAddCommGroup A] [NormedSpace ℂ A] (e : ι → X)
  (V : Submodule ℂ A)

omit [Fintype ι] [LinearOrder ι] in
/-- **The twist tube** on a set of sites `Ξ` (CMP 109 (1.13)): the `V`-valued link fields `B`
with `‖B(l)‖ < α₁` on the links meeting `Ξ`, unconstrained elsewhere. -/
def twistTube (α₁ : ℝ) (Ξ : Set X) : Set (LatticeLink X ι → V) :=
  {B | ∀ l, l.Meets e Ξ → ‖(B l : A)‖ < α₁}

omit [Fintype ι] [LinearOrder ι] in
theorem zero_mem_twistTube {α₁ : ℝ} (hα₁ : 0 < α₁) (Ξ : Set X) : 0 ∈ twistTube e V α₁ Ξ :=
  fun _ _ ↦ by simpa using hα₁

omit [Fintype ι] [LinearOrder ι] in
theorem convex_twistTube (α₁ : ℝ) (Ξ : Set X) : Convex ℝ (twistTube e V α₁ Ξ) := by
  refine convex_iff_forall_pos.2 fun B₁ h₁ B₂ h₂ a b ha hb hab l hl ↦ ?_
  have hc : ((a • B₁ + b • B₂) l : A) = a • (B₁ l : A) + b • (B₂ l : A) := by simp
  rw [hc]
  calc ‖a • (B₁ l : A) + b • (B₂ l : A)‖ ≤ a * ‖(B₁ l : A)‖ + b * ‖(B₂ l : A)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    _ < a * α₁ + b * α₁ :=
        add_lt_add (mul_lt_mul_of_pos_left (h₁ l hl) ha) (mul_lt_mul_of_pos_left (h₂ l hl) hb)
    _ = α₁ := by rw [← add_mul, hab, one_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- The tube of twists is preconnected, even when the link set is infinite. -/
theorem isPreconnected_twistTube (α₁ : ℝ) (Ξ : Set X) :
    IsPreconnected (twistTube e V α₁ Ξ) :=
  (convex_twistTube e V α₁ Ξ).isPreconnected


omit [Fintype ι] [LinearOrder ι] in
theorem isOpen_twistTube [Finite (LatticeLink X ι)] (α₁ : ℝ) (Ξ : Set X) :
    IsOpen (twistTube e V α₁ Ξ) := by
  have h : twistTube e V α₁ Ξ =
      ⋂ l, {B : LatticeLink X ι → V | l.Meets e Ξ → ‖(B l : A)‖ < α₁} := by
    ext B
    simp [twistTube]
  rw [h]
  refine isOpen_iInter_of_finite fun l ↦ ?_
  by_cases hl : l.Meets e Ξ
  · simp only [hl, true_implies]
    exact isOpen_lt (continuous_norm.comp (continuous_subtype_val.comp (continuous_apply l)))
      continuous_const
  · simp [hl]

omit [Fintype ι] [LinearOrder ι] in
open Classical in
/-- **The twist of a decomposition as a point of the tube**: `A′` on the links meeting `Ξ` where it
lies in `V`, `0` elsewhere (CMP 109 (ii): `A′` is given on the links of `X`). -/
noncomputable def twistParam (Ξ : Set X) (A' : LatticeLink X ι → A) : LatticeLink X ι → V :=
  fun l ↦ if h : l.Meets e Ξ ∧ A' l ∈ V then ⟨A' l, h.2⟩ else 0

omit [Fintype ι] [LinearOrder ι] in
theorem coe_twistParam_of_meets {Ξ : Set X} {A' : LatticeLink X ι → A} {l : LatticeLink X ι}
    (hl : l.Meets e Ξ) (hA : A' l ∈ V) : (twistParam e V Ξ A' l : A) = A' l := by
  simp [twistParam, hl, hA]

omit [Fintype ι] [LinearOrder ι] in
@[simp]
theorem twistParam_zero (Ξ : Set X) : twistParam e V Ξ (0 : LatticeLink X ι → A) = 0 := by
  funext l
  simp [twistParam]

omit [Fintype ι] [LinearOrder ι] in
theorem twistParam_mem_twistTube {α₁ : ℝ} (hα₁ : 0 < α₁) {Ξ : Set X}
    {A' : LatticeLink X ι → A} (h : ∀ l, l.Meets e Ξ → ‖A' l‖ < α₁) :
    twistParam e V Ξ A' ∈ twistTube e V α₁ Ξ := by
  intro l hl
  unfold twistParam
  split_ifs with h'
  · exact h l hl
  · simpa using hα₁

end Tube

namespace LargeField

variable {n : Type*} [Fintype n] [DecidableEq n] {L N K : ℕ} [NeZero L] [NeZero N]

/-! ### The flat field -/

section Flat

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem toUnitaryLevelField_one {m : ℕ} :
    toUnitaryLevelField (1 : LevelField ι n L N m) = 1 := by
  funext l
  simp [toUnitaryLevelField]

omit [NeZero N] in
/-- **The flat field is small on every region** after `k` steps, for plaquette thresholds
`ε_j > 0` and link thresholds `εl_j > 0` at the layers `j ≤ k` and every link observable `S`
vanishing at the flat field (Bałaban's `D⋆ ∂U`, `plaquetteDivergence_one`; the current,
`current_one`) (`one_mem_domainRegularSet`). -/
theorem one_mem_preimage_domainRegularSet [DecidableEq ι]
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} (hS : ∀ l, S 1 l = 0)
    {ε εl : ℕ → ℝ} (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (X : Set (ι → ZMod (towerSize L N K))) (hε : ∀ j ≤ k, 0 < ε j) (hεl : ∀ j ≤ k, 0 < εl j) :
    (1 : LevelField ι n L N K) ∈
      (domainRegularSet (Pi.single · 1) S L ε εl Ω k X).preimage toUnitaryLevelField := by
  rw [Set.mem_preimage, toUnitaryLevelField_one]
  exact one_mem_domainRegularSet _ hS (NeZero.pos L) Ω k X hε hεl

/-- The action on a domain is nonnegative. -/
theorem domainWilsonAction_nonneg {m : ℕ} (Ω₀ : Set (ι → ZMod (towerSize L N m)))
    (U : LevelField ι n L N m) : 0 ≤ domainWilsonAction Ω₀ U := by
  unfold domainWilsonAction
  refine Finset.sum_nonneg fun p _ ↦ ?_
  split_ifs
  · exact normalizedWilsonEnergy_nonneg _
  · exact le_rfl

/-- The action on a domain vanishes at the flat field. -/
theorem domainWilsonAction_one {m : ℕ} [Nonempty n] (Ω₀ : Set (ι → ZMod (towerSize L N m))) :
    domainWilsonAction Ω₀ (1 : LevelField ι n L N m) = 0 := by
  unfold domainWilsonAction
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  split_ifs
  · rw [toUnitaryLevelField_one]
    simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      normalizedWilsonEnergy, OneMemClass.coe_one, Matrix.trace_one]
    have hn : (Fintype.card n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    rw [inv_mul_cancel₀ hn, Complex.one_re, sub_self]
  · rfl

end Flat

/-! ### The minimiser relation on the domain -/

section Minimiser

/-- **Witness of `IsDomainMinimiser`**: the flat field is a minimiser on the domain for its own
data, after `k` steps on every region `X`, at thresholds `ε`, `εl` positive on the layers
`j ≤ k`, for every link observable `S` vanishing at the flat field (Bałaban's `D⋆ ∂U` of the
step, `plaquetteDivergence_one`; the current, `current_one`). -/
theorem isDomainMinimiser_one [Nonempty n]
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} (hS : ∀ l, S 1 l = 0)
    {ε εl : ℕ → ℝ} (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (k : ℕ)
    (X : Set (ι → ZMod (towerSize L N K))) (hε : ∀ j ≤ k, 0 < ε j) (hεl : ∀ j ≤ k, 0 < εl j) :
    IsDomainMinimiser S ε εl Ω k X (mixedData Ω 1) (1 : LevelField ι n L N K) := by
  refine ⟨?_, rfl, fun U' _ _ ↦ ?_⟩
  · rw [Set.mem_preimage, toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ hS (NeZero.pos L) Ω k X hε hεl
  · rw [domainWilsonAction_one]
    exact domainWilsonAction_nonneg _ U'

end Minimiser

/-! ### The axial gauge of the minimiser -/

section Axial

omit [NeZero L] [NeZero N] in
/-- **The averages of the flat field are flat.** -/
theorem levelAverage_one (m k : ℕ) :
    levelAverage L N m k (1 : LevelField ι n L N (m + k)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [levelAverage_succ]
    erw [torusSpecialUnitaryBlockAverageMap_one]
    exact ih

omit [NeZero L] [NeZero N] in
theorem finestAverage_one (i : ℕ) : finestAverage L N i (1 : LevelField ι n L N K) = 1 := by
  unfold finestAverage
  split_ifs with h
  · obtain ⟨k, rfl⟩ : ∃ k, K = i + k := ⟨K - i, (Nat.add_sub_cancel' h).symm⟩
    have key : ∀ (k' : ℕ) (hk : i + k = i + k'),
        levelAverage L N i k' (cast (congrArg (LevelField ι n L N) hk)
          (1 : LevelField ι n L N (i + k))) = 1 := by
      intro k' hk
      obtain rfl : k = k' := Nat.add_left_cancel hk
      rw [cast_eq]
      exact levelAverage_one i k
    exact key _ (Nat.add_sub_cancel' h).symm
  · rfl

omit [NeZero L] [NeZero N] in
/-- **The averages of the flat field are flat**, link by link. -/
theorem finestAverage_one_apply (i : ℕ) (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    finestAverage L N i (1 : LevelField ι n L N K) b = 1 :=
  congrFun (finestAverage_one i) b

omit [NeZero L] [NeZero N] in
/-- **The averaged contour variables of the flat field are `1`** on every level and torus
(`specialUnitaryContourLieMean_one`). -/
theorem levelContourVariable_one (m : ℕ) (x : ι → ZMod (towerSize L N (m + 1))) :
    levelContourVariable L N m (1 : LevelField ι n L N (m + 1)) x = 1 :=
  specialUnitaryContourLieMean_one _ _

/-- **The axial minimisers on the domain** (CMP 102b Theorem 1 in the axial gauge of CMP 99a
(1.15)–(1.19)): a minimiser on the domain (`IsDomainMinimiser`, the region problem of CMP 102b
(5)–(6) among the fields of the space (6), link observable Bałaban's `D⋆ ∂U` of CMP 102b (2),
`plaquetteDivergence`, the class of `IsDomainStepCritical`) whose averaged contour variables
on every level `m + 1 ≤ K` are `1` at the non-centre sites of the blocks of `Ω_{K-m}`. -/
def IsDomainAxialMinimiser (ε₀ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (Φ : MixedField ι n L N K Ω) (U : LevelField ι n L N K) : Prop :=
  IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (fun _ ↦ ε₀)
      (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) Φ U ∧
    ∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
      torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        levelContourVariable L N m (finestAverage L N (m + 1) U) x = 1

/-- **Witness**: the flat field is an axial minimiser on the domain for its own data. -/
theorem isDomainAxialMinimiser_one [Nonempty n] :
    ∀ (N K : ℕ) [NeZero N] (ε₀ : ℝ), 0 < ε₀ →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)),
        IsDomainAxialMinimiser ε₀ Ω (mixedData Ω 1) (1 : LevelField ι n L N K) := by
  intro N K _ ε₀ hε₀ Ω
  have hS (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1 1 l = 0 :=
    plaquetteDivergence_one _ _ l
  have h1 : IsDomainMinimiser (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1)
      (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K))) (mixedData Ω 1)
      (1 : LevelField ι n L N K) :=
    isDomainMinimiser_one hS Ω K _ (fun _ _ ↦ hε₀) fun _ _ ↦ hε₀
  refine ⟨h1, fun m _ x _ _ ↦ ?_⟩
  rw [finestAverage_one]
  exact levelContourVariable_one m x

end Axial

/-! ### Flat minimisers -/

section FlatMinimiser

omit [Fintype ι] [LinearOrder ι] in
/-- **Zero Wilson energy is a trivial holonomy** (`Re tr u = n` only at `u = 1`). -/
theorem eq_one_of_normalizedWilsonEnergy_eq_zero {u : unitary (Matrix n n ℂ)}
    (h : normalizedWilsonEnergy n u = 0) : u = 1 := by
  rcases isEmpty_or_nonempty n with hn | hn
  · exact Subtype.ext (Subsingleton.elim _ _)
  · have hc : (0 : ℝ) < Fintype.card n := by exact_mod_cast Fintype.card_pos
    have h2 : ((Fintype.card n : ℂ)⁻¹ * (u : Matrix n n ℂ).trace).re =
        (Fintype.card n : ℝ)⁻¹ * ((u : Matrix n n ℂ).trace).re := by
      rw [show (Fintype.card n : ℂ)⁻¹ = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
        Complex.re_ofReal_mul]
    have h1 : (Fintype.card n : ℝ)⁻¹ * ((u : Matrix n n ℂ).trace).re = 1 := by
      unfold normalizedWilsonEnergy at h
      rw [h2] at h
      linarith
    rw [inv_mul_eq_iff_eq_mul₀ hc.ne', mul_one] at h1
    exact Matrix.UnitaryGroup.eq_one_of_re_trace_eq_card u (by simpa using h1)

omit [Fintype ι] [LinearOrder ι] in
/-- The plaquette holonomy of a unitary field in the units. -/
theorem plaquetteHolonomy_toUnits {X A : Type*} [AddCommGroup X] [LinearOrder ι] [CStarAlgebra A]
    (e : ι → X) (W : LatticeLink X ι → unitary A) (p : LatticePlaquette X ι) :
    plaquetteHolonomy e (fun l ↦ Unitary.toUnits (W l)) p =
      Unitary.toUnits (plaquetteHolonomy e W p) := by
  simp [plaquetteHolonomy, squareHolonomy, map_mul, map_inv]

/-- **A minimiser for the data of the flat field is flat on the domain**: its action on `Ω 0` is
`0` (`domainWilsonAction_one`), so every plaquette contained in `Ω 0` has trivial holonomy; for
every link observable `S` vanishing at the flat field (`plaquetteDivergence_one`,
`current_one`). -/
theorem plaquetteHolonomy_eq_one_of_isDomainMinimiser [Nonempty n] {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {W : LevelField ι n L N K}
    (hW : IsDomainMinimiser S (fun _ ↦ ε₀) (fun _ ↦ ε₀) Ω K (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      (mixedData Ω 1) W) (hS : ∀ l, S 1 l = 0)
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : p.corners (Pi.single · 1) ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    plaquetteHolonomy (Pi.single · 1) (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l)) p =
      1 := by
  have h0 : domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W = 0 :=
    le_antisymm ((hW.2.2 1 (one_mem_preimage_domainRegularSet hS Ω K _ (fun _ _ ↦ hε₀)
        fun _ _ ↦ hε₀)
      rfl).trans
      (domainWilsonAction_one _).le) (domainWilsonAction_nonneg _ W)
  unfold domainWilsonAction at h0
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun q _ ↦ ?_).1 h0 p (Finset.mem_univ p)
  · simp only [hp, ↓reduceIte] at hterm
    rw [plaquetteHolonomy_toUnits, eq_one_of_normalizedWilsonEnergy_eq_zero hterm, map_one]
  · split_ifs
    exacts [normalizedWilsonEnergy_nonneg _, le_rfl]

end FlatMinimiser

/-! ### The axial continuations (step 4) -/

section Continuation

/-- **The axial continuations of the minimiser along a tube** (CMP 109 (iv), "the functions
`U_n(V)` in the axial gauges, for regular `G^c`-valued configurations `V`"; CMP 102b Theorem 1):
`F` is analytic on the tube `T` of `𝔰𝔩(n)`-valued twists, and at every real point `B ∈ T`
(values in the traceless Hermitian matrices) and for every `SU(n)` field `V` equal to the twist
`exp (i ξ B) U` on the links meeting `Ω₀`, `F B` agrees on the links read by the action on `Ω₀`
(`domainLinks`: the links of the plaquettes contained in `Ω₀`) with an axial minimiser for the
data of `V`. -/
def IsAxialContinuation (ε₀ ξ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n))
    (F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) : Prop :=
  AnalyticOnNhd ℂ (fun B l ↦ (F B l : Matrix n n ℂ)) T ∧
    ∀ B ∈ T, (∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) →
      ∀ V : LevelField ι n L N K,
        (∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
          (V l : Matrix n n ℂ) = (twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U l : _)) →
        ∃ W, IsDomainAxialMinimiser ε₀ Ω (mixedData Ω V) W ∧
          ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
            (F B l : Matrix n n ℂ) = (W l : Matrix n n ℂ)

/-- **Uniqueness of the real axial minimiser on the domain** along a tube (CMP 102b Theorem 1,
localised to the links read by the action on `Ω₀`; research note HT-C): at every real point `B` of
`T`, two axial minimisers for the data of a field equal to `exp (i ξ B) U` on the links meeting
`Ω₀` agree on `domainLinks Ω₀`, the links of the plaquettes contained in `Ω₀`. The other links
meeting `Ω₀` are not read by (5). -/
def HasUniqueAxialMinimiser (ε₀ ξ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)) : Prop :=
  ∀ B ∈ T, (∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) →
    ∀ V : LevelField ι n L N K,
      (∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        (V l : Matrix n n ℂ) = (twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U l : _)) →
      ∀ W W', IsDomainAxialMinimiser ε₀ Ω (mixedData Ω V) W →
        IsDomainAxialMinimiser ε₀ Ω (mixedData Ω V) W' →
          ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))), W l = W' l

omit [NeZero L] [NeZero N] [Fintype ι] [LinearOrder ι] in
/-- **The real twists of an `SU(n)` field are `SU(n)` fields** (`exp (i X) ∈ SU(n)` for `X`
traceless Hermitian). -/
theorem exists_levelField_twistedField {ξ : ℝ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n)
    {B : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n}
    (hB : ∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) :
    ∃ V : LevelField ι n L N K, ∀ l, (V l : Matrix n n ℂ) =
      (twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U l : Matrix n n ℂ) := by
  refine ⟨fun l ↦ ⟨(twistedField ξ (fun l ↦ (B l : Matrix n n ℂ)) U l : Matrix n n ℂ), ?_⟩,
    fun l ↦ rfl⟩
  obtain ⟨v, hv⟩ := hU l
  have hH : ((ξ : ℂ) • (B l : Matrix n n ℂ)).IsHermitian :=
    IsSelfAdjoint.smul (Complex.conj_ofReal ξ) (hB l).2
  have htr : ((ξ : ℂ) • (B l : Matrix n n ℂ)).trace = 0 := by
    have h : (B l : Matrix n n ℂ).trace = 0 := LinearMap.mem_ker.1 (B l).2
    rw [Matrix.trace_smul, h, smul_zero]
  have hexp := Matrix.exp_I_smul_mem_specialUnitaryGroup hH htr
  rw [smul_comm] at hexp
  simp only [twistedField, Units.val_mul, coe_expUnit, Unitary.val_toUnits_apply]
  rw [← hv]
  exact Submonoid.mul_mem _ hexp v.2

/-- **Two axial continuations agree on the links read by the action** (the identity theorem from
the real points, `AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal`, through the
coordinates `realFormPiEquiv`), if the real axial minimiser is unique on `domainLinks Ω₀` along an
open preconnected tube through `0`. -/
theorem IsAxialContinuation.eqOn_domainLinks {ε₀ ξ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)}
    {F F' : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hTo : IsOpen T) (hTc : IsPreconnected T)
    (hT0 : 0 ∈ T) (huniq : HasUniqueAxialMinimiser ε₀ ξ Ω U T)
    (hF : IsAxialContinuation ε₀ ξ Ω U T F) (hF' : IsAxialContinuation ε₀ ξ Ω U T F') :
    ∀ B ∈ T, ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
      F B l = F' B l := by
  have hreal : ∀ B ∈ T, (∀ l, (B l : Matrix n n ℂ) ∈ (tracelessSubmodule n).realForm) →
      ∀ l ∈ domainLinks (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))),
        (F B l : Matrix n n ℂ) = (F' B l : Matrix n n ℂ) := by
    intro B hB hBr l hl
    obtain ⟨V, hV⟩ := exists_levelField_twistedField (ξ := ξ) hU hBr
    obtain ⟨W, hW, hFW⟩ := hF.2 B hB hBr V fun l _ ↦ hV l
    obtain ⟨W', hW', hFW'⟩ := hF'.2 B hB hBr V fun l _ ↦ hV l
    rw [hFW l hl, hFW' l hl, huniq B hB hBr V (fun l _ ↦ hV l) W W' hW hW' l hl]
  intro B hB l hl
  let E := Submodule.realFormPiEquiv (fun _ hx ↦ star_mem_tracelessSubmodule hx)
    (Module.finBasis ℝ (tracelessSubmodule n).realForm)
    (LatticeLink (ι → ZMod (towerSize L N K)) ι)
  have hEc : Continuous E.symm := E.symm.toLinearMap.continuous_of_finiteDimensional
  have hEc' : Continuous E := E.toLinearMap.continuous_of_finiteDimensional
  have hS : IsOpen (E.symm ⁻¹' T) := hTo.preimage hEc
  have hSc : IsPreconnected (E.symm ⁻¹' T) := by
    have h : E.symm ⁻¹' T = E '' T := (E.image_eq_preimage_symm T).symm
    rw [h]
    exact hTc.image _ hEc'.continuousOn
  have han (G : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
      (hG : AnalyticOnNhd ℂ (fun B l ↦ (G B l : Matrix n n ℂ)) T) :
      AnalyticOnNhd ℂ (fun z ↦ (G (E.symm z) l : Matrix n n ℂ)) (E.symm ⁻¹' T) := by
    intro z hz
    have h1 : AnalyticAt ℂ (fun B ↦ (G B l : Matrix n n ℂ)) (E.symm z) :=
      ((ContinuousLinearMap.proj l : (LatticeLink (ι → ZMod (towerSize L N K)) ι →
        Matrix n n ℂ) →L[ℂ] Matrix n n ℂ).analyticAt _).comp (hG _ hz)
    exact h1.comp ((LinearEquiv.toContinuousLinearEquiv E.symm).toContinuousLinearMap.analyticAt z)
  have hz (k : ℕ) : Complex.ofRealPi (0 : Fin k → ℝ) = 0 := funext fun _ ↦ Complex.ofReal_zero
  have h0 : Complex.ofRealPi (0 : Fin _ → ℝ) ∈ E.symm ⁻¹' T := by
    rw [Set.mem_preimage, hz, map_zero]
    exact hT0
  have hev : ∀ᶠ y in 𝓝 (0 : Fin _ → ℝ), (F (E.symm (Complex.ofRealPi y)) l : Matrix n n ℂ) =
      (F' (E.symm (Complex.ofRealPi y)) l : Matrix n n ℂ) := by
    have hcont : Continuous fun y : Fin _ → ℝ ↦ E.symm (Complex.ofRealPi y) :=
      hEc.comp (continuous_pi fun k ↦ Complex.continuous_ofReal.comp (continuous_apply k))
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (hTo.mem_nhds h0)] with y hy
    exact hreal _ hy (fun l' ↦ Submodule.coe_realFormPiEquiv_symm_ofRealPi_mem _ _ _ y l') l hl
  have hEq := AnalyticOnNhd.eqOn_of_preconnected_of_eventually_ofReal (han F hF.1) (han F' hF'.1)
    hSc hS h0 hev (show E B ∈ E.symm ⁻¹' T by simpa using hB)
  simp only [LinearEquiv.symm_apply_apply] at hEq
  exact Units.ext hEq

end Continuation

/-! ### The tower condition and Bałaban's domains (step 6) -/

section Tower

variable (L N K) in
open Classical in
/-- **The maximal subsequence** `{Ω₀, …, Ω_m}` of a set of sites `Ξ` (CMP 109 (iv)): the maximal
domain sequence of `X = Ξ` (`maximalDomains`: cubes of side `M₁ L^k`, separation `ϱ L^k`),
truncated after `m` steps. -/
noncomputable def maximalDomainsUpTo (M₁ : ℕ) (ϱ : ℝ) (Ξ : Set (ι → ZMod (towerSize L N K)))
    (m : ℕ) : ℕ → Finset (ι → ZMod (towerSize L N K)) :=
  truncatedDomains (maximalDomains L N M₁ ϱ (univ.filter (· ∈ Ξ))) m

@[simp]
theorem coe_maximalDomainsUpTo_zero (M₁ : ℕ) (ϱ : ℝ) (Ξ : Set (ι → ZMod (towerSize L N K)))
    (m : ℕ) : (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) = Ξ := by
  ext x
  simp [maximalDomainsUpTo, truncatedDomains, maximalDomains]

/-- **DATA-X on the maximal subsequences**: for `Ξ` a union of cubes of side `M₁` and
`ϱ ≥ L`, the data on `{Ω₀, …, Ω_m}` read only the links meeting `Ξ`
(`mixedData_truncatedDomains_maximalDomains_congr`). -/
theorem mixedData_maximalDomainsUpTo_congr {M₁ : ℕ} {ϱ : ℝ} (hϱ : (L : ℝ) ≤ ϱ)
    {Ξ : Set (ι → ZMod (towerSize L N K))}
    (hΞ : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
      x ∈ Ξ → y ∈ Ξ) (m : ℕ) {U U' : LevelField ι n L N K}
    (h : ∀ l, l.Meets (Pi.single · 1) Ξ → U l = U' l) :
    mixedData (maximalDomainsUpTo L N K M₁ ϱ Ξ m) U =
      mixedData (maximalDomainsUpTo L N K M₁ ϱ Ξ m) U' := by
  unfold maximalDomainsUpTo
  refine mixedData_truncatedDomains_maximalDomains_congr hϱ (fun x y hxy hx ↦ ?_) m
    fun l hl ↦ h l ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hΞ x y (by simpa using hxy) hx
  · simpa using hl

/-- **The tower condition (iv)** of CMP 109 at a decomposition `𝐔 = exp (i ξ A′) U` on the sites
`Ξ` (Bałaban's `X`), with the interior `Y` (`X̃^{-2}`): for `1 ≤ m ≤ j`, on the maximal
subsequence `Ω = {Ω₀, …, Ω_m}` of `Ξ`, the bounds (1.16) hold on `Y`
* at `A′` for **every** axial continuation along the twist tube through `U` (the data of `𝐔`),
* for **every** real axial minimiser with the data of `U`,
with `|∂U_m - 1| < α₀ ξ²` and the current at spacing `L^{-m}` below `α₀ (L^m ξ)²`. With a unique
real axial minimiser this is the literal condition (`balabanSet_eq_balabanSetWith`). -/
def TowerCondition (ε₀ α₀ α₁ ϱ ξ : ℝ) (M₁ j : ℕ) (Ξ Y : Set (ι → ZMod (towerSize L N K)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (A' : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ) : Prop :=
  ∀ m, 1 ≤ m → m ≤ j →
    (∀ F, IsAxialContinuation ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ Ξ m) U
        (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ) F →
      TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m) (α₀ * ξ ^ 2)
        (α₀ * ((L : ℝ) ^ m * ξ) ^ 2) Y
        (F (twistParam (Pi.single · 1) (tracelessSubmodule n) Ξ A'))) ∧
    ∀ V : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l) →
      ∀ W, IsDomainAxialMinimiser ε₀ (maximalDomainsUpTo L N K M₁ ϱ Ξ m)
          (mixedData (maximalDomainsUpTo L N K M₁ ϱ Ξ m) V) W →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m) (α₀ * ξ ^ 2)
          (α₀ * ((L : ℝ) ^ m * ξ) ^ 2) Y (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l))

variable (L N K) in
/-- **Bałaban's spaces** `𝒰^c_j(X, α₀, α₁)` (CMP 109 (1.10)–(1.16), `γ₀ = α₀`, `G = SU(n)`) on
the finest torus of the tower: the union of the orbits of `G^c = SL(n, ℂ)`
(`Unitary.complexification`, `complexification_specialUnitarySubgroup`) of the pairs with a
decomposition `𝐔 = exp (i ξ A′) U` satisfying (i)–(iii) (`IsRegularDecomposition`) and, for the
same `U` and `A′`, the tower condition (iv) (`TowerCondition`) on `X` with `X̃^{-2}`. -/
def balabanSet (ε₀ ϱ b : ℝ) (M₁ : ℕ) (side : ℕ → ℕ) (M : ℕ) (α₀ α₁ : ℝ) (j : ℕ)
    (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) :=
  {P | ∃ u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ,
    (∀ x, u x ∈ Unitary.complexification (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n)) ∧
    ∃ U A', IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
        (levelSpacing L j) α₀ α₁ α₀ (side j) b U A' (pairGaugeTransform (Pi.single · 1) u P) ∧
      TowerCondition ε₀ α₀ α₁ ϱ (levelSpacing L j) M₁ j
        (domainSites (towerSize L N K) M L j Xc)
        (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j) (cubeInterior 2 (Xc : Set _)))
        U A'}

/-- **Bałaban's spaces lie in the regularity domains** (conditions (i)–(iii)). -/
theorem balabanSet_subset_regularDomains (ε₀ ϱ b : ℝ) (M₁ : ℕ) (side : ℕ → ℕ) (M : ℕ)
    (α₀ α₁ : ℝ) (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    balabanSet L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc (n := n) ⊆
      regularDomains (towerSize L N K) M L (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) α₀ α₁ side b j Xc :=
  fun _ ⟨u, hu, U, A', hd, _⟩ ↦ ⟨u, hu, U, A', hd⟩

variable (ι n L) in
/-- **Bałaban's domains** for the statement of CMP 109 Theorem 3 (`ClassDomains`): on the tower over
`(ℤ/N)^ι` with cubes of side `M L^j`, Bałaban's spaces `𝒰^c_j(X, α₀, α₁)` (`balabanSet`) with the
constants of (1.12): cube-gauge cubes of side `c_S L M` in the units of the level (`c_S L M L^j`
fine steps, "a size `O(1) L M`") and bound `c_G L M α₀` ("`O(1) L M B α₀`, with a sufficiently large
constant `B`"), the small-field threshold `ε₀` (the averaged contour variables of the axial gauge
are the means (0.10) in `sl(n, ℂ)`, no tolerance) and the maximal domains of cubes of side `M₁` and
separation `ϱ = R₁` of the tower condition (iv) (CMP 109 p. 262, "`R = R₁`"). For `N = 0` there is
no finite torus and the tower condition
is not stated; the domains are then the regularity domains (a larger set, hence a harder class).
-/
noncomputable def balabanDomains (ε₀ ϱ : ℝ) (M₁ cS : ℕ) (cG : ℝ) : ClassDomains ι n L :=
  fun N K M α₀ α₁ j Xc ↦
    if hN : N = 0 then
      regularDomains (towerSize L N K) M L (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) α₀ α₁ (fun i ↦ cS * L * M * L ^ i)
        (cG * L * M * α₀) j Xc
    else
      haveI : NeZero N := ⟨hN⟩
      balabanSet L N K ε₀ ϱ (cG * L * M * α₀) M₁ (fun i ↦ cS * L * M * L ^ i) M α₀ α₁ j Xc

theorem balabanDomains_apply (ε₀ ϱ : ℝ) (M₁ cS : ℕ) (cG : ℝ) (M : ℕ) (α₀ α₁ : ℝ)
    (j : ℕ) (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    balabanDomains ι n L ε₀ ϱ M₁ cS cG N K M α₀ α₁ j Xc =
      balabanSet L N K ε₀ ϱ (cG * L * M * α₀) M₁ (fun i ↦ cS * L * M * L ^ i) M α₀ α₁
        j Xc := by
  simp [balabanDomains, NeZero.ne N]

variable (L N K) in
/-- **The literal reading of (iv)** with given functions `Φ m U` (Bałaban's "functions `U_m(V)`
in the axial gauges"), read at `A′` (the data of `𝐔`) and at `0` (the data of `U`). -/
def balabanSetWith
    (Φ : ℕ → (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (b : ℝ) (side : ℕ → ℕ) (M : ℕ) (α₀ α₁ : ℝ) (j : ℕ)
    (Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))) :
    Set (ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) :=
  {P | ∃ u : (ι → ZMod (towerSize L N K)) → (Matrix n n ℂ)ˣ,
    (∀ x, u x ∈ Unitary.complexification (specialUnitarySubgroup n)
      (isClosed_specialUnitarySubgroup n)) ∧
    ∃ U A', IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
        (levelSpacing L j) α₀ α₁ α₀ (side j) b U A' (pairGaugeTransform (Pi.single · 1) u P) ∧
      ∀ m, 1 ≤ m → m ≤ j →
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
          (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j) (cubeInterior 2 (Xc : Set _)))
          (Φ m U (twistParam (Pi.single · 1) (tracelessSubmodule n)
            (domainSites (towerSize L N K) M L j Xc) A')) ∧
        TowerBounds (Pi.single · 1) (Matrix.tracelessPartCLM n) (levelSpacing L m)
          (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)
          (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j) (cubeInterior 2 (Xc : Set _)))
          (Φ m U 0)}

end Tower

/-! ### The literal reading and the flat witness -/

section Literal

omit [NeZero L] [NeZero N] [Fintype ι] [LinearOrder ι] in
theorem twistedField_coe_zero (ξ : ℝ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) :
    twistedField ξ (fun l ↦ ((0 : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      tracelessSubmodule n) l : Matrix n n ℂ)) U = Unitary.toUnits ∘ U := by
  have h : (fun l ↦ ((0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) l :
      Matrix n n ℂ)) = 0 := funext fun _ ↦ rfl
  rw [h, twistedField_zero]

omit [NeZero L] [NeZero N] [Fintype ι] [LinearOrder ι] in
theorem toUnitaryLevelField_eq_iff {V : LevelField ι n L N K}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι} :
    toUnitaryLevelField V l = U l ↔ (V l : Matrix n n ℂ) = (U l : Matrix n n ℂ) :=
  ⟨fun h ↦ congrArg Subtype.val h, fun h ↦ Subtype.ext h⟩

omit [NeZero L] [NeZero N] [Fintype ι] [LinearOrder ι] in
theorem coe_toUnits_toUnitaryLevelField (W : LevelField ι n L N K)
    (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    ((Unitary.toUnits (toUnitaryLevelField W l) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
      (W l : Matrix n n ℂ) :=
  rfl

/-- On sites whose closed star lies in the action domain, testing a single axial
continuation at a twist and at zero suffices for the bounds on all continuations
and all real axial minimisers, provided the latter agree on the domain links. -/
theorem IsAxialContinuation.towerBounds_iff {ε₀ ξ : ℝ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)}
    {T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)}
    {F : (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ}
    (hcont : IsAxialContinuation ε₀ ξ Ω U T F)
    (huniq : HasUniqueAxialMinimiser ε₀ ξ Ω U T)
    (hU : ∀ l, U l ∈ specialUnitarySubgroup n) (hTo : IsOpen T) (hTc : IsPreconnected T)
    (h0 : 0 ∈ T) {B : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n}
    (hB : B ∈ T) {Ξ Y : Set (ι → ZMod (towerSize L N K))}
    (hΞ : (Ω 0 : Set (ι → ZMod (towerSize L N K))) = Ξ)
    (hY : closedStar (Pi.single · 1) Y ⊆ (Ω 0 : Set (ι → ZMod (towerSize L N K))))
    (proj : Matrix n n ℂ →L[ℂ] Matrix n n ℂ) (ζ c₁ c₂ : ℝ) :
    ((∀ G, IsAxialContinuation ε₀ ξ Ω U T G →
      TowerBounds (Pi.single · 1) proj ζ c₁ c₂ Y (G B)) ∧
     ∀ V : LevelField ι n L N K, (∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l) →
       ∀ W, IsDomainAxialMinimiser ε₀ Ω (mixedData Ω V) W →
         TowerBounds (Pi.single · 1) proj ζ c₁ c₂ Y (fun l ↦ Unitary.toUnits (toUnitaryLevelField W l))) ↔
    TowerBounds (Pi.single · 1) proj ζ c₁ c₂ Y (F B) ∧
    TowerBounds (Pi.single · 1) proj ζ c₁ c₂ Y (F 0) := by
  have hlift (V : LevelField ι n L N K)
      (hV : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l) :
      ∀ l, l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        (V l : Matrix n n ℂ) = (twistedField ξ
          (fun l ↦ ((0 : LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) l :
            Matrix n n ℂ)) U l : Matrix n n ℂ) := by
    intro l hl
    rw [hΞ] at hl
    rw [twistedField_coe_zero, Function.comp_apply, Unitary.val_toUnits_apply]
    exact toUnitaryLevelField_eq_iff.1 (hV l hl)
  constructor
  · rintro ⟨hF, hR⟩
    refine ⟨hF _ hcont, ?_⟩
    obtain ⟨V, hV⟩ := exists_levelField_twistedField (ξ := ξ) hU
      (B := 0) (fun _ ↦ Submodule.zero_mem _)
    have hVU : ∀ l, l.Meets (Pi.single · 1) Ξ → toUnitaryLevelField V l = U l := by
      intro l _
      rw [toUnitaryLevelField_eq_iff, hV l, twistedField_coe_zero]
      simp
    obtain ⟨W, hW, hFW⟩ := hcont.2 0 h0 (fun _ ↦ Submodule.zero_mem _) V (hlift V hVU)
    exact (towerBounds_congr proj ζ c₁ c₂ hY fun l hl ↦ Units.ext
      ((coe_toUnits_toUnitaryLevelField W l).trans (hFW l hl).symm)).1 (hR V hVU W hW)
  · rintro ⟨hFB, hF0⟩
    refine ⟨fun G hG ↦ ?_, fun V hV W hW ↦ ?_⟩
    · exact (towerBounds_congr proj ζ c₁ c₂ hY
        (IsAxialContinuation.eqOn_domainLinks hU hTo hTc h0 huniq hG hcont B hB)).2 hFB
    · obtain ⟨W₀, hW₀, hFW₀⟩ := hcont.2 0 h0 (fun _ ↦ Submodule.zero_mem _) V (hlift V hV)
      have hWW := huniq 0 h0 (fun _ ↦ Submodule.zero_mem _) V (hlift V hV) W W₀ hW hW₀
      refine (towerBounds_congr proj ζ c₁ c₂ hY (W' := F 0) fun l hl ↦ ?_).2 hF0
      refine Units.ext ?_
      rw [coe_toUnits_toUnitaryLevelField, hWW l hl, hFW₀ l hl]

/-- **`balabanDomains_eq_literal`**: with Bałaban's functions — a family `Φ m U` of axial
continuations along the twist tubes — and the localised CMP 102b Theorem 1 (a unique real axial
minimiser on `domainLinks`, HT-C) at the decompositions of (i)–(iii), the every-continuation /
every-minimiser reading `balabanSet` is the literal reading `balabanSetWith Φ`. -/
theorem balabanSet_eq_balabanSetWith {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ} {side : ℕ → ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hα₁ : 0 < α₁)
    (Φ : ℕ → (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n) →
        LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (hΦ : ∀ U A' P, IsRegularDecomposition (Pi.single · 1) (specialUnitarySubgroup n)
        (isClosed_specialUnitarySubgroup n) (domainSites (towerSize L N K) M L j Xc)
        (levelSpacing L j) α₀ α₁ α₀ (side j) b U A' P → ∀ m, 1 ≤ m → m ≤ j →
      IsAxialContinuation ε₀ (levelSpacing L j)
          (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
            (domainSites (towerSize L N K) M L j Xc)) (Φ m U) ∧
        HasUniqueAxialMinimiser ε₀ (levelSpacing L j)
          (maximalDomainsUpTo L N K M₁ ϱ (domainSites (towerSize L N K) M L j Xc) m) U
          (twistTube (Pi.single · 1) (tracelessSubmodule n) α₁
            (domainSites (towerSize L N K) M L j Xc))) :
    balabanSet L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc =
      balabanSetWith L N K Φ b side M α₀ α₁ j Xc := by
  set Ξ := domainSites (towerSize L N K) M L j Xc with hΞ
  -- a plaquette meeting `X̃^{-2}` is contained in `Ω 0 = X`
  have hin (m : ℕ) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : p.Meets (Pi.single · 1) (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))) :
      p.corners (Pi.single · 1) ⊆
        (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m]
    exact LatticePlaquette.corners_subset_cubeSites_of_meets
      (hp.mono (cubeSites_mono _ _ (cubeInterior_anti (by norm_num) _)))
  have h0 : 0 ∈ twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ :=
    zero_mem_twistTube _ _ hα₁ Ξ
  apply Set.ext
  intro P
  unfold balabanSet balabanSetWith
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]
  refine exists_congr fun u ↦ and_congr_right fun _ ↦ exists_congr fun U ↦
    exists_congr fun A' ↦ and_congr_right fun hd ↦ ?_
  unfold TowerCondition
  refine forall_congr' fun m ↦ imp_congr_right fun hm1 ↦ imp_congr_right fun hmj ↦ ?_
  obtain ⟨hcont, huniq⟩ := hΦ U A' _ hd m hm1 hmj
  have hB := twistParam_mem_twistTube (Pi.single · 1) (tracelessSubmodule n) hα₁
    (Ξ := Ξ) (A' := A') (fun l hl ↦ hd.2.2.2.1.1 l hl)
  exact hcont.towerBounds_iff huniq hd.1
    (isOpen_twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ)
    (isPreconnected_twistTube (Pi.single · 1) (tracelessSubmodule n) α₁ Ξ)
    h0 hB (coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m)
    (closedStar_subset_iff.2 (hin m)) (Matrix.tracelessPartCLM n) (levelSpacing L m)
    (α₀ * levelSpacing L j ^ 2) (α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2)

/-- **Witness for the hypotheses of `balabanSet_eq_balabanSetWith`** (they are consistent): on the
empty set of sites, for `ε₀ > 0` and `ϱ ≥ 0`, the constant family `1` is an axial continuation
along every tube, and the real axial minimiser is unique on `domainLinks ∅ = ∅`. On a nonempty
`X` the two hypotheses are CMP 102b Theorem 1 with CMP 99a Theorem 2 (owed: HT-C, N1). -/
theorem isAxialContinuation_one_of_empty {ε₀ ξ ϱ : ℝ} (hε₀ : 0 < ε₀) (hϱ : 0 ≤ ϱ)
    {M₁ m : ℕ} (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ))
    (T : Set (LatticeLink (ι → ZMod (towerSize L N K)) ι → tracelessSubmodule n)) :
    IsAxialContinuation ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ ∅ m) U T (fun _ _ ↦ 1) ∧
      HasUniqueAxialMinimiser ε₀ ξ (maximalDomainsUpTo L N K M₁ ϱ ∅ m) U T := by
  have hΩ (k : ℕ) :
      maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m k = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun y ↦ ?_
    unfold maximalDomainsUpTo truncatedDomains
    split_ifs
    · exact notMem_maximalDomains_of_forall_notMem hϱ (fun x hx ↦ by simp at hx) k y
    · exact Finset.notMem_empty y
  have hlinks : ∀ l, l ∉ domainLinks (Pi.single · 1)
      (maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m 0 :
        Set (ι → ZMod (towerSize L N K))) := by
    rintro l ⟨p, hp, -⟩
    obtain ⟨y, hy⟩ := p.corners_nonempty (e := (Pi.single · 1))
    simpa [hΩ] using hp hy
  have hS (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
      plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1 1 l = 0 :=
    plaquetteDivergence_one _ _ l
  have h1 : (1 : LevelField ι n L N K) ∈ (domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m) K
      (↑(maximalDomainsUpTo L N K M₁ ϱ (∅ : Set (ι → ZMod (towerSize L N K))) m 0) :
        Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField :=
    one_mem_preimage_domainRegularSet hS _ K _ (fun _ _ ↦ hε₀) fun _ _ ↦ hε₀
  refine ⟨⟨analyticOnNhd_const, fun B _ _ V _ ↦ ⟨1, ⟨⟨h1, ?_, fun U' _ _ ↦ ?_⟩,
    fun m' _ x _ hx ↦ ?_⟩,
    fun l hl ↦ absurd hl (hlinks l)⟩⟩,
    fun B _ _ V _ W W' _ _ l hl ↦ absurd hl (hlinks l)⟩
  · funext i b
    have hb := ((mem_retainedBonds).1 b.2).1
    simp [levelSites, hΩ] at hb
  · have hc (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) :
        p.corners (Pi.single · 1) ≠ ∅ :=
      p.corners_nonempty.ne_empty
    simp [domainWilsonAction, hΩ, hc]
  · simp [domainCoarseSites, hΩ] at hx

/-- **Witness**: the flat pair `(1, 0)` lies in Bałaban's spaces, for positive constants,
separation `ϱ ≥ L` (CMP 99 (1.4)) and big blocks `M₁` dividing the cubes `M L^j` of `X`: every
axial continuation is flat at `0` (a minimiser for the flat data has zero action), and so is every
real axial minimiser for a field equal to `1` on the links meeting `X` (DATA-X,
`mixedData_truncatedDomains_maximalDomains_congr`). -/
theorem one_mem_balabanSet [Nonempty n] {ε₀ ϱ b α₀ α₁ : ℝ} {M₁ M j : ℕ} {side : ℕ → ℕ}
    {Xc : Finset (ι → ZMod (cubeCount (towerSize L N K) M L j))} (hε₀ : 0 < ε₀) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hb : 0 < b) (hϱ : (L : ℝ) ≤ ϱ) (hM : M₁ ∣ M * L ^ j) :
    ((1, 0) : ConfigPair (ι → ZMod (towerSize L N K)) ι (Matrix n n ℂ)) ∈
      balabanSet L N K ε₀ ϱ b M₁ side M α₀ α₁ j Xc := by
  set Ξ := domainSites (towerSize L N K) M L j Xc with hΞ
  have hξ : 0 < levelSpacing L j := levelSpacing_pos (NeZero.pos L) j
  have hc : 0 < α₀ * levelSpacing L j ^ 2 := by positivity
  -- a plaquette meeting `X̃^{-2}` is contained in `Ω 0 = X`
  have hin (m : ℕ) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
      (hp : p.Meets (Pi.single · 1) (cubeSites (M * L ^ j) (cubeCount (towerSize L N K) M L j)
        (cubeInterior 2 (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))))) :
      p.corners (Pi.single · 1) ⊆
        (maximalDomainsUpTo L N K M₁ ϱ Ξ m 0 : Set (ι → ZMod (towerSize L N K))) := by
    rw [coe_maximalDomainsUpTo_zero M₁ ϱ Ξ m]
    exact LatticePlaquette.corners_subset_cubeSites_of_meets
      (hp.mono (cubeSites_mono _ _ (cubeInterior_anti (by norm_num) _)))
  refine ⟨1, fun _ ↦ Subgroup.one_mem _, 1, 0, ?_, fun m hm1 hmj ↦ ⟨fun F hF ↦ ?_,
    fun V hV W hW ↦ ?_⟩⟩
  · rw [pairGaugeTransform_one]
    refine ⟨fun _ ↦ (specialUnitarySubgroup n).one_mem, fun l _ ↦ ⟨zero_mem _, ?_⟩,
      ⟨plaquettesNearOne_one _ hc, hasCubeGauge_one _ hb⟩,
      ⟨fun l _ ↦ by simpa using hα₁, fun l ν _ ↦ by simpa using hα₁⟩,
      fun p _ ↦ by simpa [plaquetteHolonomy, squareHolonomy] using hc,
      fun l _ ↦ ⟨zero_mem _, by simpa using hα₀⟩⟩
    rw [twistedField_zero]
    simp
  · have hc₂ : 0 < α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    rw [twistParam_zero]
    obtain ⟨W, hW, hFW⟩ := hF.2 0 (zero_mem_twistTube _ _ hα₁ Ξ) (fun _ ↦ Submodule.zero_mem _) 1
      (fun l _ ↦ by rw [twistedField_coe_zero]; simp)
    refine (towerBounds_congr _ _ _ _ (closedStar_subset_iff.2 (hin m)) fun l hl ↦
      Units.ext ((hFW l hl).trans (coe_toUnits_toUnitaryLevelField W l).symm)).2 ?_
    exact towerBounds_of_flat _ _ hc hc₂
      fun p hp ↦ plaquetteHolonomy_eq_one_of_isDomainMinimiser hε₀ hW.1
        (fun l ↦ plaquetteDivergence_one _ _ l) (hin m p hp)
  · have hc₂ : 0 < α₀ * ((L : ℝ) ^ m * levelSpacing L j) ^ 2 := by
      have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
      positivity
    -- DATA-X: the data of `V` are those of the flat field
    have hΞ' : ∀ x y : ι → ZMod (towerSize L N K), (∀ μ, (x μ).val / M₁ = (y μ).val / M₁) →
        x ∈ Ξ → y ∈ Ξ := by
      obtain ⟨c, hc⟩ := hM
      intro x y hxy hx
      have hidx : cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y =
          cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) x := by
        funext μ
        simp only [cubeIndex, hc, ← Nat.div_div_eq_div_mul, hxy μ]
      change cubeIndex (M * L ^ j) (cubeCount (towerSize L N K) M L j) y ∈
        (Xc : Set (ι → ZMod (cubeCount (towerSize L N K) M L j)))
      rw [hidx]
      exact hx
    have hV1 : ∀ l, l.Meets (Pi.single · 1) Ξ → V l = (1 : LevelField ι n L N K) l := by
      intro l hl
      exact Subtype.ext (by simpa using toUnitaryLevelField_eq_iff.1 (hV l hl))
    rw [mixedData_maximalDomainsUpTo_congr hϱ hΞ' m hV1] at hW
    exact towerBounds_of_flat _ _ hc hc₂
      fun p hp ↦ plaquetteHolonomy_eq_one_of_isDomainMinimiser hε₀ hW.1
        (fun l ↦ plaquetteDivergence_one _ _ l) (hin m p hp)

end Literal

end LargeField

end LatticeGauge

/-- info: 'LatticeGauge.LargeField.IsAxialContinuation.towerBounds_iff' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.IsAxialContinuation.towerBounds_iff

/-- info: 'LatticeGauge.isPreconnected_twistTube' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.isPreconnected_twistTube
