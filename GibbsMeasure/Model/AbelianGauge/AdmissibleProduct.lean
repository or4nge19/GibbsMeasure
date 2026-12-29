/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ConfigurationLift
public import GibbsMeasure.Specification.RandomField.Placement
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.Berezin
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import GibbsMeasure.Mathlib.MeasureTheory.Integral.PeriodicBox
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Face
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Admissible products of local observables

The local observables of [QED3, §subsec:slab-local] on the covering lattice `ℤⁿ⁺¹`. The fermion
sites are the chamber sites `x = (v, σ, α)` of `ℤⁿ⁺¹` (photon site `π x = v`, signed permutation,
spin), the Grassmann algebra `Gr(𝒳)` is the exterior algebra of the free module on the generators
`ψ_x, ψ̄_x` (`CoverGen`), and `a_Ψ(x)` is the coefficient of the ordered monomial `Ψ`
(`coverCoeff`).
For a box `B = y + [-ρ, ρ]ⁿ⁺¹` (`cube y ρ`), `B^{(j)}` are the lattice `j`-cells contained in `B`
(`cellsIn`; the cells of the integer box `∏_μ [⌈y_μ - ρ⌉, ⌊y_μ + ρ⌋]`, `cellsIn_cube_eq_boxCells`)
and `𝒳(B) = {x : π x + [-½, ½]ⁿ⁺¹ ⊆ B}` (`boxSites`).

* `𝒢(B)` (`boxObs`): the maps `G` of the real potentials `Â` reading only `B^{(1)}`, with values in
  `Gr(𝒳(B))`, Borel coefficients, gauge invariant ([QED3, eq:slab-box-gauge])
  `a_Ψ(Â - dλ) e^{iq⟨λ, 𝔮(Ψ)⟩} = a_Ψ(Â)` (`chargePairing`, `q = 2π / r`), and of growth
  ([QED3, eq:slab-box-growth]) `|a_Ψ(Â)| ≤ C e^{(1/2 - ε) ∑_{B^{(2)}} (dÂ)²}`, `ε > 0`.
  `𝒢^{ev}(B)` (`boxObsEven`) is its even subspace; `1 ∈ 𝒢^{ev}(B)` (`one_mem_boxObsEven`).
  `G ∈ 𝒢(B)` reads its value at any lift on `B` (`liftRead_eq_of_mem_boxObs`).
* Boxes **embed disjointly** in a period group `Γ` (`EmbedsDisjointly`) when each embeds and the
  translates `B_j + γ` for distinct pairs `(j, γ)` are disjoint; for `Γ = ⊥` this is pairwise
  disjointness (`embedsDisjointly_bot_iff`), and placements embed disjointly
  (`IsPlacement.embedsDisjointly`).
* `𝒜_Γ(U)` (`admissible`): the span of the products ([QED3, eq:slab-admissible-product])
  `Â ↦ Φ(dÂ) ∏_j G_j(Â)` with boxes `B_j ⊆ U` embedding disjointly in `Γ`, `G_j ∈ 𝒢^{ev}(B_j)` and
  `Φ` a bounded Borel function of finitely many curvature values at plaquettes contained in `U`.
  `𝒜(U)` of the source is `𝒜_⊥(U)`, and `𝒜_Γ(U) = 𝒜(U)` when `U` embeds in `Γ`
  (`admissible_eq_bot_of_embeds`; `Embeds.embedsDisjointly`); `1 ∈ 𝒜_Γ(U)`
  (`one_mem_admissible`) and
  `𝒢^{ev}(B) ⊆ 𝒜_Γ(U)` for an embedded box `B ⊆ U` (`mem_admissible_of_mem_boxObsEven`).
* The evaluation on a quotient `ℤⁿ⁺¹ → X` (`quotRead`): the value at a lift of the configuration
  on `ℤⁿ⁺¹` (`liftRead`), followed by the quotient homomorphism on the fermion generators
  (`coverQuot`); `quotRead p r 1 = 1` (`quotRead_one`). The local observables and the admissible
  products are invariant under the integer gauges `Â ↦ Â + r d l`
  (`add_mul_coboundary_of_mem_boxObs`, `add_mul_coboundary_of_mem_admissible`), so the
  evaluation is the value at any lift on `ℤⁿ⁺¹` (`quotRead_eq_of_isLiftOn`); a product
  `Φ(dÂ) ∏_j G_j(Â)` reads one lift `Ã_j` for every box: `Φ(F(c) ∘ p) ∏_j ι_p(G_j(Ã_j))`
  (`quotRead_smul_prod_eq`).
* **The Borel lift on a box** (`boxDataLift`, [QED3, §subsec:slab-local]) of any frame `n`
  (`boxCells n lo hi`: the coordinate boxes at `n = coordFrame`, the diagonal ones at
  `n = diagFrame`): from link phases `θ` and a plaquette field `F` read through `φ : ℤᵈ → Y`, the
  representatives `A♭ ∈ [0, r)` of the phases (`torusRep`) plus `r m`, `m` an integer cochain with
  `d m = ⌊(F ∘ φ - d A♭) / r⌋` on the plaquettes of the box. It has the phases `θ`
  (`coe_boxDataLift`), the field `F` on the box when `F ∘ φ - d A♭ ∈ r d ℤ` there
  (`coboundary_boxDataLift`), so for the data of a configuration it is a lift on the box
  (`isLiftOn_boxDataLift`); it reads only the data of the box (`boxDataLift_eq_of_eqOn`; faces of
  box cells are box cells, `face_mem_boxCells`, as a face lies in the cube of its cell:
  `cellMin_le_cellMin_face`, `cellMax_face_le_cellMax`). For a separating frame the box has
  finitely many cells (`finite_boxCells`; `finite_boxCells_coordFrame`), `m` is a function of these
  finitely many integers and the lift is measurable (`measurable_boxDataLift`). The source builds
  its Borel lift by the tree recursion (eq:slab-lift-recursion); any Borel lift serves.

## References

* [QED3] the QED₃ manuscript of the paper host (`QED3/QED3.tex`, 31a47c5), §`subsec:slab-local`,
  `eq:slab-box-growth`, `eq:slab-box-gauge`, `eq:slab-admissible-product` (provenance: [LP1]
  `LPM1.tex`, §4.1).
-/

@[expose] public section

noncomputable section

open Module MeasureTheory CubicalCochain CubicalCell Set

open scoped Pointwise

namespace CubicalCochain

variable {ι : Type*}

/-- **The lattice `k`-cells contained in a set** `S` of `ℝⁱ`: those whose closed cube lies in `S`
(`B^{(k)}` for a box `B`). -/
def cellsIn [Fintype ι] [DecidableEq ι] (S : Set (ι → ℝ)) (k : ℕ) : Set (CubicalCell (ι → ℤ) ι k) :=
  {c | cellSet c ⊆ S}

/-- **The cells of a box are the cells of its integer box** ([QED3, §subsec:slab-local]):
`B = y + [-ρ, ρ]ⁱ` and `∏_μ [⌈y_μ - ρ⌉, ⌊y_μ + ρ⌋]` contain the same lattice cells. -/
theorem cellsIn_cube_eq_boxCells [LinearOrder ι] [Fintype ι] (y : ι → ℝ) (ρ : ℝ) (k : ℕ) :
    cellsIn (cube y ρ) k = boxCells coordFrame (fun μ ↦ 2 * ⌈y μ - ρ⌉ - 1)
      (fun μ ↦ 2 * ⌊y μ + ρ⌋ + 1) k := by
  ext c
  rw [AbelianGauge.mem_boxCells_coordFrame_iff]
  simp only [cellsIn, Set.mem_ofPred_eq]
  have hlo : intVec c.site ∈ cellSet c := fun i ↦
    ⟨fun _ ↦ ⟨le_rfl, by simp [intVec]⟩, fun _ ↦ rfl⟩
  have hhi : (fun i ↦ (c.site i : ℝ) + if i ∈ (c.dirs : Finset ι) then 1 else 0) ∈ cellSet c :=
    fun i ↦ ⟨fun hi ↦ by simp [hi], fun hi ↦ by simp [hi]⟩
  constructor
  · intro h μ
    have h0 := abs_le.1 (h hlo μ)
    have h1 := abs_le.1 (h hhi μ)
    simp only [intVec] at h0
    have e0 : ⌈y μ - ρ⌉ ≤ c.site μ := Int.ceil_le.2 (by linarith [h0.1])
    by_cases hμ : μ ∈ (c.dirs : Finset ι)
    · simp only [hμ, ↓reduceIte] at h1 ⊢
      have e1 : c.site μ + 1 ≤ ⌊y μ + ρ⌋ := Int.le_floor.2 (by push_cast; linarith [h1.2])
      omega
    · simp only [hμ, ↓reduceIte, add_zero] at h1 ⊢
      have e1 : c.site μ ≤ ⌊y μ + ρ⌋ := Int.le_floor.2 (by linarith [h1.2])
      omega
  · intro h x hx μ
    obtain ⟨h0, h1⟩ := h μ
    have e0 : y μ - ρ ≤ c.site μ := Int.ceil_le.1 (by omega)
    rw [abs_le]
    by_cases hμ : μ ∈ (c.dirs : Finset ι)
    · simp only [hμ, ↓reduceIte] at h1
      have e1 : ((c.site μ + 1 : ℤ) : ℝ) ≤ y μ + ρ := Int.le_floor.1 (by omega)
      push_cast at e1
      obtain ⟨a, b⟩ := (hx μ).1 hμ
      constructor <;> linarith
    · simp only [hμ, ↓reduceIte, add_zero] at h1
      have e1 : ((c.site μ : ℤ) : ℝ) ≤ y μ + ρ := Int.le_floor.1 (by omega)
      rw [(hx μ).2 hμ]
      constructor <;> linarith

/-- **A family of sets embeds disjointly in a period lattice** ([QED3, §subsec:slab-local]): each
set embeds, and the period translates `B_j + γ` indexed by distinct pairs `(j, γ)` are pairwise
disjoint. -/
def EmbedsDisjointly (Γ : AddSubgroup (ι → ℤ)) {κ : Type*} (B : κ → Set (ι → ℝ)) : Prop :=
  (∀ j, Embeds Γ (B j)) ∧
    ∀ j j', ∀ γ ∈ Γ, (j ≠ j' ∨ γ ≠ 0) → Disjoint ((· + intVec γ) '' B j) (B j')

/-- **The images of a box under a placement embed disjointly.** -/
theorem IsPlacement.embedsDisjointly [DecidableEq ι] {Γ : AddSubgroup (ι → ℤ)} {B : Set (ι → ℝ)}
    {κ : Type*} {g : κ → AffineSignedPerm ι} (h : IsPlacement Γ B g) :
    EmbedsDisjointly Γ fun j ↦ g j • B :=
  ⟨h.embeds, h.disjoint⟩

theorem image_add_intVec_zero (S : Set (ι → ℝ)) : (· + intVec 0) '' S = S := by
  have h : (fun x : ι → ℝ ↦ x + intVec 0) = id := funext fun x ↦ by
    ext i
    simp [intVec]
  rw [h, Set.image_id]

/-- **Embedding disjointly in the trivial group is pairwise disjointness.** -/
theorem embedsDisjointly_bot_iff {κ : Type*} {B : κ → Set (ι → ℝ)} :
    EmbedsDisjointly ⊥ B ↔ Pairwise fun j j' ↦ Disjoint (B j) (B j') := by
  refine ⟨fun h j j' hjj' ↦ ?_, fun h ↦ ⟨fun j γ hγ h0 ↦ absurd (AddSubgroup.mem_bot.1 hγ) h0,
    fun j j' γ hγ hne ↦ ?_⟩⟩
  · have h' := h.2 j j' 0 (zero_mem _) (Or.inl hjj')
    rwa [image_add_intVec_zero] at h'
  · obtain rfl := AddSubgroup.mem_bot.1 hγ
    rw [image_add_intVec_zero]
    exact h (hne.resolve_right (not_not.2 rfl))

/-- An embedded set is disjoint from its nonzero period translates. -/
theorem Embeds.disjoint_image {Γ : AddSubgroup (ι → ℤ)} {S : Set (ι → ℝ)} (h : Embeds Γ S)
    {γ : ι → ℤ} (hγ : γ ∈ Γ) (h0 : γ ≠ 0) : Disjoint ((· + intVec γ) '' S) S := by
  have hS : S ⊆ S + cube 0 1 := fun x hx ↦ ⟨x, hx, 0, fun i ↦ by simp, add_zero x⟩
  exact (h γ hγ h0).symm.mono (Set.image_mono hS) hS

/-- **One embedded set embeds disjointly.** -/
theorem embedsDisjointly_unique {Γ : AddSubgroup (ι → ℤ)} {κ : Type*} [Subsingleton κ]
    {B : κ → Set (ι → ℝ)} (h : ∀ j, Embeds Γ (B j)) : EmbedsDisjointly Γ B :=
  ⟨h, fun j j' γ hγ hne ↦ by
    obtain rfl := Subsingleton.elim j j'
    exact (h j).disjoint_image hγ (hne.resolve_left (not_not.2 rfl))⟩

/-- **Boxes embedding disjointly are pairwise disjoint.** -/
theorem EmbedsDisjointly.pairwise_disjoint {Γ : AddSubgroup (ι → ℤ)} {κ : Type*}
    {B : κ → Set (ι → ℝ)} (h : EmbedsDisjointly Γ B) :
    Pairwise fun j j' ↦ Disjoint (B j) (B j') := fun j j' hjj' ↦ by
  have h' := h.2 j j' 0 (zero_mem _) (Or.inl hjj')
  rwa [image_add_intVec_zero] at h'

/-- **Pairwise disjoint subsets of an embedded set embed disjointly.** -/
theorem Embeds.embedsDisjointly {Γ : AddSubgroup (ι → ℤ)} {U : Set (ι → ℝ)} (hU : Embeds Γ U)
    {κ : Type*} {B : κ → Set (ι → ℝ)} (hB : ∀ j, B j ⊆ U)
    (hd : Pairwise fun j j' ↦ Disjoint (B j) (B j')) : EmbedsDisjointly Γ B := by
  refine ⟨fun j ↦ hU.mono (hB j), fun j j' γ hγ hne ↦ ?_⟩
  by_cases h0 : γ = 0
  · subst h0
    rw [image_add_intVec_zero]
    exact hd (hne.resolve_right (not_not.2 rfl))
  · exact (hU.disjoint_image hγ h0).mono (Set.image_mono (hB j)) (hB j')

/-- **The faces of a cell lie in its cube**: the least value of a linear form on a face is at
least its least value on the cell. -/
theorem cellMin_le_cellMin_face [LinearOrder ι] [Fintype ι] (w : ι → ℤ) {k : ℕ}
    (c : CubicalCell (ι → ℤ) ι (k + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    cellMin w c ≤ cellMin w (c.face (fun i ↦ Pi.single i 1) j b) := by
  have hj : (j : ι) ∈ (c.dirs : Finset ι) := j.2
  have hs : ∑ i, w i * (c.face (fun i ↦ Pi.single i 1) j b).site i =
      ∑ i, w i * c.site i + if b then w j else 0 := by
    cases b <;> simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [cellMin, cellMin, hs, face_dirs, ← Finset.add_sum_erase _ _ hj]
  have := min_le_left 0 (w j)
  have := min_le_right 0 (w j)
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

/-- **The faces of a cell lie in its cube**: the greatest value of a linear form on a face is at
most its greatest value on the cell. -/
theorem cellMax_face_le_cellMax [LinearOrder ι] [Fintype ι] (w : ι → ℤ) {k : ℕ}
    (c : CubicalCell (ι → ℤ) ι (k + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    cellMax w (c.face (fun i ↦ Pi.single i 1) j b) ≤ cellMax w c := by
  have hj : (j : ι) ∈ (c.dirs : Finset ι) := j.2
  have hs : ∑ i, w i * (c.face (fun i ↦ Pi.single i 1) j b).site i =
      ∑ i, w i * c.site i + if b then w j else 0 := by
    cases b <;> simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
  rw [cellMax, cellMax, hs, face_dirs, ← Finset.add_sum_erase _ _ hj]
  have := le_max_left 0 (w j)
  have := le_max_right 0 (w j)
  cases b <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> linarith

/-- **The faces of a cell of a slab are cells of the slab.** -/
theorem face_mem_slabCells [LinearOrder ι] [Fintype ι] {w : ι → ℤ} {lo hi : ℤ} {k : ℕ}
    {c : CubicalCell (ι → ℤ) ι (k + 1)} (hc : c ∈ slabCells w lo hi (k + 1))
    (j : (c.dirs : Finset ι)) (b : Bool) :
    c.face (fun i ↦ Pi.single i 1) j b ∈ slabCells w lo hi k :=
  ⟨hc.1.trans_le (by linarith [cellMin_le_cellMin_face w c j b]),
    lt_of_le_of_lt (by linarith [cellMax_face_le_cellMax w c j b]) hc.2⟩

/-- **The faces of a cell of a box are cells of the box**, in any frame `n`. -/
theorem face_mem_boxCells [LinearOrder ι] [Fintype ι] {α : Type*} {n : α → ι → ℤ}
    {lo hi : α → ℤ} {k : ℕ} {c : CubicalCell (ι → ℤ) ι (k + 1)}
    (hc : c ∈ boxCells n lo hi (k + 1)) (j : (c.dirs : Finset ι)) (b : Bool) :
    c.face (fun i ↦ Pi.single i 1) j b ∈ boxCells n lo hi k := fun a ↦
  face_mem_slabCells (hc a) j b

/-- **A box of a separating frame has finitely many cells**: the frame heights of the sites of its
cells are bounded, and a separating frame determines the site by its heights. -/
theorem finite_boxCells [LinearOrder ι] [Fintype ι] {α : Type*} [Finite α] {n : α → ι → ℤ}
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y)
    (lo hi : α → ℤ) (k : ℕ) : (boxCells n lo hi k).Finite := by
  have hS : (Set.pi univ fun a ↦ Icc (lo a / 2) (hi a / 2) : Set (α → ℤ)).Finite :=
    Set.Finite.pi fun a ↦ Set.finite_Icc _ _
  have hS' : ((fun x a ↦ dotInt (n a) x) ⁻¹'
      (Set.pi univ fun a ↦ Icc (lo a / 2) (hi a / 2)) : Set (ι → ℤ)).Finite :=
    hS.preimage fun x _ y _ h ↦ hsep x y fun a ↦ congrFun h a
  refine ((hS'.prod (Set.toFinite univ)).image CubicalCell.equivProd.symm).subset fun c hc ↦ ?_
  refine ⟨(c.site, c.dirs), ⟨fun a _ ↦ ?_, mem_univ _⟩, rfl⟩
  have h1 := (hc a).1
  have h2 := (hc a).2
  have h3 := cellMin_le_dotInt_site (n a) c
  have h4 := dotInt_site_le_cellMax (n a) c
  change lo a / 2 ≤ dotInt (n a) c.site ∧ dotInt (n a) c.site ≤ hi a / 2
  omega

/-- **A box of `ℤᵈ` has finitely many cells** (`finite_boxCells` at the coordinate frame). -/
theorem finite_boxCells_coordFrame [LinearOrder ι] [Fintype ι] (lo hi : ι → ℤ) (k : ℕ) :
    (boxCells coordFrame lo hi k).Finite :=
  finite_boxCells coordFrame_separates lo hi k

end CubicalCochain

namespace AbelianGauge

variable {n : ℕ} {s : Type*}

variable (n s) in
/-- **The fermion generators of the covering lattice** `ℤⁿ⁺¹`: `ψ_x, ψ̄_x` (index `0, 1`) at the
chamber sites `x = (v, σ, α)` (photon site `v`, signed permutation `σ`, spin `α`). -/
abbrev CoverGen := (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2

/-- **The fermion sites of a box** `B`: `𝒳(B) = {x : π x + [-½, ½]ⁿ⁺¹ ⊆ B}`. -/
def boxSites (B : Set (Fin (n + 1) → ℝ)) :
    Set (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :=
  {x | cube (intVec x.1.1) (1 / 2) ⊆ B}

/-- **The charge pairing** `⟨λ, 𝔮(Ψ)⟩` of a real gauge `λ` of the photon sites and a monomial `Ψ`:
`λ(π x)` for each `ψ_x` and `-λ(π x)` for each `ψ̄_x` of `Ψ`. -/
def chargePairing (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℝ)
    (Ψ : Finset (CoverGen n s)) : ℝ :=
  ∑ g ∈ Ψ, ![1, -1] (ofLex g).2 * l (vertexEquiv (ofLex g).1.1.1)

/-- **An integer gauge has trivial charge characters**: `⟨-r l, 𝔮(Ψ)⟩ ∈ rℤ` for an integer `l`. -/
theorem coe_chargePairing_neg_mul_intCast (r : ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) (Ψ : Finset (CoverGen n s)) :
    ((chargePairing (fun v ↦ -(r * (l v : ℝ))) Ψ : ℝ) : AddCircle r) = 0 := by
  have hs : ∀ i : Fin 2, ((![1, -1] i : ℤ) : ℝ) = ![1, -1] i := fun i ↦ by
    fin_cases i <;> simp
  have h : chargePairing (fun v ↦ -(r * (l v : ℝ))) Ψ = r * ((-∑ g ∈ Ψ,
      ![1, -1] (ofLex g).2 * l (vertexEquiv (ofLex g).1.1.1) : ℤ) : ℝ) := by
    simp only [chargePairing, Int.cast_neg, Int.cast_sum, Int.cast_mul, hs, Finset.mul_sum,
      ← Finset.sum_neg_distrib, mul_neg]
    exact Finset.sum_congr rfl fun g _ ↦ by ring
  rw [h]
  exact coe_mul_intCast_eq_zero _

/-- The integer gauge `Â ↦ Â + r d l` is the real gauge `λ = -r l`. -/
theorem sub_coboundary_neg_mul_intCast (r : ℝ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) :
    Â - coboundary (fun i ↦ Pi.single i 1) 0 (fun v ↦ -(r * (l v : ℝ))) =
      Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b := by
  have h : (fun v ↦ -(r * (l v : ℝ))) = -fun v ↦ r * (l v : ℝ) := rfl
  rw [h, map_neg, coboundary_mul_intCast, sub_neg_eq_add]

section Coeff

variable [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]

/-- **The coefficient `a_Ψ`** of `x = ∑_Ψ a_Ψ Ψ` in the ordered monomials of the generators. -/
def coverCoeff (Ψ : Finset (CoverGen n s)) : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) →ₗ[ℂ] ℂ :=
  Finsupp.lapply Ψ ∘ₗ ((Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra.repr :
    ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) →ₗ[ℂ] Finset (CoverGen n s) →₀ ℂ)

theorem coverCoeff_one (Ψ : Finset (CoverGen n s)) :
    coverCoeff Ψ 1 = if ∅ = Ψ then 1 else 0 := by
  rw [coverCoeff, LinearMap.comp_apply,
    ← ExteriorAlgebra.basis_empty (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _)]
  simp [Finsupp.single_apply]

/-- **Elements with equal coefficients are equal.** -/
theorem ext_coverCoeff {x x' : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)}
    (h : ∀ Ψ, coverCoeff Ψ x = coverCoeff Ψ x') : x = x' :=
  (Finsupp.basisSingleOne : Basis (CoverGen n s) ℂ _).ExteriorAlgebra.ext_elem h

variable (s) in
/-- **The local observables of a box** `B = y + [-ρ, ρ]ⁿ⁺¹` ([QED3, §subsec:slab-local], `𝒢(B)`):
the maps `G` of the real potentials `Â` of `ℤⁿ⁺¹` that read only the links of `B^{(1)}`, with
values in `Gr(𝒳(B))`, Borel coefficients, gauge invariant ([QED3, eq:slab-box-gauge])
`a_Ψ(Â - dλ) e^{iq⟨λ, 𝔮(Ψ)⟩} = a_Ψ(Â)` for every real `λ` (`e^{iqt}` the character
`(t : AddCircle r).toCircle`, `q = 2π / r`), and of growth ([QED3, eq:slab-box-growth])
`|a_Ψ(Â)| ≤ C e^{(1/2 - ε) ∑_{σ ∈ B^{(2)}} (dÂ)_σ²}` for some `C` and `ε > 0`. -/
def boxObs (r : ℝ) (y : Fin (n + 1) → ℝ) (ρ : ℝ) :
    Submodule ℂ ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) where
  carrier := {G | (∀ Â Â', (∀ b ∈ cellsIn (cube y ρ) 1, Â b = Â' b) → G Â = G Â') ∧
    (∀ Â Ψ, (∃ g ∈ Ψ, (ofLex g).1 ∉ boxSites (cube y ρ)) → coverCoeff Ψ (G Â) = 0) ∧
    (∀ Ψ, Measurable fun Â ↦ coverCoeff Ψ (G Â)) ∧
    (∀ l Â Ψ, coverCoeff Ψ (G (Â - coboundary (fun i ↦ Pi.single i 1) 0 l)) *
      (AddCircle.toCircle (chargePairing l Ψ : AddCircle r) : ℂ) = coverCoeff Ψ (G Â)) ∧
    ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ Â Ψ, ‖coverCoeff Ψ (G Â)‖ ≤
      C * Real.exp ((1 / 2 - ε) * ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1),
        coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2)}
  add_mem' := by
    rintro G₁ G₂ ⟨h1l, h1s, h1m, h1g, C₁, ε₁, hC₁, hε₁, h1b⟩
      ⟨h2l, h2s, h2m, h2g, C₂, ε₂, hC₂, hε₂, h2b⟩
    refine ⟨fun Â Â' h ↦ ?_, fun Â Ψ h ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_,
      C₁ + C₂, min ε₁ ε₂, add_nonneg hC₁ hC₂, lt_min hε₁ hε₂, fun Â Ψ ↦ ?_⟩
    · simp only [Pi.add_apply, h1l Â Â' h, h2l Â Â' h]
    · simp only [Pi.add_apply, map_add, h1s Â Ψ h, h2s Â Ψ h, add_zero]
    · simp only [Pi.add_apply, map_add]
      exact (h1m Ψ).add (h2m Ψ)
    · simp only [Pi.add_apply, map_add, add_mul, h1g, h2g]
    · have hS : 0 ≤ ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1),
          coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2 :=
        finsum_nonneg fun σ ↦ finsum_nonneg fun _ ↦ sq_nonneg _
      have hexp : ∀ ε', min ε₁ ε₂ ≤ ε' → Real.exp ((1 / 2 - ε') *
          ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2) ≤
          Real.exp ((1 / 2 - min ε₁ ε₂) * ∑ᶠ σ ∈ cellsIn (cube y ρ) (1 + 1),
            coboundary (fun i ↦ Pi.single i 1) 1 Â σ ^ 2) := fun ε' hε' ↦
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) hS)
      simp only [Pi.add_apply, map_add]
      refine (norm_add_le _ _).trans ?_
      rw [add_mul]
      exact add_le_add ((h1b Â Ψ).trans (mul_le_mul_of_nonneg_left (hexp ε₁ (min_le_left _ _))
        hC₁)) ((h2b Â Ψ).trans (mul_le_mul_of_nonneg_left (hexp ε₂ (min_le_right _ _)) hC₂))
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ ↦ by simp,
    fun _ _ _ ↦ by simp, 0, 1, le_rfl, one_pos, fun _ _ ↦ by simp⟩
  smul_mem' := by
    rintro c G ⟨hl, hs, hm, hg, C, ε, hC, hε, hb⟩
    refine ⟨fun Â Â' h ↦ ?_, fun Â Ψ h ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_,
      ‖c‖ * C, ε, mul_nonneg (norm_nonneg c) hC, hε, fun Â Ψ ↦ ?_⟩
    · simp only [Pi.smul_apply, hl Â Â' h]
    · simp only [Pi.smul_apply, map_smul, hs Â Ψ h, smul_zero]
    · simp only [Pi.smul_apply, map_smul, smul_eq_mul]
      exact (hm Ψ).const_mul c
    · simp only [Pi.smul_apply, map_smul, smul_eq_mul, mul_assoc, hg]
    · simp only [Pi.smul_apply, map_smul, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hb Â Ψ) (norm_nonneg c)

variable (s) in
/-- **The even local observables of a box** ([QED3, §subsec:slab-local], `𝒢^{ev}(B)`). -/
def boxObsEven (r : ℝ) (y : Fin (n + 1) → ℝ) (ρ : ℝ) :
    Submodule ℂ ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :=
  boxObs s r y ρ ⊓ Submodule.pi Set.univ fun _ ↦
    Subalgebra.toSubmodule (CliffordAlgebra.even (0 : QuadraticForm ℂ (CoverGen n s →₀ ℂ)))

/-- **The constant `1` is an even local observable of every box.** -/
theorem one_mem_boxObsEven (r : ℝ) (y : Fin (n + 1) → ℝ) (ρ : ℝ) :
    (1 : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) ∈ boxObsEven s r y ρ := by
  refine ⟨⟨fun _ _ _ ↦ rfl, fun Â Ψ hΨ ↦ ?_, fun Ψ ↦ ?_, fun l Â Ψ ↦ ?_, 1, 1 / 2,
    zero_le_one, one_half_pos, fun Â Ψ ↦ ?_⟩, Submodule.mem_pi.2 fun _ _ ↦ Subalgebra.one_mem _⟩
  · obtain ⟨g, hg, -⟩ := hΨ
    simp [coverCoeff_one, (Finset.ne_empty_of_mem hg).symm]
  · simp
  · rw [Pi.one_apply, Pi.one_apply, coverCoeff_one]
    split_ifs with hΨ
    · subst hΨ
      simp [chargePairing]
    · rw [zero_mul]
  · rw [Pi.one_apply, coverCoeff_one, sub_self, zero_mul, Real.exp_zero, mul_one]
    split_ifs <;> simp

variable (s) in
/-- **The admissible products** of an open set `U` embedding disjointly in `Γ` ([QED3,
eq:slab-admissible-product], `𝒜(U)` at `Γ = ⊥`): the span of the maps
`Â ↦ Φ(dÂ) ∏_j G_j(Â)`, where the boxes `B_j = y_j + [-ρ_j, ρ_j]ⁿ⁺¹ ⊆ U` embed disjointly in `Γ`,
`G_j ∈ 𝒢^{ev}(B_j)`, and `Φ` is a bounded Borel function of the curvature values at a finite set of
plaquettes contained in `U`. -/
def admissible (r : ℝ) (Γ : AddSubgroup (Fin (n + 1) → ℤ)) (U : Set (Fin (n + 1) → ℝ)) :
    Submodule ℂ ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :=
  Submodule.span ℂ {F | ∃ (k : ℕ) (y : Fin k → Fin (n + 1) → ℝ) (ρ : Fin k → ℝ)
      (G : Fin k → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
        ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
      (Φ : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) → ℂ)
      (P : Finset (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1))),
    (∀ j, cube (y j) (ρ j) ⊆ U) ∧ EmbedsDisjointly Γ (fun j ↦ cube (y j) (ρ j)) ∧
    (∀ j, G j ∈ boxObsEven s r (y j) (ρ j)) ∧ (∀ σ ∈ P, cellSet σ ⊆ U) ∧
    (∀ F F', (∀ σ ∈ P, F σ = F' σ) → Φ F = Φ F') ∧ Measurable Φ ∧ (∃ K, ∀ F, ‖Φ F‖ ≤ K) ∧
    F = fun Â ↦ Φ (coboundary (fun i ↦ Pi.single i 1) 1 Â) • (List.ofFn fun j ↦ G j Â).prod}

/-- **`1` is admissible** (no boxes, `Φ = 1`). -/
theorem one_mem_admissible (r : ℝ) (Γ : AddSubgroup (Fin (n + 1) → ℤ))
    (U : Set (Fin (n + 1) → ℝ)) :
    (1 : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) ∈ admissible s r Γ U :=
  Submodule.subset_span ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, fun _ ↦ 1, ∅, fun j ↦ j.elim0,
    ⟨fun j ↦ j.elim0, fun j ↦ j.elim0⟩, fun j ↦ j.elim0, by simp, fun _ _ _ ↦ rfl,
    measurable_const, ⟨1, fun _ ↦ by simp⟩, funext fun _ ↦ by simp⟩

/-- **An even local observable of a box `B ⊆ U` embedding in `Γ` is admissible.** -/
theorem mem_admissible_of_mem_boxObsEven {r : ℝ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObsEven s r y ρ)
    (hU : cube y ρ ⊆ U) (hΓ : Embeds Γ (cube y ρ)) : G ∈ admissible s r Γ U :=
  Submodule.subset_span ⟨1, fun _ ↦ y, fun _ ↦ ρ, fun _ ↦ G, fun _ ↦ 1, ∅, fun _ ↦ hU,
    embedsDisjointly_unique fun _ ↦ hΓ, fun _ ↦ hG, by simp, fun _ _ _ ↦ rfl,
    measurable_const, ⟨1, fun _ ↦ by simp⟩, funext fun _ ↦ by simp⟩

/-- **On an embedded set the admissible products do not depend on the period group**
([QED3, §subsec:slab-local]): if `U` embeds in `Γ`, pairwise disjoint boxes in `U` embed
disjointly in `Γ`, so `𝒜_Γ(U) = 𝒜(U)` (`𝒜(U) = 𝒜_⊥(U)` of the source): every admissible product
of `U` has a value on the quotient by `Γ`. -/
theorem admissible_eq_bot_of_embeds {r : ℝ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} (hU : Embeds Γ U) : admissible s r Γ U = admissible s r ⊥ U := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono ?_)
  · rintro F ⟨k, y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, hb, rfl⟩
    exact ⟨k, y, ρ, G, Φ, P, hBU, embedsDisjointly_bot_iff.2 hE.pairwise_disjoint, hG, hP, hΦ,
      hm, hb, rfl⟩
  · rintro F ⟨k, y, ρ, G, Φ, P, hBU, hE, hG, hP, hΦ, hm, hb, rfl⟩
    exact ⟨k, y, ρ, G, Φ, P, hBU, hU.embedsDisjointly hBU (embedsDisjointly_bot_iff.1 hE), hG,
      hP, hΦ, hm, hb, rfl⟩

/-- **The local observables are invariant under the integer gauge transformations**
`Â ↦ Â + r d l` (the gauge invariance at `λ = -r l`, whose charge characters are trivial). -/
theorem add_mul_coboundary_of_mem_boxObs {r : ℝ} {y : Fin (n + 1) → ℝ} {ρ : ℝ}
    {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) :
    G (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = G Â := by
  obtain ⟨-, -, -, hg, -⟩ := hG
  refine ext_coverCoeff fun Ψ ↦ ?_
  have h := hg (fun v ↦ -(r * (l v : ℝ))) Â Ψ
  rwa [sub_coboundary_neg_mul_intCast, coe_chargePairing_neg_mul_intCast, AddCircle.toCircle_zero,
    Circle.coe_one, mul_one] at h

/-- **The admissible products are invariant under the integer gauge transformations**
`Â ↦ Â + r d l`: `d (r d l) = 0`, and each factor is invariant. -/
theorem add_mul_coboundary_of_mem_admissible {r : ℝ} {Γ : AddSubgroup (Fin (n + 1) → ℤ)}
    {U : Set (Fin (n + 1) → ℝ)} {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) :
    F (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) = F Â := by
  induction hF using Submodule.span_induction generalizing Â with
  | mem F hF =>
    obtain ⟨k, y, ρ, G, Φ, P, -, -, hG, -, -, -, -, rfl⟩ := hF
    have hd : coboundary (fun i ↦ Pi.single i 1) 1
        (Â + fun b ↦ r * coboundary (fun i ↦ Pi.single i 1) 0 l b) =
          coboundary (fun i ↦ Pi.single i 1) 1 Â := by
      rw [map_add, coboundary_mul_intCast, coboundary_coboundary]
      simp only [Pi.zero_apply, Int.cast_zero, mul_zero]
      exact add_zero _
    simp only [hd, fun j ↦ add_mul_coboundary_of_mem_boxObs (hG j).1 Â l]
  | zero => rfl
  | add F F' _ _ hF hF' => simp only [Pi.add_apply, hF, hF']
  | smul a F _ hF => simp only [Pi.smul_apply, hF]

/-- **A local observable reads its value at any lift on its box** ([QED3, §subsec:slab-local]):
for `G ∈ 𝒢(B)` and a lift `Ã` of `c` on `B^{(1)}`, `B^{(2)}`, the value of `G` at a lift of `c`
on `ℤⁿ⁺¹` is `G Ã` (the box Poincaré lemma and the integer gauge invariance). -/
theorem liftRead_eq_of_mem_boxObs {X : Type*} [AddCommGroup X] {r : ℝ} (hr : r ≠ 0)
    {y : Fin (n + 1) → ℝ} {ρ : ℝ} {G : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : G ∈ boxObs s r y ρ)
    (p : (Fin (n + 1) → ℤ) →+ X) {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Ã : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÃ : IsLiftOn p c (cellsIn (cube y ρ) 1) (cellsIn (cube y ρ) (1 + 1)) Ã) :
    liftRead p G c = G Ã := by
  rw [cellsIn_cube_eq_boxCells, cellsIn_cube_eq_boxCells] at hÃ
  exact liftRead_eq_of_isLiftOn_boxCells hr (fun x i ↦ map_add p x (Pi.single i 1))
    (fun Â l ↦ add_mul_coboundary_of_mem_boxObs hG Â l)
    (fun Â Â' h ↦ hG.1 Â Â' fun b hb ↦ h b (by rwa [cellsIn_cube_eq_boxCells] at hb)) hÃ

end Coeff

/-! ### Evaluation on a quotient -/

variable {X : Type*} [AddCommGroup X] [Fintype X] [Fintype s]

/-- **The quotient homomorphism on the fermion generators** of `p : ℤⁿ⁺¹ → X`:
`ψ_{(v, σ, α)} ↦ ψ_{(p v, σ, α)}`, `ψ̄_{(v, σ, α)} ↦ ψ̄_{(p v, σ, α)}`. -/
def coverQuot (p : (Fin (n + 1) → ℤ) →+ X) :
    ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) →ₐ[ℂ]
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  ExteriorAlgebra.map ((Finsupp.linearEquivFunOnFinite ℂ ℂ _).toLinearMap ∘ₗ
    Finsupp.lmapDomain ℂ ℂ fun g : CoverGen n s ↦
      toLex (((p (ofLex g).1.1.1, (ofLex g).1.1.2), (ofLex g).1.2), (ofLex g).2))

/-- **The evaluation on a quotient** `p : ℤⁿ⁺¹ → X` ([QED3, §subsec:slab-local]): the value of `F`
at a lift of the configuration on `ℤⁿ⁺¹` (`liftRead`), followed by the quotient homomorphism on the
fermion generators (`coverQuot`). -/
def quotRead (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ) :
    ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) →ₗ[ℂ]
    (Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 →
      ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)) where
  toFun F c := coverQuot p (liftRead p F c)
  map_add' _ _ := funext fun _ ↦ map_add (coverQuot p) _ _
  map_smul' a _ := funext fun _ ↦ map_smul (coverQuot p) a _

theorem quotRead_apply (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r F c = coverQuot p (liftRead p F c) :=
  rfl

/-- **The evaluation of `1` is `1`.** -/
theorem quotRead_one (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ) :
    quotRead (s := s) p r 1 = 1 :=
  funext fun _ ↦ map_one (coverQuot p)

/-- **The evaluation of an admissible product is its value at any lift** on `ℤⁿ⁺¹`, followed by
the quotient homomorphism ([QED3, §subsec:slab-local]: independent of the lift). -/
theorem quotRead_eq_of_isLiftOn [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    {r : ℝ} (hr : r ≠ 0) {Γ : AddSubgroup (Fin (n + 1) → ℤ)} {U : Set (Fin (n + 1) → ℝ)}
    {F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hF : F ∈ admissible s r Γ U)
    (p : (Fin (n + 1) → ℤ) →+ X) {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ} (hÂ : IsLiftOn p c univ univ Â) :
    quotRead p r F c = coverQuot p (F Â) := by
  rw [quotRead_apply, liftRead_eq hr (fun Â l ↦ add_mul_coboundary_of_mem_admissible hF Â l) hÂ]

/-- **The evaluation of a product of local observables reads one lift for every box**
([QED3, §subsec:slab-local]): for `G_j ∈ 𝒢(B_j)` and lifts `Ã_j` of `c` on `B_j^{(1)}`,
`B_j^{(2)}`, the evaluation of `Â ↦ Φ(dÂ) ∏_j G_j(Â)` at `c` is
`Φ(F(c) ∘ p) ∏_j ι_p(G_j(Ã_j))`, `ι_p = coverQuot p`. -/
theorem quotRead_smul_prod_eq [LinearOrder (((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s)]
    {r : ℝ} (hr : r ≠ 0) (p : (Fin (n + 1) → ℤ) →+ X) {k : ℕ} {y : Fin k → Fin (n + 1) → ℝ}
    {ρ : Fin k → ℝ} {G : Fin k → (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)} (hG : ∀ j, G j ∈ boxObs s r (y j) (ρ j))
    (Φ : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) → ℂ)
    {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Ã : Fin k → CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÃ : ∀ j, IsLiftOn p c (cellsIn (cube (y j) (ρ j)) 1) (cellsIn (cube (y j) (ρ j)) (1 + 1))
      (Ã j)) :
    quotRead p r (fun Â ↦ Φ (coboundary (fun i ↦ Pi.single i 1) 1 Â) •
        (List.ofFn fun j ↦ G j Â).prod) c =
      Φ (fun σ ↦ fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c ⟨p σ.site, σ.dirs⟩) •
        (List.ofFn fun j ↦ coverQuot p (G j (Ã j))).prod := by
  have hε : IsLiftOn p c univ univ (Classical.epsilon (IsLiftOn p c univ univ)) :=
    Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c)
  have hd : coboundary (fun i ↦ Pi.single i 1) 1 (Classical.epsilon (IsLiftOn p c univ univ)) =
      fun σ ↦ fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c ⟨p σ.site, σ.dirs⟩ :=
    funext fun σ ↦ hε.2 σ (mem_univ σ)
  have hj : ∀ j, G j (Classical.epsilon (IsLiftOn p c univ univ)) = G j (Ã j) := fun j ↦
    liftRead_eq_of_mem_boxObs hr (hG j) p (hÃ j)
  change coverQuot p (Φ (coboundary (fun i ↦ Pi.single i 1) 1
    (Classical.epsilon (IsLiftOn p c univ univ))) • (List.ofFn fun j ↦
      G j (Classical.epsilon (IsLiftOn p c univ univ))).prod) = _
  rw [hd, map_smul, map_list_prod, List.map_ofFn]
  simp only [Function.comp_def, hj]

/-! ### The Borel lift on a box -/

section BoxLift

variable {ι : Type*} [LinearOrder ι] [Fintype ι] {Y : Type*} {r : ℝ} {α : Type*}

variable (r) in
/-- **The Borel lift on a box** ([QED3, §subsec:slab-local]) of link phases `θ` and a plaquette
field `F` of `Y`, read through `φ : ℤᵈ → Y`, on the box `boxCells n lo hi` of a frame `n`: the
representatives `A♭ = torusRep r θ ∘ φ ∈ [0, r)` of the phases plus `r m`, `m` an integer
`1`-cochain with `d m = ⌊(F ∘ φ - d A♭) / r⌋` on the plaquettes of the box (a choice that depends
only on these integers; finitely many for a separating frame, `finite_boxCells`). -/
def boxDataLift [Fact (0 < r)] (φ : (ι → ℤ) → Y) (n : α → ι → ℤ) (lo hi : α → ℤ)
    (d : (CubicalCell Y ι 1 → AddCircle r) × (CubicalCell Y ι (1 + 1) → ℝ)) :
    CubicalCell (ι → ℤ) ι 1 → ℝ :=
  fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩ + r * (Classical.epsilon (fun m :
    CubicalCell (ι → ℤ) ι 1 → ℤ ↦ ∀ σ : boxCells n lo hi (1 + 1),
      coboundary (fun i ↦ Pi.single i 1) 1 m σ = ⌊(d.2 ⟨φ σ.1.site, σ.1.dirs⟩ -
        coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ.1) /
          r⌋) b : ℝ)

/-- **The Borel lift has the prescribed phases** on every link. -/
theorem coe_boxDataLift [Fact (0 < r)] (φ : (ι → ℤ) → Y) (n : α → ι → ℤ) (lo hi : α → ℤ)
    (d : (CubicalCell Y ι 1 → AddCircle r) × (CubicalCell Y ι (1 + 1) → ℝ))
    (b : CubicalCell (ι → ℤ) ι 1) :
    (boxDataLift r φ n lo hi d b : AddCircle r) = d.1 ⟨φ b.site, b.dirs⟩ := by
  simp only [boxDataLift]
  rw [AddCircle.coe_add, coe_mul_intCast_eq_zero, add_zero]
  exact AddCircle.coe_equivIco

/-- **The Borel lift has the prescribed field strength on the box** when `F ∘ φ - d A♭` is `r`
times the coboundary of an integer cochain on the plaquettes of the box. -/
theorem coboundary_boxDataLift [Fact (0 < r)] (φ : (ι → ℤ) → Y) (n : α → ι → ℤ) (lo hi : α → ℤ)
    {d : (CubicalCell Y ι 1 → AddCircle r) × (CubicalCell Y ι (1 + 1) → ℝ)}
    {m : CubicalCell (ι → ℤ) ι 1 → ℤ}
    (hm : ∀ σ ∈ boxCells n lo hi (1 + 1), d.2 ⟨φ σ.site, σ.dirs⟩ =
      coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ +
        r * coboundary (fun i ↦ Pi.single i 1) 1 m σ)
    {σ : CubicalCell (ι → ℤ) ι (1 + 1)} (hσ : σ ∈ boxCells n lo hi (1 + 1)) :
    coboundary (fun i ↦ Pi.single i 1) 1 (boxDataLift r φ n lo hi d) σ =
      d.2 ⟨φ σ.site, σ.dirs⟩ := by
  have hr : 0 < r := Fact.out
  have hw : ∀ σ ∈ boxCells n lo hi (1 + 1), ⌊(d.2 ⟨φ σ.site, σ.dirs⟩ -
      coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ) / r⌋ =
        coboundary (fun i ↦ Pi.single i 1) 1 m σ := fun σ hσ ↦ by
    rw [hm σ hσ, add_sub_cancel_left, mul_div_cancel_left₀ _ hr.ne', Int.floor_intCast]
  have hex : ∃ K : CubicalCell (ι → ℤ) ι 1 → ℤ,
      ∀ σ : boxCells n lo hi (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 K σ =
        ⌊(d.2 ⟨φ σ.1.site, σ.1.dirs⟩ - coboundary (fun i ↦ Pi.single i 1) 1
          (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ.1) / r⌋ :=
    ⟨m, fun σ ↦ (hw σ.1 σ.2).symm⟩
  obtain ⟨K, hK, hKd⟩ : ∃ K : CubicalCell (ι → ℤ) ι 1 → ℤ,
      (∀ σ : boxCells n lo hi (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 K σ =
        ⌊(d.2 ⟨φ σ.1.site, σ.1.dirs⟩ - coboundary (fun i ↦ Pi.single i 1) 1
          (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ.1) / r⌋) ∧
      boxDataLift r φ n lo hi d =
        (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) + fun b ↦ r * (K b : ℝ) :=
    ⟨_, Classical.epsilon_spec hex, rfl⟩
  have hKσ : coboundary (fun i ↦ Pi.single i 1) 1 K σ = coboundary (fun i ↦ Pi.single i 1) 1 m σ :=
    (hK ⟨σ, hσ⟩).trans (hw σ hσ)
  rw [hKd, map_add, Pi.add_apply, coboundary_mul_intCast, hm σ hσ]
  simp only [hKσ]

/-- **The Borel lift of the data of a configuration is a lift** of the configuration: the phases
on every link and the field strength on the plaquettes of the box. -/
theorem isLiftOn_boxDataLift [AddCommGroup Y] {e' : ι → Y} [Fact (0 < r)] {φ : (ι → ℤ) → Y}
    (hφ : ∀ x i, φ (x + Pi.single i 1) = φ x + e' i) (n : α → ι → ℤ) (lo hi : α → ℤ)
    (c : Configuration e' r 1) :
    IsLiftOn φ c univ (boxCells n lo hi (1 + 1))
      (boxDataLift r φ n lo hi (phase e' r 1 c, fieldStrength e' r 1 c)) := by
  obtain ⟨Â, hÂ⟩ := exists_isLiftOn_univ hφ c
  have hm : ∀ b, ∃ z : ℤ, Â b = torusRep r (phase e' r 1 c) ⟨φ b.site, b.dirs⟩ + r * z :=
    fun b ↦ by
      have h0 : ((Â b - torusRep r (phase e' r 1 c) ⟨φ b.site, b.dirs⟩ : ℝ) : AddCircle r) = 0 := by
        rw [AddCircle.coe_sub, hÂ.1 b (mem_univ b)]
        exact sub_eq_zero.2 AddCircle.coe_equivIco.symm
      obtain ⟨z, hz⟩ := (AddCircle.coe_eq_zero_iff r).1 h0
      rw [zsmul_eq_mul] at hz
      exact ⟨z, by linarith⟩
  choose m hm using hm
  refine ⟨fun b _ ↦ coe_boxDataLift φ n lo hi _ b,
    fun σ hσ ↦ coboundary_boxDataLift φ n lo hi (m := m) (fun σ _ ↦ ?_) hσ⟩
  dsimp only
  have hsplit : Â = (fun b ↦ torusRep r (phase e' r 1 c) ⟨φ b.site, b.dirs⟩) +
      fun b ↦ r * (m b : ℝ) := funext hm
  rw [← hÂ.2 σ (mem_univ σ), hsplit, map_add, Pi.add_apply, coboundary_mul_intCast]

/-- **The Borel lift reads only the data of the box**: the phases on its links and the field on
its plaquettes. -/
theorem boxDataLift_eq_of_eqOn [Fact (0 < r)] (φ : (ι → ℤ) → Y) (n : α → ι → ℤ) (lo hi : α → ℤ)
    {d d' : (CubicalCell Y ι 1 → AddCircle r) × (CubicalCell Y ι (1 + 1) → ℝ)}
    (h₁ : ∀ b ∈ boxCells n lo hi 1, d.1 ⟨φ b.site, b.dirs⟩ = d'.1 ⟨φ b.site, b.dirs⟩)
    (h₂ : ∀ σ ∈ boxCells n lo hi (1 + 1),
      d.2 ⟨φ σ.site, σ.dirs⟩ = d'.2 ⟨φ σ.site, σ.dirs⟩)
    {b : CubicalCell (ι → ℤ) ι 1} (hb : b ∈ boxCells n lo hi 1) :
    boxDataLift r φ n lo hi d b = boxDataLift r φ n lo hi d' b := by
  have hU : ∀ σ ∈ boxCells n lo hi (1 + 1),
      coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ =
        coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d'.1 ⟨φ b.site, b.dirs⟩) σ :=
    fun σ hσ ↦ by
      rw [coboundary_eq_sum_faces, coboundary_eq_sum_faces]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [torusRep, h₁ _ (face_mem_boxCells hσ j true),
        h₁ _ (face_mem_boxCells hσ j false)]
  have hw : ∀ σ : boxCells n lo hi (1 + 1), ⌊(d.2 ⟨φ σ.1.site, σ.1.dirs⟩ -
      coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ.1) / r⌋ =
        ⌊(d'.2 ⟨φ σ.1.site, σ.1.dirs⟩ - coboundary (fun i ↦ Pi.single i 1) 1
          (fun b ↦ torusRep r d'.1 ⟨φ b.site, b.dirs⟩) σ.1) / r⌋ := fun σ ↦ by
    rw [h₂ σ.1 σ.2, hU σ.1 σ.2]
  simp only [boxDataLift, hw]
  simp only [torusRep, h₁ b hb]

/-- **The Borel lift on a box of a separating frame is measurable** in the data. -/
theorem measurable_boxDataLift [Fact (0 < r)] [Finite α] (φ : (ι → ℤ) → Y) {n : α → ι → ℤ}
    (hsep : ∀ x y : ι → ℤ, (∀ a, dotInt (n a) x = dotInt (n a) y) → x = y) (lo hi : α → ℤ) :
    Measurable (boxDataLift r φ n lo hi) := by
  have : Finite (boxCells n lo hi (1 + 1)) := (finite_boxCells hsep lo hi (1 + 1)).to_subtype
  have hU : Measurable fun d : (CubicalCell Y ι 1 → AddCircle r) × (CubicalCell Y ι (1 + 1) → ℝ) ↦
      fun b : CubicalCell (ι → ℤ) ι 1 ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩ :=
    measurable_pi_iff.2 fun b ↦
      (measurable_pi_apply _).comp (measurable_torusRep.comp measurable_fst)
  have hw : Measurable fun d : (CubicalCell Y ι 1 → AddCircle r) × (CubicalCell Y ι (1 + 1) → ℝ) ↦
      fun σ : boxCells n lo hi (1 + 1) ↦ ⌊(d.2 ⟨φ σ.1.site, σ.1.dirs⟩ -
        coboundary (fun i ↦ Pi.single i 1) 1 (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ.1) /
          r⌋ := by
    refine measurable_pi_iff.2 fun σ ↦ Measurable.floor (Measurable.div_const ?_ r)
    have h₂ : Measurable fun d : (CubicalCell Y ι 1 → AddCircle r) ×
        (CubicalCell Y ι (1 + 1) → ℝ) ↦ d.2 ⟨φ σ.1.site, σ.1.dirs⟩ :=
      (measurable_pi_apply _).comp measurable_snd
    have hd : Measurable fun d : (CubicalCell Y ι 1 → AddCircle r) ×
        (CubicalCell Y ι (1 + 1) → ℝ) ↦ coboundary (fun i ↦ Pi.single i 1) 1
          (fun b ↦ torusRep r d.1 ⟨φ b.site, b.dirs⟩) σ.1 := by
      simp only [coboundary_eq_sum_faces]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
        (((measurable_pi_apply _).comp hU).sub ((measurable_pi_apply _).comp hU))
    exact h₂.sub hd
  refine measurable_pi_iff.2 fun b ↦ ((measurable_pi_apply b).comp hU).add
    (measurable_const.mul ?_)
  exact (measurable_of_countable fun w : boxCells n lo hi (1 + 1) → ℤ ↦
    ((Classical.epsilon fun m : CubicalCell (ι → ℤ) ι 1 → ℤ ↦
      ∀ σ : boxCells n lo hi (1 + 1), coboundary (fun i ↦ Pi.single i 1) 1 m σ = w σ)
        b : ℝ)).comp hw

end BoxLift

end AbelianGauge
