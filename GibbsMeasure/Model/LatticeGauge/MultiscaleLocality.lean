/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleDirichlet
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandau

/-!
# Locality of the multiscale operators with Dirichlet conditions

With Dirichlet conditions outside a union of cells `S` (`x ∈ S ↔ layerCorner x ∈ S`), the
multiscale operators read the gauge field only on the links touching `S` (T. Bałaban, CMP 99
(1985), 389, before (3.25): "they depend on the configuration `U` restricted to `Ω₀`"):

* `torusDiffMatrix_apply_congr`: the covariant difference of a field supported in `S` reads `U`
  only on the links with target in `S`; the exact converse is
  `covariantDiffMatrix_submatrix_eq_iff`;
* `layerTransport_congr`: the axial transport to a site reads `U` only on the links starting in its
  cell, so the covariant axial cell sum read on `S` reads `U` only on the links touching `S`
  (`layerCellSumMatrix_apply_congr`);
* `multiscaleOperatorOn_congr`, `averageOn_congr`, `cornerGreenSq_congr`,
  `multiscaleLandauProjection_congr`, `dirichletSolution_congr`: hence the Dirichlet operator
  `Ω₀ (Δ_U + Q'* W Q') Ω₀`, the coarse operator `Q' G'² Q'*`, the Landau projection `R(U)` and the
  Dirichlet solution are equal for two fields that agree on the links touching `S`.

**The field on the links touching `S`** (`touchLinks S U`: `U` there, `1` elsewhere) agrees with
`U` there and has trivial plaquettes in every cell outside `S`, whose links do not touch `S`. So a
field whose plaquettes are small on the cells of `S` only becomes one whose plaquettes are small on
every cell (`norm_plaquetteHolonomy_touchLinks_sub_one_le`), with the same Dirichlet operators:
the regularity conditions of CMP 99 (3.35) need to hold only on `S`, as the paper states.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge

/-- Restricting scalar inputs to a set reads precisely the active links whose target is in it.
The reverse implication recovers each colour coefficient, including loops and repeated steps. -/
theorem covariantDiffMatrix_submatrix_eq_iff
    {X ι κ : Type*} [Add X] [DecidableEq X] [Fintype κ] [DecidableEq κ]
    (e : ι → X) (A : X → ι → Prop) [∀ x μ, Decidable (A x μ)] (S : Set X)
    (U U' : LatticeLink X ι →
      unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
    (covariantDiffMatrix e A U).submatrix id
        (Subtype.val : {p : X × κ // p.1 ∈ S} → X × κ) =
      (covariantDiffMatrix e A U').submatrix id Subtype.val ↔
        ∀ l : LatticeLink X ι, A l.site l.dir → l.site + e l.dir ∈ S → U l = U' l := by
  constructor
  · intro h l hA ht
    apply Subtype.ext
    apply ContinuousLinearMap.ext
    intro v
    ext i
    rw [apply_eq_sum_apply_single, apply_eq_sum_apply_single]
    refine sum_congr rfl fun j _ ↦ ?_
    congr 1
    have hc := congrFun (congrFun h ((l.site, l.dir), i)) ⟨(l.site + e l.dir, j), ht⟩
    simpa only [submatrix_apply, id_eq, covariantDiffMatrix, of_apply, hA, ite_true,
      sub_left_inj] using hc
  · intro h
    ext b y
    simp only [submatrix_apply, id_eq, covariantDiffMatrix, of_apply]
    by_cases hA : A b.1.1 b.1.2
    · simp only [hA, ite_true]
      by_cases ht : y.1.1 = b.1.1 + e b.1.2
      · rw [h ⟨b.1.1, b.1.2⟩ hA (ht ▸ y.2)]
      · simp only [ht, ite_false]
    · simp only [hA, ite_false]

end LatticeGauge

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)}

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- The nearest-neighbour graph of the discrete torus `(ℤ/n)^ι`. -/
local notation "𝕋" => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

/-! ### The links of an axial transport stay in the cell -/

section Cell

omit [Fintype κ] [DecidableEq κ] in
/-- A site `c + ∑ q_κ e_κ` with `0 ≤ q < ℓ(c)` lies in the cell of the corner `c`. -/
theorem layerCorner_add_sum_zsmul_single (hgeom : IsMultiscaleGeometry L k Ω)
    {c : ι → ZMod n} (hc : layerCorner L k Ω c = c) {q : ι → ℤ}
    (hq : ∀ κ, 0 ≤ q κ ∧ q κ < ((L ^ layer k Ω c : ℕ) : ℤ)) :
    layerCorner L k Ω (c + ∑ κ, q κ • (Pi.single κ 1 : ι → ZMod n)) = c := by
  have hL0 : 0 < L := hgeom.one_le
  set N := L ^ layer k Ω c
  set j : ι → Fin N := fun κ ↦ ⟨(q κ).toNat, by
    have := hq κ
    omega⟩
  have hsite : c + ∑ κ, q κ • (Pi.single κ 1 : ι → ZMod n) = cornerBoxSite c j := by
    funext ν
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_ite,
      smul_zero, Finset.sum_ite_eq, mem_univ, ite_true, cornerBoxSite, j]
    rw [zsmul_one, ← Int.cast_natCast, Int.toNat_of_nonneg (hq ν).1]
  rw [hsite]
  exact layerCorner_cornerBoxSite hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc j

omit [Fintype κ] [DecidableEq κ] in
/-- **The axial transport reads the field only in the cell**: if `U` and `U'` agree on the links
starting in the cell of `y`, `layerTransport U y = layerTransport U' y`. -/
theorem layerTransport_congr (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι} (ho : o.Nodup)
    {G : Type*} [Group G] {U U' : LatticeLink (ι → ZMod n) ι → G} (y : ι → ZMod n)
    (h : ∀ l : LatticeLink (ι → ZMod n) ι, layerCorner L k Ω l.site = layerCorner L k Ω y →
      U l = U' l) :
    layerTransport o L k Ω U y = layerTransport o L k Ω U' y := by
  have hL0 : 0 < L := hgeom.one_le
  set c := layerCorner L k Ω y
  have hc : layerCorner L k Ω c = c := layerCorner_layerCorner hL0 hgeom.nested hgeom.block y
  set m : ι → ℤ := fun μ ↦ (((y μ - c μ).val : ℕ) : ℤ)
  have hm : ∀ κ, (y κ - c κ).val < L ^ layer k Ω c := fun κ ↦
    val_sub_lt_of_layerCorner_eq hgeom hc rfl κ
  rw [layerTransport, layerTransport]
  refine pathHolonomy_congr fun l hl ↦ h l ?_
  have hl' : l ∈ pathLinks (Pi.single · 1) (c + ∑ κ, (0 : ι → ℤ) κ • (Pi.single κ 1 : ι → ZMod n))
      (axialWord o m) := by
    rw [show c + ∑ κ, (0 : ι → ℤ) κ • (Pi.single κ 1 : ι → ZMod n) = c by simp]
    exact hl
  obtain ⟨q, hq, -, hsite⟩ := exists_eq_of_mem_pathLinks_axialWord ho (p := 0)
    (fun κ ↦ by simp [m]) (fun _ _ ↦ rfl) hl'
  rw [hsite]
  refine layerCorner_add_sum_zsmul_single hgeom hc fun κ ↦ ?_
  have h1 := hq κ
  have h2 := hm κ
  simp only [m, Int.natCast_nonneg, min_eq_left, max_eq_right] at h1
  constructor
  · exact h1.1
  · have : q κ ≤ ((y κ - c κ).val : ℤ) := h1.2
    have h3 : (((y κ - c κ).val : ℕ) : ℤ) < ((L ^ layer k Ω c : ℕ) : ℤ) := by exact_mod_cast h2
    omega

end Cell

/-! ### The field on the links touching `S` -/

section Touch

/-- **The field on the links touching `S`**: `U` on the links with an end in `S`, `1` elsewhere. -/
def touchLinks {G : Type*} [Group G] (S : Finset (ι → ZMod n))
    (U : LatticeLink (ι → ZMod n) ι → G) : LatticeLink (ι → ZMod n) ι → G :=
  fun l ↦ if l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S then U l else 1

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
theorem touchLinks_of_mem {G : Type*} [Group G] {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → G} {l : LatticeLink (ι → ZMod n) ι}
    (h : l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S) : touchLinks S U l = U l :=
  ite_eq_left_iff.2 fun h' ↦ absurd h h'

omit [NeZero n] [Fintype κ] [DecidableEq κ] in
theorem touchLinks_of_not_mem {G : Type*} [Group G] {S : Finset (ι → ZMod n)}
    {U : LatticeLink (ι → ZMod n) ι → G} {l : LatticeLink (ι → ZMod n) ι} (h₁ : l.site ∉ S)
    (h₂ : l.site + Pi.single l.dir 1 ∉ S) : touchLinks S U l = 1 :=
  ite_eq_right_iff.2 fun h ↦ absurd h (by tauto)

omit [Fintype κ] [DecidableEq κ] in
/-- **The plaquettes of a cell of `touchLinks S U`**: those of `U` in the cells of `S`, trivial in
the other cells, for `S` a union of cells. -/
theorem plaquetteHolonomy_touchLinks (hgeom : IsMultiscaleGeometry L k Ω) {G : Type*} [Group G]
    {S : Finset (ι → ZMod n)} (hS : ∀ x, x ∈ S ↔ layerCorner L k Ω x ∈ S)
    (U : LatticeLink (ι → ZMod n) ι → G) {c : ι → ZMod n} (hc : layerCorner L k Ω c = c)
    {p : LatticePlaquette (ι → ZMod n) ι} (hp : p.InCornerBox c (L ^ layer k Ω c)) :
    plaquetteHolonomy (Pi.single · 1) (touchLinks S U) p =
      if c ∈ S then plaquetteHolonomy (Pi.single · 1) U p else 1 := by
  have hL0 : 0 < L := hgeom.one_le
  obtain ⟨j, hj, h1, h2⟩ := hp
  set μ := p.dir1
  set ν := p.dir2
  have hμν : μ ≠ ν := p.dir1_lt_dir2.ne
  have hbox : ∀ i : ι → Fin (L ^ layer k Ω c), layerCorner L k Ω (cornerBoxSite c i) = c :=
    fun i ↦ layerCorner_cornerBoxSite hL0 hgeom.pow_dvd hgeom.nested hgeom.block hc i
  set j₁ := Function.update j μ ⟨j μ + 1, h1⟩
  set j₂ := Function.update j ν ⟨j ν + 1, h2⟩
  have hj₁ν : (j₁ ν : ℕ) + 1 < L ^ layer k Ω c := by
    simp only [j₁, Function.update_of_ne hμν.symm]
    exact h2
  set j₃ := Function.update j₁ ν ⟨j₁ ν + 1, hj₁ν⟩
  have e₁ : p.site + Pi.single μ 1 = cornerBoxSite c j₁ := by
    rw [← hj]; exact (cornerBoxSite_update c j h1).symm
  have e₂ : p.site + Pi.single ν 1 = cornerBoxSite c j₂ := by
    rw [← hj]; exact (cornerBoxSite_update c j h2).symm
  have e₃ : p.site + Pi.single μ 1 + Pi.single ν 1 = cornerBoxSite c j₃ := by
    rw [e₁]; exact (cornerBoxSite_update c j₁ hj₁ν).symm
  have e₃' : p.site + Pi.single ν 1 + Pi.single μ 1 = cornerBoxSite c j₃ := by
    rw [add_right_comm, e₃]
  -- the four vertices are in the cell of `c`
  have v₀ : layerCorner L k Ω p.site = c := by rw [← hj]; exact hbox j
  have v₁ : layerCorner L k Ω (p.site + Pi.single μ 1) = c := by rw [e₁]; exact hbox j₁
  have v₂ : layerCorner L k Ω (p.site + Pi.single ν 1) = c := by rw [e₂]; exact hbox j₂
  have v₃ : layerCorner L k Ω (p.site + Pi.single μ 1 + Pi.single ν 1) = c := by
    rw [e₃]; exact hbox j₃
  have v₃' : layerCorner L k Ω (p.site + Pi.single ν 1 + Pi.single μ 1) = c := by
    rw [e₃']; exact hbox j₃
  simp only [plaquetteHolonomy, squareHolonomy]
  split_ifs with hcS
  · have hin : ∀ x, layerCorner L k Ω x = c → x ∈ S := fun x hx ↦ (hS x).2 (hx ▸ hcS)
    rw [touchLinks_of_mem (Or.inl (hin _ v₀)), touchLinks_of_mem (Or.inl (hin _ v₁)),
      touchLinks_of_mem (Or.inl (hin _ v₂)), touchLinks_of_mem (Or.inl (hin _ v₀))]
  · have hout : ∀ x, layerCorner L k Ω x = c → x ∉ S := fun x hx hxS ↦
      hcS (hx ▸ (hS x).1 hxS)
    rw [touchLinks_of_not_mem (hout _ v₀) (hout _ v₁),
      touchLinks_of_not_mem (hout _ v₁) (hout _ v₃),
      touchLinks_of_not_mem (hout _ v₂) (hout _ v₃'),
      touchLinks_of_not_mem (hout _ v₀) (hout _ v₂)]
    group

omit [DecidableEq κ] in
/-- **Small plaquettes on the cells of `S` are small plaquettes everywhere** for the field on
the links touching `S` (`S` a union of cells). -/
theorem norm_plaquetteHolonomy_touchLinks_sub_one_le (hgeom : IsMultiscaleGeometry L k Ω)
    {S : Finset (ι → ZMod n)} (hS : ∀ x, x ∈ S ↔ layerCorner L k Ω x ∈ S)
    {U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)} {ε₀ : ℝ} (hε₀ : 0 ≤ ε₀)
    (hU : ∀ c, layerCorner L k Ω c = c → c ∈ S → ∀ p : LatticePlaquette (ι → ZMod n) ι,
      p.InCornerBox c (L ^ layer k Ω c) →
      ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
        ε₀ / layerScale L k Ω c ^ 2)
    (c : ι → ZMod n) (hc : layerCorner L k Ω c = c) (p : LatticePlaquette (ι → ZMod n) ι)
    (hp : p.InCornerBox c (L ^ layer k Ω c)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (touchLinks S U) p : unitary _) : 𝔼 →L[ℂ] 𝔼) - 1‖ ≤
      ε₀ / layerScale L k Ω c ^ 2 := by
  rw [plaquetteHolonomy_touchLinks hgeom hS U hc hp]
  split_ifs with hcS
  · exact hU c hc hcS p hp
  · simp only [OneMemClass.coe_one, sub_self, norm_zero]
    have := layerScale_pos (k := k) (Ω := Ω) hgeom.one_le c
    positivity

end Touch

/-! ### The operators read the field on the links touching `S` -/

section Congr

variable {S : Finset (ι → ZMod n)}
  {U U' : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
  {Q Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ} {a : ℝ}

omit [NeZero n] in
/-- **The covariant difference of a field supported in `S`** reads `U` only on the links with an
end in `S`. -/
theorem torusDiffMatrix_apply_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (b : ((ι → ZMod n) × ι) × κ) {x : (ι → ZMod n) × κ} (hx : x.1 ∈ S) :
    torusDiffMatrix U b x = torusDiffMatrix U' b x := by
  have h := (covariantDiffMatrix_submatrix_eq_iff (Pi.single · 1)
    (fun _ _ ↦ True) (S : Set (ι → ZMod n)) U U').2
      (fun l _ hl ↦ hU l (Or.inr hl))
  exact congrFun (congrFun h b) ⟨x, hx⟩

/-- **The Dirichlet operator reads the field only on the links touching `S`** and the averaging
only on the columns of `S`. -/
theorem multiscaleOperatorOn_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) :
    multiscaleOperatorOn S L k Ω U Q a = multiscaleOperatorOn S L k Ω U' Q' a := by
  ext x y
  rw [multiscaleOperatorOn, multiscaleOperatorOn, submatrix_apply, submatrix_apply,
    multiscaleOperator, multiscaleOperator, multiscaleOperatorW, multiscaleOperatorW,
    Matrix.add_apply, Matrix.add_apply]
  congr 1
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [conjTranspose_apply, conjTranspose_apply, torusDiffMatrix_apply_congr hU b x.2,
      torusDiffMatrix_apply_congr hU b y.2]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_diagonal, mul_diagonal, conjTranspose_apply, conjTranspose_apply, hQ b x x.2,
      hQ b y y.2]

/-- **The covariant Laplacian on `S`** reads the field only on the links touching `S`. -/
theorem laplacianOn_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l) :
    laplacianOn S U = laplacianOn S U' := by
  ext x y
  rw [laplacianOn, laplacianOn, submatrix_apply, submatrix_apply, Matrix.mul_apply,
      Matrix.mul_apply]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [conjTranspose_apply, conjTranspose_apply, torusDiffMatrix_apply_congr hU b x.2,
    torusDiffMatrix_apply_congr hU b y.2]

omit [NeZero n] [LinearOrder ι] [Fintype κ] [DecidableEq κ] in
theorem averageOn_congr (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) :
    averageOn S L k Ω Q = averageOn S L k Ω Q' := by
  ext i x
  simp only [averageOn, submatrix_apply]
  exact hQ _ _ x.2

theorem cornerGreenSq_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) :
    cornerGreenSq S L k Ω U Q a = cornerGreenSq S L k Ω U' Q' a := by
  rw [cornerGreenSq, cornerGreenSq, multiscaleOperatorOn_congr hU hQ, averageOn_congr hQ]

theorem multiscaleLandauProjection_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) :
    multiscaleLandauProjection S L k Ω U Q a = multiscaleLandauProjection S L k Ω U' Q' a := by
  rw [multiscaleLandauProjection, multiscaleLandauProjection, multiscaleOperatorOn_congr hU hQ,
    averageOn_congr hQ, cornerGreenSq_congr hU hQ]

theorem dirichletSolution_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (hQ : ∀ b y, y.1 ∈ S → Q b y = Q' b y) (f : (ι → ZMod n) × κ → ℂ) :
    dirichletSolution S L k Ω U Q a f = dirichletSolution S L k Ω U' Q' a f := by
  rw [dirichletSolution, dirichletSolution, multiscaleOperatorOn_congr hU hQ]

/-- The covariant difference of a field supported in `S` (extended by `0`) is the same for two
fields that agree on the links touching `S`. -/
theorem torusDiffMatrix_mulVec_congr
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    {v : (ι → ZMod n) × κ → ℂ} (hv : ∀ x, x.1 ∉ S → v x = 0) :
    torusDiffMatrix U *ᵥ v = torusDiffMatrix U' *ᵥ v := by
  funext b
  simp only [mulVec, dotProduct]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x.1 ∈ S
  · rw [torusDiffMatrix_apply_congr hU b hx]
  · rw [hv x hx, mul_zero, mul_zero]

/-- **The covariant axial cell sum read on `S`** reads `U` only on the links touching `S`, for `S`
a union of cells. -/
theorem layerCellSumMatrix_apply_congr (hgeom : IsMultiscaleGeometry L k Ω) {o : List ι}
    (ho : o.Nodup) (hS : ∀ x, x ∈ S ↔ layerCorner L k Ω x ∈ S)
    (hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l)
    (b : (ι → ZMod n) × κ) {y : (ι → ZMod n) × κ} (hy : y.1 ∈ S) :
    layerCellSumMatrix o L k Ω U b y = layerCellSumMatrix o L k Ω U' b y := by
  simp only [layerCellSumMatrix, of_apply]
  rw [layerTransport_congr hgeom ho y.1 fun l hl ↦ hU l (Or.inl ((hS l.site).2
    (hl ▸ (hS y.1).1 hy)))]

end Congr

/-! ### The regularity in local gauges reads the field in `S` -/

section Gauge

omit [Fintype κ] [DecidableEq κ] in
/-- **The neighbourhoods of the sites of `Ω₁` lie in `S`**: if `Ω₁` is separated by `ϱ₀` from the
complement of `S` and the layers by `ϱ₀`, `2 (3 R) L ≤ ϱ₀`, then every site within `3 R ℓ(x)` of a
site `x` of `Ω₁` lies in `S`. -/
theorem mem_of_torusDist_le_of_mem_one (hgeom : IsMultiscaleGeometry L k Ω) {ϱ₀ R : ℝ}
    (hR : 0 ≤ R) (hϱ : 2 * (3 * R) * L ≤ ϱ₀)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ₀ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {S : Finset (ι → ZMod n)}
    (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (𝕋 : SimpleGraph (ι → ZMod n)).dist z y)
    {x : ι → ZMod n} (hx : x ∈ Ω 1) {z : ι → ZMod n}
    (hz : torusDist x z ≤ 3 * R * (L : ℝ) ^ layer k Ω x) : z ∈ S := by
  by_contra hzS
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hgeom.one_le
  have hRL : 0 ≤ 3 * R * L := by positivity
  rcases Nat.lt_or_ge (layer k Ω x) 2 with hx2 | hx2
  · have h1 := hS z hzS x hx
    rw [SimpleGraph.dist_comm] at h1
    have h2 := dist_le_torusDist x z
    have h3 : (L : ℝ) ^ layer k Ω x ≤ L := by
      rcases Nat.lt_or_ge (layer k Ω x) 1 with h0 | h0
      · rw [show layer k Ω x = 0 by omega, pow_zero]; exact hL1
      · rw [show layer k Ω x = 1 by omega, pow_one]
    have h4 : 3 * R * (L : ℝ) ^ layer k Ω x ≤ 3 * R * L :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  · have hzl := (local_layers_radius hgeom.one_le hgeom.nested hsep (r₀ := 3 * R)
      (by positivity) hϱ hz).1
    have hz1 : z ∈ Ω 1 := mem_of_le_layer hgeom.nested le_rfl (by omega)
    have h1 := hS z hzS z hz1
    rw [SimpleGraph.dist_self] at h1
    push_cast at h1
    linarith

omit [DecidableEq κ] in
/-- **The regularity in a local gauge near a site of `Ω₁` is a condition on the links touching
`S`**: it holds for `touchLinks S U` with the same gauge whenever it holds for `U`. -/
theorem exists_gauge_touchLinks (hgeom : IsMultiscaleGeometry L k Ω) {ϱ₀ R : ℝ}
    (hR : 0 ≤ R) (hϱ : 2 * (3 * R) * L ≤ ϱ₀)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ₀ * (L : ℝ) ^ j < (𝕋 : SimpleGraph (ι → ZMod n)).dist x y)
    {S : Finset (ι → ZMod n)}
    (hS : ∀ z ∉ S, ∀ y ∈ Ω 1, ϱ₀ < (𝕋 : SimpleGraph (ι → ZMod n)).dist z y)
    {U : LatticeLink (ι → ZMod n) ι → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {α : ℝ} {x : ι → ZMod n} (hx : x ∈ Ω 1)
    (hloc : ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ 3 * R * (L : ℝ) ^ layer k Ω x →
        ‖(gaugeLink g U l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          α / (L : ℝ) ^ layer k Ω x) ∧
      ∀ z, torusDist x z ≤ 3 * R * (L : ℝ) ^ layer k Ω x →
        ‖linkDivergence (gaugeLink g U) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2) :
    ∃ g : (ι → ZMod n) → unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ),
      (∀ l : LatticeLink (ι → ZMod n) ι, torusDist x l.site ≤ 3 * R * (L : ℝ) ^ layer k Ω x →
        ‖(gaugeLink g (touchLinks S U) l : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
          α / (L : ℝ) ^ layer k Ω x) ∧
      ∀ z, torusDist x z ≤ 3 * R * (L : ℝ) ^ layer k Ω x →
        ‖linkDivergence (gaugeLink g (touchLinks S U)) z‖ ≤ α / ((L : ℝ) ^ layer k Ω x) ^ 2 := by
  obtain ⟨g, hg₁, hg₂⟩ := hloc
  have hmem := fun z (hz : torusDist x z ≤ 3 * R * (L : ℝ) ^ layer k Ω x) ↦
    mem_of_torusDist_le_of_mem_one hgeom hR hϱ hsep hS hx hz
  have hlink : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      gaugeLink g (touchLinks S U) l = gaugeLink g U l := fun l hl ↦ by
    simp only [gaugeLink, gaugeTransform_apply, touchLinks_of_mem hl]
  refine ⟨g, fun l hl ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hlink l (Or.inl (hmem _ hl))]
    exact hg₁ l hl
  · have hzS := hmem z hz
    have e : linkDivergence (gaugeLink g (touchLinks S U)) z =
        linkDivergence (gaugeLink g U) z := by
      simp only [linkDivergence_apply]
      refine sum_congr rfl fun μ _ ↦ ?_
      rw [hlink ⟨z - Pi.single μ 1, μ⟩ (Or.inr (by simpa using hzS)),
        hlink ⟨z, μ⟩ (Or.inl hzS)]
    rw [e]
    exact hg₂ z hz

end Gauge

end LatticeGauge.Multiscale
