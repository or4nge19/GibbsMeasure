/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen
public import GibbsMeasure.Model.LatticeGauge.MultiscaleLocality

/-!
# The rows of the multiscale `1`-form operator read the background only near their link

The multiscale operator `T_U = S (½ Cᴴ C + D R Dᴴ + Qᴴ W Q) S` of the `1`-forms (T. Bałaban,
CMP 99 (1985), 389, (3.26)–(3.27); `multiscaleOneFormOperator`) is the starting point of the
random walk expansion of its inverse (CMP 99, Sect. C, Theorem 3.10, p. 415–416), whose terms
read `U` only on the localisation domains of their cubes. The local part of this statement for
the curl and averaging parts:

* `eq_or_of_covariantCurlMatrix_apply_ne_zero`: a nonzero entry of the covariant curl at the row
  of `(x, μ, ν)` and the link `(y, β)` has `y = x`, `y = x + e_μ` or `y = x + e_ν`;
* `covariantCurlMatrix_apply_congr`: the row of `(x, μ, ν)` reads `U` only on the links
  `(x, μ)` and `(x, ν)`;
* `conjTranspose_mul_covariantCurlMatrix_apply_congr`: the entry `(Cᴴ C)(b, b')` reads `U` only
  on the links based at the site `y` of `b` or at a site `x` with `x + e_β = y`;
* `multiscaleOneFormOperator_apply_sub_congr`: hence the entry `(b, b')` of `T_U` minus its
  Landau part `(D R Dᴴ)(b, b')` reads `U` only on those links, at a fixed matrix `Q` of the
  averages.
* `multiscaleOneFormOperator_congr`: on a domain `S` (a chart of the walk) the whole operator,
  its Landau part included, reads `U` only on the links based at the site of a bond of `S` or one
  step below it, at fixed `Q′` and `Q`: the Landau projection there is the one of the domain `S`,
  which reads `U` only on the links touching `S` (`multiscaleLandauProjection_congr`).

SAID FIRST: the Landau projection `R(U)` is not local; its walk expansion (CMP 99, p. 415,
`P = G' Q'* (Q' G'^2 Q'*)^-1 Q' G'`) is not proved here, and neither is the locality in `U` of
the averages `Q = Q(U)` that the carrier feeds into `T_U` (that is
`BlockSumStepBackgroundLocality`).
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

section Curl

variable {ι X κ : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype κ] [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

omit [Fintype ι] [Fintype X] in
/-- **The support of a row of the covariant curl**: a nonzero entry at the row of the oriented
plaquette `(x, μ, ν)` and the link `(y, β)` has `y = x`, `y = x + e_μ` or `y = x + e_ν`. -/
theorem eq_or_of_covariantCurlMatrix_apply_ne_zero (e : ι → X)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) {r : (X × (ι × ι)) × κ} {b : (X × ι) × κ}
    (h : covariantCurlMatrix e U r b ≠ 0) :
    b.1.1 = r.1.1 ∨ b.1.1 = r.1.1 + e r.1.2.1 ∨ b.1.1 = r.1.1 + e r.1.2.2 := by
  obtain ⟨⟨x, μ, ν⟩, i⟩ := r
  obtain ⟨⟨y, β⟩, j⟩ := b
  dsimp only at h ⊢
  have hstep (α : ι) (hs : covariantStep e U α (x, i) (y, j) ≠ 0) : y = x + e α ∨ y = x := by
    by_contra hc
    obtain ⟨hα, hx⟩ := not_or.1 hc
    have hne : ((x, i) : X × κ) ≠ (y, j) := fun h ↦ hx (congrArg Prod.fst h).symm
    exact hs (by simp [covariantStep, transportShift, hα, one_apply_ne hne])
  have hcase : covariantStep e U μ (x, i) (y, j) ≠ 0 ∨ covariantStep e U ν (x, i) (y, j) ≠ 0 := by
    by_contra hc
    simp only [not_or, not_not] at hc
    simp only [covariantCurlMatrix, of_apply, hc.1, hc.2, ite_self, sub_zero] at h
    exact h rfl
  rcases hcase with hs | hs
  · rcases hstep μ hs with h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
  · rcases hstep ν hs with h' | h'
    · exact Or.inr (Or.inr h')
    · exact Or.inl h'

omit [Fintype ι] [Fintype X] in
/-- **A row of the covariant curl reads the background only on two links**: the row of the
oriented plaquette `(x, μ, ν)` depends on `U` only through `U(x, μ)` and `U(x, ν)`. -/
theorem covariantCurlMatrix_apply_congr (e : ι → X)
    {U U' : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)} {r : (X × (ι × ι)) × κ}
    (h₁ : U ⟨r.1.1, r.1.2.1⟩ = U' ⟨r.1.1, r.1.2.1⟩)
    (h₂ : U ⟨r.1.1, r.1.2.2⟩ = U' ⟨r.1.1, r.1.2.2⟩) (b : (X × ι) × κ) :
    covariantCurlMatrix e U r b = covariantCurlMatrix e U' r b := by
  obtain ⟨⟨x, μ, ν⟩, i⟩ := r
  dsimp only at h₁ h₂
  simp only [covariantCurlMatrix, covariantStep, transportShift, of_apply, Matrix.sub_apply, h₁, h₂]

/-- **An entry of the curl part reads the background only near its first link**: if `U` and `U'`
agree on every link based at the site `y` of `b` or at a site `x` with `x + e_β = y` for some
direction `β`, then `(Cᴴ C)(b, b')` is the same at `U` and at `U'`, for every `b'`. -/
theorem conjTranspose_mul_covariantCurlMatrix_apply_congr (e : ι → X)
    {U U' : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)} {b : (X × ι) × κ}
    (h : ∀ x α, (x = b.1.1 ∨ ∃ β, x + e β = b.1.1) → U ⟨x, α⟩ = U' ⟨x, α⟩)
    (b' : (X × ι) × κ) :
    ((covariantCurlMatrix e U)ᴴ * covariantCurlMatrix e U) b b' =
      ((covariantCurlMatrix e U')ᴴ * covariantCurlMatrix e U') b b' := by
  simp only [Matrix.mul_apply, conjTranspose_apply]
  refine sum_congr rfl fun r _ ↦ ?_
  by_cases hr : r.1.1 = b.1.1 ∨ ∃ β, r.1.1 + e β = b.1.1
  · rw [covariantCurlMatrix_apply_congr e (h _ _ hr) (h _ _ hr) b,
      covariantCurlMatrix_apply_congr e (h _ _ hr) (h _ _ hr) b']
  · have h0 (V : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼)) : covariantCurlMatrix e V r b = 0 := by
      by_contra hne
      rcases eq_or_of_covariantCurlMatrix_apply_ne_zero e V hne with h' | h' | h'
      · exact hr (Or.inl h'.symm)
      · exact hr (Or.inr ⟨_, h'.symm⟩)
      · exact hr (Or.inr ⟨_, h'.symm⟩)
    rw [h0 U, h0 U', star_zero, zero_mul, zero_mul]

end Curl

section Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The rows of `T_U` without the Landau part read the background only near their link**: at
fixed averagings `Q'` and `Q`, if `U` and `U'` agree on every link based at the site `y` of `b`
or at a site `x` with `x + e_β = y`, then the entry `(b, b')` of the multiscale operator minus its
Landau part `(D R(U) Dᴴ)(b, b')` is the same at `U` and at `U'`, for every `b'`. -/
theorem multiscaleOneFormOperator_apply_sub_congr (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) {U U' : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ) {b : BondOn S κ}
    (h : ∀ x α, (x = b.1.1.1 ∨ ∃ β, x + Pi.single β 1 = b.1.1.1) → U ⟨x, α⟩ = U' ⟨x, α⟩)
    (b' : BondOn S κ) :
    multiscaleOneFormOperator S L k Ω U Q' Q a b b' -
        ((torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauProjection S L k Ω U Q' a *
          ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ :
          Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) b.1 b'.1 =
      multiscaleOneFormOperator S L k Ω U' Q' Q a b b' -
        ((torusDiffMatrix U').submatrix id Subtype.val *
          multiscaleLandauProjection S L k Ω U' Q' a *
            ((torusDiffMatrix U').submatrix id Subtype.val)ᴴ :
          Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) b.1 b'.1 := by
  simp only [multiscaleOneFormOperator, submatrix_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [conjTranspose_mul_covariantCurlMatrix_apply_congr (Pi.single · 1) h b'.1]
  ring

/-- **Witness**: changing the background on one link `l` based neither at the site `y` of `b`
nor at a site `x` with `x + e_β = y` leaves the entries `(b, b')` of `T_U` minus its Landau part
unchanged, at every field `U` and every new value `u`. -/
theorem multiscaleOneFormOperator_apply_sub_update (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ) (b b' : BondOn S κ)
    (l : LatticeLink (ι → ZMod n) ι) (u : unitary (𝔼 →L[ℂ] 𝔼)) (hl₀ : l.site ≠ b.1.1.1)
    (hl₁ : ∀ β, l.site + Pi.single β 1 ≠ b.1.1.1) :
    multiscaleOneFormOperator S L k Ω U Q' Q a b b' -
        ((torusDiffMatrix U).submatrix id Subtype.val * multiscaleLandauProjection S L k Ω U Q' a *
          ((torusDiffMatrix U).submatrix id Subtype.val)ᴴ :
          Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) b.1 b'.1 =
      multiscaleOneFormOperator S L k Ω (Function.update U l u) Q' Q a b b' -
        ((torusDiffMatrix (Function.update U l u)).submatrix id Subtype.val *
          multiscaleLandauProjection S L k Ω (Function.update U l u) Q' a *
            ((torusDiffMatrix (Function.update U l u)).submatrix id Subtype.val)ᴴ :
          Matrix (((ι → ZMod n) × ι) × κ) (((ι → ZMod n) × ι) × κ) ℂ) b.1 b'.1 := by
  refine multiscaleOneFormOperator_apply_sub_congr S L k Ω Q' Q a (fun x α hx ↦ ?_) b'
  have hne : (⟨x, α⟩ : LatticeLink (ι → ZMod n) ι) ≠ l := by
    rintro rfl
    rcases hx with hx | ⟨β, hx⟩
    · exact hl₀ hx
    · exact hl₁ β hx
  exact (Function.update_of_ne hne u U).symm

end Operator

section Chart

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ} [NeZero n] {κ : Type*} [Fintype κ]
  [DecidableEq κ]

/-- The colour space. -/
local notation "𝔼" => EuclideanSpace ℂ κ

/-- **The operator on a domain reads the background only near the domain**: at fixed averagings
`Q'` and `Q`, if `U` and `U'` agree on every link based at the site `y` of a bond of `S` or at a
site `x` with `x + e_β = y`, then the multiscale operator on `S`, Landau part included, is the
same at `U` and at `U'`. -/
theorem multiscaleOneFormOperator_congr (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) {U U' : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼)}
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (h : ∀ b : BondOn S κ, ∀ x α, (x = b.1.1.1 ∨ ∃ β, x + Pi.single β 1 = b.1.1.1) →
      U ⟨x, α⟩ = U' ⟨x, α⟩) :
    multiscaleOneFormOperator S L k Ω U Q' Q a = multiscaleOneFormOperator S L k Ω U' Q' Q a := by
  ext b b'
  have hU : ∀ l : LatticeLink (ι → ZMod n) ι, l.site ∈ S ∨ l.site + Pi.single l.dir 1 ∈ S →
      U l = U' l := fun l hl ↦ h ⟨((l.site, l.dir), b.1.2), hl⟩ l.site l.dir (Or.inl rfl)
  have hD : (torusDiffMatrix U).submatrix id
      (Subtype.val : {x : (ι → ZMod n) × κ // x.1 ∈ S} → (ι → ZMod n) × κ) =
      (torusDiffMatrix U').submatrix id Subtype.val := by
    ext r x
    exact torusDiffMatrix_apply_congr hU r x.2
  have hR : multiscaleLandauProjection S L k Ω U Q' a =
      multiscaleLandauProjection S L k Ω U' Q' a :=
    multiscaleLandauProjection_congr hU fun _ _ _ ↦ rfl
  have hsub := multiscaleOneFormOperator_apply_sub_congr S L k Ω Q' Q a (h b) b'
  rw [hD, hR] at hsub
  exact sub_left_inj.1 hsub

/-- **Witness**: changing the background on one link `l` based neither at the site `y` of a bond
of `S` nor at a site `x` with `x + e_β = y` leaves the multiscale operator on `S` unchanged, at
every field `U` and every new value `u`. -/
theorem multiscaleOneFormOperator_update (S : Finset (ι → ZMod n)) (L k : ℕ)
    (Ω : ℕ → Finset (ι → ZMod n)) (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (Q' : Matrix ((ι → ZMod n) × κ) ((ι → ZMod n) × κ) ℂ)
    (Q : Matrix (LevelBond S L k Ω × κ) (((ι → ZMod n) × ι) × κ) ℂ) (a : ℝ)
    (l : LatticeLink (ι → ZMod n) ι) (u : unitary (𝔼 →L[ℂ] 𝔼))
    (hl : ∀ b : BondOn S κ, l.site ≠ b.1.1.1 ∧ ∀ β, l.site + Pi.single β 1 ≠ b.1.1.1) :
    multiscaleOneFormOperator S L k Ω U Q' Q a =
      multiscaleOneFormOperator S L k Ω (Function.update U l u) Q' Q a := by
  refine multiscaleOneFormOperator_congr S L k Ω Q' Q a fun b x α hx ↦ ?_
  have hne : (⟨x, α⟩ : LatticeLink (ι → ZMod n) ι) ≠ l := by
    rintro rfl
    rcases hx with hx | ⟨β, hx⟩
    · exact (hl b).1 hx
    · exact (hl b).2 β hx
  exact (Function.update_of_ne hne u U).symm

end Chart

end LatticeGauge.Multiscale

/-- info:
'LatticeGauge.Multiscale.eq_or_of_covariantCurlMatrix_apply_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.eq_or_of_covariantCurlMatrix_apply_ne_zero

/-- info:
'LatticeGauge.Multiscale.covariantCurlMatrix_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.covariantCurlMatrix_apply_congr

/-- info:
'LatticeGauge.Multiscale.conjTranspose_mul_covariantCurlMatrix_apply_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.conjTranspose_mul_covariantCurlMatrix_apply_congr

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_apply_sub_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOneFormOperator_apply_sub_congr

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_apply_sub_update' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOneFormOperator_apply_sub_update

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_congr' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOneFormOperator_congr

/-- info:
'LatticeGauge.Multiscale.multiscaleOneFormOperator_update' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Multiscale.multiscaleOneFormOperator_update
