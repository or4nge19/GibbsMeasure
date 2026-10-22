/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform

/-!
# The `k`-step background field

T. Bałaban, CMP 102 (1985), Theorem 1 for the `k`-fold block average `M^k`, at the flat field,
on the tower of tori `(ℤ/n_k)^ι → ⋯ → (ℤ/n_0)^ι`, `n_0 = N`, `n_{j+1} = L n_j` (`towerSize`).

**The `k`-step constraint.** In logarithmic coordinates at every level, `-i log M^k(exp (i Z))`
is the one-step constraint `coarseLogC` composed along the tower (`iterCoarseLogC`): `0` at `0`,
analytic there (`analyticAt_iterCoarseLogC_zero`), with linearisation the composed linear block
averages `Q^k` (`iterLinearAverageC`, `fderiv_iterCoarseLogC_zero_apply`); the iterated face
field is a right inverse, `Q^k (face^k B) = B` (`iterFaceFieldC`,
`iterLinearAverageC_iterFaceFieldC`). In the group variables, for Hermitian `Z` near `0`,
`-i log M^k(exp (i Z)) = b` gives `M^k(exp (i Z)) = exp (i b)` for the carrier's `k`-fold
block-averaging map (`towerBlockAverageMap`, `eventually_towerBlockAverageMap_unitaryField`).

**The tower axial gauge** (`towerAxialFields`): all fields at level `0`; at level `k + 1` the
fields vanishing on the axial trees of the `L`-blocks whose linearised average lies in the tower
axial gauge at level `k`. It is closed under the adjoint (`star_mem_towerAxialFields`), `Q^k` is
onto from it (`exists_mem_towerAxialFields_iterLinearAverageC_eq`: the face field at every
level), and a closed field in it with `Q^k h = 0` vanishes (`eq_zero_of_mem_towerAxialFields`:
`eq_zero_of_curlC_eq_zero` at every level, the linearised average preserving closed fields,
`curlC_linearAverageC_eq_zero`, from `Abelian.curl_torusBlockAverage_of_curl_eq_zero`).

**Theorem** (`exists_towerBackgroundField`). For a faithful positive trace on a
finite-dimensional C⋆-algebra and an ordering of all directions: a chart `ψ = (Z, λ)`, analytic
at `0`, of the constrained critical points of the holomorphic Wilson action on
`{-i log M^k(exp (i Z)) = b}` in the tower axial gauge, unique near `(0, 0, 0)`
(`AnalyticAt.exists_constrainedCritical`; Hessian `fderiv_fderiv_towerWilson_zero_apply_apply`,
nondegeneracy `tower_nondegenerate`). The neighbourhoods depend on the volume.

**Structures.** The averages of a field at every level (`levelLogC`: the finest level is the
field, `levelLogC_last`; the coarsest is `M^k`, `levelLogC_zero`; each level is the one-step
average of the next, `levelLogC_castSucc`), analytic at `0` (`analyticAt_levelLogC_zero`); for
retained bonds at every level, the constraint family `U ↦ M^λ U (b)` of a structure (CMP 119
(2.11)–(2.12), `structureLogC`, analytic: `analyticAt_structureLogC_zero`; the flat structure of
level `0` is `M^k`, `structureLogC_flat`).

**Not in this file.** The retention rule of Bałaban's structures on nested domains `Ω_j`
(which bonds of level `j` near the interfaces are retained) and the background field for a
structure (its linear inputs: `Q` onto from a gauge slice and nondegenerate on it); the
volume-uniform constants for `M^k`.
-/

@[expose] public section

open Filter Topology Complex

namespace LatticeGauge

/-! ### The tower of tori -/

section TowerSize

/-- **The tower of tori** `n₀ = N`, `n_{k+1} = L n_k`: the torus `(ℤ/n_{k+1})^ι` is blocked to
`(ℤ/n_k)^ι` by blocks of side `L`. -/
def towerSize (L N : ℕ) : ℕ → ℕ
  | 0 => N
  | k + 1 => L * towerSize L N k

@[simp]
theorem towerSize_zero (L N : ℕ) : towerSize L N 0 = N :=
  rfl

theorem towerSize_succ (L N k : ℕ) : towerSize L N (k + 1) = L * towerSize L N k :=
  rfl

theorem towerSize_eq (L N k : ℕ) : towerSize L N k = L ^ k * N := by
  induction k with
  | zero => simp
  | succ k ih => rw [towerSize_succ, ih, pow_succ]; ring

instance (L N : ℕ) [NeZero L] [NeZero N] (k : ℕ) : NeZero (towerSize L N k) :=
  ⟨by rw [towerSize_eq]; exact mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne N)⟩

end TowerSize

/-! ### The `k`-step constraint and its linearisation -/

section Iterate

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ}

variable (A L N) in
/-- **The `k`-step constraint** `-i log M^k(exp (i Z))`, in logarithmic coordinates at every
level: the one-step constraint `coarseLogC` from `(ℤ/n_{j+1})^ι` to `(ℤ/n_j)^ι`, composed. -/
noncomputable def iterCoarseLogC :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) → LatticeLink (ι → ZMod N) ι → A
  | 0 => id
  | k + 1 => fun Z ↦ iterCoarseLogC k (coarseLogC L (towerSize L N k) Z)

variable (A L N) in
/-- **The linearised `k`-step constraint** `Q^k`: the linearised block averages composed. -/
noncomputable def iterLinearAverageC :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) → LatticeLink (ι → ZMod N) ι → A
  | 0 => id
  | k + 1 => fun h ↦ iterLinearAverageC k (linearAverageC L (towerSize L N k) h)

variable (A L N) in
/-- **The iterated face field** from the coarsest torus to `(ℤ/n_k)^ι`. -/
noncomputable def iterFaceFieldC :
    (k : ℕ) → (LatticeLink (ι → ZMod N) ι → A) → LatticeLink (ι → ZMod (towerSize L N k)) ι → A
  | 0 => id
  | k + 1 => fun B ↦ faceFieldC L (towerSize L N k) (iterFaceFieldC k B)

theorem iterCoarseLogC_zero_apply (k : ℕ) :
    iterCoarseLogC A L N k (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterCoarseLogC A L N k (coarseLogC L (towerSize L N k) 0) = 0
    rw [coarseLogC_zero, ih]

theorem analyticAt_iterCoarseLogC_zero [NeZero L] [NeZero N] (k : ℕ) :
    AnalyticAt ℂ (iterCoarseLogC (ι := ι) A L N k) 0 := by
  induction k with
  | zero =>
    change AnalyticAt ℂ id (0 : LatticeLink (ι → ZMod N) ι → A)
    exact analyticAt_id
  | succ k ih =>
    have h₁ : AnalyticAt ℂ (iterCoarseLogC (ι := ι) A L N k)
        (coarseLogC L (towerSize L N k) 0) := by
      rw [coarseLogC_zero]
      exact ih
    exact h₁.comp (analyticAt_coarseLogC_zero (L := L) (N := towerSize L N k))

theorem fderiv_comp_coarseLogC_zero_apply [NeZero L] {M : ℕ} [NeZero M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : (LatticeLink (ι → ZMod M) ι → A) → F}
    (hg : DifferentiableAt ℂ g 0) (h : LatticeLink (ι → ZMod (L * M)) ι → A) :
    fderiv ℂ (g ∘ coarseLogC L M) 0 h = fderiv ℂ g 0 (linearAverageC L M h) := by
  have hg' : DifferentiableAt ℂ g (coarseLogC L M 0) := by
    rw [coarseLogC_zero]
    exact hg
  rw [fderiv_comp 0 hg' (analyticAt_coarseLogC_zero (L := L) (N := M)).differentiableAt,
    ContinuousLinearMap.comp_apply, coarseLogC_zero, fderiv_coarseLogC_zero_apply]

/-- **The linearisation of the `k`-step constraint** is `Q^k`. -/
theorem fderiv_iterCoarseLogC_zero_apply [NeZero L] [NeZero N] (k : ℕ)
    (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    fderiv ℂ (iterCoarseLogC A L N k) 0 h = iterLinearAverageC A L N k h := by
  induction k with
  | zero =>
    change fderiv ℂ id (0 : LatticeLink (ι → ZMod N) ι → A) h = h
    rw [fderiv_id]
    rfl
  | succ k ih =>
    exact (fderiv_comp_coarseLogC_zero_apply (L := L) (M := towerSize L N k)
      (analyticAt_iterCoarseLogC_zero k).differentiableAt h).trans (ih _)

/-- **The iterated face field is a right inverse of `Q^k`.** -/
theorem iterLinearAverageC_iterFaceFieldC [NeZero L] [NeZero N] (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → A) :
    iterLinearAverageC A L N k (iterFaceFieldC A L N k B) = B := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change iterLinearAverageC A L N k
      (linearAverageC L (towerSize L N k) (faceFieldC L (towerSize L N k)
        (iterFaceFieldC A L N k B))) = B
    rw [linearAverageC_faceFieldC, ih]

/-- `Q^k` commutes with the adjoint. -/
theorem iterLinearAverageC_star (k : ℕ) (h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    iterLinearAverageC A L N k (fun l ↦ star (h l)) =
      fun c ↦ star (iterLinearAverageC A L N k h c) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := linearAverageC_star (L := L) (N := towerSize L N k) (A := A) (ι := ι) h
    change iterLinearAverageC A L N k (linearAverageC L (towerSize L N k) fun l ↦ star (h l)) =
      fun c ↦ star (iterLinearAverageC A L N k (linearAverageC L (towerSize L N k) h) c)
    rw [e, ih]

/-- **The linearised block average maps closed fields to closed fields**: the abelian
`Abelian.curl_torusBlockAverage_of_curl_eq_zero` in every real coordinate. -/
theorem curlC_linearAverageC_eq_zero [NeZero L] [NeZero N]
    {h : LatticeLink (ι → ZMod (L * N)) ι → A} (hh : ∀ p, curlC (Pi.single · 1) h p = 0)
    (p : LatticePlaquette (ι → ZMod N) ι) :
    curlC (Pi.single · 1) (linearAverageC L N h) p = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun φ ↦ ?_
  have hφ : Abelian.curl (Pi.single · 1) (fun l ↦ φ (h l)) = 0 := by
    funext q
    rw [← map_curlC, hh q, map_zero, Pi.zero_apply]
  rw [map_curlC, show (fun c ↦ φ (linearAverageC L N h c)) =
      Abelian.torusBlockAverage L N (fun l ↦ φ (h l)) from funext fun c ↦ map_linearAverageC φ h c,
    Abelian.curl_torusBlockAverage_of_curl_eq_zero hφ, Pi.zero_apply]

end Iterate

/-! ### The tower axial gauge -/

section TowerAxial

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

variable (A L N) in
/-- **The tower axial gauge**: at level `0` all fields; at level `k + 1` the fields vanishing on
the axial trees of the `L`-blocks of `(ℤ/n_{k+1})^ι` (`axialFields`) whose linearised block
average lies in the tower axial gauge at level `k`. -/
noncomputable def towerAxialFields (o : List ι) :
    (k : ℕ) → Submodule ℂ (LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
  | 0 => ⊤
  | k + 1 => (axialFields A L (towerSize L N k) o ⊓ (towerAxialFields o k).comap
      (fderiv ℂ (coarseLogC (A := A) (ι := ι) L (towerSize L N k)) 0).toLinearMap :
        Submodule ℂ (LatticeLink (ι → ZMod (L * towerSize L N k)) ι → A))

theorem mem_towerAxialFields_succ {o : List ι} {k : ℕ}
    {h : LatticeLink (ι → ZMod (L * towerSize L N k)) ι → A} :
    h ∈ towerAxialFields A L N o (k + 1) ↔
      h ∈ axialFields A L (towerSize L N k) o ∧
        linearAverageC L (towerSize L N k) h ∈ towerAxialFields A L N o k := by
  change h ∈ axialFields A L (towerSize L N k) o ⊓ (towerAxialFields A L N o k).comap
    (fderiv ℂ (coarseLogC (A := A) (ι := ι) L (towerSize L N k)) 0).toLinearMap ↔ _
  rw [Submodule.mem_inf, Submodule.mem_comap, ContinuousLinearMap.coe_coe,
    fderiv_coarseLogC_zero_apply]

omit [NeZero L] [NeZero N] in
theorem linearAverageC_star_mem {M : ℕ} {S : Submodule ℂ (LatticeLink (ι → ZMod M) ι → A)}
    (hS : ∀ g ∈ S, (fun l ↦ star (g l)) ∈ S) {h : LatticeLink (ι → ZMod (L * M)) ι → A}
    (hh : linearAverageC L M h ∈ S) : linearAverageC L M (fun l ↦ star (h l)) ∈ S := by
  rw [linearAverageC_star]
  exact hS _ hh

/-- The tower axial gauge is closed under the adjoint. -/
theorem star_mem_towerAxialFields {o : List ι} (k : ℕ)
    {h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A} (hh : h ∈ towerAxialFields A L N o k) :
    (fun l ↦ star (h l)) ∈ towerAxialFields A L N o k := by
  induction k with
  | zero => exact Submodule.mem_top
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := mem_towerAxialFields_succ.1 hh
    change (fun l : LatticeLink (ι → ZMod (L * towerSize L N k)) ι ↦ star (h l)) ∈
      towerAxialFields A L N o (k + 1)
    exact mem_towerAxialFields_succ.2 ⟨star_mem_axialFields o h₁,
      linearAverageC_star_mem (fun g hg ↦ ih hg) h₂⟩

/-- **`Q^k` is onto from the tower axial gauge**: the face field at every level. -/
theorem exists_mem_towerAxialFields_iterLinearAverageC_eq (o : List ι) (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → A) :
    ∃ h ∈ towerAxialFields A L N o k, iterLinearAverageC A L N k h = B := by
  induction k with
  | zero => exact ⟨B, Submodule.mem_top, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg, hgB⟩ := ih
    refine ⟨faceFieldC L (towerSize L N k) g, mem_towerAxialFields_succ.2
      ⟨faceFieldC_mem_axialFields o g, by rw [linearAverageC_faceFieldC]; exact hg⟩, ?_⟩
    change iterLinearAverageC A L N k
      (linearAverageC L (towerSize L N k) (faceFieldC L (towerSize L N k) g)) = B
    rw [linearAverageC_faceFieldC, hgB]

/-- **Nondegeneracy of the tower axial gauge**: a closed field in the tower axial gauge with
`Q^k h = 0` vanishes (`eq_zero_of_curlC_eq_zero` at every level, `Q` preserving closed fields:
`curlC_linearAverageC_eq_zero`). -/
theorem eq_zero_of_mem_towerAxialFields {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o) (k : ℕ)
    {h : LatticeLink (ι → ZMod (towerSize L N k)) ι → A} (hh : h ∈ towerAxialFields A L N o k)
    (hcurl : ∀ p, curlC (Pi.single · 1) h p = 0) (hQ : iterLinearAverageC A L N k h = 0) :
    h = 0 := by
  induction k with
  | zero => exact hQ
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := mem_towerAxialFields_succ.1 hh
    have hQ₁ := ih h₂ (curlC_linearAverageC_eq_zero hcurl) hQ
    exact eq_zero_of_curlC_eq_zero ho ho' h₁ hcurl hQ₁

end TowerAxial

/-! ### The `k`-step background field at the flat field -/

section Main

open scoped ComplexOrder

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] (o : List ι) (k : ℕ) (τ : A →L[ℂ] ℂ)

variable (A L N) in
/-- The holomorphic Wilson action on the tower axial gauge at level `k`. -/
noncomputable def towerWilson (Z : towerAxialFields A L N o k) : ℂ :=
  wilsonActionC (Pi.single · 1) τ (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)

variable (A L N) in
/-- The `k`-step constraint on the tower axial gauge at level `k`. -/
noncomputable def towerConstraint (Z : towerAxialFields A L N o k) :
    LatticeLink (ι → ZMod N) ι → A :=
  iterCoarseLogC A L N k (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)

theorem analyticAt_towerWilson (Z₀ : towerAxialFields A L N o k) :
    AnalyticAt ℂ (towerWilson A L N o k τ) Z₀ :=
  (analyticAt_wilsonActionC _ τ _).comp ((towerAxialFields A L N o k).subtypeL.analyticAt Z₀)

theorem analyticAt_towerConstraint_zero : AnalyticAt ℂ (towerConstraint A L N o k) 0 := by
  have h : AnalyticAt ℂ (iterCoarseLogC (ι := ι) A L N k)
      ((towerAxialFields A L N o k).subtypeL 0) := by
    rw [map_zero]
    exact analyticAt_iterCoarseLogC_zero k
  exact h.comp ((towerAxialFields A L N o k).subtypeL.analyticAt 0)

omit [NeZero L] [NeZero N] in
@[simp]
theorem towerConstraint_zero : towerConstraint A L N o k 0 = 0 :=
  iterCoarseLogC_zero_apply k

theorem fderiv_towerWilson_eq (Z : towerAxialFields A L N o k) :
    fderiv ℂ (towerWilson A L N o k τ) Z =
      fderiv ℂ (wilsonActionC (Pi.single · 1) τ) Z ∘L (towerAxialFields A L N o k).subtypeL :=
  ((analyticAt_wilsonActionC _ τ _).differentiableAt.hasFDerivAt.comp Z
    (towerAxialFields A L N o k).subtypeL.hasFDerivAt).fderiv

theorem fderiv_towerWilson_zero : fderiv ℂ (towerWilson A L N o k τ) 0 = 0 := by
  rw [fderiv_towerWilson_eq, Submodule.coe_zero,
    fderiv_wilsonActionC_zero (Pi.single · (1 : ZMod (towerSize L N k))) τ,
    ContinuousLinearMap.zero_comp]

theorem fderiv_towerConstraint_zero_apply (Z : towerAxialFields A L N o k) :
    fderiv ℂ (towerConstraint A L N o k) 0 Z =
      iterLinearAverageC A L N k (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) := by
  have hg : DifferentiableAt ℂ (iterCoarseLogC (ι := ι) A L N k)
      ((towerAxialFields A L N o k).subtypeL 0) := by
    rw [map_zero]
    exact (analyticAt_iterCoarseLogC_zero k).differentiableAt
  have h := (hg.hasFDerivAt.comp (0 : towerAxialFields A L N o k)
    (towerAxialFields A L N o k).subtypeL.hasFDerivAt).fderiv
  change fderiv ℂ (iterCoarseLogC A L N k ∘ (towerAxialFields A L N o k).subtypeL) 0 Z = _
  rw [h, ContinuousLinearMap.comp_apply, map_zero, fderiv_iterCoarseLogC_zero_apply]
  rfl

/-- **The Hessian of the action on the tower axial gauge at the flat field**:
`(Z, W) ↦ ∑_p τ (curl Z (p) curl W (p))`. -/
theorem fderiv_fderiv_towerWilson_zero_apply_apply (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (Z W : towerAxialFields A L N o k) :
    fderiv ℂ (fderiv ℂ (towerWilson A L N o k τ)) 0 Z W =
      ∑ p : LatticePlaquette (ι → ZMod (towerSize L N k)) ι,
        τ (curlC (Pi.single · 1) (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) p *
          curlC (Pi.single · 1) (W : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) p) := by
  set ι' := (towerAxialFields A L N o k).subtypeL
  set Pre := (ContinuousLinearMap.compL ℂ (towerAxialFields A L N o k)
    (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) ℂ).flip ι'
  have hfd : fderiv ℂ (towerWilson A L N o k τ) =
      fun Z ↦ Pre (fderiv ℂ (wilsonActionC (Pi.single · 1) τ) (ι' Z)) := by
    funext Z
    exact fderiv_towerWilson_eq o k τ Z
  have h₀ : HasFDerivAt (fun Z ↦ fderiv ℂ (wilsonActionC (Pi.single · 1) τ) (ι' Z))
      (fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1) τ)) (ι' 0) ∘L ι') 0 :=
    HasFDerivAt.comp (g := fderiv ℂ (wilsonActionC (Pi.single · 1) τ)) (f := ι') 0
      (analyticAt_wilsonActionC _ τ _).fderiv.differentiableAt.hasFDerivAt ι'.hasFDerivAt
  have h₁ : HasFDerivAt (fun Z ↦ Pre (fderiv ℂ (wilsonActionC (Pi.single · 1) τ) (ι' Z)))
      (Pre ∘L (fderiv ℂ (fderiv ℂ (wilsonActionC (Pi.single · 1) τ)) (ι' 0) ∘L ι')) 0 :=
    HasFDerivAt.comp (g := Pre) 0 Pre.hasFDerivAt h₀
  rw [hfd, h₁.fderiv]
  simp only [ContinuousLinearMap.comp_apply, map_zero, Pre,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply]
  exact fderiv_fderiv_wilsonActionC_zero_apply_apply _ τ hτ _ _

/-- **Nondegeneracy of the constrained Hessian on the tower axial gauge** (test against `Z⋆`, as
in `axial_nondegenerate`, with `eq_zero_of_mem_towerAxialFields`). -/
theorem tower_nondegenerate {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (Z : towerAxialFields A L N o k)
    (hZ : fderiv ℂ (towerConstraint A L N o k) 0 Z = 0)
    (hZW : ∀ W, fderiv ℂ (towerConstraint A L N o k) 0 W = 0 →
      fderiv ℂ (fderiv ℂ (towerWilson A L N o k τ)) 0 Z W = 0) : Z = 0 := by
  rw [fderiv_towerConstraint_zero_apply] at hZ
  set W : towerAxialFields A L N o k :=
    ⟨fun l ↦ star ((Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) l),
      star_mem_towerAxialFields k Z.2⟩
  have hWQ : fderiv ℂ (towerConstraint A L N o k) 0 W = 0 := by
    rw [fderiv_towerConstraint_zero_apply]
    change iterLinearAverageC A L N k
      (fun l ↦ star ((Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) l)) = 0
    rw [iterLinearAverageC_star, hZ]
    funext c
    simp
  have h0 := hZW W hWQ
  rw [fderiv_fderiv_towerWilson_zero_apply_apply o k τ hτ] at h0
  change ∑ p, τ (curlC (Pi.single · 1) (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) p *
    curlC (Pi.single · 1)
      (fun l ↦ star ((Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) l)) p) = 0 at h0
  simp only [curlC_star] at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ hpos _).1 h0
  exact Subtype.ext (eq_zero_of_mem_towerAxialFields ho ho' k Z.2
    (fun p ↦ hfaith _ (h1 p (Finset.mem_univ p))) hZ)

/-- **The `k`-step background field at the flat field** (T. Bałaban, CMP 102 (1985), Theorem 1
for the `k`-fold average `M^k`, near the flat field, on the tower of tori
`(ℤ/L^k N)^ι → ⋯ → (ℤ/N)^ι`, constants not quantified). For a faithful positive trace `τ` on a
finite-dimensional C⋆-algebra `A` and an ordering `o` of all the directions there is
`ψ = (Z, λ)`, analytic at `0` with `ψ 0 = (0, 0)`, such that for coarse data `b` near `0` the
field `Z b` in the tower axial gauge satisfies the `k`-step constraint
`-i log M^k(exp (i Z b)) = b` and is a critical point of the holomorphic Wilson action on the
constraint set with multiplier `λ b`; near `(0, 0, 0)` these are the only constrained critical
points in the tower axial gauge. -/
theorem exists_towerBackgroundField [FiniteDimensional ℂ A] {o : List ι} (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (hτ : ∀ a b, τ (a * b) = τ (b * a)) (hpos : ∀ a : A, 0 ≤ τ (a * star a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ψ : (LatticeLink (ι → ZMod N) ι → A) →
        towerAxialFields A L N o k × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A),
      ψ 0 = (0, 0) ∧ AnalyticAt ℂ ψ 0 ∧
      (∀ᶠ b in 𝓝 0, towerConstraint A L N o k (ψ b).1 = b ∧
        fderiv ℂ (towerWilson A L N o k τ) (ψ b).1 =
          (ψ b).2 ∘L fderiv ℂ (towerConstraint A L N o k) (ψ b).1) ∧
      ∀ᶠ p in 𝓝 ((0, (0, 0)) : (LatticeLink (ι → ZMod N) ι → A) ×
          (towerAxialFields A L N o k × StrongDual ℂ (LatticeLink (ι → ZMod N) ι → A))),
        (towerConstraint A L N o k p.2.1 = p.1 ∧ fderiv ℂ (towerWilson A L N o k τ) p.2.1 =
          p.2.2 ∘L fderiv ℂ (towerConstraint A L N o k) p.2.1) ↔ ψ p.1 = p.2 := by
  have hsurj : Function.Surjective (fderiv ℂ (towerConstraint A L N o k) 0) := fun B ↦ by
    obtain ⟨h, hh, hQ⟩ := exists_mem_towerAxialFields_iterLinearAverageC_eq (A := A) (L := L) o k B
    exact ⟨⟨h, hh⟩, by rw [fderiv_towerConstraint_zero_apply]; exact hQ⟩
  have h := AnalyticAt.exists_constrainedCritical (analyticAt_towerWilson o k τ 0)
    (analyticAt_towerConstraint_zero o k) (fderiv_towerWilson_zero o k τ) hsurj
    (tower_nondegenerate k τ ho ho' hτ hpos hfaith)
  rw [towerConstraint_zero] at h
  exact h

end Main

/-! ### The `k`-step constraint in the group variables -/

section Group

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ}

variable (L N) in
/-- **The `k`-fold block-averaging map** `M^k` of the carrier, `(ℤ/n_k)^ι → (ℤ/N)^ι`: the
one-step maps `torusBlockAverageMap` composed along the tower. -/
noncomputable def towerBlockAverageMap :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → unitary A) →
      LatticeLink (ι → ZMod N) ι → unitary A
  | 0 => id
  | k + 1 => fun U ↦ towerBlockAverageMap k (torusBlockAverageMap L (towerSize L N k) U)

theorem tendsto_coarseLogC_zero [NeZero L] {M : ℕ} [NeZero M] :
    Tendsto (coarseLogC (A := A) (ι := ι) L M) (𝓝 0) (𝓝 0) := by
  simpa using (analyticAt_coarseLogC_zero (A := A) (ι := ι) (L := L) (N := M)).continuousAt.tendsto

/-- **The `k`-step constraint in the carrier's variables**: near the flat field, a Hermitian
field `Z` with `-i log M^k(exp (i Z)) = b` (`iterCoarseLogC`) has `M^k(exp (i Z)) = exp (i b)`
under the carrier's `k`-fold block-averaging map. -/
theorem eventually_towerBlockAverageMap_unitaryField [NeZero L] [NeZero N] (k : ℕ) :
    ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A), ∀ hZ : fieldStar Z = Z,
      ∀ b (hb : fieldStar b = b), iterCoarseLogC A L N k Z = b →
        towerBlockAverageMap L N k (unitaryField Z hZ) = unitaryField b hb := by
  induction k with
  | zero =>
    refine Eventually.of_forall fun Z hZ b hb hZb ↦ ?_
    subst hZb
    rfl
  | succ k ih =>
    have h₁ := eventually_torusBlockAverageMap_unitaryField (A := A) (ι := ι) (L := L)
      (N := towerSize L N k)
    have h₂ := eventually_coarseLogC_star (A := A) (ι := ι) (L := L) (N := towerSize L N k)
    have h₃ := (tendsto_coarseLogC_zero (A := A) (ι := ι) (L := L)
      (M := towerSize L N k)).eventually ih
    filter_upwards [h₁, h₂, h₃] with Z hZ₁ hZ₂ hZ₃ hZ b hb hZb
    have hs : fieldStar (coarseLogC L (towerSize L N k) Z) = coarseLogC L (towerSize L N k) Z := by
      funext c
      rw [fieldStar_apply, ← congrFun hZ₂ c]
      exact congrArg (fun W ↦ coarseLogC L (towerSize L N k) W c) hZ
    change towerBlockAverageMap L N k (torusBlockAverageMap L (towerSize L N k)
      (unitaryField Z hZ)) = unitaryField b hb
    rw [hZ₁ hZ _ hs rfl]
    exact hZ₃ hs b hb hZb

end Group

/-! ### Averages at every level and the constraint family of a structure -/

section Levels

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ}

variable (A L N) in
/-- **The averages of a field at every level of the tower**: for `Z` on `(ℤ/n_k)^ι` and
`j ≤ k`, the `(k - j)`-fold average `-i log M^{k-j}(exp (i Z))` on `(ℤ/n_j)^ι`, in logarithmic
coordinates (`levelLogC A L N k Z (Fin.last k) = Z`, and each level is the one-step average of
the next: `levelLogC_castSucc`). -/
noncomputable def levelLogC :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N k)) ι → A) →
      (j : Fin (k + 1)) → LatticeLink (ι → ZMod (towerSize L N j)) ι → A
  | 0, Z, j => Fin.lastCases (motive := fun j : Fin 1 ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → A) Z (fun i ↦ i.elim0) j
  | k + 1, Z, j => Fin.lastCases (motive := fun j : Fin (k + 2) ↦
      LatticeLink (ι → ZMod (towerSize L N j)) ι → A) Z
      (fun i ↦ levelLogC k (coarseLogC L (towerSize L N k) Z) i) j

@[simp]
theorem levelLogC_last (k : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    levelLogC A L N k Z (Fin.last k) = Z := by
  cases k <;> simp only [levelLogC, Fin.lastCases_last]

theorem levelLogC_succ_castSucc (k : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N (k + 1))) ι → A)
    (i : Fin (k + 1)) :
    levelLogC A L N (k + 1) Z i.castSucc =
      levelLogC A L N k (coarseLogC L (towerSize L N k) Z) i := by
  simp only [levelLogC, Fin.lastCases_castSucc]

/-- **The coarsest level is the `k`-step constraint.** -/
theorem levelLogC_zero (k : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) :
    levelLogC A L N k Z 0 = iterCoarseLogC A L N k Z := by
  induction k with
  | zero => exact levelLogC_last 0 Z
  | succ k ih => exact (levelLogC_succ_castSucc k Z 0).trans (ih _)

/-- **Nesting of the averages along the tower**: each level is the one-step average of the next
finer one. -/
theorem levelLogC_castSucc (k : ℕ) (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
    (j : Fin k) :
    levelLogC A L N k Z j.castSucc =
      coarseLogC L (towerSize L N j) (levelLogC A L N k Z j.succ) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · have e₁ : levelLogC A L N (k + 1) Z (Fin.last k).castSucc =
          coarseLogC L (towerSize L N k) Z :=
        (levelLogC_succ_castSucc k Z (Fin.last k)).trans (levelLogC_last k _)
      have e₂ : levelLogC A L N (k + 1) Z (Fin.last k).succ = Z := levelLogC_last (k + 1) Z
      exact e₁.trans (congrArg (coarseLogC L (towerSize L N k)) e₂.symm)
    · have e₁ := levelLogC_succ_castSucc k Z i.castSucc
      have e₂ := levelLogC_succ_castSucc k Z i.succ
      exact e₁.trans ((ih _ i).trans (congrArg (coarseLogC L (towerSize L N i)) e₂.symm))

theorem levelLogC_zero_apply (k : ℕ) (j : Fin (k + 1)) :
    levelLogC A L N k (0 : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) j = 0 := by
  induction k with
  | zero => exact Fin.lastCases (levelLogC_last 0 0) (fun i ↦ i.elim0) j
  | succ k ih =>
    refine Fin.lastCases (levelLogC_last _ 0) (fun i ↦ ?_) j
    exact (levelLogC_succ_castSucc k 0 i).trans ((congrArg (fun W ↦ levelLogC A L N k W i)
      (coarseLogC_zero (A := A) (ι := ι) (L := L) (N := towerSize L N k))).trans (ih i))

theorem analyticAt_levelLogC_zero [NeZero L] [NeZero N] (k : ℕ) (j : Fin (k + 1)) :
    AnalyticAt ℂ (fun Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A ↦ levelLogC A L N k Z j)
      0 := by
  induction k with
  | zero =>
    refine Fin.lastCases ?_ (fun i ↦ i.elim0) j
    simp only [levelLogC_last]
    exact analyticAt_id
  | succ k ih =>
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [levelLogC_last]
      exact analyticAt_id
    · simp only [levelLogC_succ_castSucc]
      have h₁ : AnalyticAt ℂ (fun Z ↦ levelLogC A L N k Z i)
          (coarseLogC (A := A) (ι := ι) L (towerSize L N k) 0) := by
        rw [coarseLogC_zero]
        exact ih i
      exact h₁.comp (analyticAt_coarseLogC_zero (L := L) (N := towerSize L N k))

variable (A L N) in
/-- **The constraint family of a structure** (T. Bałaban, CMP 119 (1988), (2.11)–(2.12), in the
form of the companion account: the functionals `U ↦ M^λ U (b)`, `λ` the levels and `b` the
retained bonds of level `λ`): for retained bonds `R j` at every level `j ≤ k`, a field `Z` on the
finest torus is mapped to its averages `levelLogC` on the retained bonds. -/
noncomputable def structureLogC (k : ℕ)
    (R : (j : Fin (k + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A) : (j : Fin (k + 1)) → R j → A :=
  fun j b ↦ levelLogC A L N k Z j b

theorem analyticAt_structureLogC_zero [NeZero L] [NeZero N] (k : ℕ)
    (R : (j : Fin (k + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) :
    AnalyticAt ℂ (structureLogC A L N k R) 0 :=
  analyticAt_pi_iff.2 fun j ↦ analyticAt_pi_iff.2 fun b ↦
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N j)) ι ↦
      A) (b : LatticeLink (ι → ZMod (towerSize L N j)) ι)).analyticAt _ |>.comp
        (analyticAt_levelLogC_zero k j)

/-- The flat structure of level `0` (all coarse bonds retained, no finer ones) has the
`k`-step constraint. -/
theorem structureLogC_flat [NeZero L] [NeZero N] (k : ℕ)
    (Z : LatticeLink (ι → ZMod (towerSize L N k)) ι → A)
    (b : LatticeLink (ι → ZMod N) ι) :
    structureLogC A L N k (fun j ↦ if (j : ℕ) = 0 then Finset.univ else ∅) Z 0
      ⟨b, by simp only [Fin.val_zero, ↓reduceIte]; exact Finset.mem_univ _⟩ =
        iterCoarseLogC A L N k Z b := by
  simp only [structureLogC, levelLogC_zero]

end Levels

end LatticeGauge
