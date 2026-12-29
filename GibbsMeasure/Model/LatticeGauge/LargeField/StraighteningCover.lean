/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.Straightening
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover
public import GibbsMeasure.Model.LatticeGauge.ConstantCurvatureTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatAveragingDifferences

/-!
# The straightened iterates under the coverings of the tori

For `N ∣ P` the tori of the tower over `(ℤ/P)^ι` cover those over `(ℤ/N)^ι` by the reductions
`Abelian.torusReduce`. The averaged contour variables, the complex branch of the block average, the
straightening maps and the straightened iterates of a pulled-back field and form are the
pull-backs of those of the field and the form.

* `complexContourMean_comp_map`, `complexBlockLoop_comp_map`: along an additive map of the
  lattices sending the steps to the steps;
* `complexBlockAverage_torusReduce`, `straighteningStep_torusReduce`: the one-step maps;
* `straightenedIterate_torusReduce`: the iterates;
* `injOn_torusReduce_determiningLinks`, `fderiv_straightenedIterate_apply_torusReduce`,
  `fderiv_straightenedIterate_cast_torusReduce`: the reduction is injective on the determining
  links, and the derivatives of the evaluated iterates correspond (no differentiability assumed).
-/

@[expose] public section

open NormedSpace
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

/-- **The averaged contour variables along a morphism of lattices**: for an additive map `π`
sending the steps to the steps, the averaged contour variable of the pulled-back field at `y` is
that of the field at `π y`. -/
theorem complexContourMean_comp_map {X X' ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CStarAlgebra A] [AddGroup X] [AddGroup X'] {e : ι → X} {e' : ι → X'} (π : X →+ X')
    (hπ : ∀ μ, π (e μ) = e' μ) (U : LatticeLink X' ι → Aˣ) (y : X) (m : ι → ℤ) :
    complexContourMean e (fun l ↦ U ⟨π l.site, l.dir⟩) y m = complexContourMean e' U (π y) m := by
  unfold complexContourMean
  simp only [pathHolonomy_comp_map π hπ U]

/-- **The loops of the complex branch along a morphism of lattices.** -/
theorem complexBlockLoop_comp_map {X X' ι A : Type*} [Fintype ι] [DecidableEq ι]
    [CStarAlgebra A] [AddCommGroup X] [AddCommGroup X'] {e : ι → X} {e' : ι → X'}
    (π : X →+ X') (hπ : ∀ μ, π (e μ) = e' μ) (L : ℕ) (U : LatticeLink X' ι → Aˣ) (y : X)
    (μ : ι) (m : ι → ℤ) :
    complexBlockLoop e L (fun l ↦ U ⟨π l.site, l.dir⟩) y μ m =
      complexBlockLoop e' L U (π y) μ m := by
  have h1 : π (y + ∑ ν, m ν • e ν) = π y + ∑ ν, m ν • e' ν := by
    simp only [map_add, map_sum, map_zsmul, hπ]
  have h2 : π (y + L • e μ) = π y + L • e' μ := by
    simp only [map_add, map_nsmul, hπ]
  unfold complexBlockLoop
  rw [complexContourMean_comp_map π hπ U, complexContourMean_comp_map π hπ U,
    pathHolonomy_comp_map π hπ U, pathHolonomy_comp_map π hπ U, h1, h2]

open Abelian in
/-- **The complex branch of the block average of a pulled-back field** is the pull-back of the
complex branch. -/
theorem complexBlockAverage_torusReduce {ι A : Type*} [Fintype ι] [LinearOrder ι]
    [CStarAlgebra A] {L N P : ℕ} [NeZero P] (h : N ∣ P)
    (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) (c : LatticeLink (ι → ZMod P) ι) :
    complexBlockAverage L P
        (fun l ↦ U ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      complexBlockAverage L N U ⟨torusReduce ι h c.site, c.dir⟩ := by
  have hπ : ∀ μ : ι, torusReduce ι (mul_dvd_mul_left L h) (Pi.single μ 1) = Pi.single μ 1 :=
    torusReduce_single (mul_dvd_mul_left L h)
  have hc : torusReduce ι (mul_dvd_mul_left L h) (torusBlockCenter L P c.site) =
      torusBlockCenter L N (torusReduce ι h c.site) := torusReduce_torusBlockCenter h c.site
  unfold complexBlockAverage
  simp only [complexBlockLoop_comp_map (torusReduce ι (mul_dvd_mul_left L h)) hπ L U,
    pathHolonomy_comp_map (torusReduce ι (mul_dvd_mul_left L h)) hπ U]
  rw [hc]

namespace LargeField

open Abelian

/-- **The straightening angle of a pulled-back field and form.** -/
theorem straighteningAngle_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N P : ℕ} [NeZero P] (h : N ∣ P)
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod P) (m : ι → ℤ) :
    straighteningAngle L P (fun l ↦ W ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ a ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) y m =
      straighteningAngle L N W a (torusReduce ι h y) m := by
  have hπ : ∀ μ : ι, torusReduce ι (mul_dvd_mul_left L h) (Pi.single μ 1) = Pi.single μ 1 :=
    torusReduce_single (mul_dvd_mul_left L h)
  have e : expField (fun l ↦ ((a ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :
        tracelessSubmodule n) : Matrix n n ℂ)) *
      (fun l ↦ W ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun l ↦ (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := rfl
  have hc : torusReduce ι (mul_dvd_mul_left L h) (torusBlockCenter L P y) =
      torusBlockCenter L N (torusReduce ι h y) := torusReduce_torusBlockCenter h y
  unfold straighteningAngle
  simp only [e, complexContourMean_comp_map (torusReduce ι (mul_dvd_mul_left L h)) hπ
      (expField (fun l ↦ (a l : Matrix n n ℂ)) * W),
    complexContourMean_comp_map (torusReduce ι (mul_dvd_mul_left L h)) hπ W]
  rw [hc]

/-- **The straightening vertex of a pulled-back field and form.** -/
theorem straighteningVertex_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N P : ℕ} [NeZero P] (h : N ∣ P)
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (y : ι → ZMod P) :
    straighteningVertex L P (fun l ↦ W ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ a ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) y =
      straighteningVertex L N W a (torusReduce ι h y) := by
  unfold straighteningVertex
  simp only [straighteningAngle_torusReduce h W a]

/-- **The one-step straightened average of a pulled-back field and form** is the pull-back. -/
theorem straighteningStep_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N P : ℕ} [NeZero P] (h : N ∣ P)
    (W : LatticeLink (ι → ZMod (L * N)) ι → (Matrix n n ℂ)ˣ) (a : Form ι n (ι → ZMod (L * N)))
    (c : LatticeLink (ι → ZMod P) ι) :
    straighteningStep L P (fun l ↦ W ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩)
        (fun l ↦ a ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) c =
      straighteningStep L N W a ⟨torusReduce ι h c.site, c.dir⟩ := by
  have e : expField (fun l ↦ ((a ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ :
        tracelessSubmodule n) : Matrix n n ℂ)) *
      (fun l ↦ W ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun l ↦ (expField (fun l ↦ (a l : Matrix n n ℂ)) * W)
        ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩ := rfl
  unfold straighteningStep
  simp only [e, straighteningVertex_torusReduce h W a,
    complexBlockAverage_torusReduce h (expField (fun l ↦ (a l : Matrix n n ℂ)) * W),
    complexBlockAverage_torusReduce h W, map_add, torusReduce_single]

/-- **The straightened iterates of a pulled-back field and form are the pull-backs** of the
straightened iterates, for the coverings of the towers over `(ℤ/N)^ι` and `(ℤ/P)^ι`, `N ∣ P`. -/
theorem straightenedIterate_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n]
    [DecidableEq n] {L N P : ℕ} [NeZero L] [NeZero P] (h : N ∣ P) (m : ℕ) :
    ∀ (k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
      (a : Form ι n (ι → ZMod (towerSize L N (m + k)))),
      straightenedIterate L P m k
          (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩)
          (fun l ↦ a ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) =
        fun c ↦ straightenedIterate L N m k U a
          ⟨torusReduce ι (towerSize_dvd_towerSize h m) c.site, c.dir⟩ := by
  intro k
  induction k with
  | zero => intro U a; rfl
  | succ k ih =>
    intro U a
    have h1 : complexBlockAverage L (towerSize L P (m + k))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + (k + 1))) l.site, l.dir⟩) =
        fun l ↦ complexBlockAverage L (towerSize L N (m + k)) U
          ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩ :=
      funext fun l ↦ complexBlockAverage_torusReduce (towerSize_dvd_towerSize h (m + k)) U l
    have h2 : straighteningStep L (towerSize L P (m + k))
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + (k + 1))) l.site, l.dir⟩)
        (fun l ↦ a ⟨torusReduce ι (towerSize_dvd_towerSize h (m + (k + 1))) l.site, l.dir⟩) =
        fun l ↦ straighteningStep L (towerSize L N (m + k)) U a
          ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩ :=
      funext fun l ↦ straighteningStep_torusReduce (towerSize_dvd_towerSize h (m + k)) U a l
    exact (congrArg₂ (straightenedIterate L P m k) h1 h2).trans
      (ih (complexBlockAverage L (towerSize L N (m + k)) U)
        (straighteningStep L (towerSize L N (m + k)) U a))


open Multiscale in
/-- **Two sites over the same base site in the blocks of one bond are equal**: for `N ∣ P`, sites
of level `K` of the tower over `(ℤ/P)^ι` whose sites of level `i` are `z` or `z + e_μ` and which
have the same reduction are equal, when the torus of level `i` over `(ℤ/N)^ι` has at least two
sites per direction. -/
theorem eq_of_torusReduce_eq_of_towerIndex_mem_pair {ι : Type*} [LinearOrder ι]
    {L N P K i : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P) (hi : i ≤ K)
    (hm : 2 ≤ towerSize L N i) {z : ι → ZMod (towerSize L P i)} {μ : ι}
    {x₁ x₂ : ι → ZMod (towerSize L P K)}
    (h₁ : towerIndex L P K i x₁ = z ∨ towerIndex L P K i x₁ = z + Pi.single μ 1)
    (h₂ : towerIndex L P K i x₂ = z ∨ towerIndex L P K i x₂ = z + Pi.single μ 1)
    (he : torusReduce ι (towerSize_dvd_towerSize h K) x₁ =
      torusReduce ι (towerSize_dvd_towerSize h K) x₂) : x₁ = x₂ := by
  have hne : torusReduce ι (towerSize_dvd_towerSize h i) z ≠
      torusReduce ι (towerSize_dvd_towerSize h i) (z + Pi.single μ 1) := by
    intro h0
    rw [map_add, torusReduce_single] at h0
    have h1 := congrFun h0 μ
    rw [Pi.add_apply, Pi.single_eq_same] at h1
    have h2 : (1 : ZMod (towerSize L N i)) = 0 := by linear_combination -h1
    have : Fact (1 < towerSize L N i) := ⟨hm⟩
    exact one_ne_zero h2
  have e : torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x₁) =
      torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x₂) := by
    rw [torusReduce_towerIndex h hi, torusReduce_towerIndex h hi, he]
  have hsame : towerIndex L P K i x₁ = towerIndex L P K i x₂ := by
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · rw [h₁, h₂]
    · rw [h₁, h₂] at e
      exact absurd e hne
    · rw [h₁, h₂] at e
      exact absurd e.symm hne
    · rw [h₁, h₂]
  have hb := (towerIndex_eq_iff hi).1 hsame
  have hLm : L ^ (K - i) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N
  exact eq_of_torusReduce_eq_of_blockCorner_eq (towerSize_dvd_towerSize h K) (NeZero.pos L) hLm
    hb he

/-- **The reduction is injective on the determining links** of a link of level `m` of the tower over
`(ℤ/P)^ι`, `N ∣ P`, when the torus of level `m` over `(ℤ/N)^ι` has at least two sites per
direction. -/
theorem injOn_torusReduce_determiningLinks {ι : Type*} [LinearOrder ι] {L N P : ℕ}
    [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P) {m k : ℕ} (hm : 2 ≤ towerSize L N m)
    (c : LatticeLink (ι → ZMod (towerSize L P m)) ι) :
    Set.InjOn (fun l : LatticeLink (ι → ZMod (towerSize L P (m + k))) ι ↦
      (⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)) (determiningLinks L P m k c) := by
  intro l₁ hl₁ l₂ hl₂ heq
  simp only [LatticeLink.mk.injEq] at heq
  exact LatticeLink.ext (eq_of_torusReduce_eq_of_towerIndex_mem_pair h (Nat.le_add_right m k) hm
    (mem_determiningLinks.1 hl₁).1 (mem_determiningLinks.1 hl₂).1 heq.1) heq.2

/-- **The derivative of an evaluated straightened iterate under a covering of the towers**
(`N ∣ P`): if the reduction is injective on the determining links of `c`, the derivative at `0` of
`a ↦ 𝒬_k(U; a)(π c)` in a direction `b` is the derivative at `0` of `a ↦ 𝒬_k(U ∘ π; a)(c)` in the
direction `b ∘ π`. No differentiability is assumed: the two maps are differentiable at `0`
together. -/
theorem fderiv_straightenedIterate_apply_torusReduce {ι n : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P] (h : N ∣ P)
    (m k : ℕ) (U : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod (towerSize L P m)) ι)
    (hinj : Set.InjOn (fun l : LatticeLink (ι → ZMod (towerSize L P (m + k))) ι ↦
      (⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩ :
        LatticeLink (ι → ZMod (towerSize L N (m + k))) ι)) (determiningLinks L P m k c))
    (b : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k U a
        ⟨torusReduce ι (towerSize_dvd_towerSize h m) c.site, c.dir⟩) 0 b =
      fderiv ℂ (fun a ↦ straightenedIterate L P m k
          (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c) 0
        (fun l ↦ b ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) := by
  classical
  obtain ⟨ρ, hρ⟩ : ∃ ρ : LatticeLink (ι → ZMod (towerSize L P (m + k))) ι →
      LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
      ρ = fun l ↦ ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩ := ⟨_, rfl⟩
  have hinj' : Set.InjOn ρ (determiningLinks L P m k c) := hρ ▸ hinj
  obtain ⟨Pb, hPb⟩ : ∃ Pb : Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ]
      Form ι n (ι → ZMod (towerSize L P (m + k))), ∀ a, Pb a = fun l ↦ a (ρ l) :=
    ⟨ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.proj (R := ℂ)
      (φ := fun _ : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι ↦ tracelessSubmodule n)
        (ρ l), fun _ ↦ rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Form ι n (ι → ZMod (towerSize L P (m + k))) →L[ℂ]
      Form ι n (ι → ZMod (towerSize L N (m + k))),
      ∀ a l, l ∈ determiningLinks L P m k c → S a (ρ l) = a l := by
    refine ⟨ContinuousLinearMap.pi fun e ↦
      if he : ∃ l ∈ determiningLinks L P m k c, ρ l = e then
        ContinuousLinearMap.proj (R := ℂ)
          (φ := fun _ : LatticeLink (ι → ZMod (towerSize L P (m + k))) ι ↦ tracelessSubmodule n)
          he.choose
      else 0, fun a l hl ↦ ?_⟩
    have he : ∃ l' ∈ determiningLinks L P m k c, ρ l' = ρ l := ⟨l, hl, rfl⟩
    have hc : he.choose = l := hinj' he.choose_spec.1 hl he.choose_spec.2
    rw [ContinuousLinearMap.pi_apply, dite_eq_left he, ContinuousLinearMap.proj_apply, hc]
  have hFG : ∀ a, straightenedIterate L N m k U a
      ⟨torusReduce ι (towerSize_dvd_towerSize h m) c.site, c.dir⟩ =
      straightenedIterate L P m k
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) (Pb a) c := by
    intro a
    rw [hPb, hρ]
    exact (congrFun (straightenedIterate_torusReduce h m k U a) c).symm
  have hGG : ∀ a, straightenedIterate L P m k
      (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c =
      straightenedIterate L P m k
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩)
        (Pb (S a)) c := by
    intro a
    refine straightenedIterate_congr m k _ fun l hl ↦ ?_
    rw [hPb]
    exact (hS a l hl).symm
  have eF : (fun a ↦ straightenedIterate L N m k U a
      ⟨torusReduce ι (towerSize_dvd_towerSize h m) c.site, c.dir⟩) =
      (fun a ↦ straightenedIterate L P m k
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c) ∘ Pb :=
    funext hFG
  have eG : (fun a ↦ straightenedIterate L P m k
      (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c) =
      ((fun a ↦ straightenedIterate L P m k
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c) ∘ Pb) ∘
          S :=
    funext hGG
  have hPbb : Pb b =
      fun l ↦ b ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩ := by
    rw [hPb, hρ]
  rw [← hPbb, eF]
  by_cases hd : DifferentiableAt ℂ (fun a ↦ straightenedIterate L P m k
      (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c) 0
  · have hd' : DifferentiableAt ℂ (fun a ↦ straightenedIterate L P m k
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c)
        (Pb 0) := by
      rw [map_zero]
      exact hd
    rw [fderiv_comp (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))) hd' Pb.differentiableAt,
      ContinuousLinearMap.fderiv, map_zero, ContinuousLinearMap.comp_apply]
  · have hd2 : ¬ DifferentiableAt ℂ ((fun a ↦ straightenedIterate L P m k
        (fun l ↦ U ⟨torusReduce ι (towerSize_dvd_towerSize h (m + k)) l.site, l.dir⟩) a c) ∘ Pb)
        0 := by
      intro hc
      apply hd
      rw [eG]
      refine DifferentiableAt.comp (0 : Form ι n (ι → ZMod (towerSize L P (m + k)))) ?_
        S.differentiableAt
      rw [map_zero]
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hd2, fderiv_zero_of_not_differentiableAt hd]
    rfl


/-- **The derivative of an evaluated straightened iterate under a covering, on the forms of
coordinates**: `fderiv_straightenedIterate_apply_torusReduce` for a field of level `K` read at the
height `m + k' = K` through `cast`, at the bond of `towerIndex` of a site `y` of the cover, in the
direction of the form `l ↦ ∑_i v(l, i) b i` of a vector `v` and its pull-back `v ∘ π`. -/
theorem fderiv_straightenedIterate_cast_torusReduce {ι n κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype n] [DecidableEq n] [Fintype κ] {L N P K m k' : ℕ} [NeZero L] [NeZero N] [NeZero P]
    (h : N ∣ P) (e : m + k' = K) (hm : 2 ≤ towerSize L N m)
    (hN : (LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ) =
      (LatticeLink (ι → ZMod (towerSize L N (m + k'))) ι → (Matrix n n ℂ)ˣ))
    (hP : (LatticeLink (ι → ZMod (towerSize L P K)) ι → (Matrix n n ℂ)ˣ) =
      (LatticeLink (ι → ZMod (towerSize L P (m + k'))) ι → (Matrix n n ℂ)ˣ))
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → (Matrix n n ℂ)ˣ)
    (b : Module.Basis κ ℂ (tracelessSubmodule n)) (y : ι → ZMod (towerSize L P K)) (μ : ι)
    (v : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) :
    fderiv ℂ (fun a ↦ straightenedIterate L N m k' (cast hN V) a
        ⟨towerIndex L N K m (torusReduce ι (towerSize_dvd_towerSize h K) y), μ⟩) 0
      (fun l ↦ ∑ i, v (((castLink (towerSize L N (m + k')) (towerSize L N K) l).site, l.dir), i) •
        b i) =
    fderiv ℂ (fun a ↦ straightenedIterate L P m k'
        (cast hP (fun l ↦ V ⟨torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) a
        ⟨towerIndex L P K m y, μ⟩) 0
      (fun l ↦ ∑ i, v ((torusReduce ι (towerSize_dvd_towerSize h K)
        (castLink (towerSize L P (m + k')) (towerSize L P K) l).site, l.dir), i) • b i) := by
  subst e
  simp only [cast_eq, castLink_self]
  rw [← torusReduce_towerIndex h (Nat.le_add_right m k')]
  exact fderiv_straightenedIterate_apply_torusReduce h m k' V ⟨towerIndex L P (m + k') m y, μ⟩
    (injOn_torusReduce_determiningLinks h hm _) _

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.complexContourMean_comp_map' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.complexContourMean_comp_map

/-- info:
'LatticeGauge.complexBlockLoop_comp_map' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.complexBlockLoop_comp_map

/-- info:
'LatticeGauge.complexBlockAverage_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.complexBlockAverage_torusReduce

/-- info:
'LatticeGauge.LargeField.straighteningAngle_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straighteningAngle_torusReduce

/-- info:
'LatticeGauge.LargeField.straighteningVertex_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straighteningVertex_torusReduce

/-- info:
'LatticeGauge.LargeField.straighteningStep_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straighteningStep_torusReduce

/-- info:
'LatticeGauge.LargeField.straightenedIterate_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.straightenedIterate_torusReduce

/-- info:
'LatticeGauge.LargeField.injOn_torusReduce_determiningLinks' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.injOn_torusReduce_determiningLinks

/-- info:
'LatticeGauge.LargeField.eq_of_torusReduce_eq_of_towerIndex_mem_pair' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.eq_of_torusReduce_eq_of_towerIndex_mem_pair

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_apply_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_apply_torusReduce

/-- info:
'LatticeGauge.LargeField.fderiv_straightenedIterate_cast_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.fderiv_straightenedIterate_cast_torusReduce
