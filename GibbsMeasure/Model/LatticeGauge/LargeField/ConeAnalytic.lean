/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerFluctuation
public import GibbsMeasure.Model.LatticeGauge.SpecialUnitary
public import GibbsMeasure.Model.LatticeGauge.BlockAverageSupport
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvature

/-!
# Analyticity of the averages on a cone of links

The special unitary double-contour average (0.4) of CMP 109 on a coarse link `c` reads the fine
field only on the links of its straight transport and of its loops (`blockAverageReadLinks`). For
an analytic family of fields it is analytic at a parameter where those links are analytic and its
loops are within the radius of analyticity of the argument; along the tower, the averages on a
family of sets of links closed under reading are analytic where the loops of their rows are near
`1`. No hypothesis is made off the cone.

* `analyticAt_coe_pathHolonomy_of_mem_pathLinks`: a transport reads only the links of its path;
* `analyticAt_coe_torusSpecialUnitaryBlockAverageMap_of_arg`: one step, on one coarse link;
* `analyticAt_coe_finestAverage_of_cone`: along the tower, on a cone closed under reading.
-/

@[expose] public section

open Complex Filter Topology

namespace LatticeGauge

open LargeField

section Path

variable {X ι A P : Type*} [CStarAlgebra A] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [AddGroup X] (e : ι → X)

/-- **The transport of an analytic family of fields along a path is analytic where the links of
the path are**: only the links traversed by the path are read. -/
theorem analyticAt_coe_pathHolonomy_of_mem_pathLinks {F : P → LatticeLink X ι → unitary A}
    {p₀ : P} (x : X) (w : List (ι × Bool))
    (hF : ∀ l ∈ pathLinks e x w, AnalyticAt ℝ (fun p ↦ (F p l : A)) p₀) :
    AnalyticAt ℝ (fun p ↦ ((pathHolonomy e (F p) x w : unitary A) : A)) p₀ := by
  induction w generalizing x with
  | nil => simpa using analyticAt_const
  | cons s w ih =>
    simp only [pathHolonomy_cons, Submonoid.coe_mul]
    refine AnalyticAt.mul ?_ (ih _ fun l hl ↦ hF l ?_)
    · have hs := hF (stepLink e x s) (by rw [pathLinks_cons]; exact List.mem_cons.2 (Or.inl rfl))
      obtain ⟨μ, _ | _⟩ := s
      · have h : (fun p ↦ ((stepTransport e (F p) x (μ, false) : unitary A) : A)) =
            fun p ↦ (starL' ℝ : A ≃L[ℝ] A) (F p ⟨x - e μ, μ⟩ : A) := by
          funext p
          simp [stepTransport, ← Unitary.star_eq_inv]
        rw [h]
        exact (starL' ℝ : A ≃L[ℝ] A).toContinuousLinearMap.analyticAt _ |>.comp
          (by simpa [stepLink] using hs)
      · simpa [stepTransport, stepLink] using hs
    · rw [pathLinks_cons]
      exact List.mem_cons_of_mem _ hl

end Path

section Step

variable {ι n P : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

open scoped Matrix.Norms.L2Operator

/-- **The special unitary average on `c` of an analytic family of fields is analytic** at a
parameter where the links it reads are analytic and its loops are within the radius `r` of
analyticity of the argument (`harg`, e.g. `Unitary.exists_analyticAt_coe_argSelfAdjoint`): the
generator is a weighted sum of arguments of loops, its traceless part is linear in it, and the
exponential and the straight transport are analytic. -/
theorem analyticAt_coe_torusSpecialUnitaryBlockAverageMap_of_arg {r : ℝ}
    (harg : ∀ {f : P → unitary (Matrix n n ℂ)} {p₀ : P},
      AnalyticAt ℝ (fun p ↦ (f p : Matrix n n ℂ)) p₀ → ‖(f p₀ : Matrix n n ℂ) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : Matrix n n ℂ)) p₀)
    {L M : ℕ} [NeZero L] [NeZero M]
    {F : P → LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ} {p₀ : P}
    (c : LatticeLink (ι → ZMod M) ι)
    (hF : ∀ l ∈ blockAverageReadLinks L M c,
      AnalyticAt ℝ (fun p ↦ (F p l : Matrix n n ℂ)) p₀)
    (hloops : ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField (F p₀)) (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r) :
    AnalyticAt ℝ (fun p ↦ (torusSpecialUnitaryBlockAverageMap L M (F p) c : Matrix n n ℂ)) p₀ := by
  have hFu : ∀ l ∈ blockAverageReadLinks L M c, AnalyticAt ℝ
      (fun p ↦ ((toUnitaryField (F p) l : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) p₀ := hF
  have hgen : AnalyticAt ℝ (fun p ↦ blockAverageGenerator (Pi.single · 1) L
      (toUnitaryField (F p)) (torusBlockCenter L M c.site) c.dir) p₀ := by
    simp only [blockAverageGenerator_eq_sum]
    refine Finset.analyticAt_fun_sum _ fun t ht ↦ AnalyticAt.fun_const_smul ?_
    exact harg (f := fun p ↦ pathHolonomy (Pi.single · 1) (toUnitaryField (F p))
        (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2))
      (analyticAt_coe_pathHolonomy_of_mem_pathLinks _ _ _ fun l hl ↦
        hFu l (Or.inr ⟨t, ht, hl⟩)) (hloops t ht)
  -- the generator as a self-adjoint-valued map, and its traceless part
  have hsa : AnalyticAt ℝ (fun p ↦ torusSpecialUnitaryBlockGenerator L M (F p) c) p₀ :=
    AnalyticAt.of_coe_selfAdjoint hgen
  have htr := (((Matrix.tracelessSelfAdjoint n).subtypeL.comp
    (Matrix.tracelessPart n)).analyticAt _).comp hsa
  have hexp := AnalyticAt.comp (g := NormedSpace.exp) (NormedSpace.exp_analytic (𝕂 := ℝ) _)
    (htr.const_smul (c := I))
  have hS := analyticAt_coe_pathHolonomy_of_mem_pathLinks (Pi.single · 1)
    (F := fun p ↦ toUnitaryField (F p)) (p₀ := p₀) (torusBlockCenter L M c.site)
    (List.replicate L (c.dir, true)) fun l hl ↦ hFu l (Or.inl hl)
  refine (hexp.mul hS).congr (Eventually.of_forall fun p ↦ ?_)
  simp only [pathHolonomy_toUnitaryField]
  rfl

end Step

section Tower

variable {ι n P : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {L N K : ℕ} [NeZero L] [NeZero N]

open scoped Matrix.Norms.L2Operator

/-- **The averages of an analytic family on a cone of links are analytic** (the default one-step
maps, the double-contour average (0.4) of CMP 109): for sets `S ℓ` of links of the levels
`ℓ ∈ [i, K]` closed under reading, if the finest fields are analytic on the links of `S K` and the
loops of the rows of `S ℓ`, `ℓ < K`, are within the radius `r` of `harg` at `p₀`, the averages on
level `i` are analytic on `S i`. Nothing is assumed off the cone. -/
theorem analyticAt_coe_finestAverage_of_cone {r : ℝ}
    (harg : ∀ {f : P → unitary (Matrix n n ℂ)} {p₀ : P},
      AnalyticAt ℝ (fun p ↦ (f p : Matrix n n ℂ)) p₀ → ‖(f p₀ : Matrix n n ℂ) - 1‖ < r →
        AnalyticAt ℝ (fun p ↦ (Unitary.argSelfAdjoint (f p) : Matrix n n ℂ)) p₀)
    {F : P → LevelField ι n L N K} {p₀ : P} {i : ℕ} (hiK : i ≤ K)
    (S : (ℓ : ℕ) → Set (LatticeLink (ι → ZMod (towerSize L N ℓ)) ι))
    (hS : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ,
      ∀ l ∈ blockAverageReadLinks L (towerSize L N ℓ) c, l ∈ S (ℓ + 1))
    (hF : ∀ l ∈ S K, AnalyticAt ℝ (fun p ↦ (F p l : Matrix n n ℂ)) p₀)
    (hloops : ∀ ℓ, i ≤ ℓ → ℓ < K → ∀ c ∈ S ℓ, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1)
        (toUnitaryField (L := L) (N := towerSize L N ℓ)
          fun l ↦ finestAverage L N (ℓ + 1) (F p₀) l)
        (torusBlockCenter L (towerSize L N ℓ) c.site) (blockLoopWord L c.dir t.2.1 t.2.2) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r) :
    ∀ c ∈ S i, AnalyticAt ℝ (fun p ↦ (finestAverage L N i (F p) c : Matrix n n ℂ)) p₀ := by
  suffices key : ∀ ℓ (hℓ : ℓ ≤ K), i ≤ ℓ → ∀ c ∈ S ℓ,
      AnalyticAt ℝ (fun p ↦ (finestAverage L N ℓ (F p) c : Matrix n n ℂ)) p₀ from
    key i hiK le_rfl
  intro ℓ hℓ
  induction hℓ using Nat.decreasingInduction with
  | self =>
    intro _ c hc
    simpa only [finestAverage_self_apply_of_map] using hF c hc
  | of_succ ℓ hℓK ih =>
    intro hiℓ c hc
    have e (p : P) : finestAverage L N ℓ (F p) c =
        torusSpecialUnitaryBlockAverageMap L (towerSize L N ℓ)
          (fun l ↦ finestAverage L N (ℓ + 1) (F p) l) c :=
      congrFun (finestAverage_succ (by omega) (F p)) c
    simp only [e]
    exact analyticAt_coe_torusSpecialUnitaryBlockAverageMap_of_arg harg c
      (fun l hl ↦ ih (by omega) l (hS ℓ hiℓ hℓK c hc l hl)) (hloops ℓ hiℓ hℓK c hc)

end Tower

end LatticeGauge


/-! ### Axiom guards -/

/-- info:
'LatticeGauge.analyticAt_coe_pathHolonomy_of_mem_pathLinks'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_pathHolonomy_of_mem_pathLinks

/-- info:
'LatticeGauge.analyticAt_coe_torusSpecialUnitaryBlockAverageMap_of_arg'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_torusSpecialUnitaryBlockAverageMap_of_arg

/-- info:
'LatticeGauge.analyticAt_coe_finestAverage_of_cone'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.analyticAt_coe_finestAverage_of_cone
