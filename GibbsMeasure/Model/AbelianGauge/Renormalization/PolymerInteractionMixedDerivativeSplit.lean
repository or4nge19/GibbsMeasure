/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.MapDerivSecond
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerInteractionDerivativeSplit

/-!
# The mixed mark derivative of the polymer interaction

QED3.tex 31a47c5, proof of prop:interacting-differentiated-norms (l.18709-18716): for marks
`c ≠ c'` the `t_{c'}`-derivative of `∂_c V₊` is the differentiated coarse quadratic term `Q₂` plus
`K₄`, the activity kernels with the two derivatives placed on two legs, on the same leg, on a kernel
and a leg, or both on the kernel:
`AbelianGauge.eq_of_hasDerivAt_repr_polymerInteraction_update_update`. The first-order split
`hasDerivAt_repr_polymerInteraction_update` is applied at every point of the `t_{c'}`-line and
differentiated once more through `ExteriorAlgebra.hasDerivAt_repr_mapDeriv_apply`; that second
derivative is `AbelianGauge.hasDerivAt_repr_polymerInteraction_markDeriv_update`, shared with
`AbelianGauge.hasDerivAt_polymerInteraction_markDerivs_of_split` (ReferenceTailDerivativeSplit),
with its witness `..._witness`.
-/

@[expose] public section

noncomputable section

open Function Filter Topology Finset Module ExteriorAlgebra

namespace AbelianGauge

variable {M I N J : Type*} [AddCommGroup M] [Module ℂ M] [Fintype I] [LinearOrder I]
  [AddCommGroup N] [Module ℂ N] [Fintype J] [LinearOrder J]

/-- **The `t_{c'}`-derivative of the first mark derivative `T₁ + T₂ + T₃`** (QED3.tex 31a47c5,
proof of prop:interacting-differentiated-norms, l.18709–18716), the computation shared by
`eq_of_hasDerivAt_repr_polymerInteraction_update_update` and
`hasDerivAt_polymerInteraction_markDerivs_of_split`. Along the `t_{c'}`-line through `t`, with
the first derivatives as data in `w = t_{c'}` (`A₁ w` of the kernel entries, `g w` of the leg
substitution `F`, `DE X w` of the activities), the coefficients of
`-∑ A₁ w ι ι + (∑_X map (F (t[c' ↦ w])) (DE X w) - ∑_X (DE X w)₀₀) +
∑_X mapDeriv (F (t[c' ↦ w])) (g w) (E X (t[c' ↦ w]))` have at `w = t_{c'}` the derivatives of the
coefficients of `Q₂ + K₄`, from the `t_{c'}`-derivatives `A₂` of `A₁` (`hA₂`), `g'` of `F`
(`hF'`), `G'` of `g` (`hG'`), `DE' X` of `E X` (`hDE'`) and `DDE X` of `DE X` (`hDDE`). -/
theorem hasDerivAt_repr_polymerInteraction_markDeriv_update {P C : Type*} [DecidableEq C]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (A₁ : ℂ → J → J → ℂ) (A₂ : J → J → ℂ)
    (F : (C → ℂ) → M →ₗ[ℂ] N) (g : ℂ → M →ₗ[ℂ] N) (g' G' : M →ₗ[ℂ] N) (𝒳 : Finset P)
    (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ℂ → ExteriorAlgebra ℂ M)
    (DE' DDE : P → ExteriorAlgebra ℂ M) (t : C → ℂ) (c' : C)
    (hA₂ : ∀ j j', HasDerivAt (fun w ↦ A₁ w j j') (A₂ j j') (t c'))
    (hF' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (F (update t c' w) (b i)) j)
      (b'.repr (g' (b i)) j) (t c'))
    (hG' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (g w (b i)) j) (b'.repr (G' (b i)) j) (t c'))
    (hDE' : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update t c' w)) S)
      (b.ExteriorAlgebra.repr (DE' X) S) (t c'))
    (hDDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (DE X w) S)
      (b.ExteriorAlgebra.repr (DDE X) S) (t c')) :
    ∀ S, HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr
      (-(∑ j, ∑ j', A₁ w j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
        (∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c' w)) (DE X w) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE X w))) +
        ∑ X ∈ 𝒳, mapDeriv (F (update t c' w)) (g w) (E X (update t c' w))) S)
      (b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', A₂ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
        ((∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c'))) -
            algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE X))) +
          ∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
            ∑ i, ι ℂ (g (t c') (b i)) *
              mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t))))) S)
      (t c') := by
  intro S
  have hquad : HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr
      (∑ j, ∑ j', A₁ w j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) S)
      (b'.ExteriorAlgebra.repr (∑ j, ∑ j', A₂ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) S)
      (t c') := by
    simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun j' _ ↦ (hA₂ j j').mul_const _
  have hmap : HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr
      (∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c' w)) (DE X w)) S)
      (b'.ExteriorAlgebra.repr (∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) +
        mapDeriv (F t) g' (DE X (t c')))) S) (t c') := by
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine HasDerivAt.fun_sum fun X hX ↦ ?_
    have h := hasDerivAt_repr_map_apply b b' (f := fun w ↦ F (update t c' w))
      (x := fun w ↦ DE X w) hF' (hDDE X hX) S
    simpa only [update_eq_self] using h
  have hone : ∀ r : ℂ, b'.ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ N) r) S =
      r * b'.ExteriorAlgebra.repr 1 S := fun r ↦ by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.smul_apply, smul_eq_mul]
  have hconst : HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr
      (algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE X w))) S)
      (b'.ExteriorAlgebra.repr (algebraMap ℂ (ExteriorAlgebra ℂ N)
        (∑ X ∈ 𝒳, algebraMapInv (DDE X))) S) (t c') := by
    simp only [hone]
    refine HasDerivAt.mul_const (HasDerivAt.fun_sum fun X hX ↦ ?_) _
    simpa only [repr_empty_eq_algebraMapInv] using hDDE X hX ∅
  have hleg : HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr
      (∑ X ∈ 𝒳, mapDeriv (F (update t c' w)) (g w) (E X (update t c' w))) S)
      (b'.ExteriorAlgebra.repr (∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) +
        mapDeriv (F t) (g (t c')) (DE' X) + ∑ i, ι ℂ (g (t c') (b i)) *
          mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) S)
      (t c') := by
    simp only [map_sum, Finsupp.finsetSum_apply]
    refine HasDerivAt.fun_sum fun X hX ↦ ?_
    have h := hasDerivAt_repr_mapDeriv_apply b b' (f := fun w ↦ F (update t c' w)) (g := g)
      (x := fun w ↦ E X (update t c' w)) hF' hG' (hDE' X hX) S
    simpa only [update_eq_self] using h
  convert (hquad.fun_neg.fun_add (hmap.fun_sub hconst)).fun_add hleg using 1 <;>
    simp only [map_add, map_sub, map_neg, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.neg_apply]
  ring

/-- **The split of the mixed mark derivative `∂_{c'} ∂_c V₊ = Q₂ + K₄`** (QED3.tex 31a47c5, proof
of prop:interacting-differentiated-norms, l.18709-18716: the two derivatives placed on two legs, on
the same leg, on a kernel and a leg, or both on the kernel), for marks `c ≠ c'`. WEAKER THAN THE
PRINT: the derivatives are coefficientwise (the monomial reading) and the first derivatives are data
along one line. DATA along the `t_{c'}`-line, at the point `t` with `t_{c'}` replaced by `w`,
eventually near `t_{c'}`, with the derivative point `t_c` (as in
`setWeightedCoeffNorm_markDeriv_markDeriv_le`): the `t_c`-derivatives `A₁ w` of the entries of `K`
(`hK`), `g w` of the leg substitution `F` (`hF`), `DE X w` of the activities (`hDE`) and `DV w` of
`V₊` (`hDV`); at `t_{c'}`, the `t_{c'}`-derivatives `A₂`, `G'`, `DDE X`, `DDV` of `A₁`, `g`,
`DE X`, `DV`, and `g'`, `DE' X` of `F` and `E X` along the line. CONCLUSION:
`DDV = -∑ A₂ ι ι + K₄` (the premise `hDDV` of `treeNorms_polymerInteraction_le_of_kernels`), with
`K₄` the kernel terms `∑_X (map (F t) (DDE X) + mapDeriv (F t) g' (DE X t_{c'})) - ∑_X (DDE X)₀₀`
(both derivatives on the kernel; the `t_c`-kernel and the `t_{c'}`-leg) plus, over the polymers,
`mapDeriv (F t) G' (E X t)` (the same leg twice), `mapDeriv (F t) (g t_{c'}) (DE' X)` (the
`t_{c'}`-kernel and the `t_c`-leg) and `∑ᵢ ι (g t_{c'} (b i)) * mapDeriv (F t) g' (∂ᵢ E X t)`
(two different legs, `∂ᵢ` the left contraction by `b.coord i`). The kernel terms are summed over
all polymers: their vanishing off the polymers meeting `P_c` and `P_{c'}` by locality
(l.18496-18497) belongs to the bound (l.18717-18756), not to the split. -/
theorem eq_of_hasDerivAt_repr_polymerInteraction_update_update {P C : Type*} [DecidableEq C]
    (b : Basis I ℂ M) (b' : Basis J ℂ N) (K : (C → ℂ) → J → J → ℂ) (A₁ : ℂ → J → J → ℂ)
    (A₂ : J → J → ℂ) (F : (C → ℂ) → M →ₗ[ℂ] N) (g : ℂ → M →ₗ[ℂ] N) (g' G' : M →ₗ[ℂ] N)
    (𝒳 : Finset P) (E : P → (C → ℂ) → ExteriorAlgebra ℂ M) (DE : P → ℂ → ExteriorAlgebra ℂ M)
    (DE' DDE : P → ExteriorAlgebra ℂ M) {t : C → ℂ} {c c' : C} (hcc : c ≠ c')
    (DV : ℂ → ExteriorAlgebra ℂ N) (DDV : ExteriorAlgebra ℂ N)
    (hK : ∀ᶠ w in 𝓝 (t c'), ∀ j j',
      HasDerivAt (fun z ↦ K (update (update t c' w) c z) j j') (A₁ w j j') (t c))
    (hF : ∀ᶠ w in 𝓝 (t c'), ∀ i j, HasDerivAt
      (fun z ↦ b'.repr (F (update (update t c' w) c z) (b i)) j) (b'.repr (g w (b i)) j) (t c))
    (hDE : ∀ᶠ w in 𝓝 (t c'), ∀ X ∈ 𝒳, ∀ S, HasDerivAt
      (fun z ↦ b.ExteriorAlgebra.repr (E X (update (update t c' w) c z)) S)
      (b.ExteriorAlgebra.repr (DE X w) S) (t c))
    (hDV : ∀ᶠ w in 𝓝 (t c'), ∀ S, HasDerivAt (fun z ↦ b'.ExteriorAlgebra.repr
        (-(∑ j, ∑ j', K (update (update t c' w) c z) j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
          ∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update (update t c' w) c z))
            (E X (update (update t c' w) c z)) -
          algebraMap ℂ (ExteriorAlgebra ℂ N)
            (∑ X ∈ 𝒳, algebraMapInv (E X (update (update t c' w) c z)))) S)
      (b'.ExteriorAlgebra.repr (DV w) S) (t c))
    (hA₂ : ∀ j j', HasDerivAt (fun w ↦ A₁ w j j') (A₂ j j') (t c'))
    (hF' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (F (update t c' w) (b i)) j)
      (b'.repr (g' (b i)) j) (t c'))
    (hG' : ∀ i j, HasDerivAt (fun w ↦ b'.repr (g w (b i)) j) (b'.repr (G' (b i)) j) (t c'))
    (hDE' : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (E X (update t c' w)) S)
      (b.ExteriorAlgebra.repr (DE' X) S) (t c'))
    (hDDE : ∀ X ∈ 𝒳, ∀ S, HasDerivAt (fun w ↦ b.ExteriorAlgebra.repr (DE X w) S)
      (b.ExteriorAlgebra.repr (DDE X) S) (t c'))
    (hDDV : ∀ S, HasDerivAt (fun w ↦ b'.ExteriorAlgebra.repr (DV w) S)
      (b'.ExteriorAlgebra.repr DDV S) (t c')) :
    DDV = -(∑ j, ∑ j', A₂ j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
      ((∑ X ∈ 𝒳, (ExteriorAlgebra.map (F t) (DDE X) + mapDeriv (F t) g' (DE X (t c'))) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DDE X))) +
        ∑ X ∈ 𝒳, (mapDeriv (F t) G' (E X t) + mapDeriv (F t) (g (t c')) (DE' X) +
          ∑ i, ι ℂ (g (t c') (b i)) *
            mapDeriv (F t) g' (CliffordAlgebra.contractLeft (b.coord i) (E X t)))) := by
  have hpt : ∀ w, update t c' w c = t c := fun w ↦ update_of_ne hcc w t
  have hDVeq : ∀ᶠ w in 𝓝 (t c'), DV w =
      -(∑ j, ∑ j', A₁ w j j' • (ι ℂ (b' j) * ι ℂ (b' j'))) +
        (∑ X ∈ 𝒳, ExteriorAlgebra.map (F (update t c' w)) (DE X w) -
          algebraMap ℂ (ExteriorAlgebra ℂ N) (∑ X ∈ 𝒳, algebraMapInv (DE X w))) +
        ∑ X ∈ 𝒳, mapDeriv (F (update t c' w)) (g w) (E X (update t c' w)) := by
    filter_upwards [hK, hF, hDE, hDV] with w hKw hFw hDEw hDVw
    have h := hasDerivAt_repr_polymerInteraction_update b b' K (A₁ w) F (g w) 𝒳 E
      (fun X ↦ DE X w) (t := update t c' w) c (by rw [hpt]; exact hKw)
      (by rw [hpt]; exact hFw) (by rw [hpt]; exact hDEw)
    rw [hpt] at h
    exact b'.ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ (hDVw S).unique (h S))
  have hT := hasDerivAt_repr_polymerInteraction_markDeriv_update b b' A₁ A₂ F g g' G' 𝒳 E DE
    DE' DDE t c' hA₂ hF' hG' hDE' hDDE
  exact b'.ExteriorAlgebra.repr.injective (Finsupp.ext fun S ↦ (hDDV S).unique
    ((hT S).congr_of_eventuallyEq (hDVeq.mono fun w hw ↦
      congrArg (fun y ↦ b'.ExteriorAlgebra.repr y S) hw)))

/-- **Witness at non-constant data** for `hasDerivAt_repr_polymerInteraction_markDeriv_update`:
with two marks, two generators and no polymers (the activity premises `hDE'`, `hDDE` are empty),
the kernel derivative `A₁ w = w` in every entry (`A₂ = 1`) and the leg substitution `0` with
derivatives `0`, the premises `hA₂`, `hF'` and `hG'` hold at every point `t` and mark `c'`. -/
theorem hasDerivAt_repr_polymerInteraction_markDeriv_update_witness (t : Fin 2 → ℂ)
    (c' : Fin 2) :
    (∀ _j _j' : Fin 2, HasDerivAt (fun w : ℂ ↦ w) 1 (t c')) ∧
    ∀ i j : Fin 2, HasDerivAt (fun _ : ℂ ↦ (Pi.basisFun ℂ (Fin 2)).repr
        ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Pi.basisFun ℂ (Fin 2) i)) j)
      ((Pi.basisFun ℂ (Fin 2)).repr
        ((0 : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) (Pi.basisFun ℂ (Fin 2) i)) j) (t c') := by
  refine ⟨fun _ _ ↦ hasDerivAt_id' _, fun _ _ ↦ ?_⟩
  simp only [LinearMap.zero_apply, map_zero, Finsupp.zero_apply]
  exact hasDerivAt_const _ _

end AbelianGauge

/-- info:
'AbelianGauge.hasDerivAt_repr_polymerInteraction_markDeriv_update'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.hasDerivAt_repr_polymerInteraction_markDeriv_update

/-- info:
'AbelianGauge.hasDerivAt_repr_polymerInteraction_markDeriv_update_witness'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.hasDerivAt_repr_polymerInteraction_markDeriv_update_witness
