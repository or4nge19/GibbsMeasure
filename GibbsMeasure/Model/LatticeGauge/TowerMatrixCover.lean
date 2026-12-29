/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.TowerTorusCover
public import GibbsMeasure.Model.LatticeGauge.TowerMatrixLocality
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.WeightedImageInvariant

/-!
# The matrices of the Gaussian tower under finite torus covers

For `N ∣ P` the reductions `π_i : (ℤ/L^i P)^ι → (ℤ/L^i N)^ι` of the sites of the levels
(`Abelian.torusReduce`, `towerSize_dvd_towerSize`) form a cover of the towers of tori over
`(ℤ/P)^ι` and over `(ℤ/N)^ι`; a coordinate `(l, a)` of the fields of a level is reduced to
`(π l, a)`. At the background `U ∘ π_K` pulled back from a background `U` of the finest torus over
`(ℤ/N)^ι`, the matrices of the Gaussian tower intertwine the pullbacks `Π` of the coordinates:
`M(U ∘ π) Π = Π M(U)`, i.e. the sum of the entries of a row over the column coordinates above a
coordinate `y` is the entry at the reduced row and `y`.

* `sum_filter_levelBasis_torusReduce`: the sum of the basis fields of the coordinates above `y` is
  the pullback of the basis field of `y`;
* `exists_stepAverageDeriv_levelCast_comp_torusReduce`: at a background whose loops of every level
  are within a radius `r` of `1`, the linearised one-step average of the level field of the
  pulled-back background, applied to the transport along `m = n + 1` of a pulled-back field, is
  read at the reduced coarse link (`exists_stepAverageDeriv_comp_torusReduce_of_loops`,
  `levelFieldN_comp_torusReduce`);
* `exists_sum_filter_gaussianStepMatrix_torusReduce`: **the step matrices**
  `q_j(U ∘ π) Π = Π q_j(U)`;
* `exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce`: **the composed constraint**
  `Q_k(U ∘ π) Π = Π Q_k(U)` for every `k`, by induction (`Matrix.towerConstraint_succ'`);
* `eq_of_torusReduce_eq_of_towerIndex_mem`: two finest sites of one fibre whose sites of a level `i`
  with `2 ≤ L^i N` lie in one pair `{s, s + e_μ}` coincide;
* `exists_towerConstraint_gaussianStepMatrix_torusReduce`: **the entries of the composed
  constraint**: for `2 ≤ L^{K-k} N`, the entry of `Q_k(U ∘ π)` between a coordinate `c` of the
  level `K - k` and a finest coordinate `y` whose site has its site of the level `K - k` in the
  pair of the link of `c` is the entry of `Q_k(U)` at the reduced coordinates;
* `torusReduce_add_levelShift`, `existsUnique_add_levelShift`: **the deck translations**: the
  translations `L^i s` (`levelShift`) of the level `i` by the translations `s` of `(ℤ/P)^ι` with
  trivial image in `(ℤ/N)^ι` keep the fibres of `π_i` and act on each fibre freely and
  transitively (the hypotheses of `Matrix.IsWeightedImage.of_sum_filter_sum_filter`).

The loops premise is regime-dependent: it holds at the constant curvature backgrounds of small
curvature (`exists_towerLoopsNear_curvatureBackground`), together with the cover at the nonflat
link quantized backgrounds (`exists_diagonal_nonflat_stepAverageDeriv_torusReduce`).

**The block `H + Sᵀ S` of the saddle matrix under the cover** (Hessian matrix with zero multipliers
over all plaquettes, composed axial slice):

* `torusReduce_levelEmbedN`, `levelAxialLink_torusReduce`, `torusReduce_mem_towerRoots_iff`: the
  reduction commutes with the embedded sites and the axial trees of the levels, and the roots of
  depth `d` are exactly the preimages of the roots (`eq_of_torusReduce_eq_of_towerIndex_eq`);
* `card_filter_torusReduce_eq`, `sum_towerDepthSites_torusReduce`: the fibres of `π_i` have the
  order of the deck group, and the sums over the sites of a depth reduce with `#ker π_K`;
* `sum_filter_levelAxialSlice_torusReduce`,
  `sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce`: **the axial slices**:
  the rows reduce to rows, so the sums of the Gram form `σᵀ σ` over pairs of fibres are
  `#ker π_K` times the Gram form;
* `plaquetteAction_comp_torusReduce`, `fderiv_fderiv_plaquetteAction_twistField_torusReduce`,
  `sum_filter_sum_filter_towerHessianMatrix_torusReduce`:
  **the Hessian matrix**: the action of a pulled-back field is `#ker` times the action, so the
  sums of the Hessian matrix over pairs of fibres are `#ker π_K` times the Hessian matrix (the
  second derivative of `f ∘ T`, `fderiv_fderiv_comp_continuousLinearMap_apply`);
* `exists_sum_filter_sum_filter_towerHessianMatrix_add_slice_torusReduce`: the sums of the
  block over pairs of fibres (`Matrix.sum_filter_sum_filter_transpose_mul_mul` for the terms
  `Q_{j+1}ᵀ σᵀ σ Q_{j+1}`);
* `towerHessianMatrix_add_towerSlice_torusReduce_add_levelShift`: the block at a pulled-back
  background is invariant under the deck translations;
* `exists_isWeightedImage_towerHessianMatrix_add_towerSlice_torusReduce`: **the block at the
  pulled-back background is the image with weight `1` of the block at `U`**:
  `∑_{π t = j} G'(s, t) = G(π s, j)` (`Matrix.IsWeightedImage.of_sum_filter_sum_filter`).

**The entries of the block in the chart**, for a cyclic `τ`:

* `towerIndex_sub_mem_of_towerHessianMatrix_add_towerSlice_ne_zero`: at every background the
  block `H + Sᵀ S` is local in the sites of the level `K - k`: a nonzero entry joins coordinates
  whose sites of the level `K - k` differ by `0`, `1` or `-1` in every coordinate;
* `eq_of_torusReduce_eq_of_towerIndex_sub_mem`: for `3 ≤ L^i N`, two sites of one fibre that are
  both that near one site of the level `i` coincide;
* `exists_towerHessianMatrix_add_towerSlice_torusReduce_apply`: **for `3 ≤ L^{K-k} N`, the entry of
  the block at the pulled-back background between two such near coordinates is the entry of the
  block at `U` at the reduced coordinates**.

**The saddle matrix in the chart of the blocks**:

* `exists_towerConstraint_gaussianStepMatrix_torusReduce_of_sub_mem`: for `3 ≤ L^{K-k} N`, the entry
  of `Q_k` at the pulled-back background between a coarse coordinate and a finest coordinate whose
  site of the level `K - k` is near the site of the coarse one is the entry of `Q_k(U)` at the
  reduced coordinates;
* `torusReduce_piBlockEquiv_symm`: the reduction maps the site `e (L^k z + r)` of the chart over
  `(ℤ/P)^ι` to the site `e (L^k π z + r)` of the chart over `(ℤ/N)^ι`;
* `exists_fromBlocks_torusReduce_piBlockEquiv_symm`: **for `3 ≤ L^{K-k} N` and `|v_a| ≤ 1`, the
  entries of the saddle matrix `[[H + Sᵀ S, Qᵀ], [-Q, 0]]` at the pulled-back background between
  the indices of the chart at the sites `v` and `0` of the level `K - k` are its entries at `U`
  at the same indices over `(ℤ/N)^ι`**: they do not depend on the side.

**(f2): the centred sector column does not depend on the side**:

* `fromBlocks_entries_mul_map_mul_conjTranspose_apply`: the matrix `E` of the entries is diagonal
  in the links, so an entry of `E Σ Eᴴ` is `∑_{c, c'} (b c)_p Σ((l, c), (l', c')) conj (b c')_{p'}`;
* `toTorus_torusLift_of_dvd`, `toTorus_smul_torusLift_intCast_torusReduce`: the classes modulo
  `L^K N` of the arguments of the phases of the chart agree at the two sides;
* `exists_mapDomain_valMinAbs_blockChart_torusReduce`: **for `N ∣ P`, loops near `1`, a cyclic `τ`,
  `3 ≤ L^{K-k} N` and the phase form of the charge quantized on the finest torus over `(ℤ/N)^ι`, the
  centred column of the charge sector block at the pulled-back background over `(ℤ/P)^ι` is the
  centred column at `U`** (off the unit box both vanish,
  `abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`; on it the saddle entries and the phases
  agree).
* `exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform`: the same with one radius for all the
  phase data `d, θ, s, p₀`. The joint example at nonflat data (the flux depends on the side),
  composing it with `exists_diagonal_nonflat_mapDomain_valMinAbs_torusReduce`, is
  `exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq` (`CurvatureTowerMagneticWitness`).

The loops premise of the statements on the block is the one of the composed constraint. The flat
symbol of the centred column at the flux `0`, for `τ = re tr`, is
`exists_reindex_symbT_mapDomain_valMinAbs_blockChart_one_eq_fromBlocks` (`FlatSectorColumn`); the
jet in the flux `s` of the centred frame's column, equal to this column at every quantized flux
near `0`, is `exists_hasTwistedJet_mapDomain_valMinAbs_blockChart_centred_saddle`
(`SectorColumnFrame`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A κ : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] [Fintype κ]
  [DecidableEq κ] {L : ℕ} [NeZero L]

/-- **The fibre sum of the elementary fields of a level is the pullback**: for `N ∣ P`, the sum
of the basis fields `levelBasis b i l` of the level `i` of the tower over `(ℤ/P)^ι` over the
coordinates `l` above a coordinate `y` of the tower over `(ℤ/N)^ι` is the pullback of the basis
field of `y` along the reduction of the sites. -/
theorem sum_filter_levelBasis_torusReduce (b : Module.Basis κ ℝ (selfAdjoint A)) {N P : ℕ}
    [NeZero N] [NeZero P] (h : N ∣ P) (i : ℕ) (y : levelCoordIndex ι κ L N i) :
    ∑ l with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) l.1.site, l.1.dir⟩, l.2) :
        levelCoordIndex ι κ L N i) = y, levelBasis b i l =
      fun l : LatticeLink (ι → ZMod (towerSize L P i)) ι ↦
        levelBasis b i y ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) l.site, l.dir⟩ := by
  have e : ∀ {M : ℕ} [NeZero M] (c : levelCoordIndex ι κ L M i),
      levelBasis b i c = Pi.single c.1 (b c.2) := fun c ↦ by simp [levelBasis]
  funext x
  rw [Finset.sum_apply, e]
  by_cases hl : (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) x.site, x.dir⟩ :
      LatticeLink (ι → ZMod (towerSize L N i)) ι) = y.1
  · have hmem : (x, y.2) ∈ Finset.univ.filter (fun l : levelCoordIndex ι κ L P i ↦
        ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h i) l.1.site, l.1.dir⟩, l.2) :
          levelCoordIndex ι κ L N i) = y) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Prod.ext_iff.2 ⟨hl, rfl⟩
    rw [Finset.sum_eq_single_of_mem (x, y.2) hmem]
    · rw [e]
      dsimp only
      rw [← hl, Pi.single_eq_same, Pi.single_eq_same]
    · intro l' hl' hne
      rw [e]
      refine Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) (fun hxl ↦ hne ?_) _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
      exact Prod.ext_iff.2 ⟨hxl.symm, (Prod.ext_iff.1 hl').2⟩
  · rw [Finset.sum_eq_zero, Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) hl]
    intro l' hl'
    rw [e]
    refine Pi.single_eq_of_ne (M := fun _ ↦ selfAdjoint A) (fun hxl ↦ hl ?_) _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl'
    rw [hxl]
    exact (Prod.ext_iff.1 hl').1

/-- **The linearised one-step average of the tower under the reduction of the tori**: there is
`r > 0` such that for `N ∣ P` and a background `U` of the finest torus over `(ℤ/N)^ι` whose loops
of every level are within `r` of `1`, at the levels `m = n + 1 ≤ K` the linearised average at the
level field of the pulled-back background, applied to the transport along `m = n + 1` of a
pulled-back field and read at a coarse link `c`, is the linearised average of the field read at
the reduced link (`exists_stepAverageDeriv_comp_torusReduce_of_loops`,
`levelFieldN_comp_torusReduce`). -/
theorem exists_stepAverageDeriv_levelCast_comp_torusReduce : ∃ r > 0,
    ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {m n : ℕ} (hm : m = n + 1), n < K →
      ∀ (Z : LatticeLink (ι → ZMod (towerSize L N m)) ι → selfAdjoint A)
        (c : LatticeLink (ι → ZMod (towerSize L P n)) ι),
        stepAverageDeriv L (towerSize L P n)
            (levelFieldN A L P K (fun l ↦
              U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) (n + 1))
            (levelCast ι A L P hm (fun l ↦
              Z ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h m) l.site, l.dir⟩)) c =
          stepAverageDeriv L (towerSize L N n) (levelFieldN A L N K U (n + 1))
            (levelCast ι A L N hm Z)
            ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h n) c.site, c.dir⟩ := by
  obtain ⟨r, hr, H⟩ := exists_stepAverageDeriv_comp_torusReduce_of_loops (ι := ι) (A := A)
    (L := L)
  refine ⟨r, hr, fun {N P K} _ _ h U hU m n hm hn Z c ↦ ?_⟩
  subst hm
  rw [levelFieldN_comp_torusReduce (A := A) h U (n + 1)]
  exact H (towerSize_dvd_towerSize h n) (levelFieldN A L N K U (n + 1)) c
    (fun t ht ↦ hU n hn ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h n) c.site, c.dir⟩ t ht) Z

/-- **The step matrices of the Gaussian tower under the reduction of the tori**: there is `r > 0`
such that for `N ∣ P` and a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of every
level are within `r` of `1`, the sum of the entries of the step matrix `q_j` at the pulled-back
background over the column coordinates above a coordinate `y` is the entry of `q_j(U)` at the
reduced row and `y`: `q_j(U ∘ π) Π = Π q_j(U)` for the pullbacks `Π` of the coordinates
(`exists_stepAverageDeriv_levelCast_comp_torusReduce`, `sum_filter_levelBasis_torusReduce`). -/
theorem exists_sum_filter_gaussianStepMatrix_torusReduce (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (j : ℕ) (c : levelCoordIndex ι κ L P (K - (j + 1))) (y : levelCoordIndex ι κ L N (K - j)),
        ∑ l with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - j)) l.1.site, l.1.dir⟩,
            l.2) : levelCoordIndex ι κ L N (K - j)) = y,
          gaussianStepMatrix b (fun l ↦
            U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) j c l =
        gaussianStepMatrix b U j
          (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - (j + 1))) c.1.site, c.1.dir⟩,
            c.2) y := by
  obtain ⟨r, hr, H⟩ := exists_stepAverageDeriv_levelCast_comp_torusReduce (ι := ι) (A := A)
    (L := L)
  refine ⟨r, hr, fun {N P K} _ _ h U hU j c y ↦ ?_⟩
  by_cases hj : j < K
  · have hjj : K - j = K - (j + 1) + 1 := by omega
    have key := H h U hU hjj (by omega) (levelBasis b (K - j) y) c.1
    have hT : ∀ (f : (LatticeLink (ι → ZMod (towerSize L P (K - j))) ι → selfAdjoint A) →ₗ[ℝ]
        (LatticeLink (ι → ZMod (towerSize L P (K - (j + 1)))) ι → selfAdjoint A))
        (s : Finset (levelCoordIndex ι κ L P (K - j))),
        ∑ l ∈ s, LinearMap.toMatrix (levelBasis b (K - j)) (levelBasis b (K - (j + 1))) f c l =
          (levelBasis b (K - (j + 1))).repr (f (∑ l ∈ s, levelBasis b (K - j) l)) c := by
      intro f s
      simp only [LinearMap.toMatrix_apply, map_sum, Finsupp.finsetSum_apply]
    unfold gaussianStepMatrix
    rw [dite_eq_left_of_eq_true (eq_true hj), dite_eq_left_of_eq_true (eq_true hj), hT,
      LinearMap.toMatrix_apply, sum_filter_levelBasis_torusReduce b h (K - j) y,
      levelBasis_repr_apply, levelBasis_repr_apply]
    exact congrArg (fun z ↦ b.repr z c.2) key
  · simp only [gaussianStepMatrix, dite_eq_right_of_eq_false (eq_false hj), Matrix.zero_apply,
      Finset.sum_const_zero]

/-- **The composed constraint of the Gaussian tower under the reduction of the tori**: there is
`r > 0` such that for `N ∣ P` and a background `U` of the finest torus over `(ℤ/N)^ι` whose loops
of every level are within `r` of `1`, for every `k` the sum of the entries of
`Q_k = q_{k-1} ⋯ q_0` at the pulled-back background over the finest coordinates above a
coordinate `y` is the entry of `Q_k(U)` at the reduced row and `y`: `Q_k(U ∘ π) Π = Π Q_k(U)`, by
induction on `k` (`Matrix.towerConstraint_succ'`,
`exists_sum_filter_gaussianStepMatrix_torusReduce`, the sum over the fibres of the reduction of
the coordinates). -/
theorem exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (k : ℕ) (c : levelCoordIndex ι κ L P (K - k)) (y : levelCoordIndex ι κ L N (K - 0)),
        ∑ l with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) l.1.site, l.1.dir⟩,
            l.2) : levelCoordIndex ι κ L N (K - 0)) = y,
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
            (gaussianStepMatrix b (fun l ↦
              U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) k c l =
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
          (gaussianStepMatrix b U) k
          (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k)) c.1.site, c.1.dir⟩, c.2)
          y := by
  obtain ⟨r, hr, H⟩ := exists_sum_filter_gaussianStepMatrix_torusReduce (ι := ι) (L := L) b
  refine ⟨r, hr, fun {N P K} _ _ h U hU k ↦ ?_⟩
  induction k with
  | zero =>
    intro c y
    rw [Matrix.towerConstraint_zero, Matrix.towerConstraint_zero]
    simp only [Matrix.one_apply]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  | succ k ih =>
    intro c y
    rw [Matrix.towerConstraint_succ', Matrix.towerConstraint_succ']
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ih]
    rw [← Finset.sum_fiberwise Finset.univ (fun c' : levelCoordIndex ι κ L P (K - k) ↦
      ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k)) c'.1.site, c'.1.dir⟩, c'.2) :
        levelCoordIndex ι κ L N (K - k)))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← H h U hU k c d, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c' hc' ↦ ?_
    rw [(Finset.mem_filter.1 hc').2]

/-- **Two sites of one fibre of the reduction whose sites of a level lie in one pair coincide**:
for `N ∣ P`, `i ≤ K` with `2 ≤ L^i N`, if two sites of the finest torus `(ℤ/L^K P)^ι` have the same
image in `(ℤ/L^K N)^ι` and their sites of the level `i` (`towerIndex`) lie in one pair
`{s, s + e_μ}`, they are equal: the sites of the level `i` have the same image
(`torusReduce_towerIndex`) and `e_μ` does not vanish on `(ℤ/L^i N)^ι`, so they are equal, and the
offsets in the blocks of side `L^{K-i}` are kept by the reduction
(`Multiscale.eq_of_torusReduce_eq_of_blockCorner_eq`). -/
theorem eq_of_torusReduce_eq_of_towerIndex_mem {N P K i : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
    (hi : i ≤ K) (hN : 2 ≤ towerSize L N i) (s : ι → ZMod (towerSize L P i)) (μ : ι)
    {x x' : ι → ZMod (towerSize L P K)}
    (hx : towerIndex L P K i x ∈ ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L P i))))
    (hx' : towerIndex L P K i x' ∈ ({s, s + Pi.single μ 1} : Finset (ι → ZMod (towerSize L P i))))
    (hπ : Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x') : x = x' := by
  have hb : Abelian.torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x) =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x') := by
    rw [torusReduce_towerIndex h hi, torusReduce_towerIndex h hi, hπ]
  have he : Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h i) (Pi.single μ 1) ≠ 0 := by
    rw [Abelian.torusReduce_single]
    intro h0
    have h1 := congrFun h0 μ
    rw [Pi.single_eq_same, Pi.zero_apply, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd one_pos h1) (by omega)
  have hbb : towerIndex L P K i x = towerIndex L P K i x' := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
    rcases hx with hx | hx <;> rcases hx' with hx' | hx'
    · rw [hx, hx']
    · rw [hx, hx', map_add] at hb
      exact absurd (add_eq_left.1 hb.symm) he
    · rw [hx, hx', map_add] at hb
      exact absurd (add_eq_left.1 hb) he
    · rw [hx, hx']
  have hc : Multiscale.blockCorner L (K - i) x = Multiscale.blockCorner L (K - i) x' := by
    refine (Multiscale.blockCorner_eq_iff (NeZero.pos L)).2 fun ν ↦ ?_
    rw [← val_towerIndex hi x ν, ← val_towerIndex hi x' ν, hbb]
  have hLm : L ^ (K - i) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N
  exact Multiscale.eq_of_torusReduce_eq_of_blockCorner_eq (towerSize_dvd_towerSize h K)
    (NeZero.pos L) hLm hc hπ

/-- **The entries of the composed constraint under the reduction of the tori**: there is `r > 0`
such that for `N ∣ P`, a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of every
level are within `r` of `1`, `k ≤ K` with `2 ≤ L^{K-k} N`, a coordinate `c` of the level `K - k`
and a finest coordinate `y` whose site has its site of the level `K - k` in the pair
`{c, c + e_μ}` of the link of `c`, the entry of `Q_k` at the pulled-back background is the entry of
`Q_k(U)` at the reduced coordinates. The sum over the fibre of the reduced `y`
(`exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce`) has only the term `y`: the
other terms vanish by locality (`towerConstraint_gaussianStepMatrix_apply_eq_zero`) or coincide
with `y` (`eq_of_torusReduce_eq_of_towerIndex_mem`). -/
theorem exists_towerConstraint_gaussianStepMatrix_torusReduce
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k : ℕ}, k ≤ K → 2 ≤ towerSize L N (K - k) →
      ∀ (c : levelCoordIndex ι κ L P (K - k)) (y : levelCoordIndex ι κ L P (K - 0)),
        towerIndex L P (K - 0) (K - k) y.1.site ∈
          ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
            Finset (ι → ZMod (towerSize L P (K - k)))) →
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
            (gaussianStepMatrix b (fun l ↦
              U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) k c y =
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) k
            (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k)) c.1.site, c.1.dir⟩, c.2)
            (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) y.1.site, y.1.dir⟩,
              y.2) := by
  obtain ⟨r, hr, H⟩ := exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce
    (ι := ι) (L := L) b
  refine ⟨r, hr, fun {N P K} _ _ h U hU k hk hN c y hy ↦ ?_⟩
  rw [← H h U hU k c]
  have hmem : y ∈ Finset.univ.filter (fun l : levelCoordIndex ι κ L P (K - 0) ↦
      ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) l.1.site, l.1.dir⟩, l.2) :
        levelCoordIndex ι κ L N (K - 0)) =
      (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) y.1.site, y.1.dir⟩, y.2)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_eq_single_of_mem y hmem]
  intro l hl hne
  by_contra h0
  have hl1 : towerIndex L P (K - 0) (K - k) l.1.site ∈
      ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
        Finset (ι → ZMod (towerSize L P (K - k)))) := by
    by_contra hn
    exact h0 (towerConstraint_gaussianStepMatrix_apply_eq_zero b _ hk c l (Or.inl hn))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  obtain ⟨hl₁, hl₂⟩ := Prod.ext_iff.1 hl
  have hs := eq_of_torusReduce_eq_of_towerIndex_mem h (by omega : K - k ≤ K - 0) hN c.1.site
    c.1.dir hl1 hy (congrArg LatticeLink.site hl₁)
  have hl₁' : (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) l.1.site, l.1.dir⟩ :
      LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι) =
      ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) y.1.site, y.1.dir⟩ := hl₁
  exact hne (Prod.ext (LatticeLink.ext hs (LatticeLink.mk.inj hl₁').2) hl₂)

omit [Fintype ι] [LinearOrder ι] in
/-- **The deck translations of the levels**: for `N ∣ P` and a translation `s` of the coarsest
torus `(ℤ/P)^ι` with trivial image in `(ℤ/N)^ι`, the translation `L^i s` of the level `i`
(`levelShift`) does not move the image of a site under the reduction `π_i` of the level: `N`
divides the coordinates of `s`, so `L^i N` divides those of `L^i s`. -/
theorem torusReduce_add_levelShift {N P : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) (i : ℕ)
    {s : ι → ZMod (towerSize L P 0)}
    (hs : Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h 0) s = 0)
    (x : ι → ZMod (towerSize L P i)) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize h i) (x + levelShift L P 0 i s) =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h i) x := by
  rw [map_add, add_eq_left]
  funext μ
  have h0 := congrArg ZMod.val (congrFun hs μ)
  rw [Abelian.val_torusReduce, Pi.zero_apply, ZMod.val_zero] at h0
  have hN : N ∣ (s μ).val := Nat.dvd_of_mod_eq_zero h0
  rw [Abelian.torusReduce_apply, Pi.zero_apply]
  simp only [levelShift, map_natCast]
  rw [ZMod.natCast_eq_zero_iff, towerSize_eq, Nat.sub_zero]
  exact mul_dvd_mul_left _ hN

omit [Fintype ι] [LinearOrder ι] in
/-- **The deck translations act freely and transitively on the fibres of the levels**: for
`N ∣ P`, two sites `x`, `x'` of the level `i` over `(ℤ/P)^ι` with the same image under `π_i` differ
by the translation `L^i s` (`levelShift`) of exactly one translation `s` of `(ℤ/P)^ι` with trivial
image in `(ℤ/N)^ι`: the coordinates of `x' - x` are divisible by `L^i N`, `s = (x' - x) / L^i`. -/
theorem existsUnique_add_levelShift {N P : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) (i : ℕ)
    {x x' : ι → ZMod (towerSize L P i)}
    (hx : Abelian.torusReduce ι (towerSize_dvd_towerSize h i) x' =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h i) x) :
    ∃! s : {s : ι → ZMod (towerSize L P 0) //
        Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h 0) s = 0},
      x + levelShift L P 0 i s.1 = x' := by
  have key : ∀ μ, towerSize L N i ∣ ((x' - x) μ).val := fun μ ↦ by
    have e : Abelian.torusReduce ι (towerSize_dvd_towerSize h i) (x' - x) = 0 := by
      rw [map_sub, hx, sub_self]
    have h0 := congrArg ZMod.val (congrFun e μ)
    rw [Abelian.val_torusReduce, Pi.zero_apply, ZMod.val_zero] at h0
    exact Nat.dvd_of_mod_eq_zero h0
  have hLi : ∀ μ, L ^ i ∣ ((x' - x) μ).val := fun μ ↦ by
    have h1 := key μ
    rw [towerSize_eq] at h1
    exact (dvd_mul_right _ _).trans h1
  have hlt : ∀ μ, ((x' - x) μ).val / L ^ i < towerSize L P 0 := fun μ ↦ by
    exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (ZMod.val_lt ((x' - x) μ)) (towerSize_eq i))
  have hb : ∀ (t : ι → ZMod (towerSize L P 0)) (μ : ι), L ^ i * (t μ).val < towerSize L P i :=
    fun t μ ↦ lt_of_lt_of_eq ((Nat.mul_lt_mul_left (pow_pos (NeZero.pos L) i)).2
      (ZMod.val_lt (t μ))) (towerSize_eq i).symm
  have hs₀ : Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h 0)
      (fun μ ↦ ((((x' - x) μ).val / L ^ i : ℕ) : ZMod (towerSize L P 0))) = 0 := by
    funext μ
    rw [Abelian.torusReduce_apply, map_natCast, Pi.zero_apply, ZMod.natCast_eq_zero_iff]
    have h1 := key μ
    rw [towerSize_eq] at h1
    obtain ⟨q, hq⟩ := h1
    rw [hq, mul_assoc, Nat.mul_div_cancel_left _ (pow_pos (NeZero.pos L) i)]
    exact Dvd.intro q rfl
  have he : x + levelShift L P 0 i
      (fun μ ↦ ((((x' - x) μ).val / L ^ i : ℕ) : ZMod (towerSize L P 0))) = x' := by
    funext μ
    simp only [Pi.add_apply, levelShift]
    rw [Nat.sub_zero, ZMod.val_natCast_of_lt (hlt μ), Nat.mul_div_cancel' (hLi μ),
      ZMod.natCast_zmod_val, Pi.sub_apply, add_sub_cancel]
  refine ⟨⟨_, hs₀⟩, he, fun s hs ↦ Subtype.ext (funext fun μ ↦ ?_)⟩
  have e1 := congrFun (add_left_cancel (hs.trans he.symm)) μ
  simp only [levelShift, Nat.sub_zero] at e1
  have e2 := congrArg ZMod.val e1
  have hb0 : L ^ i * ((((x' - x) μ).val / L ^ i : ℕ) : ZMod (towerSize L P 0)).val <
      towerSize L P i :=
    hb (fun μ ↦ ((((x' - x) μ).val / L ^ i : ℕ) : ZMod (towerSize L P 0))) μ
  rw [ZMod.val_natCast_of_lt (hb s.1 μ), ZMod.val_natCast_of_lt hb0] at e2
  exact ZMod.val_injective _ (Nat.eq_of_mul_eq_mul_left (pow_pos (NeZero.pos L) i) e2)

omit [Fintype ι] [LinearOrder ι] in
/-- **The embedding of the sites of a level commutes with the reduction of the tori**: for
`N ∣ P` and `n ≤ K`, the reduction of the embedded site of level `n` is the embedded reduced
site (`levelEmbedN_succ_torusBlockCenter`, `Abelian.torusReduce_torusBlockCenter`). -/
theorem torusReduce_levelEmbedN {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) {n : ℕ}
    (hnK : n ≤ K) (z : ι → ZMod (towerSize L P n)) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize h K) (levelEmbedN L P K n z) =
      levelEmbedN L N K n (Abelian.torusReduce ι (towerSize_dvd_towerSize h n) z) := by
  revert z
  induction hnK using Nat.decreasingInduction with
  | self =>
    intro z
    have e : ∀ {M : ℕ} [NeZero M] (w : ι → ZMod (towerSize L M K)), levelEmbedN L M K K w = w :=
      fun w ↦ (towerIndex_self _).symm.trans (towerIndex_levelEmbedN le_rfl w)
    rw [e, e]
  | of_succ n hnK ih =>
    intro z
    have hc : Abelian.torusReduce ι (towerSize_dvd_towerSize h (n + 1))
        (torusBlockCenter L (towerSize L P n) z) =
          torusBlockCenter L (towerSize L N n)
            (Abelian.torusReduce ι (towerSize_dvd_towerSize h n) z) :=
      Abelian.torusReduce_torusBlockCenter (towerSize_dvd_towerSize h n) z
    exact (congrArg (Abelian.torusReduce ι (towerSize_dvd_towerSize h K))
      (levelEmbedN_succ_torusBlockCenter hnK z).symm).trans
      ((ih _).trans ((congrArg (levelEmbedN L N K (n + 1)) hc).trans
        (levelEmbedN_succ_torusBlockCenter hnK _)))

omit [Fintype ι] in
/-- **The axial trees of the levels under the reduction of the tori**: for `N ∣ P`, the axial link
of the reduced site of a level is the reduced axial link (`Abelian.torusAxialLink_torusReduce`;
`none` at the level `0`). -/
theorem levelAxialLink_torusReduce {N P : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
    (o : List ι) (n : ℕ) (z : ι → ZMod (towerSize L P n)) :
    levelAxialLink L N o n (Abelian.torusReduce ι (towerSize_dvd_towerSize h n) z) =
      (levelAxialLink L P o n z).map fun l ↦
        ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h n) l.site, l.dir⟩ := by
  cases n with
  | zero => rfl
  | succ n => exact Abelian.torusAxialLink_torusReduce o (towerSize_dvd_towerSize h n) z

omit [Fintype ι] [LinearOrder ι] in
/-- **Two sites of one fibre of the reduction with the same site of a level coincide**: for
`N ∣ P` and `i ≤ K`, the offsets in the blocks of side `L^{K-i}` are kept by the reduction
(`Multiscale.eq_of_torusReduce_eq_of_blockCorner_eq`). -/
theorem eq_of_torusReduce_eq_of_towerIndex_eq {N P K i : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
    (hi : i ≤ K) {x x' : ι → ZMod (towerSize L P K)}
    (hb : towerIndex L P K i x = towerIndex L P K i x')
    (hπ : Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x') : x = x' := by
  have hc : Multiscale.blockCorner L (K - i) x = Multiscale.blockCorner L (K - i) x' := by
    refine (Multiscale.blockCorner_eq_iff (NeZero.pos L)).2 fun ν ↦ ?_
    rw [← val_towerIndex hi x ν, ← val_towerIndex hi x' ν, hb]
  have hLm : L ^ (K - i) ∣ towerSize L N K := by
    rw [towerSize_eq]
    exact Dvd.dvd.mul_right (pow_dvd_pow L (Nat.sub_le K i)) N
  exact Multiscale.eq_of_torusReduce_eq_of_blockCorner_eq (towerSize_dvd_towerSize h K)
    (NeZero.pos L) hLm hc hπ

/-- **The roots of the levels are the preimages of the roots**: for `N ∣ P`, a site of the finest
torus over `(ℤ/P)^ι` is a root of depth `d` exactly when its reduction is one
(`torusReduce_levelEmbedN`, `torusReduce_towerIndex`, `eq_of_torusReduce_eq_of_towerIndex_eq`). -/
theorem torusReduce_mem_towerRoots_iff {N P K : ℕ} [NeZero N]
    [NeZero P] (h : N ∣ P) (d : ℕ) (x : ι → ZMod (towerSize L P K)) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x ∈ towerRoots L N K d ↔
      x ∈ towerRoots L P K d := by
  rw [mem_towerRoots_iff rfl, mem_towerRoots_iff rfl]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨towerIndex L P K (K - d) x, eq_of_torusReduce_eq_of_towerIndex_eq h (Nat.sub_le K d)
      (towerIndex_levelEmbedN (Nat.sub_le K d) _) ?_⟩
    rw [torusReduce_levelEmbedN h (Nat.sub_le K d), torusReduce_towerIndex h (Nat.sub_le K d),
      ← hw, towerIndex_levelEmbedN (Nat.sub_le K d)]
  · rintro ⟨w, rfl⟩
    exact ⟨_, (torusReduce_levelEmbedN h (Nat.sub_le K d) w).symm⟩

/-- **The fibres of the reduction of a level have the order of the deck group**: for `N ∣ P`,
every fibre of `π_i` has as many sites as there are translations of `(ℤ/P)^ι` with trivial image
in `(ℤ/N)^ι` (`existsUnique_add_levelShift`, `torusReduce_add_levelShift`). -/
theorem card_filter_torusReduce_eq {N P : ℕ} [NeZero N] [NeZero P]
    (h : N ∣ P) (i : ℕ) (y : ι → ZMod (towerSize L N i)) :
    (Finset.univ.filter fun x : ι → ZMod (towerSize L P i) ↦
        Abelian.torusReduce ι (towerSize_dvd_towerSize h i) x = y).card =
      Fintype.card {s : ι → ZMod (towerSize L P 0) //
        Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h 0) s = 0} := by
  obtain ⟨x₀, hx₀⟩ := Multiscale.exists_torusReduce_eq (towerSize_dvd_towerSize h i) y
  rw [← Finset.card_univ]
  symm
  refine Finset.card_bij (fun s _ ↦ x₀ + levelShift L P 0 i s.1) (fun s _ ↦ ?_)
    (fun s₁ _ s₂ _ he ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [torusReduce_add_levelShift h i s.2, hx₀]
  · obtain ⟨s, -, hs⟩ := existsUnique_add_levelShift h i (x := x₀)
      (x' := x₀ + levelShift L P 0 i s₁.1) (torusReduce_add_levelShift h i s₁.2 x₀)
    exact (hs s₁ rfl).trans (hs s₂ he.symm).symm
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨s, hs, -⟩ := existsUnique_add_levelShift h i (x := x₀) (x' := x) (hx.trans hx₀.symm)
    exact ⟨s, Finset.mem_univ _, hs⟩

/-- **Sums over the sites of a depth under the reduction**: for `N ∣ P`, the sum over the sites of
depth `d` over `(ℤ/P)^ι` of a function of their reductions is `#ker π_K` times the sum over the
sites of depth `d` over `(ℤ/N)^ι` (`torusReduce_mem_towerRoots_iff`,
`Multiscale.sum_comp_torusReduce`). -/
theorem sum_towerDepthSites_torusReduce {N P K : ℕ} [NeZero N]
    [NeZero P] (h : N ∣ P) (k d : ℕ) {M : Type*} [AddCommMonoid M]
    (F : (ι → ZMod (towerSize L N K)) → M) :
    ∑ x : towerDepthSites ι L P K k d,
        F (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x.1) =
      (Finset.univ.filter fun x : ι → ZMod (towerSize L P K) ↦
          Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x = 0).card •
        ∑ x : towerDepthSites ι L N K k d, F x.1 := by
  have e : ∀ {S : ℕ} [NeZero S] (G : (ι → ZMod (towerSize L S K)) → M),
      ∑ x : towerDepthSites ι L S K k d, G x.1 =
        ∑ y, if y ∈ towerRoots L S K d ∧ y ∉ towerRoots L S K (d + 1) ∧ d < k then G y
          else 0 := by
    intro S _ G
    rw [← Finset.sum_filter]
    exact (Finset.sum_subtype _ (fun y ↦ by simp) G).symm
  have hD : ∀ y : ι → ZMod (towerSize L P K),
      (y ∈ towerRoots L P K d ∧ y ∉ towerRoots L P K (d + 1) ∧ d < k) ↔
        (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) y ∈ towerRoots L N K d ∧
          Abelian.torusReduce ι (towerSize_dvd_towerSize h K) y ∉ towerRoots L N K (d + 1) ∧
            d < k) := fun y ↦ by
    rw [torusReduce_mem_towerRoots_iff h d, torusReduce_mem_towerRoots_iff h (d + 1)]
  refine (e (S := P) (fun z ↦ F (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) z))).trans
    ((Finset.sum_congr rfl fun y _ ↦ if_congr (hD y) rfl rfl).trans ?_)
  rw [e (S := N)]
  exact Multiscale.sum_comp_torusReduce (towerSize_dvd_towerSize h K) (fun z ↦
    if z ∈ towerRoots L N K d ∧ z ∉ towerRoots L N K (d + 1) ∧ d < k then F z else 0)

/-- **The axial slices under the reduction of the tori**: for `N ∣ P`, the sum of a row of the
axial slice of depth `d` over `(ℤ/P)^ι` over the coordinates above a coordinate `c` over
`(ℤ/N)^ι` is the entry of the axial slice over `(ℤ/N)^ι` at the reduced row: `1` when the axial
link of the site of level `K - d` of the reduced site is the link of `c` and the basis indices
agree, `0` otherwise (`levelAxialLink_torusReduce`, `torusReduce_towerIndex`). -/
theorem sum_filter_levelAxialSlice_torusReduce
    {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P) (o : List ι)
    (k d : ℕ) (g : towerGaugeIndex ι κ L P K k d) (c : levelCoordIndex ι κ L N (K - d)) :
    ∑ c' with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - d)) c'.1.site,
        c'.1.dir⟩, c'.2) : levelCoordIndex ι κ L N (K - d)) = c,
        levelAxialSlice ι κ L P K o k d g c' =
      if levelAxialLink L N o (K - d) (towerIndex L N K (K - d)
          (Abelian.torusReduce ι (towerSize_dvd_towerSize h K) g.1.1)) = some c.1 ∧ g.2 = c.2
      then 1 else 0 := by
  rw [← torusReduce_towerIndex h (Nat.sub_le K d), levelAxialLink_torusReduce h o]
  rcases hl : levelAxialLink L P o (K - d) (towerIndex L P K (K - d) g.1.1) with _ | l
  · rw [Finset.sum_eq_zero fun c' _ ↦ by simp [levelAxialSlice, hl]]
    simp
  · have hσ : ∀ c', levelAxialSlice ι κ L P K o k d g c' = if (l, g.2) = c' then 1 else 0 :=
      fun c' ↦ by
        simp only [levelAxialSlice, Matrix.of_apply, hl, Option.some.injEq]
        exact if_congr ⟨fun h' ↦ Prod.ext h'.1 h'.2,
          fun h' ↦ ⟨congrArg Prod.fst h', congrArg Prod.snd h'⟩⟩ rfl rfl
    simp only [hσ, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Option.map_some, Option.some.injEq]
    exact if_congr Prod.ext_iff rfl rfl

open scoped Matrix in
/-- **The Gram forms of the axial slices under the reduction of the tori**: for `N ∣ P`, the sum
of the Gram form `σᵀ σ` of the axial slice of depth `d` over `(ℤ/P)^ι` over the pairs of
coordinates above `c` and above `c'` is `#ker π_K` times the Gram form over `(ℤ/N)^ι` at
`(c, c')`: the rows reduce to rows (`sum_filter_levelAxialSlice_torusReduce`) and the sites of
depth `d` are the preimages of the sites of depth `d` (`sum_towerDepthSites_torusReduce`). -/
theorem sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce
    {N P K : ℕ} [NeZero N] [NeZero P]
    (h : N ∣ P) (o : List ι) (k d : ℕ) (c c' : levelCoordIndex ι κ L N (K - d)) :
    ∑ y with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - d)) y.1.site,
        y.1.dir⟩, y.2) : levelCoordIndex ι κ L N (K - d)) = c,
      ∑ y' with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - d)) y'.1.site,
        y'.1.dir⟩, y'.2) : levelCoordIndex ι κ L N (K - d)) = c',
        ((levelAxialSlice ι κ L P K o k d)ᵀ * levelAxialSlice ι κ L P K o k d) y y' =
      ((Finset.univ.filter fun x : ι → ZMod (towerSize L P K) ↦
          Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x = 0).card : ℝ) *
        ((levelAxialSlice ι κ L N K o k d)ᵀ * levelAxialSlice ι κ L N K o k d) c c' := by
  have hXX : ∀ s t : Finset (levelCoordIndex ι κ L P (K - d)),
      ∑ y ∈ s, ∑ y' ∈ t, ((levelAxialSlice ι κ L P K o k d)ᵀ * levelAxialSlice ι κ L P K o k d)
          y y' =
        ∑ g, (∑ y ∈ s, levelAxialSlice ι κ L P K o k d g y) *
          (∑ y' ∈ t, levelAxialSlice ι κ L P K o k d g y') := fun s t ↦ by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul_sum]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm
  rw [hXX]
  simp only [sum_filter_levelAxialSlice_torusReduce h o k d]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, levelAxialSlice, Matrix.of_apply]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_towerDepthSites_torusReduce h k d (fun z ↦ ∑ a : κ,
      (if levelAxialLink L N o (K - d) (towerIndex L N K (K - d) z) = some c.1 ∧ a = c.2
        then (1 : ℝ) else 0) *
      (if levelAxialLink L N o (K - d) (towerIndex L N K (K - d) z) = some c'.1 ∧ a = c'.2
        then (1 : ℝ) else 0)), nsmul_eq_mul]

/-- **The plaquette action of a pulled-back field**: for `m ∣ n`, the plaquette action over all
plaquettes of `(ℤ/n)^ι` of the pullback of a field of `(ℤ/m)^ι` along the reduction is `#ker`
times its plaquette action: the holonomy of a pulled-back plaquette is the holonomy of the reduced
plaquette (`Abelian.torusReduce_single`) and every plaquette has `#ker` preimages
(`Multiscale.sum_comp_torusReduce`). -/
theorem plaquetteAction_comp_torusReduce
    (τ : A →L[ℝ] ℝ) {m n : ℕ} [NeZero m] [NeZero n] (h : m ∣ n)
    (V : LatticeLink (ι → ZMod m) ι → unitary A) :
    plaquetteAction (Pi.single · 1) τ Finset.univ
        (fun l : LatticeLink (ι → ZMod n) ι ↦ V ⟨Abelian.torusReduce ι h l.site, l.dir⟩) =
      (Finset.univ.filter (Abelian.torusReduce ι h · = 0)).card •
        plaquetteAction (Pi.single · 1) τ Finset.univ V := by
  have hol : ∀ p : LatticePlaquette (ι → ZMod n) ι, plaquetteHolonomy (Pi.single · 1)
      (fun l ↦ V ⟨Abelian.torusReduce ι h l.site, l.dir⟩) p =
        plaquetteHolonomy (Pi.single · 1) V
          ⟨Abelian.torusReduce ι h p.site, p.dir1, p.dir2, p.dir1_lt_dir2⟩ := fun p ↦ by
    simp only [plaquetteHolonomy, squareHolonomy, map_add, Abelian.torusReduce_single]
  have e : ∀ {S : ℕ} [NeZero S] (G : LatticePlaquette (ι → ZMod S) ι → ℝ),
      ∑ p, G p = ∑ x, ∑ q : {q : ι × ι // q.1 < q.2}, G ⟨x, q.1.1, q.1.2, q.2⟩ := fun G ↦
    (Fintype.sum_equiv LatticePlaquette.equivProd _
      (fun z ↦ G ⟨z.1, z.2.1.1, z.2.1.2, z.2.2⟩) fun p ↦ rfl).trans
      (Fintype.sum_prod_type' (fun x (q : {q : ι × ι // q.1 < q.2}) ↦ G ⟨x, q.1.1, q.1.2, q.2⟩))
  unfold plaquetteAction
  simp only [hol]
  rw [e, e]
  exact Multiscale.sum_comp_torusReduce h (fun y ↦ ∑ q : {q : ι × ι // q.1 < q.2},
    τ (1 - ((plaquetteHolonomy (Pi.single · 1) V ⟨y, q.1.1, q.1.2, q.2⟩ : unitary A) : A)))

/-- **The Hessian form of the plaquette action at a pulled-back background**: for `m ∣ n`, the
second derivative at `0` of the plaquette action over all plaquettes at the pullback of `U` along
the reduction, at two pulled-back fields, is `#ker` times the second derivative at `U`: the action
of a pulled-back field is `#ker` times the action (`plaquetteAction_comp_torusReduce`) and the
pullback is continuous linear (`fderiv_fderiv_comp_continuousLinearMap_apply`). -/
theorem fderiv_fderiv_plaquetteAction_twistField_torusReduce (τ : A →L[ℝ] ℝ) {m n : ℕ}
    [NeZero m] [NeZero n] (h : m ∣ n) (U : LatticeLink (ι → ZMod m) ι → unitary A)
    (a b : LatticeLink (ι → ZMod m) ι → selfAdjoint A) :
    fderiv ℝ (fderiv ℝ fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField
        (fun l : LatticeLink (ι → ZMod n) ι ↦ U ⟨Abelian.torusReduce ι h l.site, l.dir⟩) Y)) 0
        (fun l ↦ a ⟨Abelian.torusReduce ι h l.site, l.dir⟩)
        (fun l ↦ b ⟨Abelian.torusReduce ι h l.site, l.dir⟩) =
      ((Finset.univ.filter (Abelian.torusReduce ι h · = 0)).card : ℝ) *
        fderiv ℝ (fderiv ℝ fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ
          (twistField U Y)) 0 a b := by
  set c : ℝ := ((Finset.univ.filter (Abelian.torusReduce ι h · = 0)).card : ℝ) with hc
  let T : (LatticeLink (ι → ZMod m) ι → selfAdjoint A) →L[ℝ]
      (LatticeLink (ι → ZMod n) ι → selfAdjoint A) :=
    ContinuousLinearMap.pi fun l ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ selfAdjoint A)
      (⟨Abelian.torusReduce ι h l.site, l.dir⟩ : LatticeLink (ι → ZMod m) ι)
  have hT : ∀ Y, T Y = fun l ↦ Y ⟨Abelian.torusReduce ι h l.site, l.dir⟩ := fun Y ↦ rfl
  have hana₁ : ∀ Y₀, AnalyticAt ℝ
      (fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField U Y)) Y₀ :=
    fun Y₀ ↦ analyticAt_plaquetteAction_twistField _ τ _ U Y₀
  have hana₂ : ∀ Y₀, AnalyticAt ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ
      (twistField (fun l : LatticeLink (ι → ZMod n) ι ↦
        U ⟨Abelian.torusReduce ι h l.site, l.dir⟩) Y)) Y₀ :=
    fun Y₀ ↦ analyticAt_plaquetteAction_twistField _ τ _ _ Y₀
  have hcomp : (fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField
      (fun l : LatticeLink (ι → ZMod n) ι ↦ U ⟨Abelian.torusReduce ι h l.site, l.dir⟩) Y)) ∘ T =
        c • fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField U Y) := by
    funext Y
    rw [Function.comp_apply, hT]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hc, ← nsmul_eq_mul]
    exact plaquetteAction_comp_torusReduce τ h (twistField U Y)
  have hchain := fderiv_fderiv_comp_continuousLinearMap_apply T (x := 0)
    (Filter.Eventually.of_forall fun z ↦ (hana₂ z).differentiableAt)
    (hana₂ (T 0)).fderiv.differentiableAt a b
  have h1 : fderiv ℝ (c • fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ
      (twistField U Y)) = c • fderiv ℝ (fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ
        (twistField U Y)) := funext fun Y ↦ fderiv_const_smul (hana₁ Y).differentiableAt c
  rw [map_zero, hcomp, h1, fderiv_const_smul (hana₁ 0).fderiv.differentiableAt c, hT, hT]
    at hchain
  exact hchain.symm

/-- **The Hessian matrix of the tower under the reduction of the tori**: for `N ∣ P`, the sum of
the Hessian matrix with zero multipliers over all plaquettes at the pulled-back background over
the pairs of coordinates above `y` and above `y'` is `#ker π_K` times the Hessian matrix at `U`
at `(y, y')`: the fibre sums of the basis fields are the pullbacks
(`sum_filter_levelBasis_torusReduce`) and the Hessian form at a pulled-back background is
`#ker π_K` times the Hessian form (`fderiv_fderiv_plaquetteAction_twistField_torusReduce`). -/
theorem sum_filter_sum_filter_towerHessianMatrix_torusReduce
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) {N P K : ℕ} [NeZero N] [NeZero P]
    (h : N ∣ P) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) (m : ℕ)
    (y y' : levelCoordIndex ι κ L N K) :
    ∑ l with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.1.site, l.1.dir⟩, l.2) :
        levelCoordIndex ι κ L N K) = y,
      ∑ l' with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l'.1.site, l'.1.dir⟩,
        l'.2) : levelCoordIndex ι κ L N K) = y',
        towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) m 0 l l' =
      ((Finset.univ.filter fun x : ι → ZMod (towerSize L P K) ↦
          Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x = 0).card : ℝ) *
        towerHessianMatrix b τ Finset.univ U m 0 y y' := by
  have hL : ∀ {S : ℕ} [NeZero S] (V : LatticeLink (ι → ZMod (towerSize L S K)) ι → unitary A),
      towerLagrangian τ Finset.univ V m 0 =
        fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField V Y) := fun V ↦ by
    funext Y
    simp [towerLagrangian]
  have hbil : ∀ s t : Finset (levelCoordIndex ι κ L P K),
      ∑ l ∈ s, ∑ l' ∈ t, fderiv ℝ (fderiv ℝ fun Y ↦ plaquetteAction (Pi.single · 1) τ
        Finset.univ (twistField (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K)
          l.site, l.dir⟩) Y)) 0 (levelBasis b K l) (levelBasis b K l') =
        fderiv ℝ (fderiv ℝ fun Y ↦ plaquetteAction (Pi.single · 1) τ Finset.univ (twistField
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) Y)) 0
          (∑ l ∈ s, levelBasis b K l) (∑ l' ∈ t, levelBasis b K l') := fun s t ↦ by
    simp only [map_sum, FunLike.coe_sum, Finset.sum_apply]
    exact Finset.sum_comm
  simp only [towerHessianMatrix, Matrix.of_apply, hL]
  rw [hbil, sum_filter_levelBasis_torusReduce b h K y, sum_filter_levelBasis_torusReduce b h K y']
  exact fderiv_fderiv_plaquetteAction_twistField_torusReduce τ (towerSize_dvd_towerSize h K) U
    (levelBasis b K y) (levelBasis b K y')

open scoped Matrix in
/-- **The block `H + Sᵀ S` of the saddle matrix under the reduction of the tori**: there is
`r > 0` such that for `N ∣ P` and a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of
every level are within `r` of `1`, the sum of the block `H + Sᵀ S` (Hessian matrix with zero
multipliers over all plaquettes, composed axial slice) at the pulled-back background over the
pairs of coordinates above `y` and above `y'` is `#ker π_K` times the block at `U` at `(y, y')`
(`sum_filter_sum_filter_towerHessianMatrix_torusReduce`; `Sᵀ S = σ₀ᵀ σ₀ + ∑ Q_{j+1}ᵀ σᵀ σ Q_{j+1}`,
`sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce`,
`exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce`,
`Matrix.sum_filter_sum_filter_transpose_mul_mul`). -/
theorem exists_sum_filter_sum_filter_towerHessianMatrix_add_slice_torusReduce
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (o : List ι) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ (k : ℕ) (y y' : levelCoordIndex ι κ L N K),
      ∑ l with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.1.site, l.1.dir⟩, l.2) :
          levelCoordIndex ι κ L N K) = y,
        ∑ l' with ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l'.1.site, l'.1.dir⟩,
          l'.2) : levelCoordIndex ι κ L N K) = y',
          (towerHessianMatrix b τ Finset.univ
              (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
            (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
              (gaussianStepMatrix b
                (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
              (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1))
              k)ᵀ *
            Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
              (gaussianStepMatrix b
                (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
              (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1))
              k) l l' =
        ((Finset.univ.filter fun x : ι → ZMod (towerSize L P K) ↦
            Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x = 0).card : ℝ) *
          (towerHessianMatrix b τ Finset.univ U k 0 +
            (Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
              (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
              (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k)ᵀ *
            Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
              (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
              (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k) y y' := by
  obtain ⟨r, hr, H⟩ := exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce
    (ι := ι) (L := L) b
  refine ⟨r, hr, fun {N P K} _ _ h U hU k y y' ↦ ?_⟩
  rw [Matrix.transpose_towerSlice_mul_self, Matrix.transpose_towerSlice_mul_self,
    Matrix.towerPullback_eq_sum, Matrix.towerPullback_eq_sum]
  simp only [Matrix.add_apply, Matrix.sum_apply, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  congr 1
  · exact sum_filter_sum_filter_towerHessianMatrix_torusReduce b τ h U k y y'
  congr 1
  · exact sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce h o k 0 y y'
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans (Finset.sum_comm.trans
    (Finset.sum_congr rfl fun j _ ↦ Matrix.sum_filter_sum_filter_transpose_mul_mul _ _
      (fun c z ↦ H h U hU (j + 1) c z)
      (fun c c' ↦ sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce h o k
        (j + 1) c c') y y'))

open scoped Matrix in
/-- **The block `H + Sᵀ S` at a pulled-back background is invariant under the deck
translations**: for `N ∣ P`, `k ≤ K` and a translation `s` of `(ℤ/P)^ι` with trivial image in
`(ℤ/N)^ι`, the pulled-back background is fixed by the translation `L^K s` of the finest torus
(`torusReduce_add_levelShift`), so the block of the saddle matrix with both indices translated is
the block itself (`fromBlocks_towerHessianMatrix_add_fieldShift` at the level `0`). -/
theorem towerHessianMatrix_add_towerSlice_torusReduce_add_levelShift
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (o : List ι) {N P K : ℕ} [NeZero N]
    [NeZero P] (h : N ∣ P) (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {k : ℕ}
    (hk : k ≤ K) {s : ι → ZMod (towerSize L P 0)}
    (hs : Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h 0) s = 0) :
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
      (gaussianStepMatrix b
        (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
      (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
    ∀ x y : levelCoordIndex ι κ L P K,
      (towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
          Sᵀ * S)
        ((linkTranslate (levelShift L P 0 K s)).prodCongr (Equiv.refl κ) x)
        ((linkTranslate (levelShift L P 0 K s)).prodCongr (Equiv.refl κ) y) =
      (towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
          Sᵀ * S) x y := by
  intro S hS x y
  have hU : (fun l : LatticeLink (ι → ZMod (towerSize L P K)) ι ↦
      U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) =
      fieldShift (levelShift L P 0 K s) (fun l ↦
        U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) := by
    funext l
    simp only [fieldShift]
    rw [torusReduce_add_levelShift h K hs]
  have key := fromBlocks_towerHessianMatrix_add_fieldShift b τ o (fun l ↦
    U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) hk (Nat.zero_le _) s
    _ hU _ rfl S hS _ rfl S hS
  have e := congrFun (congrFun key (Sum.inl x)) (Sum.inl y)
  simp only [Matrix.fromBlocks_apply₁₁, Matrix.submatrix_apply, Equiv.sumCongr_apply,
    Sum.map_inl] at e
  exact e.symm

open scoped Matrix in
/-- **The block `H + Sᵀ S` at a pulled-back background is the image of the block at `U`**:
there is `r > 0` such that for `N ∣ P`, a background `U` of the finest torus over `(ℤ/N)^ι` whose
loops of every level are within `r` of `1` and `k ≤ K`, the block of the saddle matrix at the
pulled-back background is the image with weight `1` (`Matrix.IsWeightedImage`) of the block at
`U` under the reduction of the coordinates: `∑_{π t = j} G'(s, t) = G(π s, j)`. The deck
translations act freely and transitively on the fibres (`existsUnique_add_levelShift`) and fix
the block (`towerHessianMatrix_add_towerSlice_torusReduce_add_levelShift`), whose sums over pairs
of fibres are `#ker π_K` times the block at `U`
(`exists_sum_filter_sum_filter_towerHessianMatrix_add_slice_torusReduce`,
`Matrix.IsWeightedImage.of_sum_filter_sum_filter`). -/
theorem exists_isWeightedImage_towerHessianMatrix_add_towerSlice_torusReduce
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (o : List ι) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k : ℕ}, k ≤ K →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
        (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      Matrix.IsWeightedImage (fun l : levelCoordIndex ι κ L P K ↦
          ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.1.site, l.1.dir⟩, l.2) :
            levelCoordIndex ι κ L N K)) 1
        (towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
          Sᵀ * S)
        (towerHessianMatrix b τ Finset.univ U k 0 + S₁ᵀ * S₁) := by
  obtain ⟨r, hr, H⟩ := exists_sum_filter_sum_filter_towerHessianMatrix_add_slice_torusReduce
    (L := L) (κ := κ) b τ o
  refine ⟨r, hr, fun {N P K} _ _ h U hU k hk S hS S₁ hS₁ ↦ ?_⟩
  subst hS hS₁
  refine Matrix.IsWeightedImage.of_sum_filter_sum_filter _
    (fun g : {s : ι → ZMod (towerSize L P 0) //
        Abelian.torusReduce ι (towerSize_dvd_towerSize (L := L) h 0) s = 0} ↦
      (linkTranslate (levelShift L P 0 K g.1)).prodCongr (Equiv.refl κ))
    (fun g s ↦ ?_) (fun s s' hs ↦ ?_)
    (fun g s t ↦ towerHessianMatrix_add_towerSlice_torusReduce_add_levelShift b τ o h U hk g.2 _
      rfl s t) (fun s j ↦ ?_)
  · exact Prod.ext (congrArg₂ LatticeLink.mk (torusReduce_add_levelShift h K g.2 s.1.site) rfl)
      rfl
  · obtain ⟨g, hg, hu⟩ := existsUnique_add_levelShift h K (x := s.1.site) (x' := s'.1.site)
      (congrArg (fun c : levelCoordIndex ι κ L N K ↦ c.1.site) hs)
    exact ⟨g, Prod.ext (LatticeLink.ext hg
      (congrArg (fun c : levelCoordIndex ι κ L N K ↦ c.1.dir) hs).symm)
      (congrArg Prod.snd hs).symm,
      fun g' hg' ↦ hu g' (congrArg (fun c : levelCoordIndex ι κ L P K ↦ c.1.site) hg')⟩
  · exact (H h U hU k _ j).trans (by rw [card_filter_torusReduce_eq h K 0])


open scoped Matrix in
/-- **The block `H + Sᵀ S` is local in the sites of the level `K - k`**: at every background,
for a cyclic `τ` and `k ≤ K`, if the entry of the block between the coordinates `s` and `t` is
not `0`, then every coordinate of the site of level `K - k` of `t` differs from that of `s` by
`0`, `1` or `-1` (`towerHessianMatrix_apply_eq_zero`,
`transpose_towerSlice_mul_self_apply_eq_zero`, `towerIndex_add_single_eq_or`). -/
theorem towerIndex_sub_mem_of_towerHessianMatrix_add_towerSlice_ne_zero
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (o : List ι) {M K : ℕ} [NeZero M] (U : LatticeLink (ι → ZMod (towerSize L M K)) ι → unitary A)
    {k : ℕ} (hk : k ≤ K) :
    ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L M (K - j))
      (gaussianStepMatrix b U) (levelAxialSlice ι κ L M K o k 0)
      (fun j ↦ levelAxialSlice ι κ L M K o k (j + 1)) k →
    ∀ s t : levelCoordIndex ι κ L M K,
      (towerHessianMatrix b τ Finset.univ U k 0 + Sᵀ * S) s t ≠ 0 →
      ∀ a, towerIndex L M K (K - k) t.1.site a - towerIndex L M K (K - k) s.1.site a ∈
        ({0, 1, -1} : Finset (ZMod (towerSize L M (K - k)))) := by
  intro S hS s t hne a
  have hδ : ∀ μ : ι, (Pi.single μ (1 : ZMod (towerSize L M (K - k))) : ι → _) a = 0 ∨
      (Pi.single μ (1 : ZMod (towerSize L M (K - k))) : ι → _) a = 1 := by
    intro μ
    by_cases h : a = μ
    · subst h
      right
      simp
    · left
      simp [h]
  have hmem : ∀ x y : ZMod (towerSize L M (K - k)), (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) →
      x - y ∈ ({0, 1, -1} : Finset (ZMod (towerSize L M (K - k)))) := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp
  have hpair : ∀ (s₀ v : ι → ZMod (towerSize L M (K - k))) (μ : ι),
      v ∈ ({s₀, s₀ + Pi.single μ 1} : Finset (ι → ZMod (towerSize L M (K - k)))) →
        ∃ δ : ι → ZMod (towerSize L M (K - k)), (δ a = 0 ∨ δ a = 1) ∧ v = s₀ + δ := by
    intro s₀ v μ hv
    rcases Finset.mem_insert.1 hv with h | h
    · exact ⟨0, Or.inl rfl, by rw [h, add_zero]⟩
    · exact ⟨Pi.single μ 1, hδ μ, Finset.mem_singleton.1 h⟩
  have hplaq : ∀ (p : LatticePlaquette (ι → ZMod (towerSize L M K)) ι)
      (l : LatticeLink (ι → ZMod (towerSize L M K)) ι),
      l ∈ [(⟨p.site, p.dir1⟩ : LatticeLink (ι → ZMod (towerSize L M K)) ι),
        ⟨p.site, p.dir2⟩, ⟨p.site + Pi.single p.dir1 1, p.dir2⟩,
        ⟨p.site + Pi.single p.dir2 1, p.dir1⟩] →
      ∃ δ : ι → ZMod (towerSize L M (K - k)), (δ a = 0 ∨ δ a = 1) ∧
        towerIndex L M K (K - k) l.site = towerIndex L M K (K - k) p.site + δ := by
    intro p l hl
    have hs : ∀ μ : ι, ∃ δ : ι → ZMod (towerSize L M (K - k)), (δ a = 0 ∨ δ a = 1) ∧
        towerIndex L M K (K - k) (p.site + Pi.single μ 1) =
          towerIndex L M K (K - k) p.site + δ := by
      intro μ
      rcases towerIndex_add_single_eq_or (L := L) (N := M) (by omega : K - k ≤ K) p.site μ
        with h | h
      · exact ⟨0, Or.inl rfl, by rw [h, add_zero]⟩
      · exact ⟨Pi.single μ 1, hδ μ, h⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl
    · exact ⟨0, Or.inl rfl, (add_zero _).symm⟩
    · exact ⟨0, Or.inl rfl, (add_zero _).symm⟩
    · exact hs p.dir1
    · exact hs p.dir2
  by_contra hc
  apply hne
  rw [Matrix.add_apply, towerHessianMatrix_apply_eq_zero b τ htr Finset.univ U k s t ?_, zero_add,
    hS]
  · refine transpose_towerSlice_mul_self_apply_eq_zero b U o hk s t fun s₀ ν ↦ ?_
    by_contra hb
    rw [not_or, not_not, not_not] at hb
    apply hc
    obtain ⟨δ₁, hδ₁, e₁⟩ := hpair s₀ _ ν hb.1
    obtain ⟨δ₂, hδ₂, e₂⟩ := hpair s₀ _ ν hb.2
    have e₁' : towerIndex L M K (K - k) s.1.site = s₀ + δ₁ := e₁
    have e₂' : towerIndex L M K (K - k) t.1.site = s₀ + δ₂ := e₂
    rw [e₁', e₂', Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    exact hmem _ _ hδ₂ hδ₁
  · intro q _
    by_contra hb
    rw [not_or, not_not, not_not] at hb
    apply hc
    obtain ⟨δ₁, hδ₁, e₁⟩ := hplaq q s.1 hb.1
    obtain ⟨δ₂, hδ₂, e₂⟩ := hplaq q t.1 hb.2
    rw [e₁, e₂, Pi.add_apply, Pi.add_apply, add_sub_add_left_eq_sub]
    exact hmem _ _ hδ₂ hδ₁

omit [Fintype ι] [LinearOrder ι] in
/-- **Separation in the fibres of the reduction at side at least `3`**: for `N ∣ P`, `i ≤ K` with
`3 ≤ L^i N`, two sites of the finest torus over `(ℤ/P)^ι` with the same reduction whose sites of
the level `i` both differ from one site `w` by `0`, `1` or `-1` in every coordinate are equal: the
classes of `0`, `1`, `-1` modulo `L^i N ≥ 3` are distinct
(`eq_of_torusReduce_eq_of_towerIndex_eq`). -/
theorem eq_of_torusReduce_eq_of_towerIndex_sub_mem {N P K i : ℕ} [NeZero N] [NeZero P]
    (h : N ∣ P) (hi : i ≤ K) (hN : 3 ≤ towerSize L N i) (w : ι → ZMod (towerSize L P i))
    {x x' : ι → ZMod (towerSize L P K)}
    (hx : ∀ a, towerIndex L P K i x a - w a ∈ ({0, 1, -1} : Finset (ZMod (towerSize L P i))))
    (hx' : ∀ a, towerIndex L P K i x' a - w a ∈ ({0, 1, -1} : Finset (ZMod (towerSize L P i))))
    (hπ : Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h K) x') : x = x' := by
  have : Fact (1 < towerSize L N i) := ⟨by omega⟩
  have : Fact (2 < towerSize L N i) := ⟨by omega⟩
  refine eq_of_torusReduce_eq_of_towerIndex_eq h hi (funext fun a ↦ ?_) hπ
  have hc : Abelian.torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x) a =
      Abelian.torusReduce ι (towerSize_dvd_towerSize h i) (towerIndex L P K i x') a := by
    rw [torusReduce_towerIndex h hi, torusReduce_towerIndex h hi, hπ]
  rw [Abelian.torusReduce_apply, Abelian.torusReduce_apply,
    ← sub_add_cancel (towerIndex L P K i x a) (w a),
    ← sub_add_cancel (towerIndex L P K i x' a) (w a), map_add, map_add] at hc
  have hδ := add_right_cancel hc
  have key : towerIndex L P K i x a - w a = towerIndex L P K i x' a - w a := by
    have h1 := hx a
    have h2 := hx' a
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
      first
      | (rw [h1, h2]; done)
      | (rw [h1, h2] at hδ
         simp only [map_zero, map_one, map_neg] at hδ
         first
         | exact absurd hδ zero_ne_one
         | exact absurd hδ one_ne_zero
         | exact absurd hδ (neg_ne_zero.2 one_ne_zero)
         | exact absurd hδ.symm (neg_ne_zero.2 one_ne_zero)
         | exact absurd hδ ZMod.neg_one_ne_one
         | exact absurd hδ.symm ZMod.neg_one_ne_one)
  exact sub_left_injective key

open scoped Matrix in
/-- **The entries of the block `H + Sᵀ S` under the cover in the chart**: there is `r > 0` such
that for `N ∣ P`, a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of every level
are within `r` of `1`, a cyclic `τ`, `k ≤ K` with `3 ≤ L^{K-k} N`, and two coordinates `s`, `t` of
the finest torus over `(ℤ/P)^ι` whose sites of the level `K - k` differ by `0`, `1` or `-1` in every
coordinate, the entry of the block at the pulled-back background is the entry of the block at `U`
at the reduced coordinates: in the fibre of the reduced `t` only `t` meets `s`
(`exists_isWeightedImage_towerHessianMatrix_add_towerSlice_torusReduce`,
`towerIndex_sub_mem_of_towerHessianMatrix_add_towerSlice_ne_zero`,
`eq_of_torusReduce_eq_of_towerIndex_sub_mem`). -/
theorem exists_towerHessianMatrix_add_towerSlice_torusReduce_apply
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (o : List ι) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k : ℕ}, k ≤ K → 3 ≤ towerSize L N (K - k) →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
        (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ s t : levelCoordIndex ι κ L P K,
        (∀ a, towerIndex L P K (K - k) t.1.site a - towerIndex L P K (K - k) s.1.site a ∈
          ({0, 1, -1} : Finset (ZMod (towerSize L P (K - k))))) →
        (towerHessianMatrix b τ Finset.univ
            (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
            Sᵀ * S) s t =
          (towerHessianMatrix b τ Finset.univ U k 0 + S₁ᵀ * S₁)
            (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) s.1.site, s.1.dir⟩, s.2)
            (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) t.1.site, t.1.dir⟩, t.2) := by
  obtain ⟨r, hr, H⟩ := exists_isWeightedImage_towerHessianMatrix_add_towerSlice_torusReduce
    (L := L) (κ := κ) b τ o
  refine ⟨r, hr, fun {N P K} _ _ h U hU k hk hN S hS S₁ hS₁ s t hst ↦ ?_⟩
  have hw := H h U hU hk S hS S₁ hS₁ s
    (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) t.1.site, t.1.dir⟩, t.2)
  simp only [Pi.one_apply, mul_one, one_mul] at hw
  rw [← hw, Finset.sum_eq_single_of_mem t (by simp) ?_]
  intro t' ht' hne
  by_contra h0
  apply hne
  have hl := towerIndex_sub_mem_of_towerHessianMatrix_add_towerSlice_ne_zero b τ htr o
    (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) hk S hS s t' h0
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht'
  have hsite := eq_of_torusReduce_eq_of_towerIndex_sub_mem h (Nat.sub_le K k) hN
    (towerIndex L P K (K - k) s.1.site) hl hst
    (congrArg (fun c : levelCoordIndex ι κ L N K ↦ c.1.site) ht')
  exact Prod.ext (LatticeLink.ext hsite
    (congrArg (fun c : levelCoordIndex ι κ L N K ↦ c.1.dir) ht'))
    (congrArg (fun c : levelCoordIndex ι κ L N K ↦ c.2) ht')


/-- **The entries of the composed constraint under the cover near the coarse link**: there is
`r > 0` such that for `N ∣ P`, a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of
every level are within `r` of `1`, `k ≤ K` with `3 ≤ L^{K-k} N`, a coordinate `c` of the level
`K - k` and a finest coordinate `y` whose site of the level `K - k` differs from the site of `c` by
`0`, `1` or `-1` in every coordinate, the entry of `Q_k` at the pulled-back background is the
entry of `Q_k(U)` at the reduced coordinates: in the fibre of the reduced `y` only `y` is read by
`c` (`exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce`,
`towerConstraint_gaussianStepMatrix_apply_eq_zero`,
`eq_of_torusReduce_eq_of_towerIndex_sub_mem`). -/
theorem exists_towerConstraint_gaussianStepMatrix_torusReduce_of_sub_mem
    (b : Module.Basis κ ℝ (selfAdjoint A)) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k : ℕ}, k ≤ K → 3 ≤ towerSize L N (K - k) →
      ∀ (c : levelCoordIndex ι κ L P (K - k)) (y : levelCoordIndex ι κ L P (K - 0)),
        (∀ a, towerIndex L P (K - 0) (K - k) y.1.site a - c.1.site a ∈
          ({0, 1, -1} : Finset (ZMod (towerSize L P (K - k))))) →
        Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
            (gaussianStepMatrix b (fun l ↦
              U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) k c y =
          Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
            (gaussianStepMatrix b U) k
            (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k)) c.1.site, c.1.dir⟩, c.2)
            (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) y.1.site, y.1.dir⟩,
              y.2) := by
  obtain ⟨r, hr, H⟩ := exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce
    (ι := ι) (L := L) b
  refine ⟨r, hr, fun {N P K} _ _ h U hU k hk hN c y hy ↦ ?_⟩
  rw [← H h U hU k c]
  have hmem : y ∈ Finset.univ.filter (fun l : levelCoordIndex ι κ L P (K - 0) ↦
      ((⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) l.1.site, l.1.dir⟩, l.2) :
        levelCoordIndex ι κ L N (K - 0)) =
      (⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0)) y.1.site, y.1.dir⟩, y.2)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Finset.sum_eq_single_of_mem y hmem]
  intro l hl hne
  by_contra h0
  have hl1 : towerIndex L P (K - 0) (K - k) l.1.site ∈
      ({c.1.site, c.1.site + Pi.single c.1.dir 1} :
        Finset (ι → ZMod (towerSize L P (K - k)))) := by
    by_contra hn
    exact h0 (towerConstraint_gaussianStepMatrix_apply_eq_zero b _ hk c l (Or.inl hn))
  have hl2 : ∀ a, towerIndex L P (K - 0) (K - k) l.1.site a - c.1.site a ∈
      ({0, 1, -1} : Finset (ZMod (towerSize L P (K - k)))) := by
    intro a
    rcases Finset.mem_insert.1 hl1 with e | e
    · rw [e, sub_self]
      simp
    · rw [Finset.mem_singleton.1 e, Pi.add_apply, add_sub_cancel_left]
      by_cases ha : a = c.1.dir
      · subst ha
        simp
      · simp [ha]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl
  have hs := eq_of_torusReduce_eq_of_towerIndex_sub_mem h (by omega : K - k ≤ K - 0) hN c.1.site
    hl2 hy (congrArg (fun z : levelCoordIndex ι κ L N (K - 0) ↦ z.1.site) hl)
  exact hne (Prod.ext (LatticeLink.ext hs
    (congrArg (fun z : levelCoordIndex ι κ L N (K - 0) ↦ z.1.dir) hl))
    (congrArg (fun z : levelCoordIndex ι κ L N (K - 0) ↦ z.2) hl))

omit [Fintype ι] [LinearOrder ι] in
/-- **The chart of the blocks under the reduction of the tori**: for `N ∣ P`, `k ≤ K` and ring
isomorphisms `e : ℤ/(L^k L^{K-k} M) ≅ ℤ/(L^K M)` for `M = P` and `M = N`, the reduction of the
site `e (L^k z + r)` of the finest torus over `(ℤ/P)^ι` is the site `e (L^k π z + r)` over
`(ℤ/N)^ι`: `L^k z̃ + r̃` and `L^k (z̃ mod L^{K-k} N) + r̃` agree modulo `L^K N`. -/
theorem torusReduce_piBlockEquiv_symm {N P K k : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
    (hk : k ≤ K) (e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
    (e : ZMod (L ^ k * towerSize L P (K - k)) ≃+* ZMod (towerSize L P (K - 0)))
    (z : ι → ZMod (towerSize L P (K - k))) (r : ι → ZMod (L ^ k)) :
    Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - 0))
        (fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm (z, r) a)) =
      fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
        (Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k)) z, r) a) := by
  funext a
  rw [Abelian.torusReduce_apply]
  simp only [ZMod.piBlockEquiv_symm_apply, ZMod.blockEquiv, Equiv.coe_fn_symm_mk, map_natCast]
  rw [Abelian.val_torusReduce, ZMod.natCast_eq_natCast_iff']
  have h2 : towerSize L N (K - 0) = L ^ k * towerSize L N (K - k) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.sub_zero, Nat.add_sub_cancel' hk]
  rw [h2]
  conv_lhs => rw [← Nat.mod_add_div (z a).val (towerSize L N (K - k))]
  rw [show L ^ k * ((z a).val % towerSize L N (K - k) +
      towerSize L N (K - k) * ((z a).val / towerSize L N (K - k))) + (r a).val =
      L ^ k * ((z a).val % towerSize L N (K - k)) + (r a).val +
        L ^ k * towerSize L N (K - k) * ((z a).val / towerSize L N (K - k)) by ring,
    Nat.add_mul_mod_self_left]

open scoped Matrix in
/-- **The saddle matrix under the cover in the chart of the blocks**: there is `r > 0` such that
for `N ∣ P`, a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of every level are
within `r` of `1`, a cyclic `τ`, `k ≤ K` with `3 ≤ L^{K-k} N` and ring isomorphisms
`e : ℤ/(L^k L^{K-k} M) ≅ ℤ/(L^K M)`, the entries of the saddle matrix
`Σ = [[H + Sᵀ S, Qᵀ], [-Q, 0]]` at the pulled-back background between the indices of the chart
(fine links `(e (L^k z + r), μ)` and multipliers `(z, μ)`) at the sites `z = v` and `z = 0` of
the level `K - k`, for `|v_a| ≤ 1`, are the entries of `Σ` at `U` at the same indices over
`(ℤ/N)^ι` (`exists_towerHessianMatrix_add_towerSlice_torusReduce_apply`,
`exists_towerConstraint_gaussianStepMatrix_torusReduce_of_sub_mem`,
`torusReduce_piBlockEquiv_symm`, `towerIndex_piBlockEquiv_symm`). -/
theorem exists_fromBlocks_torusReduce_piBlockEquiv_symm
    (b : Module.Basis κ ℝ (selfAdjoint A)) (τ : A →L[ℝ] ℝ) (htr : ∀ a b, τ (a * b) = τ (b * a))
    (o : List ι) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A), TowerLoopsNear A L N K r U →
      ∀ {k : ℕ}, k ≤ K → 3 ≤ towerSize L N (K - k) →
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
        (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
          Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + S₁ᵀ * S₁) Q₁ᵀ
        (-Q₁) 0 →
      ∀ (e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)))
        (e : ZMod (L ^ k * towerSize L P (K - k)) ≃+* ZMod (towerSize L P (K - 0)))
        (v : ι → ℤ), (∀ w, |v w| ≤ 1) →
      ∀ (i j : ((ι → ZMod (L ^ k)) × ι) ⊕ ι) (c c' : κ),
        R (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L P (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L P (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L P (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L P (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L P (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L P (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L P (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L P (K - k))) j) =
        R₁ (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1)
                x), f.2⟩, c) : levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨fun w ↦ (v w : ZMod (towerSize L N (K - k))), μ⟩, c) :
              levelCoordIndex ι κ L N (K - k))) i)
          (Sum.elim (fun f ↦ Sum.inl ((⟨fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k)
              (towerSize L N (K - k)) ι).symm (0, f.1) x), f.2⟩, c') :
                levelCoordIndex ι κ L N (K - 0)))
            (fun μ ↦ Sum.inr ((⟨0, μ⟩, c') : levelCoordIndex ι κ L N (K - k))) j) := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_towerHessianMatrix_add_towerSlice_torusReduce_apply
    (L := L) (κ := κ) b τ htr o
  obtain ⟨r₂, hr₂, H₂⟩ := exists_towerConstraint_gaussianStepMatrix_torusReduce_of_sub_mem
    (ι := ι) (L := L) b
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun {N P K} _ _ h U hU k hk hN Q hQ S hS R hR Q₁ hQ₁ S₁ hS₁
    R₁ hR₁ e₁ e v hv i j c c' ↦ ?_⟩
  have hU₁ : TowerLoopsNear A L N K r₁ U := fun n hn l t ht ↦
    (hU n hn l t ht).trans_le (min_le_left _ _)
  have hU₂ : TowerLoopsNear A L N K r₂ U := fun n hn l t ht ↦
    (hU n hn l t ht).trans_le (min_le_right _ _)
  have hπu : Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k))
      (fun w ↦ (v w : ZMod (towerSize L P (K - k)))) =
        fun w ↦ (v w : ZMod (towerSize L N (K - k))) := by
    funext w
    simp only [Abelian.torusReduce_apply, map_intCast]
  have hπ0 : Abelian.torusReduce ι (towerSize_dvd_towerSize h (K - k))
      (0 : ι → ZMod (towerSize L P (K - k))) = 0 := map_zero _
  have hv3 : ∀ w, v w = 0 ∨ v w = 1 ∨ v w = -1 := fun w ↦ by
    have := abs_le.1 (hv w)
    omega
  have hv1 : ∀ w, (v w : ZMod (towerSize L P (K - k))) ∈
      ({0, 1, -1} : Finset (ZMod (towerSize L P (K - k)))) := fun w ↦ by
    rcases hv3 w with h3 | h3 | h3 <;> simp [h3]
  have hv1' : ∀ w, (0 : ZMod (towerSize L P (K - k))) - (v w : ZMod (towerSize L P (K - k))) ∈
      ({0, 1, -1} : Finset (ZMod (towerSize L P (K - k)))) := fun w ↦ by
    rcases hv3 w with h3 | h3 | h3 <;> simp [h3]
  have hsite : ∀ (z : ι → ZMod (towerSize L P (K - k))) (r : ι → ZMod (L ^ k)),
      towerIndex L P K (K - k)
        (fun x ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm (z, r) x)) = z :=
    fun z r ↦ towerIndex_piBlockEquiv_symm hk e z r
  have hsite' : ∀ (z : ι → ZMod (towerSize L P (K - k))) (r : ι → ZMod (L ^ k)),
      towerIndex L P (K - 0) (K - k)
        (fun x ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm (z, r) x)) = z :=
    fun z r ↦ towerIndex_piBlockEquiv_symm hk e z r
  subst hR hR₁ hQ hQ₁
  rcases i with f | μ <;> rcases j with f' | μ'
  · have e1 : Abelian.torusReduce ι (towerSize_dvd_towerSize h K)
        (fun x ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm
          (fun w ↦ (v w : ZMod (towerSize L P (K - k))), f.1) x)) =
        fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
          (fun w ↦ (v w : ZMod (towerSize L N (K - k))), f.1) x) := by
      have := torusReduce_piBlockEquiv_symm h hk e₁ e
        (fun w ↦ (v w : ZMod (towerSize L P (K - k)))) f.1
      rw [hπu] at this
      exact this
    have e2 : Abelian.torusReduce ι (towerSize_dvd_towerSize h K)
        (fun x ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm (0, f'.1) x)) =
        fun x ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm (0, f'.1) x) := by
      have := torusReduce_piBlockEquiv_symm h hk e₁ e 0 f'.1
      rw [hπ0] at this
      exact this
    simp only [Sum.elim_inl, Matrix.fromBlocks_apply₁₁]
    rw [H₁ h U hU₁ hk hN S hS S₁ hS₁ _ _ (fun w ↦ ?_), e1, e2]
    rw [hsite, hsite]
    exact hv1' w
  · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₁₂, Matrix.transpose_apply]
    rw [H₂ h U hU₂ hk hN _ _ (fun w ↦ ?_), hπ0, torusReduce_piBlockEquiv_symm h hk e₁ e, hπu]
    rw [hsite']
    simpa using hv1 w
  · simp only [Sum.elim_inl, Sum.elim_inr, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    rw [H₂ h U hU₂ hk hN _ _ (fun w ↦ ?_), hπu, torusReduce_piBlockEquiv_symm h hk e₁ e, hπ0]
    rw [hsite']
    exact hv1' w
  · simp only [Sum.elim_inr, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

omit [DecidableEq κ] in
open scoped Matrix in
/-- **The saddle matrix in the coordinates of the entries, entrywise**: the matrix `E` of the
entries is diagonal in the links, so the entry of `E Σ Eᴴ` between `(l, p)` and `(l', p')` is
`∑_{c, c'} (b c)_p Σ((l, c), (l', c')) conj (b c')_{p'}`, at every side and every background. -/
theorem fromBlocks_entries_mul_map_mul_conjTranspose_apply {n : Type*}
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {M K k : ℕ} [NeZero M]
    (R : Matrix (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k))
      (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k)) ℝ) :
    ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L M (K - 0))) ι × (n × n))
      (y : levelCoordIndex ι κ L M (K - 0)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L M (K - k))) ι × (n × n))
      (y : levelCoordIndex ι κ L M (K - k)) ↦
      if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
    ∀ α β, (Matrix.fromBlocks E₀ 0 0 E₁ * R.map (algebraMap ℝ ℂ) *
        (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) α β =
      ∑ c : κ, ∑ c' : κ, (b c : Matrix n n ℂ) (Sum.elim Prod.snd Prod.snd α).1
          (Sum.elim Prod.snd Prod.snd α).2 *
        R.map (algebraMap ℝ ℂ) (Sum.map (fun x ↦ (x.1, c)) (fun x ↦ (x.1, c)) α)
          (Sum.map (fun x ↦ (x.1, c')) (fun x ↦ (x.1, c')) β) *
        star ((b c' : Matrix n n ℂ) (Sum.elim Prod.snd Prod.snd β).1
          (Sum.elim Prod.snd Prod.snd β).2) := by
  intro E₀ hE₀ E₁ hE₁ α β
  have hl : ∀ (X : Matrix (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k))
      (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k)) ℂ) y',
      (Matrix.fromBlocks E₀ 0 0 E₁ * X) α y' = ∑ c : κ, (b c : Matrix n n ℂ)
        (Sum.elim Prod.snd Prod.snd α).1 (Sum.elim Prod.snd Prod.snd α).2 *
          X (Sum.map (fun x ↦ (x.1, c)) (fun x ↦ (x.1, c)) α) y' := by
    intro X y'
    rcases α with ⟨l, p⟩ | ⟨l, p⟩ <;>
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, hE₀, hE₁,
        Matrix.of_apply, Fintype.sum_prod_type_right, ite_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  have hr : ∀ (Y : Matrix (LatticeLink (ι → ZMod (towerSize L M (K - 0))) ι × (n × n) ⊕
        LatticeLink (ι → ZMod (towerSize L M (K - k))) ι × (n × n))
      (levelCoordIndex ι κ L M (K - 0) ⊕ levelCoordIndex ι κ L M (K - k)) ℂ) y,
      (Y * (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) y β = ∑ c' : κ,
        Y y (Sum.map (fun x ↦ (x.1, c')) (fun x ↦ (x.1, c')) β) *
          star ((b c' : Matrix n n ℂ) (Sum.elim Prod.snd Prod.snd β).1
            (Sum.elim Prod.snd Prod.snd β).2) := by
    intro Y y
    rcases β with ⟨l, p⟩ | ⟨l, p⟩ <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, star_zero, mul_zero,
        Finset.sum_const_zero, add_zero, zero_add, hE₀, hE₁, Matrix.of_apply,
        Fintype.sum_prod_type_right, apply_ite (star : ℂ → ℂ), mul_ite, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr]
  rw [hr, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c' _ ↦ ?_
  rw [hl, Finset.sum_mul]

omit [Fintype ι] [LinearOrder ι] in
/-- **The class of a lift under a divisor**: for `m ∣ m'`, the class modulo `m` of the lift
`ZMod.torusLift x` of a site of `(ℤ/m')^ι` is the reduction of the site. -/
theorem toTorus_torusLift_of_dvd {m m' : ℕ} [NeZero m'] (h : m ∣ m') (x : ι → ZMod m') :
    MagneticKernel.toTorus m (ZMod.torusLift x) = Abelian.torusReduce ι h x := by
  funext a
  simp only [MagneticKernel.toTorus, ZMod.torusLift_apply, Abelian.torusReduce_apply,
    ZMod.castHom_apply, Int.cast_natCast, ZMod.cast_eq_val]

omit [Fintype ι] [LinearOrder ι] in
/-- **The phases of the chart at the two sides**: for `N ∣ P`, `k ≤ K` and an integral vector `v`,
the classes modulo `L^K N` of `L^k` times the lifts of the classes of `v` on the tori of the level
`K - k` over `(ℤ/P)^ι` and over `(ℤ/N)^ι` agree: both lifts are `v` modulo `L^{K-k} N`. -/
theorem toTorus_smul_torusLift_intCast_torusReduce {N P K k : ℕ} [NeZero N] [NeZero P]
    (h : N ∣ P) (hk : k ≤ K) (v : ι → ℤ) :
    MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) •
        ZMod.torusLift (fun a ↦ (v a : ZMod (towerSize L P (K - k))))) =
      MagneticKernel.toTorus (towerSize L N K) (((L ^ k : ℕ) : ℤ) •
        ZMod.torusLift (fun a ↦ (v a : ZMod (towerSize L N (K - k))))) := by
  funext a
  simp only [MagneticKernel.toTorus, Pi.smul_apply, smul_eq_mul, ZMod.torusLift_apply]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
  have h2 : towerSize L N K = L ^ k * towerSize L N (K - k) := by
    rw [towerSize_eq, towerSize_eq, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hk]
  have hP : ((towerSize L N (K - k) : ℕ) : ℤ) ∣
      v a - (((v a : ZMod (towerSize L P (K - k))).val : ℕ) : ℤ) := by
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub
      ((((v a : ZMod (towerSize L P (K - k))).val : ℕ) : ℤ)) (v a) (towerSize L P (K - k))).1
      (by simp)
    exact (Int.natCast_dvd_natCast.2 (towerSize_dvd_towerSize h (K - k))).trans h1
  have hN' : ((towerSize L N (K - k) : ℕ) : ℤ) ∣
      v a - (((v a : ZMod (towerSize L N (K - k))).val : ℕ) : ℤ) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ (v a) _).1 (by simp)
  have hd := dvd_sub hP hN'
  rw [sub_sub_sub_cancel_left] at hd
  rw [h2, Nat.cast_mul, ← mul_sub]
  exact mul_dvd_mul_left _ hd

open scoped Matrix Matrix.Norms.L2Operator in
/-- **(f2): the centred column of a charge sector block does not depend on the side**: there is
`r > 0` such that for `N ∣ P`, a background `U` of the finest torus over `(ℤ/N)^ι` whose loops of
every level are within `r` of `1`, a cyclic `τ`, `k ≤ K` with `3 ≤ L^{K-k} N` and the phase form
`-(q₀ s θ).flip` of the charge `q₀ = d p₀.1 - d p₀.2` quantized on the finest torus over
`(ℤ/N)^ι`, the centred column of the sector block of
`det_toSquareBlock_fromBlocks_curvatureBackground_eq_det_magneticPeriodize_valMinAbs` (the
column of the phased block of `E Σ Eᴴ` in the chart, unwrapped at the centred representatives) at
the pulled-back background over `(ℤ/P)^ι` equals the one at `U` over `(ℤ/N)^ι`: off the unit box
both vanish (`abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero`); on it the saddle entries
agree (`exists_fromBlocks_torusReduce_piBlockEquiv_symm`,
`fromBlocks_entries_mul_map_mul_conjTranspose_apply`) and so do the phases
(`MagneticKernel.IsTorusQuantized.phase_eq`, `toTorus_smul_torusLift_intCast_torusReduce`,
`toTorus_torusLift_of_dvd`, `torusReduce_levelEmbedN`). The loops premise and the quantization
are regime-dependent. -/
theorem exists_mapDomain_valMinAbs_blockChart_torusReduce
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (o : List ι) (d : n → ℝ)
    (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (s : ℝ) (p₀ : n × n) :
    ∃ r > 0, ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)),
      TowerLoopsNear (Matrix n n ℂ) L N K r U →
      ∀ {k : ℕ}, k ≤ K → 3 ≤ towerSize L N (K - k) →
      MagneticKernel.IsTorusQuantized (towerSize L N K) (-((d p₀.1 - d p₀.2) • (s • θ)).flip) →
      ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + S₁ᵀ * S₁) Q₁ᵀ
        (-Q₁) 0 →
      ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
        (y : levelCoordIndex ι κ L N (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
        (y : levelCoordIndex ι κ L N (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
      ∀ ρ₁, ρ₁ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
      ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
                LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
        (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
          Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L P (K - 0))) ι × (n × n))
        (y : levelCoordIndex ι κ L P (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L P (K - k))) ι × (n × n))
        (y : levelCoordIndex ι κ L P (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ e : ZMod (L ^ k * towerSize L P (K - k)) ≃+* ZMod (towerSize L P (K - 0)),
      ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L P K (K - k) 0)) g.1) →
      ∀ x, x = (fun α : (ι → ZMod (towerSize L P (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L P (K - 0))) ι × (n × n) ⊕
                LatticeLink (ι → ZMod (towerSize L P (K - k))) ι × (n × n)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L P (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks F₀ 0 0 F₁ * R.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x α) (x β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L P (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j)) =
        Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j)) := by
  obtain ⟨r, hr, H⟩ := exists_fromBlocks_torusReduce_piBlockEquiv_symm (L := L) (κ := κ) b τ hτ o
  refine ⟨r, hr, fun {N P K} _ _ h U hU k hk hN hq Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁
    x₁ hx₁ X₁ hX₁ Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e ρ hρ x hx X hX ↦ ?_⟩
  have hP : 3 ≤ towerSize L P (K - k) :=
    hN.trans (Nat.le_of_dvd (NeZero.pos _) (towerSize_dvd_towerSize h (K - k)))
  have hinj : ∀ {M : ℕ}, Function.Injective (fun (u : ι → ZMod M) (a : ι) ↦ (u a).valMinAbs) := by
    intro M u u' hu
    exact funext fun a ↦ ZMod.valMinAbs_inj.1 (congrFun hu a)
  refine Finsupp.ext fun v ↦ ?_
  by_cases hv : ∀ a, |v a| ≤ 1
  · have hval : ∀ {M : ℕ}, 3 ≤ M → (fun a ↦ ((v a : ZMod M)).valMinAbs) = v := by
      intro M hM
      have : NeZero M := ⟨by omega⟩
      funext a
      have h1 := abs_le.1 (hv a)
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
    have key : ∀ {M : ℕ}, 3 ≤ M → ∀ g : (ι → ZMod M) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
        (Finsupp.mapDomain (fun (u : ι → ZMod M) (a : ι) ↦ (u a).valMinAbs) g) v =
          g (fun a ↦ (v a : ZMod M)) := by
      intro M hM g
      conv_lhs => rw [← hval hM]
      exact Finsupp.mapDomain_apply_of_injective hinj g _
    have hρ' : ∀ g, MagneticKernel.toTorus (towerSize L N K) (ρ₁ g) =
        MagneticKernel.toTorus (towerSize L N K) (ρ g) := by
      intro g
      rw [hρ₁, hρ]
      rcases g with ⟨f | μ, p⟩
      · rfl
      · simp only [Sum.elim_inr]
        rw [MagneticKernel.toTorus_torusLift,
          toTorus_torusLift_of_dvd (towerSize_dvd_towerSize h K),
          torusReduce_levelEmbedN h (Nat.sub_le K k), map_zero]
    rw [key hP, key hN, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm]
    ext i j
    rw [hX, hX₁]
    simp only [Matrix.of_apply]
    congr 1
    · congr 1
      · congr 1
        exact hq.phase_eq (hρ' i) (toTorus_smul_torusLift_intCast_torusReduce h hk v).symm
      · rw [fromBlocks_entries_mul_map_mul_conjTranspose_apply b R F₀ hF₀ F₁ hF₁,
          fromBlocks_entries_mul_map_mul_conjTranspose_apply b R₁ E₀ hE₀ E₁ hE₁]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
        rcases i with ⟨g, p⟩
        rcases j with ⟨g', p'⟩
        have hR' := H h U hU hk hN Q hQ S hS R hR Q₁ hQ₁ S₁ hS₁ R₁ hR₁ e₁ e v hv g g' c c'
        rcases g with f | μ <;> rcases g' with f' | μ' <;>
          simp only [hx, hx₁, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
            Matrix.map_apply] at hR' ⊢ <;> rw [hR']
    · rw [ZMod.torusLift_zero, ZMod.torusLift_zero]
      exact hq.phase_eq (hρ' j) rfl
  · have hb := abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero b hτ
      (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) o hk d θ s p₀
      Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e ρ hρ x hx X hX v
    have hb₁ := abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero b hτ U o hk d θ s p₀
      Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁ v
    rw [not_not.1 (mt hb hv), not_not.1 (mt hb₁ hv)]


open scoped Matrix Matrix.Norms.L2Operator in
/-- **(f2) with one radius for all the phase data**:
`exists_mapDomain_valMinAbs_blockChart_torusReduce` with the radius `r` chosen before the charges
`d`, the phase form `θ`, the flux `s` and the pair `p₀` (the proof never uses them to choose `r`):
for `N ∣ P`, loops of every level within `r` of `1`, a cyclic `τ`, `k ≤ K` with `3 ≤ L^{K-k} N`
and the phase form of the charge quantized on the finest torus over `(ℤ/N)^ι`, the centred column
of the charge sector block at the pulled-back background over `(ℤ/P)^ι` equals the one at `U`.
The joint example at nonflat data, where the flux depends on the side, is
`exists_diagonal_nonflat_mapDomain_valMinAbs_blockChart_eq` (`CurvatureTowerMagneticWitness`).
The loops premise and the quantization are regime-dependent. -/
theorem exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform
    {n : Type*} [Fintype n] [DecidableEq n]
    (b : Module.Basis κ ℝ (selfAdjoint (Matrix n n ℂ))) {τ : Matrix n n ℂ →L[ℝ] ℝ}
    (hτ : ∀ x y, τ (x * y) = τ (y * x)) (o : List ι) :
    ∃ r > 0, ∀ (d : n → ℝ) (θ : (ι → ℤ) →+ (ι → ℤ) →+ ℝ) (s : ℝ) (p₀ : n × n),
      ∀ {N P K : ℕ} [NeZero N] [NeZero P] (h : N ∣ P)
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)),
      TowerLoopsNear (Matrix n n ℂ) L N K r U →
      ∀ {k : ℕ}, k ≤ K → 3 ≤ towerSize L N (K - k) →
      MagneticKernel.IsTorusQuantized (towerSize L N K) (-((d p₀.1 - d p₀.2) • (s • θ)).flip) →
      ∀ Q₁, Q₁ = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) k →
      ∀ S₁, S₁ = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L N (K - j))
        (gaussianStepMatrix b U) (levelAxialSlice ι κ L N K o k 0)
        (fun j ↦ levelAxialSlice ι κ L N K o k (j + 1)) k →
      ∀ R₁, R₁ = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ U k 0 + S₁ᵀ * S₁) Q₁ᵀ
        (-Q₁) 0 →
      ∀ E₀, E₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n))
        (y : levelCoordIndex ι κ L N (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ E₁, E₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n))
        (y : levelCoordIndex ι κ L N (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ e₁ : ZMod (L ^ k * towerSize L N (K - k)) ≃+* ZMod (towerSize L N (K - 0)),
      ∀ ρ₁, ρ₁ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L N K (K - k) 0)) g.1) →
      ∀ x₁, x₁ = (fun α : (ι → ZMod (towerSize L N (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e₁ ((ZMod.piBlockEquiv (L ^ k) (towerSize L N (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L N (K - 0))) ι × (n × n) ⊕
                LatticeLink (ι → ZMod (towerSize L N (K - k))) ι × (n × n)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X₁, X₁ = (Matrix.of fun (α β : (ι → ZMod (towerSize L N (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks E₀ 0 0 E₁ * R₁.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks E₀ 0 0 E₁)ᴴ) (x₁ α) (x₁ β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ₁ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      ∀ Q, Q = Matrix.towerConstraint (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩)) k →
      ∀ S, S = Matrix.towerSlice (Y := fun j ↦ levelCoordIndex ι κ L P (K - j))
        (gaussianStepMatrix b
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩))
        (levelAxialSlice ι κ L P K o k 0) (fun j ↦ levelAxialSlice ι κ L P K o k (j + 1)) k →
      ∀ R, R = Matrix.fromBlocks (towerHessianMatrix b τ Finset.univ
          (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) k 0 +
          Sᵀ * S) Qᵀ (-Q) 0 →
      ∀ F₀, F₀ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L P (K - 0))) ι × (n × n))
        (y : levelCoordIndex ι κ L P (K - 0)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ F₁, F₁ = (Matrix.of fun (x : LatticeLink (ι → ZMod (towerSize L P (K - k))) ι × (n × n))
        (y : levelCoordIndex ι κ L P (K - k)) ↦
        if x.1 = y.1 then (b y.2 : Matrix n n ℂ) x.2.1 x.2.2 else 0) →
      ∀ e : ZMod (L ^ k * towerSize L P (K - k)) ≃+* ZMod (towerSize L P (K - 0)),
      ∀ ρ, ρ = (fun g : (((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2} ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦ ZMod.torusLift f.1)
          (fun _ : ι ↦ ZMod.torusLift (levelEmbedN L P K (K - k) 0)) g.1) →
      ∀ x, x = (fun α : (ι → ZMod (towerSize L P (K - k))) × ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
          {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ↦
        Sum.elim (fun f : (ι → ZMod (L ^ k)) × ι ↦
            (Sum.inl (⟨fun a ↦ e ((ZMod.piBlockEquiv (L ^ k) (towerSize L P (K - k)) ι).symm
              (α.1, f.1) a), f.2⟩, α.2.2.1) :
              LatticeLink (ι → ZMod (towerSize L P (K - 0))) ι × (n × n) ⊕
                LatticeLink (ι → ZMod (towerSize L P (K - k))) ι × (n × n)))
          (fun μ : ι ↦ Sum.inr (⟨α.1, μ⟩, α.2.2.1)) α.2.1) →
      ∀ X, X = (Matrix.of fun (α β : (ι → ZMod (towerSize L P (K - k))) ×
            ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) × {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2})) ↦
          (MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ α.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift α.1))⁻¹ *
          (Matrix.fromBlocks F₀ 0 0 F₁ * R.map (algebraMap ℝ ℂ) *
            (Matrix.fromBlocks F₀ 0 0 F₁)ᴴ) (x α) (x β) *
          MagneticKernel.phase (-((d p₀.1 - d p₀.2) • (s • θ)).flip) (ρ β.2)
            (((L ^ k : ℕ) : ℤ) • ZMod.torusLift β.1)) →
      Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L P (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X (u, i) (0, j)) =
        Finsupp.mapDomain (fun (u : ι → ZMod (towerSize L N (K - k))) (a : ι) ↦ (u a).valMinAbs)
          (Finsupp.equivFunOnFinite.symm fun u ↦ Matrix.of fun i j ↦ X₁ (u, i) (0, j)) := by
  obtain ⟨r, hr, H⟩ := exists_fromBlocks_torusReduce_piBlockEquiv_symm (L := L) (κ := κ) b τ hτ o
  refine ⟨r, hr, fun d θ s p₀ {N P K} _ _ h U hU k hk hN hq Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁
    ρ₁ hρ₁
    x₁ hx₁ X₁ hX₁ Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e ρ hρ x hx X hX ↦ ?_⟩
  have hP : 3 ≤ towerSize L P (K - k) :=
    hN.trans (Nat.le_of_dvd (NeZero.pos _) (towerSize_dvd_towerSize h (K - k)))
  have hinj : ∀ {M : ℕ}, Function.Injective (fun (u : ι → ZMod M) (a : ι) ↦ (u a).valMinAbs) := by
    intro M u u' hu
    exact funext fun a ↦ ZMod.valMinAbs_inj.1 (congrFun hu a)
  refine Finsupp.ext fun v ↦ ?_
  by_cases hv : ∀ a, |v a| ≤ 1
  · have hval : ∀ {M : ℕ}, 3 ≤ M → (fun a ↦ ((v a : ZMod M)).valMinAbs) = v := by
      intro M hM
      have : NeZero M := ⟨by omega⟩
      funext a
      have h1 := abs_le.1 (hv a)
      exact (ZMod.valMinAbs_spec _ _).2 ⟨rfl, by omega, by omega⟩
    have key : ∀ {M : ℕ}, 3 ≤ M → ∀ g : (ι → ZMod M) →₀ Matrix ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ((((ι → ZMod (L ^ k)) × ι) ⊕ ι) ×
        {p : n × n // d p.1 - d p.2 = d p₀.1 - d p₀.2}) ℂ,
        (Finsupp.mapDomain (fun (u : ι → ZMod M) (a : ι) ↦ (u a).valMinAbs) g) v =
          g (fun a ↦ (v a : ZMod M)) := by
      intro M hM g
      conv_lhs => rw [← hval hM]
      exact Finsupp.mapDomain_apply_of_injective hinj g _
    have hρ' : ∀ g, MagneticKernel.toTorus (towerSize L N K) (ρ₁ g) =
        MagneticKernel.toTorus (towerSize L N K) (ρ g) := by
      intro g
      rw [hρ₁, hρ]
      rcases g with ⟨f | μ, p⟩
      · rfl
      · simp only [Sum.elim_inr]
        rw [MagneticKernel.toTorus_torusLift,
          toTorus_torusLift_of_dvd (towerSize_dvd_towerSize h K),
          torusReduce_levelEmbedN h (Nat.sub_le K k), map_zero]
    rw [key hP, key hN, Finsupp.coe_equivFunOnFinite_symm, Finsupp.coe_equivFunOnFinite_symm]
    ext i j
    rw [hX, hX₁]
    simp only [Matrix.of_apply]
    congr 1
    · congr 1
      · congr 1
        exact hq.phase_eq (hρ' i) (toTorus_smul_torusLift_intCast_torusReduce h hk v).symm
      · rw [fromBlocks_entries_mul_map_mul_conjTranspose_apply b R F₀ hF₀ F₁ hF₁,
          fromBlocks_entries_mul_map_mul_conjTranspose_apply b R₁ E₀ hE₀ E₁ hE₁]
        refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ ?_
        rcases i with ⟨g, p⟩
        rcases j with ⟨g', p'⟩
        have hR' := H h U hU hk hN Q hQ S hS R hR Q₁ hQ₁ S₁ hS₁ R₁ hR₁ e₁ e v hv g g' c c'
        rcases g with f | μ <;> rcases g' with f' | μ' <;>
          simp only [hx, hx₁, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr,
            Matrix.map_apply] at hR' ⊢ <;> rw [hR']
    · rw [ZMod.torusLift_zero, ZMod.torusLift_zero]
      exact hq.phase_eq (hρ' j) rfl
  · have hb := abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero b hτ
      (fun l ↦ U ⟨Abelian.torusReduce ι (towerSize_dvd_towerSize h K) l.site, l.dir⟩) o hk d θ s p₀
      Q hQ S hS R hR F₀ hF₀ F₁ hF₁ e ρ hρ x hx X hX v
    have hb₁ := abs_le_one_of_mapDomain_valMinAbs_blockChart_ne_zero b hτ U o hk d θ s p₀
      Q₁ hQ₁ S₁ hS₁ R₁ hR₁ E₀ hE₀ E₁ hE₁ e₁ ρ₁ hρ₁ x₁ hx₁ X₁ hX₁ v
    rw [not_not.1 (mt hb hv), not_not.1 (mt hb₁ hv)]

/-- The statement of `exists_mapDomain_valMinAbs_blockChart_torusReduce` follows from
`exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform`. -/
example : type_of% @exists_mapDomain_valMinAbs_blockChart_torusReduce := by
  intro ι κ _ _ _ _ L _ n _ _ b τ hτ o d θ s p₀
  exact (exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform (κ := κ) (L := L) b hτ o).imp
    fun _ h ↦ ⟨h.1, h.2 d θ s p₀⟩

end LatticeGauge

/-! ### Axiom guards -/

/-- info:
'LatticeGauge.sum_filter_levelBasis_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_filter_levelBasis_torusReduce

/-- info:
'LatticeGauge.exists_stepAverageDeriv_levelCast_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_stepAverageDeriv_levelCast_comp_torusReduce

/-- info:
'LatticeGauge.exists_sum_filter_gaussianStepMatrix_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sum_filter_gaussianStepMatrix_torusReduce

/-- info:
'LatticeGauge.exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sum_filter_towerConstraint_gaussianStepMatrix_torusReduce

/-- info:
'LatticeGauge.eq_of_torusReduce_eq_of_towerIndex_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_of_torusReduce_eq_of_towerIndex_mem

/-- info:
'LatticeGauge.exists_towerConstraint_gaussianStepMatrix_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerConstraint_gaussianStepMatrix_torusReduce

/-- info:
'LatticeGauge.torusReduce_add_levelShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusReduce_add_levelShift

/-- info:
'LatticeGauge.existsUnique_add_levelShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.existsUnique_add_levelShift

/-- info:
'LatticeGauge.torusReduce_levelEmbedN' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusReduce_levelEmbedN

/-- info:
'LatticeGauge.levelAxialLink_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.levelAxialLink_torusReduce

/-- info:
'LatticeGauge.eq_of_torusReduce_eq_of_towerIndex_eq' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_of_torusReduce_eq_of_towerIndex_eq

/-- info:
'LatticeGauge.torusReduce_mem_towerRoots_iff' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusReduce_mem_towerRoots_iff

/-- info:
'LatticeGauge.card_filter_torusReduce_eq' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.card_filter_torusReduce_eq

/-- info:
'LatticeGauge.sum_towerDepthSites_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_towerDepthSites_torusReduce

/-- info:
'LatticeGauge.sum_filter_levelAxialSlice_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_filter_levelAxialSlice_torusReduce

/-- info:
'LatticeGauge.sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_filter_sum_filter_transpose_levelAxialSlice_mul_self_torusReduce

/-- info:
'LatticeGauge.plaquetteAction_comp_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.plaquetteAction_comp_torusReduce

/-- info:
'LatticeGauge.fderiv_fderiv_plaquetteAction_twistField_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fderiv_fderiv_plaquetteAction_twistField_torusReduce

/-- info:
'LatticeGauge.sum_filter_sum_filter_towerHessianMatrix_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.sum_filter_sum_filter_towerHessianMatrix_torusReduce

/-- info:
'LatticeGauge.exists_sum_filter_sum_filter_towerHessianMatrix_add_slice_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_sum_filter_sum_filter_towerHessianMatrix_add_slice_torusReduce

/-- info:
'LatticeGauge.towerHessianMatrix_add_towerSlice_torusReduce_add_levelShift' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerHessianMatrix_add_towerSlice_torusReduce_add_levelShift

/-- info:
'LatticeGauge.exists_isWeightedImage_towerHessianMatrix_add_towerSlice_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_isWeightedImage_towerHessianMatrix_add_towerSlice_torusReduce

/-- info:
'LatticeGauge.towerIndex_sub_mem_of_towerHessianMatrix_add_towerSlice_ne_zero' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerIndex_sub_mem_of_towerHessianMatrix_add_towerSlice_ne_zero

/-- info:
'LatticeGauge.eq_of_torusReduce_eq_of_towerIndex_sub_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.eq_of_torusReduce_eq_of_towerIndex_sub_mem

/-- info:
'LatticeGauge.exists_towerHessianMatrix_add_towerSlice_torusReduce_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerHessianMatrix_add_towerSlice_torusReduce_apply

/-- info:
'LatticeGauge.exists_towerConstraint_gaussianStepMatrix_torusReduce_of_sub_mem' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_towerConstraint_gaussianStepMatrix_torusReduce_of_sub_mem

/-- info:
'LatticeGauge.torusReduce_piBlockEquiv_symm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.torusReduce_piBlockEquiv_symm

/-- info:
'LatticeGauge.exists_fromBlocks_torusReduce_piBlockEquiv_symm' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_fromBlocks_torusReduce_piBlockEquiv_symm

/-- info:
'LatticeGauge.fromBlocks_entries_mul_map_mul_conjTranspose_apply' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.fromBlocks_entries_mul_map_mul_conjTranspose_apply

/-- info:
'LatticeGauge.toTorus_torusLift_of_dvd' depends on
axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toTorus_torusLift_of_dvd

/-- info:
'LatticeGauge.toTorus_smul_torusLift_intCast_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.toTorus_smul_torusLift_intCast_torusReduce

/-- info:
'LatticeGauge.exists_mapDomain_valMinAbs_blockChart_torusReduce' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mapDomain_valMinAbs_blockChart_torusReduce

/-- info:
'LatticeGauge.exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_mapDomain_valMinAbs_blockChart_torusReduce_uniform
