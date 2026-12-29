/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandau
public import GibbsMeasure.Model.LatticeGauge.MultiscaleCover

/-!
# The straight-line averages and their Landau minimiser under finite torus covers

For `N ∣ P` the reduction `(ℤ/L P)^ι → (ℤ/L N)^ι` of the fine tori and the reduction
`(ℤ/P)^ι → (ℤ/N)^ι` of the coarse tori (`torusReduce`) form a cover. The straight-line average
`torusLineAverage` and the scalar block average `torusSiteAverage` of `LineLandau` commute with the
pullback along the cover and with the fibre sum (the pushforward, the adjoint of the pullback),
and so do their `k`-fold composites `iterLineAverage`, `iterSiteAverage` along the two towers
`towerSize L N k ∣ towerSize L P k` (`towerSize_dvd_towerSize`). This is the statement "the finite
rows of `Q_j`, `Q_jᵀ` commute with pullback" of QED3.tex 31a47c5 l.6360–6361 for the straight-line
averages of l.4300–4320, at every `N ∣ P` (the print takes `P = J N`, `J` odd). With the fibre
sums of the curl, the gradient and the divergence, the Euler system of the Landau minimiser
`lineLandauMinimizer` (`eq_lineLandauMinimizer_iff_forall`) pulls back, so the minimiser `H_k`
commutes with the pullback: eq:photon-exact-cover-consistency (l.6349–6355) at `O = H_k^ph`.

* `torusLineAverage_comp_torusReduce`, `torusSiteAverage_comp_torusReduce`: the pullback;
* `sum_filter_torusReduce_eq_torusBlockCenter`: the sites above the centre of a block are the
  centres of the blocks above it;
* `torusLineAverage_fiberSum`, `torusSiteAverage_fiberSum`: the fibre sum;
* `iterLineAverage_comp_torusReduce`, `iterSiteAverage_comp_torusReduce`,
  `iterLineAverage_fiberSum`, `iterSiteAverage_fiberSum`: the same along the towers;
* `divergence_comp_map`, `gradient_fiberSum`, `divergence_fiberSum`: the gradient and the
  divergence along a group hom matching the unit steps;
* `lineLandauMinimizer_comp_torusReduce`: `H_k (B ∘ π) = (H_k B) ∘ π_k`.

## References

* QED3.tex 31a47c5: l.4300–4366 (the averages and the minimiser), l.6335–6363
  (subsec:photon-cover-consistency).
-/

@[expose] public section

open Finset

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N P : ℕ} [NeZero L] [NeZero N] [NeZero P]

/-! ### One block step -/

/-- The reduction maps the offsets `∑_ν n_ν e_ν` from the block centres to the same offsets. -/
theorem torusReduce_sum_zsmul_single {m n : ℕ} (h : m ∣ n) (o : ι → ℤ) :
    torusReduce ι h (∑ ν, o ν • Pi.single ν (1 : ZMod n)) = ∑ ν, o ν • Pi.single ν 1 := by
  simp only [map_sum, map_zsmul, torusReduce_single]

omit [NeZero L] [NeZero N] in
/-- **The straight-line average commutes with the pullback**: for `N ∣ P`, the average on
`(ℤ/L P)^ι` of a field pulled back from `(ℤ/L N)^ι` is the pullback of its average. -/
theorem torusLineAverage_comp_torusReduce (h : N ∣ P) (A : LatticeLink (ι → ZMod (L * N)) ι → ℝ) :
    torusLineAverage L P (fun l ↦ A ⟨torusReduce ι (mul_dvd_mul_left L h) l.site, l.dir⟩) =
      fun c ↦ torusLineAverage L N A ⟨torusReduce ι h c.site, c.dir⟩ := by
  funext c
  simp only [torusLineAverage_apply,
    pathSum_comp_map (fun μ ↦ torusReduce_single (mul_dvd_mul_left L h) μ), map_add,
    torusReduce_sum_zsmul_single, torusReduce_torusBlockCenter h]

omit [NeZero L] [NeZero N] in
/-- **The scalar block average commutes with the pullback.** -/
theorem torusSiteAverage_comp_torusReduce (h : N ∣ P) (χ : (ι → ZMod (L * N)) → ℝ) :
    torusSiteAverage L P (χ ∘ torusReduce ι (mul_dvd_mul_left L h)) =
      torusSiteAverage L N χ ∘ torusReduce ι h := by
  funext z
  simp only [torusSiteAverage_apply, Function.comp_apply, map_add, torusReduce_sum_zsmul_single,
    torusReduce_torusBlockCenter h]

/-- **The fibre of a block centre**: for `N ∣ P`, the sites of `(ℤ/L P)^ι` above the centre of the
block `z` of `(ℤ/L N)^ι` are the centres of the blocks of `(ℤ/P)^ι` above `z`. -/
theorem sum_filter_torusReduce_eq_torusBlockCenter {M : Type*} [AddCommMonoid M] (h : N ∣ P)
    (G : (ι → ZMod (L * P)) → M) (z : ι → ZMod N) :
    ∑ x ∈ univ.filter (fun x ↦ torusReduce ι (mul_dvd_mul_left L h) x = torusBlockCenter L N z),
      G x = ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = z), G (torusBlockCenter L P z') := by
  symm
  refine sum_nbij' (torusBlockCenter L P) (torusBlockIndex L P) (fun z' hz' ↦ ?_)
    (fun x hx ↦ ?_) (fun z' _ ↦ torusBlockIndex_torusBlockCenter z') (fun x hx ↦ ?_)
    (fun _ _ ↦ rfl)
  · simp only [mem_filter, mem_univ, true_and] at hz' ⊢
    rw [torusReduce_torusBlockCenter h, hz']
  · simp only [mem_filter, mem_univ, true_and] at hx ⊢
    have hc := eq_torusBlockCenter_of_torusReduce_eq h hx
    rw [hc, torusReduce_torusBlockCenter h] at hx
    have := congrArg (torusBlockIndex L N) hx
    rwa [torusBlockIndex_torusBlockCenter, torusBlockIndex_torusBlockCenter] at this
  · exact (eq_torusBlockCenter_of_torusReduce_eq h (mem_filter.1 hx).2).symm

/-- **The straight-line average of a fibre sum is the fibre sum of the averages**: for `N ∣ P`,
the average on `(ℤ/L N)^ι` of the fibre sum `π_* w` of a field `w` on `(ℤ/L P)^ι` is the sum of the
averages of `w` on the blocks of `(ℤ/P)^ι` above the coarse link. -/
theorem torusLineAverage_fiberSum (h : N ∣ P) (w : LatticeLink (ι → ZMod (L * P)) ι → ℝ)
    (c : LatticeLink (ι → ZMod N) ι) :
    torusLineAverage L N (fun l ↦ ∑ x' ∈ univ.filter
      (fun x' ↦ torusReduce ι (mul_dvd_mul_left L h) x' = l.site), w ⟨x', l.dir⟩) c =
      ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = c.site),
        torusLineAverage L P w ⟨z', c.dir⟩ := by
  simp only [torusLineAverage_apply]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum, pathSum_fiberSum (fun μ ↦ torusReduce_single (mul_dvd_mul_left L h) μ)]
  congr 1
  rw [← torusReduce_sum_zsmul_single (mul_dvd_mul_left L h) n,
    sum_filter_map_eq_add (φ := torusReduce ι (mul_dvd_mul_left L h)),
    sum_filter_torusReduce_eq_torusBlockCenter h]

/-- **The scalar block average of a fibre sum is the fibre sum of the averages.** -/
theorem torusSiteAverage_fiberSum (h : N ∣ P) (χ : (ι → ZMod (L * P)) → ℝ) (z : ι → ZMod N) :
    torusSiteAverage L N (fun x ↦ ∑ x' ∈ univ.filter
      (fun x' ↦ torusReduce ι (mul_dvd_mul_left L h) x' = x), χ x') z =
      ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = z), torusSiteAverage L P χ z' := by
  simp only [torusSiteAverage_apply]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [← mul_sum]
  congr 1
  rw [← torusReduce_sum_zsmul_single (mul_dvd_mul_left L h) n,
    sum_filter_map_eq_add (φ := torusReduce ι (mul_dvd_mul_left L h)),
    sum_filter_torusReduce_eq_torusBlockCenter h]

/-! ### The towers -/

omit [NeZero N] in
/-- **`Q_k` commutes with the pullback along the towers**: `Q_k (A ∘ π_k) = (Q_k A) ∘ π_0`. -/
theorem iterLineAverage_comp_torusReduce (h : N ∣ P) (k : ℕ)
    (A : LatticeLink (ι → ZMod (towerSize L N k)) ι → ℝ) :
    iterLineAverage L P k
        (fun l ↦ A ⟨torusReduce ι (towerSize_dvd_towerSize h k) l.site, l.dir⟩) =
      fun c ↦ iterLineAverage L N k A ⟨torusReduce ι h c.site, c.dir⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := torusLineAverage_comp_torusReduce (L := L) (towerSize_dvd_towerSize h k) A
    exact (congrArg (iterLineAverage L P k) e).trans (ih _)

omit [NeZero N] in
/-- **The scalar `Q_k` commutes with the pullback along the towers.** -/
theorem iterSiteAverage_comp_torusReduce (h : N ∣ P) (k : ℕ)
    (χ : (ι → ZMod (towerSize L N k)) → ℝ) :
    iterSiteAverage L P k (χ ∘ torusReduce ι (towerSize_dvd_towerSize h k)) =
      iterSiteAverage L N k χ ∘ torusReduce ι h := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have e := torusSiteAverage_comp_torusReduce (L := L) (towerSize_dvd_towerSize h k) χ
    exact (congrArg (iterSiteAverage L P k) e).trans (ih _)

/-- **`Q_k` commutes with the fibre sum along the towers**: `Q_k (π_{k,*} w) = π_{0,*} (Q_k w)`. -/
theorem iterLineAverage_fiberSum (h : N ∣ P) (k : ℕ)
    (w : LatticeLink (ι → ZMod (towerSize L P k)) ι → ℝ) (c : LatticeLink (ι → ZMod N) ι) :
    iterLineAverage L N k (fun l ↦ ∑ x' ∈ univ.filter
      (fun x' ↦ torusReduce ι (towerSize_dvd_towerSize h k) x' = l.site), w ⟨x', l.dir⟩) c =
      ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = c.site),
        iterLineAverage L P k w ⟨z', c.dir⟩ := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
    have e := funext (torusLineAverage_fiberSum (L := L) (towerSize_dvd_towerSize h k) w)
    exact (congrArg (fun F ↦ iterLineAverage L N k F c) e).trans (ih _ c)

/-- **The scalar `Q_k` commutes with the fibre sum along the towers.** -/
theorem iterSiteAverage_fiberSum (h : N ∣ P) (k : ℕ) (χ : (ι → ZMod (towerSize L P k)) → ℝ)
    (z : ι → ZMod N) :
    iterSiteAverage L N k (fun x ↦ ∑ x' ∈ univ.filter
      (fun x' ↦ torusReduce ι (towerSize_dvd_towerSize h k) x' = x), χ x') z =
      ∑ z' ∈ univ.filter (fun z' ↦ torusReduce ι h z' = z), iterSiteAverage L P k χ z' := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    have e := funext (torusSiteAverage_fiberSum (L := L) (towerSize_dvd_towerSize h k) χ)
    exact (congrArg (fun F ↦ iterSiteAverage L N k F z) e).trans (ih _ z)

/-! ### The gradient and the divergence along a group hom -/

section Map

variable {X X' : Type*} [AddCommGroup X] [AddCommGroup X'] {e : ι → X} {e' : ι → X'}
  {φ : X' →+ X}

omit [LinearOrder ι] in
/-- **The divergence of a pulled-back field** is the divergence of the field at the image site. -/
theorem divergence_comp_map (he : ∀ μ, φ (e' μ) = e μ) (A : LatticeLink X ι → ℝ) (x : X') :
    divergence e' (fun l ↦ A ⟨φ l.site, l.dir⟩) x = divergence e A (φ x) := by
  simp only [divergence_apply, map_sub, he]

omit [Fintype ι] [LinearOrder ι] in
/-- **The gradient of a fibre sum** is the fibre sum of the gradients. -/
theorem gradient_fiberSum [Fintype X'] [DecidableEq X] (he : ∀ μ, φ (e' μ) = e μ)
    (χ : X' → ℝ) :
    gradient e (fun x ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = x), χ x') =
      fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), gradient e' χ ⟨x', l.dir⟩ := by
  funext l
  simp only [gradient_apply, LatticeLink.target, sum_sub_distrib]
  congr 1
  have hp := sum_filter_map_eq_add (φ := φ) χ l.site (e' l.dir)
  rw [he] at hp
  exact hp

omit [LinearOrder ι] in
/-- **The divergence of a fibre sum** is the fibre sum of the divergences. -/
theorem divergence_fiberSum [Fintype X'] [DecidableEq X] (he : ∀ μ, φ (e' μ) = e μ)
    (A : LatticeLink X' ι → ℝ) (x : X) :
    divergence e (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦ φ x' = l.site), A ⟨x', l.dir⟩) x =
      ∑ x' ∈ univ.filter (fun x' ↦ φ x' = x), divergence e' A x' := by
  simp only [divergence_apply]
  rw [sum_comm]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_sub_distrib]
  congr 1
  have hm := sum_filter_map_eq_add (φ := φ) (fun x' ↦ A ⟨x', μ⟩) x (-e' μ)
  simp only [map_neg, he, ← sub_eq_add_neg] at hm
  exact hm

end Map

/-! ### The Landau minimiser -/

/-- **The Landau minimiser commutes with the pullback along a cover of the tori** (QED3.tex
31a47c5 eq:photon-exact-cover-consistency l.6349–6355 at `O = H_k^ph`, proved at l.6360–6363 by
pulling back the Euler system eq:photon-minimizer-Euler l.4360–4366 and uniqueness): for
`N ∣ P`, `H_k` on the tower over `(ℤ/P)^ι` of the pullback of a coarse field `B` on `(ℤ/N)^ι` is
the pullback of `H_k B` along the reduction `(ℤ/L^k P)^ι → (ℤ/L^k N)^ι`. WEAKER THAN THE PRINT:
only `H_k^ph` of the list `H_k^ph, Δ_k, C, Δ̃_k, (Δ̃_k + x)⁻¹, C_k^{1/2}, Sq_k` and not the axial
minimiser of eq:photon-minimizer-cover-consistency (l.6356–6358). STRONGER: every `N ∣ P` (the
print takes `P = J N` with `J` odd) and every finite ordered set of directions. Proof: the
pullback satisfies the Euler system on the cover (`eq_lineLandauMinimizer_iff_forall`): `Q_k`
commutes with the pullback, and the orthogonality conditions on the cover reduce to those on the
smaller torus through the fibre sum, which commutes with `Q_k`, the curl, the gradient and the
divergence. -/
theorem lineLandauMinimizer_comp_torusReduce (h : N ∣ P) (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L P k (fun c ↦ B ⟨torusReduce ι h c.site, c.dir⟩) =
      fun l ↦ lineLandauMinimizer L N k B
        ⟨torusReduce ι (towerSize_dvd_towerSize h k) l.site, l.dir⟩ := by
  have he : ∀ μ, torusReduce ι (towerSize_dvd_towerSize h k)
      (Pi.single μ (1 : ZMod (towerSize L P k))) = Pi.single μ 1 :=
    fun μ ↦ torusReduce_single _ μ
  obtain ⟨-, horth, hgauge⟩ :=
    (eq_lineLandauMinimizer_iff_forall (L := L) k B (lineLandauMinimizer L N k B)).1 rfl
  symm
  refine (eq_lineLandauMinimizer_iff_forall k _ _).2 ⟨?_, fun A' hA' ↦ ?_, ?_⟩
  · rw [iterLineAverage_comp_torusReduce h k, iterLineAverage_lineLandauMinimizer]
  · have hz : iterLineAverage L N k (fun l ↦ ∑ x' ∈ univ.filter (fun x' ↦
        torusReduce ι (towerSize_dvd_towerSize h k) x' = l.site), A' ⟨x', l.dir⟩) = 0 := by
      funext c
      rw [iterLineAverage_fiberSum h k A' c, hA']
      simp
    refine Eq.trans ?_ (horth _ hz)
    simp only [curl_comp_map he, curl_fiberSum he]
    exact sum_comp_map_mul_eq_sum_mul_fiberSum _ _
  · intro χ hχ
    have hz : iterSiteAverage L N k (fun x ↦ ∑ x' ∈ univ.filter (fun x' ↦
        torusReduce ι (towerSize_dvd_towerSize h k) x' = x), χ x') = 0 := by
      funext z
      rw [iterSiteAverage_fiberSum h k χ z, hχ]
      simp
    have hpair : ∀ (F : (ι → ZMod (towerSize L N k)) → ℝ)
        (G : (ι → ZMod (towerSize L P k)) → ℝ),
        ∑ x', F (torusReduce ι (towerSize_dvd_towerSize h k) x') * G x' =
          ∑ x, F x * ∑ x' ∈ univ.filter
            (fun x' ↦ torusReduce ι (towerSize_dvd_towerSize h k) x' = x), G x' := by
      intro F G
      rw [← sum_fiberwise univ (torusReduce ι (towerSize_dvd_towerSize h k))]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]
      exact sum_congr rfl fun x' hx' ↦ by rw [(mem_filter.1 hx').2]
    refine Eq.trans ?_ (hgauge _ hz)
    simp only [divergence_comp_map he]
    rw [hpair]
    refine sum_congr rfl fun x _ ↦ ?_
    congr 1
    rw [gradient_fiberSum he, divergence_fiberSum he]

end LatticeGauge.Abelian
