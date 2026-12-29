/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRowLine
public import GibbsMeasure.Model.LatticeGauge.LargeField.TracelessComplexBasis
public import GibbsMeasure.Model.LatticeGauge.LargeField.PivotChartGauge
public import GibbsMeasure.Model.LatticeGauge.MultiscalePatchLine
public import GibbsMeasure.Model.LatticeGauge.MultiscaleSliceGauge

/-!
# A row of the straightened average against the covariant line sums

For the row `a ↦ 𝒬_k(U; a)(c)` of T. Bałaban, CMP 99 (1985), 389, (3.14)–(3.19), at the averaged
contour variables of CMP 109 (1987), 249, (0.10)–(0.12), and a gauge `h` in which a field `V`
agreeing with `U` on the determining links of `c` is defined near `0`:

* `Matrix.norm_apply_le_weightedColNorm_one_mul_sum`: `‖T b (x)‖ ≤ ‖T‖_col ∑_z ‖b z‖`;
* `pow_smul_fderiv_straightenedIterate_apply_eq_of_gauge`: `L^{dk} D_U a` is `Ad(h(x_c))⁻¹` of
  `L^{dk} (𝐐(V^h) - 𝐒^k)(Ad(h) a)(c)` plus the flat line sum of `Ad(h) a` over the block of `c`.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {I J V : Type*} [Fintype J] [DecidableEq J] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **A value of a linear map of fields from its column norm**:
`‖T b (x)‖ ≤ ‖K(T)‖_col ∑_z ‖b z‖` (unit weights). -/
theorem norm_apply_le_weightedColNorm_one_mul_sum [Fintype I] (T : (J → V) →L[ℝ] (I → V))
    (b : J → V) (x : I) :
    ‖T b x‖ ≤ (weightedColNorm 1 (measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T) : ℝ) * ∑ z, ‖b z‖ := by
  have e : T b x = ∑ z, measuredKernelOfCLM (fun _ ↦ (1 : ℝ)) T x z (b z) := by
    simp only [measuredKernelOfCLM_apply, inv_one, one_smul]
    rw [← Finset.sum_apply, ← map_sum, Finset.univ_sum_single]
  rw [e, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ ↦ ?_)
  exact ((measuredKernelOfCLM _ T x z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_apply_le_weightedColNorm_one _ x z) (norm_nonneg _))

end Matrix

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] [Nonempty n]
  {L N : ℕ} [NeZero L] [NeZero N]

/-- **The row of the straightened average in a gauge**: if `V` agrees with `U` on the determining
links of `c` and the iterates of `W = V^h` are defined near `0` on every link, then
`L^{dk} D_U a = Ad(h(x_c))⁻¹ (L^{dk} (𝐐(W) - 𝐒^k)(Ad(h) a)(c) +
∑_{x ∈ B(c)} ∑_{t < L^k} (Ad(h) a)(x + t e_μ, μ))`, `D_U` the derivative at `0` of
`a ↦ 𝒬_k(U; a)(c)`, `x_c` the iterated block centre of `c₋`. -/
theorem pow_smul_fderiv_straightenedIterate_apply_eq_of_gauge (m k : ℕ)
    (U V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → unitary (Matrix n n ℂ))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hVU : ∀ l ∈ determiningLinks L N m k c, V l = U l)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    (hdef : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))), ∀ c',
      straightenedIterateDefined L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) a c')
    (a : Form ι n (ι → ZMod (towerSize L N (m + k)))) :
    (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) • fderiv ℂ (fun a' ↦
        straightenedIterate L N m k (Unitary.toUnits ∘ U) a' c) 0 a =
      tracelessConj n (star (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ))
        ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
          (straightenedLinearization L N m k (Unitary.toUnits ∘
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
            straightenedLinearization L N m k 1 :
              Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ]
                Form ι n (ι → ZMod (towerSize L N m)))
            (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c +
        ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
            towerIndex L N (m + k) m x = c.site),
          ∑ t ∈ range (L ^ k), tracelessConj n
            (h (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k)))) : Matrix n n ℂ)
            (a ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir⟩)) := by
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι →
      unitary (Matrix n n ℂ),
      W = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V := ⟨_, rfl⟩
  rw [← hW] at hdef ⊢
  -- the row of `U` is the row of `V`
  have h1 : (fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a' c) =
      fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ V) a' c :=
    funext fun a' ↦ (straightenedIterate_congr_field m k
      (fun l hl ↦ by simp only [Function.comp_apply, hVU l hl]) fun _ _ ↦ rfl).1
  -- `V` is `W` transformed back by `h⁻¹`
  have h2 : Unitary.toUnits ∘ V = gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) (Unitary.toUnits ∘ h⁻¹) (Unitary.toUnits ∘ W) := by
    have e1 := map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
      (Unitary.toUnits (R := Matrix n n ℂ)) h⁻¹ W
    rw [hW, gaugeTransform_inv_gaugeTransform] at e1
    rw [hW]
    exact e1
  -- the covariance of the row at `W`
  have h4 : (fun l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι ↦
      tracelessConj n ((h⁻¹ l.site : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
        (tracelessConj n (h l.site : Matrix n n ℂ) (a l))) = a := by
    funext l
    rw [Pi.inv_apply, ← Unitary.star_eq_inv, Unitary.coe_star, tracelessConj_star_tracelessConj]
  have hxc : ((h⁻¹ (levelEmbedN L N (m + k) m c.site) : unitary (Matrix n n ℂ)) :
      Matrix n n ℂ) = star (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ) := by
    rw [Pi.inv_apply, ← Unitary.star_eq_inv, Unitary.coe_star]
  have h3 : fderiv ℂ (fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ V) a' c) 0 a =
      tracelessConj n (star (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ))
        (fderiv ℂ (fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ W) a' c) 0
          (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l))) := by
    have key := fderiv_straightenedIterate_apply_gaugeTransform m k h⁻¹ (Unitary.toUnits ∘ W) c
      (hdef.mono fun a' ha ↦ ha c) (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l))
    rw [← h2] at key
    calc fderiv ℂ (fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ V) a' c) 0 a =
        fderiv ℂ (fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ V) a' c) 0
          (fun l ↦ tracelessConj n ((h⁻¹ l.site : unitary (Matrix n n ℂ)) : Matrix n n ℂ)
            (tracelessConj n (h l.site : Matrix n n ℂ) (a l))) := by rw [h4]
      _ = tracelessConj n ((h⁻¹ (levelEmbedN L N (m + k) m c.site) : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)
          (fderiv ℂ (fun a' ↦ straightenedIterate L N m k (Unitary.toUnits ∘ W) a' c) 0
            (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l))) := key
      _ = _ := by rw [hxc]
  -- the derivative at `W` is the linearization, the flat linearization the line sum
  have h5 := fderiv_straightenedIterate_apply_eq_straightenedLinearization m k
    (Unitary.toUnits ∘ W) (fun c' ↦ hdef.self_of_nhds c') c
    (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l))
  have h6 : (((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) • straightenedLinearization L N m k 1
      (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c =
      ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
          towerIndex L N (m + k) m x = c.site),
        ∑ t ∈ range (L ^ k), tracelessConj n
          (h (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k)))) : Matrix n n ℂ)
          (a ⟨x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir⟩) :=
    pow_smul_straightenedLinearization_one_apply (L := L) (N := N) m k
      (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ) (a l)) c
  rw [h1, h3, h5, ← LinearMap.map_smul_of_tower]
  congr 1
  rw [_root_.sub_apply, Pi.sub_apply, smul_sub, h6]
  exact (sub_add_cancel _ _).symm

open Multiscale in
/-- **The row against the covariant line sums in colour coordinates**: in the coordinates of
`tracelessComplexBasis β`, `L^{dk} D_U(a_v) - Ad(h(x_c)⋆ h(y)) Q_k(U) v (y, μ)` is `Ad(h(x_c))⋆` of
the coordinates of `L^{dk} (𝐐(V^h) - 𝐒^k)(Ad(h) a_v)(c)` plus the flat line sum of `h v` minus its
covariant line sum at `U^h`, `a_v(l) = ∑_i v(l, i) β_i`. -/
theorem toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_eq
    {κ : Type*} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) (m k : ℕ) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → unitary (Matrix n n ℂ))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hVU : ∀ l ∈ determiningLinks L N m k c, V l = U l)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    (hdef : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))), ∀ c',
      straightenedIterateDefined L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) a c')
    {y : ι → ZMod (towerSize L N (m + k))} (hy : blockCorner L k y = y)
    (hyc : towerIndex L N (m + k) m y = c.site)
    (v : ((ι → ZMod (towerSize L N (m + k))) × ι) × κ → ℂ) :
    WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
        fderiv ℂ (fun a ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a c) 0
          (fun l ↦ ∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i))) -
      (Matrix.tracelessAdjointColour β hβ hcβ
          (star (h (levelEmbedN L N (m + k) m c.site)) * h y) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir) =
      (Matrix.tracelessAdjointColour β hβ hcβ (star (h (levelEmbedN L N (m + k) m c.site))) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
          (straightenedLinearization L N m k (Unitary.toUnits ∘
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
            straightenedLinearization L N m k 1 :
              Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ]
                Form ι n (ι → ZMod (towerSize L N m)))
            (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ)
              (∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i)) c)) +
        (blockLineSum L k (fun μ x ↦ euclideanField (gaugeField
            (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
              Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) (x, μ)) c.dir y -
          levelLineSum o L k (gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
            (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)))
            (gaugeField (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
              Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) y c.dir)) := by
  let Φ : tracelessSubmodule n →ₗ[ℂ] EuclideanSpace ℂ κ :=
    (WithLp.linearEquiv 2 ℂ (κ → ℂ)).symm.toLinearMap ∘ₗ
      (tracelessComplexBasis β).equivFun.toLinearMap
  have hΦ : ∀ X, WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X) = Φ X := fun X ↦ rfl
  have hΦc : ∀ (u : unitary (Matrix n n ℂ)) (X : tracelessSubmodule n),
      Φ (tracelessConj n (u : Matrix n n ℂ) X) =
        (Matrix.tracelessAdjointColour β hβ hcβ u :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (Φ X) :=
    fun u X ↦ (tracelessAdjointColour_toLp_repr_tracelessComplexBasis β hβ hcβ u X).symm
  have hΦv : ∀ z : (ι → ZMod (towerSize L N (m + k))) × ι,
      Φ (∑ i, v (z, i) • tracelessComplexBasis β i) = euclideanField v z := fun z ↦ by
    rw [← hΦ, Module.Basis.repr_sum_self]
    rfl
  have hB : univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
      towerIndex L N (m + k) m x = c.site) = univ.filter (fun x ↦ blockCorner L k x = y) := by
    refine filter_congr fun x _ ↦ ?_
    rw [← hyc, towerIndex_eq_iff (Nat.le_add_right m k), Nat.add_sub_cancel_left, hy]
  have eA := pow_smul_fderiv_straightenedIterate_apply_eq_of_gauge m k U V c hVU h hdef
    (fun l ↦ ∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i)
  have e2 : Φ (∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
        towerIndex L N (m + k) m x = c.site), ∑ t ∈ range (L ^ k), tracelessConj n
          (h (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k)))) : Matrix n n ℂ)
          (∑ i, v ((x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir), i) •
            tracelessComplexBasis β i)) =
      blockLineSum L k (fun μ x ↦ euclideanField (gaugeField
        (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
          Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) (x, μ)) c.dir y := by
    rw [map_sum, hB]
    unfold blockLineSum
    refine sum_congr rfl fun x _ ↦ ?_
    rw [map_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [hΦc, hΦv]
    exact (euclideanField_gaugeField (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
      Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v
        (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir)).symm
  have e3 : (Matrix.tracelessAdjointColour β hβ hcβ (h y) :
      EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir) =
      levelLineSum o L k (gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
        (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)))
        (gaugeField (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
          Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) y c.dir :=
    (levelLineSum_gaugeLink ho ho' k (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
      (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir).symm
  simp only [hΦ]
  calc Φ ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
        fderiv ℂ (fun a ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a c) 0
          (fun l ↦ ∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i)) -
      (Matrix.tracelessAdjointColour β hβ hcβ
          (star (h (levelEmbedN L N (m + k) m c.site)) * h y) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir) =
      Φ (tracelessConj n (star (h (levelEmbedN L N (m + k) m c.site) : Matrix n n ℂ))
        ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
          (straightenedLinearization L N m k (Unitary.toUnits ∘
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
            straightenedLinearization L N m k 1 :
              Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ]
                Form ι n (ι → ZMod (towerSize L N m)))
            (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ)
              (∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i)) c +
        ∑ x ∈ univ.filter (fun x : ι → ZMod (towerSize L N (m + k)) ↦
            towerIndex L N (m + k) m x = c.site), ∑ t ∈ range (L ^ k), tracelessConj n
          (h (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k)))) : Matrix n n ℂ)
          (∑ i, v ((x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))), c.dir), i) •
            tracelessComplexBasis β i))) -
      (Matrix.tracelessAdjointColour β hβ hcβ
          (star (h (levelEmbedN L N (m + k) m c.site)) * h y) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir) :=
        by rw [eA]
    _ = (Matrix.tracelessAdjointColour β hβ hcβ (star (h (levelEmbedN L N (m + k) m c.site))) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (Φ ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
          (straightenedLinearization L N m k (Unitary.toUnits ∘
            gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
            straightenedLinearization L N m k 1 :
              Form ι n (ι → ZMod (towerSize L N (m + k))) →L[ℂ]
                Form ι n (ι → ZMod (towerSize L N m)))
            (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ)
              (∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i)) c) +
        blockLineSum L k (fun μ x ↦ euclideanField (gaugeField
            (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
              Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) (x, μ)) c.dir y) -
      (Matrix.tracelessAdjointColour β hβ hcβ (star (h (levelEmbedN L N (m + k) m c.site))) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
            (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)))
            (gaugeField (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
              Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) y c.dir) := by
        rw [← Unitary.coe_star, hΦc, map_add Φ, e2,
          MonoidHom.map_mul (Matrix.tracelessAdjointColour β hβ hcβ), coe_unitary_mul_apply, e3]
    _ = _ := by rw [← map_sub, add_sub_assoc]

open Multiscale in
/-- **A row of the straightened average against the covariant line sums**: under the hypotheses of
`toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_eq`, if the coordinates are
`C`-bounded and `C'`-bounded back, `‖𝐐(V^h) - 𝐒^k‖_col ≤ θ`, and every link of `U^h` in the box
`y + [0, 2 L^k)^d` is within `η` of `1`, then in coordinates
`‖L^{dk} D_U(a_v) - Ad(h(x_c)⋆ h(y)) Q_k(U) v (y, μ)‖ ≤ C L^{dk} θ C' ∑_l ‖v_l‖ +
(d + 1) L^k C_β η ∑_{x ∈ B_k(y)} ∑_{t < L^k} ‖v(x + t e_μ, μ)‖`, `C_β` the constant of
`Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm`. -/
theorem norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_le
    {κ : Type*} [Fintype κ] [DecidableEq κ] {cβ : ℂ}
    (β : Module.Basis κ ℝ (Matrix.tracelessSelfAdjoint n))
    (hβ : ∀ a a', ((β a : Matrix n n ℂ) * β a').trace = if a = a' then cβ else 0)
    (hcβ : cβ ≠ 0) {C C' : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ X : tracelessSubmodule n,
      ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr X)‖ ≤ C * ‖X‖)
    (hC' : ∀ w : EuclideanSpace ℂ κ, ‖∑ i, w i • tracelessComplexBasis β i‖ ≤ C' * ‖w‖)
    (m k : ℕ) {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (U V : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → unitary (Matrix n n ℂ))
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι)
    (hVU : ∀ l ∈ determiningLinks L N m k c, V l = U l)
    (h : (ι → ZMod (towerSize L N (m + k))) → unitary (Matrix n n ℂ))
    (hdef : ∀ᶠ a in 𝓝 (0 : Form ι n (ι → ZMod (towerSize L N (m + k)))), ∀ c',
      straightenedIterateDefined L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) a c')
    {θ : ℝ} (hθ : (Matrix.weightedColNorm 1 (Matrix.measuredKernelOfCLM (fun _ ↦ (1 : ℝ))
      ((straightenedLinearization L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
        straightenedLinearization L N m k 1).restrictScalars ℝ)) : ℝ) ≤ θ)
    {y : ι → ZMod (towerSize L N (m + k))} (hy : blockCorner L k y = y)
    (hyc : towerIndex L N (m + k) m y = c.site) (hR : 2 * L ^ k ≤ towerSize L N (m + k))
    {η : ℝ} (hη : 0 ≤ η)
    (hbox : ∀ (z : ι → ZMod (towerSize L N (m + k))) (μ : ι),
      (∀ ν, (z ν - y ν).val < 2 * L ^ k) → (z μ - y μ).val + 1 < 2 * L ^ k →
      ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h U ⟨z, μ⟩ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ η)
    (v : ((ι → ZMod (towerSize L N (m + k))) × ι) × κ → ℂ) :
    ‖WithLp.toLp 2 ⇑((tracelessComplexBasis β).repr ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) •
        fderiv ℂ (fun a ↦ straightenedIterate L N m k (Unitary.toUnits ∘ U) a c) 0
          (fun l ↦ ∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i))) -
      (Matrix.tracelessAdjointColour β hβ hcβ
          (star (h (levelEmbedN L N (m + k) m c.site)) * h y) :
        EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
        (levelLineSum o L k (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) v y c.dir)‖ ≤
      C * ((((L ^ k : ℕ) : ℝ) ^ Fintype.card ι) * θ * (C' *
        ∑ l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι,
          ‖euclideanField v (l.site, l.dir)‖)) +
      (Fintype.card ι + 1) * (L : ℝ) ^ k * ((4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n *
          ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) * η) *
        ∑ x ∈ univ.filter (fun x ↦ blockCorner L k x = y), ∑ t ∈ range (L ^ k),
          ‖euclideanField v (x + t • (Pi.single c.dir 1 : ι → ZMod (towerSize L N (m + k))),
            c.dir)‖ := by
  have hCβ : 0 ≤ 4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ *
      ‖(β j : Matrix n n ℂ)‖ := by positivity
  have hθ0 : 0 ≤ θ := (NNReal.coe_nonneg _).trans hθ
  rw [toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_eq β hβ hcβ m k ho ho' U V c
    hVU h hdef hy hyc v, Unitary.norm_map]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (hC _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hk := Matrix.norm_apply_le_weightedColNorm_one_mul_sum
      ((straightenedLinearization L N m k (Unitary.toUnits ∘
        gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) -
        straightenedLinearization L N m k 1).restrictScalars ℝ)
      (fun l ↦ tracelessConj n (h l.site : Matrix n n ℂ)
        (∑ i, v ((l.site, l.dir), i) • tracelessComplexBasis β i)) c
    refine hk.trans (mul_le_mul hθ ?_ (sum_nonneg fun _ _ ↦ norm_nonneg _) hθ0)
    rw [mul_sum]
    refine sum_le_sum fun l _ ↦ ?_
    rw [norm_tracelessConj_unitary]
    exact hC' (euclideanField v (l.site, l.dir))
  · have hV : ∀ (z : ι → ZMod (towerSize L N (m + k))) (μ : ι),
        (∀ ν, (z ν - y ν).val < 2 * L ^ k) → (z μ - y μ).val + 1 < 2 * L ^ k →
        ‖((gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
          (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) ⟨z, μ⟩ :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        (4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n * ‖(β i : Matrix n n ℂ)‖ *
          ‖(β j : Matrix n n ℂ)‖) * η := by
      intro z μ hz hzμ
      have e : gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
          (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l)) ⟨z, μ⟩ =
          Matrix.tracelessAdjointColour β hβ hcβ
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h U ⟨z, μ⟩) :=
        (congrFun (map_gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (Matrix.tracelessAdjointColour β hβ hcβ) h U) ⟨z, μ⟩).symm
      rw [e]
      exact (Matrix.norm_tracelessAdjointColour_sub_one_le_mul_norm hβ hcβ _).trans
        (mul_le_mul_of_nonneg_left (hbox z μ hz hzμ) hCβ)
    have hε : ∀ x, blockCorner L k x = y → ∀ t < L ^ k,
        ‖((Multiscale.blockTransport o L k
            (gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
              (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l))) x *
          Multiscale.lineTransport
            (gaugeLink (fun x ↦ Matrix.tracelessAdjointColour β hβ hcβ (h x))
              (fun l ↦ Matrix.tracelessAdjointColour β hβ hcβ (U l))) x c.dir t :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        (Fintype.card ι + 1) * (L : ℝ) ^ k * ((4 * ∑ i, ∑ j, ‖cβ‖⁻¹ * Fintype.card n *
          ‖(β i : Matrix n n ℂ)‖ * ‖(β j : Matrix n n ℂ)‖) * η) :=
      fun x hx t ht ↦ norm_blockTransport_mul_lineTransport_sub_one_le_of_box
        (A := EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) (NeZero.pos L) ho
        (mul_nonneg hCβ hη) hR hV (fun ν ↦ by rw [hx, sub_self, ZMod.val_zero, zero_add]) c.dir ht
    refine (norm_blockLineSum_sub_levelLineSum_le (o := o)
      (gaugeField (fun p : (ι → ZMod (towerSize L N (m + k))) × ι ↦
        Matrix.tracelessAdjointColour β hβ hcβ (h p.1)) v) y c.dir hε).trans (le_of_eq ?_)
    congr 1
    refine sum_congr rfl fun x _ ↦ sum_congr rfl fun t _ ↦ ?_
    rw [euclideanField_gaugeField, Unitary.norm_map]

end LatticeGauge.LargeField

/-- info:
'Matrix.norm_apply_le_weightedColNorm_one_mul_sum' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Matrix.norm_apply_le_weightedColNorm_one_mul_sum

/-- info:
'LatticeGauge.LargeField.pow_smul_fderiv_straightenedIterate_apply_eq_of_gauge' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.pow_smul_fderiv_straightenedIterate_apply_eq_of_gauge

/-- info:
'LatticeGauge.LargeField.toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_eq'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_eq

/-- info:
'LatticeGauge.LargeField.norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.norm_toLp_repr_pow_smul_fderiv_straightenedIterate_sub_levelLineSum_le
