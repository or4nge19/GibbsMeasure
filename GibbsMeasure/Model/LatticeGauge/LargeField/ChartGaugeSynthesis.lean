/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeLandau
public import GibbsMeasure.Model.LatticeGauge.CovariantLaplacianExpansion
public import GibbsMeasure.Model.LatticeGauge.BackgroundExpansion
public import GibbsMeasure.Model.LatticeGauge.BackgroundQuarticHessian
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormCoercive
public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Unitary.AdjointColourConjRep

/-!
# Colour synthesis on the gauge parameter space

The intertwining identity for a colour representation passes through both the covariant
difference and its adjoint. Real parts of complex parameters give Hermitian fields and
the scaled derivative norm controls their gauge directions. Trace coordinates identify
the divergence of an ambient link field with the adjoint difference. Its norm is
controlled by the covariant first differences with link weights.
-/

@[expose] public section

open Finset Matrix ScaledSup

namespace LatticeGauge

open Multiscale

variable {ι X A κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [CStarAlgebra A]
  {𝔤 : Submodule ℝ A} (b : Module.Basis κ ℝ 𝔤)

local notation "𝔼" => EuclideanSpace ℂ κ

/-- If the link preserves the real subspace, its matrix is determined just by the
coordinates of transported basis vectors. Synthesis then intertwines on the entire
complex colour space, even for a single link with no ambient group action on `𝔤`. -/
theorem sum_smul_unitaryConj_of_apply_single (W : unitary A)
    (hW : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A W)) (p : κ → A →L[ℂ] ℂ)
    (hp : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (U : 𝔼 →L[ℂ] 𝔼) (hU : ∀ i j,
      U (EuclideanSpace.single j 1) i = p i (unitaryConj W (b j : A))) (v : 𝔼) :
    ∑ i, U v i • (b i : A) = unitaryConj W (∑ i, v i • (b i : A)) := by
  have hc (j : κ) : ∑ i, U (EuclideanSpace.single j 1) i • (b i : A) =
      unitaryConj W (b j : A) := by
    let y : 𝔤 := ⟨unitaryConj W (b j : A), hW (b j).2⟩
    have hy : ∑ i, ((b.repr y i : ℝ) : ℂ) • (b i : A) = unitaryConj W (b j : A) := by
      simpa only [Complex.coe_smul, AddSubmonoidClass.coe_finsetSum, Submodule.coe_smul]
        using congrArg (fun t : 𝔤 ↦ (t : A)) (b.sum_repr y)
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hy
    rw [hU, ← hy]
    simp [map_sum, hp]
  have hv : v = ∑ j, v j • EuclideanSpace.single j 1 := by
    ext i
    simp [EuclideanSpace.single, Pi.single_apply]
  conv_lhs => rw [hv, map_sum]
  simp only [map_smul, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_smul, mul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.smul_sum, hc, map_sum, unitaryConj_smul_complex]

/-- Synthesis intertwines `D` with minus the gauge direction and `Dᴴ D` with minus
its background divergence. The forward transport condition is sufficient for both.
For restricted conjugation it is `Unitary.sum_smul_toEuclideanUnitary`. -/
theorem sum_smul_covariantDiffMatrix_mulVec_and_laplacian [AddCommGroup X] [Fintype X]
    [DecidableEq X] (e : ι → X) (W : LatticeLink X ι → unitary A)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l (v : 𝔼), ∑ i, (U l : 𝔼 →L[ℂ] 𝔼) v i • (b i : A) =
      unitaryConj (W l) (∑ i, v i • (b i : A)))
    (c : X × κ → ℂ) (s : X → selfAdjoint A)
    (hs : ∀ x, ∑ i, c (x, i) • (b i : A) = (s x : A)) :
    let D := covariantDiffMatrix e (fun _ _ ↦ True) U
    (∀ x μ, ∑ i, (D *ᵥ c) ((x, μ), i) • (b i : A) = -(gaugeDirection e W s ⟨x, μ⟩ : A)) ∧
    ∀ x, ∑ i, ((Dᴴ * D) *ᵥ c) (x, i) • (b i : A) =
      -backgroundDivergence e W (gaugeDirection e W s) x := by
  intro D
  let R : 𝔼 →ₗ[ℂ] A :=
    { toFun := fun v ↦ ∑ i, v i • (b i : A)
      map_add' := by intros; simp only [PiLp.add_apply, add_smul, sum_add_distrib]
      map_smul' := by
        intros
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply] }
  have hR (l) (v : 𝔼) : R ((U l : 𝔼 →L[ℂ] 𝔼) v) = unitaryConj (W l) (R v) := hU l v
  have hR' (l) (v : 𝔼) : R (star (U l : 𝔼 →L[ℂ] 𝔼) v) = unitaryConj (W l)⁻¹ (R v) := by
    have hh := hR l (star (U l : 𝔼 →L[ℂ] 𝔼) v)
    rw [← mul_apply_eq_comp, Unitary.mul_star_self_of_mem (U l).2,
      one_apply_eq_self] at hh
    conv_rhs => rw [hh, unitaryConj_inv_unitaryConj]
  have hc (x) : R (euclideanField c x) = (s x : A) := hs x
  have hD (x μ) : R (euclideanField (D *ᵥ c) (x, μ)) = -(gaugeDirection e W s ⟨x, μ⟩ : A) := by
    unfold D
    rw [euclideanField_covariantDiffMatrix_mulVec, map_sub, hR, hc, hc,
      coe_gaugeDirection_apply, neg_sub, unitaryConj_apply]
    rfl
  refine ⟨hD, fun x ↦ ?_⟩
  rw [← mulVec_mulVec]
  change R (euclideanField (Dᴴ *ᵥ (D *ᵥ c)) x) = _
  rw [euclideanField_conjTranspose_covariantDiffMatrix_mulVec, map_sum,
    backgroundDivergence_apply, ← sum_neg_distrib]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [map_sub, hR', hD, hD, map_neg, neg_sub_neg, neg_sub]

omit [DecidableEq κ] in
/-- Dualising colour synthesis with a cyclic pairing transports even ambient
inputs. The inverse conjugation appears because the colour acts by its adjoint. -/
theorem star_apply_tracialCoordinates_unitaryConj (W : unitary A) (U : 𝔼 →L[ℂ] 𝔼)
    (hU : ∀ v : 𝔼, ∑ i, U v i • (b i : A) = unitaryConj W (∑ i, v i • (b i : A)))
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ y z, τ (y * z) = τ (z * y)) (y : A) (i : κ) :
    star U (WithLp.toLp 2 fun j ↦ τ ((b j : A) * y)) i =
      τ ((b i : A) * unitaryConj W⁻¹ y) := by
  classical
  have hb (i : κ) : star (b i : A) = (b i : A) := h𝔤 (b i).2
  have he (i : κ) :
      ∑ j, star ((U : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single i 1) j) • (b j : A) =
        unitaryConj W (b i : A) := by
    have hh := congrArg star (hU (EuclideanSpace.single i 1))
    have hsingle : ∑ j, EuclideanSpace.single i (1 : ℂ) j • (b j : A) = (b i : A) := by
      rw [sum_eq_single i]
      · simp
      · intro j _ hj
        simp [EuclideanSpace.single, hj]
      · simp
    rw [hsingle, (isSelfAdjoint_unitaryConj _ (show IsSelfAdjoint (b i : A) from hb i)).star_eq]
      at hh
    simpa only [star_sum, star_smul, hb] using hh
  rw [star_apply_eq_sum]
  calc
    _ = τ ((∑ j, star ((U : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single i 1) j) •
        (b j : A)) * y) := by
      simp only [sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]
    _ = _ := by
      rw [he, unitaryConj_apply, unitaryConj_apply, ← Unitary.star_eq_inv, Unitary.coe_star,
        star_star]
      simp only [mul_assoc]
      rw [hτ (W : A)]
      simp only [mul_assoc]

/-- The ambient trace coordinates intertwine conjugation whenever the basis
vectors do. This applies to the inputs of the cell-volume identity, even when
the input has a component orthogonal to the colour space. -/
theorem tracialCoordinates_unitaryConj (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (τ : A →ₗ[ℂ] ℂ) (hτ : ∀ y z, τ (y * z) = τ (z * y))
    (p : κ → A →L[ℂ] ℂ) (hp : ∀ i y, p i y = τ ((b i : A) * y))
    (hpb : ∀ i j, p i (b j : A) = if i = j then 1 else 0)
    (σ : unitary A →* unitary (𝔼 →L[ℂ] 𝔼)) (u : unitary A)
    (hu : 𝔤 ≤ 𝔤.comap (Unitary.conjRep ℝ A u⁻¹))
    (hσ : ∀ i j, (σ u⁻¹ : 𝔼 →L[ℂ] 𝔼) (EuclideanSpace.single j 1) i =
      p i (unitaryConj u⁻¹ (b j : A))) (y : A) :
    WithLp.toLp 2 (fun i ↦ p i (unitaryConj u y)) =
      (σ u : 𝔼 →L[ℂ] 𝔼) (WithLp.toLp 2 fun i ↦ p i y) := by
  ext i
  have h := star_apply_tracialCoordinates_unitaryConj b u⁻¹ _
    (sum_smul_unitaryConj_of_apply_single b u⁻¹ hu p hpb _ hσ) h𝔤 τ hτ y i
  rw [← Unitary.coe_star, Unitary.star_eq_inv, ← map_inv, inv_inv] at h
  simp only [hp]
  exact h.symm

/-- For tracial coordinates, the background divergence in the normalised step is
exactly the adjoint colour difference on the link coordinates. The link field may be
ambient, even when the colour space is proper. No projection of the link field into
the subspace is needed before taking the divergence. -/
theorem conjTranspose_covariantDiffMatrix_mulVec_trace_mul [AddCommGroup X] [Fintype X]
    [DecidableEq X] (e : ι → X) (W : LatticeLink X ι → unitary A)
    (U : LatticeLink X ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l (v : 𝔼), ∑ i, (U l : 𝔼 →L[ℂ] 𝔼) v i • (b i : A) =
      unitaryConj (W l) (∑ i, v i • (b i : A)))
    (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A) (τ : A →ₗ[ℂ] ℂ)
    (hτ : ∀ y z, τ (y * z) = τ (z * y)) (Y : LatticeLink X ι → selfAdjoint A) :
    (covariantDiffMatrix e (fun _ _ ↦ True) U)ᴴ *ᵥ
      (fun q ↦ τ ((b q.2 : A) * Y ⟨q.1.1, q.1.2⟩)) =
      fun q ↦ τ ((b q.2 : A) * backgroundDivergence e W Y q.1) := by
  classical
  let c : (X × ι) × κ → ℂ := fun q ↦ τ ((b q.2 : A) * Y ⟨q.1.1, q.1.2⟩)
  have hd (x : X) (μ : ι) (i : κ) :
      star (U ⟨x, μ⟩ : 𝔼 →L[ℂ] 𝔼) (euclideanField c (x, μ)) i =
        τ ((b i : A) * unitaryConj (W ⟨x, μ⟩)⁻¹ (Y ⟨x, μ⟩ : A)) := by
    exact star_apply_tracialCoordinates_unitaryConj b _ _ (hU ⟨x, μ⟩) h𝔤 τ hτ (Y ⟨x, μ⟩) i
  funext q
  obtain ⟨x, i⟩ := q
  have h := congrArg (fun v : 𝔼 ↦ v i)
    (euclideanField_conjTranspose_covariantDiffMatrix_mulVec e U c x)
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.sub_apply, hd] at h
  rw [backgroundDivergence_apply, mul_sum, map_sum]
  simp only [mul_sub, map_sub]
  exact h

/-- For the link layer convention, the scaled divergence costs at most the number of
directions times the configuration norm. The incoming link is weighted at least at
the observation site. This estimate needs no separation of consecutive layers. -/
theorem norm_backgroundDivergence_le_covariantGradScaling_linkLayer
    [AddCommGroup X] [Fintype X] [DecidableEq X] (e : ι → X)
    (W : LatticeLink X ι → unitary A) (Y : LatticeLink X ι → selfAdjoint A)
    {L : ℕ} [NeZero L] (k : ℕ) (Ω : ℕ → Finset X) (x : X) :
    ((L : ℝ) ^ layer k Ω x) ^ 2 * ‖backgroundDivergence e W Y x‖ ≤
      Fintype.card ι * ‖ofFun (covariantGradScaling e W
        (fun l ↦ (L : ℝ) ^ linkLayer e k Ω l)
        (fun _ ↦ pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _)
        (fun d ↦ ((L : ℝ) ^ linkLayer e k Ω d.1) ^ 2) (fun _ ↦ sq_nonneg _))
        (fun l ↦ (Y l : A))‖ := by
  let w (l) := (L : ℝ) ^ linkLayer e k Ω l
  have hw (l) : 0 < w l := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _
  let v (d : LatticeLink X ι × ι) := w d.1 ^ 2
  have hv (d) : 0 ≤ v d := sq_nonneg _
  let t := ‖ofFun (covariantGradScaling e W w hw v hv) (fun l ↦ (Y l : A))‖
  rw [backgroundDivergence_apply]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (sq_nonneg _)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum (g := fun _ ↦ t) fun μ _ ↦ ?_).trans_eq ?_
  · let l : LatticeLink X ι := ⟨x - e μ, μ⟩
    have hh := derWeight_mul_norm_le_covariantGradScaling e W hw hv (fun l ↦ (Y l : A)) l μ
    have hl : layer k Ω x ≤ linkLayer e k Ω l := by
      unfold linkLayer l
      simp only [sub_add_cancel, le_max_iff, le_refl, or_true]
    have hpow : (L : ℝ) ^ layer k Ω x ≤ w l :=
      pow_le_pow_right₀ (Nat.one_le_cast.mpr (NeZero.pos L)) hl
    have hn : ‖unitaryConj (W l)⁻¹ (Y l : A) - (Y ⟨x, μ⟩ : A)‖ =
        ‖unitaryConj (W l) (Y ⟨x, μ⟩ : A) - (Y l : A)‖ := by
      rw [← norm_unitaryConj_apply (W l)⁻¹
        (unitaryConj (W l) (Y ⟨x, μ⟩ : A) - (Y l : A)), map_sub, unitaryConj_inv_unitaryConj,
        norm_sub_rev]
    change _ * ‖unitaryConj (W l)⁻¹ (Y l : A) - (Y ⟨x, μ⟩ : A)‖ ≤ t
    rw [hn]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hpow 2)
      (norm_nonneg _)).trans ?_
    simpa only [l, sub_add_cancel] using hh
  · simp only [sum_const, card_univ, nsmul_eq_mul, t, w, v]

variable [LinearOrder ι] {n : ℕ} [NeZero n]

/-- The real part of a field in the scaled ball, synthesised by the colour basis. Both
bounds have the same constant, independently of the volume and the site scale. -/
theorem exists_scaledSup_gaugeDirection_synthesis (h𝔤 : 𝔤 ≤ selfAdjoint.submodule ℝ A)
    (W : LatticeLink (ι → ZMod n) ι → unitary A)
    (U : LatticeLink (ι → ZMod n) ι → unitary (𝔼 →L[ℂ] 𝔼))
    (hU : ∀ l (v : 𝔼), ∑ i, (U l : 𝔼 →L[ℂ] 𝔼) v i • (b i : A) =
      unitaryConj (W l) (∑ i, v i • (b i : A)))
    (hr : (torusDiffMatrix U).map (starRingEnd ℂ) = torusDiffMatrix U)
    (E : ScaledSupData ℂ {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))}
      (((ι → ZMod n) × ι) × κ) ℂ)
    (w : (ι → ZMod n) → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hE : ∀ q, E.weight q = 1) (hDw : ∀ j, E.derWeight j = w j.1.1)
    (hD : ∀ u, E.der u = (torusDiffMatrix U).submatrix id Subtype.val *ᵥ u) :
    let B := ∑ i, ‖(b i : A)‖
    ∃ s : ScaledSup E → (ι → ZMod n) → selfAdjoint A,
      (∀ u x, (s u x : A) =
        (b.equivFun.symm (fun i ↦ (toFun u ⟨(x, i), mem_univ x⟩).re) : 𝔤)) ∧
      s 0 = 0 ∧ (∀ u, s (ofFun E (star (toFun u))) = s u) ∧
      (∀ u v x, ‖(s u x : A) - (s v x : A)‖ ≤ B * ‖u - v‖) ∧
      (∀ u v (l : LatticeLink (ι → ZMod n) ι), w l.site *
        ‖(gaugeDirection (Pi.single · 1) W (s u) l : A) -
          (gaugeDirection (Pi.single · 1) W (s v) l : A)‖ ≤ B * ‖u - v‖) ∧
      ∀ u, star (toFun u) = toFun u → ∀ x,
        ∑ i, (laplacianOn univ U *ᵥ toFun u) ⟨(x, i), mem_univ x⟩ • (b i : A) =
          -backgroundDivergence (Pi.single · 1) W
            (gaugeDirection (Pi.single · 1) W (s u)) x := by
  intro B
  let c (u : ScaledSup E) (q : (ι → ZMod n) × κ) := toFun u ⟨q, mem_univ q.1⟩
  let s (u : ScaledSup E) (x : ι → ZMod n) : selfAdjoint A :=
    let y := b.equivFun.symm (fun i ↦ (c u (x, i)).re)
    ⟨y, h𝔤 y.2⟩
  have hs (u : ScaledSup E) (x) : ∑ i, ((c u (x, i)).re : ℂ) • (b i : A) = (s u x : A) := by
    simp only [s, Module.Basis.equivFun_symm_apply, AddSubmonoidClass.coe_finsetSum,
      Submodule.coe_smul, Complex.coe_smul]
  have hsub (u v) : s (u - v) = s u - s v := by
    funext x
    apply Subtype.ext
    change (s (u - v) x : A) = (s u x : A) - (s v x : A)
    simp only [← hs, c, toFun_sub, Pi.sub_apply, Complex.sub_re, Complex.ofReal_sub,
      sub_smul, sum_sub_distrib]
  have bound (z : κ → ℂ) (a t : ℝ) (ha : 0 ≤ a) (hz : ∀ i, a * ‖z i‖ ≤ t) :
      a * ‖∑ i, z i • (b i : A)‖ ≤ B * t := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans ?_
    unfold B
    rw [mul_sum, sum_mul]
    refine sum_le_sum fun i _ ↦ ?_
    rw [norm_smul, ← mul_assoc, mul_comm _ ‖(b i : A)‖]
    exact mul_le_mul_of_nonneg_left (hz i) (norm_nonneg _)
  have hc (u : ScaledSup E) :
      (torusDiffMatrix U *ᵥ fun q ↦ ((c u q).re : ℂ)) =
        fun j ↦ (((torusDiffMatrix U *ᵥ c u) j).re : ℂ) := by
    have ee (z : ℂ) : (z.re : ℂ) = (2 : ℂ)⁻¹ • (z + star z) := by
      simp only [Complex.star_def, smul_eq_mul, Complex.add_conj]
      push_cast
      ring
    have e₁ : (fun q ↦ ((c u q).re : ℂ)) = (2 : ℂ)⁻¹ • (c u + star (c u)) :=
      funext fun q ↦ ee (c u q)
    rw [e₁, mulVec_smul, mulVec_add, mulVec_star_of_map_starRingEnd_eq hr]
    exact funext fun j ↦ (ee ((torusDiffMatrix U *ᵥ c u) j)).symm
  have hh (u) := sum_smul_covariantDiffMatrix_mulVec_and_laplacian b (Pi.single · 1)
    W U hU (fun q ↦ ((c u q).re : ℂ)) (s u) (hs u)
  refine ⟨s, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_⟩
  · funext x
    apply Subtype.ext
    simp [← hs, c]
  · intro u
    funext x
    apply Subtype.ext
    simp [← hs, c]
  · intro u v x
    change ‖((s u - s v) x : A)‖ ≤ _
    rw [← hsub, ← hs, ← one_mul ‖∑ i, _‖]
    refine bound _ _ _ zero_le_one fun i ↦ ?_
    rw [one_mul, Complex.norm_real, Real.norm_eq_abs]
    have hi := weight_mul_norm_le (u - v) ⟨(x, i), mem_univ x⟩
    rw [hE, one_mul] at hi
    exact (Complex.abs_re_le_norm _).trans hi
  · intro u v l
    obtain ⟨x, μ⟩ := l
    change w x * ‖((gaugeDirection (Pi.single · 1) W (s u) -
      gaugeDirection (Pi.single · 1) W (s v)) ⟨x, μ⟩ : A)‖ ≤ _
    rw [← map_sub, ← hsub]
    have eq := (hh (u - v)).1 x μ
    change ∑ i, (torusDiffMatrix U *ᵥ _) ((x, μ), i) • (b i : A) = _ at eq
    rw [hc] at eq
    rw [← norm_neg, ← eq]
    refine bound _ _ _ (hw _) fun i ↦ ?_
    have hi := derWeight_mul_norm_le (u - v) ((x, μ), i)
    rw [hDw, hD, submatrix_mulVec_univ] at hi
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (hw x)).trans hi
  · intro u hu x
    have he : (fun q ↦ ((c u q).re : ℂ)) = c u :=
      funext fun q ↦ Complex.conj_eq_iff_re.mp (congrFun hu ⟨q, mem_univ q.1⟩)
    have hx := (hh u).2 x
    rw [he] at hx
    refine Eq.trans (sum_congr rfl fun i _ ↦ ?_) hx
    exact congrArg (fun z : ℂ ↦ z • (b i : A)) (congrFun
      (submatrix_mulVec_univ ((torusDiffMatrix U)ᴴ * torusDiffMatrix U) (toFun u)) (x, i))

end LatticeGauge
