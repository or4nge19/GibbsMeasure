/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import Mathlib.Algebra.Module.ZLattice.Summable
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.ContinuousMap.Periodic

/-!
# Poisson's summation formula on `ℝᵈ`

For `f : EuclideanSpace ℝ ι → ℂ`, `ι` finite, write `n̂ = (n i)ᵢ` for the point of the integer
lattice `ℤ^ι ⊆ ℝ^ι` given by `n : ι → ℤ`. We prove

  `∑' n, f (x + n̂) = ∑' m, 𝓕 f m̂ · 𝐞 ⟪x, m̂⟫`,

the `d`-dimensional form of Mathlib's `Real.tsum_eq_tsum_fourier`:

* `EuclideanSpace.tsum_eq_tsum_fourier`: for continuous `f` whose lattice translates are
  summable uniformly on compacts and whose Fourier transform is summable on the lattice;
* `EuclideanSpace.tsum_eq_tsum_fourier_of_rpow_decay`: for continuous `f` with `f` and `𝓕 f`
  both `O(‖x‖^{-b})` at infinity, `b > d` (Stein–Weiss, Corollary VII.2.6);
* `SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace`: for Schwartz functions.

The proof is the one-dimensional one. The periodization `F(x) = ∑' n, f (x + n̂)` is a continuous
function on the torus `UnitAddTorus ι = ℝ^ι / ℤ^ι` (`EuclideanSpace.exists_periodization`); its
Fourier coefficients are the values `𝓕 f m̂` (`EuclideanSpace.mFourierCoeff_periodization`), by
unfolding the integral over the unit cell along the fundamental domain of `ℤ^ι`
(`ZSpan.isAddFundamentalDomain`); and a continuous function on the torus with summable Fourier
coefficients is the sum of its Fourier series
(`UnitAddTorus.hasSum_mFourier_series_apply_of_summable`).

## References

* [E. M. Stein, G. Weiss, *Introduction to Fourier analysis on Euclidean spaces*][SteinWeiss1971]
* Larry Guth, *Fourier analysis notes*, Theorems 4–7 (2015).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Complex Module Topology Asymptotics
open scoped Real FourierTransform InnerProductSpace SchwartzMap

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-! ### The lattice and the torus -/

omit [Fintype ι] in
/-- `(x i)ᵢ ↦ (x i mod 1)ᵢ`, the quotient map `ℝ^ι → ℝ^ι / ℤ^ι`, is an open quotient map. -/
theorem isOpenQuotientMap_toUnitAddTorus :
    IsOpenQuotientMap fun (x : EuclideanSpace ℝ ι) (i : ι) ↦ (x i : UnitAddCircle) := by
  have h : IsOpenQuotientMap (Pi.map fun (_ : ι) (t : ℝ) ↦ (t : UnitAddCircle)) :=
    IsOpenQuotientMap.piMap fun _ ↦ QuotientAddGroup.isOpenQuotientMap_mk
  exact h.comp (PiLp.homeomorph 2 fun _ : ι ↦ ℝ).isOpenQuotientMap

omit [Fintype ι] in
theorem toUnitAddTorus_eq_iff {x y : EuclideanSpace ℝ ι} :
    ((fun i ↦ (x i : UnitAddCircle)) = fun i ↦ (y i : UnitAddCircle)) ↔
      ∃ n : ι → ℤ, y = x + WithLp.toLp 2 fun i ↦ (n i : ℝ) := by
  constructor
  · intro h
    have : ∀ i, ∃ k : ℤ, y i = x i + k := fun i ↦ by
      obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 (congrFun h i))
      exact ⟨k, by rw [zsmul_one] at hk; linarith⟩
    choose n hn using this
    exact ⟨n, by ext i; simp [hn i]⟩
  · rintro ⟨n, rfl⟩
    funext i
    simp

/-- The characters of the torus, read on `ℝ^ι`: `z ↦ zᵐ` is `x ↦ 𝐞 ⟪x, m̂⟫`. -/
theorem mFourier_toUnitAddTorus (m : ι → ℤ) (x : EuclideanSpace ℝ ι) :
    UnitAddTorus.mFourier m (fun i ↦ (x i : UnitAddCircle)) =
      (𝐞 ⟪x, WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ : ℂ) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, fourier_coe_apply,
    Real.fourierChar_apply, PiLp.inner_apply, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, Function.comp_apply]
  push_cast
  ring

/-- `𝐞 (-⟪x, m̂⟫)` is invariant under the translations of `ℤ^ι`. -/
theorem fourierChar_neg_inner_add (m n : ι → ℤ) (x : EuclideanSpace ℝ ι) :
    𝐞 (-⟪x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ), WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ) =
      𝐞 (-⟪x, WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ) := by
  have h : ⟪WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ), WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ =
      ((∑ i, n i * m i : ℤ) : ℝ) := by
    simp [PiLp.inner_apply, mul_comm]
  have h1 (k : ℤ) : 𝐞 (k : ℝ) = 1 := by rw [Real.fourierChar_apply', Circle.exp_two_pi_mul_int]
  rw [inner_add_left, neg_add, AddChar.map_add_eq_mul, h, ← Int.cast_neg, h1, mul_one]


/-! ### The periodization -/

variable {f : C(EuclideanSpace ℝ ι, ℂ)}

/-- The periodization `∑' n, f (x + n̂)` of `f` over `ℤ^ι` descends to a continuous function on the
torus, when the translates of `f` are summable uniformly on compact sets. -/
theorem exists_periodization
    (hf : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ ι), Summable fun n : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))).restrict K‖) :
    ∃ F : C(UnitAddTorus ι, ℂ), ∀ x : EuclideanSpace ℝ ι,
      F (fun i ↦ (x i : UnitAddCircle)) =
        ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) := by
  set G : C(EuclideanSpace ℝ ι, ℂ) :=
    ∑' n : ι → ℤ, f.comp (ContinuousMap.addRight (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))
  have hG : ∀ x, G x = ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) := fun x ↦ by
    rw [← ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hf) x]
    rfl
  set q : C(EuclideanSpace ℝ ι, UnitAddTorus ι) :=
    ⟨fun x i ↦ (x i : UnitAddCircle), isOpenQuotientMap_toUnitAddTorus.continuous⟩
  have hfac : Function.FactorsThrough G q := by
    intro x y hxy
    obtain ⟨k, rfl⟩ := toUnitAddTorus_eq_iff.1 hxy
    rw [hG, hG]
    refine ((Equiv.addLeft k).tsum_eq
      (fun n ↦ f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))).symm.trans (tsum_congr fun n ↦ ?_)
    congr 1
    ext i
    simp [add_assoc]
  have hq : Topology.IsQuotientMap q := isOpenQuotientMap_toUnitAddTorus.isQuotientMap
  refine ⟨hq.lift G hfac, fun x ↦ ?_⟩
  rw [← hG]
  exact DFunLike.congr_fun (hq.lift_comp G hfac) x


/-- The Fourier coefficients of the periodization of `f` are the values of `𝓕 f` on the lattice
`ℤ^ι`. -/
theorem mFourierCoeff_periodization
    (hf : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ ι), Summable fun n : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))).restrict K‖)
    {F : C(UnitAddTorus ι, ℂ)} (hF : ∀ x : EuclideanSpace ℝ ι,
      F (fun i ↦ (x i : UnitAddCircle)) =
        ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))
    (m : ι → ℤ) :
    UnitAddTorus.mFourierCoeff F m =
      𝓕 (f : EuclideanSpace ℝ ι → ℂ) (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)) := by
  classical
  set L : (ι → ℤ) → EuclideanSpace ℝ ι := fun n ↦ WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ) with hL
  -- the lattice `ℤ^ι` of `ι → ℝ`, its fundamental domain `Q'` and the cell `Q`
  set b := Pi.basisFun ℝ ι
  have hfd : IsAddFundamentalDomain (Submodule.span ℤ (Set.range b)).toAddSubgroup
      (ZSpan.fundamentalDomain b) volume := ZSpan.isAddFundamentalDomain' b volume
  set Q : Set (ι → ℝ) := Set.pi univ fun _ ↦ Ioc (0 : ℝ) 1
  set Q' : Set (ι → ℝ) := Set.pi univ fun _ ↦ Ico (0 : ℝ) 1
  have hQ' : ZSpan.fundamentalDomain b = Q' := ZSpan.fundamentalDomain_pi_basisFun
  rw [hQ'] at hfd
  have hQQ' : Q =ᵐ[volume] Q' := by
    rw [volume_pi]
    exact (Measure.univ_pi_Ioc_ae_eq_Icc).trans Measure.univ_pi_Ico_ae_eq_Icc.symm
  have hQIcc : Q ⊆ Icc 0 1 := fun y hy ↦ ⟨fun i ↦ (hy i (mem_univ i)).1.le,
    fun i ↦ (hy i (mem_univ i)).2⟩
  have hQ'Icc : Q' ⊆ Icc 0 1 := fun y hy ↦ ⟨fun i ↦ (hy i (mem_univ i)).1,
    fun i ↦ (hy i (mem_univ i)).2.le⟩
  have hvolQ : volume Q = 1 := by simp [Q, volume_pi_pi]
  have hvolQ' : volume Q' = 1 := by simp [Q', volume_pi_pi]
  -- the uniform bounds on the translates
  set K : TopologicalSpace.Compacts (EuclideanSpace ℝ ι) :=
    ⟨WithLp.toLp 2 '' Icc (0 : ι → ℝ) 1, isCompact_Icc.image (PiLp.continuous_toLp 2 _)⟩
  set c : (ι → ℤ) → ℝ := fun n ↦ ‖(f.comp (ContinuousMap.addRight (L n))).restrict K‖
  have hc : Summable c := hf K
  have hbound : ∀ n, ∀ y ∈ Icc (0 : ι → ℝ) 1, ‖f (WithLp.toLp 2 y + L n)‖ ≤ c n :=
    fun n y hy ↦ by
      have := ((f.comp (ContinuousMap.addRight (L n))).restrict K).norm_coe_le_norm
        ⟨WithLp.toLp 2 y, mem_image_of_mem _ hy⟩
      exact this
  -- the integrand
  set h : EuclideanSpace ℝ ι → ℂ := fun v ↦ (𝐞 (-⟪v, L m⟫_ℝ) : ℂ) * f v with hh
  have hcont : Continuous h := by fun_prop
  have hnorm : ∀ v, ‖h v‖ = ‖f v‖ := fun v ↦ by simp [h]
  -- `ℤ^ι` as the `ℤ`-span of the standard basis
  set E' : (ι → ℤ) ≃ (Submodule.span ℤ (Set.range b)).toAddSubgroup :=
    (b.restrictScalars ℤ).equivFun.symm.toEquiv
  have hE' : ∀ n, (E' n : ι → ℝ) = Int.cast ∘ n := fun n ↦ by
    ext j
    change ((b.restrictScalars ℤ).equivFun.symm n : ι → ℝ) j = _
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
    simp_rw [Submodule.coe_smul, Basis.restrictScalars_apply]
    simp [b, Pi.single_apply]
  have hshift : ∀ (n : ι → ℤ) (y : ι → ℝ),
      WithLp.toLp 2 ((E' n : ι → ℝ) + y) = WithLp.toLp 2 y + L n := fun n y ↦ by
    rw [hE']
    ext i
    simp [L, add_comm]
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := E'.symm.injective.countable
  have hMQ : MeasurableSet Q := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  have hMQ' : MeasurableSet Q' := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico
  -- `h ∘ toLp` is integrable on `ι → ℝ`, by unfolding along the fundamental domain
  have hint : Integrable (fun y : ι → ℝ ↦ h (WithLp.toLp 2 y)) volume := by
    refine ⟨(hcont.comp (PiLp.continuous_toLp 2 _)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, hfd.lintegral_eq_tsum'' (fun y ↦ ‖h (WithLp.toLp 2 y)‖ₑ)]
    have hterm : ∀ γ : (Submodule.span ℤ (Set.range b)).toAddSubgroup,
        ∫⁻ y in Q', ‖h (WithLp.toLp 2 (γ +ᵥ y))‖ₑ ≤ ENNReal.ofReal (c (E'.symm γ)) := by
      intro γ
      calc ∫⁻ y in Q', ‖h (WithLp.toLp 2 (γ +ᵥ y))‖ₑ
          ≤ ∫⁻ _ in Q', ENNReal.ofReal (c (E'.symm γ)) := by
            refine setLIntegral_mono' hMQ' fun y hy ↦ ?_
            have hγ : γ +ᵥ y = (E' (E'.symm γ) : ι → ℝ) + y := by
              rw [Equiv.apply_symm_apply]; rfl
            rw [hγ, hshift, ← ofReal_norm, hnorm]
            exact ENNReal.ofReal_le_ofReal (hbound _ y (hQ'Icc hy))
        _ = ENNReal.ofReal (c (E'.symm γ)) := by
            rw [setLIntegral_const, hvolQ', mul_one]
    calc ∑' γ : (Submodule.span ℤ (Set.range b)).toAddSubgroup,
          ∫⁻ y in Q', ‖h (WithLp.toLp 2 (γ +ᵥ y))‖ₑ
        ≤ ∑' γ : (Submodule.span ℤ (Set.range b)).toAddSubgroup,
            ENNReal.ofReal (c (E'.symm γ)) := ENNReal.tsum_le_tsum hterm
      _ = ∑' n, ENNReal.ofReal (c n) :=
          E'.symm.tsum_eq fun n ↦ ENNReal.ofReal (c n)
      _ = ENNReal.ofReal (∑' n, c n) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) hc).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  -- the cell integral of each translate
  have hInt : ∀ n, Integrable (fun y : ι → ℝ ↦ h (WithLp.toLp 2 y + L n)) (volume.restrict Q) :=
    fun n ↦ ((hcont.comp ((PiLp.continuous_toLp 2 _).add continuous_const)).continuousOn
      |>.integrableOn_compact isCompact_Icc).mono_set hQIcc
  have hSum : Summable fun n ↦ ∫ y in Q, ‖h (WithLp.toLp 2 y + L n)‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hc
    calc ∫ y in Q, ‖h (WithLp.toLp 2 y + L n)‖ ≤ ∫ _ in Q, c n :=
          setIntegral_mono_on (hInt n).norm (integrableOn_const (by simp [hvolQ])) hMQ fun y hy ↦
            (hnorm _).trans_le (hbound n y (hQIcc hy))
      _ = c n := by simp [Measure.real, hvolQ]
  -- the computation
  rw [UnitAddTorus.mFourierCoeff_eq_integral F m 0]
  have hcell : {x : ι → ℝ | ∀ i, x i ∈ Ioc ((0 : ι → ℝ) i) ((0 : ι → ℝ) i + 1)} = Q := by
    ext; simp [Q]
  have step1 : ∀ y : ι → ℝ, UnitAddTorus.mFourier (-m) (fun i ↦ (y i : UnitAddCircle)) •
      F (fun i ↦ (y i : UnitAddCircle)) = ∑' n, h (WithLp.toLp 2 y + L n) := by
    intro y
    have hy := hF (WithLp.toLp 2 y)
    have hc' := mFourier_toUnitAddTorus (-m) (WithLp.toLp 2 y)
    simp only at hy hc'
    rw [hy, hc', smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hneg : (WithLp.toLp 2 (Int.cast ∘ (-m) : ι → ℝ)) =
        -WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ) := by ext i; simp
    simp only [h, L]
    rw [fourierChar_neg_inner_add, ← inner_neg_right, hneg]
  rw [hcell, setIntegral_congr_fun hMQ fun y _ ↦ step1 y,
    ← integral_tsum_of_summable_integral_norm hInt hSum]
  have step3 : ∀ n, ∫ y in Q, h (WithLp.toLp 2 y + L n) =
      ∫ y in Q', h (WithLp.toLp 2 ((E' n : ι → ℝ) + y)) := fun n ↦ by
    rw [setIntegral_congr_set hQQ']
    simp only [hshift]
  simp only [step3]
  have step4 := hfd.integral_eq_tsum'' (fun y ↦ h (WithLp.toLp 2 y)) hint
  rw [← E'.tsum_eq] at step4
  simp only [AddSubgroup.vadd_def, vadd_eq_add] at step4
  rw [← step4]
  have step5 : ∫ y : ι → ℝ, h (WithLp.toLp 2 y) = ∫ v, h v :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp ι).symm.integral_comp' h
  rw [step5, Real.fourier_eq]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp only [h, Circle.smul_def, smul_eq_mul]
  rfl

/-! ### Poisson summation -/

/-- **Poisson's summation formula** on `ℝ^ι`, most general form: if the translates of a continuous
`f` by `ℤ^ι` are summable uniformly on compact sets and `𝓕 f` is summable on `ℤ^ι`, then
`∑' n, f (x + n̂) = ∑' m, 𝓕 f m̂ · 𝐞 ⟪x, m̂⟫`. -/
theorem tsum_eq_tsum_fourier
    (hf : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ ι), Summable fun n : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))).restrict K‖)
    (hFf : Summable fun m : ι → ℤ ↦
      𝓕 (f : EuclideanSpace ℝ ι → ℂ) (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)))
    (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) =
      ∑' m : ι → ℤ, 𝓕 (f : EuclideanSpace ℝ ι → ℂ) (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)) *
        𝐞 ⟪x, WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ := by
  obtain ⟨F, hF⟩ := exists_periodization hf
  have hcoeff := mFourierCoeff_periodization hf hF
  have hsum : Summable (UnitAddTorus.mFourierCoeff F) := by
    convert hFf using 1
    exact funext hcoeff
  rw [← hF x, ← (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hsum _).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  rw [hcoeff, smul_eq_mul, mFourier_toUnitAddTorus]

omit [Fintype ι] in
/-- The lattice points `n̂` leave every compact set. -/
theorem tendsto_toLp_intCast_cofinite_cocompact [Finite ι] :
    Tendsto (fun n : ι → ℤ ↦ WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) cofinite
      (cocompact (EuclideanSpace ℝ ι)) := by
  classical
  have := Fintype.ofFinite ι
  refine tendsto_cocompact_of_tendsto_dist_comp_atTop 0 (tendsto_atTop.2 fun R ↦ ?_)
  simp only [dist_zero_right]
  have hfin : {n : ι → ℤ | ‖WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)‖ < R}.Finite := by
    refine (Set.Finite.pi fun _ : ι ↦ Set.finite_Icc (-⌈R⌉) ⌈R⌉).subset fun n hn ↦ ?_
    intro i _
    have h : |(n i : ℝ)| < R :=
      ((PiLp.norm_apply_le (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) i).trans_lt hn).trans_le'
        (by simp)
    have h' : |n i| ≤ ⌈R⌉ := by
      have := h.le.trans (Int.le_ceil R)
      exact_mod_cast this
    exact ⟨by have := abs_le.1 h'; linarith, (abs_le.1 h').2⟩
  filter_upwards [hfin.eventually_cofinite_notMem] with n hn
  exact not_lt.1 hn

/-- `∑' n, ‖n̂‖^(-b)` converges for `b > d`. -/
theorem summable_norm_toLp_intCast_rpow {b : ℝ} (hb : (Fintype.card ι : ℝ) < b) :
    Summable fun n : ι → ℤ ↦ ‖WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)‖ ^ (-b) := by
  classical
  set B := (EuclideanSpace.basisFun ι ℝ).toBasis
  set Λ := Submodule.span ℤ (Set.range B)
  set e : (ι → ℤ) ≃ Λ := (B.restrictScalars ℤ).equivFun.symm.toEquiv
  have he : ∀ n, (e n : EuclideanSpace ℝ ι) = WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ) := fun n ↦ by
    ext j
    change ((B.restrictScalars ℤ).equivFun.symm n : EuclideanSpace ℝ ι).ofLp j = _
    rw [Basis.equivFun_symm_apply, Submodule.coe_sum]
    simp_rw [Submodule.coe_smul, Basis.restrictScalars_apply]
    simp [B, Pi.single_apply]
  have hrank : finrank ℤ Λ = Fintype.card ι := finrank_eq_card_basis (B.restrictScalars ℤ)
  have hΛ := ZLattice.summable_norm_rpow Λ (-b) (by rw [hrank]; linarith)
  have := (e.summable_iff).2 hΛ
  simpa [Function.comp_def, he] using this

/-- If `f = O(‖x‖^{-b})` with `b > d`, the sup norms of the lattice translates of `f` on any
compact set are summable. -/
theorem summable_norm_restrict_comp_addRight_of_isBigO {b : ℝ}
    (hb : (Fintype.card ι : ℝ) < b)
    (hf : (f : EuclideanSpace ℝ ι → ℂ) =O[cocompact _] fun x ↦ ‖x‖ ^ (-b))
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ ι)) :
    Summable fun n : ι → ℤ ↦
      ‖(f.comp (ContinuousMap.addRight (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)))).restrict K‖ := by
  obtain ⟨c, hc0, hc⟩ := hf.exists_pos
  obtain ⟨K₀, hK₀, hR₀⟩ := hasBasis_cocompact.eventually_iff.1 hc.bound
  obtain ⟨R₀, hK₀R₀⟩ := hK₀.isBounded.subset_closedBall 0
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall 0
  have hb0 : 0 < b := lt_of_le_of_lt (Nat.cast_nonneg _) hb
  refine Summable.of_norm_bounded_eventually
    ((summable_norm_toLp_intCast_rpow hb).mul_left (c * 2 ^ b)) ?_
  have hev := (tendsto_toLp_intCast_cofinite_cocompact (ι := ι)).eventually
    (tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * (|R| + |R₀|) + 1))
  filter_upwards [hev] with n hn
  set v := WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)
  have hv0 : 0 < ‖v‖ := by have := abs_nonneg R; have := abs_nonneg R₀; linarith
  rw [norm_norm, ContinuousMap.norm_le _ (by positivity)]
  rintro ⟨y, hy⟩
  have hyR : ‖y‖ ≤ |R| := by
    have := hR hy
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact this.trans (le_abs_self R)
  have hyv : ‖v‖ / 2 ≤ ‖y + v‖ := by
    have := norm_sub_norm_le v (-y)
    rw [sub_neg_eq_add, add_comm, norm_neg] at this
    have := abs_nonneg R₀
    linarith
  have hR₀' : y + v ∉ K₀ := fun hmem ↦ by
    have := hK₀R₀ hmem
    rw [Metric.mem_closedBall, dist_zero_right] at this
    have := le_abs_self R₀; have := abs_nonneg R; linarith
  have h1 := hR₀ hR₀'
  rw [Real.norm_of_nonneg (by positivity)] at h1
  calc ‖((f.comp (ContinuousMap.addRight v)).restrict K) ⟨y, hy⟩‖ = ‖f (y + v)‖ := rfl
    _ ≤ c * ‖y + v‖ ^ (-b) := h1
    _ ≤ c * (‖v‖ / 2) ^ (-b) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by positivity) hyv
          (by linarith)) hc0.le
    _ = c * 2 ^ b * ‖v‖ ^ (-b) := by
        rw [Real.div_rpow (norm_nonneg _) zero_le_two, Real.rpow_neg zero_le_two,
          div_eq_mul_inv, inv_inv]
        ring

/-- **Poisson's summation formula** on `ℝ^ι`, assuming that `f` and `𝓕 f` both decay as
`‖x‖^{-b}` for some `b > d` (Stein–Weiss, Corollary VII.2.6). -/
theorem tsum_eq_tsum_fourier_of_rpow_decay {f : EuclideanSpace ℝ ι → ℂ} (hc : Continuous f)
    {b : ℝ} (hb : (Fintype.card ι : ℝ) < b) (hf : f =O[cocompact _] fun x ↦ ‖x‖ ^ (-b))
    (hFf : 𝓕 f =O[cocompact _] fun x ↦ ‖x‖ ^ (-b)) (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) =
      ∑' m : ι → ℤ, 𝓕 f (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)) *
        𝐞 ⟪x, WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ :=
  tsum_eq_tsum_fourier (f := ⟨f, hc⟩) (summable_norm_restrict_comp_addRight_of_isBigO hb hf)
    (summable_of_isBigO (summable_norm_toLp_intCast_rpow hb)
      (hFf.comp_tendsto tendsto_toLp_intCast_cofinite_cocompact)) x

end EuclideanSpace

/-- **Poisson's summation formula** for Schwartz functions on `ℝ^ι`. -/
theorem SchwartzMap.tsum_eq_tsum_fourier_euclideanSpace {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (x : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, f (x + WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) =
      ∑' m : ι → ℤ, 𝓕 f (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)) *
        𝐞 ⟪x, WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ)⟫_ℝ :=
  EuclideanSpace.tsum_eq_tsum_fourier_of_rpow_decay f.continuous
    (b := Fintype.card ι + 1) (by linarith) (f.isBigO_cocompact_rpow _)
    ((𝓕 f).isBigO_cocompact_rpow _) x

namespace EuclideanSpace

variable {ι : Type*} [Fintype ι]

/-- `‖x + ξ‖^{-b} = O(‖x‖^{-b})` at infinity, for `b ≥ 0`. -/
theorem isBigO_norm_add_rpow_neg (ξ : EuclideanSpace ℝ ι) {b : ℝ} (hb : 0 ≤ b) :
    (fun x : EuclideanSpace ℝ ι ↦ ‖x + ξ‖ ^ (-b)) =O[cocompact _] fun x ↦ ‖x‖ ^ (-b) := by
  refine Asymptotics.IsBigO.of_bound (2 ^ b) ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (2 * ‖ξ‖ + 1)] with x hx
  have hx0 : 0 < ‖x‖ := by have := norm_nonneg ξ; linarith
  have hxξ : ‖x‖ / 2 ≤ ‖x + ξ‖ := by
    have := norm_sub_norm_le x (-ξ)
    rw [sub_neg_eq_add, norm_neg] at this
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ‖x + ξ‖ ^ (-b) ≤ (‖x‖ / 2) ^ (-b) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hxξ (by linarith)
    _ = 2 ^ b * ‖x‖ ^ (-b) := by
        rw [Real.div_rpow (norm_nonneg _) zero_le_two, Real.rpow_neg zero_le_two,
          div_eq_mul_inv, inv_inv, mul_comm]

/-- The Fourier transform of a modulated function: `𝓕 (𝐞 (-⟪·, ξ⟫) f) w = 𝓕 f (w + ξ)`. -/
theorem fourier_fourierChar_neg_inner_mul (f : EuclideanSpace ℝ ι → ℂ)
    (ξ w : EuclideanSpace ℝ ι) :
    𝓕 (fun x ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * f x) w = 𝓕 f (w + ξ) := by
  simp only [Real.fourier_eq, Circle.smul_def, smul_eq_mul, ← mul_assoc]
  congr 1 with v
  rw [inner_add_right, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul, mul_comm (𝐞 _ : ℂ)]

/-- **Poisson summation, sampling form**: the lattice Fourier series of the samples of `f` is the
periodization of `𝓕 f`, `∑' n, f n̂ 𝐞 (-⟪n̂, ξ⟫) = ∑' m, 𝓕 f (m̂ + ξ)`, when `f` and `𝓕 f` decay
as `‖x‖^{-b}`, `b > d`. -/
theorem tsum_fourierChar_mul_eq_tsum_fourier_add {f : EuclideanSpace ℝ ι → ℂ}
    (hc : Continuous f) {b : ℝ} (hb : (Fintype.card ι : ℝ) < b)
    (hf : f =O[cocompact _] fun x ↦ ‖x‖ ^ (-b)) (hFf : 𝓕 f =O[cocompact _] fun x ↦ ‖x‖ ^ (-b))
    (ξ : EuclideanSpace ℝ ι) :
    ∑' n : ι → ℤ, (𝐞 (-⟪WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ), ξ⟫_ℝ) : ℂ) *
        f (WithLp.toLp 2 (Int.cast ∘ n : ι → ℝ)) =
      ∑' m : ι → ℤ, 𝓕 f (WithLp.toLp 2 (Int.cast ∘ m : ι → ℝ) + ξ) := by
  have hb0 : 0 ≤ b := (Nat.cast_nonneg _).trans hb.le
  set g : EuclideanSpace ℝ ι → ℂ := fun x ↦ (𝐞 (-⟪x, ξ⟫_ℝ) : ℂ) * f x
  have hg : g =O[cocompact _] fun x ↦ ‖x‖ ^ (-b) :=
    (Asymptotics.isBigO_of_le _ fun x ↦ by simp [g]).trans hf
  have hFg : 𝓕 g =O[cocompact _] fun x ↦ ‖x‖ ^ (-b) := by
    have : 𝓕 g = fun w ↦ 𝓕 f (w + ξ) := funext (fourier_fourierChar_neg_inner_mul f ξ)
    rw [this]
    have ht : Tendsto (fun w ↦ w + ξ) (cocompact (EuclideanSpace ℝ ι)) (cocompact _) :=
      (Homeomorph.addRight ξ).map_cocompact.le
    exact (hFf.comp_tendsto ht).trans (isBigO_norm_add_rpow_neg ξ hb0)
  have := tsum_eq_tsum_fourier_of_rpow_decay (by fun_prop) hb hg hFg 0
  simp only [zero_add, inner_zero_left, AddChar.map_zero_eq_one, Circle.coe_one, mul_one] at this
  rw [this]
  exact tsum_congr fun m ↦ fourier_fourierChar_neg_inner_mul f ξ _

end EuclideanSpace
