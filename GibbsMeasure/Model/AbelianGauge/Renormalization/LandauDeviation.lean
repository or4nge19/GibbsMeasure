/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineFluctuationKernel
public import GibbsMeasure.Mathlib.Probability.Moments.QuadraticDomination
public import GibbsMeasure.Model.ChamberDirac.PhotonCubeIncidence
public import GibbsMeasure.Model.AbelianGauge.TowerZeroFlux
public import GibbsMeasure.Model.AbelianGauge.ZeroFluxWick
public import GibbsMeasure.Model.AbelianGauge.Renormalization.StoppingScale
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Local quadratic deviations for the Landau photon field under the zero-flux law -/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory AffineSignedPerm LatticeGauge
  LatticeGauge.Abelian
open scoped ENNReal RealInnerProductSpace

namespace LatticeGauge.Abelian

/-- Every subfamily of the orthonormal tower coordinates has a multivariate Gaussian Laplace
majorant under any curvature measure with Gaussian domination on exact cochains. -/
theorem lintegral_exp_dotProduct_towerBasisCoord_le {ι κ : Type*} [Fintype ι] [LinearOrder ι]
    [Fintype κ] (L : ℕ) [NeZero L] (hL : Odd L) (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (k N : ℕ) [NeZero N] {T : Type*} [Fintype T] (a : T ↪ TowerBasisIndex ι L κ N k)
    (μ : Measure (EuclideanSpace ℝ (LatticePlaquette (ι → ZMod (towerSize L N k)) ι)))
    (hμ : ∀ v, ∫⁻ F, ENNReal.ofReal (Real.exp ⟪v, F⟫) ∂μ ≤ ENNReal.ofReal (Real.exp
      (‖(exactCurvatureSpace ι (towerSize L N k)).starProjection v‖ ^ 2 / 2))) :
    let Z := fun F c ↦ towerBasisCoord ι L b k N (fun l ↦ towerCoordOf ι L k N F (.inr l)) (a c)
    Measurable Z ∧ ∀ y, ∫⁻ F, ENNReal.ofReal (Real.exp (y ⬝ᵥ Z F)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((y ⬝ᵥ y) / 2)) := by
  intro Z
  obtain ⟨φ, hφ, -, hZ⟩ := exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner b hL k N
  have h₁ (v) := (hμ v).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((exactCurvatureSpace ι (towerSize L N k)).norm_starProjection_apply_le v) 2) (by norm_num))))
  have h := lintegral_exp_dotProduct_orthonormal_le (μ := μ) (hφ.comp a a.injective) h₁
  have he : (fun F c ↦ ⟪(φ ∘ a) c, F⟫) = Z :=
    funext fun F ↦ funext fun c ↦ (hZ (a c) F).symm
  exact he ▸ h

/-- The normalized Landau field restricted to one cube, expressed in unscaled basis
coordinates. Its squared physical fluctuation is the displayed square multiplied by `L⁻ʲ`. -/
theorem measure_cube_landau_square_le {I : Type*} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → I → ℝ} (hZ : Measurable Z)
    (h : ∀ y : I → ℝ, ∫⁻ F, ENNReal.ofReal (Real.exp (y ⬝ᵥ Z F)) ∂μ ≤
      ENNReal.ofReal (Real.exp ((y ⬝ᵥ y) / 2)))
    {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
    (p : (Fin 3 → ℤ) →+ X) (x₀ : X) (ℓ : ℕ) [NeZero ℓ] (hℓ : 3 ≤ ℓ)
    (K : Matrix (LatticeLink X (Fin 3)) I ℝ) {R C : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hr : ∀ l, ∑ u, |K l u| ≤ R) (hc : ∀ u, ∑ l, |K l u| ≤ C) :
    let E := photonCube p x₀ ℓ
    let B := univ.filter fun l : X × Fin 3 ↦ l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
    μ {F | 16 * R ^ 2 * (ℓ : ℝ) ^ 3 < ∑ l ∈ B, ((K *ᵥ Z F) ⟨l.1, l.2⟩) ^ 2} ≤
      ENNReal.ofReal (Real.exp (-(2 * R / C * ℓ ^ 3))) := by
  intro E B
  let P : Matrix B I ℝ := fun l u ↦ K ⟨l.1.1, l.1.2⟩ u
  have hcol (u) : ∑ l, |P l u| ≤ C := by
    calc
      _ = ∑ l ∈ B, |K ⟨l.1, l.2⟩ u| := sum_coe_sort B _
      _ ≤ ∑ l : X × Fin 3, |K ⟨l.1, l.2⟩ u| :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ abs_nonneg _
      _ = ∑ l, |K l u| := Equiv.sum_comp LatticeLink.equivProd.symm (fun l ↦ |K l u|)
      _ ≤ _ := hc u
  have hcard : (Fintype.card B : ℝ) ≤ 4 * (ℓ : ℝ) ^ 3 := by
    rw [Fintype.card_coe]
    have h1 := card_links_meeting_photonCube_le p x₀ ℓ
    change B.card ≤ 3 * (ℓ ^ 3 + ℓ ^ 2) at h1
    exact_mod_cast h1.trans (by nlinarith only [Nat.mul_le_mul_right (ℓ ^ 2) hℓ])
  let d := (4 * R * C)⁻¹
  have hd : 0 < d := by dsimp [d]; positivity
  have ht := measure_mulVec_sq_ge_of_row_col_sum_le hZ h P hC.le (fun l ↦ hr _) hcol hd.le
    (show 4 * d * (R * C) ≤ 1 by dsimp [d]; field_simp; ring_nf; try rfl) (16 * R ^ 2 * ℓ ^ 3)
  refine le_trans (measure_mono ?_)
    (ht.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)))
  · intro F hF
    change 16 * R ^ 2 * (ℓ : ℝ) ^ 3 < ∑ l ∈ B, ((K *ᵥ Z F) ⟨l.1, l.2⟩) ^ 2 at hF
    exact hF.le.trans_eq (sum_coe_sort B _).symm
  calc
    _ ≤ 2 * d * (4 * (ℓ : ℝ) ^ 3 * R ^ 2) - d * (16 * R ^ 2 * ℓ ^ 3) := by gcongr
    _ = _ := by dsimp only [d]; field_simp; ring

/-- A single exact curvature excites any chosen orthonormal mode of a layer. The
resulting Landau field is nonconstant on the actual exact-curvature space, even at unit mesh. -/
theorem exists_exactCurvature_landau_layer_ne_zero {κ : Type*} [Fintype κ]
    (L : ℕ) [NeZero L] (hL : Odd L) (h3 : 3 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N] (j : Fin k)
    (hm : 2 ≤ towerSize L N j.rev)
    (u : (Fin 3 → ZMod (towerSize L N j.rev)) × κ ⊕
      NoncentralFace (Fin 3) L (towerSize L N j.rev)) :
    let i := j.rev
    let K := landauFluctuationKernel (L ^ (j : ℕ)) L (towerSize L N i) j b
    let Z := fun F z ↦ towerBasisCoord (Fin 3) L b k N
      (fun l ↦ towerCoordOf (Fin 3) L k N F (.inr l)) ⟨i, z⟩
    ∃ F ∈ exactCurvatureSpace (Fin 3) (towerSize L N k), ∃ x, (K *ᵥ Z F) x ≠ (K *ᵥ Z 0) x := by
  classical
  intro i K Z
  obtain ⟨φ, hφ, hF, hZ⟩ := exists_orthonormal_towerBasisCoord_towerCoordOf_eq_inner b hL k N
  have hrow : Z (φ ⟨i, u⟩) = Pi.single u 1 := by
    funext z
    rw [show Z (φ ⟨i, u⟩) z = ⟪φ ⟨i, z⟩, φ ⟨i, u⟩⟫ from hZ _ _, orthonormal_iff_ite.1 hφ]
    by_cases hz : z = u <;> simp [hz, Ne.symm]
  have hz : Z 0 = 0 := funext fun z ↦ (hZ ⟨i, z⟩ 0).trans (inner_zero_right _)
  have hn := Nat.le_mul_of_pos_left L (pow_pos (NeZero.pos L) (j : ℕ))
  obtain ⟨x, hx⟩ := (physical_weakenedFluctuation_eq_and_columns_ne_zero (n := L ^ (j : ℕ))
    (N := towerSize L N i) (M := L) (K := towerSize L N i) (M' := 1) (K' := 1)
    (j := (j : ℕ)) hL rfl ((by omega : 2 ≤ L).trans hn) hm b).2 u
  refine ⟨φ ⟨i, u⟩, hF _, x, ?_⟩
  simpa only [hrow, hz, Matrix.mulVec_single_one, Matrix.col_apply, Matrix.mulVec_zero,
    Pi.zero_apply] using hx

/-- The event of Proposition 6.2 in the orthonormal fluctuation coordinates. At level
`j` the physical photon field is `(√(Lʲ))⁻¹ Kⱼ ζⱼ`. The filtration of the tower is
indexed from the terminal side, hence the reverse index into its fluctuation coordinates. -/
def towerLandauGood {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (J ℓ : ℕ) (hJ : J ≤ k) (R : ℝ) : Set (TowerBasisIndex (Fin 3) L κ N k → ℝ) :=
  {ζ | ∀ j : Fin J,
    let i := (j.castLE hJ).rev
    let n := L ^ (j : ℕ)
    let m := towerSize L N i
    let K := landauFluctuationKernel n L m j b
    ∀ x : Fin 3 → ZMod (n * (L * m)),
      let p := ZMod.torusCast (n * (L * m)) (ι := Fin 3)
      let E := photonCube p x ℓ
      let B := univ.filter fun l : (Fin 3 → ZMod (n * (L * m))) × Fin 3 ↦
        l.1 ∈ E ∨ l.1 + p (Pi.single l.2 1) ∈ E
      ∑ l ∈ B, ((Real.sqrt n)⁻¹ * (K *ᵥ fun u ↦ ζ ⟨i, u⟩) ⟨l.1, l.2⟩) ^ 2 ≤
        (n : ℝ)⁻¹ * (16 * R ^ 2 * (ℓ : ℝ) ^ 3)}

/-- The Landau good event is closed in the native product of tower coordinates. -/
theorem isClosed_towerLandauGood {κ : Type*} [Fintype κ] (L : ℕ) [NeZero L]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (J ℓ : ℕ) (hJ : J ≤ k) (R : ℝ) : IsClosed (towerLandauGood L b k N J ℓ hJ R) := by
  simp only [towerLandauGood, Set.ofPred_forall]
  apply isClosed_iInter
  intro j
  apply isClosed_iInter
  intro x
  apply isClosed_le _ continuous_const
  dsimp only [Matrix.mulVec, dotProduct]
  fun_prop

/-- The cutoff ceiling in Proposition 6.2 converts the one-block rate into
`v₀ ^ (6 p₀)` simultaneously at every included scale. -/
theorem rpow_six_mul_le_cube_div_pow {L : ℕ} (hL : 1 < L) {v p : ℝ} (hv : 0 < v)
    (j : Fin ⌈2 * p * Real.logb L v⌉₊) :
    let J := ⌈2 * p * Real.logb L v⌉₊
    v ^ (6 * p) ≤ (((L : ℝ) ^ (2 * J)) / ((L : ℝ) ^ (j : ℕ))) ^ 3 := by
  intro J
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hL0 := zero_lt_one.trans hL'
  have hvJ : v ^ (2 * p) ≤ (L : ℝ) ^ J := by
    rw [← Real.rpow_natCast]
    calc
      _ = (L : ℝ) ^ (2 * p * Real.logb L v) := by
        rw [mul_comm (2 * p), Real.rpow_mul hL0.le, Real.rpow_logb hL0 hL'.ne' hv]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL'.le (Nat.le_ceil _)
  have hsmall : (L : ℝ) ^ J ≤ (L : ℝ) ^ (2 * J) / (L : ℝ) ^ (j : ℕ) := by
    rw [le_div_iff₀ (pow_pos hL0 _), ← pow_add]
    exact pow_le_pow_right₀ hL'.le (by have hj := j.isLt; change (j : ℕ) < J at hj; omega)
  rw [show 6 * p = (2 * p) * (3 : ℕ) by push_cast; ring, Real.rpow_mul hv.le, Real.rpow_natCast]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hv.le _) (hvJ.trans hsmall) 3

/-- The exceptional probability for all Landau cubes under a jointly Gaussian-dominated
curvature measure. The number of translates is the cube of the common fine side. -/
theorem measure_compl_towerLandauGood_le {κ : Type*} [Fintype κ]
    (L : ℕ) [NeZero L] (hL : Odd L) (h3 : 3 ≤ L)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k N : ℕ) [NeZero N]
    (μ : Measure (EuclideanSpace ℝ (LatticePlaquette (Fin 3 → ZMod (towerSize L N k)) (Fin 3))))
    (hμ : ∀ v, ∫⁻ F, ENNReal.ofReal (Real.exp ⟪v, F⟫) ∂μ ≤ ENNReal.ofReal
      (Real.exp (‖(exactCurvatureSpace (Fin 3) (towerSize L N k)).starProjection v‖ ^ 2 / 2)))
    {R C : ℝ} (hR : 0 < R) (hC : 0 < C) {v p : ℝ} (hv : 0 < v)
    (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k)
    (hK : ∀ j : Fin ⌈2 * p * Real.logb L v⌉₊,
      let i := (j.castLE (by omega : ⌈2 * p * Real.logb L v⌉₊ ≤ k)).rev
      let n := L ^ (j : ℕ)
      let K := landauFluctuationKernel n L (towerSize L N i) j b
      (∀ x, ∑ u, |K x u| ≤ R) ∧ (∀ u, ∑ x, |K x u| ≤ (n : ℝ) ^ 3 * C)) :
    let J := ⌈2 * p * Real.logb L v⌉₊
    let Z := fun F ↦ towerBasisCoord (Fin 3) L b k N fun l ↦ towerCoordOf (Fin 3) L k N F (.inr l)
    μ {F | Z F ∉ towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R} ≤
      J * (towerSize L N k : ℝ≥0∞) ^ 3 *
        ENNReal.ofReal (Real.exp (-(2 * R / C * v ^ (6 * p)))) := by
  intro J Z
  have hJ : J ≤ k := by change 2 * J ≤ k at hcut; omega
  let ℓ := L ^ (2 * J)
  let n (j : Fin J) := L ^ (j : ℕ)
  let m (j : Fin J) := towerSize L N (j.castLE hJ).rev
  let X (j : Fin J) := Fin 3 → ZMod (n j * (L * m j))
  let bad (j : Fin J) (x : X j) := {F |
    let i := (j.castLE hJ).rev
    let K := landauFluctuationKernel (n j) L (m j) j b
    let a := fun u ↦ Z F ⟨i, u⟩
    let q := ZMod.torusCast (n j * (L * m j)) (ι := Fin 3)
    let E := photonCube q x ℓ
    let B := univ.filter fun l : X j × Fin 3 ↦ l.1 ∈ E ∨ l.1 + q (Pi.single l.2 1) ∈ E
    16 * R ^ 2 * (ℓ : ℝ) ^ 3 < ∑ l ∈ B, ((K *ᵥ a) ⟨l.1, l.2⟩) ^ 2}
  have cover : {F | Z F ∉ towerLandauGood L b k N J ℓ hJ R} ⊆ ⋃ j, ⋃ x, bad j x := by
    intro F hF
    by_contra hnmem
    apply hF
    intro j
    dsimp only
    intro x
    have hn : (0 : ℝ) < n j := Nat.cast_pos.2 (NeZero.pos _)
    have ht : F ∉ bad j x := fun h ↦ hnmem (Set.mem_iUnion_of_mem j (Set.mem_iUnion_of_mem x h))
    simp only [bad, Set.mem_ofPred_eq, not_lt] at ht
    simp only [mul_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← mul_sum]
    exact mul_le_mul_of_nonneg_left ht (inv_nonneg.2 hn.le)
  let D := ENNReal.ofReal (Real.exp (-(2 * R / C * v ^ (6 * p))))
  have hj (j : Fin J) (x : X j) : μ (bad j x) ≤ D := by
    let i := (j.castLE hJ).rev
    let a : ((Fin 3 → ZMod (m j)) × κ ⊕ NoncentralFace (Fin 3) L (m j)) ↪
        TowerBasisIndex (Fin 3) L κ N k :=
      ⟨fun u ↦ ⟨i, u⟩, fun _ _ e ↦ Sigma.mk.inj_iff.1 e |>.2 |> eq_of_heq⟩
    obtain ⟨hm, hl⟩ := lintegral_exp_dotProduct_towerBasisCoord_le L hL b k N a μ hμ
    have hℓ : 3 ≤ ℓ := h3.trans (Nat.le_self_pow (by have := j.isLt; omega) L)
    obtain ⟨hr, hc⟩ := hK j
    have hn : (0 : ℝ) < n j := Nat.cast_pos.2 (NeZero.pos _)
    have h := measure_cube_landau_square_le (C := (n j : ℝ) ^ 3 * C) hm hl
      (ZMod.torusCast _ (ι := Fin 3)) x ℓ hℓ
      (landauFluctuationKernel (n j) L (m j) j b) hR (mul_pos (by positivity) hC) hr hc
    apply h.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg ?_)))
    calc
      2 * R / C * v ^ (6 * p) ≤ 2 * R / C * (((ℓ : ℝ) / (n j : ℝ)) ^ 3) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [ℓ, n, Nat.cast_pow] using rpow_six_mul_le_cube_div_pow (by omega : 1 < L) hv j
      _ = _ := by field_simp
  have hside (j : Fin J) : n j * (L * m j) = towerSize L N k := by
    have hi : (j : ℕ) + (1 + ((j.castLE hJ).rev : ℕ)) = k := by simp [Fin.rev]; omega
    calc
      _ = L ^ ((j : ℕ) + (1 + ((j.castLE hJ).rev : ℕ))) * N := by
        simp [n, m, towerSize_eq, pow_add, mul_assoc]
      _ = _ := by rw [hi, towerSize_eq]
  calc
    _ ≤ _ := measure_mono cover
    _ ≤ ∑ j, ∑ x, μ (bad j x) := (measure_iUnion_fintype_le _ _).trans
      (sum_le_sum fun j _ ↦ measure_iUnion_fintype_le _ _)
    _ ≤ ∑ j : Fin J, ∑ _x : X j, D := sum_le_sum fun j _ ↦ sum_le_sum fun x _ ↦ hj j x
    _ = _ := by simp [X, hside, nsmul_eq_mul, D, mul_assoc]

/-- The exceptional bound tends to zero for every family with the logarithmic volume
growth of Proposition 6.2, as soon as the power `6 p` is strictly greater than one. -/
theorem tendsto_cube_exceptional_bound {α : Type*} {l : Filter α} {v : α → ℝ} {n : α → ℕ}
    {L p a D : ℝ} (hL : 1 < L) (hp : 1 < 6 * p) (ha : 0 < a)
    (hv : Filter.Tendsto v l Filter.atTop)
    (hn : ∀ᶠ i in l, Real.log (n i) ≤ 2 * v i + D) :
    Filter.Tendsto (fun i ↦ (⌈2 * p * Real.logb L (v i)⌉₊ : ℝ) * (n i : ℝ) ^ 3 *
      Real.exp (-(a * v i ^ (6 * p)))) l (nhds 0) := by
  let d := 2 * p / Real.log L
  have hp0 : 0 ≤ p := by linarith
  have hlog := Real.log_pos hL
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hlarge := (tendsto_rpow_atTop (sub_pos.2 hp)).comp hv
  have hdom := hlarge.eventually_ge_atTop ((d + 8) / a)
  have hlim : Filter.Tendsto (fun i ↦ Real.exp (3 * D) * Real.exp (-v i)) l (nhds 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := Real.exp (3 * D))).mul
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp hv)
  apply squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ by positivity) _ hlim
  filter_upwards [hv.eventually_ge_atTop 1, hdom, hn] with i hi hpow hsize
  have hi0 := zero_lt_one.trans_le hi
  have hJ : (⌈2 * p * Real.logb L (v i)⌉₊ : ℝ) ≤ Real.exp ((d + 1) * v i) := by
    have hc := (Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 2 * p)
      (Real.logb_nonneg hL hi))).le
    have he : 2 * p * Real.logb L (v i) = d * Real.log (v i) := by dsimp [Real.logb, d]; ring
    rw [he] at hc ⊢
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_self hi0.le) hd
    exact hc.trans ((by linarith : d * Real.log (v i) + 1 ≤ (d + 1) * v i + 1).trans
      (Real.add_one_le_exp _))
  by_cases hpos : n i = 0
  · rw [hpos, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, zero_mul]; positivity
  have hN : (0 : ℝ) < n i := Nat.cast_pos.2 (Nat.pos_of_ne_zero hpos)
  have hcube : (n i : ℝ) ^ 3 ≤ Real.exp (3 * (2 * v i + D)) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.exp_nat_mul]
    exact pow_le_pow_left₀ hN.le ((Real.exp_log hN) ▸ Real.exp_le_exp.2 hsize) _
  have H : (d + 8) * v i ≤ a * v i ^ (6 * p) := by
    change (d + 8) / a ≤ v i ^ (6 * p - 1) at hpow
    have h := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).1 hpow) hi0.le
    rw [show 6 * p = (6 * p - 1) + 1 by ring, Real.rpow_add hi0, Real.rpow_one]
    linarith only [h]
  calc
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul hJ hcube (by positivity) (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith only [H]

end LatticeGauge.Abelian

namespace AbelianGauge

open CubicalCochain

/-- Proposition 6.2(b), Step 6, at every real mass for the normalized zero-flux law.
The two constants are the suprema over every level and every unit side in `Cl`, namely
`L * M * t` with `t` odd and at least thirteen. -/
theorem zeroFlux_compl_towerLandauGood_le {L M : ℕ} [NeZero L] [NeZero M] (hL : Odd L)
    (h3 : 3 ≤ L) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (k N : ℕ) [NeZero N] (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1)
    (Mch : ℝ) {r : ℝ} (hr : 0 < r) {v p : ℝ} (hv : 0 < v)
    (hcut : 2 * ⌈2 * p * Real.logb L v⌉₊ ≤ k) :
    let S := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = M * t}
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    let C := sSup (landauWeightedColumnSums L b S)
    let J := ⌈2 * p * Real.logb L v⌉₊
    let n := towerSize L N k
    let Z := fun F ↦ towerBasisCoord (Fin 3) L b k N fun l ↦ towerCoordOf (Fin 3) L k N F (.inr l)
    let μ := (zeroFluxLaw (m := fun _ ↦ n) σ w ρ Mch r).map
      (fieldStrength (fun ν ↦ cubicProjHom (fun _ ↦ n) (Pi.single ν 1)) r 1)
    IsProbabilityMeasure μ ∧ μ {F | Z (plaquetteRelabel 2 n (WithLp.toLp 2 F)) ∉
      towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R} ≤
      J * (n : ℝ≥0∞) ^ 3 * ENNReal.ofReal (Real.exp (-(2 * R / C * v ^ (6 * p)))) := by
  intro S R C J n Z μ
  let N₀ : ℕ+ := ⟨N, NeZero.pos _⟩
  have hS : N₀ ∈ S := hN
  obtain ⟨t, ht, h13, he⟩ := hN
  have h2 : 2 ≤ N := by
    rw [he]; exact (by omega : 2 ≤ t).trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  have hn : 2 ≤ n := by
    rw [show n = L ^ k * N from towerSize_eq k]
    exact h2.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _))
  obtain ⟨hrow, hcol, hR, hC⟩ := isLUB_landauSchurSums_pos L hL h3 b hS h2
  have eR : sSup (landauRowSums L b S) = R := (lineFluctuationRowSup_toReal_eq_sSup hL h3 M b).symm
  rw [eR] at hrow hR
  have hρ' : ρ ^ 2 ≠ 1 := by
    have h := (abs_lt.1 hρ)
    nlinarith only [mul_pos (by linarith only [h.1] : 0 < 1 + ρ)
      (by linarith only [h.2] : 0 < 1 - ρ)]
  let _ := isProbabilityMeasure_zeroFluxLaw (m := fun _ ↦ n) hσσ hw hρ' Mch hr
  refine ⟨(Measure.isProbabilityMeasure_map_iff measurable_fieldStrength.aemeasurable).2
    inferInstance, ?_⟩
  let ψ := fun F : CubicalCell (Fin 3 → ZMod n) (Fin 3) 2 → ℝ ↦
    plaquetteRelabel 2 n (WithLp.toLp 2 F)
  have hψ : Measurable ψ :=
    ((plaquetteRelabel 2 n).continuous.comp (PiLp.continuous_toLp 2 _)).measurable
  have hμ := lintegral_exp_inner_map_zeroFluxLaw_le (n := 2) (m := n) hσ hσσ hw hw0 hwl hρ Mch hr
    (l := List.finRange 3) (List.nodup_finRange _) (by decide) (fun _ _ ↦ hn)
  let B := {F | Z F ∉ towerLandauGood L b k N J (L ^ (2 * J)) (by omega) R}
  change μ (ψ ⁻¹' B) ≤ _
  have hZ : Continuous Z := (continuous_towerBasisCoord b k N).comp
    (continuous_pi fun c ↦ (PiLp.continuous_apply 2 _ _).comp (continuous_towerCoordOf k N))
  have hB : MeasurableSet B :=
    ((isClosed_towerLandauGood L b k N J _ _ R).measurableSet.preimage hZ.measurable).compl
  rw [← Measure.map_apply_of_aemeasurable hψ.aemeasurable hB]
  apply measure_compl_towerLandauGood_le L hL h3 b k N (μ.map ψ) hμ hR hC hv hcut
  intro j
  let i := (j.castLE (by omega : J ≤ k)).rev
  let m : ℕ+ := ⟨towerSize L N i, NeZero.pos _⟩
  have hmem : m ∈ S := by
    refine ⟨L ^ (i : ℕ) * t, hL.pow.mul ht,
      h13.trans (Nat.le_mul_of_pos_left _ (pow_pos (NeZero.pos L) _)), ?_⟩
    change towerSize L N i = _
    rw [towerSize_eq, he]; ring
  constructor
  · intro x
    exact hrow.1 ⟨j, m, hmem, x, rfl⟩
  · intro u
    let A := landauFluctuationKernel (L ^ (j : ℕ)) L m j b
    have ha : (∑ x, |A x u|) / ((L : ℝ) ^ (j : ℕ)) ^ 3 ≤ C :=
      hcol.1 ⟨j, m, hmem, u, rfl⟩
    change (∑ x, |A x u|) ≤ ((L ^ (j : ℕ) : ℕ) : ℝ) ^ 3 * C
    rw [Nat.cast_pow, mul_comm _ C]
    exact (div_le_iff₀ (by positivity)).1 ha

/-- The bare logarithmic charge grows to infinity as the ultraviolet cutoff increases. -/
theorem tendsto_depthLogCharge_atTop {L : ℕ} (hL : 1 < L) (vK : ℝ) :
    Tendsto (depthLogCharge L vK) atTop atTop := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  have h := tendsto_atTop_add_const_left Filter.atTop vK
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by positivity : 0 < Real.log L / 2))
  apply h.congr
  intro k
  dsimp [depthLogCharge]; ring

/-- A logarithmic cutoff occupies at most half the tower for all sufficiently large depths. -/
theorem eventually_two_mul_cubeCutoff_le_depth {L : ℕ} (hL : 1 < L) (vK : ℝ)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ k : ℕ in atTop, 0 < depthLogCharge L vK k ∧
      2 * ⌈2 * p * Real.logb L (depthLogCharge L vK k)⌉₊ ≤ k := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  have hv := tendsto_depthLogCharge_atTop hL vK
  have hb := hv.eventually (Real.isLittleO_log_id_atTop.bound (by positivity : 0 < (4 * p)⁻¹))
  filter_upwards [hv.eventually_ge_atTop 1, hb,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * (vK / Real.log L + 2))]
    with k hvk hk hlarge
  let v := depthLogCharge L vK k
  have hv1 : 1 ≤ v := hvk
  refine ⟨zero_lt_one.trans_le hv1, ?_⟩
  change ‖Real.log v‖ ≤ (4 * p)⁻¹ * ‖v‖ at hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hv1),
    abs_of_nonneg (zero_le_one.trans hv1), ← div_eq_inv_mul] at hk
  have hlogv : 4 * p * Real.logb L v ≤ v / Real.log L := by
    rw [Real.logb, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [(le_div_iff₀ (by positivity)).1 hk]) hlog.le
  have hceil := (Nat.ceil_lt_add_one (mul_nonneg (by positivity : 0 ≤ 2 * p)
    (Real.logb_nonneg hL' hv1))).le
  have hsize : v / Real.log L + 2 ≤ k := by
    calc
      _ = (vK / Real.log L + 2) + k / 2 := by dsimp [v, depthLogCharge]; field_simp; ring
      _ ≤ _ := by linarith only [hlarge]
  exact_mod_cast (show 2 * (⌈2 * p * Real.logb L v⌉₊ : ℝ) ≤ k by
    linarith only [hceil, hlogv, hsize])

/-- For a fixed terminal side and terminal logarithmic charge the native tower has
`log n = 2 v₀ + log N - 2 vK` exactly, so its exceptional bound vanishes along the cutoffs. -/
theorem tendsto_cube_exceptional_bound_depthLogCharge {L N : ℕ} [NeZero N] (hL : 1 < L)
    (vK : ℝ) {p a : ℝ} (hp : 1 < 6 * p) (ha : 0 < a) :
    Filter.Tendsto (fun k : ℕ ↦
      let v := depthLogCharge L vK k
      (⌈2 * p * Real.logb L v⌉₊ : ℝ) * (towerSize L N k : ℝ) ^ 3 *
        Real.exp (-(a * v ^ (6 * p)))) Filter.atTop (nhds 0) := by
  have hL' : (1 : ℝ) < L := by exact_mod_cast hL
  have hlog := Real.log_pos hL'
  have hv := tendsto_depthLogCharge_atTop hL vK
  apply tendsto_cube_exceptional_bound (D := Real.log N - 2 * vK) hL' hp ha hv
  apply Filter.Eventually.of_forall
  intro k
  rw [towerSize_eq, Nat.cast_mul, Nat.cast_pow, Real.log_mul (pow_ne_zero _ (by positivity))
    (Nat.cast_ne_zero.2 (NeZero.ne N)), Real.log_pow, depthLogCharge]
  linarith

/-- The actual normalized curvature probability of the exceptional event tends to zero for
arbitrary real masses at the successive cutoffs and a fixed terminal side. Truncating the
number of layers to the depth defines the event also at the finitely many small cutoffs. -/
theorem tendsto_zeroFlux_compl_towerLandauGood {L M : ℕ} [NeZero L] [NeZero M] (hL : Odd L)
    (h3 : 3 ≤ L) {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L))
    (N : ℕ) [NeZero N] (hN : ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ N = M * t)
    {s : Type*} [Fintype s] [DecidableEq s] {σ : Fin 3 → Matrix s s ℂ} (hσ : ∀ μ, (σ μ).IsHermitian)
    (hσσ : ∀ μ ν, σ μ * σ ν + σ ν * σ μ = if μ = ν then 2 else 0) {w : Fin 4 → ℝ}
    (hw : ∀ i, w i ≠ 0) (hw0 : 0 ≤ w 0) (hwl : 0 ≤ w (Fin.last 3)) {ρ : ℝ} (hρ : |ρ| < 1)
    (Mch : ℕ → ℝ) {r : ℕ → ℝ} (hr : ∀ k, 0 < r k) (vK : ℝ) {p : ℝ} (hp : 1 < 6 * p) :
    let R := (lineFluctuationRowSup (Fin 3) L M b).toReal
    Tendsto (fun k : ℕ ↦
      let J := ⌈2 * p * Real.logb L (depthLogCharge L vK k)⌉₊
      let n := towerSize L N k
      let Z := fun F ↦ towerBasisCoord (Fin 3) L b k N fun l ↦ towerCoordOf (Fin 3) L k N F (.inr l)
      let μ := (zeroFluxLaw (m := fun _ ↦ n) σ w ρ (Mch k) (r k)).map
        (fieldStrength (fun ν ↦ cubicProjHom (fun _ ↦ n) (Pi.single ν 1)) (r k) 1)
      μ {F | Z (plaquetteRelabel 2 n (WithLp.toLp 2 F)) ∉
        towerLandauGood L b k N (min J k) (L ^ (2 * J)) (min_le_right ..) R}) atTop (nhds 0) := by
  intro R
  let S := {m : ℕ+ | ∃ t : ℕ, Odd t ∧ 13 ≤ t ∧ (m : ℕ) = M * t}
  let N₀ : ℕ+ := ⟨N, NeZero.pos _⟩
  have hS : N₀ ∈ S := hN
  have h2 : 2 ≤ N := by
    obtain ⟨t, -, ht, e⟩ := hN
    rw [e]; exact (by omega : 2 ≤ t).trans (Nat.le_mul_of_pos_left _ (NeZero.pos M))
  obtain ⟨-, -, hR, hC⟩ := isLUB_landauSchurSums_pos L hL h3 b hS h2
  have eR : sSup (landauRowSums L b S) = R := (lineFluctuationRowSup_toReal_eq_sSup hL h3 M b).symm
  rw [eR] at hR
  let C := sSup (landauWeightedColumnSums L b S)
  have he := tendsto_cube_exceptional_bound_depthLogCharge (N := N) (by omega : 1 < L) vK hp
    (div_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hR) hC)
  have hlim := (ENNReal.continuous_ofReal.tendsto 0).comp he
  rw [ENNReal.ofReal_zero] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) _
  filter_upwards [eventually_two_mul_cubeCutoff_le_depth (by omega : 1 < L) vK
    (by linarith : 0 < p)] with k hk
  have hb := (zeroFlux_compl_towerLandauGood_le hL h3 b k N hN hσ hσσ hw hw0 hwl hρ (Mch k)
    (hr k) hk.1 hk.2).2
  let J := ⌈2 * p * Real.logb L (depthLogCharge L vK k)⌉₊
  have hJ : J ≤ k := by have h := hk.2; change 2 * J ≤ k at h; omega
  have eqGood {i i' : ℕ} (hi : i = i') (hi₁ : i ≤ k) (hi₂ : i' ≤ k) :
      towerLandauGood L b k N i (L ^ (2 * J)) hi₁ R =
        towerLandauGood L b k N i' (L ^ (2 * J)) hi₂ R := by subst i'; rfl
  dsimp only [Function.comp_apply]
  rw [eqGood (min_eq_left hJ) _ hJ, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by positivity),
    ENNReal.ofReal_natCast]
  exact hb

end AbelianGauge

/-- info: 'LatticeGauge.Abelian.lintegral_exp_dotProduct_towerBasisCoord_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.lintegral_exp_dotProduct_towerBasisCoord_le

/-- info: 'LatticeGauge.Abelian.measure_cube_landau_square_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.measure_cube_landau_square_le

/-- info: 'LatticeGauge.Abelian.exists_exactCurvature_landau_layer_ne_zero'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.exists_exactCurvature_landau_layer_ne_zero

/-- info: 'LatticeGauge.Abelian.towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.towerLandauGood

/-- info: 'LatticeGauge.Abelian.rpow_six_mul_le_cube_div_pow'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.rpow_six_mul_le_cube_div_pow

/-- info: 'LatticeGauge.Abelian.measure_compl_towerLandauGood_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.measure_compl_towerLandauGood_le

/-- info: 'LatticeGauge.Abelian.tendsto_cube_exceptional_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.tendsto_cube_exceptional_bound

/-- info: 'AbelianGauge.zeroFlux_compl_towerLandauGood_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.zeroFlux_compl_towerLandauGood_le

/-- info: 'AbelianGauge.tendsto_cube_exceptional_bound_depthLogCharge'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.tendsto_cube_exceptional_bound_depthLogCharge

/-- info: 'LatticeGauge.Abelian.isClosed_towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.Abelian.isClosed_towerLandauGood

/-- info: 'AbelianGauge.tendsto_depthLogCharge_atTop'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.tendsto_depthLogCharge_atTop

/-- info: 'AbelianGauge.eventually_two_mul_cubeCutoff_le_depth'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.eventually_two_mul_cubeCutoff_le_depth

/-- info: 'AbelianGauge.tendsto_zeroFlux_compl_towerLandauGood'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.tendsto_zeroFlux_compl_towerLandauGood
