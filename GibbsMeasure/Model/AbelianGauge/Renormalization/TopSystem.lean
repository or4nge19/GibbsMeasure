/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShell
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PrimitiveChamber
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuation

/-!
# The common top-torus system

[CV1, §4.3] (`subsec:rgcov-top-system`, eq:rgcov-top-constants): the photon and fermion families
of a top torus form one primitive system at the common constants
`α₀ = 1/54`, `γ_w = min(γ^F, γ_P / 2)`, `C_w^{(1)} = max{C^F, C^P, 4 e^{2 γ_w} M^{27 α₀}}`, and
its projection to every odd smaller torus ([CV1, Proposition 4.2]) has the common constant
`C_w = 64 K_pol C_w^{(1)}`, `K_pol = e^{κ₀} / 36` (`Polymer.count₀`).

Replacing a family's rate by the smaller `γ_w` and its constant by the larger `C_w^{(1)}` preserves
its primitive bound (`IsPrimitiveKernel.mono`). Hence:

* `IsPrimitiveKernel.fermionProjection_top`: a fermion kernel of the top torus with constants
  `(C^F, γ^F)` projects to a kernel with `(C_w, γ_w)`;
* `IsPrimitiveKernel.photonProjection_top`: the same for a photon kernel with `(C^P, γ_P / 2)`;
* `norm_sum_fermionProjection_le_top`: a fermion polymer family with
  `C^F e^{-(κ_w + κ₀) d_M(X')}` projects to `C_w e^{-γ_w d} e^{-κ_w d_M(X)}`;
* `four_exp_le_topConst₁`: the level-zero photon derivative constant `4 e^{2 γ_w} M^{27 α₀}`
  is below `C_w^{(1)}`.
* `isPrimitiveKernelOn_weakenedSliceCovarianceRoot`: the photon family `C_k^{1/2}(s)` of
  [MB1, eq:photon-weakened-definitions], in the coordinates of the basis, is primitive along the
  sites `St(Υ)` with `(C R^{n_R}, γ / 2)` on the polydisc ([MB1,
  eq:photon-weakened-root-decay]), the photon input of the top system.

The fermion constants `(C^F, γ^F)` are existential at source strength: FBM1's
`thm:chamber-locality` gives "`a' > 0` and `0 < γ ≤ (6L)⁻¹` depending only on `ρ, L, α`", and the
fermion instances of `Renormalization/PrimitiveChamber` carry the same `∃`. The photon minimizer
family `H_k^{ph}(s)` maps coarse links to fine links: it is primitive along the support maps
"fine link ↦ its endpoints, coarse link ↦ the centre of its block" on the fine torus
(`isPrimitiveKernelOn_weakenedLineMinimizer`, `IsPrimitiveKernelOn`).

None of these constants depends on the level, side, mass, charge or background.

## References

* [CV1] *Cover agreement and common tuning* (`CVM1.tex`), §4.2–4.3, eq:rgcov-common-constant,
  eq:rgcov-top-constants.
-/

@[expose] public section

noncomputable section

open Finset

namespace AbelianGauge

/-- **The common rate** `γ_w = min(γ^F, γ_P / 2)` of the top system ([CV1,
eq:rgcov-top-constants]). -/
def topRate (γF γP : ℝ) : ℝ :=
  min γF (γP / 2)

/-- **The common top constant** `C_w^{(1)} = max{C^F, C^P, 4 e^{2 γ_w} M^{27 α₀}}`, `α₀ = 1/54`
([CV1, eq:rgcov-top-constants]). -/
def topConst₁ (CF CP γw M : ℝ) : ℝ :=
  max (max CF CP) (4 * Real.exp (2 * γw) * M ^ (27 / 54 : ℝ))

/-- **The common constant of the projected systems** `C_w = 64 K_pol C_w^{(1)}` ([CV1,
eq:rgcov-common-constant]). -/
def topConst (CF CP γw M : ℝ) : ℝ :=
  64 * Polymer.count₀ * topConst₁ CF CP γw M

theorem topRate_le_left (γF γP : ℝ) : topRate γF γP ≤ γF := min_le_left _ _

theorem topRate_le_right (γF γP : ℝ) : topRate γF γP ≤ γP / 2 := min_le_right _ _

theorem le_topConst₁_left (CF CP γw M : ℝ) : CF ≤ topConst₁ CF CP γw M :=
  (le_max_left _ _).trans (le_max_left _ _)

theorem le_topConst₁_right (CF CP γw M : ℝ) : CP ≤ topConst₁ CF CP γw M :=
  (le_max_right _ _).trans (le_max_left _ _)

/-- The level-zero photon derivative constant is below the common constant. -/
theorem four_exp_le_topConst₁ (CF CP γw M : ℝ) :
    4 * Real.exp (2 * γw) * M ^ (27 / 54 : ℝ) ≤ topConst₁ CF CP γw M :=
  le_max_right _ _

/-- `K_pol ≥ 1`. -/
theorem Polymer.one_le_count₀ : 1 ≤ Polymer.count₀ := by
  have hlog : 1 ≤ Real.log 72 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h := Real.add_one_le_exp Polymer.decay₀
  have hd : 54 ≤ Polymer.decay₀ := by rw [Polymer.decay₀]; linarith
  rw [Polymer.count₀, le_div_iff₀ (by norm_num)]
  linarith

/-- `C_w^{(1)} ≤ C_w`: the projected constant dominates the top one. -/
theorem topConst₁_le_topConst {CF CP γw M : ℝ} (hCF : 0 ≤ CF) :
    64 * topConst₁ CF CP γw M ≤ topConst CF CP γw M := by
  have h0 : 0 ≤ topConst₁ CF CP γw M := hCF.trans (le_topConst₁_left _ _ _ _)
  rw [topConst]
  nlinarith [Polymer.one_le_count₀]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

omit [DecidableEq ι] in
/-- **Weakening the constants of a primitive kernel**: a larger constant and a smaller
rate. -/
theorem IsPrimitiveKernel.mono {I K 𝕜 : Type*} [SiteSupport I (ι → ZMod n)]
    [SiteSupport K (ι → ZMod n)] [Norm 𝕜] {O : Matrix I K 𝕜} {C C' γ γ' : ℝ}
    (hO : IsPrimitiveKernel O C γ) (hC : C ≤ C') (hC' : 0 ≤ C') (hγ : γ' ≤ γ) :
    IsPrimitiveKernel O C' γ' := fun i k ↦ by
  refine (hO i k).trans ((mul_le_mul_of_nonneg_right hC (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC'))
  exact mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)

variable (J N : ℕ) [NeZero J] [NeZero N]

/-- **The fermion families of the top system project at the common constants** ([CV1, §4.3]):
a fermion kernel of the top torus with constants `(C^F, γ^F)` projects to every odd smaller
torus with `(C_w, γ_w)`. -/
theorem IsPrimitiveKernel.fermionProjection_top {s : Type*} [Fintype s] [DecidableEq s]
    {A : Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
      (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ} {CF γF : ℝ}
    (hA : IsPrimitiveKernel A CF γF) (hCF : 0 ≤ CF) (CP γP M : ℝ)
    (hγ : 0 ≤ topRate γF γP) (hgap : 6 ≤ topRate γF γP * N) :
    IsPrimitiveKernel (OddCover.fermionProjection J N A) (topConst CF CP (topRate γF γP) M)
      (topRate γF γP) := by
  have h0 : 0 ≤ topConst₁ CF CP (topRate γF γP) M := hCF.trans (le_topConst₁_left _ _ _ _)
  have h64 := topConst₁_le_topConst (CP := CP) (γw := topRate γF γP) (M := M) hCF
  exact ((hA.mono (le_topConst₁_left _ _ _ _) h0 (topRate_le_left _ _)).fermionProjection J N
    h0 hγ hgap).mono h64 (by linarith) le_rfl

/-- **The photon families of the top system project at the common constants** ([CV1, §4.3]):
a photon kernel of the top torus with constants `(C^P, γ_P / 2)` projects to every odd smaller
torus with `(C_w, γ_w)`. -/
theorem IsPrimitiveKernel.photonProjection_top
    {A : Matrix (LatticeGauge.LatticeLink (Fin 3 → ZMod (J * N)) (Fin 3))
      (LatticeGauge.LatticeLink (Fin 3 → ZMod (J * N)) (Fin 3)) ℂ} {CP γP : ℝ}
    (hA : IsPrimitiveKernel A CP (γP / 2)) (CF : ℝ) (hCF : 0 ≤ CF) (hCP : 0 ≤ CP) (γF M : ℝ)
    (hγ : 0 ≤ topRate γF γP) (hgap : 6 ≤ topRate γF γP * ((N : ℝ) - 2)) :
    IsPrimitiveKernel (OddCover.photonProjection J N A) (topConst CF CP (topRate γF γP) M)
      (topRate γF γP) := by
  have h0 : 0 ≤ topConst₁ CF CP (topRate γF γP) M := hCP.trans (le_topConst₁_right _ _ _ _)
  have h64 := topConst₁_le_topConst (CP := CP) (γw := topRate γF γP) (M := M) hCF
  exact ((hA.mono (le_topConst₁_right _ _ _ _) h0 (topRate_le_right _ _)).photonProjection J N
    h0 hγ hgap).mono h64 (by linarith) le_rfl

/-- **The fermion polymer families of the top system project at the common constants** ([CV1,
Proposition 4.2] at [CV1, eq:rgcov-top-constants]): a polymer family with
`C^F e^{-(κ_w + κ₀) d_M(X')}` and rate `γ^F`, supported on the polymers through the cube of its
row, projects to `|·(b, a)| ≤ C_w e^{-γ_w d(b, a)} e^{-κ_w d_M(X)}`. -/
theorem norm_sum_fermionProjection_le_top {M' : ℕ} [NeZero M'] {s : Type*} [Fintype s]
    [DecidableEq s]
    (A : Finset (Fin 3 → ZMod (J * M')) →
      Matrix (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s)
        (((Fin 3 → ZMod (J * N)) × SignedPerm (Fin 3)) × s) ℂ)
    (𝒮 : Finset (Finset (Fin 3 → ZMod (J * M'))))
    (h𝒮 : ∀ X ∈ 𝒮, ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod (J * M'))).induce
      (X : Set (Fin 3 → ZMod (J * M')))).Connected)
    {CF γF κw κ₀ : ℝ} (hCF : 0 ≤ CF) (CP γP M : ℝ) (hγ : 0 ≤ topRate γF γP)
    (hgap : 6 ≤ topRate γF γP * N) (hκw : 0 ≤ κw) (hκ₀ : Polymer.decay₀ ≤ κ₀)
    (hA : ∀ X ∈ 𝒮,
      IsPrimitiveKernel (A X) (CF * Real.exp (-(κw + κ₀) * Polymer.size (J * M') X)) γF)
    (q : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s → Fin 3 → ZMod (J * M'))
    (hsupp : ∀ X ∈ 𝒮, ∀ b t, A X (OddCover.chamberLift J N b) t ≠ 0 → q b ∈ X)
    (X : Finset (Fin 3 → ZMod M')) (b a : ((Fin 3 → ZMod N) × SignedPerm (Fin 3)) × s) :
    ‖∑ X' ∈ 𝒮 with X'.image (OddCover.siteProj J M') = X,
        OddCover.fermionProjection J N (A X') b a‖ ≤
      topConst CF CP (topRate γF γP) M * Real.exp (-topRate γF γP * indexDist b a) *
        Real.exp (-κw * Polymer.size M' X) := by
  set C₁ := topConst₁ CF CP (topRate γF γP) M
  have h0 : 0 ≤ C₁ := hCF.trans (le_topConst₁_left _ _ _ _)
  have h := OddCover.norm_sum_fermionProjection_le J N A 𝒮 h𝒮 h0 hγ hgap hκw hκ₀
    (fun X hX ↦ (hA X hX).mono (mul_le_mul_of_nonneg_right (le_topConst₁_left _ _ _ _)
      (Real.exp_pos _).le) (mul_nonneg h0 (Real.exp_pos _).le) (topRate_le_left _ _)) q hsupp
    X b a
  refine h.trans (le_of_eq ?_)
  rw [topConst]

/-! ### The photon square-root family -/

section Photon

open LatticeGauge LatticeGauge.Abelian ZMod

variable [LinearOrder ι]

omit [LinearOrder ι] in
/-- The index distance of two links is at most the `ℓ¹` distance of their base sites. -/
theorem indexDist_link_le_torusDist {n : ℕ} (l l' : LatticeLink (ι → ZMod n) ι) :
    (indexDist l l' : ℝ) ≤ torusDist l.site l'.site := by
  have h : indexDist l l' ≤ torusSupDist l.site l'.site :=
    setTorusSupDist_le (by simp [siteSupport_link]) (by simp [siteSupport_link])
  exact ((Nat.cast_le (α := ℝ)).2 h).trans (torusSupDist_le_torusDist _ _)

omit [DecidableEq ι] in
/-- **The photon square-root family is primitive** ([MB1, eq:photon-weakened-root-decay] as a
primitive kernel, the photon input of [CV1, §4.3]): on the polydisc `‖s_a‖ ≤ R`, `R ≥ 1`,
`n_R log R ≤ γ L M / 2`, the weakened covariance root `C_k^{1/2}(s)` in the coordinates of the
basis is primitive along the sites `St(Υ)` of the basis vectors, with constants `C R^{n_R}` and
`γ / 2`, uniformly in the level and the torus. -/
theorem isPrimitiveKernelOn_weakenedSliceCovarianceRoot (L : ℕ) [NeZero L] (hL : Odd L)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ ∀ (k N M K : ℕ) [NeZero N] [NeZero K], M * K = N → 2 ≤ M →
      ∀ R : ℝ, 1 ≤ R → rootParamCount ι * Real.log R ≤ γ / 2 * (L * M) →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
        IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
          (weakenedSliceCovarianceRoot L M K k b s) (C * R ^ rootParamCount ι) (γ / 2) := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_norm_weakenedSliceCovarianceRoot_le (ι := ι) L hL b
  refine ⟨C, γ, hC, hγ, fun k N M K _ _ hN hM R hR hRγ s hs Υ Υ' ↦ ?_⟩
  have hR0 : 0 ≤ R := by linarith
  obtain ⟨x, hx, x', hx', hset⟩ := exists_eq_setTorusSupDist
    ((sliceBasisPoints_nonempty Υ).mono (sliceBasisPoints_subset_sliceBasisSites Υ))
    ((sliceBasisPoints_nonempty Υ').mono (sliceBasisPoints_subset_sliceBasisSites Υ'))
  refine (h k N M K hN hM R hR hRγ s hs Υ Υ' x hx x' hx').trans ?_
  rw [hset]
  have hd := torusSupDist_le_torusDist x x'
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ γ / 2)]

open Matrix in
/-- **The covariance root in the basis is primitive along the supports** (MBM1
thm:maxwell-block, last clause, and (photon-square-root-decay), MBM1.tex:236–238, 892–896): if
`|C_k^{1/2}(l, l')| ≤ C e^{-γ d(l, l')}` on links, then
`|C_k^{1/2}(Υ, Υ')| ≤ C c_E² e^{-γ d(Υ, Υ')}` for the support distance `d(Υ, Υ')` (the least
periodic sup distance between `St(Υ)` and `St(Υ')`, MBM1.tex:151–153), `c_E = #bonds + 1` the
`ℓ¹` bound of a basis column. -/
theorem isPrimitiveKernelOn_sliceCovarianceRoot_sliceBasis {ι : Type*} [Fintype ι] [LinearOrder ι]
    {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (k : ℕ) {C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 ≤ γ)
    (hroot : ∀ l l', |sliceCovarianceRoot ι L N k l l'| ≤
      C * Real.exp (-(γ * torusDist l.site l'.site))) :
    IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
      ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b)
      (C * ((Fintype.card (BlockBond ι L) + 1) * (Fintype.card (BlockBond ι L) + 1))) γ := by
  intro Υ Υ'
  set cE : ℝ := Fintype.card (BlockBond ι L) + 1
  set δ : ℝ := (setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ') : ℝ)
  set B := C * Real.exp (-γ * δ)
  have hterm : ∀ l l' : LatticeLink (ι → ZMod (L * N)) ι,
      |sliceBasis N b l Υ| * |sliceCovarianceRoot ι L N k l l'| * |sliceBasis N b l' Υ'| ≤
        |sliceBasis N b l Υ| * B * |sliceBasis N b l' Υ'| := by
    intro l l'
    by_cases h1 : sliceBasis N b l Υ = 0
    · simp [h1]
    by_cases h2 : sliceBasis N b l' Υ' = 0
    · simp [h2]
    have hδ : δ ≤ torusDist l.site l'.site :=
      ((Nat.cast_le (α := ℝ)).2 (setTorusSupDist_le (site_mem_sliceBasisSites_of_ne_zero b h1)
        (site_mem_sliceBasisSites_of_ne_zero b h2))).trans (torusSupDist_le_torusDist _ _)
    have hB : |sliceCovarianceRoot ι L N k l l'| ≤ B := by
      refine (hroot l l').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
      nlinarith [mul_le_mul_of_nonneg_left hδ hγ]
    gcongr
  have hentry : ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) Υ Υ' =
      ∑ l', ∑ l, sliceBasis N b l Υ * sliceCovarianceRoot ι L N k l l' *
        sliceBasis N b l' Υ' := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
  have hsum : ∑ l', ∑ l, |sliceBasis N b l Υ| * B * |sliceBasis N b l' Υ'| =
      B * ((∑ l, |sliceBasis N b l Υ|) * ∑ l', |sliceBasis N b l' Υ'|) := by
    rw [sum_mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun l _ ↦ ?_
    rw [mul_sum]
    exact sum_congr rfl fun l' _ ↦ by ring
  have hE : (∑ l, |sliceBasis N b l Υ|) * ∑ l', |sliceBasis N b l' Υ'| ≤ cE * cE :=
    mul_le_mul (sum_abs_sliceBasis_apply_le b Υ) (sum_abs_sliceBasis_apply_le b Υ')
      (sum_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
  have hB0 : 0 ≤ B := by positivity
  rw [Real.norm_eq_abs, hentry]
  calc |∑ l', ∑ l, sliceBasis N b l Υ * sliceCovarianceRoot ι L N k l l' * sliceBasis N b l' Υ'|
      ≤ ∑ l', ∑ l, |sliceBasis N b l Υ| * |sliceCovarianceRoot ι L N k l l'| *
          |sliceBasis N b l' Υ'| := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l' _ ↦ ?_)
        refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun l _ ↦ ?_))
        rw [abs_mul, abs_mul]
    _ ≤ ∑ l', ∑ l, |sliceBasis N b l Υ| * B * |sliceBasis N b l' Υ'| :=
        sum_le_sum fun l' _ ↦ sum_le_sum fun l _ ↦ hterm l l'
    _ ≤ B * (cE * cE) := hsum.le.trans (mul_le_mul_of_nonneg_left hE hB0)
    _ = _ := by simp only [B]; ring

open Matrix in
/-- **The covariance root in the basis decays, uniformly in the level and the torus** (MBM1
(photon-square-root-decay), MBM1.tex:892–896): there are `C_P ≥ 0` and `0 < γ_P ≤ 1` with
`|C_k^{1/2}(Υ, Υ')| ≤ C_P e^{-γ_P d(Υ, Υ')}` for every level `k` and torus side `N`. -/
theorem exists_isPrimitiveKernelOn_sliceCovarianceRoot_sliceBasis {ι : Type*} [Fintype ι]
    [LinearOrder ι] (L : ℕ) [NeZero L] (hL : Odd L) {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ (k N : ℕ) [NeZero N],
      IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
        ((sliceBasis N b)ᵀ * sliceCovarianceRoot ι L N k * sliceBasis N b) C γ := by
  obtain ⟨C, γ, hC, hγ, h⟩ := exists_isExpLocal_sliceCovarianceRoot (ι := ι) L hL
  refine ⟨C * ((Fintype.card (BlockBond ι L) + 1) * (Fintype.card (BlockBond ι L) + 1)),
    min γ 1, by positivity, lt_min hγ one_pos, min_le_right _ _, fun k N _ ↦ ?_⟩
  refine isPrimitiveKernelOn_sliceCovarianceRoot_sliceBasis b k hC (le_min hγ.le zero_le_one)
    fun l l' ↦ ?_
  refine (h k N l l').trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  have := LatticeGauge.torusDist_nonneg' l.site l'.site
  nlinarith [min_le_left γ 1]

/-- **MBM1's printed count for the root, in the support distance** (MBM1.tex:1216–1220): for
`M ≥ 9`, `#P''(Υ, Υ') ≤ 378 + 216 / M + 108 d(Υ, Υ') / (L M) ≤ n_P (1 + d(Υ, Υ') / M)`,
`n_P = 402`, `d(Υ, Υ')` the least periodic sup distance between the supports: the points of
`Υ`, `Υ'` are within `ℓ¹` distance `3 L` of the supports (`card_rootParams_le_of_two_le`). -/
theorem card_rootParams_le_setTorusSupDist_fin_three {L N M K : ℕ} [NeZero L] [NeZero N]
    [NeZero K] {κ : Type*} (hN : M * K = N) (hM : 9 ≤ M)
    (Υ Υ' : (Fin 3 → ZMod N) × κ ⊕ NoncentralFace (Fin 3) L N) :
    (#(rootParams L M K Υ Υ') : ℝ) ≤ 378 + 216 / M +
        108 * (setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ') : ℝ) / (L * M) ∧
      378 + 216 / M +
          108 * (setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ') : ℝ) /
            (L * M) ≤
        402 * (1 + (setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ') : ℝ) / M) := by
  set δ : ℝ := (setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ') : ℝ)
    with hδdef
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hM9 : (9 : ℝ) ≤ M := by exact_mod_cast hM
  have hδ0 : 0 ≤ δ := Nat.cast_nonneg _
  obtain ⟨x, hx, x', hx', hset⟩ := exists_eq_setTorusSupDist
    ((sliceBasisPoints_nonempty Υ).mono (sliceBasisPoints_subset_sliceBasisSites Υ))
    ((sliceBasisPoints_nonempty Υ').mono (sliceBasisPoints_subset_sliceBasisSites Υ'))
  have hδx : δ = torusSupDist x x' := by rw [hδdef, hset]
  have hD : ∀ p ∈ sliceBasisPoints L N Υ, ∀ p' ∈ sliceBasisPoints L N Υ',
      torusDist p p' ≤ 3 * δ + 6 * L := by
    intro p hp p' hp'
    have e1 := torusDist_le_of_mem_sliceBasisSites Υ
      (sliceBasisPoints_subset_sliceBasisSites Υ hp) hx
    have e2 := torusDist_le_of_mem_sliceBasisSites Υ' hx'
      (sliceBasisPoints_subset_sliceBasisSites Υ' hp')
    have e3 := OddCover.torusDist_le_card_mul_torusSupDist x x'
    have t1 := torusDist_triangle p x p'
    have t2 := torusDist_triangle x x' p'
    simp only [Fintype.card_fin, Nat.cast_ofNat] at e1 e2 e3
    rw [← hδx] at e3
    linarith
  have h := card_rootParams_le_of_two_le (κ := κ) hN (by omega) hD
  set X := (3 * δ + 6 * (L : ℝ)) / (L * M) with hX
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  norm_num at h
  have hLM : (0 : ℝ) < L * M := by positivity
  have e : X * 36 = 108 * δ / (L * M) + 216 / M := by
    rw [hX]
    field_simp
    ring
  refine ⟨by linarith, ?_⟩
  have h1 : 216 / (M : ℝ) ≤ 24 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h2 : 108 * δ / (L * M) ≤ 108 * δ / M :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (le_mul_of_one_le_left (by positivity) hL1)
  have h3 : 108 * δ / M = 108 * (δ / M) := mul_div_assoc _ _ _
  have h4 : 0 ≤ δ / M := by positivity
  linarith

open Matrix in
/-- **The weakened root decays at the named unweakened constants** (MBM1
(photon-weakened-root-decay), MBM1.tex:1240–1251: the root estimate "follows at once from
(photon-square-root-decay) and (photon-weakening-product-bound)"): if the covariance root in the
basis is primitive along the supports with constants `C_P`, `γ_P`, then for `M ≥ 9` on the closed
polydisc `‖s_a‖ ≤ R`, `R ≥ 1`, `2 n_P log R ≤ γ_P M` (MBM1 (photon-weakening-scale) at
`R = M^{α₀}`), the weakened root is primitive with `C_P R^{n_P}` and `γ_P / 2`, `n_P = 402`. -/
theorem isPrimitiveKernelOn_weakenedSliceCovarianceRoot_of_isPrimitiveKernelOn
    {L N M K : ℕ} [NeZero L] [NeZero N] [NeZero K] {κ : Type*} [Fintype κ]
    (b : OrthonormalBasis κ ℝ (blockAxialKernel (Fin 3) L)) (k : ℕ) {CP γP R : ℝ}
    (hroot : IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
      ((sliceBasis N b)ᵀ * sliceCovarianceRoot (Fin 3) L N k * sliceBasis N b) CP γP)
    (hN : M * K = N) (hM : 9 ≤ M) (hR : 1 ≤ R) (hRγ : 2 * 402 * Real.log R ≤ γP * M)
    {s : (Fin 3 → ZMod K) → ℂ} (hs : ∀ a, ‖s a‖ ≤ R) :
    IsPrimitiveKernelOn (sliceBasisSites L N) (sliceBasisSites L N)
      (weakenedSliceCovarianceRoot L M K k b s) (CP * R ^ 402) (γP / 2) := by
  intro Υ Υ'
  set δ : ℝ := (setTorusSupDist (sliceBasisSites L N Υ) (sliceBasisSites L N Υ') : ℝ)
  have hδ0 : 0 ≤ δ := Nat.cast_nonneg _
  obtain ⟨h1, h2⟩ := card_rootParams_le_setTorusSupDist_fin_three (κ := κ) (K := K) hN hM Υ Υ'
  have hP := norm_prod_le_pow_mul_exp (M := M) (m := 402) (P := rootParams L M K Υ Υ') (γ := γP)
    hR (fun a _ ↦ hs a) (by omega) hδ0 (by push_cast; linarith) (by push_cast; linarith)
  have hE := hroot Υ Υ'
  rw [weakenedSliceCovarianceRoot, norm_mul, Complex.norm_real]
  calc ‖((sliceBasis N b)ᵀ * sliceCovarianceRoot (Fin 3) L N k * sliceBasis N b) Υ Υ'‖ *
        ‖∏ a ∈ rootParams L M K Υ Υ', s a‖
      ≤ (CP * Real.exp (-γP * δ)) * (R ^ 402 * Real.exp (γP / 2 * δ)) :=
        mul_le_mul hE hP (norm_nonneg _) ((norm_nonneg _).trans hE)
    _ = CP * R ^ 402 * Real.exp (-(γP / 2) * δ) := by
        rw [show -(γP / 2) * δ = -γP * δ + γP / 2 * δ by ring, Real.exp_add]
        ring

/-- **The photon minimizer family is primitive on the fine torus** ([MB1,
eq:photon-weakened-regularity], first kernel, as a primitive kernel): placing each coarse link `b'`
at the centre of its block on the fine torus `(ℤ/nN)^ι`, the weakened minimizer `H_k^{ph}(s)` is
primitive with constant `C n⁻¹ R^{n_P} e^{γ d / 2}` and rate `γ / (2 n)` (per fine site, that is
`γ / 2` per coarse unit), on the polydisc `‖s_a‖ ≤ R`, `n_P log R ≤ γ M / 2`. -/
theorem isPrimitiveKernelOn_weakenedLineMinimizer :
    ∃ C γ : ℝ, 0 < γ ∧ ∀ (n N M K : ℕ) [NeZero n] [NeZero N] [NeZero K], Odd n → M * K = N →
      0 < M → 2 ≤ K → ∀ R : ℝ, 1 ≤ R → minimizerParamCount ι * Real.log R ≤ γ / 2 * M →
      ∀ s : (ι → ZMod K) → ℂ, (∀ a, ‖s a‖ ≤ R) →
        IsPrimitiveKernelOn (ι := ι) (n := n * N) siteSupport
          (fun b' : LatticeLink (ι → ZMod N) ι ↦ {torusBlockCenter n N b'.site})
          (weakenedLineMinimizer n M K s)
          (C * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι * Real.exp (γ / 2 * Fintype.card ι))
          (γ / (2 * n)) := by
  obtain ⟨C, γ, hγ, h⟩ := exists_norm_weakenedLineMinimizer_le (ι := ι)
  refine ⟨C, γ, hγ, fun n N M K _ _ _ _ hN hM hK R hR hRγ s hs b b' ↦ ?_⟩
  have hb := h n N M K hN hM hK R hR hRγ s hs b b'
  set X := C * (n : ℝ)⁻¹ * R ^ minimizerParamCount ι
  set D := torusDist (torusBlockIndex n N b.site) b'.site
  set S := (setTorusSupDist (siteSupport b)
    ({torusBlockCenter n N b'.site} : Finset (ι → ZMod (n * N))) : ℝ)
  have hX : 0 ≤ X := by
    have h0 : 0 ≤ X * Real.exp (-(γ / 2 * D)) := (norm_nonneg _).trans hb
    exact (mul_nonneg_iff_of_pos_right (Real.exp_pos _)).1 h0
  have hn0 : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hS : S ≤ Fintype.card ι * n + n * D := by
    have h1 : setTorusSupDist (siteSupport b)
        ({torusBlockCenter n N b'.site} : Finset (ι → ZMod (n * N))) ≤
          torusSupDist b.site (torusBlockCenter n N b'.site) :=
      setTorusSupDist_le (by simp [siteSupport_link]) (by simp)
    exact ((Nat.cast_le (α := ℝ)).2 h1).trans ((torusSupDist_le_torusDist _ _).trans
      (torusDist_torusBlockCenter_le_mul _ _))
  have hexp : Real.exp (-(γ / 2 * D)) ≤
      Real.exp (γ / 2 * Fintype.card ι) * Real.exp (-(γ / (2 * n)) * S) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    have : γ / (2 * n) * S ≤ γ / 2 * Fintype.card ι + γ / 2 * D := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  calc ‖weakenedLineMinimizer n M K s b b'‖ ≤ X * Real.exp (-(γ / 2 * D)) := hb
    _ ≤ X * (Real.exp (γ / 2 * Fintype.card ι) * Real.exp (-(γ / (2 * n)) * S)) :=
        mul_le_mul_of_nonneg_left hexp hX
    _ = _ := by ring

end Photon

end AbelianGauge
