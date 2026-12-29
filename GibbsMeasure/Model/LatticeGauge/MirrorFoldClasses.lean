/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MirrorFold
public import GibbsMeasure.Specification.ReflectionPositivity.FaceFoldWords

/-!
# The folded periods of a mirror normal on the tori `ℤᵈ ⧸ Γ`

YM4/LP Lemma `lp:lem-fold-domination` (`YM4/LP/YM4_LP.tex` L982–990, proof L993–1110, upstream
`58f1e2e`) at an admissible mirror normal `n` (`n ⬝ᵥ n ∣ 2`), stated once for every normal: the
faces `g₀`, `g₁` are the reflections in `mirror n a`, `mirror n (a + K)`, `K = 2h` the height of a
slab in the integer mirror functional `(2/|n|²) n·x` (LP's `H = h|n|²` in `n·x`), and the torus has
the normal period `MK n ∈ Γ` (LP's `2Mw`, L1011–1013).

* **The normal translations** (L1031–1033): two parallel mirrors compose to a translation
  (`mirrorReflection_mul_mirrorReflection`, every normal), so `(Q g₁ Q g₀)^j` is the translation by
  `jK n` (`zpow_quotientIsometry_mul_quotientIsometry_of_coe_eq`) and the folded sum is invariant
  under it (`faceFoldSum_comp_congr_addLeft_smul`, from `RandomField.faceFoldSum_toFun_zpow`).
* **The folded periods** `mirrorFoldPeriods n K = P_∥ ⊕ ℤ K n` (LP's `Q_f`, L1000–1002), their image
  `mirrorFoldFinset Γ n K` on the torus, **`S_f` is invariant under `Q_f`**
  (`faceFoldSum_comp_congr_addLeft_of_mem_mirrorFoldPeriods`, L1031), the classes of `Q_f/Γ` are
  the tangential classes shifted by `kK n`, `k < M` (`sum_mirrorFoldFinset`), and **the folded sum
  of the tangential source is LP's `S_f`** (L1024–1027):
  `S_f(U) = ∑_{q ∈ Q_f/Γ} (B((U ∘ T_q)~) + B((Q g₀ (U ∘ T_q))~))`
  (`faceFoldSum_mirrorTangentSum`) and, as printed with the face `c + H`, the same with `Q g₁`
  (`faceFoldSum_mirrorTangentSum_upper`).
* **The coordinate normals** (instances of the hypotheses): on the cubic tori `2Nℤᵈ`, `N = Mh`,
  the normal period `M (2h) e_μ` (`mul_two_mul_smul_single_mem_of_ker_cubicProjHom`), the mirror
  coordinate (`dvd_two_div_mul_single_dotProduct_of_ker_cubicProjHom`) and
  `2Nℤᵈ ≤ Q_f` (`ker_cubicProjHom_le_mirrorFoldPeriods_single`).
* **The diagonal objects are the normal `e_τ − e_σ`**: `diagReflAut_eq_reflObsAut`,
  `torusShiftAut_mk_eq_transformObsAut`, `diagFoldSum_eq_faceFoldSum`,
  `diagFoldPeriods_eq_mirrorFoldPeriods`, `diagFoldFinset_eq_mirrorFoldFinset` (the diagonal
  `FoldDomination` statements of FoldWords and FoldClasses become corollaries at the deferred
  collapse).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix Potential CubicalCochain

namespace LatticeGauge

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {G : Type*}

/-! ### Two parallel mirrors compose to a translation -/

/-- **Two parallel mirror reflections compose to a translation along the normal**: `R_a R_b`,
`R_m y = y − ((2/|n|²) n·y − m) n`, is the translation by `(a − b) n`, for every admissible normal
(`mirrorReflection_single_mul_mirrorReflection_single` is the case `n = e_μ`). -/
theorem mirrorReflection_mul_mirrorReflection {n : Fin d → ℤ} (hn : n ⬝ᵥ n ∣ 2) (a b : ℤ) :
    mirrorReflection n hn a * mirrorReflection n hn b =
      SemidirectProduct.inl (Multiplicative.ofAdd ((a - b) • n)) := by
  refine ext_smul (R := ℤ) fun x ↦ ?_
  have key := two_div_mul_dotProduct_mirrorReflection_smul hn b x
  rw [mul_smul, mirrorReflection_smul_intCast hn a, AffineSignedPerm.inl_smul, toAdd_ofAdd,
    show 2 / (n ⬝ᵥ n) * (n ⬝ᵥ (mirrorReflection n hn b • x)) =
      2 * b - 2 / (n ⬝ᵥ n) * (n ⬝ᵥ x) by linarith, mirrorReflection_smul_intCast hn b]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_id]
  ring

/-! ### The normal translations of the torus -/

section Faces

variable [Group G] [MeasurableSpace G] [MeasurableInv G] {n : Fin d → ℤ} {hn : n ⬝ᵥ n ∣ 2}
  {a K : ℤ} {g₀ g₁ : periodStabilizer Γ}

/-- **Two parallel faces of the torus compose to the translation by `K n`**: `Q g₁ Q g₀ = Q T_{Kn}`
for the reflections `g₀`, `g₁` in `mirror n a`, `mirror n (a + K)`. -/
theorem quotientIsometry_mul_quotientIsometry_of_coe_eq
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) :
    quotientIsometry Γ G g₁ * quotientIsometry Γ G g₀ =
      quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (K • n)),
        inl_mem_periodStabilizer _⟩ := by
  rw [← map_mul]
  refine congrArg _ (Subtype.ext ?_)
  rw [Subgroup.coe_mul, hg₁, hg₀, mirrorReflection_mul_mirrorReflection, add_sub_cancel_left]

/-- **The translations by pairs of slabs**: `(Q g₁ Q g₀)^j = Q T_{jK n}`. -/
theorem zpow_quotientIsometry_mul_quotientIsometry_of_coe_eq
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) (j : ℤ) :
    (quotientIsometry Γ G g₁ * quotientIsometry Γ G g₀) ^ j =
      quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd ((j * K) • n)),
        inl_mem_periodStabilizer _⟩ := by
  rw [quotientIsometry_mul_quotientIsometry_of_coe_eq hg₀ hg₁, ← map_zpow]
  refine congrArg _ (Subtype.ext ?_)
  rw [SubgroupClass.coe_zpow, ← map_zpow, ← ofAdd_zsmul, smul_smul]

/-- **The faces close up on a torus with the normal period `MK n`**: `(Q g₁ Q g₀)^M = 1`. -/
theorem pow_quotientIsometry_mul_quotientIsometry_eq_one
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ}
    (hmem : ((M : ℤ) * K) • n ∈ Γ) :
    (quotientIsometry Γ G g₁ * quotientIsometry Γ G g₀) ^ M = 1 := by
  rw [← zpow_natCast, zpow_quotientIsometry_mul_quotientIsometry_of_coe_eq hg₀ hg₁,
    quotientIsometry_inl_of_mem hmem]

/-- The inverse translation by `j` pairs of slabs reads the field at the translated links. -/
theorem toFun_inv_zpow_quotientIsometry_mul_quotientIsometry
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) (j : ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    ((quotientIsometry Γ G g₁ * quotientIsometry Γ G g₀) ^ j)⁻¹.toFun U =
      U ∘ LatticeLink.congr (Equiv.addLeft ((((j * K) • n : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d)) := by
  rw [zpow_quotientIsometry_mul_quotientIsometry_of_coe_eq hg₀ hg₁, toFun_inv_quotientIsometry_inl]

/-- **The folded sum is invariant under the translations by `jK n`** (YM4/LP L1031–1033:
"translations by `2w` and reflection at height `c + H` generate the normal action"), for the faces
of every mirror normal and every observable `s`. -/
theorem faceFoldSum_comp_congr_addLeft_smul
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hmem : ((M : ℤ) * K) • n ∈ Γ) (s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ)
    (j : ℤ) (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M s
        (U ∘ LatticeLink.congr (Equiv.addLeft ((((j * K) • n : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ))
          (Equiv.refl (Fin d))) =
      RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M s U := by
  rw [← toFun_inv_zpow_quotientIsometry_mul_quotientIsometry hg₀ hg₁, ← _root_.zpow_neg]
  exact RandomField.faceFoldSum_toFun_zpow (quotientIsometry_mul_self_of_coe_eq hg₀)
    (quotientIsometry_mul_self_of_coe_eq hg₁)
    (pow_quotientIsometry_mul_quotientIsometry_eq_one hg₀ hg₁ hmem) s (-j) U

/-- **The upper face reads the field one pair of slabs further**: `Q g₁ V = Q g₀ (V ∘ T_{K n})`
(`g₁ = g₀ T_{−K n}`). -/
theorem toFun_quotientIsometry_of_coe_eq_add
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K))
    (V : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G g₁).toFun V = (quotientIsometry Γ G g₀).toFun
      (V ∘ LatticeLink.congr (Equiv.addLeft ((K • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl _)) := by
  have e : quotientIsometry Γ G g₁ = quotientIsometry Γ G g₀ *
      (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd (K • n)),
        inl_mem_periodStabilizer _⟩)⁻¹ := by
    rw [← quotientIsometry_mul_quotientIsometry_of_coe_eq hg₀ hg₁, _root_.mul_inv_rev,
      mul_inv_cancel_left]
    exact (inv_eq_of_mul_eq_one_right (quotientIsometry_mul_self_of_coe_eq hg₁)).symm
  rw [e, Transformation.mul_def, Transformation.comp_toFun, toFun_inv_quotientIsometry_inl]

end Faces

/-! ### The folded periods -/

section Periods

variable {n : Fin d → ℤ}

variable (n) in
/-- **The folded period group of a mirror normal** `Q_f = P_∥ ⊕ ℤ K n` (YM4/LP L1000–1002, with
`2w = K n`, `K = 2h` the height of a slab in the integer mirror functional `(2/|n|²) n·x`). -/
def mirrorFoldPeriods (K : ℤ) : AddSubgroup (Fin d → ℤ) :=
  mirrorTangent n ⊔ AddSubgroup.zmultiples (K • n)

/-- The tangential lattice lies in the folded periods. -/
theorem mirrorTangent_le_mirrorFoldPeriods (K : ℤ) : mirrorTangent n ≤ mirrorFoldPeriods n K :=
  le_sup_left

/-- **Witness**: the translation by a pair of slabs `K n` is a folded period. -/
theorem smul_mem_mirrorFoldPeriods (K : ℤ) : K • n ∈ mirrorFoldPeriods n K :=
  le_sup_right (a := mirrorTangent n) (AddSubgroup.mem_zmultiples _)

/-- **The diagonal folded periods are the folded periods of `e_τ − e_σ`.** -/
theorem diagFoldPeriods_eq_mirrorFoldPeriods (τ σ : Fin d) (H : ℕ) :
    diagFoldPeriods τ σ H = mirrorFoldPeriods (Pi.single τ 1 - Pi.single σ 1) H := by
  rw [diagFoldPeriods, mirrorFoldPeriods, diagTangent_eq_mirrorTangent]

open Classical in
variable (Γ n) in
/-- **The folded translations of the torus** `ℤᵈ ⧸ Γ`: the image of `Q_f`. -/
def mirrorFoldFinset [Fintype ((Fin d → ℤ) ⧸ Γ)] (K : ℤ) : Finset ((Fin d → ℤ) ⧸ Γ) :=
  Finset.univ.filter (· ∈ (mirrorFoldPeriods n K).map (QuotientAddGroup.mk' Γ))

variable [Fintype ((Fin d → ℤ) ⧸ Γ)]

theorem mem_mirrorFoldFinset {K : ℤ} {q : (Fin d → ℤ) ⧸ Γ} :
    q ∈ mirrorFoldFinset Γ n K ↔ q ∈ (mirrorFoldPeriods n K).map (QuotientAddGroup.mk' Γ) := by
  classical
  simp [mirrorFoldFinset]

theorem diagFoldFinset_eq_mirrorFoldFinset (τ σ : Fin d) (H : ℕ) :
    diagFoldFinset Γ τ σ H = mirrorFoldFinset Γ (Pi.single τ 1 - Pi.single σ 1) H := by
  ext q
  rw [mem_diagFoldFinset, mem_mirrorFoldFinset, diagFoldPeriods_eq_mirrorFoldPeriods]

/-- The sum over the folded translations is invariant under a folded translation. -/
theorem sum_mirrorFoldFinset_add {R : Type*} [AddCommMonoid R] {K : ℤ} {c : (Fin d → ℤ) ⧸ Γ}
    (hc : c ∈ (mirrorFoldPeriods n K).map (QuotientAddGroup.mk' Γ)) (f : (Fin d → ℤ) ⧸ Γ → R) :
    ∑ q ∈ mirrorFoldFinset Γ n K, f (q + c) = ∑ q ∈ mirrorFoldFinset Γ n K, f q := by
  refine Finset.sum_nbij' (· + c) (· - c) (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    (fun q _ ↦ add_sub_cancel_right q c) (fun q _ ↦ sub_add_cancel q c) (fun _ _ ↦ rfl)
  · exact mem_mirrorFoldFinset.2 (AddSubgroup.add_mem _ (mem_mirrorFoldFinset.1 hq) hc)
  · exact mem_mirrorFoldFinset.2 (AddSubgroup.sub_mem _ (mem_mirrorFoldFinset.1 hq) hc)

/-- **The folded translations are the tangential ones shifted by `kK n`, `k < M`**:
`∑_{q ∈ Q_f/Γ} f q = ∑_{k : ZMod M} ∑_{a ∈ P_∥/Γ} f (kK n + a)` on a torus with the normal period
`MK n` whose mirror coordinate is defined modulo `2MK` (distinct `k` have distinct mirror
coordinates `2kK`). -/
theorem sum_mirrorFoldFinset {R : Type*} [AddCommMonoid R] (hn : n ⬝ᵥ n ∣ 2) {M : ℕ} [NeZero M]
    {K : ℤ} (hK : 0 < K) (hmem : ((M : ℤ) * K) • n ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * K) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ)) (f : (Fin d → ℤ) ⧸ Γ → R) :
    ∑ q ∈ mirrorFoldFinset Γ n K, f q = ∑ k : ZMod M, ∑ a ∈ mirrorTangentFinset Γ n,
      f (((((k.val : ℤ) * K) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + a) := by
  have hc : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ n) = 2 := Int.ediv_mul_cancel hn
  refine Eq.trans ?_ (Finset.sum_product' (s := Finset.univ) (t := mirrorTangentFinset Γ n)
    (f := fun (k : ZMod M) a ↦ f (((((k.val : ℤ) * K) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + a)))
  symm
  refine Finset.sum_bij (fun x _ ↦ (((((x.1.val : ℤ) * K) • n : Fin d → ℤ)) :
    (Fin d → ℤ) ⧸ Γ) + x.2) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun b hb ↦ ?_)
    (fun _ _ ↦ rfl)
  · obtain ⟨-, ha⟩ := Finset.mem_product.1 hx
    refine mem_mirrorFoldFinset.2 (AddSubgroup.add_mem _ (AddSubgroup.mem_map_of_mem _ ?_)
      (AddSubgroup.map_mono (f := QuotientAddGroup.mk' Γ) (mirrorTangent_le_mirrorFoldPeriods K)
        (mem_mirrorTangentFinset.1 ha)))
    exact le_sup_right (a := mirrorTangent n) (AddSubgroup.mem_zmultiples_iff.2
      ⟨(x.1.val : ℤ), by rw [smul_smul]⟩)
  · obtain ⟨k, q⟩ := x
    obtain ⟨k', q'⟩ := y
    obtain ⟨-, hq⟩ := Finset.mem_product.1 hx
    obtain ⟨-, hq'⟩ := Finset.mem_product.1 hy
    obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hq)
    obtain ⟨p', hp', rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hq')
    simp only [QuotientAddGroup.mk'_apply] at hxy ⊢
    have hΓ := QuotientAddGroup.eq.1 (show (((((k.val : ℤ) * K) • n + p : Fin d → ℤ)) :
        (Fin d → ℤ) ⧸ Γ) = ((((k'.val : ℤ) * K) • n + p' : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) by
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_add]
      exact hxy)
    have key : 2 / (n ⬝ᵥ n) * (n ⬝ᵥ (-(((k.val : ℤ) * K) • n + p) + (((k'.val : ℤ) * K) • n +
        p'))) = 2 * K * ((k'.val : ℤ) - k.val) := by
      simp only [dotProduct_add, dotProduct_neg, dotProduct_smul, (mem_mirrorTangent.1 hp).2,
        (mem_mirrorTangent.1 hp').2, smul_eq_mul, add_zero]
      linear_combination (K * ((k'.val : ℤ) - k.val)) * hc
    have hd := hdvd _ hΓ
    rw [key] at hd
    obtain ⟨c, hc'⟩ := hd
    have hdiv : (k'.val : ℤ) - k.val = M * c := by
      have h2K : (2 * K) ≠ 0 := (mul_pos two_pos hK).ne'
      exact mul_left_cancel₀ h2K (by linear_combination hc')
    have hk : k = k' := by
      refine ZMod.val_injective _ ?_
      have h1 : (k.val : ℤ) < M := by exact_mod_cast ZMod.val_lt k
      have h2 : (k'.val : ℤ) < M := by exact_mod_cast ZMod.val_lt k'
      have h1' : (0 : ℤ) ≤ k.val := Int.natCast_nonneg _
      have h2' : (0 : ℤ) ≤ k'.val := Int.natCast_nonneg _
      have : c = 0 := by
        by_contra hc0
        rcases lt_or_gt_of_ne hc0 with h | h <;> nlinarith
      rw [this, mul_zero, sub_eq_zero] at hdiv
      exact_mod_cast hdiv.symm
    subst hk
    exact Prod.ext rfl (add_left_cancel hxy)
  · obtain ⟨v, hv, rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorFoldFinset.1 hb)
    obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hv
    obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    refine ⟨((j : ZMod M), (p : (Fin d → ℤ) ⧸ Γ)), Finset.mem_product.2 ⟨Finset.mem_univ _,
      mk_mem_mirrorTangentFinset hp⟩, ?_⟩
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_add, add_comm (p : (Fin d → ℤ) ⧸ Γ)]
    congr 1
    rw [QuotientAddGroup.eq]
    have hjM : ((M : ℕ) : ℤ) ∣ j - ((j : ZMod M).val : ℤ) := by
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_
      rw [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_self]
    obtain ⟨c, hc⟩ := hjM
    have e : -((((j : ZMod M).val : ℤ) * K) • n : Fin d → ℤ) + j • (K • n) =
        c • (((M : ℤ) * K) • n) := by
      funext i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (K * n i) * hc
    rw [e]
    exact Γ.zsmul_mem hmem _

end Periods

/-! ### The folded sum of the tangential source over the folded classes -/

section Classes

variable [Group G] [MeasurableSpace G] [MeasurableInv G] [Fintype ((Fin d → ℤ) ⧸ Γ)]
  {n : Fin d → ℤ} {hn : n ⬝ᵥ n ∣ 2} {a K : ℤ} {g₀ g₁ : periodStabilizer Γ}

/-- **`S_f` is invariant under the folded periods** (YM4/LP L1031: "invariant under `Q_f`"):
`v = p + jK n` with `p ∈ P_∥` is a tangential translation followed by a normal one. -/
theorem faceFoldSum_comp_congr_addLeft_of_mem_mirrorFoldPeriods
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hmem : ((M : ℤ) * K) • n ∈ Γ) (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    {v : Fin d → ℤ} (hv : v ∈ mirrorFoldPeriods n K)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B)
        (U ∘ LatticeLink.congr (Equiv.addLeft (v : (Fin d → ℤ) ⧸ Γ)) (Equiv.refl (Fin d))) =
      RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B) U := by
  obtain ⟨p, hp, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hv
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
  have e : ((p + j • (K • n) : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) = (p : (Fin d → ℤ) ⧸ Γ) +
      (((j * K) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) := by
    rw [QuotientAddGroup.mk_add, smul_smul]
  rw [e, ← comp_congr_addLeft_comp_congr_addLeft,
    faceFoldSum_comp_congr_addLeft_smul hg₀ hg₁ hmem _ j,
    faceFoldSum_mirrorTangentSum_comp_congr_addLeft hg₀ hg₁ M B hp]

/-- **A face of the normal commutes with the tangential translations of the torus fields**:
`(Q g₀ V) ∘ T_q = Q g₀ (V ∘ T_q)` for `q ∈ P_∥/Γ`. -/
theorem toFun_quotientIsometry_comp_congr_addLeft_of_mem
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    {q : (Fin d → ℤ) ⧸ Γ} (hq : q ∈ mirrorTangentFinset Γ n)
    (V : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G g₀).toFun V ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _) =
      (quotientIsometry Γ G g₀).toFun (V ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _)) := by
  obtain ⟨p, hp, rfl⟩ := AddSubgroup.mem_map.1 (mem_mirrorTangentFinset.1 hq)
  have h := congrArg (fun τ : Transformation (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d)) G ↦
    τ.toFun V) (commute_quotientIsometry_inl_of_coe_eq (G := G)
      (mem_mirrorTangent.1 hp).2 hg₀).inv_left.eq
  simp only [Transformation.mul_def, Transformation.comp_toFun,
    toFun_inv_quotientIsometry_inl] at h
  rw [QuotientAddGroup.mk'_apply]
  exact h

/-- **The folded sum of the tangential source as a sum over the folded classes** (YM4/LP
L1024–1030: translated copies in the even slabs, reflected copies in the odd ones): on a torus with
the normal period `MK n`, for the faces `g₀`, `g₁` of `mirror n a`, `mirror n (a + K)` and the
tangential source `s` of a test `B`, `S_f(U) = ∑_{q ∈ Q_f/Γ} (B((U ∘ T_q)~) + B((Q g₀ (U ∘ T_q))~))`
(the reflected copies through the face `g₀`; LP's printed form through the face `c + H` is
`faceFoldSum_mirrorTangentSum_upper`). -/
theorem faceFoldSum_mirrorTangentSum
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hK : 0 < K) (hmem : ((M : ℤ) * K) • n ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * K) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B) U =
      ∑ q ∈ mirrorFoldFinset Γ n K,
        (B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))) +
          B (linkQuotientPullback Γ ((quotientIsometry Γ G g₀).toFun
            (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))))) := by
  set c : (Fin d → ℤ) ⧸ Γ := ((K • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) with hc
  have hcmem : c ∈ (mirrorFoldPeriods n K).map (QuotientAddGroup.mk' Γ) :=
    AddSubgroup.mem_map_of_mem _ (smul_mem_mirrorFoldPeriods K)
  unfold RandomField.faceFoldSum
  have h := sum_zmod_two_mul (R := ℝ) M (fun i : ℕ ↦ (wallCopy
    (RandomField.reflObsAut (quotientIsometry Γ G g₀))
    (RandomField.reflObsAut (quotientIsometry Γ G g₁)) 0 (i : ℤ)
      (fun U ↦ (mirrorTangentSum Γ n B U : ℂ)) U).re)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h
  rw [h]
  simp only [RandomField.wallCopy_reflObsAut_two_mul,
    RandomField.wallCopy_reflObsAut_two_mul_add_one, MulAut.mul_apply,
    RandomField.transformObsAut_apply, RandomField.reflObsAut_apply,
    toFun_inv_zpow_quotientIsometry_mul_quotientIsometry hg₀ hg₁, Complex.conj_ofReal,
    Complex.ofReal_re]
  unfold mirrorTangentSum
  simp only [comp_congr_addLeft_comp_congr_addLeft]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · exact (sum_mirrorFoldFinset hn hK hmem hdvd (fun q ↦ B (linkQuotientPullback Γ
      (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))))).symm
  · have e : ∀ k : ZMod M, ((((((k.val : ℤ) + 1) * K) • n : Fin d → ℤ)) : (Fin d → ℤ) ⧸ Γ) =
        ((((k.val : ℤ) * K) • n : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) + c := fun k ↦ by
      rw [hc, ← QuotientAddGroup.mk_add, add_mul, one_mul, add_smul]
    rw [← sum_mirrorFoldFinset_add hcmem, sum_mirrorFoldFinset hn hK hmem hdvd]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun q hq ↦ ?_
    rw [toFun_quotientIsometry_comp_congr_addLeft_of_mem hg₀ hq,
      comp_congr_addLeft_comp_congr_addLeft, e, add_right_comm]

/-- **YM4/LP's printed `S_f`** (L1024–1027:
`S_f = ∑_{v ∈ Q_f/Γ} ((τ_v B)^Γ + (τ_v θ_{c+H} B)^Γ)`): the folded sum of the tangential source is
`∑_{q ∈ Q_f/Γ} (B((U ∘ T_q)~) + B((Q g₁ (U ∘ T_q))~))`, the reflected copies through the face
`g₁` of `mirror n (a + K)` (LP's `θ_{c+H}`); from `faceFoldSum_mirrorTangentSum` by the
substitution `q ↦ q + K n` of `Q_f/Γ`. -/
theorem faceFoldSum_mirrorTangentSum_upper
    (hg₀ : (g₀ : AffineSignedPerm (Fin d)) = mirrorReflection n hn a)
    (hg₁ : (g₁ : AffineSignedPerm (Fin d)) = mirrorReflection n hn (a + K)) {M : ℕ} [NeZero M]
    (hK : 0 < K) (hmem : ((M : ℤ) * K) • n ∈ Γ)
    (hdvd : ∀ γ ∈ Γ, 2 * ((M : ℤ) * K) ∣ 2 / (n ⬝ᵥ n) * (n ⬝ᵥ γ))
    (B : (LatticeLink (Fin d → ℤ) (Fin d) → G) → ℝ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    RandomField.faceFoldSum (quotientIsometry Γ G g₀) (quotientIsometry Γ G g₁) M
        (mirrorTangentSum Γ n B) U =
      ∑ q ∈ mirrorFoldFinset Γ n K,
        (B (linkQuotientPullback Γ (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))) +
          B (linkQuotientPullback Γ ((quotientIsometry Γ G g₁).toFun
            (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _))))) := by
  rw [faceFoldSum_mirrorTangentSum hg₀ hg₁ hK hmem hdvd B U, Finset.sum_add_distrib,
    Finset.sum_add_distrib]
  congr 1
  simp only [toFun_quotientIsometry_of_coe_eq_add hg₀ hg₁, comp_congr_addLeft_comp_congr_addLeft]
  exact (sum_mirrorFoldFinset_add (AddSubgroup.mem_map_of_mem _ (smul_mem_mirrorFoldPeriods K))
    (fun q ↦ B (linkQuotientPullback Γ ((quotientIsometry Γ G g₀).toFun
      (U ∘ LatticeLink.congr (Equiv.addLeft q) (Equiv.refl _)))))).symm

end Classes

/-! ### The coordinate normals of the cubic tori -/

section Coordinate

variable {μ : Fin d} {N M h : ℕ}

/-- **The cubic torus `2Nℤᵈ`, `N = Mh`, has the normal period `M (2h) e_μ`** (the hypothesis
`hmem` at the coordinate faces `2 x_μ = m₀ + 2hk`). -/
theorem mul_two_mul_smul_single_mem_of_ker_cubicProjHom
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (hN : N = M * h) (μ : Fin d) :
    ((M : ℤ) * (2 * h)) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
  have e : ((M : ℤ) * (2 * h)) = ((2 * N : ℕ) : ℤ) := by rw [hN]; push_cast; ring
  rw [e, ← hΓ, ker_cubicProjHom_eq_piPeriods]
  exact smul_single_mem_piPeriods _ μ

/-- **The mirror coordinate of the coordinate faces of `2Nℤᵈ` is defined modulo `2M (2h)`**
(the hypothesis `hdvd`). -/
theorem dvd_two_div_mul_single_dotProduct_of_ker_cubicProjHom
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (hN : N = M * h) (μ : Fin d) :
    ∀ γ ∈ Γ, 2 * ((M : ℤ) * (2 * h)) ∣
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ γ) := fun γ hγ ↦ by
  have e : 2 * ((M : ℤ) * (2 * h)) = 2 * ((2 * N : ℕ) : ℤ) := by rw [hN]; push_cast; ring
  rw [two_div_mul_single_dotProduct, e]
  exact mul_dvd_mul_left 2 (dvd_apply_of_ker_cubicProjHom hΓ hγ μ)

/-- **The cubic torus `2Nℤᵈ`, `N = Mh`, lies in the folded periods of `e_μ`** (YM4/LP L1002,
L1011–1013: `Γ ⊂ Q_f`; the coordinate twin of `diagSplitLattice_mul_le_diagFoldPeriods`): a
period `γ` is `(γ − γ_μ e_μ) + γ_μ e_μ` with `γ − γ_μ e_μ ∈ P_∥` and `2h ∣ γ_μ`. -/
theorem ker_cubicProjHom_le_mirrorFoldPeriods_single
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) (hN : N = M * h) (μ : Fin d) :
    Γ ≤ mirrorFoldPeriods (Pi.single μ 1) (2 * h) := by
  intro γ hγ
  have hdiv : ∀ i, ((2 * N : ℕ) : ℤ) ∣ γ i := fun i ↦ dvd_apply_of_ker_cubicProjHom hΓ hγ i
  have h2 : (2 : ℤ) ∣ ((2 * N : ℕ) : ℤ) := ⟨N, by push_cast; ring⟩
  have hp : γ - γ μ • Pi.single μ 1 ∈ mirrorTangent (Pi.single μ 1) := by
    refine mem_mirrorTangent.2 ⟨fun i ↦ ?_, ?_⟩
    · rcases eq_or_ne i μ with rfl | hi
      · simp
      · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hi, smul_zero, sub_zero]
        exact h2.trans (hdiv i)
    · rw [dotProduct_sub, dotProduct_smul, single_dotProduct, single_dotProduct,
        Pi.single_eq_same]
      simp
  obtain ⟨c, hc⟩ := hdiv μ
  have hz : γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈
      AddSubgroup.zmultiples ((2 * (h : ℤ)) • (Pi.single μ 1 : Fin d → ℤ)) :=
    AddSubgroup.mem_zmultiples_iff.2 ⟨(M : ℤ) * c, by
      rw [smul_smul, hc, hN]
      congr 1
      push_cast
      ring⟩
  rw [← sub_add_cancel γ (γ μ • Pi.single μ 1)]
  exact AddSubgroup.add_mem _ (AddSubgroup.mem_sup_left hp) (AddSubgroup.mem_sup_right hz)

end Coordinate

/-! ### The diagonal objects are the normal `e_τ − e_σ` -/

section DiagBridge

variable [Group G] [MeasurableSpace G] [MeasurableInv G] {τ σ : Fin d}
  {hswap : ∀ γ ∈ Γ, γ ∘ Equiv.swap τ σ ∈ Γ}

/-- **The diagonal reflection of the observables is the reflection by the torus isometry of the
diagonal mirror** `x_τ − x_σ = k`. -/
theorem diagReflAut_eq_reflObsAut (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (k : ℤ) :
    diagReflAut (G := G) τ σ k hswap = RandomField.reflObsAut (quotientIsometry Γ G
      ⟨_, mirrorReflection_single_sub_single_mem_periodStabilizer hτσ hn k hswap⟩) :=
  MulEquiv.ext fun F ↦ funext fun U ↦ by
    rw [diagReflAut_apply, RandomField.reflObsAut_apply,
      toFun_quotientIsometry_mirrorReflection_single_sub_single hτσ hn k (hswap := hswap)]

/-- **The translation of the observables by a class `[v]` is the action of the torus translation
by `v`**: `torusShiftAut [v] = T_{Q T_v}` (`F ↦ F ∘ (Q T_v)⁻¹`). -/
theorem torusShiftAut_mk_eq_transformObsAut (v : Fin d → ℤ) :
    torusShiftAut (G := G) ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ) =
      RandomField.transformObsAut (quotientIsometry Γ G
        ⟨SemidirectProduct.inl (Multiplicative.ofAdd v), inl_mem_periodStabilizer _⟩) :=
  MulEquiv.ext fun F ↦ funext fun U ↦ by
    rw [torusShiftAut_apply, RandomField.transformObsAut_apply, toFun_inv_quotientIsometry_inl]

/-- **The diagonal folded sum is the folded sum of the faces of the normal `e_τ − e_σ`.** -/
theorem diagFoldSum_eq_faceFoldSum (hτσ : τ ≠ σ)
    (hn : (Pi.single τ 1 - Pi.single σ 1 : Fin d → ℤ) ⬝ᵥ (Pi.single τ 1 - Pi.single σ 1) ∣ 2)
    (k₀ H : ℤ) (M : ℕ) [NeZero M] (s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ) :
    diagFoldSum τ σ hswap k₀ H M s = RandomField.faceFoldSum
      (quotientIsometry Γ G
        ⟨_, mirrorReflection_single_sub_single_mem_periodStabilizer hτσ hn k₀ hswap⟩)
      (quotientIsometry Γ G
        ⟨_, mirrorReflection_single_sub_single_mem_periodStabilizer hτσ hn (k₀ + H) hswap⟩)
      M s := by
  funext U
  unfold diagFoldSum RandomField.faceFoldSum
  rw [diagReflAut_eq_reflObsAut hτσ hn k₀, diagReflAut_eq_reflObsAut hτσ hn (k₀ + H)]

end DiagBridge

end LatticeGauge
