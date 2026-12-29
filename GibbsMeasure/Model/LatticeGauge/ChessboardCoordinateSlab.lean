/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.FaceReflectionLaw
public import GibbsMeasure.Specification.ReflectionPositivity.FaceChessboard

/-!
# The one-direction chessboard inequality of the Wilson law at coordinate slabs

YM4/LP Lemma `lem:lp-chessboard` (`YM4/LP/YM4_LP.tex` L492–506, upstream `58f1e2e`) and
(lp:eq-fold-partition) `Z_u(t) ≤ Z_f(t)` of `lp:lem-fold-domination` (L1035–1053) at the
coordinate faces of the cubic tori `ℤᵈ ⧸ 2Nℤᵈ` (the coordinate tori `Γ_{M,J}` of LP's proof,
L1011–1013, at `J = Mh`): the instance of the chessboard of `RandomField` (`FaceChessboard`) at
the faces `2 x_μ = m₀ + 2hk`, `k ∈ ℤ`, the closed slabs of height `h` between them (LP's closed
slabs by lifts, L352–355, `mirrorStripLinks`), `N = Mh`, and the Wilson law.

* The face reflections of `TorusIsometry` are the faces of the generic chessboard: three compose to
  one (`faceReflection_mul_faceReflection_mul_faceReflection`), the faces `N` apart in `x_μ` agree
  on the torus (`quotientIsometry_faceReflection_add`), a reflection maps a strip to its mirror
  strip (`sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub`), the slabs above a face lie
  in its closed half of height `2N` (`biUnion_wallHalf_mirrorStripLinks_subset`, by the torus
  periodicity of the strips, `mirrorStripLinks_single_subset_add_mul`), and the translations by
  `c h e_μ` conjugate the faces (`quotientIsometry_inl_mul_faceReflection_mul_inv`) and move the
  slabs (`sites_inv_quotientIsometry_inl_preimage_mirrorStripLinks`).
* The Wilson law is reflection positive at every face on the slabs above it
  (`isReflectionPositiveOn_wilsonMeasure_faceReflection_biUnion_wallHalf`, from
  `isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks`) and invariant under the
  faces (inversion-invariant prior) and the translations.
* **Main results**: `norm_integral_prod_pow_le_prod_wallCopy_faceReflection` (eq:lp-chessboard in
  power form, `d(f_k) ≥ 0`: `integral_prod_wallCopy_faceReflection_nonneg`) and
  `integral_exp_sum_le_integral_exp_faceFoldSum_faceReflection`: **`Z_u(t) ≤ Z_f(t)`**, the
  unfolded weight `exp (t ∑_z s(T_{z h e_μ} U))` against the folded one `exp (t S_f)`,
  `S_f = RandomField.faceFoldSum` of the faces `m₀`, `m₀ + 2h`.

Generality: any group `G`, any unitary `ρ` over `ℂ`, a left- and inversion-invariant probability
prior (Haar measure of a compact group), `β ≥ 0`, any `d`, every `N = Mh ≥ 1` (`M = h = 1`
included), every height `m₀` (site faces for even `m₀`, bond faces for odd `m₀`).
-/

@[expose] public section

noncomputable section

open MeasureTheory MeasureTheory.GibbsMeasure AffineSignedPerm Matrix CubicalCochain
open scoped ComplexConjugate ComplexOrder

namespace LatticeGauge

/-! ### The face reflections compose as parallel mirrors -/

section Faces

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d}
  {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}

/-- **Three coordinate face reflections compose to one**: `R_a R_b R_c = R_{a - b + c}`. -/
theorem faceReflection_mul_faceReflection_mul_faceReflection (a b c : ℤ) :
    faceReflection μ hsplit a * faceReflection μ hsplit b * faceReflection μ hsplit c =
      faceReflection μ hsplit (a - b + c) := by
  have h := faceReflection_mul_faceReflection (hsplit := hsplit) (a - b + c) c
  rw [show a - b + c - c = a - b by ring,
    ← faceReflection_mul_faceReflection (hsplit := hsplit) a b] at h
  rw [← h, mul_assoc, faceReflection_mul_self, mul_one]

/-- The inverse of a translation of the torus is the translation by the opposite vector. -/
theorem inv_inl_mem_periodStabilizer (v : Fin d → ℤ) :
    (⟨SemidirectProduct.inl (Multiplicative.ofAdd v), inl_mem_periodStabilizer _⟩ :
        periodStabilizer Γ)⁻¹ =
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd (-v)), inl_mem_periodStabilizer _⟩ :=
  Subtype.ext (by rw [Subgroup.coe_inv, ← map_inv, ofAdd_neg])

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The inverse translation of the torus fields reads them at the translated links**:
`T_v⁻¹ U = U ∘ (· + v)`. -/
theorem toFun_inv_quotientIsometry_inl (v : Fin d → ℤ)
    (U : LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) :
    (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
        inl_mem_periodStabilizer _⟩)⁻¹.toFun U =
      U ∘ LatticeLink.congr (Equiv.addLeft ((v : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d)) := by
  have hspin : ∀ l, (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd v),
      inl_mem_periodStabilizer _⟩).spin l = MeasurableEquiv.refl G := fun l ↦ by
    simp [quotientIsometry_apply, cubicalTransformation]
  funext l
  change ((quotientIsometry Γ G _).spin ((quotientIsometry Γ G _).sites l)).symm
    (U ((quotientIsometry Γ G _).sites.symm.symm l)) = _
  rw [hspin, Equiv.symm_symm, quotientIsometry_inl_sites]
  simp [LatticeLink.congr_apply, add_comm]

end Faces

/-! ### The closed strips: monotonicity and torus periodicity -/

section Strips

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)}

/-- **A thinner strip inside a thicker one**: `[a', a' + H'] ⊆ [a, a + H]` gives the inclusion of
the closed strips by lifts, for every normal. -/
theorem mirrorStripLinks_mono {n : Fin d → ℤ} {a H a' H' : ℤ} (h1 : a ≤ a')
    (h2 : a' + H' ≤ a + H) : mirrorStripLinks Γ n a' H' ⊆ mirrorStripLinks Γ n a H := by
  rintro _ ⟨l, hl, rfl⟩
  exact ⟨l, fun y hy ↦ ⟨by linarith [(hl y hy).1], by linarith [(hl y hy).2]⟩, rfl⟩

/-- **The strips are periodic on the torus**: if `P e_μ ∈ Γ`, the strip at height `a` of the
coordinate mirror is contained in the strip at `a + 2Pk` (a lift moved by `Pk e_μ`). -/
theorem mirrorStripLinks_single_subset_add_mul {μ : Fin d} {P : ℤ}
    (hP : P • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) (a H k : ℤ) :
    mirrorStripLinks Γ (Pi.single μ 1) a H ⊆
      mirrorStripLinks Γ (Pi.single μ 1) (a + 2 * P * k) H := by
  rintro _ ⟨l, hl, rfl⟩
  have key (z : Fin d → ℤ) :
      2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) *
          (Pi.single μ 1 ⬝ᵥ (z + (P * k) • Pi.single μ 1)) - (a + 2 * P * k) =
        2 / (Pi.single μ (1 : ℤ) ⬝ᵥ Pi.single μ 1) * (Pi.single μ 1 ⬝ᵥ z) - a := by
    rw [two_div_mul_single_dotProduct, two_div_mul_single_dotProduct]
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    ring
  refine ⟨⟨l.site + (P * k) • Pi.single μ 1, l.dir⟩, fun y hy ↦ ?_, ?_⟩
  · rcases hy with rfl | rfl
    · rw [key]
      exact hl _ (Set.mem_insert _ _)
    · rw [show l.site + (P * k) • Pi.single μ 1 + Pi.single l.dir 1 =
        (l.site + Pi.single l.dir 1) + (P * k) • Pi.single μ 1 by abel, key]
      exact hl _ (Set.mem_insert_of_mem _ rfl)
  · have hmem : (P * k) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
      rw [mul_comm, mul_smul]
      exact Γ.zsmul_mem hP k
    dsimp only
    rw [QuotientAddGroup.mk_add, (QuotientAddGroup.eq_zero_iff _).2 hmem, add_zero]

/-- **The slabs above a face lie in its closed half**: on a torus with `2N e_μ ∈ Γ`, `N = Mh`, the
closed slabs `z ∈ {w, …, w + M - 1}` (mod `2M`) of height `2h` between the faces
`2 x_μ = m₀ + 2hk` lie in the closed strip of height `2N` above the face `m₀ + 2hw`. -/
theorem biUnion_wallHalf_mirrorStripLinks_subset {μ : Fin d} {N : ℕ}
    (hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) {M h : ℕ} [NeZero M]
    (hN : N = M * h) (m₀ : ℤ) (w : ZMod (2 * M)) :
    ⋃ z ∈ wallHalf M w, mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (z.val : ℤ)) (2 * h) ⊆
      mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (w.val : ℤ)) (2 * N) := by
  intro l hl
  obtain ⟨z, hz, hl⟩ := Set.mem_iUnion₂.1 hl
  have ht := mem_wallHalf.1 hz
  obtain ⟨k, hk⟩ : ((2 * M : ℕ) : ℤ) ∣ ((z - w).val : ℤ) - ((z.val : ℤ) - w.val) := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 ?_
    simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
  have hsub := mirrorStripLinks_single_subset_add_mul hP (m₀ + 2 * h * (z.val : ℤ)) (2 * h) k hl
  have e : m₀ + 2 * h * (z.val : ℤ) + 2 * (2 * N : ℤ) * k =
      m₀ + 2 * h * (w.val : ℤ) + 2 * h * ((z - w).val : ℤ) := by
    rw [hN]
    push_cast at hk ⊢
    linear_combination (-2 * (h : ℤ)) * hk
  rw [e] at hsub
  refine mirrorStripLinks_mono ?_ ?_ hsub
  · have : (0 : ℤ) ≤ 2 * h * ((z - w).val : ℤ) := by positivity
    linarith
  · have h1 : ((z - w).val : ℤ) + 1 ≤ M := by exact_mod_cast ht
    have h0 : (0 : ℤ) ≤ h := by positivity
    rw [hN]
    push_cast
    nlinarith

end Strips

/-! ### The faces `2 x_μ = m₀ + 2hk` as the faces of the slab chessboard -/

section Walls

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} {μ : Fin d}
  {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}
  {G : Type*} [Group G] [MeasurableSpace G] [MeasurableInv G]

/-- **The faces `2 x_μ = m₀ + 2hk` compose as parallel mirrors**: `θ_a θ_b θ_c = θ_{a - b + c}`. -/
theorem quotientIsometry_faceReflection_mul_mul (m₀ h a b c : ℤ) :
    quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * a)) *
        quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * b)) *
        quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * c)) =
      quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * (a - b + c))) := by
  rw [← map_mul, ← map_mul, faceReflection_mul_faceReflection_mul_faceReflection]
  congr 2
  ring

/-- **The faces half a period apart agree on the torus**: `θ_M = θ_0` when `2hM = P` and
`P e_μ ∈ Γ`. -/
theorem quotientIsometry_faceReflection_wall_period {P : ℤ}
    (hP : P • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ) (m₀ h M : ℤ) (hhM : 2 * h * M = P) :
    quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * M)) =
      quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * 0)) := by
  rw [hhM, mul_zero, add_zero, quotientIsometry_faceReflection_add hP]

/-- **A face reflection maps a strip to its mirror strip**: the reflection in `2 x_μ = m` pulls
the strip `[a, a + H]` back into `[2m - a - H, 2m - a]` (the case `a = m` is
`sites_preimage_mirrorStripLinks_faceReflection`). -/
theorem sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (m a H : ℤ) :
    (quotientIsometry Γ G (faceReflection μ hsplit m)).sites ⁻¹'
        mirrorStripLinks Γ (Pi.single μ 1) a H ⊆
      mirrorStripLinks Γ (Pi.single μ 1) (2 * m - a - H) H := by
  have hR : faceReflection μ hsplit m =
      ⟨SemidirectProduct.inl (Multiplicative.ofAdd ((a - m) • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩ * faceReflection μ hsplit (2 * m - a) := by
    rw [show a - m = m - (2 * m - a) by ring, ← faceReflection_mul_faceReflection, mul_assoc,
      faceReflection_mul_self, mul_one]
  intro l hl
  rw [hR, map_mul] at hl
  have h1 := sites_preimage_mirrorStripLinks_add_two_mul (Γ := Γ) (G := G) (μ := μ)
    (2 * m - a) (a - m) H
  rw [show 2 * m - a + 2 * (a - m) = a by ring] at h1
  exact sites_preimage_mirrorStripLinks_faceReflection (hsplit := hsplit) (2 * m - a) H
    (h1 (show (quotientIsometry Γ G (faceReflection μ hsplit (2 * m - a))).sites l ∈ _ from hl))

/-- **The translations along the normal conjugate the faces**: `T θ_k T⁻¹ = θ_{k + c}` for the
translation `T` by `c h e_μ` (`faceReflection_add_two_mul_mul`). -/
theorem quotientIsometry_inl_mul_faceReflection_mul_inv (m₀ h c k : ℤ) :
    quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd ((c * h) • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩ *
        quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)) *
        (quotientIsometry Γ G ⟨SemidirectProduct.inl
          (Multiplicative.ofAdd ((c * h) • Pi.single μ 1)), inl_mem_periodStabilizer _⟩)⁻¹ =
      quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * (k + c))) := by
  have h1 := faceReflection_add_two_mul_mul (hsplit := hsplit) (m₀ + 2 * h * k) (c * h)
  rw [← map_inv, ← map_mul, ← map_mul, ← h1, mul_assoc, mul_inv_cancel, mul_one]
  congr 2
  ring

/-- **The inverse translation by `c h e_μ` carries the slab `0` onto the slab `c`.** -/
theorem sites_inv_quotientIsometry_inl_preimage_mirrorStripLinks (m₀ h c H : ℤ) :
    (quotientIsometry Γ G ⟨SemidirectProduct.inl (Multiplicative.ofAdd ((c * h) • Pi.single μ 1)),
        inl_mem_periodStabilizer _⟩)⁻¹.sites ⁻¹'
        mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * 0) H ⊆
      mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * c) H := by
  rw [← map_inv, inv_inl_mem_periodStabilizer,
    show m₀ + 2 * h * 0 = m₀ + 2 * h * c + 2 * -(c * h) by ring, ← neg_smul]
  exact sites_preimage_mirrorStripLinks_add_two_mul _ _ H

end Walls

/-! ### The Wilson law at the coordinate slabs -/

section Wilson

variable {d : ℕ} {Γ : AddSubgroup (Fin d → ℤ)} [Fintype ((Fin d → ℤ) ⧸ Γ)] {G : Type*} [Group G]
  [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] {n : Type*} [Fintype n]
  [DecidableEq n] {μ : Fin d} {hsplit : ∀ γ ∈ Γ, γ μ • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ}
  {N : ℕ} [NeZero N]

/-- **Reflection positivity at a face on the slabs above it**: the Wilson law of `ℤᵈ ⧸ 2Nℤᵈ`,
`N = Mh`, is reflection positive at the face `2 x_μ = m₀ + 2hw` on the bounded Borel observables
of the closed slabs `w, …, w + M - 1` (from
`isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks`). -/
theorem isReflectionPositiveOn_wilsonMeasure_faceReflection_biUnion_wallHalf {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (w : ZMod (2 * M)) :
    RandomField.IsReflectionPositiveOn
      (wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ)
      (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * (w.val : ℤ)))).toFun
      (⋃ z ∈ wallHalf M w,
        mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (z.val : ℤ)) (2 * h)) := by
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have hpos := isReflectionPositive_wilsonMeasure_faceReflection_mirrorStripLinks (ν := ν)
    (hsplit := hsplit) hΓ (m₀ + 2 * h * (w.val : ℤ)) ρ hρ hβ
  have hon := hpos (Set.toFinite (⋃ z ∈ wallHalf M w,
    mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (z.val : ℤ)) (2 * h))).toFinset (by
      rw [Set.Finite.coe_toFinset]
      exact biUnion_wallHalf_mirrorStripLinks_subset hP hN m₀ w)
  rwa [Set.Finite.coe_toFinset] at hon

/-- **YM4/LP Lemma `lem:lp-chessboard`, `d(f_k) ≥ 0`** (L500–503) at the coordinate slabs of
`ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh`: the Wilson expectation of the dissemination of a bounded Borel
observable `f` of the closed slab `j` (height `h`, between the faces `2 x_μ = m₀ + 2hk`) by the
group generated by the faces `m₀`, `m₀ + 2h` is a nonnegative real. -/
theorem integral_prod_wallCopy_faceReflection_nonneg {ν : Measure G} [IsProbabilityMeasure ν]
    [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (j : ZMod (2 * M)) {f : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℂ}
    (hf : f ∈ RandomField.boundedObservables (E := G)
      (mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (j.val : ℤ)) (2 * h))) :
    0 ≤ ∫ U, (∏ z : ZMod (2 * M), wallCopy
        (RandomField.reflObsAut (quotientIsometry Γ G (faceReflection μ hsplit m₀)))
        (RandomField.reflObsAut (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))))
        (j.val : ℤ) (z.val : ℤ) f) U
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ := by
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have hpos0 := isReflectionPositiveOn_wilsonMeasure_faceReflection_biUnion_wallHalf (ν := ν)
    (hsplit := hsplit) hΓ hN m₀ ρ hρ hβ (0 : ZMod (2 * M))
  rw [ZMod.val_zero, Nat.cast_zero] at hpos0
  have key := RandomField.integral_prod_wallCopy_nonneg_of_faces
    (θ := fun k : ℤ ↦ quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)))
    (slab := fun k : ℤ ↦ mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * k) (2 * h))
    (quotientIsometry_faceReflection_mul_mul m₀ h)
    (quotientIsometry_faceReflection_wall_period hP m₀ h M (by rw [hN]; push_cast; ring))
    (measurePreserving_quotientIsometry_wilsonMeasure _ ν
      (measurePreserving_quotientIsometry_spin ν _) (measurable_wilsonPlaquetteAction ρ hρ β)
      (wilsonAction_conj ρ β) (wilsonAction_inv ρ β))
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 0) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 0) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (-1 - k) by ring] at h')
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 1) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 1) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (1 - k) by ring] at h')
    hpos0 j hf
  rwa [show m₀ + 2 * (h : ℤ) * 0 = m₀ by ring, show m₀ + 2 * (h : ℤ) * 1 = m₀ + 2 * h by ring]
    at key

/-- **YM4/LP Lemma `lem:lp-chessboard`, (eq:lp-chessboard)** (L492–506) at the coordinate slabs,
in power form: on `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh` (LP's normal height period `2MH`, `H = h`), for
`β ≥ 0`, a left- and inversion-invariant probability prior and bounded Borel observables `f_k` of
the closed slabs `k ∈ ℤ/2M` of height `h` between the faces `2 x_μ = m₀ + 2hk`,
`‖μ_Γ(∏_k f_k)‖^{2M} ≤ ∏_k ‖d(f_k)‖`, `d(f_k)` the expectation of the dissemination of `f_k` by
the group generated by the faces `m₀`, `m₀ + 2h` (nonnegative,
`integral_prod_wallCopy_faceReflection_nonneg`). -/
theorem norm_integral_prod_pow_le_prod_wallCopy_faceReflection {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) (f : ZMod (2 * M) → (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℂ)
    (hf : ∀ z, f z ∈ RandomField.boundedObservables (E := G)
      (mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * (z.val : ℤ)) (2 * h))) :
    ‖∫ U, (∏ z, f z) U ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ‖ ^
        (2 * M) ≤
      ∏ z, ‖∫ U, (∏ z' : ZMod (2 * M), wallCopy
          (RandomField.reflObsAut (quotientIsometry Γ G (faceReflection μ hsplit m₀)))
          (RandomField.reflObsAut (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))))
          (z.val : ℤ) (z'.val : ℤ) (f z)) U
        ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
          (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ‖ := by
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have key := RandomField.norm_integral_prod_pow_le_prod_wallCopy_of_faces
    (θ := fun k : ℤ ↦ quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)))
    (slab := fun k : ℤ ↦ mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * k) (2 * h))
    (quotientIsometry_faceReflection_mul_mul m₀ h)
    (quotientIsometry_faceReflection_wall_period hP m₀ h M (by rw [hN]; push_cast; ring))
    (fun _ ↦ measurePreserving_quotientIsometry_wilsonMeasure _ ν
      (measurePreserving_quotientIsometry_spin ν _) (measurable_wilsonPlaquetteAction ρ hρ β)
      (wilsonAction_conj ρ β) (wilsonAction_inv ρ β))
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 0) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 0) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (-1 - k) by ring] at h')
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 1) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 1) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (1 - k) by ring] at h')
    (isReflectionPositiveOn_wilsonMeasure_faceReflection_biUnion_wallHalf (ν := ν)
      (hsplit := hsplit) hΓ hN m₀ ρ hρ hβ) f hf
  rwa [show m₀ + 2 * (h : ℤ) * 0 = m₀ by ring, show m₀ + 2 * (h : ℤ) * 1 = m₀ + 2 * h by ring]
    at key

/-- **YM4/LP (lp:eq-fold-partition), `Z_u(t) ≤ Z_f(t)`, at the coordinate slabs**
(`YM4/LP/YM4_LP.tex` L1035–1053, upstream `58f1e2e`): on `ℤᵈ ⧸ 2Nℤᵈ`, `N = Mh` (LP's `Γ_{M,J}`
at `J = Mh`, `w = h e_μ`), for `β ≥ 0`, a left- and inversion-invariant probability prior, a
bounded real Borel observable `s` of the closed slab between the faces `2 x_μ = m₀`, `m₀ + 2h`
and real `t`: the Wilson expectation of the unfolded weight `exp (t ∑_z s(T_{z h e_μ} U))`
(LP's `Z_u(t)` normalised by `Z_Γ(0)`) is at most that of the folded weight `exp (t S_f)`,
`S_f = RandomField.faceFoldSum` (the copies of `s` into the `2M` slabs by the group generated by
the faces `m₀`, `m₀ + 2h`; LP's `Z_f(t)`). Proof as LP's: the chessboard with the slab functions
`f_z = exp (t s(T_{z h e_μ} ·))`, each of whose disseminations is a translate of the folded
weight (`RandomField.integral_exp_sum_le_integral_exp_faceFoldSum`). -/
theorem integral_exp_sum_le_integral_exp_faceFoldSum_faceReflection {ν : Measure G}
    [IsProbabilityMeasure ν] [ν.IsMulLeftInvariant] [ν.IsInvInvariant]
    (hΓ : (cubicProjHom fun _ : Fin d ↦ 2 * N).ker = Γ) {M h : ℕ} [NeZero M] (hN : N = M * h)
    (m₀ : ℤ) (ρ : G →* unitaryGroup n ℂ) (hρ : ∀ i j, Measurable fun x ↦ (ρ x : Matrix n n ℂ) i j)
    {β : ℝ} (hβ : 0 ≤ β) {s : (LatticeLink ((Fin d → ℤ) ⧸ Γ) (Fin d) → G) → ℝ}
    (hsm : Measurable s) (hsd : DependsOn s (mirrorStripLinks Γ (Pi.single μ 1) m₀ (2 * h)))
    {C : ℝ} (hC : ∀ U, |s U| ≤ C) (t : ℝ) :
    ∫ U, Real.exp (t * ∑ z : ZMod (2 * M), s (U ∘ LatticeLink.congr (Equiv.addLeft
        ((((z.val : ℤ) * h) • Pi.single μ 1 : Fin d → ℤ) : (Fin d → ℤ) ⧸ Γ))
        (Equiv.refl (Fin d))))
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ ≤
    ∫ U, Real.exp (t * RandomField.faceFoldSum (quotientIsometry Γ G (faceReflection μ hsplit m₀))
        (quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h))) M s U)
      ∂wilsonMeasure ν (QuotientAddGroup.mk ∘ (Pi.single · 1))
        (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ := by
  have : IsProbabilityMeasure (wilsonMeasure ν
      (QuotientAddGroup.mk ∘ (Pi.single · (1 : ℤ)) : Fin d → (Fin d → ℤ) ⧸ Γ)
      (fun g ↦ β * (Fintype.card n - RCLike.re (trace (ρ g : Matrix n n ℂ)))) Finset.univ) :=
    isProbabilityMeasure_wilsonMeasure (measurable_wilsonPlaquetteAction ρ hρ β)
      (abs_wilsonPlaquetteAction_le ρ β)
  have hP : (2 * N : ℤ) • (Pi.single μ 1 : Fin d → ℤ) ∈ Γ := by
    have h2 := smul_single_mem_piPeriods (d := d) ((2 * N : ℕ) : ℤ) μ
    rw [← hΓ, ker_cubicProjHom_eq_piPeriods]
    push_cast at h2 ⊢
    exact h2
  have hsd' : DependsOn s (mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * 0) (2 * h)) := by
    rwa [mul_zero, add_zero]
  have key := RandomField.integral_exp_sum_le_integral_exp_faceFoldSum
    (θ := fun k : ℤ ↦ quotientIsometry Γ G (faceReflection μ hsplit (m₀ + 2 * h * k)))
    (slab := fun k : ℤ ↦ mirrorStripLinks Γ (Pi.single μ 1) (m₀ + 2 * h * k) (2 * h))
    (τ := fun c : ℤ ↦ quotientIsometry Γ G ⟨SemidirectProduct.inl
      (Multiplicative.ofAdd ((c * h) • Pi.single μ 1)), inl_mem_periodStabilizer _⟩)
    (quotientIsometry_faceReflection_mul_mul m₀ h)
    (quotientIsometry_faceReflection_wall_period hP m₀ h M (by rw [hN]; push_cast; ring))
    (fun _ ↦ measurePreserving_quotientIsometry_wilsonMeasure _ ν
      (measurePreserving_quotientIsometry_spin ν _) (measurable_wilsonPlaquetteAction ρ hρ β)
      (wilsonAction_conj ρ β) (wilsonAction_inv ρ β))
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 0) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 0) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (-1 - k) by ring] at h')
    (fun k ↦ by
      have h' := sites_preimage_mirrorStripLinks_faceReflection_two_mul_sub (G := G)
        (hsplit := hsplit) (m₀ + 2 * h * 1) (m₀ + 2 * h * k) (2 * h)
      rwa [show 2 * (m₀ + 2 * (h : ℤ) * 1) - (m₀ + 2 * h * k) - 2 * h =
        m₀ + 2 * h * (1 - k) by ring] at h')
    (isReflectionPositiveOn_wilsonMeasure_faceReflection_biUnion_wallHalf (ν := ν)
      (hsplit := hsplit) hΓ hN m₀ ρ hρ hβ)
    (fun c k ↦ quotientIsometry_inl_mul_faceReflection_mul_inv m₀ h c k)
    (fun _ ↦ measurePreserving_quotientIsometry_inl_wilsonMeasure ν _ ρ hρ β)
    (fun c ↦ sites_inv_quotientIsometry_inl_preimage_mirrorStripLinks m₀ h c (2 * h))
    (hsm.cylinderEvents_of_dependsOn hsd') hC t
  simp only [toFun_inv_quotientIsometry_inl] at key
  rwa [show m₀ + 2 * (h : ℤ) * 0 = m₀ by ring, show m₀ + 2 * (h : ℤ) * 1 = m₀ + 2 * h by ring]
    at key

end Wilson

end LatticeGauge
