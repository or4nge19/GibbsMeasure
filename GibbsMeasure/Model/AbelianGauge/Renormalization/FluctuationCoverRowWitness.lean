/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.FluctuationCoverSeparation
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedFluctuationEntry

/-!
# An application of the supported photon rows with a nonzero row at `P = N`

QED3.tex 31a47c5 prop:rgcov-supported-rows (l.13114–13121): the supported rows at the pullback
parameters with the root side of the row's component derived
(`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing`) applied at a datum where
the covering row is nonzero (`exists_weakenedFluctuation_apply_ne_zero`), on the one-copy cover.

* `LatticeGauge.Abelian.torusReduce_self`, `LatticeGauge.Abelian.sliceIndexReduce_self`: the
  reductions along `m ∣ m` are the identity;
* `LatticeGauge.Abelian.val_lt_of_mem_sliceBasisSites_inl_zero`: the sites of the block `0` have
  coordinates below `L`;
* `LatticeGauge.Abelian.exists_abs_le_latticeProj_eq_cubeIndex_of_mem_rootParams_inl_zero`: every
  site of the parameter cube of a root parameter of the block column `0` lies in an `M'`-cube within
  `3L` of the cube `0`;
* `LatticeGauge.Abelian.exists_singleCopy_of_vanishing_ne_zero_witness`: an application at
  `P = N` (not a witness).
-/

@[expose] public section

open Finset Function

namespace LatticeGauge.Abelian

section Self

variable {ι : Type*}

/-- **The reduction along `m ∣ m` is the identity.** -/
theorem torusReduce_self {m : ℕ} (h : m ∣ m) (x : ι → ZMod m) : torusReduce ι h x = x := by
  funext μ
  rw [torusReduce_apply, ZMod.castHom_apply]
  exact ZMod.cast_id m (x μ)

variable [Fintype ι] [LinearOrder ι]

/-- **The slice index reduction along `N ∣ N` is the identity.** -/
theorem sliceIndexReduce_self {L N : ℕ} [NeZero L] [NeZero N] (κ : Type*) (hL : Odd L)
    (h : N ∣ N) (Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) :
    sliceIndexReduce κ hL h Υ = Υ := by
  rcases Υ with c | f
  · change (Sum.inl (torusReduce ι h c.1, c.2) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) =
      Sum.inl c
    exact congrArg (fun x ↦ (Sum.inl (x, c.2) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N))
      (torusReduce_self h c.1)
  · refine congrArg Sum.inr (Subtype.ext ?_)
    change (⟨torusReduce ι (mul_dvd_mul_left L h) f.1.site, f.1.dir⟩ :
      LatticeLink (ι → ZMod (L * N)) ι) = f.1
    exact congrArg (fun x ↦ (⟨x, f.1.dir⟩ : LatticeLink (ι → ZMod (L * N)) ι))
      (torusReduce_self _ f.1.site)

end Self

section BlockColumn

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The sites of the block `0` have coordinates below `L`**: a site of `St(e_i^0)`, the block
of side `L` at the origin of `(ℤ/L N)^ι`, has `x_μ < L` in the coordinates `0 ≤ x_μ < L N`. -/
theorem val_lt_of_mem_sliceBasisSites_inl_zero {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*}
    (i : κ) {x : ι → ZMod (L * N)}
    (hx : x ∈ sliceBasisSites L N (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N))
    (μ : ι) : (x μ).val < L := by
  simp only [sliceBasisSites, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hb : (((x μ).val / L : ℕ) : ZMod N) = 0 := congrFun hx μ
  rw [ZMod.natCast_eq_zero_iff] at hb
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hlt : (x μ).val / L < N :=
    (Nat.div_lt_iff_lt_mul hLpos).2 ((ZMod.val_lt (x μ)).trans_eq (mul_comm L N))
  have h0 : (x μ).val / L = 0 := Nat.eq_zero_of_dvd_of_lt hb hlt
  exact Nat.lt_of_not_le fun hle ↦ (Nat.div_pos hle hLpos).ne' h0

/-- **The cells of the root parameters of the block column `0`** (the root parameters `P''(Υ, Υ)`,
MBM1 §5, at `Υ = e_i^0`): on `(ℤ/L N)^ι`, `L N = M' n_b`, `L` odd, every site of the parameter cube
(half-side `L M'`) of a root parameter of `(e_i^0, e_i^0)` lies in an `M'`-cube whose integer lift
is within `3L` of the cube `0` in every direction. -/
theorem exists_abs_le_latticeProj_eq_cubeIndex_of_mem_rootParams_inl_zero {L N M' K nb : ℕ}
    [NeZero L] [NeZero N] [NeZero K] [NeZero nb] {κ : Type*} (hL : Odd L)
    (hnb : M' * nb = L * N) (hM' : 0 < M') (i : κ) {a : ι → ZMod K}
    (ha : a ∈ rootParams L M' K (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
      (Sum.inl (0, i)))
    {x : ι → ZMod (L * N)} (hx : InParamCube (L * M') a x) :
    ∃ y : ι → ℤ, (∀ μ, -(3 * L : ℤ) ≤ y μ ∧ y μ ≤ 3 * L) ∧
      AbelianGauge.OddCover.latticeProj nb y = cubeIndex M' nb x := by
  obtain ⟨z, hz, haz⟩ := mem_paramCubesMeeting.1 ha
  have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hz0 : ∀ μ, (z μ).val < L := by
    rcases Finset.mem_union.1 hz with hz | hz
    · have hz' : z ∈ sliceBasisSites L N
          (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) := by
        rcases Finset.mem_union.1 hz with hz | hz <;> exact hz
      exact val_lt_of_mem_sliceBasisSites_inl_zero i hz'
    · obtain ⟨p, hp, hzp⟩ := Finset.mem_biUnion.1 hz
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
      have e1 : p.1 = torusBlockCenter L N 0 := Finset.mem_singleton.1 hp1
      have e2 : p.2 = torusBlockCenter L N 0 := Finset.mem_singleton.1 hp2
      intro μ
      have hw : ∀ ν, |(p.2 ν - p.1 ν).valMinAbs| ≤ ((0 : ℕ) : ℤ) := fun ν ↦ by
        rw [e1, e2, sub_self, ZMod.valMinAbs_zero]
        simp
      have hd := circleDist_sub_le_of_mem_rectilinearPath hw hzp μ
      have hzμ : z μ = p.1 μ := by
        have hd' : (z μ - p.1 μ).valMinAbs.natAbs ≤ 0 := hd
        have h0 : (z μ - p.1 μ).valMinAbs = 0 := Int.natAbs_eq_zero.1 (Nat.le_zero.1 hd')
        exact sub_eq_zero.1 ((ZMod.valMinAbs_eq_zero _).1 h0)
      rw [hzμ, e1, val_torusBlockCenter]
      simp only [Pi.zero_apply, ZMod.val_zero, mul_zero, zero_add]
      exact Nat.div_lt_self hLpos one_lt_two
  have hxc := inParamCube_cubeIndex hnb hM' hL hx
  have hzc := inParamCube_cubeIndex hnb hM' hL haz
  refine ⟨fun μ ↦ (cubeIndex M' nb x μ - cubeIndex M' nb z μ).valMinAbs +
    (((z μ).val / M' : ℕ) : ℤ), fun μ ↦ ?_, ?_⟩
  · have hd : (cubeIndex M' nb x μ - cubeIndex M' nb z μ).valMinAbs.natAbs ≤ 2 * L :=
      circleDist_sub_le_two_mul_of_inParamCube hzc hxc μ
    have ha' : |(cubeIndex M' nb x μ - cubeIndex M' nb z μ).valMinAbs| ≤ 2 * L := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hd
    obtain ⟨h1, h2⟩ := abs_le.1 ha'
    have hq : (z μ).val / M' ≤ (z μ).val := Nat.div_le_self _ _
    have hzl := hz0 μ
    dsimp only
    generalize (z μ).val / M' = q at hq ⊢
    generalize (cubeIndex M' nb x μ - cubeIndex M' nb z μ).valMinAbs = v at h1 h2 ⊢
    constructor <;> omega
  · funext μ
    simp only [AbelianGauge.OddCover.latticeProj, Int.cast_add, ZMod.coe_valMinAbs,
      Int.cast_natCast]
    exact sub_add_cancel _ _

end BlockColumn

section Witness

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L] [NeZero N] {κ : Type*}
  [Fintype κ] [DecidableEq κ] {n M K₁ M' K₂ : ℕ} [NeZero n] [NeZero K₁] [NeZero K₂]

/-- **APPLICATION, not a witness**: the datum `Ỹ = [-3L, 3L]^ι` and `s'` are bound existentially
in the statement. `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing` is applied
on the one-copy cover `P = N` at `s = s₁ = 1`, where its equation has the same expression on both
sides. It shows that the hypotheses of that statement hold together with a non-zero entry at
`P = N`; nothing of the separation, of a cover with `P > N`, or of `…_of_rowSupport` (label
RV140-o; QED3.tex 31a47c5 l.13114–13121, l.13060–13067). It does NOT show (first): a cover with more
than one period copy (here `P = N`: the cover is the base torus, `σ₁` and `σ₂` are the identity,
and the separation of the period copies is not exercised); the print's row parameters (here
`s = s₁ = 1`, which do not vanish off `Ỹ`; the minimiser side is all cubes) — in particular it is
not a witness of `periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_rowSupport`, whose
vanishing of `s₁` off the fine copy of `Ỹ` excludes `s₁ = 1`, and a nonzero entry of the weakened
field at row parameters vanishing off `Ỹ` is not proved; which row carries the entry; that `κ` is
nonempty. It SHOWS, at every size with `17 (2L+1) M' ≤ L N`, `M K₁ = L N`, `2 ≤ n M`, `2 ≤ K₁`:
the cube box `Ỹ = [-3L, 3L]^ι` is nonempty and admissible; the print's recipe `s'` (the common value
`1` on the root cubes whose parameter cube lies in the cubes of `Ỹ`, `0` elsewhere) vanishes off
`Ỹ` and is `1` on every root parameter of the block column `e_i^0`, whose sites lie in cubes of
`Ỹ`; at the row `l` given by `exists_weakenedFluctuation_apply_ne_zero` (taken by `obtain`),
`periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing` applies at `P = N`,
`s = s₁ = 1`, `s' = s₁'`, with every one of its hypotheses discharged, and the covering row is
nonzero there. -/
theorem exists_singleCopy_of_vanishing_ne_zero_witness [Nonempty ι] (hn1 : n ≠ 1)
    (hN₁ : M * K₁ = L * N) (hn : Odd n) (hM : Odd M) (hK₁ : Odd K₁) (hN₂ : M' * K₂ = N)
    (hL : Odd L) (hM' : Odd M') (hK₂ : Odd K₂) {nb : ℕ} [NeZero nb] (hnb : M' * nb = L * N)
    (hsize : 17 * (2 * L + 1) * M' ≤ L * N) (h2 : 2 ≤ n * M) (hK : 2 ≤ K₁) (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L)) (i : κ) :
    ∃ (Yt : Finset (ι → ℤ)) (s' : (ι → ZMod K₂) → ℂ)
      (l : LatticeLink (ι → ZMod (n * (L * N))) ι), Yt.Nonempty ∧
      (∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
        (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M') ∧
      (∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
        cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb)) ∧
      (∀ a ∈ rootParams L M' K₂ (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N)
        (Sum.inl (0, i)), s' a = 1) ∧
      (∀ x ∈ sliceBasisSites L N (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N),
        cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb)) ∧
      ((Matrix.periodize (fun l : LatticeLink (ι → ZMod (n * (L * N))) ι ↦ l)
            (fun t : LatticeLink (ι → ZMod (L * N)) ι ↦
              (⟨torusReduce ι (mul_dvd_mul_left L (dvd_refl N)) t.site, t.dir⟩ :
                LatticeLink (ι → ZMod (L * N)) ι)) 1
            (weakenedLineMinimizer n M K₁
              (fun x ↦ (1 : (ι → ZMod K₁) → ℂ) (torusReduce ι (dvd_refl K₁) x))) *
          (sliceCoordinate ι L N * sliceBasis N b).map ((↑) : ℝ → ℂ) *
          Matrix.periodize (fun Υ : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N ↦ Υ)
            (sliceIndexReduce κ hL (dvd_refl N)) 1
            (weakenedSliceCovarianceRoot L M' K₂ k b
              (fun x ↦ s' (torusReduce ι (dvd_refl K₂) x)))) l
          (sliceIndexReduce κ hL (dvd_refl N) (Sum.inl (0, i))) =
        weakenedFluctuation n L M K₁ M' K₂ k b 1 s' l (Sum.inl (0, i))) ∧
      weakenedFluctuation n L M K₁ M' K₂ k b 1 s' l (Sum.inl (0, i)) ≠ 0 := by
  classical
  obtain ⟨Yt, hYt⟩ : ∃ Yt : Finset (ι → ℤ), Yt = Fintype.piFinset fun _ ↦
      Finset.Icc (-(3 * L : ℤ)) (3 * L) := ⟨_, rfl⟩
  have hmem : ∀ z : ι → ℤ, z ∈ Yt ↔ ∀ μ, -(3 * L : ℤ) ≤ z μ ∧ z μ ≤ 3 * L := fun z ↦ by
    rw [hYt, Fintype.mem_piFinset]
    exact forall_congr' fun μ ↦ Finset.mem_Icc
  obtain ⟨s', hs'⟩ : ∃ s' : (ι → ZMod K₂) → ℂ, s' = fun c ↦
      if ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
        cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) then 1 else 0 :=
    ⟨_, rfl⟩
  have hne : Yt.Nonempty := ⟨fun _ ↦ 0, (hmem _).2 fun _ ↦ ⟨by omega, by omega⟩⟩
  have hadm : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ,
      (M' : ℤ) * (y μ - y' μ + 1) ≤ L * N - 14 * (2 * L + 1) * M' := by
    intro y hy y' hy' μ
    have h1 := (hmem y).1 hy μ
    have h1' := (hmem y').1 hy' μ
    have hs : (17 * (2 * L + 1) * M' : ℤ) ≤ L * N := by exact_mod_cast hsize
    have hM0 : (0 : ℤ) ≤ M' := by positivity
    have h3 := mul_le_mul_of_nonneg_left (show y μ - y' μ + 1 ≤ 6 * L + 1 by omega) hM0
    linarith
  have hzero : ∀ c, s' c ≠ 0 → ∀ x : ι → ZMod (L * N), InParamCube (L * M') c x →
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) := by
    intro c hc
    simp only [hs'] at hc
    split_ifs at hc with hcond
    · exact hcond
    · exact absurd rfl hc
  have hroot : ∀ a ∈ rootParams L M' K₂
      (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) (Sum.inl (0, i)), s' a = 1 := by
    intro a ha
    simp only [hs']
    split_ifs with hcond
    · rfl
    · refine absurd (fun x hx ↦ ?_) hcond
      obtain ⟨y, hy, hyx⟩ :=
        exists_abs_le_latticeProj_eq_cubeIndex_of_mem_rootParams_inl_zero hL hnb hM'.pos i ha hx
      exact Finset.mem_image.2 ⟨y, (hmem y).2 hy, hyx⟩
  have hcol : ∀ x ∈ sliceBasisSites L N
      (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N),
      cubeIndex M' nb x ∈ Yt.image (AbelianGauge.OddCover.latticeProj nb) := by
    intro x hx
    refine Finset.mem_image.2 ⟨fun μ ↦ (((x μ).val / M' : ℕ) : ℤ), (hmem _).2 fun μ ↦ ?_, ?_⟩
    · have hv := val_lt_of_mem_sliceBasisSites_inl_zero i hx μ
      have hd : (x μ).val / M' ≤ (x μ).val := Nat.div_le_self _ _
      generalize (x μ).val / M' = q at hd ⊢
      constructor <;> omega
    · funext μ
      simp only [AbelianGauge.OddCover.latticeProj, cubeIndex, Int.cast_natCast]
  have hprod : ∏ a ∈ rootParams L M' K₂
      (Sum.inl (0, i) : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N) (Sum.inl (0, i)), s' a ≠ 0 := by
    rw [Finset.prod_eq_one hroot]
    exact one_ne_zero
  obtain ⟨l, hl⟩ := exists_weakenedFluctuation_apply_ne_zero (n := n) hL hN₁ h2 hK k b s' _ hprod
  refine ⟨Yt, s', l, hne, hadm, hzero, hroot, hcol, ?_, hl⟩
  have hred : ∀ c : ι → ZMod K₂, torusReduce ι (dvd_refl K₂) c = c := torusReduce_self _
  exact periodize_weakenedLineMinimizer_mul_apply_eq_singleCopy_of_vanishing (P := N) hn1 hN₁
    hN₁ hn hM hK₁ (dvd_refl K₁) hN₂ hN₂ hL hM' hK₂ (dvd_refl K₂) (nc := nb) (nb := nb) hnb hnb
    (dvd_refl N) k b 1 s' (s₁ := 1) (s₁' := s') (Y₀ := Finset.univ)
    (fun _ _ c' _ _ ↦ Finset.mem_univ c') (fun _ _ ↦ rfl) hne hadm hzero hzero
    (fun c _ ↦ by rw [hred])
    (fun _ _ _ _ _ _ c _ hact ↦ hzero c (by rw [hred] at hact; exact hact.elim id id))
    (fun l ↦ l)
    (fun l ↦ congrArg (fun x ↦ (⟨x, l.dir⟩ : LatticeLink (ι → ZMod (n * (L * N))) ι))
      (torusReduce_self _ l.site))
    (fun Υ ↦ Υ) (fun Υ ↦ sliceIndexReduce_self κ hL _ Υ) l
    (fun c _ _ ↦ Finset.mem_univ c) hcol

end Witness

end LatticeGauge.Abelian
