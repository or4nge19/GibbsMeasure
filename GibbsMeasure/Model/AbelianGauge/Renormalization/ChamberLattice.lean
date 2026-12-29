/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LatticeCovariance
public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedCharge
public import GibbsMeasure.Model.LatticeGauge.BlockSymmetry
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Model.LatticeGauge.Abelian.ContourSymmetry
public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverAgreement

/-!
# The lattice symmetries of the chamber generators

The lattice clause of [RN1, prop:rg-activity-contraction] at the carrier objects needs the
lattice symmetries `g̃ = (S, a)` of [RN1, §2.2] on the chamber generators, on the connections and
on the polymers, and the intertwining of each step of `𝓛 (R 𝓔)^{nat}` with them. A symmetry is
an affine signed permutation `g` of the photon torus (on the carrier's grid,
`AffineSignedPerm.blockSymm`), with spin matrices `M` on the two bars and signs `ε`.

* `chamberSiteAct` (`(c, h) ↦ (g c, r h)`), `holderPairAct`, `legAct`, `genAct`.
* `chamberLatticeSubst g ε M`: `e_{(ξ, ω)} ↦ ε(site ξ) ∑_γ (M ω)_{spin ξ, γ} e_{(g ξ[γ], ω)}`
  (`legSpinSubst_one_single`, `chamberLatticeSubst_single`); its support
  (`chamberLatticeSubst_apply_ne_zero`), the kind premise `chamberLatticeSubst_kind` and the
  ordinary rows `chamberLatticeSubst_row` of `IsLatticeCovariant.adjustFamily` /
  `.remainderFamily`.
* `connectionAct`, `connectionPairAct`: `(g B)(l) = ± B(g⁻¹ l)` through `linkMap` (orientation
  signs on the reversed links); `connectionScale_connectionPairAct` (`(g ζ)_L = g ζ_L`, the
  premise `hg` of `reblockFamily_equiv`).
* `chamberLegScaling_single`, `scaleLeg_legAct`, `chamberLegScaling_comp_chamberLatticeSubst`
  (`S_L a_g = a_g S_L`, the premise `ha` of `reblockFamily_equiv`).
* `image_torusCoarse_finsetCongr`: for odd `L` the reblocking classes move with the symmetry (the
  premise `hcls` of `reblockFamily_equiv`).
* `torusOffset_smul`, `pairTransport_connectionAct`: for a pair without a tie in its offset the
  pair transports are covariant, `U_{g B}(g c, g c') = U_B(c, c')` (`contourSumₗ_fieldAct`).
* Chain images under an automorphism `φ` of the cube graph with the sites moving by `ρ`
  (generic; the face chains move by `sum_shortestChains_image`, `chainPoint_comp` of
  CoverAgreement): `chainPoint_mem_sitesOver`, `smul_map_image_chainOf` (one chain),
  `map_meanImage_siteSpin` and `map_chainImg_siteSpin` (`a (Θ_{X, ζ} e_g) = Θ_{φ X, ζ'} (a e_g)`,
  the premise `himg` of `IsLatticeCovariant.adjustFamily`, for transports covariant on the chain
  pairs and extraction signs with `σ_X(x) σ_X(y) ε(y) = ε(x) σ_{φX}(ρ x) σ_{φX}(ρ y)`).

* At the chamber objects: `cubeWallGraph_adj_smul` (lattice symmetries are cube-graph
  automorphisms), `chamberSiteAct_cubeCentreSite`, `holderPairAct_ofSites`,
  `two_mul_natAbs_valMinAbs_lt_of_isChainPair` (chain pairs have no tie, `K ≥ 5`) and
  `chamberLatticeSubst_chamberChainImg` (the premise `himg` at `chamberChainImg` for the block
  symmetries of odd side).

* `signedPermIsometry`, `torusFreeTreeLength_image_smul`, `size_finsetCongr_toPerm`: the linear
  size `d_M` of the polymers is invariant under the lattice symmetries (a Euclidean isometry
  carries each unit cube into the moved unit cube).
* **`isLatticeCovariant_chamberContraction`**: the lattice clause of
  [RN1, prop:rg-activity-contraction] at the carrier objects, for every level-`(k+1)` block
  symmetry (odd `L`, odd `n M`, `L N_c ≥ 5`, any spin matrices, signs `ε'² = 1`), from the
  covariance of `𝓔` under its fine representative (`IsLatticeCovariant.remainderFamily`,
  `.adjustFamily` with `chamberLatticeSubst_chamberChainImg`, `reblockFamily_equiv`; the
  reduction `isLatticeCovariant_chamberContraction_of_size`). Its forced hypotheses: the polymer
  set `𝒳` is invariant (all polymers, or the connected ones), and the extraction signs are
  covariant up to `ε` (`σ = 1`, `ε' = 1` on a periodic torus); the instance at the antiperiodic
  `polymerLiftSign` with the antiperiodic signs `latticeSymmetrySign` is
  `isLatticeCovariant_chamberContraction_polymerLiftSign` (`ChamberLatticeSign`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 (eq:rg-activity-symmetries) and the proof of prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer

namespace AbelianGauge.Extraction

/-! ### The action on the chamber sites and legs -/

section Action

variable {N sc : ℕ} {s : Type*}

/-- **The lattice symmetry of a chamber site** ([RN1, §2.2]): `g̃ (c, h) = (g c, r h)`, `r` the
signed permutation of `g`. -/
def chamberSiteAct (g : AffineSignedPerm (Fin 3)) : ChamberSite N ≃ ChamberSite N :=
  Equiv.prodCongr (MulAction.toPerm g) (Equiv.mulLeft g.right)

@[simp]
theorem chamberSiteAct_apply (g : AffineSignedPerm (Fin 3)) (x : ChamberSite N) :
    chamberSiteAct g x = (g • x.1, g.right * x.2) :=
  rfl

/-- **The lattice symmetry of a Hölder pair**: both points move; the pair stays at sup distance at
most `s_c` (`AffineSignedPerm.torusSupDist_smul`). -/
def holderPairAct (g : AffineSignedPerm (Fin 3)) : HolderPair N sc ≃ HolderPair N sc :=
  Equiv.subtypeEquiv (Equiv.prodCongr (chamberSiteAct g) (chamberSiteAct g)) fun q ↦ by
    have h := (chamberSiteAct (N := N) g).injective.eq_iff (a := q.1) (b := q.2)
    simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, ne_eq, h]
    simp only [chamberSiteAct_apply, AffineSignedPerm.torusSupDist_smul]

@[simp]
theorem holderPairAct_apply_val (g : AffineSignedPerm (Fin 3)) (q : HolderPair N sc) :
    (holderPairAct g q).1 = (chamberSiteAct g q.1.1, chamberSiteAct g q.1.2) :=
  rfl

/-- **The lattice symmetry of a leg**: the site of an ordinary leg and the two points of a Hölder
leg move; the spin is kept (the spin matrices act in `chamberLatticeSubst`). -/
def legAct (g : AffineSignedPerm (Fin 3)) : ActivityLeg N sc s ≃ ActivityLeg N sc s :=
  Equiv.sumCongr (Equiv.prodCongr (chamberSiteAct g) (Equiv.refl s))
    (Equiv.prodCongr (holderPairAct g) (Equiv.refl s))

@[simp]
theorem legSpin_legAct (g : AffineSignedPerm (Fin 3)) (ξ : ActivityLeg N sc s) :
    legSpin (legAct g ξ) = legSpin ξ := by
  rcases ξ with ξ | ξ <;> rfl

@[simp]
theorem legAct_legRespin (g : AffineSignedPerm (Fin 3)) (ξ : ActivityLeg N sc s) (γ : s) :
    legAct g (legRespin ξ γ) = legRespin (legAct g ξ) γ := by
  rcases ξ with ξ | ξ <;> rfl

@[simp]
theorem isRight_legAct (g : AffineSignedPerm (Fin 3)) (ξ : ActivityLeg N sc s) :
    (legAct g ξ).isRight = ξ.isRight := by
  rcases ξ with ξ | ξ <;> rfl

@[simp]
theorem legSite_legAct (g : AffineSignedPerm (Fin 3)) (ξ : ActivityLeg N sc s) :
    legSite (legAct g ξ) = g • legSite ξ := by
  rcases ξ with ξ | ξ <;> rfl

@[simp]
theorem legSite_legRespin (ξ : ActivityLeg N sc s) (γ : s) :
    legSite (legRespin ξ γ) = legSite ξ := by
  rcases ξ with ξ | ξ <;> rfl

/-- **The lattice symmetry of the generators** `ActivityLeg ×ₗ Fin 2`: the leg moves, the bar is
kept. -/
def genAct (g : AffineSignedPerm (Fin 3)) :
    ActivityLeg N sc s ×ₗ Fin 2 ≃ ActivityLeg N sc s ×ₗ Fin 2 :=
  ofLex.trans ((Equiv.prodCongr (legAct g) (Equiv.refl _)).trans toLex)

@[simp]
theorem genAct_apply (g : AffineSignedPerm (Fin 3)) (j : ActivityLeg N sc s ×ₗ Fin 2) :
    genAct g j = toLex (legAct g (ofLex j).1, (ofLex j).2) :=
  rfl

end Action

/-! ### The lattice substitution of the generators -/

section Subst

variable {N sc : ℕ} {s : Type*} [Fintype s] [NeZero N] [LinearOrder (ActivityLeg N sc s)]

/-- **The lattice substitution of the chamber generators** ([RN1, §2.2]): for a lattice symmetry
`g`, spin matrices `M ω` on the two bars and signs `ε` of the photon sites (the antiperiodic signs
of the translation; `ε = 1` on a periodic torus),
`e_{(ξ, ω)} ↦ ε(site ξ) ∑_γ (M ω)_{spin ξ, γ} e_{(g ξ[γ], ω)}` (`chamberLatticeSubst_single`):
the spin part `legSpinSubst activityLegChart 1 M` followed by the relabelling of the legs.
RN1's `a_{g̃}` with `(M 0, M 1) = (S, (S⁻¹)ᵀ)` (up to transposition) is an instance; no relation
between `g` and `M` is used. -/
def chamberLatticeSubst (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    (M : Fin 2 → Matrix s s ℂ) :
    (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) →ₗ[ℂ] (ActivityLeg N sc s ×ₗ Fin 2 → ℂ) :=
  monomialSubst (genAct g) (fun j ↦ ε (legSite (ofLex j).1)) ∘ₗ legSpinSubst activityLegChart 1 M

omit [NeZero N] in
/-- **The spin–bar substitution of a generator**:
`legSpinSubst activityLegChart 1 M e_{(ξ, ω)} = ∑_γ (M ω)_{spin ξ, γ} e_{(ξ[γ], ω)}`. -/
theorem legSpinSubst_one_single (M : Fin 2 → Matrix s s ℂ) (ξ : ActivityLeg N sc s) (ω : Fin 2) :
    legSpinSubst activityLegChart 1 M (Pi.single (toLex (ξ, ω)) 1) =
      ∑ γ, M ω (legSpin ξ) γ • (Pi.single (toLex (legRespin ξ γ, ω)) 1 :
        ActivityLeg N sc s ×ₗ Fin 2 → ℂ) := by
  funext j
  simp only [legSpinSubst_activityLegChart_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  set ξ' := (ofLex j).1
  set ω' := (ofLex j).2
  have hj : j = toLex (ξ', ω') := rfl
  have h1 : (Equiv.symm (1 : Equiv.Perm (Fin 2))) ω' = ω' := rfl
  rw [h1, Fintype.sum_eq_single (legSpin ξ) fun β hβ ↦ ?_,
    Fintype.sum_eq_single (legSpin ξ') fun x hx ↦ ?_]
  · rw [hj]
    by_cases h : legRespin ξ' (legSpin ξ) = ξ ∧ ω' = ω
    · obtain ⟨h, rfl⟩ := h
      have h' : ξ' = legRespin ξ (legSpin ξ') := by rw [← h]; simp
      simp [h, ← h']
    · have h' : ¬ (ξ' = legRespin ξ (legSpin ξ') ∧ ω' = ω) := by
        rintro ⟨h', rfl⟩
        exact h ⟨by rw [h']; simp, rfl⟩
      rw [Pi.single_eq_of_ne (by simpa [toLex_inj] using h),
        Pi.single_eq_of_ne (by simpa [toLex_inj] using h')]
      simp
  · refine mul_eq_zero_of_right _ (Pi.single_eq_of_ne (fun h ↦ hx ?_) _)
    have := congrArg (fun p ↦ legSpin (ofLex p).1) h
    simp only [hj, ofLex_toLex, legSpin_legRespin] at this
    exact this.symm
  · refine mul_eq_zero_of_right _ (Pi.single_eq_of_ne (fun h ↦ hβ ?_) _)
    have := congrArg (fun p ↦ legSpin (ofLex p).1) h
    simpa using this

/-- **The lattice substitution of a generator**:
`e_{(ξ, ω)} ↦ ε(site ξ) ∑_γ (M ω)_{spin ξ, γ} e_{(g ξ[γ], ω)}`. -/
theorem chamberLatticeSubst_single (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    (M : Fin 2 → Matrix s s ℂ) (ξ : ActivityLeg N sc s) (ω : Fin 2) :
    chamberLatticeSubst g ε M (Pi.single (toLex (ξ, ω)) 1) =
      ∑ γ, (ε (legSite ξ) * M ω (legSpin ξ) γ) •
        (Pi.single (toLex (legRespin (legAct g ξ) γ, ω)) 1 :
          ActivityLeg N sc s ×ₗ Fin 2 → ℂ) := by
  rw [chamberLatticeSubst, LinearMap.comp_apply, legSpinSubst_one_single, map_sum]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [map_smul, ← Pi.basisFun_apply, monomialSubst_basisFun, Pi.basisFun_apply, smul_smul]
  simp [mul_comm]

/-- **The support of the lattice substitution**: `a(e_i)_j ≠ 0` only if `j` has the bar of `i` and
is the moved leg of `i` with some spin. -/
theorem chamberLatticeSubst_apply_ne_zero {g : AffineSignedPerm (Fin 3)}
    {ε : (Fin 3 → ZMod N) → ℂ} {M : Fin 2 → Matrix s s ℂ} {i j : ActivityLeg N sc s ×ₗ Fin 2}
    (h : chamberLatticeSubst g ε M (Pi.single i 1) j ≠ 0) :
    (ofLex j).2 = (ofLex i).2 ∧ ∃ γ, (ofLex j).1 = legRespin (legAct g (ofLex i).1) γ := by
  have hi : i = toLex ((ofLex i).1, (ofLex i).2) := rfl
  rw [hi, chamberLatticeSubst_single, Finset.sum_apply] at h
  obtain ⟨γ, -, hγ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Pi.smul_apply] at hγ
  have hj := right_ne_zero_of_smul hγ
  have hj' : j = toLex (legRespin (legAct g (ofLex i).1) γ, (ofLex i).2) := by
    by_contra hne
    exact hj (Pi.single_eq_of_ne hne _)
  rw [hj']
  exact ⟨rfl, γ, rfl⟩

/-- **The lattice substitution preserves the kind of the legs** (the premise `hf` of
`IsLatticeCovariant.adjustFamily`). -/
theorem chamberLatticeSubst_kind (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    (M : Fin 2 → Matrix s s ℂ) (i j : ActivityLeg N sc s ×ₗ Fin 2)
    (h : chamberLatticeSubst g ε M (Pi.single i 1) j ≠ 0) :
    ((ofLex j).1.isRight = false ↔ (ofLex i).1.isRight = false) := by
  obtain ⟨-, γ, hγ⟩ := chamberLatticeSubst_apply_ne_zero h
  rw [hγ, isRight_legRespin, isRight_legAct]

/-- **The ordinary rows of the lattice substitution** (the premises `hrow`, `hrowb` of
`IsLatticeCovariant.remainderFamily`): only ordinary generators of the same bar reach an ordinary
generator. -/
theorem chamberLatticeSubst_row (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod N) → ℂ)
    (M : Fin 2 → Matrix s s ℂ) (ω : Fin 2) (i : ActivityLeg N sc s ×ₗ Fin 2) (y : ChamberSite N)
    (γ : s) (h : chamberLatticeSubst g ε M (Pi.single i 1) (toLex (Sum.inl (y, γ), ω)) ≠ 0) :
    ∃ b : ChamberSite N × s, i = toLex (Sum.inl b, ω) := by
  obtain ⟨hω, γ', hγ'⟩ := chamberLatticeSubst_apply_ne_zero h
  have hi : i = toLex ((ofLex i).1, (ofLex i).2) := rfl
  simp only [ofLex_toLex] at hω hγ'
  rcases hξ : (ofLex i).1 with b | b
  · exact ⟨b, by rw [hi, hξ, ← hω]⟩
  · rw [hξ] at hγ'
    exact absurd hγ' (by simp [legAct, legRespin])

end Subst

/-! ### The action on the connections -/

section Connection

variable {N : ℕ}

/-- **The lattice symmetry of a complex bond field** ([RN1, §2.1–2.2]: an oriented bond field is
antisymmetric under reversal): the links move by `linkMap` (the edge `x → x + e_μ` goes to
`g x → g x ± e_{σ μ}`, `σ`, `±` from the signed permutation of `g`), and the field changes sign on
the links whose edge is reversed: `(g B)(l) = ± B(g⁻¹ l)`. -/
def connectionAct (g : AffineSignedPerm (Fin 3)) :
    (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) →ₗ[ℂ]
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) where
  toFun B l := ((g.right.left l.dir : ℤ) : ℂ) *
    B ((linkMap (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) (MulAction.toPerm g) g.right.right
      fun i ↦ g.right.left (g.right.right i)).symm l)
  map_add' B B' := funext fun l ↦ by simp [mul_add]
  map_smul' c B := funext fun l ↦ by simp [mul_left_comm]

/-- **The lattice symmetry of a connection pair** `(𝒜, 𝒞)`: both fields move by
`connectionAct`. -/
def connectionPairAct (g : AffineSignedPerm (Fin 3)) :
    (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) →ₗ[ℂ]
      (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :=
  LinearMap.prodMap (connectionAct g) (connectionAct g)

/-- The lattice symmetries commute with the identification of the tori of equal size. -/
theorem siteCast_smul {M M' : ℕ} (h : M = M') (g : AffineSignedPerm (Fin 3))
    (x : Fin 3 → ZMod M) : siteCast h (g • x) = g • siteCast h x := by
  subst h
  rw [siteCast_rfl, siteCast_rfl]

/-- The lattice symmetries commute with reading a field through the identification of the tori. -/
theorem connectionAct_linkCongr {M M' : ℕ} (h : M = M') (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod M) (Fin 3) → ℂ) (l : LatticeLink (Fin 3 → ZMod M') (Fin 3)) :
    connectionAct g B ((LatticeLink.congr (siteCast h) (Equiv.refl _)).symm l) =
      connectionAct g (fun l' ↦ B ((LatticeLink.congr (siteCast h) (Equiv.refl _)).symm l')) l := by
  subst h
  simp only [linkCongr_siteCast_symm_rfl]

/-- **The connection scaling commutes with the lattice symmetries** (the premise `hg` of
`reblockFamily_equiv`): `(g' ζ)_L = g ζ_L` when one affine signed permutation `g` acts on both
tori (the fine representative of a coarse symmetry, `AffineSignedPerm.blockSymm_mul_eq`). -/
theorem connectionScale_connectionPairAct (L n N' : ℕ) (g : AffineSignedPerm (Fin 3))
    (ζ : (LatticeLink (Fin 3 → ZMod (L * n * N')) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * N')) (Fin 3) → ℂ)) :
    connectionScale L n N' (connectionPairAct g ζ) =
      connectionPairAct g (connectionScale L n N' ζ) := by
  simp only [connectionScale, connectionPairAct, LinearMap.prodMap_apply, connectionAct_linkCongr]
  ext l <;> simp [connectionAct, mul_left_comm]

end Connection

/-! ### The block scaling and the lattice substitutions -/

section Scaling

variable {T T' sc sc' : ℕ} {s : Type*} [Fintype s] [NeZero T] [NeZero T']
  [LinearOrder (ActivityLeg T sc s)] [LinearOrder (ActivityLeg T' sc' s)]

omit [Fintype s] [NeZero T] [NeZero T'] [LinearOrder (ActivityLeg T sc s)]
  [LinearOrder (ActivityLeg T' sc' s)] in
/-- The block scaling of a leg commutes with the lattice symmetries. -/
theorem scaleLeg_legAct (hT : T = T') (hsc : sc ≤ sc') (g : AffineSignedPerm (Fin 3))
    (ξ : ActivityLeg T sc s) : scaleLeg hT hsc (legAct g ξ) = legAct g (scaleLeg hT hsc ξ) := by
  subst hT
  rcases ξ with ξ | ζ
  · simp [scaleLeg, legAct, siteCast_rfl]
  · simp only [scaleLeg, legAct, Sum.map_inr, Equiv.sumCongr_apply, Equiv.prodCongr_apply,
      Prod.map, Equiv.refl_apply, siteCast_rfl, Sum.inr.injEq]
    exact Prod.ext (Subtype.ext rfl) rfl

omit [Fintype s] [NeZero T] [NeZero T'] [LinearOrder (ActivityLeg T sc s)]
  [LinearOrder (ActivityLeg T' sc' s)] in
/-- **The block scaling of a generator**: `S_L e_g = c_g e_{g/L}` with `c_g = L^{-1}` on the
ordinary and `L^{-1-α}` on the Hölder generators. -/
theorem chamberLegScaling_single [Finite s] [NeZero T] [LinearOrder (ActivityLeg T sc s)]
    [NeZero T'] [LinearOrder (ActivityLeg T' sc' s)] (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ)
    (g : ActivityLeg T sc s ×ₗ Fin 2) :
    chamberLegScaling hT hsc L α (Pi.single g 1) =
      (((if (ofLex g).1.isRight then L ^ (-1 - α) else L ^ (-1 : ℝ)) : ℝ) : ℂ) •
        Pi.single (toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2)) 1 := by
  have := Fintype.ofFinite s
  have hinj := toLex_scaleLeg_injective (s := s) hT hsc
  rw [← Pi.basisFun_apply, chamberLegScaling, LinearMap.comp_apply, monomialSubst_basisFun,
    Equiv.refl_apply, map_smul, Pi.basisFun_apply]
  congr 1
  funext j
  rw [Function.ExtendByZero.linearMap_apply]
  by_cases h : ∃ i : ActivityLeg T sc s ×ₗ Fin 2,
      toLex (scaleLeg hT hsc (ofLex i).1, (ofLex i).2) = j
  · obtain ⟨i, rfl⟩ := h
    rw [hinj.extend_apply, Pi.single_apply, Pi.single_apply]
    exact if_congr hinj.eq_iff.symm rfl rfl
  · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Pi.single_eq_of_ne]
    rintro rfl
    exact h ⟨g, rfl⟩

/-- **The block scaling intertwines the lattice substitutions** ([RN1, proof of
prop:rg-activity-contraction]: `a_{g'} S_L = S_L a_g`, the premise `ha` of `reblockFamily_equiv`):
for one affine signed permutation `g` on both tori, the same spin matrices, and the signs read
through the identification of the tori. -/
theorem chamberLegScaling_comp_chamberLatticeSubst (hT : T = T') (hsc : sc ≤ sc') (L α : ℝ)
    (g : AffineSignedPerm (Fin 3)) (ε : (Fin 3 → ZMod T') → ℂ) (M : Fin 2 → Matrix s s ℂ) :
    chamberLegScaling hT hsc L α ∘ₗ chamberLatticeSubst g (ε ∘ siteCast hT) M =
      chamberLatticeSubst g ε M ∘ₗ chamberLegScaling hT hsc L α := by
  refine (Pi.basisFun ℂ _).ext fun i ↦ ?_
  have hi : i = toLex ((ofLex i).1, (ofLex i).2) := rfl
  rw [Pi.basisFun_apply, LinearMap.comp_apply, LinearMap.comp_apply, hi,
    chamberLatticeSubst_single, chamberLegScaling_single, map_sum, map_smul,
    chamberLatticeSubst_single]
  simp only [map_smul, chamberLegScaling_single, ofLex_toLex, isRight_legRespin, isRight_legAct,
    Finset.smul_sum, smul_smul, scaleLeg_legRespin, scaleLeg_legAct, legSpin_scaleLeg,
    legSite_scaleLeg, Function.comp_apply]
  refine sum_congr rfl fun γ _ ↦ ?_
  rw [mul_comm]
  convert rfl using 4
  exact if_congr Iff.rfl rfl rfl

end Scaling

/-! ### The classes of the reblocking -/

section Classes

variable {ι : Type*} [Fintype ι]

/-- **The reblocking classes move with the symmetry** (the premise `hcls` of
`reblockFamily_equiv`): for odd `L`, the `L`-blocks of the image of a polymer of cubes under
`blockSymm L r a` are the images of its `L`-blocks under `x ↦ r x + a`
(`AffineSignedPerm.torusCoarse_blockSymm_smul`). -/
theorem image_torusCoarse_finsetCongr {L N' : ℕ} [NeZero L] [NeZero N'] (hL : Odd L)
    (r : SignedPerm ι) (a : ι → ℤ) (X : Finset (ι → ZMod (L * N'))) :
    ((MulAction.toPerm (AffineSignedPerm.blockSymm L r a)).finsetCongr X).image
        (EuclideanSpace.torusCoarse L N') =
      (MulAction.toPerm (AffineSignedPerm.blockSymm 1 r a)).finsetCongr
        (X.image (EuclideanSpace.torusCoarse L N')) := by
  simp only [Equiv.finsetCongr_apply, Finset.map_eq_image, Finset.image_image]
  refine Finset.image_congr fun k _ ↦ ?_
  simp [AffineSignedPerm.torusCoarse_blockSymm_smul hL]

end Classes

/-! ### The pair transports -/

section Transport

variable {N : ℕ}

/-- The real part of a moved complex bond field is the moved real part. -/
theorem re_connectionAct (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    (fun l ↦ (connectionAct g B l).re) = fieldAct (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N))
      (MulAction.toPerm g) g.right.right (fun i ↦ g.right.left (g.right.right i))
      fun l ↦ (B l).re := by
  funext l
  simp [connectionAct, fieldAct]

/-- The imaginary part of a moved complex bond field is the moved imaginary part. -/
theorem im_connectionAct (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) :
    (fun l ↦ (connectionAct g B l).im) = fieldAct (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N))
      (MulAction.toPerm g) g.right.right (fun i ↦ g.right.left (g.right.right i))
      fun l ↦ (B l).im := by
  funext l
  simp [connectionAct, fieldAct]

/-- **The torus offset of a moved pair** is the moved offset when no coordinate of the offset is
a tie `N/2` (`ZMod.valMinAbs_neg_of_ne_half`). -/
theorem torusOffset_smul [NeZero N] (g : AffineSignedPerm (Fin 3)) {c c' : Fin 3 → ZMod N}
    (h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < N) :
    torusOffset (g • c) (g • c') = g.right • torusOffset c c' := by
  funext ν
  simp only [torusOffset, AffineSignedPerm.smul_apply, add_sub_add_left_eq_sub,
    SignedPerm.smul_apply, ← smul_sub]
  rcases Int.units_eq_one_or (g.right.left ν) with hs | hs
  · simp [hs]
  · have hne : 2 * (c' (g.right.right⁻¹ ν) - c (g.right.right⁻¹ ν)).val ≠ N := by
      intro heq
      have hle : (c' (g.right.right⁻¹ ν) - c (g.right.right⁻¹ ν)).val ≤ N / 2 := by omega
      have hv := ZMod.valMinAbs_def_pos (c' (g.right.right⁻¹ ν) - c (g.right.right⁻¹ ν))
      simp only [hle, ↓reduceIte] at hv
      have := h (g.right.right⁻¹ ν)
      rw [hv, Int.natAbs_natCast] at this
      omega
    rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, ZMod.valMinAbs_neg_of_ne_half hne]

/-- **The pair transports are lattice covariant** ([RN1, §2.1–2.2]: the symmetries carry the six
coordinate-order paths of a pair to those of the moved pair): for a pair without a tie in its
offset, `U_{g B}(g c, g c') = U_B(c, c')`. -/
theorem pairTransport_connectionAct [NeZero N] (q : ℝ) (g : AffineSignedPerm (Fin 3))
    (B : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) {c c' : Fin 3 → ZMod N}
    (h : ∀ μ, 2 * (c' μ - c μ).valMinAbs.natAbs < N) :
    pairTransport q (connectionAct g B) (g • c) (g • c') = pairTransport q B c c' := by
  have hφ : ∀ (x : Fin 3 → ZMod N) (i : Fin 3), MulAction.toPerm g (x + Pi.single i 1) =
      MulAction.toPerm g x + ((g.right.left (g.right.right i) : ℤˣ) : ℤ) •
        (Pi.single (g.right.right i) 1 : Fin 3 → ZMod N) := fun x i ↦
    AffineSignedPerm.smul_add_single g x i
  have hoff : torusOffset (g • c) (g • c') = fun ν ↦
      ((fun i ↦ g.right.left (g.right.right i)) (g.right.right.symm ν) : ℤ) *
        torusOffset c c' (g.right.right.symm ν) := by
    rw [torusOffset_smul g h]
    funext ν
    simp [SignedPerm.smul_apply, Units.smul_def]
  have key := fun A ↦ contourSumₗ_fieldAct hφ A c (torusOffset c c')
  simp only [MulAction.toPerm_apply] at key
  have hin : (contourSumₗ (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) (g • c)
      (torusOffset (g • c) (g • c'))).complexExtend (connectionAct g B) =
      (contourSumₗ (fun μ ↦ (Pi.single μ 1 : Fin 3 → ZMod N)) c
        (torusOffset c c')).complexExtend B := by
    rw [hoff]
    simp only [LinearMap.complexExtend, LinearMap.coe_mk, AddHom.coe_mk]
    rw [re_connectionAct, im_connectionAct, key, key]
  unfold pairTransport
  rw [hin]

end Transport

/-! ### Chain images under a symmetry of the cube graph -/

section ChainSymmetry

variable {C V G s : Type*} [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype G]
  [LinearOrder G] [DecidableEq G] {Gc : SimpleGraph C} [DecidableRel Gc.Adj]

omit [Fintype C] [DecidableEq C] [Fintype G] [LinearOrder G] in
/-- **A site–spin substitution of one chain image** ([RN1, §3.2]: the symmetries carry the chain
images to the image chains): if the substitution moves the Hölder and the final legs with the
signs `ε` and the spin matrix `M`, the centres, transports and weights move with the symmetry and
the signs satisfy `σ_v σ_p ε_p = ε_v σ'_{ρ v} σ'_{ρ p}` at the chain points, then
`σ_v a(Θ-image of the chain) = ∑_γ ε_v M_{β γ} σ'_{ρ v} (image of the moved chain, spin γ)`. -/
theorem smul_map_image_chainOf {ρ : V ≃ V} {φ : C ≃ C} {ctr : C → V → V}
    (hctr : ∀ c w, ctr (φ c) (ρ w) = ρ (ctr c w)) [Fintype s] (a : (G → ℂ) →ₗ[ℂ] (G → ℂ))
    (M : Matrix s s ℂ) (ε : V → ℂ) {leg : V → V → s → G} {gen : V → s → G}
    (hleg : ∀ p q β, a (Pi.single (leg p q β) 1) =
      ∑ γ, (ε p * M β γ) • Pi.single (leg (ρ p) (ρ q) γ) 1)
    (hgen : ∀ p β, a (Pi.single (gen p β) 1) = ∑ γ, (ε p * M β γ) • Pi.single (gen (ρ p) γ) 1)
    {sg sg' : V → ℂ} {tr tr' : V → V → ℂ} {dα : V → V → ℝ}
    (hdα : ∀ p q, dα (ρ p) (ρ q) = dα p q) {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) (β : s)
    (htr : ∀ i, chainPoint ctr f v v' i ≠ chainPoint ctr f v v' (i + 1) →
      tr' (ρ (chainPoint ctr f v v' i)) (ρ (chainPoint ctr f v v' (i + 1))) =
        tr (chainPoint ctr f v v' i) (chainPoint ctr f v v' (i + 1)))
    (hsg : ∀ i, sg v * sg (chainPoint ctr f v v' i) * ε (chainPoint ctr f v v' i) =
      ε v * sg' (ρ v) * sg' (ρ (chainPoint ctr f v v' i))) :
    sg v • a (chainOf sg tr dα (fun p q ↦ leg p q β) (gen v' β) ctr f v v').image =
      ∑ γ, (ε v * M β γ) • (sg' (ρ v) • (chainOf sg' tr' dα (fun p q ↦ leg p q γ)
        (gen (ρ v') γ) ctr (φ ∘ f) (ρ v) (ρ v')).image) := by
  set p := chainPoint ctr f v v' with hp
  have hp' : ∀ i, chainPoint ctr (φ ∘ f) (ρ v) (ρ v') i = ρ (p i) := fun i ↦
    (chainPoint_comp (κ := φ) (e := ρ) (ctr' := ctr) (f := f) (fun j w ↦ (hctr (f j) w).symm)
      v v' i).symm
  have hPT : ∀ (γ : s) (i : ℕ), (chainOf sg' tr' dα (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr
      (φ ∘ f) (ρ v) (ρ v')).partialTransport i =
        (chainOf sg tr dα (fun p q ↦ leg p q β) (gen v' β) ctr f v v').partialTransport i := by
    intro γ i
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp only [chainOf, hp', ρ.injective.eq_iff, ← hp]
    split_ifs with h
    · rfl
    · exact htr j h
  have hW : ∀ (γ : s) (i : ℕ), (chainOf sg' tr' dα (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr
      (φ ∘ f) (ρ v) (ρ v')).weight i =
        (chainOf sg tr dα (fun p q ↦ leg p q β) (gen v' β) ctr f v v').weight i := by
    intro γ i
    simp only [chainOf, hp', ρ.injective.eq_iff, ← hp, hdα]
  have hlast := hsg (n + 2)
  rw [hp, chainPoint_last] at hlast
  set c := chainOf sg tr dα (fun p q ↦ leg p q β) (gen v' β) ctr f v v' with hc
  simp only [TransportChain.image, hPT, hW]
  have hlen : c.length = n + 2 := rfl
  have hl : c.last = sg v' • Pi.single (gen v' β) 1 := rfl
  have hh : ∀ i, c.holder i = sg (p i) • Pi.single (leg (p i) (p (i + 1)) β) 1 := fun _ ↦ rfl
  have hl' : ∀ γ, (chainOf sg' tr' dα (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr (φ ∘ f) (ρ v)
      (ρ v')).last = sg' (ρ v') • Pi.single (gen (ρ v') γ) 1 := fun _ ↦ rfl
  have hh' : ∀ γ i, (chainOf sg' tr' dα (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr (φ ∘ f) (ρ v)
      (ρ v')).holder i = sg' (ρ (p i)) • Pi.single (leg (ρ (p i)) (ρ (p (i + 1))) γ) 1 := by
    intro γ i
    simp only [chainOf, hp']
  simp only [chainOf_length, hlen, hl, hh, hl', hh', map_sub, map_smul, map_sum, hleg, hgen]
  generalize c.partialTransport = P
  generalize c.weight = W
  simp only [smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := range (n + 2))]
  congr 1
  · refine sum_congr rfl fun γ _ ↦ ?_
    congr 1
    linear_combination (P (n + 2) * M β γ) * hlast
  · refine sum_congr rfl fun γ _ ↦ sum_congr rfl fun i _ ↦ ?_
    congr 1
    linear_combination (P i * W i * M β γ) * hsg i

omit [DecidableEq V] [Fintype G] [LinearOrder G] [DecidableEq G] in
/-- **The points of a chain of `X` lie over `X`** (the centres of its cubes, with the label of
`v`, and the endpoints). -/
theorem chainPoint_mem_sitesOver [Fintype V] {cube : V → C} {ctr : C → V → V}
    (hcc : ∀ c w, cube (ctr c w) = c) {X : Finset C} {v v' : V} {n : ℕ}
    {f : Fin (n + 1) → C} (hf : f ∈ faceChains Gc X (cube v) (cube v') n)
    (hv : v ∈ sitesOver cube X) (hv' : v' ∈ sitesOver cube X) (i : ℕ) :
    chainPoint ctr f v v' i ∈ sitesOver cube X := by
  obtain ⟨-, -, hX, -⟩ := mem_faceChains.1 hf
  unfold chainPoint
  split_ifs
  · exact hv
  · simp only [sitesOver, Finset.mem_filter, Finset.mem_univ, true_and, hcc]
    exact hX _
  · exact hv'

omit [Fintype C] [DecidableEq C] [DecidableEq V] [Fintype G] [LinearOrder G] [DecidableEq G] in
/-- Beyond its last point a chain stays at its endpoint. -/
theorem chainPoint_of_le {ctr : C → V → V} {n : ℕ} (f : Fin (n + 1) → C) (v v' : V) {i : ℕ}
    (hi : n + 2 ≤ i) : chainPoint ctr f v v' i = v' := by
  have h1 : i ≠ 0 := by omega
  have h2 : ¬ i - 1 < n + 1 := by omega
  unfold chainPoint
  simp only [h1, h2, ↓reduceIte, ↓reduceDIte]

omit [Fintype G] [LinearOrder G] in
/-- **A site–spin substitution of the mean chain image** ([RN1, §3.2]): under the hypotheses of
`smul_map_image_chainOf` on the chain pairs and the sites of `X`, with the sites, cubes and centres
moving together, `a (Θ ψ(v, β)) = ∑_γ ε_v M_{β γ} Θ' ψ(ρ v, γ)` for the mean images over `X` and
over `φ X`. -/
theorem map_meanImage_siteSpin [Fintype V] [Fintype s] {ρ : V ≃ V} {φ : C ≃ C} {cube : V → C}
    {ctr : C → V → V} (hadj : ∀ x y, Gc.Adj (φ x) (φ y) ↔ Gc.Adj x y)
    (hcube : ∀ v, cube (ρ v) = φ (cube v)) (hctr : ∀ c w, ctr (φ c) (ρ w) = ρ (ctr c w))
    (hcc : ∀ c w, cube (ctr c w) = c) (a : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (M : Matrix s s ℂ)
    (ε : V → ℂ) {leg : V → V → s → G} {gen : V → s → G}
    (hleg : ∀ p q β, a (Pi.single (leg p q β) 1) =
      ∑ γ, (ε p * M β γ) • Pi.single (leg (ρ p) (ρ q) γ) 1)
    (hgen : ∀ p β, a (Pi.single (gen p β) 1) = ∑ γ, (ε p * M β γ) • Pi.single (gen (ρ p) γ) 1)
    {sg sg' : V → ℂ} {tr tr' : V → V → ℂ} {dα : V → V → ℝ}
    (hdα : ∀ p q, dα (ρ p) (ρ q) = dα p q) {X : Finset C}
    (htr : ∀ p q, p ≠ q → IsChainPair Gc cube ctr X p q → tr' (ρ p) (ρ q) = tr p q)
    (hsg : ∀ x ∈ sitesOver cube X, ∀ y ∈ sitesOver cube X,
      sg x * sg y * ε y = ε x * sg' (ρ x) * sg' (ρ y))
    {v : V} (hv : v ∈ sitesOver cube X) (β : s) :
    a (meanImage Gc cube ctr X (sitesOver cube X) sg tr dα (fun p q ↦ leg p q β)
        (fun v' ↦ gen v' β) v) =
      ∑ γ, (ε v * M β γ) • meanImage Gc cube ctr (φ.finsetCongr X)
        (sitesOver cube (φ.finsetCongr X)) sg' tr' dα (fun p q ↦ leg p q γ)
        (fun v' ↦ gen v' γ) (ρ v) := by
  have hchain : ∀ v' ∈ sitesOver cube X, ∀ f ∈ shortestChains Gc X (cube v) (cube v'),
      sg v • a (chainOf sg tr dα (fun p q ↦ leg p q β) (gen v' β) ctr f v v').image =
        ∑ γ, (ε v * M β γ) • (sg' (ρ v) • (chainOf sg' tr' dα (fun p q ↦ leg p q γ)
          (gen (ρ v') γ) ctr (φ ∘ f) (ρ v) (ρ v')).image) := by
    intro v' hv' f hf
    refine smul_map_image_chainOf hctr a M ε hleg hgen hdα f v v' β (fun i hi ↦ ?_) fun i ↦
      hsg v hv _ (chainPoint_mem_sitesOver hcc hf hv hv' i)
    by_cases hin : i < chainLength Gc X (cube v) (cube v') + 2
    · exact htr _ _ hi (isChainPair_chainPoint hf hin)
    · rw [chainPoint_of_le f v v' (by omega), chainPoint_of_le f v v' (by omega)] at hi
      exact absurd rfl hi
  have hR : ∀ γ, meanImage Gc cube ctr (φ.finsetCongr X) (sitesOver cube (φ.finsetCongr X)) sg'
      tr' dα (fun p q ↦ leg p q γ) (fun v' ↦ gen v' γ) (ρ v) =
        sg' (ρ v) • (((sitesOver cube X).card : ℂ)⁻¹ • ∑ v' ∈ sitesOver cube X,
          (((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹ •
            ∑ f ∈ shortestChains Gc X (cube v) (cube v'), (chainOf sg' tr' dα
              (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr (φ ∘ f) (ρ v) (ρ v')).image)) := by
    intro γ
    unfold meanImage
    rw [sitesOver_finsetCongr hcube, card_map, sum_map]
    refine congrArg _ (congrArg _ (sum_congr rfl fun v' hv' ↦ ?_))
    have he : ρ.toEmbedding v' = ρ v' := rfl
    have hX : φ.finsetCongr X = X.image φ := Finset.map_eq_image _ _
    have hcv : cube v ∈ X := cube_mem_of_mem_sitesOver hv
    have hcv' : cube v' ∈ X := cube_mem_of_mem_sitesOver hv'
    have hadj' : ∀ x ∈ X, ∀ y ∈ X, Gc.Adj (φ x) (φ y) ↔ Gc.Adj x y := fun x _ y _ ↦ hadj x y
    rw [he, hcube v', hcube v, hX, card_shortestChains_image φ.injective.injOn hadj' hcv hcv']
    exact congrArg _ (sum_shortestChains_image φ.injective.injOn hadj' hcv hcv' fun _ f ↦
      (chainOf sg' tr' dα (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr f (ρ v) (ρ v')).image)
  simp only [hR]
  unfold meanImage
  simp only [map_smul, map_sum]
  rw [smul_comm]
  simp only [Finset.smul_sum]
  have hterm : ∀ v' ∈ sitesOver cube X, ∀ f ∈ shortestChains Gc X (cube v) (cube v'),
      ((sitesOver cube X).card : ℂ)⁻¹ • sg v •
        ((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹ •
          a (chainOf sg tr dα (fun p q ↦ leg p q β) (gen v' β) ctr f v v').image =
      ∑ γ, ((ε v * M β γ) * sg' (ρ v) * ((sitesOver cube X).card : ℂ)⁻¹ *
        ((shortestChains Gc X (cube v) (cube v')).card : ℂ)⁻¹) •
          (chainOf sg' tr' dα (fun p q ↦ leg p q γ) (gen (ρ v') γ) ctr (φ ∘ f) (ρ v)
            (ρ v')).image := by
    intro v' hv' f hf
    rw [smul_comm (sg v), hchain v' hv' f hf]
    simp only [Finset.smul_sum, smul_smul]
    refine sum_congr rfl fun γ _ ↦ ?_
    congr 1
    ring
  rw [sum_congr rfl fun v' hv' ↦ sum_congr rfl fun f hf ↦ hterm v' hv' f hf]
  simp only [smul_smul]
  conv_lhs =>
    enter [2, v']
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun γ _ ↦ sum_congr rfl fun v' _ ↦ sum_congr rfl fun f _ ↦ ?_
  congr 1
  ring

omit [Fintype G] [LinearOrder G] in
/-- **The lattice covariance of the chain images** ([RN1, §3.2]: the symmetries carry shortest
chains, and so the generator images of `Θ`, to those of the image polymer; the premise `himg` of
`IsLatticeCovariant.adjustFamily`): for a site–spin substitution `a` moving the ordinary and the
Hölder legs alike (`M 0` on the unbarred, `M 1` on the barred legs) and keeping the remaining
generators away from the ordinary legs over the image polymer, transports covariant on the chain
pairs, Hölder weights invariant and extraction signs covariant,
`a (Θ_{X, ζ} e_g) = Θ_{φ X, ζ'} (a e_g)`. -/
theorem map_chainImg_siteSpin {D : Type*} [Finite G] [Fintype V] [Fintype s] {ρ : V ≃ V}
    {φ : C ≃ C}
    {cube : V → C} {ctr : C → V → V} (hadj : ∀ x y, Gc.Adj (φ x) (φ y) ↔ Gc.Adj x y)
    (hcube : ∀ v, cube (ρ v) = φ (cube v)) (hctr : ∀ c w, ctr (φ c) (ρ w) = ρ (ctr c w))
    (hcc : ∀ c w, cube (ctr c w) = c) (a : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (M : Fin 2 → Matrix s s ℂ)
    (ε : V → ℂ) {ψ ψb : V × s → G} {χ χb : V × V × s → G} (hψ : Function.Injective ψ)
    (hψb : Function.Injective ψb) (hdisj : ∀ a b, ψb a ≠ ψ b)
    (haψ : ∀ v β, a (Pi.single (ψ (v, β)) 1) =
      ∑ γ, (ε v * M 0 β γ) • Pi.single (ψ (ρ v, γ)) 1)
    (haψb : ∀ v β, a (Pi.single (ψb (v, β)) 1) =
      ∑ γ, (ε v * M 1 β γ) • Pi.single (ψb (ρ v, γ)) 1)
    (haχ : ∀ p q β, a (Pi.single (χ (p, q, β)) 1) =
      ∑ γ, (ε p * M 0 β γ) • Pi.single (χ (ρ p, ρ q, γ)) 1)
    (haχb : ∀ p q β, a (Pi.single (χb (p, q, β)) 1) =
      ∑ γ, (ε p * M 1 β γ) • Pi.single (χb (ρ p, ρ q, γ)) 1)
    {X : Finset C}
    (hother : ∀ g j, a (Pi.single g 1) j ≠ 0 → ∀ b : V × s, b.1 ∈ sitesOver cube (φ.finsetCongr X) →
      ψ b = j ∨ ψb b = j → ∃ b' : V × s, b'.1 ∈ sitesOver cube X ∧ (ψ b' = g ∨ ψb b' = g))
    {u : D → V → V → ℂ} {σ : Finset C → V → ℂ} {dα : V → V → ℝ}
    (hdα : ∀ p q, dα (ρ p) (ρ q) = dα p q) {ζ ζ' : D}
    (hu : ∀ p q, p ≠ q → IsChainPair Gc cube ctr X p q → u ζ' (ρ p) (ρ q) = u ζ p q)
    (hσ : ∀ x ∈ sitesOver cube X, ∀ y ∈ sitesOver cube X,
      σ X x * σ X y * ε y = ε x * σ (φ.finsetCongr X) (ρ x) * σ (φ.finsetCongr X) (ρ y))
    (g : G) :
    a (chainImg Gc cube ctr ψ ψb χ χb u dα σ X ζ g) =
      (Pi.basisFun ℂ G).constr ℂ (chainImg Gc cube ctr ψ ψb χ χb u dα σ (φ.finsetCongr X) ζ')
        (a (Pi.single g 1)) := by
  have := Fintype.ofFinite G
  have hmem : ∀ v ∈ sitesOver cube X, ρ v ∈ sitesOver cube (φ.finsetCongr X) := fun v hv ↦ by
    rw [sitesOver_finsetCongr hcube]
    exact mem_map_of_mem _ hv
  have hconstr : ∀ (w : G → ℂ), (Pi.basisFun ℂ G).constr ℂ
      (chainImg Gc cube ctr ψ ψb χ χb u dα σ (φ.finsetCongr X) ζ') w =
        ∑ j, w j • chainImg Gc cube ctr ψ ψb χ χb u dα σ (φ.finsetCongr X) ζ' j := by
    intro w
    rw [Module.Basis.constr_apply_fintype, Pi.basisFun_equivFun]
    rfl
  rcases chainImg_cases (cube := cube) (ψ := ψ) (ψb := ψb) X g with
    ⟨v, hv, β, rfl⟩ | ⟨v, hv, β, rfl⟩ | hg
  · rw [chainImg_ψ hψ ζ hv β, map_meanImage_siteSpin hadj hcube hctr hcc a (M 0) ε
      (leg := fun p q β ↦ χ (p, q, β)) (gen := fun v β ↦ ψ (v, β)) haχ haψ hdα hu hσ hv β,
      haψ, map_sum]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, ← Pi.basisFun_apply, Module.Basis.constr_basis, chainImg_ψ hψ ζ' (hmem v hv) γ]
  · rw [chainImg_ψb hψb hdisj ζ hv β, map_meanImage_siteSpin hadj hcube hctr hcc a (M 1) ε
      (leg := fun p q β ↦ χb (p, q, β)) (gen := fun v β ↦ ψb (v, β)) haχb haψb hdα
      (tr' := fun p q ↦ (u ζ' p q)⁻¹) (fun p q hpq hc ↦ by rw [hu p q hpq hc]) hσ hv β,
      haψb, map_sum]
    refine sum_congr rfl fun γ _ ↦ ?_
    rw [map_smul, ← Pi.basisFun_apply, Module.Basis.constr_basis,
      chainImg_ψb hψb hdisj ζ' (hmem v hv) γ]
  · rw [chainImg_of_forall ζ hg, hconstr]
    conv_lhs => rw [← Finset.univ_sum_single (a (Pi.single g 1))]
    refine sum_congr rfl fun j _ ↦ ?_
    by_cases hj : a (Pi.single g 1) j = 0
    · simp [hj]
    · rw [chainImg_of_forall ζ' fun b hb ↦ ?_]
      · ext k
        simp [Pi.single_apply]
      · refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨b', hb', h'⟩ := hother g j hj b hb (Or.inl h)
          rcases h' with h' | h'
          · exact (hg b' hb').1 h'
          · exact (hg b' hb').2 h'
        · obtain ⟨b', hb', h'⟩ := hother g j hj b hb (Or.inr h)
          rcases h' with h' | h'
          · exact (hg b' hb').1 h'
          · exact (hg b' hb').2 h'

end ChainSymmetry

/-! ### The chamber chain images -/

section ChamberChain

/-- **The lattice symmetries are automorphisms of the cube graph**: affine signed permutations
preserve face adjacency of the cubes. -/
theorem cubeWallGraph_adj_smul {ι R : Type*} [DecidableEq ι] [Ring R]
    (g : AffineSignedPerm ι) (x y : ι → R) :
    (SimpleGraph.cubeWallGraph ι R).Adj (g • x) (g • y) ↔
      (SimpleGraph.cubeWallGraph ι R).Adj x y := by
  have key : ∀ (g : AffineSignedPerm ι) (x y : ι → R),
      (SimpleGraph.cubeWallGraph ι R).Adj x y →
        (SimpleGraph.cubeWallGraph ι R).Adj (g • x) (g • y) := by
    intro g x y h
    obtain ⟨hne, i, hi⟩ := SimpleGraph.cubeWallGraph_adj_iff.1 h
    refine SimpleGraph.cubeWallGraph_adj_iff.2 ⟨fun h' ↦ hne (MulAction.injective g h'),
      g.right.right i, ?_⟩
    rcases Int.units_eq_one_or (g.right.left (g.right.right i)) with hu | hu
    · rcases hi with rfl | rfl
      · left
        rw [AffineSignedPerm.smul_add_single, hu]
        simp
      · right
        rw [AffineSignedPerm.smul_add_single, hu]
        simp
    · rcases hi with rfl | rfl
      · right
        rw [AffineSignedPerm.smul_add_single, hu]
        simp
      · left
        rw [AffineSignedPerm.smul_add_single, hu]
        simp
  refine ⟨fun h ↦ ?_, key g x y⟩
  simpa [inv_smul_smul] using key g⁻¹ (g • x) (g • y) h

variable {T sc K : ℕ} {s : Type*} [Fintype s] [NeZero T] [NeZero K]
  [LinearOrder (ActivityLeg T sc s)]

omit [Fintype s] [NeZero T] [LinearOrder (ActivityLeg T sc s)] in
/-- **The block symmetries move the cube centres of the chamber sites.** -/
theorem chamberSiteAct_cubeCentreSite (hT : sc * K = T) (r : SignedPerm (Fin 3))
    (b : Fin 3 → ℤ) (c : Fin 3 → ZMod K) (w : ChamberSite T) :
    cubeCentreSite hT (AffineSignedPerm.blockSymm 1 r b • c)
        (chamberSiteAct (AffineSignedPerm.blockSymm sc r b) w) =
      chamberSiteAct (AffineSignedPerm.blockSymm sc r b) (cubeCentreSite hT c w) := by
  simp only [cubeCentreSite, chamberSiteAct_apply, AffineSignedPerm.blockSymm_right]
  rw [← siteCast_smul, AffineSignedPerm.blockSymm_smul_torusBlockCenter]

omit [Fintype s] [NeZero T] [NeZero K] [LinearOrder (ActivityLeg T sc s)] in
/-- **The lattice symmetries move the pair generators**: `g (x, x')` is the pair of the moved
sites (both cases of `HolderPair.ofSites`). -/
theorem holderPairAct_ofSites (g : AffineSignedPerm (Fin 3)) (x x' : ChamberSite T) :
    holderPairAct g (HolderPair.ofSites (sc := sc) x x') =
      HolderPair.ofSites (chamberSiteAct g x) (chamberSiteAct g x') := by
  have hc : (chamberSiteAct g x ≠ chamberSiteAct g x' ∧
      ZMod.torusSupDist (chamberSiteAct g x).1 (chamberSiteAct g x').1 ≤ sc) ↔
        (x ≠ x' ∧ ZMod.torusSupDist x.1 x'.1 ≤ sc) := by
    simp only [ne_eq, (chamberSiteAct (N := T) g).injective.eq_iff]
    simp only [chamberSiteAct_apply, AffineSignedPerm.torusSupDist_smul]
  have hneg : ∀ y y' : ChamberSite T, ¬ (y ≠ y' ∧ ZMod.torusSupDist y.1 y'.1 ≤ sc) →
      (HolderPair.ofSites (sc := sc) y y').1 = (y, (y.1, y.2 * SemidirectProduct.inl fun _ ↦ -1)) :=
    fun y y' h ↦ by simp only [HolderPair.ofSites, h, ↓reduceIte]
  apply Subtype.ext
  rw [holderPairAct_apply_val]
  by_cases h : x ≠ x' ∧ ZMod.torusSupDist x.1 x'.1 ≤ sc
  · rw [HolderPair.ofSites_of_ne h.1 h.2, HolderPair.ofSites_of_ne (hc.2 h).1 (hc.2 h).2]
  · rw [hneg x x' h, hneg _ _ (mt hc.1 h)]
    simp [mul_assoc]

omit [Fintype s] [NeZero T] [LinearOrder (ActivityLeg T sc s)] in
/-- **Chain pairs have no tie in their offset**: a chain pair lies in one cube or two
face-adjacent cubes of side `s_c`, so each coordinate of its offset is at most `2 s_c - 1`, and
`2 (2 s_c - 1) < s_c K` for `K ≥ 5`. -/
theorem two_mul_natAbs_valMinAbs_lt_of_isChainPair [NeZero sc] (hK : 5 ≤ K)
    (hT : sc * K = T) {X : Finset (Fin 3 → ZMod K)} {a b : ChamberSite T}
    (h : IsChainPair (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K))
      (fun v : ChamberSite T ↦ cubeIndex sc K v.1) (cubeCentreSite hT) X a b) (μ : Fin 3) :
    2 * (b.1 μ - a.1 μ).valMinAbs.natAbs < T := by
  obtain ⟨-, -, hab⟩ := IsChainPair.cube_mem_and (fun c w ↦ cubeIndex_cubeCentreSite hT c w) h
  have h1 := natAbs_valMinAbs_sub_le_one hab μ
  have h2 := natAbs_valMinAbs_sub_le_cubeIndex hT b.1 a.1 μ
  have hsc : 1 ≤ sc := Nat.one_le_iff_ne_zero.2 (NeZero.ne sc)
  have h3 : ((b.1 μ - a.1 μ).valMinAbs.natAbs : ℝ) ≤ 2 * sc - 1 := by
    have : ((cubeIndex sc K b.1 μ - cubeIndex sc K a.1 μ).valMinAbs.natAbs : ℝ) ≤ 1 := by
      exact_mod_cast h1
    nlinarith
  have h4 : (b.1 μ - a.1 μ).valMinAbs.natAbs ≤ 2 * sc - 1 := by
    have : ((b.1 μ - a.1 μ).valMinAbs.natAbs : ℝ) ≤ ((2 * sc - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      exact h3
    exact_mod_cast this
  have h5 : 5 * sc ≤ sc * K := by rw [mul_comm sc]; exact Nat.mul_le_mul_right sc hK
  calc 2 * (b.1 μ - a.1 μ).valMinAbs.natAbs ≤ 2 * (2 * sc - 1) := by omega
    _ < 5 * sc := by omega
    _ ≤ sc * K := h5
    _ = T := hT

/-- **The lattice covariance of the chamber chain images** ([RN1, §3.2] at the carrier objects;
the premise `himg` of `IsLatticeCovariant.adjustFamily`): for the block symmetry
`g = blockSymm s_c r b` of odd side `s_c` (`K ≥ 5` cubes per direction), the lattice substitution
`a = chamberLatticeSubst g ε M` and extraction signs with
`σ_X(x) σ_X(y) ε(y) = ε(x) σ_{φX}(g x) σ_{φX}(g y)` over `X`,
`a (Θ_{X, ζ} e_i) = Θ_{φ X, g ζ} (a e_i)`, `φ` the cube map `k ↦ r k + b`. -/
theorem chamberLatticeSubst_chamberChainImg [NeZero sc] (hs : Odd sc) (hK : 5 ≤ K)
    (hT : sc * K = T) (n : ℕ) (q α : ℝ) (r : SignedPerm (Fin 3)) (b : Fin 3 → ℤ)
    (ε : (Fin 3 → ZMod T) → ℂ) (M : Fin 2 → Matrix s s ℂ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) (X : Finset (Fin 3 → ZMod K))
    (hσ : ∀ x ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X,
      ∀ y ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X,
        σ X x * σ X y * ε y.1 = ε x.1 *
          σ ((MulAction.toPerm (AffineSignedPerm.blockSymm 1 r b)).finsetCongr X)
            (chamberSiteAct (AffineSignedPerm.blockSymm sc r b) x) *
          σ ((MulAction.toPerm (AffineSignedPerm.blockSymm 1 r b)).finsetCongr X)
            (chamberSiteAct (AffineSignedPerm.blockSymm sc r b) y))
    (ζ : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (i : ActivityLeg T sc s ×ₗ Fin 2) :
    chamberLatticeSubst (AffineSignedPerm.blockSymm sc r b) ε M
        (chamberChainImg hT n q α σ X ζ i) =
      (Pi.basisFun ℂ _).constr ℂ (chamberChainImg hT n q α σ
        ((MulAction.toPerm (AffineSignedPerm.blockSymm 1 r b)).finsetCongr X)
        (connectionPairAct (AffineSignedPerm.blockSymm sc r b) ζ))
        (chamberLatticeSubst (AffineSignedPerm.blockSymm sc r b) ε M (Pi.single i 1)) := by
  set g := AffineSignedPerm.blockSymm sc r b
  set φ := MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (β := Fin 3 → ZMod K)
    (AffineSignedPerm.blockSymm 1 r b)
  have hcube : ∀ v : ChamberSite T, cubeIndex sc K (chamberSiteAct g v).1 =
      φ (cubeIndex sc K v.1) := fun v ↦ AffineSignedPerm.cubeIndex_blockSymm_smul hs hT r b v.1
  have hctr : ∀ c w, cubeCentreSite hT (φ c) (chamberSiteAct g w) =
      chamberSiteAct g (cubeCentreSite hT c w) := fun c w ↦ chamberSiteAct_cubeCentreSite hT r b c w
  have hadj : ∀ x y, (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj (φ x) (φ y) ↔
      (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).Adj x y := fun x y ↦
    cubeWallGraph_adj_smul _ x y
  have haψ : ∀ (ω : Fin 2) (v : ChamberSite T) (β : s),
      chamberLatticeSubst g ε M (Pi.single (toLex (Sum.inl (v, β), ω)) 1) =
        ∑ γ, (ε v.1 * M ω β γ) •
          (Pi.single (toLex (Sum.inl (chamberSiteAct g v, γ), ω)) 1 :
            ActivityLeg T sc s ×ₗ Fin 2 → ℂ) :=
    fun ω v β ↦ chamberLatticeSubst_single g ε M (Sum.inl (v, β)) ω
  have haχ : ∀ (ω : Fin 2) (p q : ChamberSite T) (β : s),
      chamberLatticeSubst g ε M (Pi.single (pairGen (sc := sc) ω (p, q, β)) 1) =
        ∑ γ, (ε p.1 * M ω β γ) •
          (Pi.single (pairGen ω (chamberSiteAct g p, chamberSiteAct g q, γ)) 1 :
            ActivityLeg T sc s ×ₗ Fin 2 → ℂ) := by
    intro ω p q β
    rw [pairGen, chamberLatticeSubst_single]
    refine sum_congr rfl fun γ _ ↦ ?_
    have hl : legSite (Sum.inr (HolderPair.ofSites (sc := sc) p q, β) : ActivityLeg T sc s) =
        p.1 := by
      simp [legSite, HolderPair.ofSites_fst]
    rw [hl]
    simp [legAct, legRespin, legSpin, pairGen, holderPairAct_ofSites]
  have hother : ∀ (g' j : ActivityLeg T sc s ×ₗ Fin 2),
      chamberLatticeSubst g ε M (Pi.single g' 1) j ≠ 0 → ∀ bb : ChamberSite T × s,
        bb.1 ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) (φ.finsetCongr X) →
        (toLex (Sum.inl bb, 0) = j ∨ toLex (Sum.inl bb, 1) = j) →
        ∃ b' : ChamberSite T × s, b'.1 ∈ sitesOver (fun v : ChamberSite T ↦ cubeIndex sc K v.1) X ∧
          (toLex (Sum.inl b', 0) = g' ∨ toLex (Sum.inl b', 1) = g') := by
    intro g' j hj bb hbb hj'
    obtain ⟨hω, γ, hγ⟩ := chamberLatticeSubst_apply_ne_zero hj
    have hjl : (ofLex j).1 = Sum.inl bb := by
      rcases hj' with h | h <;> rw [← h] <;> rfl
    rw [hjl] at hγ
    have hg'eq : g' = toLex ((ofLex g').1, (ofLex g').2) := rfl
    rcases hξ : (ofLex g').1 with ⟨v', β'⟩ | ζ'
    · rw [hξ] at hγ
      have hb1 : bb.1 = chamberSiteAct g v' := by
        simp only [legAct, Equiv.sumCongr_apply, Sum.map_inl, Equiv.prodCongr_apply,
          Prod.map, Equiv.refl_apply, legRespin, Sum.inl.injEq] at hγ
        rw [hγ]
      refine ⟨(v', β'), ?_, ?_⟩
      · have hm := cube_mem_of_mem_sitesOver hbb
        rw [hb1, hcube, Equiv.finsetCongr_apply, Finset.mem_map_equiv,
          Equiv.symm_apply_apply] at hm
        exact mem_filter.2 ⟨mem_univ _, hm⟩
      · rw [hg'eq, hξ, ← hω]
        rcases hj' with h | h
        · left
          rw [← h]
          rfl
        · right
          rw [← h]
          rfl
    · rw [hξ] at hγ
      simp [legAct, legRespin] at hγ
  have hdα : ∀ p q : ChamberSite T,
      (max (ZMod.torusSupDist (chamberSiteAct g p).1 (chamberSiteAct g q).1 : ℝ) 1 / n) ^ α =
        (max (ZMod.torusSupDist p.1 q.1 : ℝ) 1 / n) ^ α := fun p q ↦ by
    simp [AffineSignedPerm.torusSupDist_smul]
  have hu : ∀ p p' : ChamberSite T, p ≠ p' →
      IsChainPair (SimpleGraph.cubeWallGraph (Fin 3) (ZMod K))
        (fun v : ChamberSite T ↦ cubeIndex sc K v.1) (cubeCentreSite hT) X p p' →
      pairTransport q ((connectionPairAct g ζ).1 + (connectionPairAct g ζ).2)
          (chamberSiteAct g p).1 (chamberSiteAct g p').1 =
        pairTransport q (ζ.1 + ζ.2) p.1 p'.1 := by
    intro p q' _ hc
    simp only [connectionPairAct, LinearMap.prodMap_apply, ← map_add, chamberSiteAct_apply]
    exact pairTransport_connectionAct q g _ (two_mul_natAbs_valMinAbs_lt_of_isChainPair hK hT hc)
  unfold chamberChainImg
  exact map_chainImg_siteSpin hadj hcube hctr (cubeIndex_cubeCentreSite hT) _ M
    (fun v ↦ ε v.1) (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero (haψ 0)
    (haψ 1) (haχ 0) (haχ 1) hother hdα hu hσ i

end ChamberChain

/-! ### The linear size of the polymers under the lattice symmetries -/

section Size

variable {ι : Type*} [Fintype ι]

/-- **The Euclidean isometry of a lattice symmetry**: `y ↦ r y + t + d`, `d_i = 1` where `r`
reverses the coordinate `i`, which carries the unit cube at `n` into the unit cube at `g n`
(`image_unitCube_subset_signedPermIsometry`). -/
def signedPermIsometry (g : AffineSignedPerm ι) :
    EuclideanSpace ℝ ι ≃ᵃⁱ[ℝ] EuclideanSpace ℝ ι :=
  ((LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ g.right.right).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i ↦
      if g.right.left i = 1 then LinearIsometryEquiv.refl ℝ ℝ
      else LinearIsometryEquiv.neg ℝ)).toAffineIsometryEquiv.trans
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ ι)
      (WithLp.toLp 2 fun i ↦ ((AffineSignedPerm.translationPart g i : ℤ) : ℝ) +
        if g.right.left i = 1 then 0 else 1))

theorem signedPermIsometry_apply (g : AffineSignedPerm ι) (y : EuclideanSpace ℝ ι) (i : ι) :
    signedPermIsometry g y i = (AffineSignedPerm.translationPart g i : ℝ) +
      (if g.right.left i = 1 then 0 else 1) +
        ((g.right.left i : ℤ) : ℝ) * y (g.right.right⁻¹ i) := by
  simp only [signedPermIsometry, AffineIsometryEquiv.coe_trans, Function.comp_apply,
    AffineIsometryEquiv.coe_constVAdd, vadd_eq_add, LinearIsometryEquiv.coe_toAffineIsometryEquiv,
    LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.piLpCongrRight_apply,
    LinearIsometryEquiv.piLpCongrLeft_apply, PiLp.add_apply]
  rcases Int.units_eq_one_or (g.right.left i) with h | h
  · simp [h, Equiv.piCongrLeft'_apply]
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp [h, hne, Equiv.piCongrLeft'_apply]

/-- The Euclidean isometry of `g` carries the unit cube at `n` into the unit cube at `g n`. -/
theorem image_unitCube_subset_signedPermIsometry (g : AffineSignedPerm ι) (n : ι → ℤ) :
    signedPermIsometry g '' EuclideanSpace.unitCube n ⊆ EuclideanSpace.unitCube (g • n) := by
  rintro _ ⟨x, hx, rfl⟩ i
  rw [signedPermIsometry_apply, AffineSignedPerm.smul_apply, SignedPerm.smul_apply]
  obtain ⟨h1, h2⟩ := hx (g.right.right⁻¹ i)
  rcases Int.units_eq_one_or (g.right.left i) with h | h
  · simp only [h, ↓reduceIte, Units.val_one, Int.cast_one, one_mul, add_zero, one_smul,
      Int.cast_add, Int.cast_id]
    constructor <;> linarith
  · have hne : (-1 : ℤˣ) ≠ 1 := by decide
    simp only [h, hne, ↓reduceIte, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
      neg_mul, one_mul, Units.neg_smul, one_smul, Int.cast_add, Int.cast_id]
    constructor <;> linarith

/-- **The free-net size does not grow under a lattice symmetry**. -/
theorem torusFreeTreeLength_image_smul_le {N : ℕ} (g : AffineSignedPerm ι)
    (X : Finset (ι → ZMod N)) :
    EuclideanSpace.torusFreeTreeLength N (X.image (g • ·)) ≤
      EuclideanSpace.torusFreeTreeLength N X := by
  refine le_iInf₂ fun Z hZ ↦ ?_
  have hZ' : (Z.image (g • ·)).image (fun n i ↦ (n i : ZMod N)) = X.image (g • ·) := by
    rw [← hZ, Finset.image_image, Finset.image_image]
    refine Finset.image_congr fun n _ ↦ ?_
    exact (AffineSignedPerm.smul_intCast g n).symm
  refine (EuclideanSpace.torusFreeTreeLength_le_treeLength hZ').trans ?_
  calc treeLength (Set.univ : Set (EuclideanSpace ℝ ι))
        (EuclideanSpace.unitCube '' ((Z.image (g • ·) : Finset (ι → ℤ)) : Set (ι → ℤ)))
      ≤ treeLength (signedPermIsometry g '' Set.univ) ((signedPermIsometry g '' ·) ''
          (EuclideanSpace.unitCube '' (Z : Set (ι → ℤ)))) := by
        refine treeLength_le_treeLength (Set.subset_univ _) fun Q hQ ↦ ?_
        obtain ⟨n, hn, rfl⟩ := hQ
        rw [Finset.coe_image] at hn
        obtain ⟨m, hm, rfl⟩ := hn
        exact ⟨_, ⟨_, ⟨m, hm, rfl⟩, rfl⟩, image_unitCube_subset_signedPermIsometry g m⟩
    _ ≤ (1 : NNReal) * treeLength Set.univ (EuclideanSpace.unitCube '' (Z : Set (ι → ℤ))) :=
        treeLength_image_le (signedPermIsometry g).toAffineEquiv.toAffineMap one_ne_zero
          (signedPermIsometry g).lipschitz
    _ = treeLength Set.univ (EuclideanSpace.unitCube '' (Z : Set (ι → ℤ))) := by simp

/-- **The free-net size is invariant under the lattice symmetries.** -/
theorem torusFreeTreeLength_image_smul {N : ℕ} (g : AffineSignedPerm ι)
    (X : Finset (ι → ZMod N)) :
    EuclideanSpace.torusFreeTreeLength N (X.image (g • ·)) =
      EuclideanSpace.torusFreeTreeLength N X := by
  refine le_antisymm (torusFreeTreeLength_image_smul_le g X) ?_
  have h := torusFreeTreeLength_image_smul_le g⁻¹ (X.image (g • ·))
  rwa [Finset.image_image, show ((g⁻¹ • ·) ∘ (g • ·) : (ι → ZMod N) → ι → ZMod N) = id from
    funext fun x ↦ inv_smul_smul g x, Finset.image_id] at h

/-- **The linear size `d_M` of a polymer is invariant under the lattice symmetries**
([RN1, App. B]: `d_M` is a Euclidean length). -/
theorem size_finsetCongr_toPerm {N : ℕ} (g : AffineSignedPerm (Fin 3))
    (X : Finset (Fin 3 → ZMod N)) :
    size N ((MulAction.toPerm (α := AffineSignedPerm (Fin 3)) g).finsetCongr X) = size N X := by
  unfold size
  rw [Equiv.finsetCongr_apply, Finset.map_eq_image]
  exact congrArg ENNReal.toReal (torusFreeTreeLength_image_smul g X)

end Size

/-! ### The lattice clause of the normalized contraction -/

section Contraction

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

/-- **Reduction of the lattice requirement of `K_{k+1}^{x,ℂ}`**
([RN1, prop:rg-activity-contraction], the lattice part of `K_k^{x,ℂ} → K_{k+1}^{x,ℂ}`) to the
invariance `hsize` of the linear size of the polymers under the fine cube map and to the
covariance `hσ` of the extraction signs (RN1 has no hypothesis on the signs; `hσ` holds at RN1's
signs, `polymerLiftSign_blockSymm_mul`): let
`g' = blockSymm (L n M) r a'` be a lattice symmetry of level `k + 1` (odd `L` and `n M`,
`L N_c ≥ 5`), with spin matrices `M` and signs `ε'`, `ε'² = 1`;
its fine representative is the same affine signed permutation (`blockSymm_mul_eq`), acting on the
cubes by `blockSymm L r a'`. If `𝓔` is covariant under the fine representative on `dom ∋ 0`, the
polymers `𝒳` are invariant, the connection scaling maps `dom'` into `dom` and the extraction
signs are covariant up to `ε`, then `𝓛 (R𝓔)^{nat}` is covariant under `g'` on `dom'`. -/
theorem isLatticeCovariant_chamberContraction_of_size (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (hL : Odd L) (hnM : Odd (n * M)) (e α ν : ℝ) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    (ε' : (Fin 3 → ZMod (L * n * Nu)) → ℂ) (hε : ∀ x, ε' x * ε' x = 1)
    (Ms : Fin 2 → Matrix s s ℂ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (AffineSignedPerm.blockSymm L r a')).finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (hsize : ∀ X, size (L * Nc) ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (AffineSignedPerm.blockSymm L r a')).finsetCongr X) = size (L * Nc) X)
    (hσ : ∀ X ∈ 𝒳, size (L * Nc) X ≤ L →
      ∀ x ∈ sitesOver (fun v : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) v.1) X,
      ∀ x' ∈ sitesOver (fun v : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) v.1) X,
        σ ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
            (AffineSignedPerm.blockSymm L r a')).finsetCongr X)
            (chamberSiteAct (AffineSignedPerm.blockSymm (L * n * M) r a') x) *
          σ ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
            (AffineSignedPerm.blockSymm L r a')).finsetCongr X)
            (chamberSiteAct (AffineSignedPerm.blockSymm (L * n * M) r a') x') *
          (ε' (siteCast (show n * (L * Nu) = L * n * Nu by ring) x.1) *
            ε' (siteCast (show n * (L * Nu) = L * n * Nu by ring) x'.1)) = σ X x * σ X x')
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        (ε' ∘ siteCast (show n * (L * Nu) = L * n * Nu by ring)) Ms) dom 𝓔) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm 1 r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a') ε' Ms) dom'
      (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  set G := AffineSignedPerm.blockSymm (L * n * M) r a' with hG
  set b : Fin 3 → ℤ := (L : ℤ) • a' + (fun _ ↦ ((L / 2 : ℕ) : ℤ)) -
    r • (fun _ ↦ ((L / 2 : ℕ) : ℤ)) with hb
  have hGb : G = AffineSignedPerm.blockSymm (n * M) r b := by
    rw [hG, show L * n * M = L * (n * M) by ring]
    exact AffineSignedPerm.blockSymm_mul_eq hnM hL r a'
  have hb1 : AffineSignedPerm.blockSymm 1 r b = AffineSignedPerm.blockSymm L r a' :=
    AffineSignedPerm.blockSymm_one_fineTranslation L r a'
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  set φc := MulAction.toPerm (α := AffineSignedPerm (Fin 3)) (β := Fin 3 → ZMod (L * Nc))
    (AffineSignedPerm.blockSymm L r a') with hφc
  set ε := ε' ∘ siteCast (show n * (L * Nu) = L * n * Nu by ring) with hεdef
  have hcube : ∀ v : ChamberSite (n * (L * Nu)),
      cubeIndex (n * M) (L * Nc) (chamberSiteAct G v).1 = φc (cubeIndex (n * M) (L * Nc) v.1) := by
    intro v
    rw [chamberSiteAct_apply, hGb, AffineSignedPerm.cubeIndex_blockSymm_smul hnM hT r b v.1, hb1]
    rfl
  have h𝒮 : ∀ X, φc.finsetCongr X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L) ↔
      X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L) := fun X ↦ by
    simp only [mem_filter, h𝒳, hsize]
  have hR := IsLatticeCovariant.remainderFamily (ρ := chamberSiteAct G) (φ := φc)
    (ε₀ := fun v ↦ ε v.1) (ε₁ := fun v ↦ ε v.1) (M₀ := Ms 0) (M₁ := Ms 1) hE h0 (map_zero _)
    hcube (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero
    (fun v β ↦ chamberLatticeSubst_single G ε Ms (Sum.inl (v, β)) 0)
    (fun v β ↦ chamberLatticeSubst_single G ε Ms (Sum.inl (v, β)) 1)
    (fun i y γ h ↦ chamberLatticeSubst_row G ε Ms 0 i y γ h)
    (fun i y γ h ↦ chamberLatticeSubst_row G ε Ms 1 i y γ h) (fun v ↦ hε _) h𝒮 ν σ
    (fun X hX x hx x' hx' ↦ hσ X (mem_filter.1 hX).1 (mem_filter.1 hX).2 x hx x' hx')
  have himg : ∀ X ∈ 𝒳.filter (fun X ↦ size (L * Nc) X ≤ L), ∀ ζ ∈ dom, ∀ i,
      chamberLatticeSubst G ε Ms (chamberChainImg hT n e α σ X ζ i) =
        (Pi.basisFun ℂ _).constr ℂ (chamberChainImg hT n e α σ (φc.finsetCongr X)
          (connectionPairAct G ζ)) (chamberLatticeSubst G ε Ms (Pi.single i 1)) := by
    intro X hX ζ _ i
    have hσc : ∀ x ∈ sitesOver (fun v : ChamberSite (n * (L * Nu)) ↦
        cubeIndex (n * M) (L * Nc) v.1) X, ∀ y ∈ sitesOver (fun v : ChamberSite (n * (L * Nu)) ↦
        cubeIndex (n * M) (L * Nc) v.1) X, σ X x * σ X y * ε y.1 =
          ε x.1 * σ (φc.finsetCongr X) (chamberSiteAct G x) *
            σ (φc.finsetCongr X) (chamberSiteAct G y) := by
      intro x hx y hy
      have h := hσ X (mem_filter.1 hX).1 (mem_filter.1 hX).2 x hx y hy
      have hy2 := hε (siteCast (show n * (L * Nu) = L * n * Nu by ring) y.1)
      simp only [hεdef, Function.comp_apply] at h ⊢
      linear_combination (-(ε' (siteCast (show n * (L * Nu) = L * n * Nu by ring) y.1))) * h +
        (σ (φc.finsetCongr X) (chamberSiteAct G x) * σ (φc.finsetCongr X) (chamberSiteAct G y) *
          ε' (siteCast (show n * (L * Nu) = L * n * Nu by ring) x.1)) * hy2
    have key := chamberLatticeSubst_chamberChainImg hnM hK hT n e α r b ε Ms σ X
    rw [hb1, ← hGb] at key
    exact key hσc ζ i
  have hA := hR.adjustFamily (fun g ↦ (ofLex g).1.isRight = false)
    (chamberLatticeSubst_kind G ε Ms) h𝒮 himg
  intro Y ζ hζ
  exact reblockFamily_equiv 𝒳 (fun X ↦ X.image (EuclideanSpace.torusCoarse L Nc)) _
    (connectionScale L n Nu) _ φc.finsetCongr (Equiv.injective _) h𝒳
    (fun X ↦ image_torusCoarse_finsetCongr hL r a' X) (connectionPairAct G)
    (connectionPairAct G) (connectionScale_connectionPairAct L n Nu G) _ _
    (chamberLegScaling_comp_chamberLatticeSubst _ _ L α G ε' Ms) hdom
    (fun X _ ζ hζ ↦ hA X ζ hζ) Y hζ

/-- **Reduction of the lattice requirement of `K_{k+1}^{x,ℂ}` to the extraction-sign
covariance `hσ`** ([RN1, prop:rg-activity-contraction], the lattice part of
`K_k^{x,ℂ} → K_{k+1}^{x,ℂ}`; RN1 has no hypothesis on the signs: at RN1's signs and polymers the
clause is `isLatticeCovariant_chamberContraction_polymerLiftSign_connected`): for a lattice
symmetry `g' = blockSymm (L n M) r a'` of level `k + 1` (any signed permutation `r`, a superset of
RN1's eight coordinate sign changes `r(S)`; `a' ∈ M ℤ³` on the carrier's grid; odd `L` and `n M`
as in RN1, `L N_c ≥ 5`), any spin matrices `M` and signs `ε'` with
`ε'² = 1`, if `𝓔` is covariant under the fine representative of `g'` (RN1's `(S, L a')`, the same
affine signed permutation, `AffineSignedPerm.blockSymm_mul_eq`) on `dom ∋ 0`, the polymers `𝒳`
are invariant, the connection scaling maps `dom'` into `dom` and the extraction signs are
covariant up to `ε`, then `𝓛 (R𝓔)^{nat}` is covariant under `g'` on `dom'`
(`isLatticeCovariant_chamberContraction_of_size` with `size_finsetCongr_toPerm`). -/
theorem isLatticeCovariant_chamberContraction (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (hL : Odd L) (hnM : Odd (n * M)) (e α ν : ℝ) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    (ε' : (Fin 3 → ZMod (L * n * Nu)) → ℂ) (hε : ∀ x, ε' x * ε' x = 1)
    (Ms : Fin 2 → Matrix s s ℂ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    (h𝒳 : ∀ X, (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
      (AffineSignedPerm.blockSymm L r a')).finsetCongr X ∈ 𝒳 ↔ X ∈ 𝒳)
    (hσ : ∀ X ∈ 𝒳, size (L * Nc) X ≤ L →
      ∀ x ∈ sitesOver (fun v : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) v.1) X,
      ∀ x' ∈ sitesOver (fun v : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) v.1) X,
        σ ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
            (AffineSignedPerm.blockSymm L r a')).finsetCongr X)
            (chamberSiteAct (AffineSignedPerm.blockSymm (L * n * M) r a') x) *
          σ ((MulAction.toPerm (α := AffineSignedPerm (Fin 3))
            (AffineSignedPerm.blockSymm L r a')).finsetCongr X)
            (chamberSiteAct (AffineSignedPerm.blockSymm (L * n * M) r a') x') *
          (ε' (siteCast (show n * (L * Nu) = L * n * Nu by ring) x.1) *
            ε' (siteCast (show n * (L * Nu) = L * n * Nu by ring) x'.1)) = σ X x * σ X x')
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        (ε' ∘ siteCast (show n * (L * Nu) = L * n * Nu by ring)) Ms) dom 𝓔) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm 1 r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a') ε' Ms) dom'
      (chamberContraction hMN e α ν σ 𝒳 𝓔) :=
  isLatticeCovariant_chamberContraction_of_size hMN hK hL hnM e α ν r a' ε' hε Ms σ 𝒳 h𝒳
    (fun X ↦ size_finsetCongr_toPerm _ X) hσ hdom h0 hE

/-- **The witness of the forced hypotheses of `isLatticeCovariant_chamberContraction`**: on all
polymers, with the trivial extraction signs and substitution signs (a periodic torus), the
polymer set is invariant and the signs are covariant, so the lattice clause holds for every
`𝓔` covariant under the fine representative. -/
theorem isLatticeCovariant_chamberContraction_univ_one (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (hL : Odd L) (hnM : Odd (n * M)) (e α ν : ℝ) (r : SignedPerm (Fin 3)) (a' : Fin 3 → ℤ)
    (Ms : Fin 2 → Matrix s s ℂ)
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom) (h0 : 0 ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hE : IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm L r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a')
        ((fun _ ↦ (1 : ℂ)) ∘ siteCast (show n * (L * Nu) = L * n * Nu by ring)) Ms) dom 𝓔) :
    IsLatticeCovariant (MulAction.toPerm (α := AffineSignedPerm (Fin 3))
        (AffineSignedPerm.blockSymm 1 r a')).finsetCongr
      (connectionPairAct (AffineSignedPerm.blockSymm (L * n * M) r a'))
      (chamberLatticeSubst (AffineSignedPerm.blockSymm (L * n * M) r a') (fun _ ↦ 1) Ms) dom'
      (chamberContraction hMN e α ν (fun _ _ ↦ 1) univ 𝓔) :=
  isLatticeCovariant_chamberContraction hMN hK hL hnM e α ν r a' (fun _ ↦ 1) (fun _ ↦ one_mul 1)
    Ms (fun _ _ ↦ 1) univ (fun X ↦ by simp) (fun _ _ _ _ _ _ _ ↦ by ring) hdom h0 hE

end Contraction

end AbelianGauge.Extraction
