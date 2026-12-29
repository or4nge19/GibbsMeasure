/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.NormalizedContraction

/-!
# The membership clauses of the normalized contraction at the chamber generators

[RN1, prop:rg-activity-contraction] at the carrier objects of `NormalizedContraction`: the map
`𝓔 ↦ 𝓛 (R𝓔)^{nat}` (`chamberContraction`) takes the real-gauge covariant families of the activity
space of level `k` to those of level `k + 1`.

* `extendByZero_comp_monomialSubst_refl`: a relabelling by zero extension intertwines diagonal
  substitutions whose factors agree along the relabelling.
* `chamberLegScaling_comp_gaugeSubst`: `S_L G_{λ_L} = G_λ S_L` with `λ_L = L^{1/2} λ` and
  `e_{k+1} = L^{1/2} e_k` (the premise `hf` of `IsGaugeCovariant.reblockFamily`).
* `linkCongr_symm_mem_nearLinks`: a bond within `R` steps of a fine polymer `X` is within `R`
  steps of its class `X / L` (the geometric part of the premise `hgrad`).
* `chamberContraction`: the map `𝓔 ↦ 𝓛 (R𝓔)^{nat}` at the chamber generators.
* `isGaugeCovariant_chamberContraction`: the local gauge requirement along `𝓔 ↦ 𝓛 (R𝓔)^{nat}`
  at radii `R ≤ R'`; `isGaugeCovariant_chamberContraction_unit`: RN1's requirement of
  `K_{k+1}^{x,ℂ}` (distance one: `R = n`, `R' = L n`).
* `AgreeOnMeets`: agreement of two connection pairs on the bonds meeting a polymer
  (`LatticeLink.Meets`), the read relation of `K_k^{x,ℂ}` ([RN1, §2.2]).
* `meets_of_mem_pathLinks_of_isChainPair`, `pairTransport_chainPair_congr_cubeCentreSite`,
  `chamberChainImg_congr`: the chain images read only the bonds meeting `X`.
* `isAnalyticOn_reblockFamily`, `isLocal_reblockFamily`, `isReadLocal_reblockFamily`: the
  reblocking preserves analyticity, locality and connection locality (home: `Reblocking`).
* `differentiable_connectionScale`, `agreeOnMeets_connectionScale`, `isActivityLeg_scaleLeg`,
  `scaleLeg_mem_activityLegs`: the scaling premises of these three.
* `IsSplitGaugeRegular.neg`, `neg_mem_connectionDomain`: the connection domain is symmetric, so
  that charge conjugation acts on it.
* `chamberContraction_mem_activitySpace`: the activity-space clause of the proposition
  (analytic, local, finite norm, reading the bonds meeting the polymer) at RN1's hypotheses, for a
  gauge covariant and charge conjugate family.

The charge-conjugation, balance and real-subspace clauses are
`isChargeConjugate_chamberContraction`, `repr_chamberContraction_eq_zero_of_card_ne` and
`isRealFamily_chamberContraction` (`NormalizedCharge`); the lattice-covariance clause is
`isLatticeCovariant_chamberContraction_polymerLiftSign_connected` (`ChamberLatticeSign`). Its
instance at the connection domain needs the invariance of `connectionDomain` under the lattice
symmetries (row "carrier RN1 Prop 6.1", F2, of lgt `docs/ym/Divergences.md`).

## References

* [RN1] *Relevant extraction and contraction of local interactions* (`RNM1.tex` of the paper
  host), §2.2 and prop:rg-activity-contraction.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AbelianGauge.Polymer EuclideanSpace
  SimpleGraph

namespace AbelianGauge.Extraction

/-! ### Relabelling and diagonal substitutions -/

section Relabel

variable {R G J : Type*} [CommRing R]

/-- **A relabelling by zero extension intertwines diagonal substitutions**: for an injective
`ρ : G → J` and factors `c' ∘ ρ = c`, extending by zero after multiplying by `c` is multiplying by
`c'` after extending by zero. -/
theorem extendByZero_comp_monomialSubst_refl {ρ : G → J} (hρ : Function.Injective ρ)
    {c : G → R} {c' : J → R} (hc : ∀ g, c' (ρ g) = c g) :
    Function.ExtendByZero.linearMap R R ρ ∘ₗ monomialSubst (Equiv.refl G) c =
      monomialSubst (Equiv.refl J) c' ∘ₗ Function.ExtendByZero.linearMap R R ρ := by
  refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
  simp only [LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply, monomialSubst,
    LinearMap.coe_mk, AddHom.coe_mk, Equiv.refl_symm, Equiv.refl_apply]
  by_cases h : ∃ i, ρ i = j
  · obtain ⟨i, rfl⟩ := h
    rw [hρ.extend_apply, hρ.extend_apply, hc]
  · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Pi.zero_apply, mul_zero]

end Relabel

/-! ### The block scaling and the gauge automorphisms -/

section Gauge

variable {T T' sc sc' : ℕ} {s : Type*}

theorem legSite_scaleLeg (hT : T = T') (hsc : sc ≤ sc') (ξ : ActivityLeg T sc s) :
    legSite (scaleLeg hT hsc ξ) = siteCast hT (legSite ξ) := by
  rcases ξ with ξ | ζ <;> rfl

/-- The relabelling of the generators by the block scaling is injective. -/
theorem toLex_scaleLeg_injective (hT : T = T') (hsc : sc ≤ sc') :
    Function.Injective fun g : ActivityLeg T sc s ×ₗ Fin 2 ↦
      (toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2) : ActivityLeg T' sc' s ×ₗ Fin 2) :=
  fun a b h ↦ by
    have := congrArg ofLex h
    simp only [ofLex_toLex, Prod.mk.injEq] at this
    exact ofLex.injective (Prod.ext (scaleLeg_injective hT hsc this.1) this.2)

/-- **The block scaling intertwines the gauge automorphisms** ([RN1, proof of
prop:rg-activity-contraction]): `S_L G_{c λ ∘ s} = G'_λ S_L` at the charges `q` and `c q`, where
`s` reads a fine photon site on the coarse torus. With `c = L^{1/2}` and `e_{k+1} = L^{1/2} e_k`
this is the premise `hf` of `IsGaugeCovariant.reblockFamily` at `chamberLegScaling`. -/
theorem chamberLegScaling_comp_gaugeSubst (hT : T = T') (h' : T' = T) (hsc : sc ≤ sc')
    (L α q c : ℝ) (lam : (Fin 3 → ZMod T') → ℝ) :
    chamberLegScaling (s := s) hT hsc L α ∘ₗ
        gaugeSubst q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1)
          (c • (lam ∘ (siteCast h').symm)) =
      gaugeSubst (c * q) (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam ∘ₗ
        chamberLegScaling hT hsc L α := by
  have hc : ∀ g : ActivityLeg T sc s ×ₗ Fin 2,
      gaugePhase (c * q) (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1) lam
          (toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2)) =
        gaugePhase q (fun g ↦ barSign (ofLex g).2) (fun g ↦ legSite (ofLex g).1)
          (c • (lam ∘ (siteCast h').symm)) g := fun g ↦ by
    subst hT
    simp only [gaugePhase, ofLex_toLex, legSite_scaleLeg, siteCast_rfl, Pi.smul_apply,
      Function.comp_apply, siteCast_symm_rfl, smul_eq_mul]
    push_cast
    ring_nf
  have hd : ∀ a b : ActivityLeg T sc s ×ₗ Fin 2 → ℂ,
      monomialSubst (Equiv.refl _) a ∘ₗ monomialSubst (Equiv.refl _) b =
        monomialSubst (Equiv.refl _) b ∘ₗ monomialSubst (Equiv.refl _) a := fun a b ↦
    LinearMap.ext fun v ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, monomialSubst, LinearMap.coe_mk, AddHom.coe_mk,
        Equiv.refl_symm, Equiv.refl_apply]
      ring
  rw [chamberLegScaling, gaugeSubst, gaugeSubst, LinearMap.comp_assoc, hd, ← LinearMap.comp_assoc,
    extendByZero_comp_monomialSubst_refl (toLex_scaleLeg_injective hT hsc) hc,
    LinearMap.comp_assoc]

end Gauge

/-! ### Bonds near a polymer under the change of scale -/

section Near

variable {ι : Type*}

theorem linkCongr_siteCast_symm_site {M M' : ℕ} (h : M = M') (l : LatticeLink (ι → ZMod M') ι) :
    ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l).site = (siteCast h).symm l.site := by
  subst h
  rw [linkCongr_siteCast_symm_rfl, siteCast_symm_rfl]

theorem valMinAbs_siteCast_symm_sub {M M' : ℕ} (h : M = M') (a b : ι → ZMod M') (μ : ι) :
    ((siteCast h).symm a μ - (siteCast h).symm b μ).valMinAbs = (a μ - b μ).valMinAbs := by
  subst h
  rw [siteCast_symm_rfl, siteCast_symm_rfl]

theorem linkCongr_siteCast_symm_target [DecidableEq ι] {M M' : ℕ} (h : M = M')
    (l : LatticeLink (ι → ZMod M') ι) :
    ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l).target (Pi.single · 1) =
      (siteCast h).symm (l.target (Pi.single · 1)) := by
  subst h
  rw [linkCongr_siteCast_symm_rfl, siteCast_symm_rfl]

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]

/-- **Cubes of cubes under the change of scale**: the cube of side `L n M` of a fine site, read on
`(ℤ/L n N_u)^ι`, is the block of side `L` of its cube of side `n M` (`M N_c = N_u`). -/
theorem cubeIndex_siteCast_symm (hMN : M * Nc = Nu) (h : L * n * Nu = n * (L * Nu))
    (y : ι → ZMod (n * (L * Nu))) :
    cubeIndex (L * n * M) Nc ((siteCast h).symm y) =
      torusCoarse L Nc (cubeIndex (n * M) (L * Nc) y) := by
  funext μ
  have hv : ((siteCast h).symm y μ).val = (y μ).val := by
    simp [siteCast, ZMod.ringEquivCongr_symm, ZMod.ringEquivCongr_val]
  have hlt : (y μ).val / (n * M) < L * Nc := by
    rw [Nat.div_lt_iff_lt_mul (Nat.mul_pos (NeZero.pos n) (NeZero.pos M))]
    calc (y μ).val < n * (L * Nu) := ZMod.val_lt _
      _ = L * Nc * (n * M) := by rw [← hMN]; ring
  simp only [cubeIndex, torusCoarse]
  rw [hv, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.div_div_eq_div_mul,
    show n * M * L = L * n * M by ring]

/-- **A bond near a fine polymer is near its class** ([RN1, proof of
prop:rg-activity-contraction]: "every fine bond within distance `1` of `X` scales to a bond within
distance `1/L ≤ 1` of `Y`", RNM1.tex:1716–1719): a bond with an end point within `R` steps of a
site over `X` (cubes of side `n M`), read on `(ℤ/L n N_u)^ι`, has an end point within `R` steps of
a site over the class `X / L` (cubes of side `L n M`). At mesh `1/n`, `R = n` is the fine distance
one and the coarse distance `1/L`. -/
theorem linkCongr_symm_mem_nearLinks [Fintype ι] [DecidableEq ι] (hMN : M * Nc = Nu)
    (h : L * n * Nu = n * (L * Nu)) {R : ℕ}
    {X : Finset (ι → ZMod (L * Nc))} {l : LatticeLink (ι → ZMod (n * (L * Nu))) ι}
    (hl : l ∈ nearLinks R (cubeIndex (n * M) (L * Nc)) X) :
    (LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l ∈
      nearLinks R (cubeIndex (L * n * M) Nc) (X.image (torusCoarse L Nc)) := by
  obtain ⟨y, hy, hd⟩ := hl
  refine ⟨(siteCast h).symm y, ?_, ?_⟩
  · rw [cubeIndex_siteCast_symm hMN h]
    exact mem_image_of_mem _ hy
  · rcases hd with hd | hd
    · exact Or.inl fun μ ↦ by
        rw [linkCongr_siteCast_symm_site, valMinAbs_siteCast_symm_sub]
        exact hd μ
    · exact Or.inr fun μ ↦ by
        rw [linkCongr_siteCast_symm_target, valMinAbs_siteCast_symm_sub]
        exact hd μ

end Near

/-! ### Reading the connections on the bonds meeting a polymer -/

section Read

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Agreement on the bonds meeting a polymer** ([RN1, §2.2]: the kernels of `𝓔(X)` read the two
connections only on bonds meeting `X`): `ζ` and `ζ'` agree on the links with an end point in the
union of the cubes of `X` (`LatticeLink.Meets`). The read relation of `K_k^{x,ℂ}` at the carrier
objects. -/
def AgreeOnMeets {T K : ℕ} (cube : (ι → ZMod T) → ι → ZMod K) (X : Finset (ι → ZMod K))
    (ζ ζ' : (LatticeLink (ι → ZMod T) ι → ℂ) × (LatticeLink (ι → ZMod T) ι → ℂ)) : Prop :=
  ∀ l : LatticeLink (ι → ZMod T) ι, l.Meets (Pi.single · 1) (cube ⁻¹' X) →
    ζ.1 l = ζ'.1 l ∧ ζ.2 l = ζ'.2 l

/-- **A bond meeting a fine polymer meets its class** under the change of scale: the end points
of a link read through `siteCast` are the end points read through `siteCast`. -/
theorem meets_linkCongr_siteCast_symm {M M' K K' : ℕ} (h : M = M')
    {cube : (ι → ZMod M') → ι → ZMod K} {cube' : (ι → ZMod M) → ι → ZMod K'}
    {cls : (ι → ZMod K) → ι → ZMod K'} (hc : ∀ y, cube' ((siteCast h).symm y) = cls (cube y))
    {X : Finset (ι → ZMod K)} {l : LatticeLink (ι → ZMod M') ι}
    (hl : l.Meets (Pi.single · 1) (cube ⁻¹' X)) :
    ((LatticeLink.congr (siteCast h) (Equiv.refl ι)).symm l).Meets (Pi.single · 1)
      (cube' ⁻¹' (X.image cls)) := by
  subst h
  simp only [siteCast_symm_rfl] at hc
  rw [linkCongr_siteCast_symm_rfl]
  rcases hl with hl | hl
  · exact Or.inl (by
      rw [Set.mem_preimage, Finset.mem_coe, hc]
      exact mem_image_of_mem cls hl)
  · exact Or.inr (by
      rw [Set.mem_preimage, Finset.mem_coe, hc]
      exact mem_image_of_mem cls hl)

/-- **The six-path links of a chain pair meet `X`** ([RN1, §2.2]): for `K ≥ 5` both their end points
lie in the cubes of the pair, which are cubes of `X`. -/
theorem meets_of_mem_pathLinks_of_isChainPair {V : Type*} {s K : ℕ} [NeZero s] [NeZero K]
    (hK : 5 ≤ K) {pos : V → ι → ZMod (s * K)} {cube : V → ι → ZMod K}
    (hcube : ∀ v, cube v = torusCoarse s K (pos v)) {ctr : (ι → ZMod K) → V → V}
    (hctr : ∀ c w, cube (ctr c w) = c) {X : Finset (ι → ZMod K)} {a b : V}
    (h : IsChainPair (cubeWallGraph ι (ZMod K)) cube ctr X a b) :
    ∀ w ∈ contourFamily (torusOffset (pos a) (pos b)),
      ∀ l ∈ pathLinks (Pi.single · 1) (pos a) w,
        l.Meets (Pi.single · 1) (torusCoarse s K ⁻¹' X) := by
  intro w hw l hl
  obtain ⟨ha, hb, hab⟩ := h.cube_mem_and hctr
  rw [hcube] at ha hb hab
  rw [hcube] at hab
  refine Or.inl ?_
  rw [Set.mem_preimage, Finset.mem_coe]
  rcases (torusCoarse_site_of_mem_pathLinks hK hab hw hl).1 with he | he <;> rw [he]
  · exact ha
  · exact hb

end Read

/-! ### The real gauge zero -/

section GaugeZero

variable {G T : Type*} [Finite G] [LinearOrder G]

omit [Finite G] [LinearOrder G] in
theorem gaugePhase_zero (q : ℝ) (sgn : G → ℤˣ) (site : G → T) (g : G) :
    gaugePhase q sgn site 0 g = 1 := by
  simp [gaugePhase]

omit [Finite G] [LinearOrder G] in
theorem gaugeSubst_zero (q : ℝ) (sgn : G → ℤˣ) (site : G → T) :
    gaugeSubst q sgn site 0 = LinearMap.id := by
  refine LinearMap.ext fun v ↦ funext fun g ↦ ?_
  simp [gaugeSubst, monomialSubst, gaugePhase_zero]

end GaugeZero

/-! ### The chain images read the bonds meeting the polymer -/

section ChainRead

variable {T sc K : ℕ} {s : Type*} [Fintype s] [NeZero T] [NeZero K]
  [LinearOrder (ActivityLeg T sc s)]

omit [Fintype s] [NeZero T] [LinearOrder (ActivityLeg T sc s)] in
/-- **The transports of the chain pairs read the bonds meeting `X`**: they are sums along the six
paths of the pair, whose links meet `X` (`meets_of_mem_pathLinks_of_isChainPair`). -/
theorem pairTransport_chainPair_congr_cubeCentreSite [NeZero sc] (hK : 5 ≤ K)
    (hT : sc * K = T) {X : Finset (Fin 3 → ZMod K)} (q : ℝ)
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)}
    (h : AgreeOnMeets (cubeIndex sc K) X ζ ζ') {a b : ChamberSite T}
    (hab : IsChainPair (cubeWallGraph (Fin 3) (ZMod K)) (fun v ↦ cubeIndex sc K v.1)
      (cubeCentreSite hT) X a b) :
    pairTransport q (ζ.1 + ζ.2) a.1 b.1 = pairTransport q (ζ'.1 + ζ'.2) a.1 b.1 := by
  subst hT
  have hm := meets_of_mem_pathLinks_of_isChainPair hK (pos := Prod.fst) (fun _ ↦ rfl)
    (cubeIndex_cubeCentreSite rfl) hab
  simpa using pairTransport_total_gauge q (ζ := ζ') (ζ₁ := ζ) 0 0
    (fun w hw l hl ↦ by simp [(h l (hm w hw l hl)).1])
    (fun w hw l hl ↦ by simp [(h l (hm w hw l hl)).2])

/-- **`hrd` of `isReadLocal_adjustFamily` at the chamber generators**: for `K ≥ 5` the chain
images of `X` read the connections only on the bonds meeting `X`. -/
theorem chamberChainImg_congr [NeZero sc] (hK : 5 ≤ K) (hT : sc * K = T) (n : ℕ) (q α : ℝ)
    (σ : Finset (Fin 3 → ZMod K) → ChamberSite T → ℂ) {X : Finset (Fin 3 → ZMod K)}
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)}
    (h : AgreeOnMeets (cubeIndex sc K) X ζ ζ') :
    chamberChainImg (s := s) hT n q α σ X ζ = chamberChainImg hT n q α σ X ζ' := by
  funext g
  have hg := gaugeSubst_chainImg (Gc := cubeWallGraph (Fin 3) (ZMod K))
    (cube := fun v : ChamberSite T ↦ cubeIndex sc K v.1) (ctr := cubeCentreSite hT)
    (ψ := fun a ↦ toLex (Sum.inl a, 0)) (ψb := fun a ↦ toLex (Sum.inl a, 1))
    (χ := pairGen 0) (χb := pairGen 1)
    (D := (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))
    (u := fun ζ a b ↦ pairTransport q (ζ.1 + ζ.2) a.1 b.1) (dα := fun a b ↦
      (max (ZMod.torusSupDist a.1 b.1 : ℝ) 1 / n) ^ α) (σ := σ)
    (sgn := fun g ↦ barSign (ofLex g).2) (site := fun g ↦ legSite (ofLex g).1)
    (legGen_injective 0) (legGen_injective 1) legGen_one_ne_zero q Prod.fst
    (fun _ ↦ ⟨rfl, rfl⟩) (fun _ ↦ ⟨rfl, rfl⟩)
    (fun a b _ ↦ ⟨rfl, congrArg Prod.fst (HolderPair.ofSites_fst a b)⟩)
    (fun a b _ ↦ ⟨rfl, congrArg Prod.fst (HolderPair.ofSites_fst a b)⟩) (X := X) 0
    (ζ := ζ') (ζ₁ := ζ)
    (fun _ _ _ hab ↦ by
      rw [pairTransport_chainPair_congr_cubeCentreSite hK hT q h hab]
      simp) g
  simpa [gaugeSubst_zero, gaugePhase_zero, chamberChainImg] using hg

end ChainRead

/-! ### Membership of the reblocked family -/

section ReblockMembership

variable {C C' D D' G J : Type*} [DecidableEq C'] [Finite G] [LinearOrder G] [Finite J]
  [LinearOrder J]

/-- **The reblocking preserves analyticity** ([RN1, proof of prop:rg-activity-contraction]: finite
sums of holomorphic fine kernels composed with the connection scaling) when the scaling is
differentiable on `U'` with values in `U`. -/
theorem isAnalyticOn_reblockFamily [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup D'] [NormedSpace ℂ D'] {U : Set D} {U' : Set D'}
    (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C') (f : (G → ℂ) →ₗ[ℂ] (J → ℂ))
    {scale : D' → D} (hs : DifferentiableOn ℂ scale U') (hU : Set.MapsTo scale U' U)
    {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)} (hE : IsAnalyticOn U E) :
    IsAnalyticOn U' (reblockFamily 𝒳 cls f scale E) := by
  have := Fintype.ofFinite G
  have := Fintype.ofFinite J
  intro Y S
  have h (X : Finset C) : DifferentiableOn ℂ
      (fun ζ ↦ (Pi.basisFun ℂ J).ExteriorAlgebra.repr (map f (E X ζ)) S) U :=
    map_mem_coeffDifferentiableOn (f := fun _ ↦ f) (fun _ _ ↦ differentiableOn_const _)
      (fun S ↦ hE X S) S
  have he : (fun ζ ↦ (Pi.basisFun ℂ J).ExteriorAlgebra.repr (reblockFamily 𝒳 cls f scale E Y ζ) S) =
      fun ζ ↦ ∑ X ∈ 𝒳 with cls X = Y,
        (Pi.basisFun ℂ J).ExteriorAlgebra.repr (map f (E X (scale ζ))) S := by
    funext ζ
    simp only [reblockFamily, map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  rw [he]
  exact DifferentiableOn.fun_sum fun X _ ↦ (h X).comp hs hU

/-- **The reblocking preserves locality** ([RN1, after eq:rg-reblocking-definition]) when the
block scaling carries the legs of `X` to legs of its class. -/
theorem isLocal_reblockFamily {legs : Finset C → Set G}
    {legs' : Finset C' → Set J} (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) (scale : D' → D) {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (hf : ∀ X ∈ 𝒳, ∀ g ∈ legs X, ∀ j, f (Pi.single g 1) j ≠ 0 → j ∈ legs' (cls X))
    (hE : IsLocal legs E) : IsLocal legs' (reblockFamily 𝒳 cls f scale E) := by
  intro Y ζ
  refine Subalgebra.sum_mem _ fun X hX ↦ ?_
  obtain ⟨hX𝒳, rfl⟩ := mem_filter.1 hX
  have hx := hE X (scale ζ)
  rw [gen_image_eq_image_basisFun] at hx ⊢
  refine map_mem_adjoin (Pi.basisFun ℂ G) (fun g hg ↦ ι_mem_adjoin _ fun j hj ↦ ?_) hx
  rw [Pi.basisFun_repr, Pi.basisFun_apply] at hj
  exact hf X hX𝒳 g hg j hj

omit [Finite G] [LinearOrder G] [Finite J] [LinearOrder J] in
/-- **The reblocking preserves connection locality** when two coarse pairs read alike on the
class of `X` scale to fine pairs read alike on `X`. -/
theorem isReadLocal_reblockFamily {rd : Finset C → D → D → Prop}
    {rd' : Finset C' → D' → D' → Prop} (𝒳 : Finset (Finset C)) (cls : Finset C → Finset C')
    (f : (G → ℂ) →ₗ[ℂ] (J → ℂ)) {scale : D' → D} {E : Finset C → D → ExteriorAlgebra ℂ (G → ℂ)}
    (h : ∀ X ∈ 𝒳, ∀ ζ ζ', rd' (cls X) ζ ζ' → rd X (scale ζ) (scale ζ'))
    (hE : IsReadLocal rd E) : IsReadLocal rd' (reblockFamily 𝒳 cls f scale E) := by
  intro Y ζ ζ' hY
  refine sum_congr rfl fun X hX ↦ ?_
  obtain ⟨hX𝒳, rfl⟩ := mem_filter.1 hX
  rw [hE X _ _ (h X hX𝒳 ζ ζ' hY)]

end ReblockMembership

/-! ### The connection scaling and the block scaling of the legs -/

section Scale

/-- **The connection scaling is differentiable** (it is complex linear). -/
theorem differentiable_connectionScale {ι : Type*} [Finite ι] [LinearOrder ι] (L n N' : ℕ)
    [NeZero (L * n * N')] [NeZero (n * (L * N'))] :
    Differentiable ℂ (connectionScale (ι := ι) L n N') := by
  have := Fintype.ofFinite ι
  unfold connectionScale
  fun_prop

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]

/-- **Two coarse pairs read alike on the bonds meeting `X / L` scale to fine pairs read alike on
the bonds meeting `X`** (the premise of `isReadLocal_reblockFamily` for the connection scaling;
[RN1, after eq:rg-reblocking-definition]). -/
theorem agreeOnMeets_connectionScale (hMN : M * Nc = Nu) {X : Finset (Fin 3 → ZMod (L * Nc))}
    {ζ ζ' : (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ)}
    (h : AgreeOnMeets (cubeIndex (L * n * M) Nc) (X.image (torusCoarse L Nc)) ζ ζ') :
    AgreeOnMeets (cubeIndex (n * M) (L * Nc)) X (connectionScale L n Nu ζ)
      (connectionScale L n Nu ζ') := by
  intro l hl
  obtain ⟨h₁, h₂⟩ := h _ (meets_linkCongr_siteCast_symm (by ring)
    (cubeIndex_siteCast_symm hMN (by ring)) hl)
  exact ⟨by simp only [connectionScale, h₁], by simp only [connectionScale, h₂]⟩

end Scale

section LegScale

variable {T T' sc sc' K K' : ℕ} {s : Type*}

theorem siteCast_eq_symm_apply {ι : Type*} (h : T = T') (h' : T' = T) (y : ι → ZMod T) :
    siteCast h y = (siteCast h').symm y := by
  subst h
  rw [siteCast_rfl, siteCast_symm_rfl]

/-- **The block scaling carries a leg admissible for `X` to a leg admissible for its class**
([RN1, after eq:rg-reblocking-definition]: ordinary legs over `X` and admissible pairs of `X` scale
to legs over `X / L` and pairs admissible for `X / L`), when the cubes of the scaled sites are the
classes of the cubes and the lattice embeddings agree. -/
theorem isActivityLeg_scaleLeg (hT : T = T') (hsc : sc ≤ sc')
    {p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod T)} {p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod T')}
    (hp : ∀ v, p' v = siteCast hT (p v)) {cls : (Fin 3 → ZMod K) → Fin 3 → ZMod K'}
    (hc : ∀ y, cubeIndex sc' K' (siteCast hT y) = cls (cubeIndex sc K y))
    {X : Finset (Fin 3 → ZMod K)} {ξ : ActivityLeg T sc s} (h : IsActivityLeg p sc K X ξ) :
    IsActivityLeg p' sc' K' (X.image cls) (scaleLeg hT hsc ξ) := by
  subst hT
  obtain rfl : p' = p := AddMonoidHom.ext fun v ↦ by rw [hp, siteCast_rfl]
  simp only [siteCast_rfl] at hc
  rcases ξ with ξ | ζ
  · simp only [scaleLeg, Sum.map_inl, IsActivityLeg, Sum.elim_inl, siteCast_rfl, hc] at h ⊢
    exact mem_image_of_mem cls h
  · simp only [scaleLeg, Sum.map_inr, IsActivityLeg, Sum.elim_inr, HolderPair.IsAdmissible,
      siteCast_rfl, Prod.mk.eta, hc] at h ⊢
    rcases h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂ | h₂⟩
    · exact Or.inl ⟨mem_image_of_mem cls h₁, mem_image_of_mem cls h₂, fun w hw l hl ↦
        ⟨mem_image_of_mem cls (h₃ w hw l hl).1, mem_image_of_mem cls (h₃ w hw l hl).2⟩⟩
    · exact Or.inr ⟨h₁, Or.inl (mem_image_of_mem cls h₂)⟩
    · exact Or.inr ⟨h₁, Or.inr (mem_image_of_mem cls h₂)⟩

/-- The block scaling of the chamber generators carries `χ_g` to a multiple of `χ_{S_L g}`. -/
theorem eq_of_chamberLegScaling_single_ne_zero [LinearOrder (ActivityLeg T sc s)] (hT : T = T')
    (hsc : sc ≤ sc') (L α : ℝ)
    {g : ActivityLeg T sc s ×ₗ Fin 2} {j : ActivityLeg T' sc' s ×ₗ Fin 2}
    (h : chamberLegScaling hT hsc L α (Pi.single g 1) j ≠ 0) :
    j = toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2) := by
  simp only [chamberLegScaling, LinearMap.comp_apply, Function.ExtendByZero.linearMap_apply,
    monomialSubst, LinearMap.coe_mk, AddHom.coe_mk, Equiv.refl_symm, Equiv.refl_apply] at h
  by_cases hj : ∃ g' : ActivityLeg T sc s ×ₗ Fin 2,
      toLex (scaleLeg hT hsc (ofLex g').1, (ofLex g').2) = j
  · obtain ⟨g', rfl⟩ := hj
    rw [(toLex_scaleLeg_injective hT hsc).extend_apply] at h
    by_cases hg : g' = g
    · rw [hg]
    · simp [Pi.single_eq_of_ne hg] at h
  · rw [Function.extend_apply' _ _ _ hj] at h
    exact absurd rfl h

variable {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]

/-- **The block scaling of the chamber legs at the change of scale** carries the legs admissible
for a fine polymer `X` (cubes of side `n M` of `(ℤ/n (L N_u))³`) to legs admissible for its class
`X / L` (cubes of side `L n M` of `(ℤ/L n N_u)³`). -/
theorem scaleLeg_mem_activityLegs (hMN : M * Nc = Nu) (hT : n * (L * Nu) = L * n * Nu)
    (hsc : n * M ≤ L * n * M) {X : Finset (Fin 3 → ZMod (L * Nc))}
    {g : ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2}
    (hg : g ∈ activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M)
      (L * Nc) X) :
    toLex (scaleLeg hT hsc (ofLex g).1, (ofLex g).2) ∈
      activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc
        (X.image (torusCoarse L Nc)) := by
  refine isActivityLeg_scaleLeg hT hsc (fun v ↦ ?_) (fun y ↦ ?_) hg
  · funext μ
    simp [siteCast]
  · rw [siteCast_eq_symm_apply hT hT.symm]
    exact cubeIndex_siteCast_symm hMN hT.symm y

end LegScale

/-! ### The connection domain is symmetric -/

section NegDomain

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M : ℕ}

/-- **The split gauge domain is symmetric** (home: `LineDomain`): `-B = -B₀ + -B₁` with `-B₀`
real and `-B₀ - ∇(-ν) = -(B₀ - ∇ν)`. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.neg {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (h : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ B) :
    IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ (-B) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨-B₀, -B₁, by rw [hB, neg_add], fun l ↦ by simp [hre l], by simpa using hB₁.smul (-1),
    fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  refine ⟨-ν, ?_⟩
  have heq : (fun l ↦ (-B₀) l - (gradient (Pi.single · 1) (-ν) l : ℂ)) =
      (-1 : ℂ) • fun l ↦ B₀ l - (gradient (Pi.single · 1) ν l : ℂ) := by
    funext l
    simp only [Pi.neg_apply, map_neg, Complex.ofReal_neg, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  simpa using hν.smul (-1)

/-- **The connection domain is symmetric** (home: `Activity`): `-ζ ∈ R̃_k × 𝔛_k` for
`ζ ∈ R̃_k × 𝔛_k`, so that charge conjugation, which reverses both connections, acts on it. -/
theorem neg_mem_connectionDomain {R θ θ₁ θ₂ θ₃ t₁ t₂ : ℝ}
    {ζ : (LatticeLink (ι → ZMod (n * N)) ι → ℂ) × (LatticeLink (ι → ZMod (n * N)) ι → ℂ)}
    (h : ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂) :
    -ζ ∈ connectionDomain n N M R θ θ₁ θ₂ θ₃ t₁ t₂ := by
  obtain ⟨⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, hA⟩, ⟨c₁, h₇, c₂, h₈, hC⟩⟩ := h
  exact ⟨⟨a₁, h₁, a₂, h₂, a₃, h₃, b₁, h₄, b₂, h₅, b₃, h₆, IsSplitGaugeRegular.neg hA⟩,
    ⟨c₁, h₇, c₂, h₈, by simpa using hC.smul (-1)⟩⟩

end NegDomain

/-! ### The normalized contraction and the local gauge requirement -/

section Contraction

variable {s : Type*} [Fintype s] {n L M Nu Nc : ℕ} [NeZero n] [NeZero L] [NeZero M] [NeZero Nu]
  [NeZero Nc] [LinearOrder (ActivityLeg (n * (L * Nu)) (n * M) s)]
  [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)]

/-- **The normalized contraction at the chamber generators** ([RN1, prop:rg-activity-contraction]:
`𝓔 ↦ 𝓛 (R𝓔)^{nat}`): the normalized remainder `R` at the zero connection (extraction signs `σ`,
weight `ν`) on the small polymers `d_M(X) ≤ L` of `𝒳`, the shortest-chain adjustment there (chain
images `chamberChainImg` at the charge `e` and Hölder exponent `α`), and the reblocking `𝓛` by
the classes `X / L`, the block scaling `chamberLegScaling` and the connection scaling. It is the
family bounded in `activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le`. -/
def chamberContraction (hMN : M * Nc = Nu) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    (𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)) :
    Finset (Fin 3 → ZMod Nc) → (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L * n * Nu) (L * n * M) s ×ₗ Fin 2 → ℂ) :=
  reblockFamily 𝒳 (fun X ↦ X.image (torusCoarse L Nc))
    (chamberLegScaling (show n * (L * Nu) = L * n * Nu by ring)
      (show n * M ≤ L * n * M from Nat.mul_le_mul_right M
        (Nat.le_mul_of_pos_left n (NeZero.pos L))) L α)
    (connectionScale L n Nu)
    (adjustFamily (fun S ↦ S.card = 2 ∧ ∀ g ∈ S, (ofLex g).1.isRight = false)
      (𝒳.filter (fun X ↦ size (L * Nc) X ≤ L))
      (fun X ζ ↦ chamberChainImg (show n * M * (L * Nc) = n * (L * Nu) by rw [← hMN]; ring)
        n e α σ X ζ)
      (remainderFamily (fun v : ChamberSite (n * (L * Nu)) ↦ cubeIndex (n * M) (L * Nc) v.1)
        (fun a ↦ toLex (Sum.inl a, 0)) (fun a ↦ toLex (Sum.inl a, 1))
        (𝒳.filter (fun X ↦ size (L * Nc) X ≤ L)) ν σ 0 𝓔))

/-- **The fine representative of a coarse real gauge** ([RN1, proof of
prop:rg-activity-contraction]): `λ ↦ λ_L = L^{1/2} λ`, read on the fine torus through `siteCast`. -/
def gaugeScale (L n N' : ℕ) :
    ((Fin 3 → ZMod (L * n * N')) → ℝ) →+ ((Fin 3 → ZMod (n * (L * N'))) → ℝ) where
  toFun lam := ((L : ℝ) ^ (1 / 2 : ℝ)) • (lam ∘ (siteCast (by ring)).symm)
  map_zero' := by
    funext x
    simp
  map_add' a b := by
    funext x
    simp [mul_add]

omit [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The local gauge requirement along the contraction, at any radii `R ≤ R'`**: if `𝓔` is gauge
covariant at the charge `e` on the bonds within `R` steps of its polymers on `dom`, and the
connection scaling maps `dom'` into `dom` (`connectionScale_mem`, RN1
eq:rg-scaled-domain-inclusion), then `𝓛 (R𝓔)^{nat}` is gauge covariant at the charge
`e_{k+1} = L^{1/2} e` on the bonds within `R'` steps of its polymers on `dom'`; `K ≥ 5` for the
chain pairs. RN1's requirement is `R = n`, `R' = L n`
(`isGaugeCovariant_chamberContraction_unit`). -/
theorem isGaugeCovariant_chamberContraction (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc) {R R' : ℕ}
    (hR : R ≤ R') (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R (cubeIndex (n * M) (L * Nc))) dom 𝓔) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks R' (cubeIndex (L * n * M) Nc)) dom'
      (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  have h : L * n * Nu = n * (L * Nu) := by ring
  have hn (X : Finset (Fin 3 → ZMod (L * Nc)))
      {l : LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3)}
      (hl : l ∈ nearLinks R (cubeIndex (n * M) (L * Nc)) X) :
      (LatticeLink.congr (siteCast h) (Equiv.refl (Fin 3))).symm l ∈
        nearLinks R' (cubeIndex (L * n * M) Nc) (X.image (torusCoarse L Nc)) :=
    nearLinks_mono hR _ _ (linkCongr_symm_mem_nearLinks hMN h hl)
  refine IsGaugeCovariant.reblockFamily ((hG.remainderFamily Prod.fst (fun _ ↦ ⟨rfl, rfl⟩)
    (fun _ ↦ ⟨rfl, rfl⟩) _ ν σ 0).adjustFamily _ fun X _ lam lam' p _ p₁ _ h₁ h₂ g ↦
      gaugeSubst_chamberChainImg R hK hT n e α σ lam lam' h₁ h₂ g) 𝒳 _ _ hdom (gaugeScale L n Nu)
    (fun X _ lam lam' p p₁ h₁ h₂ ↦ ⟨fun l hl ↦ connectionScale_gradient p p₁ lam l
      (h₁ _ (hn X hl)), fun l hl ↦ connectionScale_gradient
        (p.2, p.1) (p₁.2, p₁.1) lam' l (h₂ _ (hn X hl))⟩)
    fun lam ↦ chamberLegScaling_comp_gaugeSubst _ h _ L α e _ lam

omit [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **The local gauge requirement of `K_{k+1}^{x,ℂ}`** ([RN1, prop:rg-activity-contraction], the
gauge part of `K_k^{x,ℂ} → K_{k+1}^{x,ℂ}`; RNM1.tex:515–522, :1716–1719): if `𝓔` is gauge
covariant at the charge `e` on RN1's bonds at distance at most one from its polymers (`R = n`
steps at mesh `1/n`) on `dom`, and the connection scaling maps `dom'` into `dom`, then
`𝓛 (R𝓔)^{nat}` is gauge covariant at `e_{k+1} = L^{1/2} e` on the bonds at distance at most one
at the next level (`L n` steps at mesh `1/(L n)`) on `dom'`. -/
theorem isGaugeCovariant_chamberContraction_unit (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc)
    (e α ν : ℝ) (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {dom : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {dom' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hdom : ∀ ζ ∈ dom', connectionScale L n Nu ζ ∈ dom)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (hG : IsGaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc))) dom 𝓔) :
    IsGaugeCovariant (Pi.single · 1) ((L : ℝ) ^ (1 / 2 : ℝ) * e) (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks (L * n) (cubeIndex (L * n * M) Nc)) dom'
      (chamberContraction hMN e α ν σ 𝒳 𝓔) :=
  isGaugeCovariant_chamberContraction hMN hK (Nat.le_mul_of_pos_left n (NeZero.pos L)) e α ν σ
    𝒳 hdom hG

omit [NeZero M] in
/-- **`𝓛 (R𝓔)^{nat}` is analytic** ([RN1, proof of prop:rg-activity-contraction]: its kernels are
finite sums of holomorphic fine kernels composed with the complex linear connection scaling) on
any `U'` that the connection scaling maps into the analyticity domain `U` of `𝓔`. -/
theorem isAnalyticOn_chamberContraction (hMN : M * Nc = Nu) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {U' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hU : Set.MapsTo (connectionScale L n Nu) U' U)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : IsAnalyticOn U 𝓔) :
    IsAnalyticOn U' (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  unfold chamberContraction
  exact isAnalyticOn_reblockFamily _ _ _ (differentiable_connectionScale L n Nu).differentiableOn
    hU (isAnalyticOn_adjustFamily _ (isAnalyticOn_remainderFamily h𝓔)
      fun X _ g g' ↦ differentiableOn_chamberChainImg_apply _ n e α σ X U g g')

/-- **`𝓛 (R𝓔)^{nat}` is local** ([RN1, after eq:rg-reblocking-definition]): if every `𝓔(X)` lies
in the algebra of the legs admissible for `X`, every `𝓛 (R𝓔)^{nat}(Y)` lies in the algebra of the
legs admissible for `Y`; `K ≥ 5` for the chain pairs. -/
theorem isLocal_chamberContraction (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : IsLocal (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M)
      (L * Nc)) 𝓔) :
    IsLocal (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
      (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  unfold chamberContraction
  refine isLocal_reblockFamily _ _ _ _ (fun X _ g hg j hj ↦ ?_)
    (isLocal_adjustFamily _ (isLocal_remainderFamily (fun X _ x hx β ↦
      ⟨(toLex_inl_mem_activityLegs_iff _ X (x, β) 0).2 hx,
        (toLex_inl_mem_activityLegs_iff _ X (x, β) 1).2 hx⟩) h𝓔)
      fun X _ ζ g hg g' h ↦ mem_activityLegs_of_chamberChainImg_apply_ne_zero hK hT _ n e α σ X ζ
        hg h)
  rw [eq_of_chamberLegScaling_single_ne_zero _ _ _ _ hj]
  exact scaleLeg_mem_activityLegs hMN _ _ hg

omit [LinearOrder (ActivityLeg (L * n * Nu) (L * n * M) s)] in
/-- **`𝓛 (R𝓔)^{nat}` reads the connections only on the bonds meeting its polymer** ([RN1, proof of
prop:rg-activity-contraction]: the remainder subtracts a connection-independent element, the chain
images read the six-path links of the chain pairs, and every fine bond meeting `X` scales to a bond
meeting `X / L`); `K ≥ 5` for the chain pairs. -/
theorem isReadLocal_chamberContraction (hMN : M * Nc = Nu) (hK : 5 ≤ L * Nc) (e α ν : ℝ)
    (σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ)
    (𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc))))
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : IsReadLocal (AgreeOnMeets (cubeIndex (n * M) (L * Nc))) 𝓔) :
    IsReadLocal (AgreeOnMeets (cubeIndex (L * n * M) Nc)) (chamberContraction hMN e α ν σ 𝒳 𝓔) := by
  have hT : n * M * (L * Nc) = n * (L * Nu) := by rw [← hMN]; ring
  unfold chamberContraction
  exact isReadLocal_reblockFamily _ _ _ (fun X _ ζ ζ' h ↦ agreeOnMeets_connectionScale hMN h)
    (isReadLocal_adjustFamily _ (isReadLocal_remainderFamily h𝓔)
      fun X _ ζ ζ' h ↦ chamberChainImg_congr hK hT n e α σ h)

/-- **The activity-space clause of [RN1, prop:rg-activity-contraction]** at the chamber
generators: under RN1's hypotheses (those of
`activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le`), the map
`𝓔 ↦ 𝓛 (R𝓔)^{nat}` takes a family of the activity space at level `k` (analytic on `U`, local in the
legs `activityLegs`, of finite norm on the domain, reading the bonds meeting its polymer)
that is gauge covariant on the bonds near its polymers and charge conjugate for `Cg = map cg`
into the activity space at level `k + 1` (weights at `e_{k+1} = L^{1/2} e`, analytic on any `U'`
that the connection scaling maps into `U`).

The other clauses of the proposition are separate theorems: gauge
`isGaugeCovariant_chamberContraction_unit`, charge conjugation
`isChargeConjugate_chamberContraction` (every monomial `𝖢`, including RN1's `iγ₂`), balance
`repr_chamberContraction_eq_zero_of_card_ne`, real subspace `isRealFamily_chamberContraction`
(`NormalizedCharge`), lattice covariance
`isLatticeCovariant_chamberContraction_polymerLiftSign_connected` (`ChamberLatticeSign`). -/
theorem chamberContraction_mem_activitySpace (hn : Odd n)
    {ε α e : ℝ} (hε : 0 < ε) (hεbar : ε ≤ 1 / 200) (hα : 1 - ε < α) (hα1 : α < 1)
    (hL : 2400 ≤ (L : ℝ) ^ ((1 : ℝ) / 8 - 3 / 400)) (he : 0 < e) (he4 : e ^ ε ≤ 1 / 4)
    (h160 : 160 * (L : ℝ) ^ (1 + 3 * ε / 2) * M * e ^ ε ≤ 1)
    (h9 : 9 * M * (L : ℝ) ^ ε * e ^ (2 * ε) ≤ 1)
    (h90 : 90 * sizeConst * L * M * e ^ ε ≤ 1) (hMN : M * Nc = Nu)
    (hN : 13 * L ^ 2 * M ≤ L * Nu) {R₀ R' : ℝ} (hR₀ : 4 * L * M + 7 ≤ R₀)
    (hR₀N : 2 * ((M / 2 : ℕ) + R₀ + 1) ≤ ((L * Nu : ℕ) : ℝ))
    (hR' : ((M / 2 : ℕ) + R₀) / L + 1 ≤ R') (hNu : 2 * (((M / 2 : ℕ) + R₀) / L + 1) ≤ Nu)
    {𝒳 : Finset (Finset (Fin 3 → ZMod (L * Nc)))}
    (h𝒳 : ∀ X ∈ 𝒳, ((cubeWallGraph (Fin 3) (ZMod (L * Nc))).induce
      (X : Set (Fin 3 → ZMod (L * Nc)))).Connected)
    {κ : ℝ} (hκ : 7 * decay₀ + 7 ≤ κ) (hLκ : κ ≤ L * (κ - 6 * decay₀ - 4) - 1) {ν : ℝ}
    (hν : 0 < ν) {σ : Finset (Fin 3 → ZMod (L * Nc)) → ChamberSite (n * (L * Nu)) → ℂ}
    (hσ : ∀ X v, σ X v = 1 ∨ σ X v = -1)
    {U : Set ((LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ))}
    {U' : Set ((LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L * n * Nu)) (Fin 3) → ℂ))}
    (hU : Set.MapsTo (connectionScale L n Nu) U' U)
    {𝓔 : Finset (Fin 3 → ZMod (L * Nc)) → (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (n * (L * Nu))) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)}
    (h𝓔 : 𝓔 ∈ activitySpace (fun g ↦ (activityLegWeight (e ^ (-1 / 4 : ℝ))
        (e ^ (-1 / 4 + ε)) (ofLex g).1).toNNReal) κ (size (L * Nc)) U
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (n * (L * Nu)))).compLeft (Fin 3)) (n * M) (L * Nc))
      (AgreeOnMeets (cubeIndex (n * M) (L * Nc))))
    (hDU : connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
      (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) ⊆ U)
    (hG : 𝓔 ∈ gaugeCovariant (Pi.single · 1) e (fun g ↦ barSign (ofLex g).2)
      (fun g ↦ legSite (ofLex g).1) (nearLinks n (cubeIndex (n * M) (L * Nc)))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))))
    (cg : (ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ) →ₗ[ℂ]
      ActivityLeg (n * (L * Nu)) (n * M) s ×ₗ Fin 2 → ℂ)
    (hCg : IsChargeConjugate cg (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε))
        (e ^ (-3 / 4 + 2 * ε)) (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔) :
    chamberContraction hMN e α ν σ 𝒳 𝓔 ∈ activitySpace (fun j ↦ (activityLegWeight
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) (ofLex j).1).toNNReal) κ (size Nc) U'
      (connectionDomain (L * n) Nu M R' α (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-3 / 4 + 3 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 2 * ε))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 + 3 * ε)))
      (activityLegs ((Int.castAddHom (ZMod (L * n * Nu))).compLeft (Fin 3)) (L * n * M) Nc)
      (AgreeOnMeets (cubeIndex (L * n * M) Nc)) := by
  have hK : 5 ≤ L * Nc := by
    have h' : L * M * (13 * L) ≤ L * M * Nc := by
      calc L * M * (13 * L) = 13 * L ^ 2 * M := by ring
        _ ≤ L * Nu := hN
        _ = L * M * Nc := by rw [← hMN]; ring
    have h13 := Nat.le_of_mul_le_mul_left h' (Nat.mul_pos (NeZero.pos L) (NeZero.pos M))
    have hNc := Nat.le_mul_of_pos_left Nc (NeZero.pos L)
    have := NeZero.one_le (n := L)
    omega
  have hw : ∀ (c : ℝ), 0 < c → ∀ ξ : ActivityLeg (n * (L * Nu)) (n * M) s,
      ((activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (c ^ (-1 / 4 : ℝ)) (c ^ (-1 / 4 + ε)) ξ := fun c hc ξ ↦
    Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hc _).le
      (Real.rpow_pos_of_pos hc _).le _)
  have hw' : ∀ ξ : ActivityLeg (L * n * Nu) (L * n * M) s,
      ((activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
        (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) ξ).toNNReal : ℝ) =
        activityLegWeight (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 : ℝ))
          (((L : ℝ) ^ (1 / 2 : ℝ) * e) ^ (-1 / 4 + ε)) ξ := fun ξ ↦ by
    have hc : 0 < (L : ℝ) ^ (1 / 2 : ℝ) * e :=
      mul_pos (Real.rpow_pos_of_pos (by exact_mod_cast NeZero.pos L) _) he
    exact Real.coe_toNNReal _ (activityLegWeight_nonneg (Real.rpow_pos_of_pos hc _).le
      (Real.rpow_pos_of_pos hc _).le _)
  have hfin : activityNorm (fun g ↦ activityLegWeight (e ^ (-1 / 4 : ℝ)) (e ^ (-1 / 4 + ε))
      (ofLex g).1) κ (size (L * Nc))
      (connectionDomain n (L * Nu) M R₀ α (e ^ (-3 / 4 + ε)) (e ^ (-3 / 4 + 2 * ε))
        (e ^ (-3 / 4 + 3 * ε)) (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε))) 𝓔 < ⊤ := by
    simpa only [hw e he] using h𝓔.2.1
  have hB := activityNorm_reblockFamily_adjustFamily_remainderFamily_chamber_le hn hε hεbar hα
    hα1 hL he he4 h160 h9 h90 hMN hN hR₀ hR₀N hR' hNu h𝒳 hκ hLκ hν hσ h𝓔 hDU hG
    ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hfin.ne).ge cg fun X _ ζ hζ ↦ by
      rw [← hCg X (-ζ) (neg_mem_connectionDomain hζ), neg_neg]
  refine ⟨⟨isAnalyticOn_chamberContraction hMN e α ν σ 𝒳 hU h𝓔.1.1,
    isLocal_chamberContraction hMN hK e α ν σ 𝒳 h𝓔.1.2⟩, ?_,
    isReadLocal_chamberContraction hMN hK e α ν σ 𝒳 h𝓔.2.2⟩
  simp only [hw']
  exact hB.trans_lt ENNReal.ofReal_lt_top

end Contraction

end AbelianGauge.Extraction
