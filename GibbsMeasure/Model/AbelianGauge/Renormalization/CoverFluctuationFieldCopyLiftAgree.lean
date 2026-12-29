/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.CoverShiftRowsCopyLiftAgree
public import GibbsMeasure.Model.AbelianGauge.Renormalization.WeakenedCovarianceSignedRows

/-!
# The columns of `W_k^# = H_k^# Γ_k` along the common lift

QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13270 at `k ≥ 1` ("The supported-row
lemma identifies `H_k, H̄_k, Γ_k` at all rows used by ordinary fields and admissible pair
endpoints ... The same rows at `B_i(0)` identify `W_k^#`"): the product `H_k(s'', B) Γ_k(s'', B)`
of the two tori at every row and column, up to the signs of the copies, and the entries of the
evaluation matrix `evalMatrix (H_k Γ_k) δ_{U_B}` (the nonzero block of `weakenedFluctuationField`)
along the reduced covering legs, at the seam connections `B_i = F_i + A_χ` of seam-free
connections whose lifts agree near `Ỹ`. The barred field `W̄_k^# = H̄_k^#` is
`copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree`
(`Renormalization/CoverShiftRowsCopyLiftAgree`).

* **`Extraction.weakenedMeanField_mul_weakenedCovariance_apply_eq_copySign_mul_of_agree`**:
  `(H₂ Γ₂)(r, e) = σ(r) σ_u(e) (H₁ Γ₁)(pr r, pr e)` at every row and column
  (`Matrix.mul_apply_eq_signs_mul_of_rows` with
  `weakenedCovariance_apply_eq_signs_mul_of_cover_of_row`).
* the entries of `H^# Γ` along the reduced covering legs
  (`copySign_mul_evalMatrix_holderQuotient_coverLegProj`), named
  `copySign_mul_evalMatrix_weakenedMeanField_mul_weakenedCovariance_coverLegProj_of_agree`.

NOT HERE, said first: the premise `hW` of `map_chamberFiniteActivity_copyLift_seam` (the column
identity of the pair `(W_k^#, W̄_k^#)` under the signed generator maps and its reduction to these
entries, on the pattern of `levelZeroShift_copyLift_of_columns`) is owed. No analytic premise.
Nothing here is a claim about a mass gap.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix AffineSignedPerm EuclideanSpace Localization
open scoped Kronecker NNReal

universe v

namespace AbelianGauge.Extraction

open OddCover Polymer

variable {s : Type*} [DecidableEq s] [Fintype s] (γ : Fin (2 + 1) → Matrix s s ℂ)
  (w : Fin (2 + 2) → ℝ) (ρ : ℝ)

/-- HYPOTHESES, said first: those of `weakenedMeanField_apply_eq_copySign_mul_of_agree` (the
sizes, the common lift with the sites over the cubes of `Ỹ` in `B`, `P̃ ⊆ Ỹ`, the seam-free
connections with equal lifts on the links based at the sites over `P̃`, the parameters vanishing
off the reductions of `P̃` and agreeing along the lift); `c'` the coarse penalty parameter. No
analytic premise.
**The product `H_k Γ_k` of the top torus is the signed pullback of that of the smaller torus, at
every row and column** (QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13270 at
`k ≥ 1`): `(H₂(t₂) Γ₂(t₂))(r, e) = σ(r) σ_u(e) (H₁(t₁) Γ₁(t₁))(pr r, pr e)`, `σ = copySign` of the
copy of `B`, `σ_u = copySign` of the copy of `B_u`. The rows of `H` are
`weakenedMeanField_apply_eq_copySign_mul_of_agree`; a unit label at which a row of `H₁` is not
zero lies over `P̃` (`exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero`), where the row of
`Γ` is the signed pullback at every column
(`weakenedCovariance_apply_eq_signs_mul_of_cover_of_row`); the sum over the unit labels of the
top torus is the sum over those of the smaller torus
(`Matrix.mul_apply_eq_signs_mul_of_rows`: the reduction is injective on the copy of `B_u`). -/
theorem weakenedMeanField_mul_weakenedCovariance_apply_eq_copySign_mul_of_agree
    {L k N₁ N₂ J K₁ K₂ sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (M q : ℝ) (hq : q ≠ 0) (a b' c' : ℝ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hF : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), latticeCoarse sc l.site ∈ Pt → F₁ (linkLatticeProj
        (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ Pt, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) :
    ∀ (r : ChamberSite (L ^ k * N₂) × s) (e : (Fin 3 → ZMod N₂) × s), (weakenedMeanField γ w ρ
        (ZMod.torusCast (L ^ k * N₂)) L (L ^ k) (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours
        π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a
        b' (expLinkC q fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k *
        N₂)) L k ZMod.torusLift) fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c)) t₂ * weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k
        * N₂)) L (L ^ k) (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours π₂ (expPhaseC q
        (coarseTransportMap (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ + chamberSeamField (L
        ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' c' (expLinkC q
        fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k *
        N₂)) L k ZMod.torusLift) fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c)) t₂) r e = copySign (L ^ k * N₁) (L ^ k * N₂) B r.1.1
        * copySign N₁ N₂ Bu e.1 * (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₁)) L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) t₁
        * weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k) (torusBlockIndex (L ^ k)
        N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁))
        L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c))) a b' c' (expLinkC q fun c ↦ (F₁ + chamberSeamField
        (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        t₁) ((torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) r.1.1, r.1.2), r.2) (torusReduce
        (Fin 3) hN e.1, e.2) := by
  have hA := weakenedMeanField_apply_eq_copySign_mul_of_agree γ w ρ hN hJ hN₂ hK₁ hK₂ hdvd hodd hN3
      hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ M q hq a b' hBu hB hBY hBBu hPt hYt F₁ F₂ hF ht₁ ht₂ ht
  have hT : L ^ k * N₂ = J * (L ^ k * N₁) := by rw [hN₂]; ring
  have hK : K₂ = J * K₁ :=
    Nat.eq_of_mul_eq_mul_left (NeZero.pos sc) (by rw [hK₂, hT, ← hK₁]; ring)
  have hX₁ : ∀ c ∈ Pt, ∀ c' ∈ Pt, ∀ ν, |c ν - c' ν| + 2 ≤ (K₁ : ℤ) := fun c hc c' hc' ν ↦ hYt c (hPt
      hc) c' (hPt hc') ν
  have hK₁₂ : (K₁ : ℤ) ≤ K₂ := by
    have h : K₁ ≤ K₂ := by rw [hK]; exact Nat.le_mul_of_pos_left K₁ (NeZero.pos J)
    exact_mod_cast h
  have hX₂ : ∀ c ∈ Pt, ∀ c' ∈ Pt, ∀ ν, |c ν - c' ν| + 2 ≤ (K₂ : ℤ) := fun c hc c' hc' ν ↦ (hX₁ c hc
      c' hc' ν).trans hK₁₂
  have htc : ∀ (N : ℕ) (x : Fin 3 → ℤ), ZMod.torusCast N x = latticeProj N x := fun N x ↦ by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  have himg : ∀ K : ℕ, Pt.image (latticeProj K) = Pt.image (ZMod.torusCast K) := fun K ↦
      Finset.image_congr fun x _ ↦ (htc K x).symm
  have hcube₁ : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt → cubeIndex sc K₁ (ZMod.torusCast (L
      ^ k * N₁) x) ∈ Pt.image (latticeProj K₁) := fun x hx ↦ by
    rw [htc, cubeIndex_latticeProj hK₁]
    exact mem_image_of_mem _ hx
  have hcube₂ : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt → cubeIndex sc K₂ (ZMod.torusCast (L
      ^ k * N₂) x) ∈ Pt.image (latticeProj K₂) := fun x hx ↦ by
    rw [htc, cubeIndex_latticeProj hK₂]
    exact mem_image_of_mem _ hx
  have hqc : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hq
  have hχ : ∀ ν : Fin 3, Complex.exp (Complex.I * q * ((fun _ : Set.powersetCard (Fin 3) 1 ↦ Real.pi
      / q) (Set.powersetCard.ofSingleton ν) : ℝ)) = -1 := fun ν ↦ by
    have h : Complex.I * (q : ℂ) * ((Real.pi / q : ℝ) : ℂ) = Real.pi * Complex.I := by
      push_cast
      field_simp
    rw [h, Complex.exp_pi_mul_I]
  have hβ₁ : IsTorusBlocks (L ^ k) (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₁) :=
      isTorusBlocks_torusCoarse (L ^ k) N₁
  have hβ₂ : IsTorusBlocks (L ^ k) (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₂) :=
      isTorusBlocks_torusCoarse (L ^ k) N₂
  have hs₁ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₁) := surjective_torusCoarse (L
      ^ k) N₁
  have hs₂ : Surjective (torusBlockIndex (ι := Fin (2 + 1)) (L ^ k) N₂) := surjective_torusCoarse (L
      ^ k) N₂
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hmemB : ∀ x : Fin 3 → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt → x ∈ B := fun x hx ↦ hBY x (hPt hx)
  have hFtop : ∀ (x : Fin 3 → ZMod (L ^ k * N₂)) (μ : Fin 3), cubeIndex sc K₂ x ∈ Pt.image
      (latticeProj K₂) → F₂ ⟨x, μ⟩ = F₁ ⟨torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) x, μ⟩ :=
      fun x μ hx ↦ by
    obtain ⟨y, hy, hyx⟩ := mem_image.1 hx
    obtain ⟨z, hz, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₂ hyx.symm
    rw [torusReduce_latticeProj]
    exact (hF ⟨z, μ⟩ (hz.symm ▸ hy : latticeCoarse sc z ∈ Pt)).symm
  have hN3₂ : 3 * sc + L * L ^ k ≤ L ^ k * N₂ := hN3.trans (Nat.mul_le_mul_left (L ^ k)
      (Nat.le_of_dvd (NeZero.pos N₂) hN))
  rw [himg K₁] at ht₁
  rw [himg K₂] at ht₂
  have hoffu : ∀ c, copySign N₁ N₂ Bu c ≠ 0 → (∃ x : Fin (2 + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt
      ∧ torusBlockIndex (L ^ k) N₁ (ZMod.torusCast (L ^ k * N₁) x) = torusReduce (Fin 3) hN c) → ∃ x
      : Fin (2 + 1) → ℤ, (fun ν ↦ x ν / (sc : ℤ)) ∈ Pt ∧ torusBlockIndex (L ^ k) N₂ (ZMod.torusCast
      (L ^ k * N₂) x) = c := fun c hc h ↦ by
    obtain ⟨x, hx, hxc⟩ := h
    obtain ⟨v, hvc, hv⟩ := exists_cubeIndex_mem_of_copySign_ne_zero hN hK₁ hK₂ hBu hBY hBBu hPt hc
        ⟨_, hxc, hcube₁ x hx⟩
    obtain ⟨y, hy, hyv⟩ := mem_image.1 hv
    obtain ⟨z, rfl, rfl⟩ := exists_latticeCoarse_eq_of_cubeIndex hK₂ hyv.symm
    exact ⟨z, hy, by rw [htc]; exact hvc⟩
  intro r e
  refine Matrix.mul_apply_eq_signs_mul_of_rows (pr := fun r : ChamberSite (L ^ k * N₂) × s ↦
      ((torusReduce (Fin 3) (mul_dvd_mul_left (L ^ k) hN) r.1.1, r.1.2), r.2)) (bp := torusReduce
      (Fin 3) hN) (σs := fun r : ChamberSite (L ^ k * N₂) × s ↦ copySign (L ^ k * N₁) (L ^ k * N₂) B
      r.1.1) (σu := copySign N₁ N₂ Bu) hA.1 (fun r e'' e hz h0 ↦ ?_) (fun c hc ↦ copySign_mul_self
      (mem_of_copySign_ne_zero hc)) (fun c c' hc hc' h ↦ ?_) (fun r f hf ↦ ?_) r e
  · obtain ⟨x', hx', hx'e⟩ := (exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hK₁ _ M
      Γ π₁ _ a b' _ _ ht₁ hz).2
    obtain ⟨x, hx, hxe⟩ := hoffu e''.1 h0 ⟨x', hx', hx'e⟩
    obtain ⟨e1, α⟩ := e''
    dsimp only at hxe ⊢
    subst hxe
    have hb : torusReduce (Fin 3) hN (torusBlockIndex (L ^ k) N₂ (ZMod.torusCast (L ^ k * N₂) x)) =
        torusBlockIndex (L ^ k) N₁ (ZMod.torusCast (L ^ k * N₁) x) := by
      rw [← torusBlockIndex_torusReduce hN, torusReduce_torusCast]
    rw [hb]
    refine weakenedCovariance_apply_eq_signs_mul_of_cover_of_row (n := 2) γ w ρ hK₁ hK₂
        (mul_dvd_mul_left (L ^ k) hN) hdvd hodd hsc hN3 hN3₂ hβ₁ hβ₂ hs₁ hs₂ hπ₁ hπ₂ M Γ a b' c' hX₁
        hX₂ (fun x hx μ ↦ ?_) (fun x hx σ ↦ ?_) (fun x hx ↦ ?_) ht₁ ht₂ (fun p hp ↦ ?_) (bp :=
        torusReduce (Fin 3) hN) (fun y ↦ torusBlockIndex_torusReduce hN y) (σu := copySign N₁ N₂ Bu)
        (fun x hx ↦ ?_) hoffu hx α e
    · have h := expLinkC_add_chamberSeamField_signedPullback_apply_of_eq (q := q) (αχ := fun _ ↦
        Real.pi / q) hT (mul_dvd_mul_left (L ^ k) hN) hJ hχ F₁ F₂ (hFtop (ZMod.torusCast (L ^ k *
        N₂) x) μ (hcube₂ x hx))
      rw [torusReduce_torusCast] at h
      exact h
    · have h := expPhaseC_nestedPhaseMap_add_chamberSeamField_eq_of_agree hN₂ hN hL ((dvd_mul_left
        (L ^ k) L).trans hdvd) q (fun _ ↦ Real.pi / q) F₁ F₂ hFtop (ZMod.torusCast (L ^ k * N₂) x,
        σ) (hcube₂ x hx)
      dsimp only at h
      rw [torusReduce_torusCast] at h
      exact h
    · have h := expPhaseC_coarseTransportMap_add_chamberSeamField_eq_of_agree hN hLN₁ hLN₂ hdvd q
        (fun _ ↦ Real.pi / q) F₁ F₂ hπ₂ hFtop (torusBlockIndex (L ^ k) N₂ (ZMod.torusCast (L ^ k *
        N₂) x)) (ZMod.torusCast (L ^ k * N₂) x) rfl (hcube₂ x hx)
      rw [← torusBlockIndex_torusReduce hN, torusReduce_torusCast] at h
      exact h
    · rw [htc, htc]
      exact ht p hp
    · exact copySign_torusBlockIndex_eq_of_cubeIndex_mem hJ hN₂ hK₂ hBu hBY hBBu hPt (hcube₂ x hx)
  · obtain ⟨b, hb, rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hc)
    obtain ⟨b₂, hb₂, rfl⟩ := mem_image.1 (mem_of_copySign_ne_zero hc')
    rw [torusReduce_latticeProj, torusReduce_latticeProj] at h
    rw [hBu (mem_coe.2 hb) (mem_coe.2 hb₂) h]
  · obtain ⟨x', hx', hx'f⟩ := (exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hK₁ _ M
      Γ π₁ _ a b' _ _ ht₁ hf).2
    refine ⟨torusBlockIndex (L ^ k) N₂ (ZMod.torusCast (L ^ k * N₂) x'), ?_, ?_⟩
    · rw [copySign_torusBlockIndex_eq_of_cubeIndex_mem hJ hN₂ hK₂ hBu hBY hBBu hPt (hcube₂ x' hx')]
      exact pow_ne_zero _ (by norm_num)
    · rw [← torusBlockIndex_torusReduce hN, torusReduce_torusCast]
      exact hx'f

/-- HYPOTHESES, said first: those of
`copySign_mul_evalMatrix_weakenedMeanField_coverLegProj_of_agree` (`B` over the cubes at distance
at most one from `Ỹ`, the seam-free connections with equal lifts on the links based within one
cube of `Ỹ`); `c'` the coarse penalty parameter. No analytic premise.
**The entries of the evaluation matrix `H^# Γ` of the two tori along the reduced covering legs**
(QED3.tex 31a47c5, proof of thm:rgcov-step-comparison l.13259–13270 at `k ≥ 1`: "The same rows at
`B_i(0)` identify `W_k^#`"): for every unit label `u` of the top torus and every covering leg over
`B`, `σ_u(u) (H^# Γ)₁(pr u, λ₁ g) = σ(λ₂ g) (H^# Γ)₂(u, λ₂ g)`: the entries of the nonzero block of
`weakenedFluctuationField` (`W_k^# = H_k^# Γ_k`). The rows are
`weakenedMeanField_mul_weakenedCovariance_apply_eq_copySign_mul_of_agree`; a covering pair whose
second row of `H Γ` is not zero has a nonzero entry of `H` in that row, so its second site lies
over `P̃` and the transports differ by the signs of the copy
(`copySign_mul_evalMatrix_holderQuotient_coverLegProj`). -/
theorem copySign_mul_evalMatrix_weakenedMeanField_mul_weakenedCovariance_coverLegProj_of_agree
    {L k N₁ N₂ J K₁ K₂ sc : ℕ} [NeZero L] [NeZero N₁] [NeZero N₂] [NeZero J] [NeZero K₁] [NeZero K₂]
    [NeZero sc] {Bc₁ Bc₂ : Type v} [DecidableEq Bc₁] [Finite Bc₁] [DecidableEq Bc₂] [Finite Bc₂]
    (hN : N₁ ∣ N₂) (hJ : Odd J) (hN₂ : N₂ = J * N₁) (hK₁ : sc * K₁ = L ^ k * N₁)
    (hK₂ : sc * K₂ = L ^ k * N₂) (hdvd : L * L ^ k ∣ sc) (hodd : Odd (sc / (L * L ^ k)))
    (hN3 : 3 * sc + L * L ^ k ≤ L ^ k * N₁) (hsc : 4 * (L * L ^ k) < sc) (hL : Odd L)
    (hLN₁ : L ∣ N₁) (hLN₂ : L ∣ N₂)
    (π₁ : (Fin 3 → ZMod N₁) → Bc₁) (π₂ : (Fin 3 → ZMod N₂) → Bc₂)
    (hπ₁ : IsTorusBlocks (L * L ^ k) (π₁ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₁))
    (hπ₂ : IsTorusBlocks (L * L ^ k) (π₂ ∘ torusBlockIndex (ι := Fin 3) (L ^ k) N₂))
    (Γ : Matrix s s ℂ) (M q : ℝ) (hq : q ≠ 0) (a b' c' α : ℝ)
    {Bu B Yt Pt : Finset (Fin 3 → ℤ)}
    (hBu : Set.InjOn (latticeProj N₁) (Bu : Set (Fin 3 → ℤ)))
    (hB : Set.InjOn (latticeProj (L ^ k * N₁)) (B : Set (Fin 3 → ℤ)))
    (hBY : ∀ z, ∀ y ∈ Yt, (∀ μ, |latticeCoarse sc z μ - y μ| ≤ 1) → z ∈ B)
    (hBBu : ∀ z ∈ B, latticeCoarse (L ^ k) z ∈ Bu) (hPt : Pt ⊆ Yt)
    (hYt : ∀ y ∈ Yt, ∀ y' ∈ Yt, ∀ μ, |y μ - y' μ| + 2 ≤ (K₁ : ℤ))
    (F₁ : LatticeLink (Fin 3 → ZMod (L ^ k * N₁)) (Fin 3) → ℂ)
    (F₂ : LatticeLink (Fin 3 → ZMod (L ^ k * N₂)) (Fin 3) → ℂ)
    (hF : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), (∃ y ∈ Yt, ∀ μ, |latticeCoarse sc l.site μ - y μ| ≤
        1) → F₁ (linkLatticeProj (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l))
    {t₁ : (Fin 3 → ZMod K₁) → ℂ} {t₂ : (Fin 3 → ZMod K₂) → ℂ}
    (ht₁ : ∀ a, a ∉ Pt.image (latticeProj K₁) → t₁ a = 0)
    (ht₂ : ∀ a, a ∉ Pt.image (latticeProj K₂) → t₂ a = 0)
    (ht : ∀ p ∈ Pt, t₁ (latticeProj K₁ p) = t₂ (latticeProj K₂ p)) :
    ∀ (u : (Fin 3 → ZMod N₂) × s) (lg : CoverLeg B sc s), copySign N₁ N₂ Bu u.1 * evalMatrix
        (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k) (torusBlockIndex (L ^ k)
        N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁))
        L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₁ + chamberSeamField (L ^
        k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) t₁
        * weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * N₁)) L (L ^ k) (torusBlockIndex (L ^ k)
        N₁) M sc Γ cubeNeighbours π₁ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₁))
        L k N₁) (fun c ↦ (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c))) a b' c' (expLinkC q fun c ↦ (F₁ + chamberSeamField
        (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₁)) L k ZMod.torusLift) fun c ↦ (F₁ +
        chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        t₁) (Matrix.holderQuotient (s := s) (fun x : HolderPair (L ^ k * N₁) sc ↦ x.1.1) (fun x ↦
        x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
        (fun x ↦ pairTransport q (F₁ + chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) x.1.1.1
        x.1.2.1)) (torusReduce (Fin 3) hN u.1, u.2) (coverLegProj hB lg) = copySign (L ^ k * N₁) (L
        ^ k * N₂) B (legSite (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN)
        hB) lg)) * evalMatrix (weakenedMeanField γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (L ^ k)
        (torusBlockIndex (L ^ k) N₂) M sc Γ cubeNeighbours π₂ (expPhaseC q (coarseTransportMap
        (ZMod.torusCast (L ^ k * N₂)) L k N₂) (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦
        Real.pi / q) (LatticeLink.equivCubicalCell.symm c))) a b' (expLinkC q fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        (expPhaseC q (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) t₂
        * weakenedCovariance γ w ρ (ZMod.torusCast (L ^ k * N₂)) L (L ^ k) (torusBlockIndex (L ^ k)
        N₂) M sc Γ cubeNeighbours π₂ (expPhaseC q (coarseTransportMap (ZMod.torusCast (L ^ k * N₂))
        L k N₂) (fun c ↦ (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q)
        (LatticeLink.equivCubicalCell.symm c))) a b' c' (expLinkC q fun c ↦ (F₂ + chamberSeamField
        (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c)) (expPhaseC q
        (nestedPhaseMap (ZMod.torusCast (L ^ k * N₂)) L k ZMod.torusLift) fun c ↦ (F₂ +
        chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (LatticeLink.equivCubicalCell.symm c))
        t₂) (Matrix.holderQuotient (s := s) (fun x : HolderPair (L ^ k * N₂) sc ↦ x.1.1) (fun x ↦
        x.1.2) (fun x ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
        (fun x ↦ pairTransport q (F₂ + chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) x.1.1.1
        x.1.2.1)) u (coverLegProj (injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB) lg) :=
        by
  have hsc0 : 0 < sc := NeZero.pos sc
  have h2 : 2 * sc < L ^ k * N₁ := lt_of_lt_of_le (by omega) ((Nat.le_add_right (3 * sc) (L * L ^
      k)).trans hN3)
  have hT₁₂ : L ^ k * N₁ ≤ L ^ k * N₂ := Nat.mul_le_mul_left (L ^ k) (Nat.le_of_dvd (NeZero.pos N₂)
      hN)
  have hB₂ := injOn_latticeProj_of_dvd (mul_dvd_mul_left (L ^ k) hN) hB
  have hBYw : ∀ z, latticeCoarse sc z ∈ Yt → z ∈ B := fun z hz ↦ hBY z _ hz fun μ ↦ by
    rw [sub_self, abs_zero]
    exact zero_le_one
  have hFw : ∀ l : LatticeLink (Fin 3 → ℤ) (Fin 3), latticeCoarse sc l.site ∈ Pt → F₁
      (linkLatticeProj (L ^ k * N₁) l) = F₂ (linkLatticeProj (L ^ k * N₂) l) := fun l hl ↦ hF l ⟨_,
      hPt hl, fun μ ↦ by rw [sub_self, abs_zero]; exact zero_le_one⟩
  have htc : ∀ (N : ℕ) (x : Fin 3 → ℤ), ZMod.torusCast N x = latticeProj N x := fun N x ↦ by
    funext μ
    simp only [ZMod.torusCast_apply, latticeProj]
  have ht₁' : ∀ a, a ∉ Pt.image (ZMod.torusCast K₁) → t₁ a = 0 := fun a ha ↦ ht₁ a (by rwa
      [Finset.image_congr fun x _ ↦ (htc K₁ x).symm])
  have hdz : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.1.1 : Fin 3 → ℤ) μ - (r.1.2.1 : Fin 3 →
      ℤ) μ| < ((L ^ k * N₁ : ℕ) : ℤ) := fun r μ ↦ by
    have h1 := r.2.2 μ
    have h3 : ((2 * sc : ℕ) : ℤ) < ((L ^ k * N₁ : ℕ) : ℤ) := by exact_mod_cast h2
    rw [Nat.cast_mul, Nat.cast_ofNat] at h3
    linarith
  have hdz₂ : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.1.1 : Fin 3 → ℤ) μ - (r.1.2.1 : Fin 3 →
      ℤ) μ| < ((L ^ k * N₂ : ℕ) : ℤ) := fun r μ ↦ (hdz r μ).trans_le (by exact_mod_cast hT₁₂)
  have hd : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.2.1 : Fin 3 → ℤ) μ - (r.1.1.1 : Fin 3 → ℤ)
      μ| < ((L ^ k * N₁ : ℕ) : ℤ) := fun r μ ↦ by
    rw [abs_sub_comm]
    exact hdz r μ
  have hd₂ : ∀ (r : CoverPair B sc) (μ : Fin 3), 2 * |(r.1.2.1 : Fin 3 → ℤ) μ - (r.1.1.1 : Fin 3 →
      ℤ) μ| < ((L ^ k * N₂ : ℕ) : ℤ) := fun r μ ↦ by
    rw [abs_sub_comm]
    exact hdz₂ r μ
  have hD : ∀ r : CoverPair B sc, (fun x : HolderPair (L ^ k * N₂) sc ↦ (max (ZMod.torusSupDist
      x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α) (coverPairProj hB₂ r) = (fun x : HolderPair
      (L ^ k * N₁) sc ↦ (max (ZMod.torusSupDist x.1.1.1 x.1.2.1 : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α)
      (coverPairProj hB r) := fun r ↦ by
    change (max (ZMod.torusSupDist (latticeProj (L ^ k * N₂) (r.1.1.1 : Fin 3 → ℤ)) (latticeProj (L
        ^ k * N₂) (r.1.2.1 : Fin 3 → ℤ)) : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α = (max (ZMod.torusSupDist
        (latticeProj (L ^ k * N₁) (r.1.1.1 : Fin 3 → ℤ)) (latticeProj (L ^ k * N₁) (r.1.2.1 : Fin 3
        → ℤ)) : ℝ) 1 / ((L ^ k : ℕ) : ℝ)) ^ α
    rw [torusSupDist_latticeProj (hdz₂ r), torusSupDist_latticeProj (hdz r)]
  have hUkey : ∀ r : CoverPair B sc, latticeCoarse sc (r.1.2.1 : Fin 3 → ℤ) ∈ Pt → copySign (L ^ k *
      N₁) (L ^ k * N₂) B (latticeProj (L ^ k * N₂) (r.1.1.1 : Fin 3 → ℤ)) * copySign (L ^ k * N₁) (L
      ^ k * N₂) B (latticeProj (L ^ k * N₂) (r.1.2.1 : Fin 3 → ℤ)) * pairTransport q (F₂ +
      chamberSeamField (L ^ k * N₂) fun _ ↦ Real.pi / q) (latticeProj (L ^ k * N₂) (r.1.1.1 : Fin 3
      → ℤ)) (latticeProj (L ^ k * N₂) (r.1.2.1 : Fin 3 → ℤ)) = pairTransport q (F₁ +
      chamberSeamField (L ^ k * N₁) fun _ ↦ Real.pi / q) (latticeProj (L ^ k * N₁) (r.1.1.1 : Fin 3
      → ℤ)) (latticeProj (L ^ k * N₁) (r.1.2.1 : Fin 3 → ℤ)) := fun r hP ↦
      copySign_mul_copySign_mul_pairTransport_add_chamberSeamField hq hB₂ F₁ F₂ r.1.1.1.2 r.1.2.1.2
      (hd r) (hd₂ r) fun w hw l hl ↦ hF l ⟨_, hPt hP,
      abs_latticeCoarse_site_sub_le_one_of_mem_pathLinks (M := sc) r.2.2 hw hl⟩
  have hover : ∀ (r : CoverPair B sc) (x₀ : Fin 3 → ℤ), (fun ν ↦ x₀ ν / (sc : ℤ)) ∈ Pt →
      ZMod.torusCast (L ^ k * N₁) x₀ = latticeProj (L ^ k * N₁) (r.1.2.1 : Fin 3 → ℤ) →
      latticeCoarse sc (r.1.2.1 : Fin 3 → ℤ) ∈ Pt := fun r x₀ hx₀ he ↦ by
    have hxz : x₀ = (r.1.2.1 : Fin 3 → ℤ) := hB (mem_coe.2 (hBYw x₀ (hPt hx₀))) (mem_coe.2
        r.1.2.1.2) ((htc _ x₀).symm.trans he)
    rw [← hxz]
    exact hx₀
  have hHG := weakenedMeanField_mul_weakenedCovariance_apply_eq_copySign_mul_of_agree γ w ρ hN hJ
      hN₂ hK₁ hK₂ hdvd hodd hN3 hsc hL hLN₁ hLN₂ π₁ π₂ hπ₁ hπ₂ Γ M q hq a b' c' hBu hB hBYw hBBu hPt
      hYt F₁ F₂ hFw ht₁ ht₂ ht
  intro u lg
  refine copySign_mul_evalMatrix_holderQuotient_coverLegProj (mul_dvd_mul_left (L ^ k) hN) hN hB _ _
      hHG q _ _ _ _ hD (fun r β' e hne ↦ ?_) u lg
  rw [Matrix.mul_apply] at hne
  obtain ⟨f, -, hf⟩ := exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨x₀, hx₀, hx₀e⟩ := (exists_torusCast_eq_of_weakenedMeanField_apply_ne_zero γ w ρ hK₁ _ M Γ
      π₁ _ a b' _ _ ht₁' (left_ne_zero_of_mul hf)).1
  exact hUkey r (hover r x₀ hx₀ hx₀e)

end AbelianGauge.Extraction
