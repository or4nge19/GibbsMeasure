/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplex
public import GibbsMeasure.Model.LatticeGauge.NewAverageOf

/-!
# The selected-contour instance of the transport double-bar average

The transport construction recovers the existing new average at the double-contour root
map (0.4), with one axial word per offset as in CMP 98. Arbitrary contour families retain
their explicit extra average of individual logarithms; they are not identified with a
logarithm of averaged contour transports.
-/

@[expose] public section

open NormedSpace Filter Topology

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  {L M : ℕ} [NeZero L] [NeZero M]

/-- Every finite contour choice is a finite family of transports, with the original
average of individual relative logarithms. No logarithm is moved across an average. -/
theorem relativeLogAverageOf_contours
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) (z : ι → ZMod M) :
    relativeLogAverageOf L (MonoidHom.id Aˣ) (fun _ _ ↦ 1) U V z (localLog ℂ A)
      (fun q ↦ (F q).toList.map fun Γ W x ↦
        pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L M (torusBlockIndex L M x)) Γ) =
      relativeLogAverageUnits (Pi.single · 1) F L U V (torusBlockCenter L M z) := by
  classical
  unfold relativeLogAverageOf relativeLogAverageUnits contourAverage
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  obtain ⟨hi, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add z
    (mem_blockOffsets.1 hq)
  simp only [List.length_map, Finset.length_toList, List.map_map, Function.comp_def, hi,
    MonoidHom.id_apply, Finset.sum_map_toList, Finset.smul_sum]

/-- The full contour-family instance of the transported one-step average at (0.4). -/
theorem stepNewAverageOf_contours
    (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U V : LatticeLink (ι → ZMod (L * M)) ι → Aˣ) :
    stepNewAverageOf L (MonoidHom.id Aˣ) (fun _ _ ↦ 1)
        (fun W c ↦ unitBlockAverage (Pi.single · 1) L W
          (torusBlockCenter L M c.site) c.dir) U V (localLog ℂ A)
        (fun q ↦ (F q).toList.map fun Γ W x ↦
          pathHolonomy (Pi.single · 1) W
            (torusBlockCenter L M (torusBlockIndex L M x)) Γ) =
      stepNewAverageUnits F L M U V := by
  funext c
  simp only [stepNewAverageOf, relativeLogAverageOf_contours, stepNewAverageUnits]
  apply Units.ext
  simp only [Units.val_mul, coe_expUnit_inv, coe_expUnit]

/-- On the real logarithm branch, the full finite-family transported step is the
existing `stepNewCoord`. The radius is independent of the volume and contour choice. -/
theorem exists_stepNewCoordOf_contours : ∃ r > 0, ∀ (M : ℕ) [NeZero M]
    (U : LatticeLink (ι → ZMod (L * M)) ι → unitary A),
    (∀ c : LatticeLink (ι → ZMod M) ι, ∀ t ∈ loopIndex L,
      ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L M c.site)
        (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r) →
    ∀ F : (ι → ℤ) → Finset (List (ι × Bool)),
      (fun a ↦ stepNewCoordOf L M (fun x : selfAdjoint A ↦ (x : A))
        (selfAdjointPartL ℝ A) (localLog ℂ A)
        (fun W c ↦ unitBlockAverage (Pi.single · 1) L W (torusBlockCenter L M c.site) c.dir)
        (fun q ↦ (F q).toList.map fun Γ W x ↦ pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L M (torusBlockIndex L M x)) Γ) (Unitary.toUnits ∘ U) a) =ᶠ[𝓝 0]
        stepNewCoord F L M U := by
  obtain ⟨r₁, hr₁, H⟩ := exists_towerNewCoordC (ι := ι) (A := A) (L := L)
  obtain ⟨r₂, hr₂, -, hlog⟩ := exists_ball_localLog_unitary A
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun M _ U hU F ↦ ?_⟩
  have hbase : levelFieldN A L M 1 U 0 = torusBlockAverageMap L M U := by
    have h := levelFieldN_succ (L := L) (N := M) (K := 1) U (i := 0) zero_lt_one
    change levelFieldN A L M 1 U 0 = torusBlockAverageMap L M (levelFieldN A L M 1 U 1) at h
    erw [levelFieldN_self] at h
    exact h
  have hnear : TowerLoopsNear A L M 1 r₁ U := by
    intro j hj c t ht
    obtain rfl : j = 0 := by omega
    change ‖((pathHolonomy (Pi.single · 1) (levelFieldN A L M 1 U 1)
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r₁
    erw [levelFieldN_self]
    exact (hU c t ht).trans_le (min_le_left _ _)
  have hM (c : LatticeLink (ι → ZMod M) ι) :
      unitBlockAverage (Pi.single · 1) L (Unitary.toUnits ∘ U)
        (torusBlockCenter L M c.site) c.dir = Unitary.toUnits (torusBlockAverageMap L M U c) := by
    apply Units.ext
    exact coe_unitBlockAverage_toUnits _ hlog L U _ _
      (fun t ht ↦ (hU c t ht).trans_le (min_le_right _ _))
  have hcoord : towerNewCoord (L := L) (N := M) (K := 1) F U 0 = stepNewCoord F L M U := by
    funext a c
    simp only [towerNewCoord, stepNewCoord,
      towerNewAverage_of_lt (L := L) (N := M) (K := 1) F U _ zero_lt_one,
      towerNewAverage_of_le (L := L) (N := M) (K := 1) F U _ le_rfl, hbase]
    erw [levelFieldN_self, levelFieldN_self]
    rfl
  filter_upwards [(H M 1 U hnear F (i := 0) (by omega)).2.2] with a ha
  funext c
  have hv := congrFun ha c
  simp only [towerNewCoordC,
    towerNewAverageUnits_of_lt (L := L) (N := M) (K := 1) F U _ zero_lt_one,
    hbase, hcoord] at hv
  erw [levelFieldN_self, towerNewAverageUnits_self] at hv
  change selfAdjointPartL ℝ A ((-Complex.I) • localLog ℂ A
    ((stepNewAverageOf L (MonoidHom.id Aˣ) (fun _ _ ↦ 1) _ _ _ _ _ c * _ : Aˣ) : A)) = _
  rw [stepNewAverageOf_contours]
  dsimp only
  rw [hM]
  simp only [Units.val_mul]
  change selfAdjointPartL ℝ A ((-Complex.I) • localLog ℂ A
    ((stepNewAverageUnits F L M (Unitary.toUnits ∘ U)
      (expField (fun l ↦ (a l : A)) * (Unitary.toUnits ∘ U)) c : A) *
        (((torusBlockAverageMap L M U c)⁻¹ : unitary A) : A))) = _
  rw [neg_smul]
  erw [hv]
  exact selfAdjointPartL_coe _

/-- The full (0.4) tower is the transported tower in the real chart, as a germ at
zero on the existing uniform loop window. Every contour family, volume, depth and
level is included. Only the logarithm branch restricts the identification. -/
theorem exists_towerNewCoordOf_contours : ∃ r > 0, ∀ (N K : ℕ) [NeZero N]
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A),
    TowerLoopsNear A L N K r U → ∀ F : (ι → ℤ) → Finset (List (ι × Bool)),
    ∀ {i : ℕ}, i ≤ K →
      (fun a ↦ towerNewCoordOf L N K (fun x : selfAdjoint A ↦ (x : A))
        (selfAdjointPartL ℝ A) (localLog ℂ A)
        (fun M W c ↦ unitBlockAverage (Pi.single · 1) L W (torusBlockCenter L M c.site) c.dir)
        (fun M q ↦ (F q).toList.map fun Γ W x ↦ pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L M (torusBlockIndex L M x)) Γ)
        (fun j ↦ Unitary.toUnits ∘ levelFieldN A L N K U j) a i) =ᶠ[𝓝 0]
        towerNewCoord F U i := by
  obtain ⟨rS, hrS, S⟩ := exists_stepNewCoordOf_contours (ι := ι) (A := A) (L := L)
  obtain ⟨rD, hrD, D⟩ := exists_hasFDerivAt_towerNewCoord (ι := ι) (A := A) (L := L)
  obtain ⟨rA, hrA, H⟩ := Unitary.exists_forall_analyticAt_coe_argSelfAdjoint (A := A)
  refine ⟨min rS (min rD rA), lt_min hrS (lt_min hrD hrA), fun N K _ U hU F i hi ↦ ?_⟩
  have hUD : TowerLoopsNear A L N K rD U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hUA : TowerLoopsNear A L N K rA U := fun j hj c t ht ↦
    (hU j hj c t ht).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  induction hi using Nat.decreasingInduction with
  | self =>
    filter_upwards [Metric.ball_mem_nhds (0 : FineField ι A L N K) Real.pi_pos] with a ha
    rw [towerNewCoordOf_self]
    funext l
    have hl : ‖a l‖ < Real.pi :=
      (norm_le_pi_norm a l).trans_lt (by simpa [dist_zero_right] using ha)
    simpa only [towerNewCoord, towerNewAverage_of_le F U _ le_rfl, levelFieldN_self,
      twistField, mul_inv_cancel_right] using (argSelfAdjoint_expUnitary hl).symm
  | of_succ i hi ih =>
    obtain ⟨f, hf, -⟩ := D N K U hUD F (i := i + 1) (Nat.succ_le_of_lt hi)
    have ht : Tendsto (towerNewCoord F U (i + 1)) (𝓝 0) (𝓝 0) := by
      simpa only [towerNewCoord_zero] using hf.continuousAt.tendsto
    have hs := (S (towerSize L N i) (levelFieldN A L N K U (i + 1))
      (fun c t ht ↦ (hU i hi c t ht).trans_le (min_le_left _ _)) F).comp_tendsto ht
    have hc := towerNewCoord_eventuallyEq_comp F U hi fun l ↦
      (analyticAt_coe_towerNewAverage_of_arg F U (fun hg h₀ ↦ H hg h₀) hUA hi l).continuousAt
    filter_upwards [ih, hs, hc] with a ha hs hc
    rw [towerNewCoordOf_of_lt _ _ _ _ _ _ _ hi, ha]
    exact hs.trans hc.symm

/-- At the axial transport and root map (0.4), the generic double-bar average is the
existing complex new average on unitary fields, with the selected axial word per offset. -/
theorem stepNewAverageOf_blockTransport (o : List ι)
    (U V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) :
    stepNewAverageOf L Unitary.toUnits (blockTransport L o)
        (fun W c ↦ unitBlockAverage (Pi.single · 1) L (Unitary.toUnits ∘ W)
          (torusBlockCenter L M c.site) c.dir) U V =
      stepNewAverageUnits (fun q ↦ {axialWord o q}) L M
        (Unitary.toUnits ∘ U) (Unitary.toUnits ∘ V) := by
  funext c
  apply Units.ext
  simp only [stepNewAverageOf, stepNewAverageUnits, Units.val_mul, coe_expUnit_inv,
    coe_expUnit, relativeLogAverageOf_blockTransport, relativeLogAverageUnits_toUnits]

/-- On the logarithm branch used by the existing real/complex identification, the
transport double-bar average is the existing real `stepNewAverage` at (0.4). -/
theorem coe_stepNewAverageOf_blockTransport {r : ℝ}
    (hr : ∀ u : unitary A, ‖(u : A) - 1‖ < r →
      localLog ℂ A u = Complex.I • (Unitary.argSelfAdjoint u : A))
    (o : List ι) (U V : LatticeLink (ι → ZMod (L * M)) ι → unitary A)
    (c : LatticeLink (ι → ZMod M) ι)
    (hloops : ∀ t ∈ loopIndex L, ‖((pathHolonomy (Pi.single · 1) V
      (torusBlockCenter L M c.site) (blockLoopWord L c.dir t.2.1 t.2.2) : unitary A) : A) - 1‖ < r)
    (hrel : ∀ z, ∀ q ∈ blockOffsets L,
      ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M z) (axialWord o q) *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L M z)
          (axialWord o q))⁻¹ : unitary A) : A) - 1‖ < r) :
    (stepNewAverageOf L Unitary.toUnits (blockTransport L o)
        (fun W c ↦ unitBlockAverage (Pi.single · 1) L (Unitary.toUnits ∘ W)
          (torusBlockCenter L M c.site) c.dir) U V (localLog ℂ A)
          (fun _ ↦ [blockTransport L o]) c : A) =
      (stepNewAverage (fun q ↦ {axialWord o q}) L M U V c : A) := by
  rw [stepNewAverageOf_blockTransport]
  exact coe_stepNewAverageUnits_toUnits _ _ _ hr U V c hloops
    (fun z q hq Γ hΓ ↦ by simpa only [Finset.mem_singleton.1 hΓ] using hrel z q hq)

end LatticeGauge
