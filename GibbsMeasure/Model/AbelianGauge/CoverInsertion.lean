/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.AdmissibleProduct
public import GibbsMeasure.Model.AbelianGauge.CrossingSpinFrame
public import GibbsMeasure.Model.AbelianGauge.ChamberTransport

/-!
# Covering insertions and their quotient

The insertion in `QED3/QED3.tex` (31a47c5):2954–2969 is built in the existing
finitely supported covering generator module `CoverGen`. Its image under the
existing `coverQuot` is exactly `latticeInsKernel`, including the crossing
weights, phases and both copies of the electric potential. No injectivity of
the quotient on the support is needed for this algebraic identification.
A scalar kernel `g(A', A) · 1` inserts to the scalar
`(∏_σ g₁(A'_σ - A_σ - (d a)_σ))⁻¹ g(A', A + d a) · 1` (`coverLatticeInsKernel_smul_one`; the
heat kernel gives `1`, `coverLatticeInsKernel_heat`).

This identifies the generators in the covering and quotient insertions. It
does not identify periodic representatives, fermion backgrounds or the source
translates and reflections of one Weyl operator.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra AffineSignedPerm CubicalCell CubicalCochain

namespace ExteriorAlgebra

variable {N N' J s : Type*} [AddCommGroup N] [Module ℂ N]
  [AddCommGroup N'] [Module ℂ N'] [Fintype s]

/-- Crossing modes commute with linear maps of the field generators. -/
theorem map_upMode (f : N →ₗ[ℂ] N') (V : Matrix s s ℂ) (ψ ψb : J → s → N)
    (i : J × Fin 2 × s) :
    f (upMode V ψ ψb i) =
      upMode V (fun j α ↦ f (ψ j α)) (fun j α ↦ f (ψb j α)) i := by
  unfold upMode
  split_ifs <;> simp only [map_sum, map_smul]

/-- Reflected crossing modes commute with linear maps of the field generators. -/
theorem map_loMode (f : N →ₗ[ℂ] N') (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (ψ ψb : J → s → N) (i : J × Fin 2 × s) :
    f (loMode V ε ψ ψb i) =
      loMode V ε (fun j α ↦ f (ψ j α)) (fun j α ↦ f (ψb j α)) i := by
  unfold loMode
  rw [map_smul]
  split_ifs <;> simp only [map_sum, map_smul]

end ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ} {s J S : Type*} [Fintype s] [Fintype J] [Fintype S]
  [LinearOrder (J × Fin 2 × s)]

/-- The infinite-lattice insertion of `QED3/QED3.tex` (31a47c5):2954–2969,
using `crossingInsKernel` on the finitely supported covering fields. -/
def coverLatticeInsKernel
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ) :=
  crossingInsKernel
    (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
      (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1))
    (upMode V
      (fun j α ↦ Finsupp.single
        (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) 1)
      (fun j α ↦ Finsupp.single
        (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1))
    (modeWeight (fun j ↦ w (b j)) ρ ε) (modePhase q (siteEval yJ)) (linkGradient L) k
    (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
    (fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)))
    (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0)))

/-- **Scalar kernels insert to scalars on the covering lattice**
(`crossingInsKernel_smul_one`): for `k(A', A) = g(A', A) · 1` the insertion at `Â` is
`(∏_σ g₁(A'_σ - A_σ - (d a)_σ))⁻¹ g(A', A + d a) · 1`, at the potentials `A'`, `A` of the links
of `S` at the times `t₀ + 1`, `t₀` and the temporal potentials `a(y) = Â([t₀, t₀ + 1] × y)`. -/
theorem coverLatticeInsKernel_smul_one
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (q : ℝ) (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (g : (S → ℝ) → (S → ℝ) → ℂ) (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ (fun A' A ↦ g A' A • 1) Â =
      ((((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1
          (Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)) -
            Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ)) -
            linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))) σ))⁻¹ : ℝ) : ℂ) *
        g (fun σ ↦ Â (linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ)))
          ((fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ))) +
            linkGradient L (fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))))) • 1 :=
  crossingInsKernel_smul_one _ _ (modeWeight_nonneg (fun j ↦ hw (b j)) hρ ε) _ _ _ _ _ _

/-- The identity heat kernel inserts `1` already on the covering lattice.
This requires no quotient and no independence of the crossing modes. -/
theorem coverLatticeInsKernel_heat
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    {w : Fin (n + 2) → ℝ} (hw : ∀ i, 0 ≤ w i) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (q : ℝ) (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ
      (fun A' A ↦ ((∏ σ, ProbabilityTheory.gaussianPDFReal 0 1 (A' σ - A σ) : ℝ) : ℂ) • 1)
      Â = 1 :=
  crossingInsKernel_heat _ _ (modeWeight_nonneg (fun j ↦ hw (b j)) hρ ε) _ _ _ _ _

variable [DecidableEq s]

/-- The inclusion of finitely supported fields into all fields preserves the
covering insertion. This inclusion is used only to reuse the existing
integer-gauge argument; the covering observable itself remains finitely supported. -/
theorem map_lcoeFun_coverLatticeInsKernel
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    map (Finsupp.lcoeFun : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s → ℂ))
        (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) =
      latticeInsKernel (AddMonoidHom.id _) x b V ε w ρ q t₀ L yJ k Â := by
  classical
  have hs0 (a : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
      (Finsupp.lcoeFun : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s → ℂ))
        (Finsupp.single (toLex (a, 0)) 1) = fieldPsi a := by
    ext z
    by_cases hz : z = toLex (a, 0) <;>
      simp [Finsupp.lcoeFun_apply, fieldPsi, hz]
  have hs1 (a : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s) :
      (Finsupp.lcoeFun : (CoverGen n s →₀ ℂ) →ₗ[ℂ] (CoverGen n s → ℂ))
        (Finsupp.single (toLex (a, 1)) 1) = fieldPsiBar a := by
    ext z
    by_cases hz : z = toLex (a, 1) <;>
      simp [Finsupp.lcoeFun_apply, fieldPsiBar, hz]
  simp only [coverLatticeInsKernel, latticeInsKernel, chamberInsKernel,
    map_crossingInsKernel]
  simp only [map_loMode, map_upMode]
  simp only [hs0, hs1]

omit [DecidableEq s] in
/-- Integer gauge invariance holds in the covering Grassmann algebra itself,
before identifying any generators on a torus. -/
theorem coverLatticeInsKernel_add_mul_coboundary
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q r : ℝ} (hrq : r * q = 2 * Real.pi)
    (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) =
        fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ)
    (l : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 0 → ℤ) :
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k
        (Â + fun c ↦ r * CubicalCochain.coboundary (fun i ↦ Pi.single i 1) 0 l c) =
      coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â := by
  classical
  apply map_injective_field (f := Finsupp.lcoeFun) (LinearMap.ker_eq_bot.2
    (fun _ _ h ↦ DFunLike.coe_injective h))
  rw [map_lcoeFun_coverLatticeInsKernel, map_lcoeFun_coverLatticeInsKernel]
  exact latticeInsKernel_add_mul_coboundary V ε w ρ hrq t₀ L yJ hk Â l

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]

/-- Quotienting the covering insertion gives the existing torus insertion,
with exactly the same kernel and potentials. -/
theorem coverQuot_coverLatticeInsKernel (p : (Fin (n + 1) → ℤ) →+ X)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    coverQuot p (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) =
      latticeInsKernel p (fun j ↦ (p (x j).1, (x j).2)) b V ε w ρ q t₀ L yJ k Â := by
  simp only [coverLatticeInsKernel, coverQuot, latticeInsKernel, chamberInsKernel,
    map_crossingInsKernel]
  simp only [map_loMode, map_upMode]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    Finsupp.linearEquivFunOnFinite_single, ofLex_toLex, ← chamberNeighbor_map,
    fieldPsi, fieldPsiBar]

/-- The existing quotient reading of the covering insertion is the existing
lift reading of its finite-generator insertion. This is an equality for every
configuration, before any integral or gauge-invariance argument. -/
theorem quotRead_coverLatticeInsKernel (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k) c =
      liftRead p (latticeInsKernel p (fun j ↦ (p (x j).1, (x j).2))
        b V ε w ρ q t₀ L yJ k) c :=
  coverQuot_coverLatticeInsKernel p x b V ε w ρ q t₀ L yJ k _

omit [DecidableEq s] [DecidableEq X] in
/-- A covering insertion can be read at any lift on a box containing its
links. Kernel covariance supplies integer gauge invariance; no assumption that
the constructed insertion belongs to a class of observables is required. -/
theorem quotRead_coverLatticeInsKernel_eq_of_isLiftOn_boxCells
    (p : (Fin (n + 1) → ℤ) →+ X) {r : ℝ} (hr : r ≠ 0)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) {q : ℝ} (hrq : r * q = 2 * Real.pi)
    (t₀ : ℤ) (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    {k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ}
    (hk : ∀ A' A a, k (A' + linkGradient L a) (A + linkGradient L a) *
      fockWeight (modePhase q (siteEval yJ) a) =
        fockWeight (modePhase q (siteEval yJ) a) * k A' A)
    {lo hi : Fin (n + 1) → ℤ}
    (hS : ∀ σ,
      linkEquiv (Fin.cons (t₀ + 1) (L σ).1, (L σ).2.succ) ∈
        CubicalCochain.boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, (L σ).2.succ) ∈
        CubicalCochain.boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ (L σ).1, 0) ∈ CubicalCochain.boxCells coordFrame lo hi 1 ∧
      linkEquiv (Fin.cons t₀ ((L σ).1 + Pi.single (L σ).2 1), 0) ∈
        CubicalCochain.boxCells coordFrame lo hi 1)
    (hJ : ∀ j, linkEquiv (Fin.cons t₀ (yJ j), 0) ∈ CubicalCochain.boxCells coordFrame lo hi 1)
    {c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1}
    {Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ}
    (hÂ : IsLiftOn p c (CubicalCochain.boxCells coordFrame lo hi 1)
      (CubicalCochain.boxCells coordFrame lo hi (1 + 1)) Â) :
    quotRead p r (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k) c =
      coverQuot p (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k Â) := by
  classical
  rw [quotRead_coverLatticeInsKernel, coverQuot_coverLatticeInsKernel]
  exact liftRead_eq_of_isLiftOn_boxCells hr
    (fun z i ↦ map_add p z (Pi.single i 1))
    (latticeInsKernel_add_mul_coboundary V ε w ρ hrq t₀ L yJ hk)
    (fun A A' h ↦ latticeInsKernel_congr V ε w ρ q t₀ L yJ k
      (fun σ ↦ ⟨h _ (hS σ).1, h _ (hS σ).2.1, h _ (hS σ).2.2.1,
        h _ (hS σ).2.2.2⟩) (fun j ↦ h _ (hJ j))) hÂ

section QuotientProducts

variable {n : ℕ} {s X : Type*} [Fintype s] [AddCommGroup X] [Fintype X]

/-- Quotient reading preserves ordered products without a locality premise.
Locality is needed to replace the common chosen lift by different local lifts,
not to evaluate the product at that common lift. -/
theorem quotRead_list_prod (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)
    (F : List ((CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (fun Â ↦ (F.map fun G ↦ G Â).prod) c =
      (F.map fun G ↦ quotRead p r G c).prod := by
  change coverQuot p ((F.map _).prod) = _
  rw [map_list_prod, List.map_map]
  rfl

/-- A covering curvature multiplier reads the actual field strength of the
configuration. Every global lift in the definition has this coboundary. -/
theorem quotRead_smul_curvature (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ)
    (Φ : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) (1 + 1) → ℝ) → ℂ)
    (F : (CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) →
      ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (fun Â ↦ Φ (CubicalCochain.coboundary (fun i ↦ Pi.single i 1) 1 Â) •
        F Â) c =
      Φ (fun σ ↦ fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c
        ⟨p σ.site, σ.dirs⟩) • quotRead p r F c := by
  have hε : IsLiftOn p c Set.univ Set.univ
      (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) :=
    Classical.epsilon_spec (exists_isLiftOn_univ (fun x i ↦ map_add p x (Pi.single i 1)) c)
  have hd : CubicalCochain.coboundary (fun i ↦ Pi.single i 1) 1
      (Classical.epsilon (IsLiftOn p c Set.univ Set.univ)) =
        fun σ ↦ fieldStrength (fun μ ↦ p (Pi.single μ 1)) r 1 c ⟨p σ.site, σ.dirs⟩ :=
    funext fun σ ↦ hε.2 σ (Set.mem_univ σ)
  change coverQuot p (Φ _ • F _) = _
  rw [hd, map_smul]
  rfl

end QuotientProducts

end AbelianGauge
