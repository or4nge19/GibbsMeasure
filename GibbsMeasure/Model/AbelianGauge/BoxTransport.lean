/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.ChamberTransport
public import GibbsMeasure.Model.AbelianGauge.LowestPlane
public import GibbsMeasure.Model.ChamberDirac.BlockedGauge
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.ContractionNatural
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.FieldReplacementCoeff

/-!
# Box integrands of the infinite lattice on the tori

A polynomial of [LP1, §8] on the infinite lattice reads finitely many links and fields. Fix a box
`B ⊂ ℤ^{n+1}` of photon sites. Its integrands are the elements of the Grassmann algebra of the
fields over `B` (`BoxSpinor B s`) with coefficients in the link polynomials of `ℤ^{n+1}`
(`BoxCoeff`). A torus `p : ℤ^{n+1} →+ X` injective on `B` reads such an integrand: evaluate the
coefficients on the pulled-back configuration and send the fields over `B` to their images
(`boxIntegrand`). Against a bounded measurable bosonic factor `Φ` this gives an additive
functional of the integrands (`boxFunctional`).

* `boxIntegrand_eq_sum`: on the torus the integrand is a finite sum of link characters times
  fixed Grassmann elements; hence `integrable_boxIntegrand` and `boxFunctional`.
* `boxDirac`: the chamber Dirac matrix of `ℤ^{n+1}` restricted to the box, over its link
  polynomials, in a background `τ₀`.
* `isMotionFunctional_boxFunctional`: **on every torus injective on the box whose background
  agrees with `τ₀` on the links based in the box, the box functional has the equations of motion
  of `boxDirac` at the box spinors deep in the box** (`IsDeepIn`, the cube of radius `2` about the
  photon site lies in the box). The column and the row of the torus Dirac matrix at a deep box
  spinor are the images of those of the box (`motionColumn_chamberDirac_toTorus`,
  `motionRow_chamberDirac_toTorus`, from `chamberDirac_toTorus_left`,
  `chamberDirac_toTorus_right`, `chamberDirac_left_eq_zero`, `chamberDirac_right_eq_zero`), and
  the contraction commutes with reading on the torus (`contractLeft_boxIntegrand`).

With `ExteriorAlgebra.exists_mapRingHom_forall_motion_eq_of_mem_adjoin` this makes one
elimination of the fields of a layer inside the box valid on all such tori at once.

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), proof of thm:diag-polynomial-reduction (the fixed support boxes of the volume transport).
-/

@[expose] public section

noncomputable section

open CubicalCell ExteriorAlgebra AffineSignedPerm MeasureTheory

namespace AbelianGauge

variable {n : ℕ}

variable (n) in
/-- **The coefficients of the box integrands**: the link polynomials of `ℤ^{n+1}`. -/
abbrev BoxCoeff (r : ℝ) :
    Subalgebra ℚ (Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 →
      ℂ) :=
  linkPolynomials (AddMonoidHom.id (Fin (n + 1) → ℤ)) r

/-- **The chamber spinors over a box** `B` of photon sites of `ℤ^{n+1}`. -/
abbrev BoxSpinor (B : Finset (Fin (n + 1) → ℤ)) (s : Type*) :=
  ({x // x ∈ B} × SignedPerm (Fin (n + 1))) × s

variable {B : Finset (Fin (n + 1) → ℤ)} {s : Type*}

/-- The chamber spinor of `ℤ^{n+1}` of a box spinor. -/
def BoxSpinor.incl (a : BoxSpinor B s) : ((Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))) × s :=
  ((a.1.1.1, a.1.2), a.2)

variable {X : Type*} [AddCommGroup X] (p : (Fin (n + 1) → ℤ) →+ X)

/-- The chamber spinor over `X` of a box spinor. -/
def BoxSpinor.toTorus (a : BoxSpinor B s) : (X × SignedPerm (Fin (n + 1))) × s :=
  ((p a.1.1.1, a.1.2), a.2)

theorem BoxSpinor.toTorus_injective (hp : Set.InjOn p B) :
    Function.Injective (BoxSpinor.toTorus (B := B) (s := s) p) := by
  intro a b h
  simp only [BoxSpinor.toTorus, Prod.mk.injEq] at h
  exact Prod.ext (Prod.ext (Subtype.ext (hp a.1.1.2 b.1.1.2 h.1.1)) h.1.2) h.2

/-- **The fields over the box sent to the torus.** -/
def boxGen (q : BoxSpinor B s ×ₗ Fin 2) : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 :=
  toLex ((ofLex q).1.toTorus p, (ofLex q).2)

theorem boxGen_injective (hp : Set.InjOn p B) :
    Function.Injective (boxGen (B := B) (s := s) p) := by
  intro q q' h
  have h' := congrArg ofLex h
  simp only [boxGen, ofLex_toLex, Prod.mk.injEq] at h'
  exact ofLex.injective (Prod.ext (BoxSpinor.toTorus_injective p hp h'.1) h'.2)

variable {r : ℝ}

/-- **The configuration of `ℤ^{n+1}` read off a configuration of the torus.** -/
abbrev torusComap (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1 :=
  comapConfig p (e := fun μ ↦ (AddMonoidHom.id _) (Pi.single μ 1)) (fun _ ↦ rfl) r 1 c

/-- **A box integrand read on the torus**: the coefficients evaluated on the pulled-back
configuration, the fields over `B` sent to their images. -/
def boxIntegrand
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ) :=
  map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
    (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) y)

theorem boxIntegrand_add
    (y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (y + y') c = boxIntegrand p y c + boxIntegrand p y' c := by
  unfold boxIntegrand
  rw [(mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c))).map_add y y', map_add]

theorem boxIntegrand_mul
    (y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    boxIntegrand p (y * y') c = boxIntegrand p y c * boxIntegrand p y' c := by
  simp only [boxIntegrand, map_mul]

variable [Fintype X]

/-- **The box integrand on the torus is a finite sum of link characters times fixed Grassmann
elements.** -/
theorem boxIntegrand_eq_sum [Finite s]
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    ∃ (N : ℕ) (k : Fin N → CubicalCell X (Fin (n + 1)) 1 → ℤ)
      (Ψ : Fin N → ExteriorAlgebra ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 → ℂ)),
      ∀ c, boxIntegrand p y c = ∑ i, linkChar p r (k i) c • Ψ i := by
  classical
  have := Fintype.ofFinite s
  have hK : ∀ f : BoxCoeff n r, (fun c ↦ coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      (torusComap p c) f) ∈ Submodule.span ℂ (linkChar p r '' ((⊤ :
        AddSubmonoid (CubicalCell X (Fin (n + 1)) 1 → ℤ)) : Set _)) := fun f ↦ by
    rw [AddSubmonoid.coe_top, Set.image_univ]
    exact mem_span_linkChar_of_mem p r (comapCoeff_mem_linkPolynomials p f.2)
  obtain ⟨N, k, Ψ, -, -, h⟩ := exists_mapRingHom_eq_sum_linkChar p r
    (fun c ↦ coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) ⊤ hK
    (Q := Set.univ) (mem_adjoin_ι_basisFun_of_forall (fun _ ↦ Set.mem_univ _) y)
  refine ⟨N, k, fun i ↦ map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p)) (Ψ i), fun c ↦ ?_⟩
  rw [boxIntegrand, h c, map_sum]
  simp only [map_smul]

variable [Fintype s] [DecidableEq X] [DecidableEq s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **A box integrand times a bounded measurable factor has an integrable Berezin integral.** -/
theorem integrable_boxIntegrand (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    Integrable (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Φ c • boxIntegrand p y c))) (maxwellMeasure p r) := by
  obtain ⟨N, k, Ψ, h⟩ := boxIntegrand_eq_sum p y
  have hsum : (fun c ↦ berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        (Φ c • boxIntegrand p y c))) = fun c ↦ ∑ i, berezin (Pi.basisFun ℂ _) (IsNilpotent.exp
      (- -gaussianForm (chamberDirac p γ w ρ M (τ * linkField c))) *
        ((Φ c * linkChar p r (k i) c) • Ψ i)) := by
    funext c
    rw [h c, Finset.smul_sum, Finset.mul_sum, map_sum]
    simp only [smul_smul]
  rw [hsum]
  refine integrable_finsetSum _ fun i _ ↦ integrable_berezin_smul p γ w ρ M τ hr
    (hΦ.mul (measurable_linkChar p r _)) (C := C * 1) (fun c ↦ ?_) _
  rw [Pi.mul_apply, norm_mul, norm_linkChar]
  exact mul_le_mul_of_nonneg_right (hC c) zero_le_one

/-- **The functional of the box integrands** on a torus, against a bounded measurable bosonic
factor `Φ`: `y ↦ Z[Φ y]`, additive. -/
def boxFunctional (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C) :
    ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r) →+ ℂ where
  toFun y := chamberFunctional p γ w ρ M τ r fun c ↦ Φ c • boxIntegrand p y c
  map_zero' := by
    have h : (fun c ↦ Φ c • boxIntegrand p (0 : ExteriorAlgebra (BoxCoeff n r)
        (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) c) = (0 : ℂ) • fun _ ↦ 0 := by
      funext c
      simp [boxIntegrand]
    rw [h, chamberFunctional_smul, zero_mul]
  map_add' y y' := by
    have h : (fun c ↦ Φ c • boxIntegrand p (y + y') c) =
        (fun c ↦ Φ c • boxIntegrand p y c) + fun c ↦ Φ c • boxIntegrand p y' c := by
      funext c
      rw [boxIntegrand_add, smul_add, Pi.add_apply]
    rw [h, chamberFunctional_add p γ w ρ M τ r
      (integrable_boxIntegrand p γ w ρ M τ hr hΦ hC y)
      (integrable_boxIntegrand p γ w ρ M τ hr hΦ hC y')]

theorem boxFunctional_apply (hr : 0 < r)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    boxFunctional p γ w ρ M τ hr hΦ hC y =
      chamberFunctional p γ w ρ M τ r fun c ↦ Φ c • boxIntegrand p y c :=
  rfl

/-! ### The equations of motion of the box functional -/

section Motion

omit [AddCommGroup X] in
/-- **A chamber neighbour moves the photon site by at most one step in each coordinate.** -/
theorem exists_chamberNeighbor_fst_eq_add (x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (j : Fin (n + 2)) : ∃ d : Fin (n + 1) → ℤ, (∀ μ, |d μ| ≤ 1) ∧
      (chamberNeighbor (AddMonoidHom.id _) x j).1 = x.1 + d := by
  by_cases hj : j = Fin.last (n + 1)
  · subst hj
    refine ⟨(x.2.left (x.2.right 0) : ℤ) • Pi.single (x.2.right 0) 1, fun μ ↦ ?_,
      chamberNeighbor_last_fst _ x⟩
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;>
      · rw [h, Pi.smul_apply, Pi.single_apply]
        split_ifs <;> simp
  · exact ⟨0, fun μ ↦ by simp, by rw [chamberNeighbor_fst_of_ne _ x hj, add_zero]⟩

/-- **A photon site deep in the box**: the box contains its cube of radius `2`. -/
def IsDeepIn (B : Finset (Fin (n + 1) → ℤ)) (x : Fin (n + 1) → ℤ) : Prop :=
  ∀ v : Fin (n + 1) → ℤ, (∀ μ, |v μ| ≤ 2) → x + v ∈ B

omit [AddCommGroup X] in
theorem IsDeepIn.chamberNeighbor_mem {x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))}
    (hx : IsDeepIn B x.1) (j : Fin (n + 2)) :
    (chamberNeighbor (AddMonoidHom.id _) x j).1 ∈ B := by
  obtain ⟨d, hd, h⟩ := exists_chamberNeighbor_fst_eq_add x j
  rw [h]
  exact hx d fun μ ↦ (hd μ).trans (by norm_num)

omit [AddCommGroup X] in
/-- The links at a neighbour of a deep site and the links entering it lie in the box. -/
theorem IsDeepIn.chamberNeighbor_sub_mem {x : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))}
    (hx : IsDeepIn B x.1) (j : Fin (n + 2)) (μ : Fin (n + 1)) :
    (chamberNeighbor (AddMonoidHom.id _) x j).1 ∈ B ∧
      (chamberNeighbor (AddMonoidHom.id _) x j).1 - Pi.single μ 1 ∈ B := by
  obtain ⟨d, hd, h⟩ := exists_chamberNeighbor_fst_eq_add x j
  rw [h]
  refine ⟨hx d fun μ ↦ (hd μ).trans (by norm_num), ?_⟩
  rw [add_sub_assoc]
  refine hx _ fun ν ↦ ?_
  have := hd ν
  rw [Pi.sub_apply, Pi.single_apply]
  split_ifs <;> rw [abs_le] at this ⊢ <;> constructor <;> linarith [this.1, this.2]

omit [Fintype s] in
/-- **Entries of the chamber Dirac matrix depend only on the bond phases of their bonds.** -/
theorem chamberDirac_congr {Y : Type*} [AddCommGroup Y] [DecidableEq Y]
    (q : (Fin (n + 1) → ℤ) →+ Y) {u u' : CubicalCell Y (Fin (n + 1)) 1 → Circle}
    (x y : (Y × SignedPerm (Fin (n + 1))) × s)
    (h : ∀ j, chamberNeighbor q x.1 j = y.1 → bondPhase q u x.1 j = bondPhase q u' x.1 j) :
    chamberDirac q γ w ρ M u x y = chamberDirac q γ w ρ M u' x y := by
  rw [chamberDirac_apply, chamberDirac_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [h j hj]
  · rfl

variable (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle)

variable (r) in
/-- **The chamber Dirac matrix of the box**, over the link polynomials of `ℤ^{n+1}`, in the
background `τ₀`. -/
def boxDirac : Matrix (BoxSpinor B s) (BoxSpinor B s) (BoxCoeff n r) :=
  Matrix.of fun a b ↦ chamberDiracCoeff (p := AddMonoidHom.id (Fin (n + 1) → ℤ)) γ w ρ M τ₀
    (le_refl (BoxCoeff n r)) a.incl b.incl

omit [Fintype s] in
theorem coeffEval_boxDirac
    (c : Configuration (fun μ ↦ (AddMonoidHom.id (Fin (n + 1) → ℤ)) (Pi.single μ 1)) r 1)
    (a b : BoxSpinor B s) :
    coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) c (boxDirac r γ w ρ M τ₀ a b) =
      chamberDirac (AddMonoidHom.id _) γ w ρ M (τ₀ * linkField c) a.incl b.incl :=
  rfl

omit [AddCommGroup X] in
theorem IsDeepIn.mem {x : Fin (n + 1) → ℤ} (hx : IsDeepIn B x) : x ∈ B := by
  simpa using hx 0 fun μ ↦ by simp

omit [AddCommGroup X] in
theorem IsDeepIn.sub_single_mem {x : Fin (n + 1) → ℤ} (hx : IsDeepIn B x) (μ : Fin (n + 1)) :
    x - Pi.single μ 1 ∈ B := by
  rw [sub_eq_add_neg]
  refine hx _ fun ν ↦ ?_
  rw [Pi.neg_apply, Pi.single_apply]
  split_ifs <;> norm_num

variable {p τ₀}

omit [Fintype X] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The torus entries in the column of a deep box spinor** are the box entries, read on the
pulled-back configuration, when the torus is injective on the box and its background agrees with
`τ₀` on the links based in the box. -/
theorem chamberDirac_toTorus_left (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1) (i : BoxSpinor B s)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    chamberDirac p γ w ρ M (τ * linkField c) (i.toTorus p) (a.toTorus p) =
      coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)
        (boxDirac r γ w ρ M τ₀ i a) := by
  rw [coeffEval_boxDirac]
  have hnb : ∀ j, p (chamberNeighbor (AddMonoidHom.id _) i.incl.1 j).1 = p a.incl.1.1 →
      (chamberNeighbor (AddMonoidHom.id _) i.incl.1 j).2 = a.incl.1.2 →
        (chamberNeighbor (AddMonoidHom.id _) i.incl.1 j).1 = a.incl.1.1 := by
    intro j h1 h2
    have e1 : chamberNeighbor p (p i.incl.1.1, i.incl.1.2) j = (p a.incl.1.1, a.incl.1.2) := by
      rw [chamberNeighbor_map]
      exact Prod.ext h1 h2
    have e2 : ((p i.incl.1.1, i.incl.1.2) : X × SignedPerm (Fin (n + 1))) =
        chamberNeighbor p (p a.incl.1.1, a.incl.1.2) j := by
      rw [← e1, chamberNeighbor_chamberNeighbor]
    rw [chamberNeighbor_map] at e2
    have hm := ha.chamberNeighbor_mem (x := a.incl.1) j
    have e3 := Prod.ext_iff.1 e2
    have hi : i.incl.1 = chamberNeighbor (AddMonoidHom.id _) a.incl.1 j :=
      Prod.ext (hp i.1.1.2 hm e3.1) e3.2
    rw [hi, chamberNeighbor_chamberNeighbor]
  rw [show i.toTorus p = ((p i.incl.1.1, i.incl.1.2), i.incl.2) from rfl,
    show a.toTorus p = ((p a.incl.1.1, a.incl.1.2), a.incl.2) from rfl,
    chamberDirac_map_apply p γ w ρ M (τ * linkField c) i.incl a.incl
      (fun h ↦ hp i.1.1.2 a.1.1.2 h) hnb]
  refine chamberDirac_congr γ w ρ M (AddMonoidHom.id _) _ _ fun j hj ↦ ?_
  have hx : i.incl.1 = chamberNeighbor (AddMonoidHom.id _) a.incl.1 j := by
    rw [← hj, chamberNeighbor_chamberNeighbor]
  refine bondPhase_congr (AddMonoidHom.id _) _ (fun μ ↦ ⟨?_, ?_⟩) j
  · have hm := (ha.chamberNeighbor_sub_mem (x := a.incl.1) j μ).1
    rw [← hx] at hm
    have hm' : (linkEquiv (i.incl.1.1, μ)).site ∈ B := hm
    simp only [Pi.mul_apply, linkField_comapConfig]
    rw [hτ _ hm']
  · have hm := (ha.chamberNeighbor_sub_mem (x := a.incl.1) j μ).2
    rw [← hx] at hm
    have hm' : (linkEquiv (i.incl.1.1 - (AddMonoidHom.id _) (Pi.single μ 1), μ)).site ∈ B := hm
    simp only [Pi.mul_apply, linkField_comapConfig]
    rw [hτ _ hm']

omit [Fintype X] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The torus entries in the row of a deep box spinor** are the box entries, read on the
pulled-back configuration. -/
theorem chamberDirac_toTorus_right (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1) (j : BoxSpinor B s)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    chamberDirac p γ w ρ M (τ * linkField c) (a.toTorus p) (j.toTorus p) =
      coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)
        (boxDirac r γ w ρ M τ₀ a j) := by
  rw [coeffEval_boxDirac,
    show j.toTorus p = ((p j.incl.1.1, j.incl.1.2), j.incl.2) from rfl,
    show a.toTorus p = ((p a.incl.1.1, a.incl.1.2), a.incl.2) from rfl,
    chamberDirac_map_apply p γ w ρ M (τ * linkField c) a.incl j.incl
      (fun h ↦ hp a.1.1.2 j.1.1.2 h)
      (fun k h1 _ ↦ hp (ha.chamberNeighbor_mem (x := a.incl.1) k) j.1.1.2 h1)]
  refine chamberDirac_congr γ w ρ M (AddMonoidHom.id _) _ _ fun k _ ↦ ?_
  refine bondPhase_congr (AddMonoidHom.id _) _ (fun μ ↦ ⟨?_, ?_⟩) k
  · have hm' : (linkEquiv (a.incl.1.1, μ)).site ∈ B := ha.mem
    simp only [Pi.mul_apply, linkField_comapConfig]
    rw [hτ _ hm']
  · have hm' : (linkEquiv (a.incl.1.1 - (AddMonoidHom.id _) (Pi.single μ 1), μ)).site ∈ B :=
      ha.sub_single_mem μ
    simp only [Pi.mul_apply, linkField_comapConfig]
    rw [hτ _ hm']

omit [Fintype X] [DecidableEq X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- The neighbours over `X` of the image of a deep box site are images of box sites. -/
theorem chamberNeighbor_toTorus_mem_range {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1)
    (j : Fin (n + 2)) (β : s) :
    ((chamberNeighbor p (a.toTorus p).1 j, β) : (X × SignedPerm (Fin (n + 1))) × s) ∈
      Set.range (BoxSpinor.toTorus (B := B) (s := s) p) := by
  have hm := ha.chamberNeighbor_mem (x := a.incl.1) j
  refine ⟨((⟨_, hm⟩, (chamberNeighbor (AddMonoidHom.id _) a.incl.1 j).2), β), ?_⟩
  rw [show (a.toTorus p).1 = (p a.incl.1.1, a.incl.1.2) from rfl, chamberNeighbor_map]
  rfl

omit [Fintype X] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The column of a deep box spinor vanishes off the image of the box.** -/
theorem chamberDirac_left_eq_zero {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {i' : (X × SignedPerm (Fin (n + 1))) × s}
    (hi' : i' ∉ Set.range (BoxSpinor.toTorus (B := B) (s := s) p)) :
    chamberDirac p γ w ρ M u i' (a.toTorus p) = 0 := by
  rw [chamberDirac_apply, ite_eq_right_iff.2 fun h ↦ absurd ⟨a, h.symm⟩ hi',
    Finset.sum_eq_zero fun j _ ↦ ?_, sub_zero]
  refine ite_eq_right_iff.2 fun h ↦ absurd ?_ hi'
  have h' : i'.1 = chamberNeighbor p (a.toTorus p).1 j := by
    rw [← h, chamberNeighbor_chamberNeighbor]
  have := chamberNeighbor_toTorus_mem_range (p := p) ha j i'.2
  rwa [← h'] at this

omit [Fintype X] [Fintype s] [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The row of a deep box spinor vanishes off the image of the box.** -/
theorem chamberDirac_right_eq_zero {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) {j' : (X × SignedPerm (Fin (n + 1))) × s}
    (hj' : j' ∉ Set.range (BoxSpinor.toTorus (B := B) (s := s) p)) :
    chamberDirac p γ w ρ M u (a.toTorus p) j' = 0 := by
  rw [chamberDirac_apply, ite_eq_right_iff.2 fun h ↦ absurd ⟨a, h⟩ hj',
    Finset.sum_eq_zero fun k _ ↦ ?_, sub_zero]
  refine ite_eq_right_iff.2 fun h ↦ absurd ?_ hj'
  have := chamberNeighbor_toTorus_mem_range (p := p) ha k j'.2
  rwa [h] at this

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The column of the torus Dirac matrix at a deep box spinor is the image of the box column.** -/
theorem motionColumn_chamberDirac_toTorus (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    motionColumn (chamberDirac p γ w ρ M (τ * linkField c)) (a.toTorus p) =
      map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
        (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c))
          (motionColumn (boxDirac r γ w ρ M τ₀) a)) := by
  classical
  have hsum (g : BoxSpinor B s →
      ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
      mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c))
        (∑ i, g i) =
      ∑ i, mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) (g i) :=
    map_sum (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      (torusComap p c))).toAddMonoidHom g Finset.univ
  rw [motionColumn, motionColumn, hsum, map_sum]
  symm
  refine Fintype.sum_of_injective (BoxSpinor.toTorus p) (BoxSpinor.toTorus_injective p hp) _ _
    (fun i' hi' ↦ ?_) (fun i ↦ ?_)
  · rw [chamberDirac_left_eq_zero γ w ρ M ha _ hi', zero_smul]
  · rw [mapRingHom_smul, mapRingHom_ι_basisFun, map_smul, map_apply_ι, Pi.basisFun_apply,
      extendByZero_single (boxGen_injective p hp),
      chamberDirac_toTorus_left γ w ρ M τ hp hτ ha i c, Pi.basisFun_apply]
    rfl

omit [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The row of the torus Dirac matrix at a deep box spinor is the image of the box row.** -/
theorem motionRow_chamberDirac_toTorus (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    {a : BoxSpinor B s} (ha : IsDeepIn B a.1.1.1)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    motionRow (chamberDirac p γ w ρ M (τ * linkField c)) (a.toTorus p) =
      map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
        (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c))
          (motionRow (boxDirac r γ w ρ M τ₀) a)) := by
  classical
  have hsum (g : BoxSpinor B s →
      ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
      mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c))
        (∑ i, g i) =
      ∑ i, mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) (g i) :=
    map_sum (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r)
      (torusComap p c))).toAddMonoidHom g Finset.univ
  rw [motionRow, motionRow, hsum, map_sum]
  symm
  refine Fintype.sum_of_injective (BoxSpinor.toTorus p) (BoxSpinor.toTorus_injective p hp) _ _
    (fun j' hj' ↦ ?_) (fun j ↦ ?_)
  · rw [chamberDirac_right_eq_zero γ w ρ M ha _ hj', zero_smul]
  · rw [mapRingHom_smul, mapRingHom_ι_basisFun, map_smul, map_apply_ι, Pi.basisFun_apply,
      extendByZero_single (boxGen_injective p hp),
      chamberDirac_toTorus_right γ w ρ M τ hp hτ ha j c, Pi.basisFun_apply]
    rfl

omit [Fintype X] [DecidableEq X] [DecidableEq s] [Fintype s]
  [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] in
/-- **The contraction commutes with reading a box integrand on the torus.** -/
theorem contractLeft_boxIntegrand (hp : Set.InjOn p B) (q : BoxSpinor B s ×ₗ Fin 2)
    (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r))
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    CliffordAlgebra.contractLeft (LinearMap.proj (boxGen p q)) (boxIntegrand p y c) =
      boxIntegrand p (CliffordAlgebra.contractLeft (LinearMap.proj q) y) c := by
  have h1 := contractLeft_map (Function.ExtendByZero.linearMap ℂ ℂ (boxGen p))
    (LinearMap.proj (boxGen p q))
    (mapRingHom (coeffEval (AddMonoidHom.id _) r (BoxCoeff n r) (torusComap p c)) y)
  rw [proj_comp_extendByZero (boxGen_injective p hp)] at h1
  exact h1.trans (congrArg _ (mapRingHom_contractLeft_proj _ q y).symm)

variable (p τ₀) in
/-- **The box functional has the equations of motion of the box Dirac matrix at the deep box
spinors**, on every torus injective on the box whose background agrees with `τ₀` on the links
based in the box. -/
theorem isMotionFunctional_boxFunctional (hr : 0 < r) (hp : Set.InjOn p B)
    (hτ : ∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b)
    {Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ} (hΦ : Measurable Φ) {C : ℝ}
    (hC : ∀ c, ‖Φ c‖ ≤ C) :
    IsMotionFunctional (boxDirac r γ w ρ M τ₀) {a : BoxSpinor B s | IsDeepIn B a.1.1.1}
      (boxFunctional p γ w ρ M τ hr hΦ hC) := by
  intro a ha y
  refine ⟨?_, ?_⟩
  · change chamberFunctional p γ w ρ M τ r
        (fun c ↦ Φ c • boxIntegrand p (motionColumn (boxDirac r γ w ρ M τ₀) a * y) c) =
      -chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • boxIntegrand p
        (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 0))) y) c)
    have h1 : (fun c ↦ Φ c • boxIntegrand p (motionColumn (boxDirac r γ w ρ M τ₀) a * y) c) =
        fun c ↦ Φ c • ((∑ i, chamberDirac p γ w ρ M (τ * linkField c) i (a.toTorus p) •
          ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (toLex (i, 1)))) *
            boxIntegrand p y c) := by
      funext c
      rw [boxIntegrand_mul]
      congr 2
      exact (motionColumn_chamberDirac_toTorus γ w ρ M τ hp hτ ha c).symm
    have h2 : (fun c ↦ Φ c • boxIntegrand p
        (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 0))) y) c) =
          fun c ↦ Φ c • CliffordAlgebra.contractLeft
            (LinearMap.proj (toLex (a.toTorus p, 0))) (boxIntegrand p y c) := by
      funext c
      rw [← contractLeft_boxIntegrand hp]
      rfl
    refine (congrArg (chamberFunctional p γ w ρ M τ r) h1).trans ?_
    refine (chamberFunctional_sum_psiBar_mul p γ w ρ M τ r (a.toTorus p) Φ
      (boxIntegrand p y)).trans ?_
    exact congrArg (fun G ↦ -chamberFunctional p γ w ρ M τ r G) h2.symm
  · change chamberFunctional p γ w ρ M τ r
        (fun c ↦ Φ c • boxIntegrand p (motionRow (boxDirac r γ w ρ M τ₀) a * y) c) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • boxIntegrand p
        (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 1))) y) c)
    have h1 : (fun c ↦ Φ c • boxIntegrand p (motionRow (boxDirac r γ w ρ M τ₀) a * y) c) =
        fun c ↦ Φ c • ((∑ j, chamberDirac p γ w ρ M (τ * linkField c) (a.toTorus p) j •
          ι ℂ (Pi.basisFun ℂ (((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2) (toLex (j, 0)))) *
            boxIntegrand p y c) := by
      funext c
      rw [boxIntegrand_mul]
      congr 2
      exact (motionRow_chamberDirac_toTorus γ w ρ M τ hp hτ ha c).symm
    have h2 : (fun c ↦ Φ c • boxIntegrand p
        (CliffordAlgebra.contractLeft (LinearMap.proj (toLex (a, 1))) y) c) =
          fun c ↦ Φ c • CliffordAlgebra.contractLeft
            (LinearMap.proj (toLex (a.toTorus p, 1))) (boxIntegrand p y c) := by
      funext c
      rw [← contractLeft_boxIntegrand hp]
      rfl
    refine (congrArg (chamberFunctional p γ w ρ M τ r) h1).trans ?_
    refine (chamberFunctional_sum_psi_mul p γ w ρ M τ r (a.toTorus p) Φ
      (boxIntegrand p y)).trans ?_
    exact congrArg (chamberFunctional p γ w ρ M τ r) h2.symm

end Motion

/-! ### One layer elimination for all tori -/

section Layer

variable (τ₀ : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → Circle)
  [LinearOrder (BoxSpinor B s)]

/-- The spinors over a chamber site of the box. -/
def boxFiber (x : {x // x ∈ B} × SignedPerm (Fin (n + 1))) : s ↪ BoxSpinor B s :=
  ⟨Prod.mk x, Prod.mk_right_injective x⟩

/-- **Two box integrands with the same functional on every torus**: on every torus `p` injective
on the box whose background agrees with `τ₀` on the links based in the box, `Z[Φ y] = Z[Φ y']` for
every bounded measurable bosonic factor `Φ`. -/
def BoxEquiv (y y' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    Prop :=
  ∀ (X : Type) [AddCommGroup X] [Fintype X] [DecidableEq X]
    [LinearOrder ((X × SignedPerm (Fin (n + 1))) × s)] (p : (Fin (n + 1) → ℤ) →+ X)
    (τ : CubicalCell X (Fin (n + 1)) 1 → Circle), Set.InjOn p B →
    (∀ b : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1, b.site ∈ B →
      τ ⟨p b.site, b.dirs⟩ = τ₀ b) → 0 < r →
    ∀ Φ : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1 → ℂ, Measurable Φ →
    (∃ C, ∀ c, ‖Φ c‖ ≤ C) →
    chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • boxIntegrand p y c) =
      chamberFunctional p γ w ρ M τ r (fun c ↦ Φ c • boxIntegrand p y' c)

omit [LinearOrder (BoxSpinor B s)] in
theorem BoxEquiv.refl (y : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)) :
    BoxEquiv γ w ρ M τ₀ y y :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ rfl

omit [LinearOrder (BoxSpinor B s)] in
theorem BoxEquiv.trans
    {y y' y'' : ExteriorAlgebra (BoxCoeff n r) (BoxSpinor B s ×ₗ Fin 2 → BoxCoeff n r)}
    (h : BoxEquiv γ w ρ M τ₀ y y') (h' : BoxEquiv γ w ρ M τ₀ y' y'') :
    BoxEquiv γ w ρ M τ₀ y y'' :=
  fun X _ _ _ _ p τ hp hτ hr Φ hΦ hC ↦
    (h X p τ hp hτ hr Φ hΦ hC).trans (h' X p τ hp hτ hr Φ hΦ hC)

variable {γ w ρ M} in
/-- **One elimination of the fields of a layer of the box, valid on every torus at once**
([LP1, eq:diag-thin-layer-identity], transported): let `L`, `T'` be disjoint sets of chamber sites
of the box, with matching sites `m x` deep in the box satisfying the hypotheses of the field
elimination for `boxDirac` with coefficients tracked in `R₀`. Then every element `y` generated by
the fields over `L ∪ T'` has **one** element `y'` generated by the fields over `T'` with the same
functional on every torus (`BoxEquiv`). -/
theorem exists_boxIntegrand_layer_eq (R₀ : Subring (BoxCoeff n r))
    (L T' : Finset ({x // x ∈ B} × SignedPerm (Fin (n + 1))))
    (m : {x // x ∈ B} × SignedPerm (Fin (n + 1)) → {x // x ∈ B} × SignedPerm (Fin (n + 1)))
    (hLT : Disjoint L T')
    (hD : ∀ x ∈ L, ∀ i : BoxSpinor B s, i.1 ≠ x → i.1 ∉ T' → ∀ β,
      boxDirac r γ w ρ M τ₀ i (boxFiber (m x) β) = 0 ∧
        boxDirac r γ w ρ M τ₀ (boxFiber (m x) β) i = 0)
    (hW : ∀ x ∈ L, IsUnit ((boxDirac r γ w ρ M τ₀).submatrix (boxFiber x) (boxFiber (m x))).det)
    (hW' : ∀ x ∈ L, IsUnit ((boxDirac r γ w ρ M τ₀).submatrix (boxFiber (m x)) (boxFiber x)).det)
    (hDR : ∀ x ∈ L, ∀ i : BoxSpinor B s, i.1 ∈ T' → ∀ β,
      boxDirac r γ w ρ M τ₀ i (boxFiber (m x) β) ∈ R₀ ∧
        boxDirac r γ w ρ M τ₀ (boxFiber (m x) β) i ∈ R₀)
    (hWR : ∀ x ∈ L, ∀ α β,
      ((boxDirac r γ w ρ M τ₀).submatrix (boxFiber x) (boxFiber (m x)))⁻¹ α β ∈ R₀ ∧
        ((boxDirac r γ w ρ M τ₀).submatrix (boxFiber (m x)) (boxFiber x))⁻¹ α β ∈ R₀)
    (hdeep : ∀ x ∈ L, IsDeepIn B (m x).1.1)
    {y : ExteriorAlgebra R₀ (BoxSpinor B s ×ₗ Fin 2 → R₀)}
    (hy : y ∈ Algebra.adjoin R₀ ((fun q ↦ ι R₀ (Pi.basisFun R₀ (BoxSpinor B s ×ₗ Fin 2) q)) ''
      {q | (ofLex q).1.1 ∈ L ∪ T'})) :
    ∃ y' ∈ Algebra.adjoin R₀ ((fun q ↦ ι R₀ (Pi.basisFun R₀ (BoxSpinor B s ×ₗ Fin 2) q)) ''
        {q | (ofLex q).1.1 ∈ T'}),
      BoxEquiv γ w ρ M τ₀ (mapRingHom R₀.subtype y) (mapRingHom R₀.subtype y') := by
  classical
  exact (exists_mapRingHom_forall_motion_eq_of_mem_adjoin (A := ℂ) R₀ Prod.fst
    boxFiber (fun i ↦ ⟨i.2, rfl⟩) (boxDirac r γ w ρ M τ₀) L T' m hLT hD hW hW' hDR hWR hy).elim
    fun y' hy' ↦ ⟨y', hy'.1, fun X _ _ _ _ p τ hp hτ hr Φ hΦ hΦC ↦ hΦC.elim fun C hC ↦
      hy'.2 (boxFunctional p γ w ρ M τ hr hΦ hC)
        ((isMotionFunctional_boxFunctional p γ w ρ M τ τ₀ hr hp hτ hΦ hC).mono
          fun _ ⟨x, hx, β, hq⟩ ↦ hq ▸ hdeep x hx)⟩

end Layer

end AbelianGauge
