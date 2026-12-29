/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ReducedRows
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainCritical
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.SpecialUnitaryPi
public import GibbsMeasure.Mathlib.Analysis.Complex.RealLine

public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.TracelessSelfAdjoint

/-!
# The class `𝔘′_k(r)`, the axial critical representative and its holomorphic continuation

`YM3/YM3_main.tex` @5d883a6 (YM3), the canonical critical background, L30133–30322 (level-`k`
units `η = L^{-k}`, `ξ_j = L^{j-k}`, L30139; Theorem I-58-22, L30228–30311), on the existing
tower (`towerSize`, depth `K` = YM3's `k`; YM3's region `Ω_j` is `Ω j`, carrier level `i` is YM3's
level `K - i`):

* `LatticeGauge.guardedRegularSet e S L ε εl Ω k P B`: the regularity class `domainRegularSet`
  with prescribed plaquettes `P` and links `B` instead of those meeting a region
  (`domainRegularSet_eq_guardedRegularSet`, `rfl`);
* `LatticeGauge.fullLinks e Ω₀` (YM3 L30194): the links all plaquettes containing which are inner
  (all corners in `Ω₀`);
* `LatticeGauge.LargeField.regularCriticalDomain L N K Ω r`: YM3's class `𝔘′_k(r)` (L30192–30199):
  `|∂U(p) - I| < r η² 𝖫(p)⁻²` at the inner plaquettes and `|(D_Uᵀ ∂U)(b)| < r η² 𝖫(b)⁻³` at the
  full links, `D_Uᵀ ∂U` Bałaban's divergence including scalar parts (`plaquetteDivergence`, the
  transpose (I-2-5) of YM3 L2877–2882), printed form `mem_regularCriticalDomain_iff`;
* `LatticeGauge.LargeField.rowFieldOfReal`, `realRowExp`, `rowExp`: real row fields as complex
  ones, and the perturbed datum `e^{iB} V₀` (L30257–30259) for real and complex `B`;
* `LatticeGauge.LargeField.IsAxialCritical`, `axialCriticalDefined`, `axialCritical`: YM3's
  unique axial representative `U°(B)` (L30247–30262): the configuration on the inner bonds of
  `Ω₀` (identity elsewhere) which is critical over the datum (`reducedCriticalSet`), lies in
  `𝔘′_k(a_orb)` and in the free-node axial gauge `Ax°(𝐁^♭, I)` (`IsFreeNodeAxial` at `U₀ = 1`).
  Its domain is the `∃!` of these defining conditions (rs113 §1.2); off it the value is `1`;
* `LatticeGauge.LargeField.IsBackgroundContinuation`, `backgroundContinuationDefined`,
  `backgroundContinuation`: YM3's `Φ_{V₀}` (L30266–30269): a holomorphic map from the complex row
  ball of radius `r_G` to `SL(n, ℂ)`-valued configurations equal to `U°(B)` at every real `B` of
  the ball; its value at `B` is that of a chosen such map, the domain records the ball and the
  existence. Two continuations agree on the ball (`eqOn_of_isBackgroundContinuation`, the
  uniqueness half of "exactly one holomorphic map": a complex row field is `X + iY` with real
  `X, Y`, `exists_rowFieldOfReal_add_I_smul`, and the identity theorem along the line `X + zY`),
  so the value does not depend on the choice (`backgroundContinuation_eqOn`).

Witnesses: the flat field lies in `𝔘′_k(r)` for `r > 0` (`one_mem_regularCriticalDomain`); it is
the axial critical representative over the datum of the empty region sequence, where the domain
holds (`axialCriticalDefined_empty`, `axialCritical_empty`); the constant continuation `1` is a
continuation there (`backgroundContinuationDefined_empty`).

NOT here (owed, lgt Divergences YM3-CRITICAL-BACKGROUND): Theorem I-58-22 itself (nonemptiness
of the critical orbit in `𝔘′_k(a_orb)`, the uniqueness of its axial representative, i.e.
`axialCriticalDefined`, and the existence of the continuation, at the source's constants); the
locality of the reduced datum map and of `Ax°` on the inner bonds; the coordinates `A, h, λ`
of `Φ_{V₀}` (they need the mean-Landau projection, `𝒬` and `B_♮` of (3.1)–(3.2)).
-/

@[expose] public section

open Finset

namespace LatticeGauge

/-! ### The regularity class with prescribed plaquettes and links -/

section Guarded

variable {X ι A : Type*} [AddCommGroup X] [DecidableEq X] [LinearOrder ι] [CStarAlgebra A]
  (e : ι → X)

/-- **The regularity class on prescribed plaquettes and links**: the conditions of the
regularity class of a domain sequence (`domainRegularSet`: `|U(∂p) - 1| < ε_j L^{-2j}` and
`|S(U)(b)| < εl_j L^{-3j}`, `j` the layer) on the plaquettes of `P` and the links of `B`. The class
`domainRegularSet` is the instance at the plaquettes and links meeting a region
(`domainRegularSet_eq_guardedRegularSet`); YM3's `𝔘′_k(r)` is the instance at the inner
plaquettes and the full links (`LargeField.regularCriticalDomain`). -/
def guardedRegularSet (S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (L : ℕ)
    (ε εl : ℕ → ℝ) (Ω : ℕ → Finset X) (k : ℕ) (P : Set (LatticePlaquette X ι))
    (B : Set (LatticeLink X ι)) : Set (LatticeLink X ι → unitary A) :=
  {U | (∀ p ∈ P, ‖((plaquetteHolonomy e U p : unitary A) : A) - 1‖ <
      ε (plaquetteLayer e k Ω p) * levelSpacing L (plaquetteLayer e k Ω p) ^ 2) ∧
    ∀ l ∈ B, ‖S U l‖ < εl (linkLayer e k Ω l) * levelSpacing L (linkLayer e k Ω l) ^ 3}

/-- **The regularity class of a domain sequence is the guarded class at the plaquettes and links
meeting the region.** -/
theorem domainRegularSet_eq_guardedRegularSet
    (S : (LatticeLink X ι → unitary A) → LatticeLink X ι → A) (L : ℕ) (ε εl : ℕ → ℝ)
    (Ω : ℕ → Finset X) (k : ℕ) (Y : Set X) :
    domainRegularSet e S L ε εl Ω k Y =
      guardedRegularSet e S L ε εl Ω k {p | p.Meets e Y} {l | l.Meets e Y} :=
  rfl

/-- **The full links** of a set of sites `Ω₀` (YM3 L30194: "A bond is full if all incident
plaquettes are inner"): every plaquette containing the link has all its corners in `Ω₀`. -/
def fullLinks (Ω₀ : Set X) : Set (LatticeLink X ι) :=
  {l | ∀ p : LatticePlaquette X ι, l ∈ p.links e → p.corners e ⊆ Ω₀}

end Guarded

section Divergence

variable {X ι A : Type*} [AddCommGroup X] [Fintype ι] [LinearOrder ι] [CStarAlgebra A]
  (e : ι → X)

/-- **Bałaban's `D⋆ ∂U` at the spacing `η > 0` is `η⁻¹` times its value at the unit spacing**:
`|D⋆_η ∂U| < α` iff `|D⋆_1 ∂U| < α η`. -/
theorem norm_plaquetteDivergence_lt_iff {η : ℝ} (hη : 0 < η) (α : ℝ)
    (U : LatticeLink X ι → unitary A) (l : LatticeLink X ι) :
    ‖plaquetteDivergence e η U l‖ < α ↔ ‖plaquetteDivergence e 1 U l‖ < α * η := by
  simp only [plaquetteDivergence, inv_one, one_smul, norm_smul, norm_inv, Real.norm_eq_abs,
    abs_of_pos hη]
  rw [inv_mul_lt_iff₀ hη, mul_comm]

end Divergence

namespace LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K : ℕ}

/-! ### YM3's class `𝔘′_k(r)` -/

section Class

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

variable (L N K) in
/-- **YM3's class `𝔘′_k(r)`** (YM3 L30192–30199) of a region sequence `Ω` (`Ω 0 = Ω₀`), at depth
`K` (YM3's `k`): the fields with `|∂U(p) - I| < r L^{-2j(p)}` at the inner plaquettes (all corners
in `Ω₀`) and `|(D_Uᵀ ∂U)(b)| < r L^{-3j(b)}` at the full links (`fullLinks`), `D_Uᵀ ∂U` at the unit
spacing (`plaquetteDivergence … 1`, scalar parts included) and `j` the largest `j` with a corner
or end point in `Ω_j` (`plaquetteLayer`, `linkLayer`). In YM3's units (`η = L^{-K}`,
`𝖫 = ξ_j = L^{j-K}`) these are the printed bounds `r η² 𝖫(p)⁻²` and `r η² 𝖫(b)⁻³` for the
divergence at the spacing `η` (`mem_regularCriticalDomain_iff`). YM3's configurations live on the
inner bonds; these conditions read only them. -/
def regularCriticalDomain (Ω : ℕ → Finset (BareSite ι L N K)) (r : ℝ) :
    Set (LevelField ι n L N K) :=
  {U | toUnitaryLevelField U ∈ guardedRegularSet (Pi.single · 1)
    (plaquetteDivergence (Pi.single · 1) 1) L (fun _ ↦ r) (fun _ ↦ r) Ω K
    {p | p.corners (Pi.single · 1) ⊆ ↑(Ω 0)} (fullLinks (Pi.single · 1) ↑(Ω 0))}

/-- The plaquette threshold of `𝔘′_k(r)` in YM3's units: `r L^{-2j} = r η² (L^j η)⁻²`. -/
theorem mul_levelSpacing_sq_eq {η : ℝ} (hη : η ≠ 0) (r : ℝ) (j : ℕ) :
    r * levelSpacing L j ^ 2 = r * η ^ 2 * ((L : ℝ) ^ j * η)⁻¹ ^ 2 := by
  simp only [levelSpacing]
  field_simp

/-- The link threshold of `𝔘′_k(r)` in YM3's units: `r η² (L^j η)⁻³ η = r L^{-3j}`. -/
theorem mul_sq_mul_inv_pow_three_mul_eq {η : ℝ} (hη : η ≠ 0) (r : ℝ) (j : ℕ) :
    r * η ^ 2 * ((L : ℝ) ^ j * η)⁻¹ ^ 3 * η = r * levelSpacing L j ^ 3 := by
  simp only [levelSpacing]
  field_simp

/-- **YM3's class `𝔘′_k(r)` in its printed form** (YM3 L30196–30199): with `η = L^{-K}` and
`𝖫 = L^j η` (`ξ_j = L^{j-K}`, L30139) at the layer `j` of the plaquette or link,
`|∂U(p) - I| < r η² 𝖫(p)⁻²` at the inner plaquettes and `|(D_Uᵀ ∂U)(b)| < r η² 𝖫(b)⁻³` at the
full links, the divergence at the spacing `η` (I-2-5). -/
theorem mem_regularCriticalDomain_iff [NeZero L] {Ω : ℕ → Finset (BareSite ι L N K)} {r : ℝ}
    {U : LevelField ι n L N K} :
    U ∈ regularCriticalDomain L N K Ω r ↔
      (∀ p : LatticePlaquette (BareSite ι L N K) ι, p.corners (Pi.single · 1) ⊆ ↑(Ω 0) →
        ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < r * levelSpacing L K ^ 2 *
            ((L : ℝ) ^ plaquetteLayer (Pi.single · 1) K Ω p * levelSpacing L K)⁻¹ ^ 2) ∧
      ∀ b ∈ fullLinks (Pi.single · 1) (↑(Ω 0) : Set (BareSite ι L N K)),
        ‖plaquetteDivergence (Pi.single · 1) (levelSpacing L K) (toUnitaryLevelField U) b‖ <
          r * levelSpacing L K ^ 2 *
            ((L : ℝ) ^ linkLayer (Pi.single · 1) K Ω b * levelSpacing L K)⁻¹ ^ 3 := by
  have hη : 0 < levelSpacing L K := levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K
  simp only [regularCriticalDomain, guardedRegularSet, Set.mem_ofPred_eq]
  refine and_congr (forall_congr' fun p ↦ ?_) (forall_congr' fun b ↦ ?_)
  · rw [← mul_levelSpacing_sq_eq hη.ne']
  · rw [norm_plaquetteDivergence_lt_iff _ hη, mul_sq_mul_inv_pow_three_mul_eq hη.ne']

/-- **Witness of `𝔘′_k(r)`: the flat field lies in it** for `r > 0` (its plaquette products are
`I` and its divergence vanishes, `plaquetteDivergence_one`). -/
theorem one_mem_regularCriticalDomain [NeZero L] (Ω : ℕ → Finset (BareSite ι L N K)) {r : ℝ}
    (hr : 0 < r) : (1 : LevelField ι n L N K) ∈ regularCriticalDomain L N K Ω r := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  simp only [regularCriticalDomain, guardedRegularSet, Set.mem_ofPred_eq, toUnitaryLevelField_one]
  refine ⟨fun p _ ↦ ?_, fun l _ ↦ ?_⟩
  · simp only [plaquetteHolonomy, squareHolonomy, Pi.one_apply, mul_one, inv_one,
      OneMemClass.coe_one, sub_self, norm_zero]
    exact mul_pos hr (pow_pos (levelSpacing_pos hL _) 2)
  · rw [plaquetteDivergence_one, norm_zero]
    exact mul_pos hr (pow_pos (levelSpacing_pos hL _) 3)

end Class

/-! ### The perturbed datum -/

section Rows

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] in
/-- **A real row field as a complex one**: a field of traceless self-adjoint matrices (YM3's
`𝔤`-valued rows, L30150) is a field of traceless matrices (`𝔤^c = 𝔤 ⊕ i𝔤`, `RowField`). -/
def rowFieldOfReal {R : RowFamily ι L N K} (B : RowIndex R → Matrix.tracelessSelfAdjoint n) :
    RowField n R :=
  fun c ↦ ⟨(B c : Matrix n n ℂ),
    LinearMap.mem_ker.2 (Matrix.mem_tracelessSelfAdjoint.1 (B c).2).2⟩

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] in
@[simp]
theorem coe_rowFieldOfReal_apply {R : RowFamily ι L N K}
    (B : RowIndex R → Matrix.tracelessSelfAdjoint n) (c : RowIndex R) :
    (rowFieldOfReal B c : Matrix n n ℂ) = B c :=
  rfl

omit [Fintype ι] [LinearOrder ι] in
/-- **The perturbed real datum** `e^{iB} V₀` (YM3 Theorem I-58-22, L30257–30259):
`e^{iB(c)} V₀(c)` on the positive rows (inversion on the reversed rows) for a real row field
`B`. -/
noncomputable def realRowExp {R : RowFamily ι L N K} (V₀ : RealDatum n R)
    (B : RowIndex R → Matrix.tracelessSelfAdjoint n) : RealDatum n R :=
  fun c ↦ Matrix.specialUnitaryGroup.expI (B c) * V₀ c

omit [Fintype ι] [LinearOrder ι] in
/-- **The perturbed datum at a complex row field** `B` (YM3 L30304–30305:
`M_{𝐁^♭}(Φ_{V₀}(B)) = e^{iB} V₀`): `e^{iB(c)} V₀(c)` in `GL(n, ℂ)`. -/
noncomputable def rowExp {R : RowFamily ι L N K} (V₀ : RealDatum n R) (B : RowField n R) :
    RowIndex R → (Matrix n n ℂ)ˣ :=
  fun c ↦ expUnit (Complex.I • (B c : Matrix n n ℂ)) *
    Unitary.toUnits (Matrix.specialUnitaryGroup.toUnitary (V₀ c))

omit [Fintype ι] [LinearOrder ι] in
/-- **At a real row field the complex perturbed datum is the real one.** -/
theorem coe_rowExp_rowFieldOfReal {R : RowFamily ι L N K} (V₀ : RealDatum n R)
    (B : RowIndex R → Matrix.tracelessSelfAdjoint n) (c : RowIndex R) :
    (rowExp V₀ (rowFieldOfReal B) c : Matrix n n ℂ) = (realRowExp V₀ B c : Matrix n n ℂ) := by
  simp [rowExp, realRowExp]

omit [Fintype ι] [LinearOrder ι] [DecidableEq n] in
/-- **`rowFieldOfReal` along the real line through two real fields**: `X + t Y` (`t` real) as a
complex row field. -/
theorem rowFieldOfReal_add_ofReal_smul {R : RowFamily ι L N K}
    (X Y : RowIndex R → Matrix.tracelessSelfAdjoint n) (t : ℝ) :
    rowFieldOfReal X + (t : ℂ) • rowFieldOfReal Y = rowFieldOfReal (X + t • Y) := by
  funext c
  apply Subtype.ext
  change (X c : Matrix n n ℂ) + (t : ℂ) • (Y c : Matrix n n ℂ) =
    (X c : Matrix n n ℂ) + ((t • Y c : Matrix.tracelessSelfAdjoint n) : Matrix n n ℂ)
  rw [Submodule.coe_smul, Complex.coe_smul]

omit [Fintype ι] [LinearOrder ι] in
/-- **A complex row field is `X + iY` with real `X, Y`** (`𝔤^c = 𝔤 ⊕ i𝔤`, YM3 L30150):
`X(c)` and `Y(c)` are the real and imaginary parts `realPart`, `imaginaryPart` of `B(c)` (the
hermitian parts of `B(c)` and `-iB(c)`), traceless with `B(c)`, and `‖X‖ ≤ ‖B‖` for the sup of
the operator norms. -/
theorem exists_rowFieldOfReal_add_I_smul {R : RowFamily ι L N K} (B : RowField n R) :
    ∃ X Y : RowIndex R → Matrix.tracelessSelfAdjoint n,
      rowFieldOfReal X + Complex.I • rowFieldOfReal Y = B ∧ ‖rowFieldOfReal X‖ ≤ ‖B‖ := by
  have htr : ∀ c, Matrix.trace (B c : Matrix n n ℂ) = 0 := fun c ↦ LinearMap.mem_ker.1 (B c).2
  have htrR (c) : (realPart (B c : Matrix n n ℂ) : Matrix n n ℂ).trace = 0 := by
    change ((selfAdjointPartL ℝ (Matrix n n ℂ) _ : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0
    rw [Matrix.trace_selfAdjointPartL, htr c, Complex.zero_re, Complex.ofReal_zero]
  have htrI (c) : (imaginaryPart (B c : Matrix n n ℂ) : Matrix n n ℂ).trace = 0 := by
    rw [← neg_neg (imaginaryPart _), ← realPart_I_smul, AddSubgroup.coe_neg, Matrix.trace_neg]
    change -((selfAdjointPartL ℝ (Matrix n n ℂ) _ : selfAdjoint (Matrix n n ℂ)) :
      Matrix n n ℂ).trace = 0
    rw [Matrix.trace_selfAdjointPartL, Matrix.trace_smul, htr c, smul_zero,
      Complex.zero_re, Complex.ofReal_zero, neg_zero]
  refine ⟨fun c ↦ ⟨(realPart (B c : Matrix n n ℂ) : Matrix n n ℂ),
      Matrix.mem_tracelessSelfAdjoint.2 ⟨(realPart (B c : Matrix n n ℂ)).2, htrR c⟩⟩,
    fun c ↦ ⟨(imaginaryPart (B c : Matrix n n ℂ) : Matrix n n ℂ),
      Matrix.mem_tracelessSelfAdjoint.2 ⟨(imaginaryPart (B c : Matrix n n ℂ)).2, htrI c⟩⟩, ?_, ?_⟩
  · funext c
    apply Subtype.ext
    exact realPart_add_I_smul_imaginaryPart (B c : Matrix n n ℂ)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun c ↦ ?_
    have hc : ‖(B c : Matrix n n ℂ)‖ ≤ ‖B‖ := norm_le_pi_norm B c
    change ‖(realPart (B c : Matrix n n ℂ) : Matrix n n ℂ)‖ ≤ ‖B‖
    exact (norm_coe_realPart_le (B c : Matrix n n ℂ)).trans hc

end Rows

/-! ### The axial critical representative -/

section Axial

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

variable (L N K) in
/-- **The defining conditions of YM3's axial critical representative** `U°` over a real reduced
datum `V` (YM3 Theorem I-58-22, L30247–30262; criticality L30182–30185, the class L30192–30199,
the axial gauge L30190–30191): `U` is a configuration on the inner bonds of `Ω₀` (extended by the
identity: `U = 1` on every link with an end point outside `Ω₀`), it is critical over `V`
(`reducedCriticalSet` with the one-step maps `A`, YM3's `𝓜`), it lies in `𝔘′_k(a_orb)`
(`regularCriticalDomain`) and in the free-node axial gauge `Ax°(𝐁^♭, I)` for the combs of the
order `o` (`IsFreeNodeAxial` at `U₀ = 1`). -/
def IsAxialCritical (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (V : RealDatum n (reducedRows L N K Ω)) (U : LevelField ι n L N K) : Prop :=
  (∀ b : LatticeLink (BareSite ι L N K) ι,
      ¬ (b.site ∈ Ω 0 ∧ b.site + Pi.single b.dir 1 ∈ Ω 0) → U b = 1) ∧
    U ∈ reducedCriticalSet L N K Ω A (fun i b ↦ V ⟨i, b⟩) ∧
    U ∈ regularCriticalDomain L N K Ω aorb ∧
    IsFreeNodeAxial L N K o Ω (reducedRows L N K Ω) A 1 U

variable (L N K) in
/-- **The domain of the axial critical representative** over `V`: exactly one configuration
satisfies the defining conditions (`IsAxialCritical`). YM3 Theorem I-58-22 asserts it at the
data `e^{iB} V₀`, `B` real in the row ball, at the constant `a_orb` it produces (owed). -/
def axialCriticalDefined (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (V : RealDatum n (reducedRows L N K Ω)) : Prop :=
  ∃! U, IsAxialCritical L N K o Ω A aorb V U

variable (L N K) in
open Classical in
/-- **YM3's axial critical representative** `U°` over a real reduced datum `V` (YM3 Theorem
I-58-22, L30260–30262: the unique axial representative of the critical orbit in `𝔘′_k(a_orb)`;
at `V = e^{iB} V₀` it is `U°(B)`, and `U₀ = U°(0)`): the unique configuration satisfying the
defining conditions on their domain (`axialCriticalDefined`), the flat field `1` off it. It is
the solution of the defining equations, not a minimiser. -/
noncomputable def axialCritical (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb : ℝ)
    (V : RealDatum n (reducedRows L N K Ω)) : LevelField ι n L N K :=
  if h : axialCriticalDefined L N K o Ω A aorb V then h.exists.choose else 1

/-- **On its domain the axial critical representative satisfies the defining conditions.** -/
theorem isAxialCritical_axialCritical {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb : ℝ}
    {V : RealDatum n (reducedRows L N K Ω)} (h : axialCriticalDefined L N K o Ω A aorb V) :
    IsAxialCritical L N K o Ω A aorb V (axialCritical L N K o Ω A aorb V) := by
  simp only [axialCritical, h, ↓reduceDIte]
  exact h.exists.choose_spec

/-- **On its domain the axial critical representative is the only solution** of the defining
conditions. -/
theorem eq_axialCritical {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb : ℝ}
    {V : RealDatum n (reducedRows L N K Ω)} (h : axialCriticalDefined L N K o Ω A aorb V)
    {U : LevelField ι n L N K} (hU : IsAxialCritical L N K o Ω A aorb V U) :
    U = axialCritical L N K o Ω A aorb V :=
  h.unique hU (isAxialCritical_axialCritical h)

/-- Off its domain the axial critical representative is the flat field. -/
theorem axialCritical_of_not {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb : ℝ}
    {V : RealDatum n (reducedRows L N K Ω)} (h : ¬ axialCriticalDefined L N K o Ω A aorb V) :
    axialCritical L N K o Ω A aorb V = 1 := by
  simp only [axialCritical, h, ↓reduceDIte]

/-- The empty region sequence has no reduced rows. -/
theorem reducedRows_empty (i : Fin (K + 1)) :
    reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i = ∅ := by
  ext b
  simp [mem_reducedRows]

/-- **Witness of the defining conditions**: over a datum of the empty region sequence (it has no
rows) the flat field satisfies them, for `a_orb > 0`. -/
theorem isAxialCritical_one_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ}
    (haorb : 0 < aorb)
    (V : RealDatum n (reducedRows L N K fun _ ↦ (∅ : Finset (BareSite ι L N K)))) :
    IsAxialCritical L N K o (fun _ ↦ ∅) A aorb V 1 := by
  refine ⟨fun _ _ ↦ rfl, ?_, one_mem_regularCriticalDomain _ haorb,
    isFreeNodeAxial_self o _ _ A 1⟩
  have hV : (fun i (b : ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i)) ↦
      V ⟨i, b⟩) = fun (i : Fin (K + 1))
        (b : ↥(reducedRows L N K (fun _ ↦ (∅ : Finset (BareSite ι L N K))) i)) ↦
          finestAverage L N i (1 : LevelField ι n L N K) b.1 A := by
    funext i b
    exact absurd b.2 (Finset.eq_empty_iff_forall_notMem.1 (reducedRows_empty i) b.1)
  rw [hV]
  exact one_mem_reducedCriticalSet _ A

/-- **Witness of the domain**: over a datum of the empty region sequence the flat field is the
only solution of the defining conditions (every configuration is the identity off the inner
bonds, and there are none). -/
theorem axialCriticalDefined_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ}
    (haorb : 0 < aorb)
    (V : RealDatum n (reducedRows L N K fun _ ↦ (∅ : Finset (BareSite ι L N K)))) :
    axialCriticalDefined L N K o (fun _ ↦ ∅) A aorb V :=
  ⟨1, isAxialCritical_one_empty o A haorb V, fun U hU ↦ funext fun b ↦ hU.1 b (by simp)⟩

/-- Over a datum of the empty region sequence the axial critical representative is flat. -/
theorem axialCritical_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ}
    (haorb : 0 < aorb)
    (V : RealDatum n (reducedRows L N K fun _ ↦ (∅ : Finset (BareSite ι L N K)))) :
    axialCritical L N K o (fun _ ↦ ∅) A aorb V = 1 :=
  (eq_axialCritical (axialCriticalDefined_empty o A haorb V)
    (isAxialCritical_one_empty o A haorb V)).symm

end Axial

/-! ### The holomorphic continuation `Φ_{V₀}` -/

section Continuation

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] [NeZero L] [NeZero N]

variable (L N K) in
/-- **The defining conditions of YM3's continuation** `Φ_{V₀}` (YM3 Theorem I-58-22,
L30266–30269): `Φ` is holomorphic on the complex row ball `𝓑 = {B : sup|B| < r_G}` (the norm of
`RowField`, the sup of the operator norms, L30150), takes values in `SL(n, ℂ)` there
(`specialLinearUnits`), and equals `U°(B)` (`axialCritical` over `e^{iB} V₀`, `realRowExp`) at
every real `B` of the ball (`rowFieldOfReal`). -/
def IsBackgroundContinuation (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω))
    (Φ : RowField n (reducedRows L N K Ω) → LatticeLink (BareSite ι L N K) ι →
      (Matrix n n ℂ)ˣ) : Prop :=
  DifferentiableOn ℂ (fun B l ↦ (Φ B l : Matrix n n ℂ)) (Metric.ball 0 rG) ∧
    (∀ B ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG, ∀ l,
      Φ B l ∈ specialLinearUnits n) ∧
    ∀ B : RowIndex (reducedRows L N K Ω) → Matrix.tracelessSelfAdjoint n,
      rowFieldOfReal B ∈ Metric.ball 0 rG → ∀ l,
        (Φ (rowFieldOfReal B) l : Matrix n n ℂ) =
          (axialCritical L N K o Ω A aorb (realRowExp V₀ B) l : Matrix n n ℂ)

variable (L N K) in
/-- **The domain of YM3's continuation** at a complex row field `B`: `B` lies in the row ball of
radius `r_G` and a continuation exists (`IsBackgroundContinuation`). Its uniqueness on the ball
(YM3: "exactly one holomorphic map") is `eqOn_of_isBackgroundContinuation`. -/
def backgroundContinuationDefined (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) (B : RowField n (reducedRows L N K Ω)) : Prop :=
  B ∈ Metric.ball 0 rG ∧ ∃ Φ, IsBackgroundContinuation L N K o Ω A aorb rG V₀ Φ

variable (L N K) in
open Classical in
/-- **YM3's holomorphic continuation** `Φ_{V₀}(B)` of the axial critical representative (YM3
Theorem I-58-22, L30266–30269) at a complex row field `B`: the value at `B` of a continuation
(`IsBackgroundContinuation`) when one exists, the identity configuration otherwise. -/
noncomputable def backgroundContinuation (o : List ι) (Ω : ℕ → Finset (BareSite ι L N K))
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) (aorb rG : ℝ)
    (V₀ : RealDatum n (reducedRows L N K Ω)) (B : RowField n (reducedRows L N K Ω)) :
    LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ :=
  if h : ∃ Φ, IsBackgroundContinuation L N K o Ω A aorb rG V₀ Φ then h.choose B else 1

/-- **When a continuation exists, `backgroundContinuation` is one.** -/
theorem isBackgroundContinuation_backgroundContinuation {o : List ι}
    {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)}
    (h : ∃ Φ, IsBackgroundContinuation L N K o Ω A aorb rG V₀ Φ) :
    IsBackgroundContinuation L N K o Ω A aorb rG V₀
      (backgroundContinuation L N K o Ω A aorb rG V₀) := by
  have e : backgroundContinuation L N K o Ω A aorb rG V₀ = h.choose := by
    funext B
    simp only [backgroundContinuation, h, ↓reduceDIte]
  rw [e]
  exact h.choose_spec

/-- **The continuation is unique on the ball** (YM3 Theorem I-58-22, L30266–30269: "There is
exactly one holomorphic map `Φ_{V₀}` from the complex row ball … with `Φ_{V₀}(B) = U°(B)` for
every real `B ∈ 𝓑`"; the uniqueness half): two continuations agree on the complex row ball. At
`B = X + iY` (`X, Y` real, `‖X‖ ≤ ‖B‖`, `exists_rowFieldOfReal_add_I_smul`) their difference is
holomorphic on the convex ball and vanishes at the real points `X + tY` of the line through `X`,
hence at `B` (`DifferentiableOn.eqOn_of_forall_real_line`). -/
theorem eqOn_of_isBackgroundContinuation {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)}
    {Φ Ψ : RowField n (reducedRows L N K Ω) → LatticeLink (BareSite ι L N K) ι →
      (Matrix n n ℂ)ˣ}
    (hΦ : IsBackgroundContinuation L N K o Ω A aorb rG V₀ Φ)
    (hΨ : IsBackgroundContinuation L N K o Ω A aorb rG V₀ Ψ) :
    Set.EqOn Φ Ψ (Metric.ball 0 rG) := by
  intro B hB
  have : CompleteSpace (LatticeLink (BareSite ι L N K) ι → Matrix n n ℂ) :=
    FiniteDimensional.complete ℂ _
  obtain ⟨X, Y, hXY, hX⟩ := exists_rowFieldOfReal_add_I_smul B
  have hx : rowFieldOfReal X ∈ Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG := by
    rw [mem_ball_zero_iff] at hB ⊢
    exact hX.trans_lt hB
  have hz : rowFieldOfReal X + Complex.I • rowFieldOfReal Y ∈
      Metric.ball (0 : RowField n (reducedRows L N K Ω)) rG := by
    rw [hXY]
    exact hB
  have key := hΦ.1.eqOn_of_forall_real_line hΨ.1 Metric.isOpen_ball (convex_ball 0 rG) hx
    (fun t ht ↦ by
      rw [rowFieldOfReal_add_ofReal_smul] at ht ⊢
      funext l
      exact (hΦ.2.2 _ ht l).trans (hΨ.2.2 _ ht l).symm) hz
  rw [hXY] at key
  funext l
  exact Units.ext (congrFun key l)

/-- **Any continuation is `backgroundContinuation` on the ball** (the uniqueness of
`eqOn_of_isBackgroundContinuation`): the chosen continuation does not depend on the choice. -/
theorem backgroundContinuation_eqOn {o : List ι} {Ω : ℕ → Finset (BareSite ι L N K)}
    {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j} {aorb rG : ℝ}
    {V₀ : RealDatum n (reducedRows L N K Ω)}
    {Φ : RowField n (reducedRows L N K Ω) → LatticeLink (BareSite ι L N K) ι →
      (Matrix n n ℂ)ˣ}
    (hΦ : IsBackgroundContinuation L N K o Ω A aorb rG V₀ Φ) :
    Set.EqOn (backgroundContinuation L N K o Ω A aorb rG V₀) Φ (Metric.ball 0 rG) :=
  eqOn_of_isBackgroundContinuation (isBackgroundContinuation_backgroundContinuation ⟨Φ, hΦ⟩) hΦ

/-- **Witness of the continuation**: over the empty region sequence the constant identity map is
a continuation, for `a_orb > 0`. -/
theorem isBackgroundContinuation_one_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ}
    (haorb : 0 < aorb) (rG : ℝ)
    (V₀ : RealDatum n (reducedRows L N K fun _ ↦ (∅ : Finset (BareSite ι L N K)))) :
    IsBackgroundContinuation L N K o (fun _ ↦ ∅) A aorb rG V₀ fun _ _ ↦ 1 := by
  refine ⟨differentiableOn_const _, fun _ _ _ ↦ Subgroup.one_mem _, fun B _ l ↦ ?_⟩
  rw [axialCritical_empty o A haorb]
  simp

/-- **Witness of the domain of the continuation**: over the empty region sequence, at the
centre of a row ball of positive radius. -/
theorem backgroundContinuationDefined_empty [Nonempty n] (o : List ι)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {aorb : ℝ}
    (haorb : 0 < aorb) {rG : ℝ} (hrG : 0 < rG)
    (V₀ : RealDatum n (reducedRows L N K fun _ ↦ (∅ : Finset (BareSite ι L N K)))) :
    backgroundContinuationDefined L N K o (fun _ ↦ ∅) A aorb rG V₀ 0 :=
  ⟨Metric.mem_ball_self hrG, _, isBackgroundContinuation_one_empty o A haorb rG V₀⟩

end Continuation

end LargeField

end LatticeGauge
