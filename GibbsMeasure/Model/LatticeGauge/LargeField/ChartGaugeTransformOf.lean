/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransportInstances

/-!
# The gauge of CMP 98 (106) over a block transport

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.

T. Bałaban, CMP 98 (1985), 17, §C, (101)–(108), PDF pp. 32–33: the gauge transformation `u` of
(106) is written with the contour variables `U(Γ_{y,x})` from the centre `y` of a block to its
sites `x`. Here the same construction is written over a TRANSPORT `T` with values in a group `G`
(mapped to the units of `A` by `φ`), read as `W(V)(y, x)`: CMP 98 (52) for the axial word
(`blockTransport`), CMP 109 (0.11) for the averaged contour variable
(`specialUnitaryContourLieMean`). The definitions of `ChartGaugeTransform` are generalised
alongside; that file is unchanged.

* `relativeLogAverageOf L φ T V₀ V z`: CMP 98 (105) over `T`, the mean over the offsets `q` of the
  block of `z` of `log φ(T(V)(y, y + q) T(V₀)(y, y + q)⁻¹)`, `y` the centre;
* `chartGaugeFactorOf L φ T V₀ V x`: the bracket of (106) over `T`;
* `chartGaugeLevelOf L N φ T W₀ W i`: the averages (107) of the gauge (106) over a family of
  transports, one per level, for two arbitrary families `W₀`, `W` of level fields: the gauge rows
  carry no average of fields.

**Results.**
* At the axial word, by compiled equations: `relativeLogAverageOf_blockTransport`,
  `chartGaugeFactorOf_blockTransport`, `chartGaugeLevelOf_blockTransport` (the three are
  `relativeLogAverage` with one axial word per offset, `chartGaugeFactor`, `chartGaugeLevel`).
* (108) over `T` (`chartGaugeLevelOf_relative`): from the centre of the block of every site `x`,
  the `T`-relative transport of `P_{i+1}` at the background is `φ(T(W)(x) T(W₀)(x)⁻¹)`.
* (107) over `T`, one step (`chartGaugeLevelOf_average`): the average of `P_{i+1}` over `T` (CMP
  98 (78) with `T(W₀)(y, x)` in the place of `W₀(Γ_{y,x})`, written out) is `P_i`.
* Uniqueness on the slice (`eq_of_relative_eq_of_average_eq`, `eq_chartGaugeLevelOf_of_relative`,
  `existsUnique_chartGaugeLevelOf`): a family of level gauges that is `1` on level `0` (CMP 98
  (81)), whose levels are the averages over `T` of the next, and which has the relative transports
  (108) over `T`, is `chartGaugeLevelOf`, which has all three properties.
* At the averaged contour variable (0.11): the hypothesis of `existsUnique_chartGaugeLevelOf` holds
  (`specialUnitaryContourLieMean_torusBlockCenter_tower`).

Of the transport only `T(V)(y, y) = 1` is used; the two-sided gauge covariance is not.

**Weaker than the print, said first.** The whole torus (the constraints (1.29) are (81) on the
coarsest level). The axial gauge of `U₁^{u}` over `T` enters through (108), taken as a hypothesis on
the averages of the gauge transformation, so the uniqueness statements are REDUCTIONS in that sense:
in the print (108) is a consequence of the formula (106) (CMP 98 PDF p. 33), and the step from the
axial gauge (64), (66), (67) to equations for the gauge — the covariance (70)–(71) and (72)–(77),
PDF pp. 29–30 — is not here. The passage from those equations to the hypothesis (108) also uses (84)
(PDF p. 30) and (97)–(100) (PDF p. 32). The averages of the gauge transformations over `T` are
written out in the statements (no definition). Not proved here, in the print's order: (72) from (67)
by the laws (70)–(71) and the covariance of the transport; (73)–(77); (82)–(87) with (84); the new
average and (92), (97)–(100) (PDF pp. 31–32); the closed form (101)–(106) (PDF pp. 32–33). The
passage from (76) (the gauge on the coarse sites, the averages `Ũ₁^j`) to the hypothesis (108) (the
averages of the gauge, the averages `Ū̄₁^j`) needs (84) and (97)–(100). The gauges are unit-valued.
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {G : Type*} [Group G]

/-! ### One block -/

section Block

variable (L : ℕ) {M : ℕ} (φ : G →* Aˣ)

/-- The logarithmic average of CMP 98 (105) over finite transport families. At a coarse
site `z`, take the arithmetic mean of `log φ(S(V)(x) S(V₀)(x)⁻¹)` over `S ∈ transports q`,
then the offset mean with weights `L^{-d}`, where `x` is the block centre plus `q`.
Multiplicity is retained; an empty family contributes zero. The default is `[T]` at every
offset, giving `relativeLogAverageOf_eq_sum`. No flatness or transport law is assumed.

The contour instance composes by `exists_towerNewCoordOf_contours`; the averaged-contour
instance is the native straightened iterate by `towerNewCoordOf_eq_straightenedIterate`.
At CMP 109 (0.11)-(0.12), the singleton transport is already the group contour mean:
the logarithm follows that mean. The logarithm defaults to `localLog ℂ A`; choosing
`seriesLog ℂ` gives the complex straightening formulas. -/
noncomputable def relativeLogAverageOf
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G) (z : ι → ZMod M)
    (log : A → A := localLog ℂ A)
    (transports : (ι → ℤ) → List
      ((LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G) :=
        fun _ ↦ [T]) : A :=
  ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
    ((transports q).length : ℝ)⁻¹ • ((transports q).map fun S ↦
      log ((φ (S V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
        (S V₀ (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹) : Aˣ) : A)).sum

/-- A singleton transport family is the original offset average. The optional family
retains multiplicity when several contours have the same transport. -/
theorem relativeLogAverageOf_eq_sum
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G) (z : ι → ZMod M) (log : A → A) :
    relativeLogAverageOf L φ T V₀ V z log =
      ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        log ((φ (T V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
          (T V₀ (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹) : Aˣ) : A) := by
  simp [relativeLogAverageOf]

/-- The double-bar average of CMP 98 (89) over a supplied contour transport and root average.
The logarithm defaults to `localLog`; `seriesLog` gives the complex straightening formula.
Both endpoint factors are retained. The value is an absolute field; dividing by `𝓜 V₀`
gives the relative field printed in (89). -/
noncomputable def stepNewAverageOf
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (𝓜 : (LatticeLink (ι → ZMod (L * M)) ι → G) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G)
    (log : A → A := localLog ℂ A)
    (transports : (ι → ℤ) → List
      ((LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G) :=
        fun _ ↦ [T]) : LatticeLink (ι → ZMod M) ι → Aˣ := fun c ↦
  (expUnit (relativeLogAverageOf L φ T V₀ V c.site log transports))⁻¹ * 𝓜 V c *
    expUnit (relativeLogAverageOf L φ T V₀ V (c.target (Pi.single · 1)) log transports)

/-- At the background the double-bar average is the supplied root average. -/
@[simp]
theorem stepNewAverageOf_self
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (𝓜 : (LatticeLink (ι → ZMod (L * M)) ι → G) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (V : LatticeLink (ι → ZMod (L * M)) ι → G)
    (log : A → A) (hlog : log 1 = 0) : stepNewAverageOf L φ T 𝓜 V V log = 𝓜 V := by
  funext c
  simp [stepNewAverageOf, relativeLogAverageOf, hlog, expUnit_zero]

/-- The relative contour in (3.113) along a gauge orbit, for any covariant transport.
The background remains fixed. No commutation of logarithm and contour averaging is used. -/
theorem relativeLogAverageOf_gaugeTransform
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (u : (ι → ZMod (L * M)) → G)
    (V : LatticeLink (ι → ZMod (L * M)) ι → G)
    (hT : ∀ x, T (gaugeTransform LatticeLink.site
      (LatticeLink.target (Pi.single · 1)) u V) x =
        u (torusBlockCenter L M (torusBlockIndex L M x)) * T V x * (u x)⁻¹)
    (z : ι → ZMod M) (log : A → A) :
    relativeLogAverageOf L φ T V
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) z log =
      ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
        log ((φ (u (torusBlockCenter L M (torusBlockIndex L M
            (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))) *
          T V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
          (u (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹ *
          (T V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹) : Aˣ) : A) := by
  simp only [relativeLogAverageOf_eq_sum, hT]

/-- On a gauge orbit the double-bar average is a gauge transform of the coarse background.
Its coarse gauge is the root gauge multiplied on the left by the inverse contour correction.
Together with `relativeLogAverageOf_gaugeTransform`, this is the nonlinear identity preceding
CMP 99b (3.114). Covariance is an input about the supplied root map. -/
theorem stepNewAverageOf_gaugeTransform
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (𝓜 : (LatticeLink (ι → ZMod (L * M)) ι → G) → LatticeLink (ι → ZMod M) ι → Aˣ)
    (u : (ι → ZMod (L * M)) → G)
    (V : LatticeLink (ι → ZMod (L * M)) ι → G)
    (h𝓜 : 𝓜 (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun z ↦ φ (u (torusBlockCenter L M z))) (𝓜 V)) (log : A → A) :
    stepNewAverageOf L φ T 𝓜 V
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) log =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (fun z ↦ (expUnit (relativeLogAverageOf L φ T V
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V) z log))⁻¹ *
            φ (u (torusBlockCenter L M z))) (𝓜 V) := by
  funext c
  simp only [stepNewAverageOf, h𝓜, gaugeTransform, mul_inv_rev, inv_inv]
  group

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. A DEFINITION
at every pair of `G`-valued fields and every transport `T`: no property of `T` is used and no
flatness is assumed (the tier names the use). The bracket of CMP 98 (106) (PDF p. 33) with
`T(V)(x) T(V₀)(x)⁻¹` in the place of the relative contour variable and `expUnit` of
`relativeLogAverageOf` in the place of the average (105). A unit of `A`: not shown unitary, not
shown to lie in the range of `φ`. At the axial word it is the carrier's `chartGaugeFactor`
(`chartGaugeFactorOf_blockTransport`, an equation of functions). The composition with the double-bar
averages of CMP 98 (90)–(91) is not proved here. **The bracket of CMP 98 (106) over a transport**
`T`: `g(x₁)⁻¹ φ(T(V)(x) T(V₀)(x)⁻¹)`, `x₁` the block of `x`, `g = exp` of the logarithmic average
(105) over `T` (`relativeLogAverageOf`). -/
noncomputable def chartGaugeFactorOf
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → G) (x : ι → ZMod (L * M)) : Aˣ :=
  (expUnit (relativeLogAverageOf L φ T V₀ V (torusBlockIndex L M x)))⁻¹ * φ (T V x * (T V₀ x)⁻¹)

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. **Witness**:
the bracket over a transport is `1` when the field is the background. -/
@[simp]
theorem chartGaugeFactorOf_self
    (T : (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
    (V : LatticeLink (ι → ZMod (L * M)) ι → G) (x : ι → ZMod (L * M)) :
    chartGaugeFactorOf L φ T V V x = 1 := by
  simp [chartGaugeFactorOf, relativeLogAverageOf, (localLog_spec ℂ A).2.1, expUnit_zero]

variable [NeZero L] [NeZero M]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. At the
average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **At the axial
word the average (105) over the transport is the carrier's** (a compiled equation):
`relativeLogAverageOf` at `T = blockTransport L o`, `φ = Unitary.toUnits` is `relativeLogAverage`
with one axial word per offset at the centre of the block. -/
theorem relativeLogAverageOf_blockTransport (o : List ι)
    (V₀ V : LatticeLink (ι → ZMod (L * M)) ι → unitary A) (z : ι → ZMod M) :
    relativeLogAverageOf L Unitary.toUnits (blockTransport L o) V₀ V z =
      relativeLogAverage (fun q ↦ {axialWord o q}) L (Pi.single · 1) V₀ V
        (torusBlockCenter L M z) := by
  rw [relativeLogAverageOf_eq_sum]
  unfold relativeLogAverage contourAverage
  refine Finset.sum_congr rfl fun q hq ↦ congrArg _ ?_
  rw [Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, inv_one, one_smul,
    blockTransport_torusBlockCenter_add L o V z hq, blockTransport_torusBlockCenter_add L o V₀ z hq]
  rfl

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. At the
average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **At the axial
word the bracket over the transport is the carrier's bracket of (106)** (a compiled equation):
`chartGaugeFactorOf` at `T = blockTransport L o`, `φ = Unitary.toUnits` is
`chartGaugeFactor L o`. -/
theorem chartGaugeFactorOf_blockTransport (o : List ι) :
    chartGaugeFactorOf L Unitary.toUnits (blockTransport L o (M := M)) =
      chartGaugeFactor (A := A) L o (M := M) := by
  funext V₀ V x
  rw [chartGaugeFactorOf, chartGaugeFactor, relativeLogAverageOf_blockTransport]

end Block

/-! ### The levels of the tower -/

section Tower

variable {L N : ℕ} (φ : G →* Aˣ)
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)

variable (L N) in
/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. A DEFINITION
at every two families `W₀`, `W` of `G`-valued level fields and every family of transports: no
property of `T` is used and no flatness is assumed (the tier names the use). The closed formula CMP
98 (107) (PDF p. 33) in recursive form, carrier level `i = k − j`: `1` on the coarsest level (CMP 98
(81), PDF p. 30) and `P_{i+1}(x) = t⁻¹ P_i(x₁) c(x) t`, `t` the transport by the BACKGROUND from the
centre of the block (the factor `R(Ū₀^j(Γ))⁻¹` of (107)), `c` the bracket of (106); the ordered
product of (107), coarser levels to the left, is this recursion. On the finest level it is the
formula (106). That level `i` is the average CMP 98 (78)–(80) of level `i + 1` is
`chartGaugeLevelOf_average`, under `T(·)(y, y) = 1`; without that hypothesis it is the formula only.
Unit-valued: not shown unitary and not shown to lie in the range of `φ`, so it is not shown here to
be a gauge transformation of `G`-valued fields. It is the print's `(R₀u)‾^j` when `T` is the contour
variable and `W₀`, `W` are `Ū₀^j`, `Ū̄₁^j Ū₀^j` (CMP 98 (90)–(91), PDF p. 31); the composition with
those averages is not proved here. At the axial word it is the carrier's `chartGaugeLevel`
(`chartGaugeLevelOf_blockTransport`, an equation of functions on every level). **The averages on the
levels of the gauge of CMP 98 (106) over a family of transports** (CMP 98 (107)): `1` on level `0`;
on level `i + 1`, `P_{i+1}(x) = φ(T₀(x))⁻¹ P_i(x₁) c(x) φ(T₀(x))`, `x₁` the block of `x`,
`T₀ = T (towerSize L N i) (W₀ (i + 1))` the transport by the background from the centre of the
block, `c` the bracket of (106) over `T` (`chartGaugeFactorOf`). `W₀`, `W` are arbitrary families of
level fields: no average of fields enters. -/
noncomputable def chartGaugeLevelOf
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G) :
    (i : ℕ) → (ι → ZMod (towerSize L N i)) → Aˣ
  | 0 => fun _ ↦ 1
  | i + 1 => fun x ↦
      (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ *
        (chartGaugeLevelOf W₀ W i (torusBlockIndex L (towerSize L N i) x) *
          chartGaugeFactorOf L φ (T (towerSize L N i)) (W₀ (i + 1)) (W (i + 1)) x) *
        φ (T (towerSize L N i) (W₀ (i + 1)) x)

variable {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G}

@[simp]
theorem chartGaugeLevelOf_zero (x : ι → ZMod (towerSize L N 0)) :
    chartGaugeLevelOf L N φ T W₀ W 0 x = 1 :=
  rfl

theorem chartGaugeLevelOf_succ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))) :
    chartGaugeLevelOf L N φ T W₀ W (i + 1) x =
      (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ *
        (chartGaugeLevelOf L N φ T W₀ W i (torusBlockIndex L (towerSize L N i) x) *
          chartGaugeFactorOf L φ (T (towerSize L N i)) (W₀ (i + 1)) (W (i + 1)) x) *
        φ (T (towerSize L N i) (W₀ (i + 1)) x) :=
  rfl

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. **Witness**:
when the fields are the backgrounds the gauge over a transport is `1` on every level. -/
@[simp]
theorem chartGaugeLevelOf_self (i : ℕ) : chartGaugeLevelOf L N φ T W W i = 1 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [chartGaugeLevelOf_succ, ih]
    erw [chartGaugeFactorOf_self]
    simp

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. At the
average of CMP 98 (one axial word per offset), at which CMP 99a Theorem 4 is stated. **At the axial
word the gauge over the transport is the carrier's gauge of (106)** (a compiled equation):
`chartGaugeLevelOf` at `T = blockTransport L o` on every level, `φ = Unitary.toUnits`, is
`chartGaugeLevel A L N o`. -/
theorem chartGaugeLevelOf_blockTransport [NeZero L] [NeZero N] (o : List ι)
    (W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A) :
    chartGaugeLevelOf L N Unitary.toUnits (fun M ↦ blockTransport L o (M := M)) W₀ W =
      chartGaugeLevel A L N o W₀ W := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x
    rw [chartGaugeLevelOf_succ, chartGaugeLevel_succ, ih, chartGaugeFactorOf_blockTransport]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. **CMP 98
(108) over a transport**: if the transport to a centre is `1` (`T(V)(y, y) = 1`), then from the
centre `x₁` of the block of every site `x` of level `i + 1`, the relative transport of `P_{i+1}` at
the background, `P_{i+1}(x₁)⁻¹ φ(T₀(x)) P_{i+1}(x) φ(T₀(x))⁻¹`, is `φ(T(W)(x) T(W₀)(x)⁻¹)`. -/
theorem chartGaugeLevelOf_relative [NeZero L] [NeZero N]
    (hT1 : ∀ (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → G)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1)
    (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))) :
    (chartGaugeLevelOf L N φ T W₀ W (i + 1)
        (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
        φ (T (towerSize L N i) (W₀ (i + 1)) x) * chartGaugeLevelOf L N φ T W₀ W (i + 1) x *
        (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
      φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹) := by
  have h0 := hT1 i (W₀ (i + 1)) (torusBlockIndex L (towerSize L N i) x)
  have h1 := hT1 i (W (i + 1)) (torusBlockIndex L (towerSize L N i) x)
  rw [chartGaugeLevelOf_succ φ T i x, chartGaugeLevelOf_succ φ T i
    (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x))]
  unfold chartGaugeFactorOf
  rw [h0, h1, torusBlockIndex_torusBlockCenter]
  simp only [map_one, inv_one, mul_one, one_mul]
  group

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. **CMP 98
(107) over a transport, one step**: if the transport to a centre is `1`, the average of `P_{i+1}`
over `T` at the background (CMP 98 (78) with `T(W₀)(y, x)` in the place of `W₀(Γ_{y,x})`:
`P_{i+1}(y) exp ∑_q L^{-d} log (P_{i+1}(y)⁻¹ φ(T₀(y + q)) P_{i+1}(y + q) φ(T₀(y + q))⁻¹)`, `y` the
centre of the block `z`) is `P_i(z)`. -/
theorem chartGaugeLevelOf_average [NeZero L] [NeZero N]
    (hT1 : ∀ (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → G)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1)
    (i : ℕ) (z : ι → ZMod (towerSize L N i)) :
    chartGaugeLevelOf L N φ T W₀ W (i + 1) (torusBlockCenter L (towerSize L N i) z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((chartGaugeLevelOf L N φ T W₀ W (i + 1)
              (torusBlockCenter L (towerSize L N i) z))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
            chartGaugeLevelOf L N φ T W₀ W (i + 1)
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
            (φ (T (towerSize L N i) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : Aˣ) : A)) =
      chartGaugeLevelOf L N φ T W₀ W i z := by
  have hsum : (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((chartGaugeLevelOf L N φ T W₀ W (i + 1)
              (torusBlockCenter L (towerSize L N i) z))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
            chartGaugeLevelOf L N φ T W₀ W (i + 1)
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
            (φ (T (towerSize L N i) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : Aˣ) : A)) =
      relativeLogAverageOf L φ (T (towerSize L N i)) (W₀ (i + 1)) (W (i + 1)) z := by
    unfold relativeLogAverageOf
    simp only [List.length_cons, List.length_nil, zero_add, Nat.cast_one, inv_one,
      one_smul, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    obtain ⟨hix, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
      (N := towerSize L N i) z (mem_blockOffsets.1 hq)
    have h := chartGaugeLevelOf_relative φ T (W₀ := W₀) (W := W) hT1 i
      (torusBlockCenter L (towerSize L N i) z + fun ν ↦ (q ν : ZMod (L * towerSize L N i)))
    rw [hix] at h
    rw [h]
  have hc : chartGaugeLevelOf L N φ T W₀ W (i + 1) (torusBlockCenter L (towerSize L N i) z) =
      chartGaugeLevelOf L N φ T W₀ W i z *
        (expUnit (relativeLogAverageOf L φ (T (towerSize L N i)) (W₀ (i + 1)) (W (i + 1))
          z))⁻¹ := by
    have h0 := hT1 i (W₀ (i + 1)) z
    have h1 := hT1 i (W (i + 1)) z
    rw [chartGaugeLevelOf_succ φ T i (torusBlockCenter L (towerSize L N i) z)]
    unfold chartGaugeFactorOf
    rw [h0, h1, torusBlockIndex_torusBlockCenter]
    simp only [map_one, inv_one, mul_one, one_mul]
  rw [hsum, hc, inv_mul_cancel_right]

end Tower

/-! ### Uniqueness on the slice -/

section Uniqueness

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. **One level
of the determination over a transport** (CMP 98 (78), (108) with `t(x)` in the place of
`V(Γ_{x₁,x})`): two gauge transformations with the same relative transports
`v(x₁)⁻¹ t(x) v(x) t(x)⁻¹` from the centre `x₁` of the block of every site `x`, and the same
averages `v(y) exp ∑_q L^{-d} log (v(y)⁻¹ t(y + q) v(y + q) t(y + q)⁻¹)` at every centre `y`, are
equal. No property of `t` is used. -/
theorem eq_of_relative_eq_of_average_eq {L M : ℕ} [NeZero L] [NeZero M]
    (t : (ι → ZMod (L * M)) → Aˣ) {v w : (ι → ZMod (L * M)) → Aˣ}
    (hrel : ∀ x, (v (torusBlockCenter L M (torusBlockIndex L M x)))⁻¹ * t x * v x * (t x)⁻¹ =
      (w (torusBlockCenter L M (torusBlockIndex L M x)))⁻¹ * t x * w x * (t x)⁻¹)
    (havg : ∀ z : ι → ZMod M, v (torusBlockCenter L M z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((v (torusBlockCenter L M z))⁻¹ *
            t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            v (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹ : Aˣ) : A)) =
      w (torusBlockCenter L M z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((w (torusBlockCenter L M z))⁻¹ *
            t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            w (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹ : Aˣ) : A))) :
    v = w := by
  have hc : ∀ z : ι → ZMod M, v (torusBlockCenter L M z) = w (torusBlockCenter L M z) := by
    intro z
    have hs : (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((v (torusBlockCenter L M z))⁻¹ *
            t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            v (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹ : Aˣ) : A)) =
        ∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((w (torusBlockCenter L M z))⁻¹ *
            t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            w (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
            (t (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹ : Aˣ) : A) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      obtain ⟨hix, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
        (mem_blockOffsets.1 hq)
      have h := hrel (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))
      rw [hix] at h
      rw [h]
    have h := havg z
    rw [hs] at h
    exact mul_right_cancel h
  funext x
  have h := hrel x
  rw [hc (torusBlockIndex L M x)] at h
  exact mul_left_cancel (mul_right_cancel h)

variable {L N : ℕ} (φ : G →* Aˣ)
  (T : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → G) → (ι → ZMod (L * M)) → G)
  {W₀ W : (i : ℕ) → LatticeLink (ι → ZMod (towerSize L N i)) ι → G}

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. A THEOREM on
families of unit-valued level functions, for every `φ`, every family of transports with
`T(·)(y, y) = 1` (the only property of `T` used; the two-sided covariance
`T(V^u)(y, x) = u(y) T(V)(y, x) u(x)⁻¹` is not) and every two families `W₀`, `W` of `G`-valued level
fields; no constant, no flatness (the tier names the use). What it states: the three conditions —
`1` on the coarsest level (CMP 98 (81), PDF p. 30), each level the average (78)–(80) of the next
(PDF p. 30), the relative transports (108) (PDF p. 33) — hold for the formula (107) and determine
it. This is the print's "and this gives the formulas (107), (108)" (PDF p. 33) and its converse:
under `T(·)(y, y) = 1` the conditions (80) and (108) are the recursion of (107) solved for the next
level. It is NOT the determination of the gauge by the axial gauge of the field (CMP 98 (64)–(87),
PDF pp. 29–31; CMP 99a PDF p. 88): no field `U′ = U₁^u`, no average of fields, no axial condition
(64), (66), (67) and no gauge covariance of an average enter. Not proved here, in the print's order:
(72) from (67) by the laws (70)–(71) and the covariance of the transport; (73)–(77); (82)–(87) with
(84); the new average and (92), (97)–(100) (PDF pp. 31–32); the closed form (101)–(106) (PDF pp.
32–33). The passage from (76) (the gauge on the coarse sites, the averages `Ũ₁^j`) to the hypothesis
(108) (the averages of the gauge, the averages `Ū̄₁^j`) needs (84) and (97)–(100). The unknown and
`chartGaugeLevelOf` are unit-valued: uniqueness is among unit-valued families, and the family that
exists is not shown unitary nor in the range of `φ`. The whole torus. **The determination of the
gauge over a transport by its averages** (CMP 98 (78)–(81), (106)–(108) with `T(V)(y, x)` in the
place of `V(Γ_{y,x})`; the uniqueness half of "`u₁` is determined uniquely in terms of `U₁` and is
given by (106)", CMP 99a PDF p. 88). A REDUCTION: the hypothesis (108) on the averages is, in the
print, a consequence of the formula (106) (CMP 98 PDF p. 33); it is taken here in the place of the
axial gauge over `T` of `U₁^{u}`, and the step from that gauge to equations for the gauge — the
covariance (70)–(71) and (72)–(77), PDF pp. 29–30 — is not here. The passage from those equations to
the hypothesis (108) also uses (84) (PDF p. 30) and (97)–(100) (PDF p. 32). On the whole torus, if
the transport to a centre is `1`: a family `v` of level gauges with `v 0 = 1` (81), whose level
`i < K` is the average over `T` of level `i + 1`, and whose levels `i + 1 ≤ K` have the relative
transports (108) over `T` of the fields `W`, is `chartGaugeLevelOf` on every level `i ≤ K`. -/
theorem eq_chartGaugeLevelOf_of_relative [NeZero L] [NeZero N]
    (hT1 : ∀ (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → G)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1)
    {K : ℕ} (v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → Aˣ) (h81 : v 0 = 1)
    (havg : ∀ i < K, ∀ z : ι → ZMod (towerSize L N i),
      v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
        expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
          localLog ℂ A (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
            v (i + 1)
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
            (φ (T (towerSize L N i) (W₀ (i + 1))
              (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : Aˣ) : A)) = v i z)
    (h108 : ∀ i < K, ∀ x : ι → ZMod (towerSize L N (i + 1)),
      (v (i + 1)
          (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
          φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
          (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
        φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹)) :
    ∀ i ≤ K, v i = chartGaugeLevelOf L N φ T W₀ W i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [h81]
    rfl
  | succ i ih =>
    intro hi
    refine eq_of_relative_eq_of_average_eq (M := towerSize L N i)
      (fun x ↦ φ (T (towerSize L N i) (W₀ (i + 1)) x)) (fun x ↦ ?_) (fun z ↦ ?_)
    · rw [h108 i (by omega) x, chartGaugeLevelOf_relative φ T hT1 i x]
    · rw [havg i (by omega) z, chartGaugeLevelOf_average φ T hT1 i z, ih (by omega)]

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. A THEOREM on
families of unit-valued level functions, for every `φ`, every family of transports with
`T(·)(y, y) = 1` (the only property of `T` used; the two-sided covariance
`T(V^u)(y, x) = u(y) T(V)(y, x) u(x)⁻¹` is not) and every two families `W₀`, `W` of `G`-valued level
fields; no constant, no flatness (the tier names the use). What it states: the three conditions —
`1` on the coarsest level (CMP 98 (81), PDF p. 30), each level the average (78)–(80) of the next
(PDF p. 30), the relative transports (108) (PDF p. 33) — hold for the formula (107) and determine
it. This is the print's "and this gives the formulas (107), (108)" (PDF p. 33) and its converse:
under `T(·)(y, y) = 1` the conditions (80) and (108) are the recursion of (107) solved for the next
level. It is NOT the determination of the gauge by the axial gauge of the field (CMP 98 (64)–(87),
PDF pp. 29–31; CMP 99a PDF p. 88): no field `U′ = U₁^u`, no average of fields, no axial condition
(64), (66), (67) and no gauge covariance of an average enter. Not proved here, in the print's order:
(72) from (67) by the laws (70)–(71) and the covariance of the transport; (73)–(77); (82)–(87) with
(84); the new average and (92), (97)–(100) (PDF pp. 31–32); the closed form (101)–(106) (PDF pp.
32–33). The passage from (76) (the gauge on the coarse sites, the averages `Ũ₁^j`) to the hypothesis
(108) (the averages of the gauge, the averages `Ū̄₁^j`) needs (84) and (97)–(100). The unknown and
`chartGaugeLevelOf` are unit-valued: uniqueness is among unit-valued families, and the family that
exists is not shown unitary nor in the range of `φ`. The whole torus. **Existence and uniqueness of
the gauge over a transport, on the whole torus** (CMP 98 (81), (106)–(108) with `T(V)(y, x)` in the
place of `V(Γ_{y,x})`), a REDUCTION in the sense of `eq_chartGaugeLevelOf_of_relative` ((108), in
the print a consequence of (106), is taken in the place of the axial gauge over `T`): if the
transport to a centre is `1`, exactly one family of level gauges is `1` on level `0`, has on every
level the average over `T` of the next level, and has on every level the relative transports (108)
over `T` of the fields `W`: `chartGaugeLevelOf`. -/
theorem existsUnique_chartGaugeLevelOf [NeZero L] [NeZero N]
    (hT1 : ∀ (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → G)
      (z : ι → ZMod (towerSize L N i)), T (towerSize L N i) V (torusBlockCenter L _ z) = 1) :
    ∃! v : (i : ℕ) → (ι → ZMod (towerSize L N i)) → Aˣ, v 0 = 1 ∧
      (∀ (i : ℕ) (z : ι → ZMod (towerSize L N i)),
        v (i + 1) (torusBlockCenter L (towerSize L N i) z) *
          expUnit (∑ q ∈ blockOffsets (ι := ι) L, ((L : ℝ) ^ Fintype.card ι)⁻¹ •
            localLog ℂ A (((v (i + 1) (torusBlockCenter L (towerSize L N i) z))⁻¹ *
              φ (T (towerSize L N i) (W₀ (i + 1))
                (torusBlockCenter L (towerSize L N i) z +
                  fun ν ↦ (q ν : ZMod (L * towerSize L N i)))) *
              v (i + 1) (torusBlockCenter L (towerSize L N i) z +
                fun ν ↦ (q ν : ZMod (L * towerSize L N i))) *
              (φ (T (towerSize L N i) (W₀ (i + 1))
                (torusBlockCenter L (towerSize L N i) z +
                  fun ν ↦ (q ν : ZMod (L * towerSize L N i)))))⁻¹ : Aˣ) : A)) = v i z) ∧
      ∀ (i : ℕ) (x : ι → ZMod (towerSize L N (i + 1))),
        (v (i + 1)
            (torusBlockCenter L (towerSize L N i) (torusBlockIndex L (towerSize L N i) x)))⁻¹ *
            φ (T (towerSize L N i) (W₀ (i + 1)) x) * v (i + 1) x *
            (φ (T (towerSize L N i) (W₀ (i + 1)) x))⁻¹ =
          φ (T (towerSize L N i) (W (i + 1)) x * (T (towerSize L N i) (W₀ (i + 1)) x)⁻¹) := by
  refine ⟨chartGaugeLevelOf L N φ T W₀ W, ⟨rfl, fun i z ↦ chartGaugeLevelOf_average φ T hT1 i z,
    fun i x ↦ chartGaugeLevelOf_relative φ T hT1 i x⟩, fun v ⟨h81, havg, h108⟩ ↦ ?_⟩
  funext i
  exact eq_chartGaugeLevelOf_of_relative φ T hT1 (K := i) v h81 (fun j _ z ↦ havg j z)
    (fun j _ x ↦ h108 j x) i le_rfl

end Uniqueness

/-! ### At the averaged contour variable (0.11) -/

section Mean

open scoped Matrix.Norms.L2Operator

variable {n : Type*} [Fintype n] [DecidableEq n] {L N : ℕ} [NeZero L] [NeZero N]

attribute [local instance 100] LieRing.ofAssociativeRing

/-- At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
The statement holds at every family of `G`-valued level fields; the tier names its use. A THEOREM on
every `SU(n)`-valued field of every level: the averaged contour variable CMP 109 (0.11) from the
centre of a block to that centre is `1`. It is the hypothesis `hT1` of the statements of this file
at that transport and nothing else: no average of fields, no slice and nothing of CMP 98 (106) is in
the statement, and the statements of this file are not applied at this transport here. **The
transport to a centre is `1` for the averaged contour variable on every level** (from
`specialUnitaryContourLieMean_torusBlockCenter`): this is the hypothesis `hT1` of
`existsUnique_chartGaugeLevelOf` at the transport (0.11), `G = SU(n)`,
`φ = Unitary.toUnits ∘ toUnitary`; the application itself is not compiled here. -/
theorem specialUnitaryContourLieMean_torusBlockCenter_tower
    (i : ℕ) (V : LatticeLink (ι → ZMod (towerSize L N (i + 1))) ι → Matrix.specialUnitaryGroup n ℂ)
    (z : ι → ZMod (towerSize L N i)) :
    (fun (M : ℕ) (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (x : ι → ZMod (L * M)) ↦
      specialUnitaryContourLieMean U (torusBlockCenter L M (torusBlockIndex L M x))
        (torusBlockOffset L M x)) (towerSize L N i) V (torusBlockCenter L _ z) = 1 :=
  specialUnitaryContourLieMean_torusBlockCenter (N := towerSize L N i) V z

end Mean

end LatticeGauge
