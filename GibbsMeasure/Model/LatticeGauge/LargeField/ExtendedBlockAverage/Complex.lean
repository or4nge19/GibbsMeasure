/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.LieMeanLocality
public import GibbsMeasure.Model.LatticeGauge.LargeField.StepInterface
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog

/-!
# The complex branch of the block average and its recursive domain

`YM3/YM3_main.tex` @5d883a6 (YM3), L1101–1125 (the complex branch (I-3-53) on `𝒪'_c`) and
L1173–1233 (partial configurations, iteration, the common open domain of the complex iterates),
on the mean of a family of invertible elements (I-3-23, L893–903) read as the existing mean
`NormedSpace.lieExpMean ⊤` (CMP 109 (0.10) at `𝔤 = ⊤`, YM3's `GL(2, ℂ)` mean of (I-3-28)), for
fields `U : LatticeLink X ι → Aˣ` of units of a C⋆-algebra (YM3: `Gᶜ = SL(2, ℂ)` inside the ambient
invertible coordinates, L1226–1230):

* `LatticeGauge.complexContourMean e U y m`: the averaged contour variable `U(y, x)` (I-3-48) of a
  complex field, the mean of the transports along the contours of `contourFamily m` from `y`;
* `LatticeGauge.complexBlockLoop e L U y μ m`: `W_x = U(c₋, x) U([x, x']) U(c₊, x')⁻¹ U[c]⁻¹`
  (I-3-41 at complex fields), `x = y + m`, `x' = x + L e_μ`, `c₊ = y + L e_μ`;
* `LatticeGauge.complexBlockAverageDomain L N c`: YM3's `𝒪'_c` in the ambient invertible
  coordinates: every contour family read at `c₋` and at `c₊` has diameter `< 1/40` (YM3's `𝒪_c`,
  `d(𝐕) = max_{i,j} |V_i V_j⁻¹ - 1|`, (I-3-26)) and `|W_x - 1| < 1` for every `x ∈ B(c₋)`; the
  source's domain is its intersection with the `Gᶜ`-valued fields (L1229–1230);
* `LatticeGauge.complexBlockAverage L N U c`: (I-3-53),
  `exp (L^{-d} ∑_{x ∈ B(c₋)} log W_x) U[c]`, `log` the logarithmic series
  (`NormedSpace.seriesLog`, YM3 L882–886); the value on a reversed bond is the inverse (positive
  links only in `LatticeLink`);
* `LatticeGauge.determiningLinks L N m k c`: YM3's `𝖣_k(c)` (L1196–1199), the links of level
  `m + k` with both end points in the blocks `B^k(c₋) ∪ B^k(c₊)`;
* `LatticeGauge.complexLevelAverage L N m k U c`, `LatticeGauge.complexLevelAverageDefined`: the
  `k`-fold complex iterate (the recursion of `levelAverage`, finest step first) and its recursive
  domain: every one-step average it uses is taken on its domain `𝒪'_l`, at every link `l` of
  `𝖣_k(c)` (YM3 L1219–1225: "Complex iteration uses (I-3-53) at every participating bond");
* `LatticeGauge.LargeField.complexAverage D N q U`, `complexAverageDefined` (rs113 §9 Lane B
  exports): the `q`-fold complex iterate from `(ℤ/towerSize L N q)^ι` down to `(ℤ/N)^ι` at the
  blocking factor `D.L` of the construction data, and its domain, at `A = Matrix n n ℂ`. The
  bare torus is the existing tower `towerSize D.L N q` (rs113 prints `D.L^q * N`, the same size
  but not the same type; `towerSize_eq`).

Witnesses: the identity field lies in every domain and its averages are `1`
(`one_mem_complexBlockAverageDomain`, `complexBlockAverage_one`,
`complexLevelAverageDefined_one`, `complexLevelAverage_one`). Locality (YM3 I-3-55, "Its value
and the applicable case depend only on `U|_{P_c}`", and L1194–1199): `complexBlockAverage_congr`,
`mem_complexBlockAverageDomain_congr`, `complexLevelAverage_congr`,
`complexLevelAverageDefined_congr`.

NOT proved here (owed, lgt Divergences YM3-MEAN-ID): that `𝒪_c` lies in the domain of the mean
and the mean is YM3's `av` (I-3-28 at the printed constants: the contraction `Φ_𝐕` with constant
`2/5` on `|Y| ≤ 1/8` for `d(𝐕) ≤ 1/40`); the holomorphy of the complex branch on `𝒪'_c` and its
gauge covariance (I-3-55, complex part); the agreement with the real map (I-3-49) on `S_c`
(L1118–1120, which also needs YM3's operator-norm `S_c`, see Divergences YM3-SC-NORM).
-/

@[expose] public section

open NormedSpace

namespace LatticeGauge

section Contour

variable {X ι A : Type*} [Fintype ι] [DecidableEq ι] [CStarAlgebra A]

/-- **The averaged contour variable of a complex field** (YM3 (I-3-48) on `Gᶜ`, the mean (I-3-23)
in the invertible matrices, (I-3-28)): the mean `lieExpMean ⊤` of the transports of the
`Aˣ`-valued field `U` along the contours of `contourFamily m` from `y`. -/
noncomputable def complexContourMean [AddGroup X] (e : ι → X) (U : LatticeLink X ι → Aˣ) (y : X)
    (m : ι → ℤ) : A :=
  lieExpMean (⊤ : Submodule ℂ A) (fun Γ : contourFamily m ↦ ((pathHolonomy e U y Γ : Aˣ) : A))

/-- **The averaged contour variable of a complex field reads only the links of its contours.** -/
theorem complexContourMean_congr [AddGroup X] {e : ι → X} {U U' : LatticeLink X ι → Aˣ} {y : X}
    {m : ι → ℤ} (h : ∀ Γ ∈ contourFamily m, ∀ l ∈ pathLinks e y Γ, U l = U' l) :
    complexContourMean e U y m = complexContourMean e U' y m := by
  unfold complexContourMean
  congr 1
  funext Γ
  rw [pathHolonomy_congr (h Γ Γ.2)]

/-- **The averaged contour variable of a unitary field is its mean at `𝔤 = ⊤`**: the complex
averaged contour variable of `U` read as a field of units is `contourLieMean ⊤`. -/
theorem complexContourMean_toUnits [AddGroup X] (e : ι → X) (U : LatticeLink X ι → unitary A)
    (y : X) (m : ι → ℤ) :
    complexContourMean e (fun l ↦ Unitary.toUnits (U l)) y m =
      contourLieMean (⊤ : Submodule ℂ A) e U y m := by
  unfold complexContourMean contourLieMean
  congr 1
  funext Γ
  change ((pathHolonomy e (Unitary.toUnits ∘ U) y Γ : Aˣ) : A) = _
  exact (congrArg Units.val (map_pathHolonomy U (Unitary.toUnits : unitary A →* Aˣ) y Γ)).symm

variable [AddCommGroup X]

/-- **The constant identity field has averaged contour variable `1`.** -/
@[simp]
theorem complexContourMean_one (e : ι → X) (y : X) (m : ι → ℤ) :
    complexContourMean e (1 : LatticeLink X ι → Aˣ) y m = 1 := by
  unfold complexContourMean
  simp only [pathHolonomy_one, Units.val_one]
  exact lieExpMean_const ℂ (ι := contourFamily m) ⊤ isUnit_one

/-- **The loop `W_x` of the complex branch** (YM3 (I-3-41), (I-3-53)) through the site
`x = y + ∑ m ν e ν` of the block of `y`, for the coarse link from `y` to `y' = y + L e μ`:
`U(y, x) U([x, x']) U(y', x')⁻¹ U[c]⁻¹`, `x' = x + L e μ`, with the complex averaged contour
variables of the contours of `contourFamily m` from `y` and from `y'`, `U([x, x'])` and `U[c]` the
transports along the straight paths of `L` steps along `μ`, and the inverse of an element of `A`
the native `Ring.inverse` (a true inverse on the domain, where the mean is a unit). -/
noncomputable def complexBlockLoop (e : ι → X) (L : ℕ) (U : LatticeLink X ι → Aˣ) (y : X) (μ : ι)
    (m : ι → ℤ) : A :=
  complexContourMean e U y m *
    ((pathHolonomy e U (y + ∑ ν, m ν • e ν) (List.replicate L (μ, true)) : Aˣ) : A) *
      Ring.inverse (complexContourMean e U (y + L • e μ) m) *
        (((pathHolonomy e U y (List.replicate L (μ, true)))⁻¹ : Aˣ) : A)

/-- **The loop of the constant identity field is `1`.** -/
@[simp]
theorem complexBlockLoop_one (e : ι → X) (L : ℕ) (y : X) (μ : ι) (m : ι → ℤ) :
    complexBlockLoop e L (1 : LatticeLink X ι → Aˣ) y μ m = 1 := by
  simp [complexBlockLoop]

end Contour

section Torus

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

variable (A L N) in
/-- **The domain `𝒪'_c` of the complex branch** (YM3 L1101–1110, in the ambient invertible
coordinates of L1226–1230) on the coarse link `c`: for every offset `m` of a block, the contour
families of `contourFamily m` read from the centre `c₋` of the block of `c` and from
`c₊ = c₋ + L e_μ` have diameter less than `1/40` (`‖V_Γ V_Γ'⁻¹ - 1‖ < 1/40` for all contours
`Γ, Γ'`, YM3 (I-3-26)), and the loop `W_x` of `x = c₋ + m` satisfies `‖W_x - 1‖ < 1`. The source's
`𝒪'_c` is its intersection with the `Gᶜ`-valued fields. -/
def complexBlockAverageDomain (c : LatticeLink (ι → ZMod N) ι) :
    Set (LatticeLink (ι → ZMod (L * N)) ι → Aˣ) :=
  {U | ∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
    (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) Γ *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) Γ')⁻¹ : Aˣ) : A) - 1‖ <
          1 / 40) ∧
    (∀ Γ ∈ contourFamily m, ∀ Γ' ∈ contourFamily m,
      ‖((pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ *
        (pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site +
          L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ')⁻¹ : Aˣ) : A) - 1‖ < 1 / 40) ∧
    ‖complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m - 1‖ < 1}

variable (L N) in
/-- **The complex branch of the block average** (YM3 (I-3-53)) on the coarse link `c`:
`exp (L^{-d} ∑_{x ∈ B(c₋)} log W_x) U[c]`, `W_x = complexBlockLoop`, `log` the logarithmic series
(`NormedSpace.seriesLog`), `U[c]` the transport along the straight path of `L` steps from the
centre of the block of `c`. A unit; YM3 reads it on `𝒪'_c` (`complexBlockAverageDomain`). -/
noncomputable def complexBlockAverage (U : LatticeLink (ι → ZMod (L * N)) ι → Aˣ)
    (c : LatticeLink (ι → ZMod N) ι) : Aˣ :=
  expUnit (((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      seriesLog ℂ (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m)) *
    pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) (List.replicate L (c.dir, true))

/-- **Witness of the domain: the constant identity field lies in `𝒪'_c`** (all transports `1`,
diameters `0`, loops `1`). -/
theorem one_mem_complexBlockAverageDomain (c : LatticeLink (ι → ZMod N) ι) :
    (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) ∈ complexBlockAverageDomain A L N c := by
  intro m _
  refine ⟨fun Γ _ Γ' _ ↦ ?_, fun Γ _ Γ' _ ↦ ?_, ?_⟩ <;> simp

/-- **The complex branch of the constant identity field is `1`.** -/
@[simp]
theorem complexBlockAverage_one (c : LatticeLink (ι → ZMod N) ι) :
    complexBlockAverage L N (1 : LatticeLink (ι → ZMod (L * N)) ι → Aˣ) c = 1 := by
  simp [complexBlockAverage]

/-- **The contours from `c₊ = c₋ + L e_μ` are read by the double-contour average** (the
reversals of the return halves of its loops). -/
theorem mem_blockAverageReadLinks_of_mem_contourFamily_add {c : LatticeLink (ι → ZMod N) ι}
    {m : ι → ℤ} (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {Γ : List (ι × Bool)}
    (hΓ : Γ ∈ contourFamily m) {l : LatticeLink (ι → ZMod (L * N)) ι}
    (hl : l ∈ pathLinks (Pi.single · 1) (torusBlockCenter L N c.site +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ) :
    l ∈ blockAverageReadLinks L N c := by
  obtain ⟨Γ₀, hA⟩ : ∃ Γ₀, Γ₀ ∈ contourFamily m := ⟨_, axialWord_mem_contourFamily (ι := ι) m⟩
  have hx : torusBlockCenter L N c.site + ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N)) +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N)) = pathEnd (Pi.single · 1)
        (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ := by
    rw [pathEnd_of_mem_contourFamily hΓ]
    abel
  refine Or.inr ⟨⟨m, Γ₀, Γ⟩, mem_loopIndex.2 ⟨hm, hA, hΓ⟩, ?_⟩
  simp only [blockLoopWord, pathLinks_append, List.mem_append, pathEnd_append,
    pathEnd_of_mem_contourFamily hA, pathEnd_replicate]
  refine Or.inl (Or.inr ?_)
  rw [hx, pathLinks_invRev]
  exact List.mem_reverse.2 hl

/-- **The loop `W_x` reads only the links of the double-contour average.** -/
theorem complexBlockLoop_congr {c : LatticeLink (ι → ZMod N) ι} {m : ι → ℤ}
    (hm : m ∈ (blockOffsets L : Finset (ι → ℤ))) {U U' : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    (h : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l) :
    complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m =
      complexBlockLoop (Pi.single · 1) L U' (torusBlockCenter L N c.site) c.dir m := by
  have h₁ : complexContourMean (Pi.single · 1) U (torusBlockCenter L N c.site) m =
      complexContourMean (Pi.single · 1) U' (torusBlockCenter L N c.site) m :=
    complexContourMean_congr fun Γ hΓ l hl ↦
      h l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl)
  have h₂ : complexContourMean (Pi.single · 1) U (torusBlockCenter L N c.site +
      L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m = complexContourMean (Pi.single · 1) U'
        (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) m :=
    complexContourMean_congr fun Γ hΓ l hl ↦
      h l (mem_blockAverageReadLinks_of_mem_contourFamily_add hm hΓ hl)
  have h₃ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site +
      ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) =
      pathHolonomy (Pi.single · 1) U' (torusBlockCenter L N c.site +
        ∑ ν, m ν • (Pi.single ν 1 : ι → ZMod (L * N))) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ h l (mem_blockAverageReadLinks_of_mem_pathLinks_replicate hm hl)
  have h₄ : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) U'
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)
  unfold complexBlockLoop
  rw [h₁, h₂, h₃, h₄]

/-- **The complex branch reads only the links of the double-contour average.** -/
theorem complexBlockAverage_congr_of_readLinks {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    (h : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l) :
    complexBlockAverage L N U c = complexBlockAverage L N U' c := by
  have hs : ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), seriesLog ℂ
      (complexBlockLoop (Pi.single · 1) L U (torusBlockCenter L N c.site) c.dir m) =
      ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)), seriesLog ℂ
        (complexBlockLoop (Pi.single · 1) L U' (torusBlockCenter L N c.site) c.dir m) :=
    Finset.sum_congr rfl fun m hm ↦ by rw [complexBlockLoop_congr hm h]
  have hp : pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site)
      (List.replicate L (c.dir, true)) = pathHolonomy (Pi.single · 1) U'
        (torusBlockCenter L N c.site) (List.replicate L (c.dir, true)) :=
    pathHolonomy_congr fun l hl ↦ h l (Or.inl hl)
  unfold complexBlockAverage
  rw [hs, hp]

/-- **Membership in `𝒪'_c` reads only the links of the double-contour average.** -/
theorem mem_complexBlockAverageDomain_congr_of_readLinks {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    (h : ∀ l ∈ blockAverageReadLinks L N c, U l = U' l) :
    U ∈ complexBlockAverageDomain A L N c ↔ U' ∈ complexBlockAverageDomain A L N c := by
  simp only [complexBlockAverageDomain, Set.mem_ofPred_eq]
  refine forall₂_congr fun m hm ↦ ?_
  have k₁ (Γ : List (ι × Bool)) (hΓ : Γ ∈ contourFamily m) :
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site) Γ =
        pathHolonomy (Pi.single · 1) U' (torusBlockCenter L N c.site) Γ :=
    pathHolonomy_congr fun l hl ↦ h l (mem_blockAverageReadLinks_of_mem_contourFamily hm hΓ hl)
  have k₂ (Γ : List (ι × Bool)) (hΓ : Γ ∈ contourFamily m) :
      pathHolonomy (Pi.single · 1) U (torusBlockCenter L N c.site +
        L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ = pathHolonomy (Pi.single · 1) U'
          (torusBlockCenter L N c.site + L • (Pi.single c.dir 1 : ι → ZMod (L * N))) Γ :=
    pathHolonomy_congr fun l hl ↦
      h l (mem_blockAverageReadLinks_of_mem_contourFamily_add hm hΓ hl)
  refine and_congr (forall₂_congr fun Γ hΓ ↦ forall₂_congr fun Γ' hΓ' ↦ ?_)
    (and_congr (forall₂_congr fun Γ hΓ ↦ forall₂_congr fun Γ' hΓ' ↦ ?_) ?_)
  · rw [k₁ Γ hΓ, k₁ Γ' hΓ']
  · rw [k₂ Γ hΓ, k₂ Γ' hΓ']
  · rw [complexBlockLoop_congr hm h]

variable [NeZero L] [NeZero N]

/-- **The complex branch on `c` reads only the links with both end points in the two blocks of
`c`** (YM3 I-3-55: "Its value … depend[s] only on `U|_{P_c}`"). -/
theorem complexBlockAverage_congr {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    complexBlockAverage L N U c = complexBlockAverage L N U' c :=
  complexBlockAverage_congr_of_readLinks fun l hl ↦
    h l (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2

/-- **Membership in `𝒪'_c` reads only the links with both end points in the two blocks of `c`**
(YM3 I-3-55: "the applicable case depend[s] only on `U|_{P_c}`"). -/
theorem mem_complexBlockAverageDomain_congr {c : LatticeLink (ι → ZMod N) ι}
    {U U' : LatticeLink (ι → ZMod (L * N)) ι → Aˣ}
    (h : ∀ l : LatticeLink (ι → ZMod (L * N)) ι,
      (torusBlockIndex L N l.site = c.site ∨
        torusBlockIndex L N l.site = c.site + Pi.single c.dir 1) →
      (torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site ∨
        torusBlockIndex L N (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) →
      U l = U' l) :
    U ∈ complexBlockAverageDomain A L N c ↔ U' ∈ complexBlockAverageDomain A L N c :=
  mem_complexBlockAverageDomain_congr_of_readLinks fun l hl ↦
    h l (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).1
      (torusBlockIndex_mem_of_mem_blockAverageReadLinks hl).2

end Torus

section Tower

variable {ι A : Type*} [Fintype ι] [LinearOrder ι] [CStarAlgebra A] {L N : ℕ}

variable (L N) in
/-- **The determining links** `𝖣_k(c)` (YM3 L1196–1199) of a link `c` of level `m`: the links of
level `m + k` both of whose end points lie in the blocks (of side `L^k`, `towerIndex`) of the end
points of `c`. `𝖣_0(c)` contains `c`. -/
def determiningLinks (m k : ℕ) (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    Set (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι) :=
  {l | (towerIndex L N (m + k) m l.site = c.site ∨
      towerIndex L N (m + k) m l.site = c.site + Pi.single c.dir 1) ∧
    (towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = c.site ∨
      towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1)}

omit [Fintype ι] in
theorem mem_determiningLinks {m k : ℕ} {c : LatticeLink (ι → ZMod (towerSize L N m)) ι}
    {l : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι} :
    l ∈ determiningLinks L N m k c ↔
      (towerIndex L N (m + k) m l.site = c.site ∨
        towerIndex L N (m + k) m l.site = c.site + Pi.single c.dir 1) ∧
      (towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = c.site ∨
        towerIndex L N (m + k) m (l.site + Pi.single l.dir 1) = c.site + Pi.single c.dir 1) :=
  Iff.rfl

variable (L N) in
/-- **The `k`-fold complex block average** (YM3 L1189, L1219–1225: `𝓜^n` by composing the
complex branch (I-3-53) one level at a time, `𝓜^0 = id`) from level `m + k` to level `m`, on the
link `c`: the recursion of `levelAverage`, finest step first. A unit; YM3 reads it on
`complexLevelAverageDefined`. -/
noncomputable def complexLevelAverage (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → Aˣ
  | 0 => fun U ↦ U
  | k + 1 => fun U ↦ complexLevelAverage m k (complexBlockAverage L (towerSize L N (m + k)) U)

variable (A L N) in
/-- **The recursive domain of the complex iterate** (YM3 L1219–1230: the common domain of the
complex iterates, every participating bond in the domain `𝒪'` of (I-3-53)): `True` for `k = 0`;
for `k + 1`, the field lies in `𝒪'_l` (`complexBlockAverageDomain`) at every determining link `l`
of `𝖣_k(c)` of level `m + k`, and the one-step average lies in the domain of the `k`-fold
iterate. -/
def complexLevelAverageDefined (m : ℕ) :
    (k : ℕ) → (LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ) →
      LatticeLink (ι → ZMod (towerSize L N m)) ι → Prop
  | 0 => fun _ _ ↦ True
  | k + 1 => fun U c ↦
      (∀ l ∈ determiningLinks L N m k c,
        U ∈ complexBlockAverageDomain A L (towerSize L N (m + k)) l) ∧
      complexLevelAverageDefined m k (complexBlockAverage L (towerSize L N (m + k)) U) c

@[simp]
theorem complexLevelAverage_zero (m : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + 0))) ι → Aˣ) :
    complexLevelAverage L N m 0 U = U :=
  rfl

theorem complexLevelAverage_succ (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → Aˣ) :
    complexLevelAverage L N m (k + 1) U =
      complexLevelAverage L N m k (complexBlockAverage L (towerSize L N (m + k)) U) :=
  rfl

@[simp]
theorem complexLevelAverageDefined_zero (m : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + 0))) ι → Aˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    complexLevelAverageDefined A L N m 0 U c :=
  trivial

theorem complexLevelAverageDefined_succ (m k : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize L N (m + (k + 1)))) ι → Aˣ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    complexLevelAverageDefined A L N m (k + 1) U c ↔
      (∀ l ∈ determiningLinks L N m k c,
        U ∈ complexBlockAverageDomain A L (towerSize L N (m + k)) l) ∧
      complexLevelAverageDefined A L N m k (complexBlockAverage L (towerSize L N (m + k)) U) c :=
  Iff.rfl

/-- **The complex iterate of the constant identity field is `1`.** -/
@[simp]
theorem complexLevelAverage_one (m k : ℕ) :
    complexLevelAverage L N m k (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ) =
      1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 : complexBlockAverage L (towerSize L N (m + k))
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → Aˣ) = 1 :=
      funext fun c ↦ complexBlockAverage_one c
    change complexLevelAverage L N m k (complexBlockAverage L (towerSize L N (m + k)) 1) = 1
    rw [h1, ih]

/-- **Witness of the recursive domain: the constant identity field lies in the domain of every
complex iterate.** -/
theorem complexLevelAverageDefined_one (m k : ℕ)
    (c : LatticeLink (ι → ZMod (towerSize L N m)) ι) :
    complexLevelAverageDefined A L N m k
      (1 : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ) c := by
  induction k with
  | zero => trivial
  | succ k ih =>
    have h1 : complexBlockAverage L (towerSize L N (m + k))
        (1 : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι → Aˣ) = 1 :=
      funext fun c ↦ complexBlockAverage_one c
    refine (complexLevelAverageDefined_succ m k _ c).2
      ⟨fun l _ ↦ one_mem_complexBlockAverageDomain l, ?_⟩
    change complexLevelAverageDefined A L N m k
      (complexBlockAverage L (towerSize L N (m + k)) 1) c
    rw [h1]
    exact ih

variable [NeZero L] [NeZero N]

/-- **Locality of the complex iterate and of its domain** (YM3 L1194–1199: `(𝓜^n U)(c)` and its
definedness depend only on `U|_{𝖣_n(c)}`): two fields of level `m + k` equal on the determining
links `𝖣_k(c)` have the same `k`-fold complex average on `c`, and one lies in its domain iff the
other does. -/
theorem complexLevelAverage_congr (m : ℕ) :
    ∀ (k : ℕ) {U U' : LatticeLink (ι → ZMod (towerSize L N (m + k))) ι → Aˣ}
      {c : LatticeLink (ι → ZMod (towerSize L N m)) ι},
      (∀ l ∈ determiningLinks L N m k c, U l = U' l) →
      complexLevelAverage L N m k U c = complexLevelAverage L N m k U' c ∧
        (complexLevelAverageDefined A L N m k U c ↔ complexLevelAverageDefined A L N m k U' c)
  | 0, _, _, c, h => ⟨h c (mem_determiningLinks.2 ⟨Or.inl (towerIndex_self (k := m) c.site),
      Or.inr (towerIndex_self (k := m) _)⟩), Iff.rfl⟩
  | k + 1, U, U', c, h => by
    have key (y : ι → ZMod (towerSize L N (m + (k + 1)))) : towerIndex L N (m + (k + 1)) m y =
        towerIndex L N (m + k) m (torusBlockIndex L (towerSize L N (m + k)) y) :=
      towerIndex_succ_eq_towerIndex_torusBlockIndex (t := m) (i := m + k) (Nat.le_add_right m k) y
    have hstep : ∀ l' ∈ determiningLinks L N m k c,
        ∀ l : LatticeLink (ι → ZMod (L * towerSize L N (m + k))) ι,
        (torusBlockIndex L (towerSize L N (m + k)) l.site = l'.site ∨
          torusBlockIndex L (towerSize L N (m + k)) l.site = l'.site + Pi.single l'.dir 1) →
        (torusBlockIndex L (towerSize L N (m + k)) (l.site + Pi.single l.dir 1) = l'.site ∨
          torusBlockIndex L (towerSize L N (m + k)) (l.site + Pi.single l.dir 1) =
            l'.site + Pi.single l'.dir 1) → U l = U' l := by
      rintro l' ⟨h₁, h₂⟩ l g₁ g₂
      refine h l (mem_determiningLinks.2 ⟨?_, ?_⟩)
      · rw [key]
        rcases g₁ with g | g
        · have e := congrArg (towerIndex L N (m + k) m) g
          exact h₁.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
        · have e := congrArg (towerIndex L N (m + k) m) g
          exact h₂.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
      · rw [key]
        rcases g₂ with g | g
        · have e := congrArg (towerIndex L N (m + k) m) g
          exact h₁.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
        · have e := congrArg (towerIndex L N (m + k) m) g
          exact h₂.imp (fun h' ↦ e.trans h') fun h' ↦ e.trans h'
    have ih := complexLevelAverage_congr m k
      (U := complexBlockAverage L (towerSize L N (m + k)) U)
      (U' := complexBlockAverage L (towerSize L N (m + k)) U') (c := c)
      fun l' hl' ↦ complexBlockAverage_congr (hstep l' hl')
    refine ⟨ih.1, ?_⟩
    rw [complexLevelAverageDefined_succ, complexLevelAverageDefined_succ, ih.2]
    refine and_congr_left' (forall₂_congr fun l' hl' ↦ ?_)
    exact mem_complexBlockAverageDomain_congr (hstep l' hl')

end Tower

namespace LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

omit [Fintype ι] [LinearOrder ι] in
/-- The fields of level `q` of the tower are the fields of level `0 + q`. -/
theorem levelFieldType_zero_add (L N q : ℕ) :
    (LatticeLink (ι → ZMod (towerSize L N q)) ι → (Matrix n n ℂ)ˣ) =
      (LatticeLink (ι → ZMod (towerSize L N (0 + q))) ι → (Matrix n n ℂ)ˣ) := by
  rw [Nat.zero_add]

/-- **The complex block average of the construction** (rs113 §9 Lane B export `complexAverage`;
YM3 L1219–1225 and (I-3-53)): the `q`-fold complex iterate (`complexLevelAverage`) of the
`SL(n, ℂ)`-ambient field `U` of `(ℤ/towerSize D.L N q)^ι` down to `(ℤ/N)^ι`, at the blocking
factor `D.L`. Its source values are read on `complexAverageDefined`. -/
noncomputable def complexAverage (D : ConstructionData ι n) (N q : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize D.L N q)) ι → (Matrix n n ℂ)ˣ) :
    LatticeLink (ι → ZMod N) ι → (Matrix n n ℂ)ˣ :=
  complexLevelAverage D.L N 0 q (cast (levelFieldType_zero_add D.L N q) U)

/-- **The domain of the complex block average of the construction** (rs113 §9 Lane B export
`complexAverageDefined`; YM3 L1219–1230): every participating one-step average is taken on its
domain `𝒪'` (`complexLevelAverageDefined`). -/
def complexAverageDefined (D : ConstructionData ι n) (N q : ℕ)
    (U : LatticeLink (ι → ZMod (towerSize D.L N q)) ι → (Matrix n n ℂ)ˣ)
    (c : LatticeLink (ι → ZMod N) ι) : Prop :=
  complexLevelAverageDefined (Matrix n n ℂ) D.L N 0 q (cast (levelFieldType_zero_add D.L N q) U) c

omit [Fintype ι] [LinearOrder ι] in
theorem cast_levelFieldType_zero_add_one (L N q : ℕ) :
    cast (levelFieldType_zero_add (ι := ι) (n := n) L N q) 1 = 1 := by
  have h : ∀ k (hk : k = 0 + q), cast (congrArg (fun k ↦
      LatticeLink (ι → ZMod (towerSize L N k)) ι → (Matrix n n ℂ)ˣ) hk) 1 = 1 := by
    rintro k rfl
    rfl
  exact h q (Nat.zero_add q).symm

/-- **Witness: the constant identity field lies in the domain of the complex block average of the
construction**, and its average is `1`. -/
theorem complexAverageDefined_one (D : ConstructionData ι n) (N q : ℕ)
    (c : LatticeLink (ι → ZMod N) ι) :
    complexAverageDefined D N q 1 c ∧ complexAverage D N q 1 c = 1 := by
  unfold complexAverageDefined complexAverage
  rw [cast_levelFieldType_zero_add_one]
  exact ⟨complexLevelAverageDefined_one 0 q c, by rw [complexLevelAverage_one]; rfl⟩

end LargeField

end LatticeGauge
