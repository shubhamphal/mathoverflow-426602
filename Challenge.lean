module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

namespace Mathoverflow426602

/-- The space of continuous binary operations on the closed real interval `[a, b]`, endowed with
the compact-open (equivalently uniform supremum-metric) topology. -/
abbrev IntervalOp (a b : ℝ) : Type := C(Set.Icc a b × Set.Icc a b, Set.Icc a b)

/-- A continuous binary operation `m` on `[a, b]` is a topological monoid structure with
two-sided identity `u` if it is associative and `u` acts as a left and right unit. -/
def IsIntervalMonoid {a b : ℝ} (m : IntervalOp a b) (u : Set.Icc a b) : Prop :=
  (∀ x y z : Set.Icc a b, m (m (x, y), z) = m (x, m (y, z))) ∧
  ∀ x : Set.Icc a b, m (u, x) = x ∧ m (x, u) = x

/-- Commutativity predicate `m (x, y) = m (y, x)` for a continuous binary operation on `[a, b]`. -/
def IsCommutativeOp {a b : ℝ} (m : IntervalOp a b) : Prop :=
  ∀ x y : Set.Icc a b, m (x, y) = m (y, x)

/-- Two-sided absorbing-element predicate `m (z, x) = z` and `m (x, z) = z` on `[a, b]`. -/
def IsAbsorbingElem {a b : ℝ} (m : IntervalOp a b) (z : Set.Icc a b) : Prop :=
  ∀ x : Set.Icc a b, m (z, x) = z ∧ m (x, z) = z

/-- Transport (topological conjugation) of a continuous binary operation along a homeomorphism
between closed real intervals. -/
def conjugateOp {a₁ b₁ a₂ b₂ : ℝ} (φ : Set.Icc a₁ b₁ ≃ₜ Set.Icc a₂ b₂)
    (m : IntervalOp a₁ b₁) : IntervalOp a₂ b₂ where
  toFun p := φ (m (φ.symm p.1, φ.symm p.2))
  continuous_toFun := φ.continuous.comp (m.continuous.comp
    ((φ.symm.continuous.comp continuous_fst).prodMk
     (φ.symm.continuous.comp continuous_snd)))

/-- The left endpoint `0` of the standard unit interval `[0, 1]`. -/
def unitZero : Set.Icc (0 : ℝ) 1 := ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩

/-- The right endpoint `1` of the standard unit interval `[0, 1]`. -/
def unitOne : Set.Icc (0 : ℝ) 1 := ⟨1, Set.right_mem_Icc.mpr zero_le_one⟩

/-- The subspace of all (not necessarily commutative) topological monoid operations on `[a, b]`
with prescribed two-sided identity `u`. -/
def TopMonoidWithUnit (a b : ℝ) (u : Set.Icc a b) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | IsIntervalMonoid m u}

/-- The unquotiented moduli space of all (not necessarily commutative) topological monoid
operations on `[a, b]`. -/
def TopMonoidSpace (a b : ℝ) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | ∃ u : Set.Icc a b, IsIntervalMonoid m u}

/-- The subspace of all topological commutative monoid operations on `[a, b]` with prescribed
identity `u`. -/
def TopCommMonoidWithUnit (a b : ℝ) (u : Set.Icc a b) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | IsIntervalMonoid m u ∧ IsCommutativeOp m}

/-- The unquotiented moduli space of all topological commutative monoid operations on `[a, b]`. -/
def TopCommMonoidSpace (a b : ℝ) : Set (IntervalOp a b) :=
  {m : IntervalOp a b | ∃ u : Set.Icc a b, IsIntervalMonoid m u ∧ IsCommutativeOp m}

/-- The space of `I`-semigroups on `[0, 1]`: continuous monoid operations with identity `0` and
two-sided absorbing element `1` (with no commutativity assumed). -/
def ISemigroupSpace : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 | IsIntervalMonoid m unitZero ∧ IsAbsorbingElem m unitOne}

/-- The space of continuous triangular-norm (`t`-norm) `I`-semigroups on `[0, 1]`: continuous
monoid operations with identity `1` and two-sided absorbing element `0` (with no commutativity
assumed). -/
def TNormSpace : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 | IsIntervalMonoid m unitOne ∧ IsAbsorbingElem m unitZero}

/-- The locus of topological commutative monoids on `[0, 1]` with identity `0` whose opposite
endpoint `1` is involutive (`m (1, 1) = 0`), equivalently having a nontrivial group of units. -/
def InvolutionCommMonoidSpace : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 |
    IsIntervalMonoid m unitZero ∧ IsCommutativeOp m ∧ m (unitOne, unitOne) = unitZero}

/-- The upper-semilattice operation `(x, y) ↦ max x y` on `[a, b]`. -/
def intervalMaxOp {a b : ℝ} : IntervalOp a b where
  toFun p := ⟨max p.1.1 p.2.1, le_max_of_le_left p.1.2.1, max_le p.1.2.2 p.2.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).max
     (continuous_subtype_val.comp continuous_snd)) _

/-- The lower-semilattice operation `(x, y) ↦ min x y` on `[a, b]`. -/
def intervalMinOp {a b : ℝ} : IntervalOp a b where
  toFun p := ⟨min p.1.1 p.2.1, le_min p.1.2.1 p.2.2.1, min_le_of_left_le p.1.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).min
     (continuous_subtype_val.comp continuous_snd)) _

/-- The strict Archimedean `I`-semigroup model `(x, y) ↦ 1 - (1 - x) * (1 - y) = x + y - x * y`
on `[0, 1]` (identity `0`, absorbing element `1`), topologically conjugate to `(ℝ≥0∞, +, 0)`. -/
noncomputable def standardAddOp : IntervalOp 0 1 where
  toFun p := ⟨1 - (1 - p.1.1) * (1 - p.2.1),
    sub_nonneg.mpr (mul_le_one₀ (sub_le_self 1 p.1.2.1)
      (sub_nonneg.mpr p.2.2.2) (sub_le_self 1 p.2.2.1)),
    sub_le_self 1 (mul_nonneg (sub_nonneg.mpr p.1.2.2) (sub_nonneg.mpr p.2.2.2))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.sub
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
     (continuous_const.sub (continuous_subtype_val.comp continuous_snd)))) _

/-- The nilpotent Archimedean `I`-semigroup model `(x, y) ↦ min 1 (x + y)` on `[0, 1]`
(identity `0`, absorbing element `1`). -/
noncomputable def nilpotentAddOp : IntervalOp 0 1 where
  toFun p := ⟨min 1 (p.1.1 + p.2.1),
    le_min zero_le_one (add_nonneg p.1.2.1 p.2.2.1), min_le_left 1 (p.1.1 + p.2.1)⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.min
    ((continuous_subtype_val.comp continuous_fst).add
     (continuous_subtype_val.comp continuous_snd))) _

/-- The strict Archimedean product `t`-norm `(x, y) ↦ x * y` on `[0, 1]` (identity `1`,
absorbing element `0`). -/
noncomputable def standardMulOp : IntervalOp 0 1 where
  toFun p := ⟨p.1.1 * p.2.1, mul_nonneg p.1.2.1 p.2.2.1, mul_le_one₀ p.1.2.2 p.2.2.1 p.2.2.2⟩
  continuous_toFun := Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
     (continuous_subtype_val.comp continuous_snd)) _

/-- The nilpotent Archimedean Lukasiewicz `t`-norm `(x, y) ↦ max 0 (x + y - 1)` on `[0, 1]`
(identity `1`, absorbing element `0`). -/
noncomputable def lukasiewiczMulOp : IntervalOp 0 1 where
  toFun p := ⟨max 0 (p.1.1 + p.2.1 - 1), le_max_left 0 (p.1.1 + p.2.1 - 1),
    max_le zero_le_one (sub_le_iff_le_add.mpr (add_le_add p.1.2.2 p.2.2.2))⟩
  continuous_toFun := Continuous.subtype_mk (continuous_const.max
    (((continuous_subtype_val.comp continuous_fst).add
      (continuous_subtype_val.comp continuous_snd)).sub continuous_const)) _

/-- The set of real coordinates of idempotents `{r ∈ [0, 1] | m (r, r) = r}` of an operation on
`[0, 1]`. -/
def idempotentSet (m : IntervalOp 0 1) : Set ℝ :=
  {r : ℝ | ∃ hr : r ∈ Set.Icc (0 : ℝ) 1, m (⟨r, hr⟩, ⟨r, hr⟩) = ⟨r, hr⟩}

/-- Predicate stating that the open interval `(α, β)` is a connected component of `[0, 1] \ E`
for a closed set `E ⊆ [0, 1]` containing `0` and `1`. -/
def IsComplementaryGap (E : Set ℝ) (α β : ℝ) : Prop :=
  α < β ∧ α ∈ E ∧ β ∈ E ∧ ∀ r ∈ Set.Ioo α β, r ∉ E

/-- Ordinal-sum decomposition predicate for an operation `m` on `[0, 1]` with closed idempotent
set `E ⊆ [0, 1]` (`0, 1 ∈ E`) and Boolean strict/nilpotent gap labeling `isNil`: `m` reduces to
`max` across every idempotent separator, and on the closure `[α, β]` of every complementary open
interval `(α, β)` of `E` it is topologically conjugate via a strictly increasing homeomorphism
to `nilpotentAddOp` when `isNil α = true` and to `standardAddOp` when `isNil α = false`. -/
def IsOrdinalSumDecomposition (m : IntervalOp 0 1) (E : Set ℝ) (isNil : ℝ → Bool) : Prop :=
  E ⊆ Set.Icc (0 : ℝ) 1 ∧ IsClosed E ∧ (0 : ℝ) ∈ E ∧ (1 : ℝ) ∈ E ∧
  idempotentSet m = E ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, (∃ e ∈ E, min x.1 y.1 ≤ e ∧ e ≤ max x.1 y.1) →
    m (x, y) = intervalMaxOp (x, y)) ∧
  (∀ α β : ℝ, IsComplementaryGap E α β →
    (∀ x y : Set.Icc (0 : ℝ) 1, x.1 ∈ Set.Icc α β → y.1 ∈ Set.Icc α β →
      (m (x, y)).1 ∈ Set.Icc α β) ∧
    ((∃ x : Set.Icc (0 : ℝ) 1, α < x.1 ∧ x.1 < β ∧ (m (x, x)).1 = β) ↔ isNil α = true) ∧
    ∃ ψ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc α β,
      StrictMono (fun u : Set.Icc (0 : ℝ) 1 => (ψ u : ℝ)) ∧
      (ψ unitZero : ℝ) = α ∧ (ψ unitOne : ℝ) = β ∧
      ∀ u v : Set.Icc (0 : ℝ) 1,
        ∀ (hu : (ψ u : ℝ) ∈ Set.Icc (0 : ℝ) 1) (hv : (ψ v : ℝ) ∈ Set.Icc (0 : ℝ) 1),
          (m (⟨(ψ u : ℝ), hu⟩, ⟨(ψ v : ℝ), hv⟩)).1 =
            (ψ ((if isNil α then nilpotentAddOp else standardAddOp) (u, v)) : ℝ))

/-- Predicate stating that `s` on `[-1, 1]` is the `ℤ/2`-signed extension
`(x, y) ↦ sgn(x * y) * T (|x|, |y|)` of a continuous `t`-norm `T` on `[0, 1]`. -/
def IsSignedTNormModel (T : IntervalOp 0 1) (s : IntervalOp (-1) 1) : Prop :=
  T ∈ TNormSpace ∧
  ∀ x y : Set.Icc (-1 : ℝ) 1,
    let ax : Set.Icc (0 : ℝ) 1 := ⟨|x.1|, abs_nonneg x.1, abs_le.mpr x.2⟩
    let ay : Set.Icc (0 : ℝ) 1 := ⟨|y.1|, abs_nonneg y.1, abs_le.mpr y.2⟩
    (0 ≤ x.1 * y.1 → (s (x, y)).1 = (T (ax, ay)).1) ∧
    (x.1 * y.1 < 0 → (s (x, y)).1 = -(T (ax, ay)).1)

/-- A pair `(add, mul)` of continuous binary operations on `[a, b]` is a non-absorbing-zero
topological bi-monoid semiring with additive identity `z` and multiplicative identity `u` if
`(add, z)` is a commutative monoid, `(mul, u)` is a (not necessarily commutative) monoid, and
`mul` distributes over `add` on both sides. -/
def IsTopBiMonoidSemiring {a b : ℝ} (add mul : IntervalOp a b) (z u : Set.Icc a b) : Prop :=
  IsIntervalMonoid add z ∧ IsCommutativeOp add ∧ IsIntervalMonoid mul u ∧
  (∀ x y w : Set.Icc a b, mul (x, add (y, w)) = add (mul (x, y), mul (x, w))) ∧
  (∀ x y w : Set.Icc a b, mul (add (x, y), w) = add (mul (x, w), mul (y, w)))

/-- A pair `(add, mul)` of continuous binary operations on `[a, b]` is a topological semiring
with additive identity `z` and multiplicative identity `u` if it is a topological bi-monoid
semiring and `z` is a two-sided multiplicative absorbing zero (`z * x = x * z = z`), with no
multiplicative commutativity assumed. -/
def IsTopSemiring {a b : ℝ} (add mul : IntervalOp a b) (z u : Set.Icc a b) : Prop :=
  IsTopBiMonoidSemiring add mul z u ∧ IsAbsorbingElem mul z

/-- The subspace of topological semiring structures on `[a, b]` with prescribed constants `(z, u)`
(no multiplicative commutativity assumed). -/
def TopSemiringWithConsts (a b : ℝ) (z u : Set.Icc a b) :
    Set (IntervalOp a b × IntervalOp a b) :=
  {p | IsTopSemiring p.1 p.2 z u}

/-- The unquotiented moduli space of all (not necessarily commutative) topological semiring
structures on `[a, b]`. -/
def TopSemiringSpace (a b : ℝ) : Set (IntervalOp a b × IntervalOp a b) :=
  {p | ∃ z u : Set.Icc a b, IsTopSemiring p.1 p.2 z u}

/-- The unquotiented moduli space of all topological commutative semiring structures on `[a, b]`. -/
def TopCommSemiringSpace (a b : ℝ) : Set (IntervalOp a b × IntervalOp a b) :=
  {p | ∃ z u : Set.Icc a b, IsTopSemiring p.1 p.2 z u ∧ IsCommutativeOp p.2}

/-- The sector of non-absorbing-zero topological bi-monoid semiring structures on `[a, b]` with
prescribed constants `(z, u)`. -/
def TopBiMonoidSemiringWithConsts (a b : ℝ) (z u : Set.Icc a b) :
    Set (IntervalOp a b × IntervalOp a b) :=
  {p | IsTopBiMonoidSemiring p.1 p.2 z u}

/-- The unquotiented moduli space of all non-absorbing-zero topological bi-monoid semiring
structures on `[a, b]`. -/
def TopBiMonoidSemiringSpace (a b : ℝ) : Set (IntervalOp a b × IntervalOp a b) :=
  {p | ∃ z u : Set.Icc a b, IsTopBiMonoidSemiring p.1 p.2 z u}

/-- Complete three-zone classifying invariant `(z, e, theta, lowerMul)` for topological semirings
on `[0, 1]` with additive zero `0` and multiplicative identity `1`: thresholds `0 < z <= e <= 1`,
a continuous antitone bridge `theta : C([0, z], [z, 1])` with `theta(0) = 1` and `theta(z) = z`,
and an arbitrary continuous `t`-norm `lowerMul` on `[0, z]` with unit `z` and zero `0`. -/
structure ThreeZoneDatum : Type where
  /-- The unique additive absorbing element `z in (0, 1]`. -/
  z : Set.Icc (0 : ℝ) 1
  /-- The upper duplication ceiling `e = 1 + 1 in [z, 1]`. -/
  e : Set.Icc (0 : ℝ) 1
  /-- Strict positivity `0 < z`. -/
  hz_pos : 0 < z.1
  /-- Threshold ordering `z <= e`. -/
  hze : z.1 ≤ e.1
  /-- Continuous antitone cross-sum bridge `theta(x) = x + 1` from `[0, z]` onto `[z, 1]`. -/
  theta : C(Set.Icc (0 : ℝ) z.1, Set.Icc z.1 1)
  /-- Antitonicity of `theta` on `[0, z]`. -/
  htheta_anti : ∀ x y : Set.Icc (0 : ℝ) z.1, x.1 ≤ y.1 → (theta y).1 ≤ (theta x).1
  /-- Left boundary condition `theta(0) = 1`. -/
  htheta_zero : (theta ⟨0, Set.left_mem_Icc.mpr z.2.1⟩).1 = 1
  /-- Right boundary condition `theta(z) = z`. -/
  htheta_z : (theta ⟨z.1, Set.right_mem_Icc.mpr z.2.1⟩).1 = z.1
  /-- Arbitrary continuous `t`-norm multiplication on the lower zone `[0, z]`. -/
  lowerMul : IntervalOp 0 z.1
  /-- Monoid laws for `lowerMul` on `[0, z]` with identity `z`. -/
  hlower_mon : IsIntervalMonoid lowerMul ⟨z.1, Set.right_mem_Icc.mpr z.2.1⟩
  /-- Two-sided absorbing zero `0` for `lowerMul` on `[0, z]`. -/
  hlower_abs : IsAbsorbingElem lowerMul ⟨0, Set.left_mem_Icc.mpr z.2.1⟩

/-- Predicate stating that `(add, mul)` on `[0, 1]` is given by the three-zone formulas attached
to a `ThreeZoneDatum` `D`: `add` equals `max` on `[0, z]^2`, `min(y, theta(x))` for
`x <= z <= y`, `min(x, theta(y))` for `y <= z <= x`, and `min(e, min(x, y))` on `[z, 1]^2`, while
`mul` equals `lowerMul` on `[0, z]^2` and `min` whenever `max(x, y) >= z`. -/
def RealizesThreeZone (D : ThreeZoneDatum) (add mul : IntervalOp 0 1) : Prop :=
  (∀ x y : Set.Icc (0 : ℝ) 1, x.1 ≤ D.z.1 → y.1 ≤ D.z.1 → (add (x, y)).1 = max x.1 y.1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, (hx : x.1 ≤ D.z.1) → D.z.1 ≤ y.1 →
    (add (x, y)).1 = min y.1 (D.theta ⟨x.1, x.2.1, hx⟩).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, D.z.1 ≤ x.1 → (hy : y.1 ≤ D.z.1) →
    (add (x, y)).1 = min x.1 (D.theta ⟨y.1, y.2.1, hy⟩).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, D.z.1 ≤ x.1 → D.z.1 ≤ y.1 →
    (add (x, y)).1 = min D.e.1 (min x.1 y.1)) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, (hx : x.1 ≤ D.z.1) → (hy : y.1 ≤ D.z.1) →
    (mul (x, y)).1 = (D.lowerMul (⟨x.1, x.2.1, hx⟩, ⟨y.1, y.2.1, hy⟩)).1) ∧
  (∀ x y : Set.Icc (0 : ℝ) 1, D.z.1 ≤ x.1 ∨ D.z.1 ≤ y.1 → (mul (x, y)).1 = min x.1 y.1)

/-- Regime I (`z = e = 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: tropical max-`t`-norm
semirings `(max, T)`. -/
def SemiringRegimeI : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    IsAbsorbingElem p.1 unitOne ∧ p.1 (unitOne, unitOne) = unitOne}

/-- Regime II (`0 < z < e = 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: interior-zero
additively idempotent semirings. -/
def SemiringRegimeII : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    (∃ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem p.1 z ∧ z.1 < 1) ∧
    p.1 (unitOne, unitOne) = unitOne}

/-- Regime III (`0 < z = e < 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: non-idempotent
collapsed-ceiling semirings with `1 + 1 = z < 1`. -/
def SemiringRegimeIII : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    IsAbsorbingElem p.1 (p.1 (unitOne, unitOne)) ∧ (p.1 (unitOne, unitOne)).1 < 1}

/-- Regime IV (`0 < z < e < 1`) of `TopSemiringWithConsts 0 1 unitZero unitOne`: generic
non-idempotent three-zone semirings with strictly separated thresholds `0 < z < e < 1`. -/
def SemiringRegimeIV : Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
    (∃ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem p.1 z ∧ z.1 < (p.1 (unitOne, unitOne)).1) ∧
    (p.1 (unitOne, unitOne)).1 < 1}

/-- A subset `S` of a metric space `X` admits a 1-Lipschitz strong deformation retraction onto
`{x₀}` if `x₀ ∈ S` and there is a continuous homotopy `H : X × [0, 1] → X` on `S × [0, 1]` that
preserves `S`, collapses `S` to `x₀` at `s = 0`, equals the identity on `S` at `s = 1`, fixes
`x₀` for all `s ∈ [0, 1]`, and satisfies `dist (H (x, s)) (H (y, s)) <= dist x y` on `S`. -/
def HasNonexpansiveSDR {X : Type} [MetricSpace X] (S : Set X) (x₀ : X) : Prop :=
  x₀ ∈ S ∧ ∃ H : X × Set.Icc (0 : ℝ) 1 → X,
    ContinuousOn H (S ×ˢ Set.univ) ∧
    (∀ x ∈ S, ∀ s : Set.Icc (0 : ℝ) 1, H (x, s) ∈ S) ∧
    (∀ x ∈ S, H (x, unitZero) = x₀) ∧
    (∀ x ∈ S, H (x, unitOne) = x) ∧
    (∀ s : Set.Icc (0 : ℝ) 1, H (x₀, s) = x₀) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ s : Set.Icc (0 : ℝ) 1, dist (H (x, s)) (H (y, s)) ≤ dist x y)

/-- Explicit homotopy equivalence between a topological subspace `S` and the two-point discrete
space `Bool` (`S^0`). -/
def IsHomotopyEquivBool {X : Type} [TopologicalSpace X] (S : Set X) : Prop :=
  ∃ (f : C(S, Bool)) (g : C(Bool, S)) (H : C(S × Set.Icc (0 : ℝ) 1, S)),
    (∀ b : Bool, f (g b) = b) ∧
    (∀ x : S, H (x, unitZero) = g (f x)) ∧
    (∀ x : S, H (x, unitOne) = x)

/-- The topological-monoid isomorphism orbit of `m₀` inside `TopMonoidWithUnit 0 1 unitZero`. -/
def monoidIsoOrbit (m₀ : IntervalOp 0 1) : Set (IntervalOp 0 1) :=
  {m : IntervalOp 0 1 |
    ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, φ unitZero = unitZero ∧ conjugateOp φ m₀ = m}

/-- The topological-semiring isomorphism orbit of `p₀` inside
`TopSemiringWithConsts 0 1 unitZero unitOne`. -/
def semiringIsoOrbit (p₀ : IntervalOp 0 1 × IntervalOp 0 1) :
    Set (IntervalOp 0 1 × IntervalOp 0 1) :=
  {p | ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
    φ unitZero = unitZero ∧ conjugateOp φ p₀.1 = p.1 ∧ conjugateOp φ p₀.2 = p.2}

/-- Characterization of the `σ`-power deformed addition `(x^(1/σ) + y^(1/σ))^σ` (`σ > 0`) on
`ℝ≥0∞` transported to `[0, 1]` via the order-preserving homeomorphism `x ↦ x / (1 + x)`. -/
def IsCampionPowerAdd (σ : ℝ) (m : IntervalOp 0 1) : Prop :=
  (∀ u v : Set.Icc (0 : ℝ) 1, u.1 = 1 ∨ v.1 = 1 → m (u, v) = unitOne) ∧
  (∀ u v : Set.Icc (0 : ℝ) 1, u.1 < 1 → v.1 < 1 →
    let z := ((u.1 / (1 - u.1)) ^ (1 / σ) + (v.1 / (1 - v.1)) ^ (1 / σ)) ^ σ
    (m (u, v)).1 = z / (1 + z))


theorem unit_peripherality_and_ennreal_obstructions {a b : ℝ} (hab : a < b) :
    (∀ m : IntervalOp a b, ∀ u : Set.Icc a b, IsIntervalMonoid m u →
      (u.1 = a ∨ u.1 = b) ∧ ∀ v : Set.Icc a b, IsIntervalMonoid m v → v = u) ∧
    (∃ φ : Set.Icc a b ≃ₜ Set.Icc (0 : ℝ) 1,
      StrictMono (fun x : Set.Icc a b => (φ x : ℝ)) ∧
      (∀ x : Set.Icc a b, x.1 = a → φ x = unitZero) ∧
      (∀ x : Set.Icc a b, x.1 = b → φ x = unitOne)) ∧
    (∃ h : ENNReal ≃ₜ Set.Icc (0 : ℝ) 1,
      StrictMono h ∧ h 0 = unitZero ∧ h ⊤ = unitOne ∧
      ∀ x : ℝ, 0 ≤ x → (h (ENNReal.ofReal x) : ℝ) = x / (1 + x)) ∧
    (¬ ∃ m : C(ENNReal × ENNReal, ENNReal),
      ∀ x y : ℝ, 0 < x → 0 < y →
        m (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y)) ∧
    (¬ ∃ m : IntervalOp a b, ∃ u : Set.Icc a b, IsIntervalMonoid m u ∧
      ∀ x : Set.Icc a b, ∃ y : Set.Icc a b, m (x, y) = u ∧ m (y, x) = u) ∧
    (¬ ∃ add mul : IntervalOp a b, ∃ z u : Set.Icc a b,
      IsTopBiMonoidSemiring add mul z u ∧
      ∀ x : Set.Icc a b, ∃ y : Set.Icc a b, add (x, y) = z) := by
  sorry

theorem isemigroup_ordinal_sum_classification :
    (∀ m ∈ ISemigroupSpace,
      IsCommutativeOp m ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, max x.1 y.1 ≤ (m (x, y)).1) ∧
      (∀ x y₁ y₂ : Set.Icc (0 : ℝ) 1, y₁.1 ≤ y₂.1 → (m (x, y₁)).1 ≤ (m (x, y₂)).1) ∧
      (∀ x₁ x₂ y : Set.Icc (0 : ℝ) 1, x₁.1 ≤ x₂.1 → (m (x₁, y)).1 ≤ (m (x₂, y)).1) ∧
      ∃ isNil : ℝ → Bool, IsOrdinalSumDecomposition m (idempotentSet m) isNil) ∧
    (∀ (E : Set ℝ) (isNil : ℝ → Bool),
      E ⊆ Set.Icc (0 : ℝ) 1 → IsClosed E → (0 : ℝ) ∈ E → (1 : ℝ) ∈ E →
      ∃ m ∈ ISemigroupSpace, IsOrdinalSumDecomposition m E isNil) := by
  sorry

theorem isemigroup_conjugacy_and_continuum_classes :
    (∀ m₁ ∈ ISemigroupSpace, ∀ m₂ ∈ ISemigroupSpace,
      (∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ m₁ = m₂) ↔
      ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
        StrictMono (fun x : Set.Icc (0 : ℝ) 1 => (φ x : ℝ)) ∧
        φ unitZero = unitZero ∧ φ unitOne = unitOne ∧
        (∀ x : Set.Icc (0 : ℝ) 1, m₁ (x, x) = x ↔ m₂ (φ x, φ x) = φ x) ∧
        (∀ α β : Set.Icc (0 : ℝ) 1, α.1 < β.1 → m₁ (α, α) = α → m₁ (β, β) = β →
          (∀ x : Set.Icc (0 : ℝ) 1, α.1 < x.1 → x.1 < β.1 → m₁ (x, x) ≠ x) →
          ((∃ x : Set.Icc (0 : ℝ) 1, α.1 < x.1 ∧ x.1 < β.1 ∧ m₁ (x, x) = β) ↔
           (∃ y : Set.Icc (0 : ℝ) 1, (φ α).1 < y.1 ∧ y.1 < (φ β).1 ∧ m₂ (y, y) = φ β)))) ∧
    (∃ ψ : ENNReal ≃ₜ Set.Icc (0 : ℝ) 1,
      StrictMono ψ ∧ ψ 0 = unitZero ∧ ψ ⊤ = unitOne ∧
      ∀ a b : ENNReal, ψ (a + b) = standardAddOp (ψ a, ψ b)) ∧
    intervalMaxOp ∈ ISemigroupSpace ∧ standardAddOp ∈ ISemigroupSpace ∧
    nilpotentAddOp ∈ ISemigroupSpace ∧
    (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      conjugateOp φ intervalMaxOp = standardAddOp) ∧
    (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      conjugateOp φ intervalMaxOp = nilpotentAddOp) ∧
    (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
      conjugateOp φ standardAddOp = nilpotentAddOp) ∧
    (∃ F : (ℕ → Bool) → IntervalOp 0 1,
      (∀ s : ℕ → Bool, F s ∈ ISemigroupSpace) ∧
      ∀ s₁ s₂ : ℕ → Bool,
        (∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ (F s₁) = F s₂) →
        s₁ = s₂) := by
  sorry

theorem commutative_monoid_extension_and_noncommutative_witness :
    (∀ m ∈ TopCommMonoidWithUnit 0 1 unitZero,
      (∃! z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m z) ∧
      (∀ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m z →
        0 < z.1 ∧
        (∀ x y : Set.Icc (0 : ℝ) 1, x.1 ≤ z.1 → y.1 ≤ z.1 →
          max x.1 y.1 ≤ (m (x, y)).1 ∧ (m (x, y)).1 ≤ z.1)) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, m (x, y) = unitZero →
        x = unitZero ∨ (x = unitOne ∧ y = unitOne ∧ m (unitOne, unitOne) = unitZero)) ∧
      (m ∈ InvolutionCommMonoidSpace ↔
        ∃ (T : IntervalOp 0 1) (s : IntervalOp (-1) 1)
          (Φ : Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1),
          IsSignedTNormModel T s ∧ conjugateOp Φ s = m)) ∧
    (∀ (T₁ T₂ : IntervalOp 0 1) (s₁ s₂ : IntervalOp (-1) 1),
      IsSignedTNormModel T₁ s₁ → IsSignedTNormModel T₂ s₂ →
      ((∃ Φ : Set.Icc (-1 : ℝ) 1 ≃ₜ Set.Icc (-1 : ℝ) 1, conjugateOp Φ s₁ = s₂) ↔
       (∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ T₁ = T₂))) ∧
    (∃ m₁ m₂ : IntervalOp 0 1,
      m₁ ∈ TopCommMonoidWithUnit 0 1 unitZero ∧ m₂ ∈ TopCommMonoidWithUnit 0 1 unitZero ∧
      (∃ z₁ : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m₁ z₁ ∧
        0 < (m₁ (unitOne, unitOne)).1 ∧ (m₁ (unitOne, unitOne)).1 < z₁.1 ∧ z₁.1 < 1) ∧
      (∃ z₂ : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m₂ z₂ ∧ 0 < z₂.1 ∧ z₂.1 < 1 ∧
        (∀ x : Set.Icc (0 : ℝ) 1, m₂ (x, x) = x) ∧ m₂ (unitOne, unitOne) = unitOne)) ∧
    (∃ m : IntervalOp 0 1,
      m ∈ TopMonoidWithUnit 0 1 unitZero ∧ ¬ IsCommutativeOp m ∧
      ¬ ∃ z : Set.Icc (0 : ℝ) 1, IsAbsorbingElem m z) := by
  sorry

theorem topological_monoid_moduli_homotopy_type {a b : ℝ} (hab : a < b) :
    (∃ ea eb : Set.Icc a b, ea.1 = a ∧ eb.1 = b ∧
      IsClosed (TopMonoidSpace a b) ∧ IsClosed (TopCommMonoidSpace a b) ∧
      TopMonoidSpace a b = TopMonoidWithUnit a b ea ∪ TopMonoidWithUnit a b eb ∧
      Disjoint (TopMonoidWithUnit a b ea) (TopMonoidWithUnit a b eb) ∧
      TopCommMonoidSpace a b = TopCommMonoidWithUnit a b ea ∪ TopCommMonoidWithUnit a b eb ∧
      Disjoint (TopCommMonoidWithUnit a b ea) (TopCommMonoidWithUnit a b eb) ∧
      HasNonexpansiveSDR (TopMonoidWithUnit a b ea) intervalMaxOp ∧
      HasNonexpansiveSDR (TopMonoidWithUnit a b eb) intervalMinOp ∧
      HasNonexpansiveSDR (TopCommMonoidWithUnit a b ea) intervalMaxOp ∧
      HasNonexpansiveSDR (TopCommMonoidWithUnit a b eb) intervalMinOp ∧
      IsConnected (TopMonoidWithUnit a b ea) ∧ IsConnected (TopMonoidWithUnit a b eb) ∧
      IsConnected (TopCommMonoidWithUnit a b ea) ∧ IsConnected (TopCommMonoidWithUnit a b eb) ∧
      (∃ ρ : IntervalOp a b → IntervalOp a b, Isometry ρ ∧
        (∀ m : IntervalOp a b, ρ (ρ m) = m) ∧
        ρ '' TopMonoidWithUnit a b ea = TopMonoidWithUnit a b eb ∧
        ρ '' TopCommMonoidWithUnit a b ea = TopCommMonoidWithUnit a b eb) ∧
      IsHomotopyEquivBool (TopMonoidSpace a b) ∧
      IsHomotopyEquivBool (TopCommMonoidSpace a b)) ∧
    HasNonexpansiveSDR ISemigroupSpace intervalMaxOp ∧
    HasNonexpansiveSDR
      {m ∈ TopCommMonoidWithUnit 0 1 unitZero | ∀ x : Set.Icc (0 : ℝ) 1, m (x, x) = x}
      intervalMaxOp ∧
    (∃ m₁ ∈ ISemigroupSpace, ∃ m₂ ∈ ISemigroupSpace, ∃ mid : IntervalOp 0 1,
      (∀ p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1, (mid p).1 = ((m₁ p).1 + (m₂ p).1) / 2) ∧
      mid ∉ TopMonoidSpace 0 1) ∧
    (∃ Φ : (ℕ → Set.Icc (0 : ℝ) 1) → IntervalOp 0 1,
      (∀ t : ℕ → Set.Icc (0 : ℝ) 1, Φ t ∈ ISemigroupSpace) ∧
      Topology.IsEmbedding Φ ∧
      ∀ t₁ t₂ : ℕ → Set.Icc (0 : ℝ) 1,
        dist (Φ t₁) (Φ t₂) = ⨆ k : ℕ, |(t₁ k).1 - (t₂ k).1| / (2 : ℝ) ^ (k + 2)) := by
  sorry

theorem topological_semiring_antipodal_and_automatic_commutativity {a b : ℝ} (hab : a < b) :
    (∀ add mul : IntervalOp a b, ∀ z u : Set.Icc a b, IsTopSemiring add mul z u →
      ((z.1 = a ∧ u.1 = b) ∨ (z.1 = b ∧ u.1 = a)) ∧ IsCommutativeOp mul) ∧
    TopSemiringSpace a b = TopCommSemiringSpace a b ∧
    (∀ σ : ℝ, 0 < σ → ¬ ∃ add mul : C(ENNReal × ENNReal, ENNReal),
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        add (ENNReal.ofReal x, ENNReal.ofReal y) =
          ENNReal.ofReal ((x ^ (1 / σ) + y ^ (1 / σ)) ^ σ) ∧
        mul (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y))) ∧
    (¬ ∃ add mul : C(ENNReal × ENNReal, ENNReal),
      (∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        add (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (max x y) ∧
        mul (ENNReal.ofReal x, ENNReal.ofReal y) = ENNReal.ofReal (x * y))) := by
  sorry

theorem topological_semiring_three_zone_classification :
    (∀ add mul : IntervalOp 0 1,
      (add, mul) ∈ TopSemiringWithConsts 0 1 unitZero unitOne ↔
      ∃ D : ThreeZoneDatum, RealizesThreeZone D add mul) ∧
    (∀ (D₁ D₂ : ThreeZoneDatum) (add mul : IntervalOp 0 1),
      RealizesThreeZone D₁ add mul → RealizesThreeZone D₂ add mul →
      D₁.z = D₂.z ∧ D₁.e = D₂.e ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hx₂ : x.1 ≤ D₂.z.1) →
        (D₁.theta ⟨x.1, x.2.1, hx₁⟩).1 = (D₂.theta ⟨x.1, x.2.1, hx₂⟩).1) ∧
      (∀ x y : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hy₁ : y.1 ≤ D₁.z.1) →
        (hx₂ : x.1 ≤ D₂.z.1) → (hy₂ : y.1 ≤ D₂.z.1) →
        (D₁.lowerMul (⟨x.1, x.2.1, hx₁⟩, ⟨y.1, y.2.1, hy₁⟩)).1 =
          (D₂.lowerMul (⟨x.1, x.2.1, hx₂⟩, ⟨y.1, y.2.1, hy₂⟩)).1)) ∧
    (∀ (D : ThreeZoneDatum) (add mul : IntervalOp 0 1),
      RealizesThreeZone D add mul →
      IsAbsorbingElem add D.z ∧ add (unitOne, unitOne) = D.e ∧
      (∀ x : Set.Icc (0 : ℝ) 1, (add (x, x)).1 = min D.e.1 x.1 ∧
        add (add (x, x), add (x, x)) = add (x, x)) ∧
      ((∀ x : Set.Icc (0 : ℝ) 1, add (x, x) = x) ↔ D.e = unitOne)) ∧
    (∀ add mul : IntervalOp 0 1,
      (add, mul) ∈ TopSemiringWithConsts 0 1 unitZero unitOne →
      (∀ x : Set.Icc (0 : ℝ) 1, 0 < x.1 → x.1 < 1 → mul (x, x) ≠ x) →
      add = intervalMaxOp) ∧
    (∀ add : IntervalOp 0 1,
      ((add, standardMulOp) ∈ TopSemiringWithConsts 0 1 unitZero unitOne ↔
        add = intervalMaxOp) ∧
      ((add, lukasiewiczMulOp) ∈ TopSemiringWithConsts 0 1 unitZero unitOne ↔
        add = intervalMaxOp)) := by
  sorry

theorem topological_semiring_four_regimes_and_isomorphism :
    TopSemiringWithConsts 0 1 unitZero unitOne =
      SemiringRegimeI ∪ SemiringRegimeII ∪ SemiringRegimeIII ∪ SemiringRegimeIV ∧
    SemiringRegimeI.Nonempty ∧ SemiringRegimeII.Nonempty ∧
    SemiringRegimeIII.Nonempty ∧ SemiringRegimeIV.Nonempty ∧
    Disjoint SemiringRegimeI SemiringRegimeII ∧
    Disjoint SemiringRegimeI SemiringRegimeIII ∧
    Disjoint SemiringRegimeI SemiringRegimeIV ∧
    Disjoint SemiringRegimeII SemiringRegimeIII ∧
    Disjoint SemiringRegimeII SemiringRegimeIV ∧
    Disjoint SemiringRegimeIII SemiringRegimeIV ∧
    SemiringRegimeI ∪ SemiringRegimeII =
      {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne |
        ∀ x : Set.Icc (0 : ℝ) 1, p.1 (x, x) = x} ∧
    (∀ (D₁ D₂ : ThreeZoneDatum) (add₁ mul₁ add₂ mul₂ : IntervalOp 0 1),
      RealizesThreeZone D₁ add₁ mul₁ → RealizesThreeZone D₂ add₂ mul₂ →
      ((∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
          conjugateOp φ add₁ = add₂ ∧ conjugateOp φ mul₁ = mul₂) ↔
       ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1,
         StrictMono (fun x : Set.Icc (0 : ℝ) 1 => (φ x : ℝ)) ∧
         φ unitZero = unitZero ∧ φ unitOne = unitOne ∧
         φ D₁.z = D₂.z ∧ φ D₁.e = D₂.e ∧
         (∀ x : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hx₂ : (φ x).1 ≤ D₂.z.1) →
           ∀ hth : (D₁.theta ⟨x.1, x.2.1, hx₁⟩).1 ∈ Set.Icc (0 : ℝ) 1,
             (φ ⟨(D₁.theta ⟨x.1, x.2.1, hx₁⟩).1, hth⟩).1 =
               (D₂.theta ⟨(φ x).1, (φ x).2.1, hx₂⟩).1) ∧
         (∀ x y : Set.Icc (0 : ℝ) 1, (hx₁ : x.1 ≤ D₁.z.1) → (hy₁ : y.1 ≤ D₁.z.1) →
           (hx₂ : (φ x).1 ≤ D₂.z.1) → (hy₂ : (φ y).1 ≤ D₂.z.1) →
           ∀ hxy : (D₁.lowerMul (⟨x.1, x.2.1, hx₁⟩, ⟨y.1, y.2.1, hy₁⟩)).1 ∈ Set.Icc (0 : ℝ) 1,
             (φ ⟨(D₁.lowerMul (⟨x.1, x.2.1, hx₁⟩, ⟨y.1, y.2.1, hy₁⟩)).1, hxy⟩).1 =
               (D₂.lowerMul (⟨(φ x).1, (φ x).2.1, hx₂⟩, ⟨(φ y).1, (φ y).2.1, hy₂⟩)).1))) := by
  sorry

theorem topological_semiring_moduli_homotopy_type {a b : ℝ} (hab : a < b) :
    (∃ ea eb : Set.Icc a b, ea.1 = a ∧ eb.1 = b ∧
      IsClosed (TopSemiringSpace a b) ∧
      TopSemiringSpace a b =
        TopSemiringWithConsts a b ea eb ∪ TopSemiringWithConsts a b eb ea ∧
      Disjoint (TopSemiringWithConsts a b ea eb) (TopSemiringWithConsts a b eb ea) ∧
      HasNonexpansiveSDR (TopSemiringWithConsts a b ea eb) (intervalMaxOp, intervalMinOp) ∧
      HasNonexpansiveSDR (TopSemiringWithConsts a b eb ea) (intervalMinOp, intervalMaxOp) ∧
      IsConnected (TopSemiringWithConsts a b ea eb) ∧
      IsConnected (TopSemiringWithConsts a b eb ea) ∧
      (∃ R : IntervalOp a b × IntervalOp a b → IntervalOp a b × IntervalOp a b,
        Isometry R ∧ (∀ p, R (R p) = p) ∧
        R '' TopSemiringWithConsts a b ea eb = TopSemiringWithConsts a b eb ea) ∧
      IsHomotopyEquivBool (TopSemiringSpace a b)) ∧
    HasNonexpansiveSDR SemiringRegimeI (intervalMaxOp, intervalMinOp) ∧
    HasNonexpansiveSDR (SemiringRegimeI ∪ SemiringRegimeII) (intervalMaxOp, intervalMinOp) ∧
    HasNonexpansiveSDR (SemiringRegimeI ∪ SemiringRegimeIII) (intervalMaxOp, intervalMinOp) ∧
    HasNonexpansiveSDR
      {p ∈ TopSemiringWithConsts 0 1 unitZero unitOne | p.2 = intervalMinOp}
      (intervalMaxOp, intervalMinOp) ∧
    (∃ Ψ : (ℕ → Set.Icc (0 : ℝ) 1) → IntervalOp 0 1 × IntervalOp 0 1,
      (∀ t : ℕ → Set.Icc (0 : ℝ) 1, Ψ t ∈ SemiringRegimeI) ∧
      Topology.IsEmbedding Ψ ∧
      ∀ t₁ t₂ : ℕ → Set.Icc (0 : ℝ) 1,
        dist (Ψ t₁) (Ψ t₂) = ⨆ k : ℕ, |(t₁ k).1 - (t₂ k).1| / (2 : ℝ) ^ (k + 2)) := by
  sorry

theorem campion_power_addition_exact_distance_and_orbit_closures :
    (∃ P : ℝ → IntervalOp 0 1,
      (∀ σ : ℝ, 0 < σ →
        IsCampionPowerAdd σ (P σ) ∧
        (∀ m : IntervalOp 0 1, IsCampionPowerAdd σ m → m = P σ) ∧
        P σ ∈ monoidIsoOrbit standardAddOp ∧
        dist (P σ) intervalMaxOp = ((2 : ℝ) ^ (σ / 2) - 1) / ((2 : ℝ) ^ (σ / 2) + 1)) ∧
      Filter.Tendsto P (nhdsWithin 0 (Set.Ioi 0)) (nhds intervalMaxOp)) ∧
    (∃ zMap : IntervalOp 0 1 → Set.Icc (0 : ℝ) 1,
      (∀ m ∈ TopCommMonoidWithUnit 0 1 unitZero, IsAbsorbingElem m (zMap m)) ∧
      ContinuousOn zMap (TopCommMonoidWithUnit 0 1 unitZero)) ∧
    closure (monoidIsoOrbit standardAddOp) = ISemigroupSpace ∧
    closure (monoidIsoOrbit nilpotentAddOp) = ISemigroupSpace ∧
    (∀ m ∈ ISemigroupSpace, IsClosed (monoidIsoOrbit m) ↔ m = intervalMaxOp) ∧
    IsClosed InvolutionCommMonoidSpace ∧
    (∃ sStd sLuk sMin : IntervalOp 0 1,
      sStd ∈ InvolutionCommMonoidSpace ∧
      sLuk ∈ InvolutionCommMonoidSpace ∧
      sMin ∈ InvolutionCommMonoidSpace ∧
      (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ sStd = sLuk) ∧
      (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ sStd = sMin) ∧
      (¬ ∃ φ : Set.Icc (0 : ℝ) 1 ≃ₜ Set.Icc (0 : ℝ) 1, conjugateOp φ sLuk = sMin) ∧
      closure (monoidIsoOrbit sStd) = InvolutionCommMonoidSpace ∧
      closure (monoidIsoOrbit sLuk) = InvolutionCommMonoidSpace ∧
      (∀ m ∈ InvolutionCommMonoidSpace,
        (closure (monoidIsoOrbit m) ∩ monoidIsoOrbit sMin).Nonempty) ∧
      (∀ m ∈ InvolutionCommMonoidSpace,
        IsClosed (monoidIsoOrbit m) ↔ m ∈ monoidIsoOrbit sMin)) ∧
    (∀ m₁ ∈ InvolutionCommMonoidSpace, ∀ m₂ ∈ ISemigroupSpace, dist m₁ m₂ = 1) := by
  sorry

theorem semiring_four_regime_diamond_stratification :
    (∃ invMap : IntervalOp 0 1 × IntervalOp 0 1 → Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1,
      ContinuousOn invMap (TopSemiringWithConsts 0 1 unitZero unitOne) ∧
      ∀ p ∈ TopSemiringWithConsts 0 1 unitZero unitOne,
        IsAbsorbingElem p.1 (invMap p).1 ∧ (invMap p).2 = p.1 (unitOne, unitOne)) ∧
    closure SemiringRegimeI = SemiringRegimeI ∧
    closure (semiringIsoOrbit (intervalMaxOp, standardMulOp)) = SemiringRegimeI ∧
    closure (semiringIsoOrbit (intervalMaxOp, lukasiewiczMulOp)) = SemiringRegimeI ∧
    closure SemiringRegimeII = SemiringRegimeI ∪ SemiringRegimeII ∧
    closure SemiringRegimeIII = SemiringRegimeI ∪ SemiringRegimeIII ∧
    closure SemiringRegimeIV = TopSemiringWithConsts 0 1 unitZero unitOne ∧
    (∃ U : Set (IntervalOp 0 1 × IntervalOp 0 1), IsOpen U ∧
      SemiringRegimeIV = TopSemiringWithConsts 0 1 unitZero unitOne ∩ U) ∧
    (∀ p ∈ TopSemiringWithConsts 0 1 unitZero unitOne,
      (intervalMaxOp, intervalMinOp) ∈ closure (semiringIsoOrbit p)) ∧
    (∀ p ∈ TopSemiringWithConsts 0 1 unitZero unitOne,
      IsClosed (semiringIsoOrbit p) ↔ p = (intervalMaxOp, intervalMinOp)) := by
  sorry

theorem nonabsorbing_bimonoid_semiring_four_sectors {a b : ℝ} (hab : a < b) :
    (intervalMaxOp, standardAddOp) ∈ TopBiMonoidSemiringWithConsts 0 1 unitZero unitZero ∧
    ∃ ea eb : Set.Icc a b, ea.1 = a ∧ eb.1 = b ∧
      IsClosed (TopBiMonoidSemiringSpace a b) ∧
      TopBiMonoidSemiringSpace a b =
        TopBiMonoidSemiringWithConsts a b ea ea ∪ TopBiMonoidSemiringWithConsts a b ea eb ∪
        TopBiMonoidSemiringWithConsts a b eb ea ∪ TopBiMonoidSemiringWithConsts a b eb eb ∧
      (∀ z₁ u₁ z₂ u₂ : Set.Icc a b, (z₁, u₁) ≠ (z₂, u₂) →
        Disjoint (TopBiMonoidSemiringWithConsts a b z₁ u₁)
          (TopBiMonoidSemiringWithConsts a b z₂ u₂)) ∧
      (∀ z u : Set.Icc a b, (z = ea ∨ z = eb) → (u = ea ∨ u = eb) →
        IsClosed (TopBiMonoidSemiringWithConsts a b z u) ∧
        (∃ p ∈ TopBiMonoidSemiringWithConsts a b z u, ¬ IsCommutativeOp p.2)) ∧
      (∀ p ∈ TopBiMonoidSemiringWithConsts a b ea ea, ∀ x : Set.Icc a b, p.1 (x, x) = x) ∧
      (∀ p ∈ TopBiMonoidSemiringWithConsts a b eb eb, ∀ x : Set.Icc a b, p.1 (x, x) = x) ∧
      HasNonexpansiveSDR (TopBiMonoidSemiringWithConsts a b ea ea)
        (intervalMaxOp, intervalMaxOp) ∧
      HasNonexpansiveSDR (TopBiMonoidSemiringWithConsts a b eb eb)
        (intervalMinOp, intervalMinOp) := by
  sorry

end Mathoverflow426602

end
