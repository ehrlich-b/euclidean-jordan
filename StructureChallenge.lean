/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import Mathlib.Algebra.Jordan.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Trace

set_option linter.style.longLine false

/-!
# Structure theory of Euclidean Jordan algebras: the trace form and the frame Peirce decomposition

Six theorems in two parts.  They are grouped because they are the two halves of one story: that a
Jordan algebra *produces* the Euclidean structure its classification needs, and that a Jordan
frame then *splits* it.

**Part I — `JordanTraceForm`, four theorems.**  `τ(x, y) := tr(L_{x * y})`, built from the
multiplication alone, is symmetric, is **associative** (`τ(x * y, z) = τ(y, x * z)`), and — once
formal reality and finite dimension are added — is positive definite.  So a finite-dimensional
formally real commutative Jordan algebra is Euclidean with no inner product having been supplied.

**Part II — `JordanFramePeirce`, two theorems.**  For an algebra that already carries an
associative inner product, and a Jordan frame `p₁, …, pₙ` inside it, the joint eigenspaces of
`L_{p₁}, …, L_{pₙ}` — indexed by *unordered* pairs, so `V_{ij}` and `V_{ji}` are counted once —
form an internal direct sum `J = ⨁_{i ≤ j} V_{ij}`, and each diagonal block `V_{ii}` is a line.

## The two parts sit at different generality tiers, and are not harmonised

This is deliberate and is the main thing to check when reading the six statements together.

* Part I is stated over `[NonUnitalNonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J]`.
  There is **no norm, no inner product, no unit and no order** in sight, and `traceForm_assoc`
  additionally needs **no finite-dimensionality**; only the two positivity theorems take
  `Module.Finite ℝ J` and formal reality, and each takes them as its own explicit hypotheses.
* Part II is stated over `[NormedAddCommGroup J] [InnerProductSpace ℝ J]` together with its own
  `EuclideanJordanAlgebra` class, which supplies a unit and an associative inner product as
  hypotheses.  Finite-dimensionality is taken by the second theorem only.

Every theorem below keeps exactly the binders it was stated with; none has been widened or
narrowed to match the other part.  In particular **nothing here says that the form Part I builds
is the inner product Part II assumes**.  That identification is true for the Faraut–Korányi trace
form and is the reason the two parts belong in one development, but it is not a theorem below,
and no theorem of either part is used in the proof of the other.

The namespaces `JordanTraceForm` and `JordanFramePeirce` are disjoint, and each part defines from
Mathlib alone every piece of vocabulary its statements mention.  The two part-level docstrings
that follow are the originals, and each is honest about its own part's hypotheses,
countermodels, and non-claims.
-/

/-! # Part I: the Jordan trace form -/

/-!
# The Jordan trace form: a Euclidean inner product produced, not postulated

A **Euclidean Jordan algebra** is normally *presented* as a finite-dimensional real inner
product space whose commutative product satisfies the Jordan identity
`(a * b) * (a * a) = a * (b * (a * a))` and is *associative against the inner product*,
`⟪x * y, z⟫ = ⟪y, x * z⟫`. That presentation supplies the inner product from outside and then
demands a compatibility from it. This file states the theorem which makes the supply
unnecessary: **the multiplication alone produces such a form.**

For `x : J` write `L_x : J →ₗ[ℝ] J` for the multiplication operator `y ↦ x * y` (`mulL` below),
and set

  `jtr x := tr(L_x)`,   `τ(x, y) := jtr (x * y) = tr(L_{x * y})`.

The four theorems registered here say that `τ` is a bilinear form (that is its *type*), that it
is symmetric, that it is **associative** — `τ(x * y, z) = τ(y, x * z)` — and that it is
**positive definite**: `τ(x, x) ≥ 0` always, with equality only at `x = 0` — with no inner
product having been assumed anywhere. The statements neither assume a unit nor conclude one, so
they supply the Euclidean form and nothing beyond it; on a *unital* such algebra, substituting
`τ` for `⟪·, ·⟫` then yields a Euclidean Jordan algebra in the presented sense, but the unit must
come from elsewhere. The classical treatments are J. Faraut and A. Koranyi, *Analysis on
Symmetric Cones*
(Oxford, 1994), Chapters II-III, and K. McCrimmon, *A Taste of Jordan Algebras* (Springer, 2004),
Chapter II.

## Everything the statement mentions, from Mathlib

`IsCommJordan` is Mathlib's Jordan-identity typeclass; `NonUnitalNonAssocCommRing` carries the
commutative, non-associative, non-unital product; `LinearMap.trace` is Mathlib's trace of an
endomorphism of a module; `LinearMap.mk₂` is Mathlib's bundler for a bilinear map;
`Module.Finite ℝ J` is Mathlib's finite generation. The only definitions this part makes are
`mulL`, `mulLₗ`, `jtr` and `traceForm`, together with the scalar-commutation lemma they need, and
none of them mentions a norm, an inner product, an order, an idempotent, a spectrum or a unit.
(Part II of this file works over a normed carrier and defines its own vocabulary there; its
namespace is disjoint from this one, and neither part's definitions occur in the other's
statements.)

**Formal reality is an explicit hypothesis, not a class**: `hfr` says that a vanishing sum of
squares has vanishing summands. It is spelled over `Fin k` exactly as in `SpectralChallenge.lean`.

**On `[IsScalarTower ℝ J J]`.** It says `(r • x) * y = r • (x * y)`; with commutativity it also
gives `x * (r • y) = r • (x * y)`, which is `mul_smul_comm'` below, so `SMulCommClass ℝ J J` does
not have to be assumed separately. It is what makes `L_x` an ℝ-linear map, hence what makes
`tr(L_x)` exist at all — without it there is nothing to take a trace of.

## The hypotheses are not uniform, and are not made uniform

Each theorem is stated at its own generality, and they differ:

* `traceForm_comm` needs only the commutative product and the module structure. **No Jordan
  identity**: it is `mul_comm` under `jtr`.
* `traceForm_assoc` adds `IsCommJordan` and nothing else. In particular **finite-dimensionality
  is not needed**, which is not obvious: `LinearMap.trace` is total (it is `0` on a module with
  no finite basis) and the cyclicity `tr(fg) = tr(gf)` used in the proof is unconditional. The
  argument is that the quadrilinear form of the Jordan identity,
  `L_{(a*c)*y} + L_a L_y L_c + L_c L_y L_a = L_a L_{c*y} + L_c L_{a*y} + L_y L_{a*c}`,
  has a right-hand side symmetric under permuting `(a, c, y)`, so `tr(L_{(a*c)*y})` is too.
* `traceForm_self_nonneg` and `traceForm_self_eq_zero_iff` add formal reality **and**
  `Module.Finite ℝ J`, because they go through the spectral theorem.

Formal reality is not removable, and the countermodel is `ℂ` regarded as a real algebra: it is
commutative and associative, hence Jordan, and finite-dimensional over `ℝ`, but `i * i + 1 * 1 = 0`
is a vanishing sum of squares with nonzero summands. There `L_{i * i} = L_{-1} = -id`, so
`τ(i, i) = -2 < 0` and both positivity statements fail outright.

Finite-dimensionality is not removable from `traceForm_self_eq_zero_iff`, with countermodel
`ℝ[X]` — commutative, associative, formally real, no finite `ℝ`-basis. `LinearMap.trace` is
**total**: it is defined to be `0` on a module admitting no finite basis. So `τ` vanishes
identically on `ℝ[X]` and `τ(X, X) = 0` with `X ≠ 0`. That same degeneracy is why dropping
`Module.Finite` from `traceForm_self_nonneg` would leave a true statement; it is retained there
because the proof runs through the spectral theorem, which does need it, and because the two
positivity theorems are meant to be read as one package.

## What is NOT claimed: `τ` is not normalised

`τ` is **not** shown to be *the* Jordan trace form of Faraut-Koranyi, that is, the one built from
the sum of the eigenvalues of `x`. It is built from `tr(L_x)`, the trace of the multiplication
operator on the whole of `J`. Where a unit `e` exists these differ: `L_e = id`, so
`jtr e = finrank ℝ J`, whereas the normalised trace form would give the **rank** of `J`. (On
`Sym_3(ℝ)`: `6` against `3`.) That is a remark about the two conventions and is not among the
theorems below; the carrier here need not even have a unit, so the normalisation cannot be stated
at this generality. Nothing downstream of these four theorems needs it — a Euclidean Jordan
algebra structure asks for *an* associative positive definite form, not for a normalised one.

Also not claimed: no uniqueness of such a form, no relation of `τ` to any inner product that `J`
may already carry, no nondegeneracy statement beyond definiteness on the diagonal, no
simplicity, no classification, and nothing about the cone of squares.
-/

namespace JordanTraceForm

variable {J : Type*} [NonUnitalNonAssocCommRing J] [Module ℝ J] [IsScalarTower ℝ J J]

/-- In a *commutative* algebra the scalar-tower rule `(r • a) * b = r • (a * b)` already gives
the `SMulCommClass` rule on the other side, so only `IsScalarTower ℝ J J` has to be assumed. -/
theorem mul_smul_comm' (r : ℝ) (a b : J) : a * (r • b) = r • (a * b) := by
  rw [mul_comm, smul_mul_assoc, mul_comm]

/-- **The Jordan multiplication operator** `L_c : y ↦ c * y`, as an `ℝ`-linear map. Its
`ℝ`-linearity is exactly what the scalar tower buys, and it is what makes `L_c` traceable. -/
def mulL (c : J) : J →ₗ[ℝ] J where
  toFun y := c * y
  map_add' := mul_add c
  map_smul' r y := mul_smul_comm' r c y

@[simp] theorem mulL_apply (c y : J) : mulL c y = c * y := rfl

/-- `L_·` bundled as a linear map in the multiplier, which is what makes `jtr` linear. -/
def mulLₗ : J →ₗ[ℝ] J →ₗ[ℝ] J where
  toFun := mulL
  map_add' a b := by ext y; simp only [mulL_apply, LinearMap.add_apply, add_mul]
  map_smul' r a := by
    ext y
    simp only [mulL_apply, LinearMap.smul_apply, RingHom.id_apply, smul_mul_assoc]

@[simp] theorem mulLₗ_apply (a : J) : mulLₗ a = mulL a := rfl

/-- **The Jordan trace functional** `x ↦ tr(L_x)`, as an `ℝ`-linear form. Not normalised: see
the module docstring. -/
noncomputable def jtr : J →ₗ[ℝ] ℝ := (LinearMap.trace ℝ J).comp mulLₗ

@[simp] theorem jtr_apply (x : J) : jtr x = LinearMap.trace ℝ J (mulL x) := rfl

/-- **The Jordan trace form** `τ(x, y) = tr(L_{x * y})`, bundled as an `ℝ`-bilinear form.

Bilinearity is not a theorem below because it is the *type*: the four `mk₂` fields are additivity
and homogeneity in each argument, and they are immediate from linearity of `jtr` and
bilinearity of the product. -/
noncomputable def traceForm : J →ₗ[ℝ] J →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun x y => jtr (x * y))
    (fun x x' y => by rw [add_mul, map_add])
    (fun r x y => by rw [smul_mul_assoc, map_smul, smul_eq_mul])
    (fun x y y' => by rw [mul_add, map_add])
    (fun r x y => by rw [mul_smul_comm' r x y, map_smul, smul_eq_mul])

@[simp] theorem traceForm_apply (x y : J) : traceForm x y = jtr (x * y) := rfl

/-- **The trace form is symmetric**: `τ(x, y) = τ(y, x)`.

No Jordan identity, no finite dimension, no formal reality: this is commutativity of the product
underneath `jtr`, and it is registered at that generality deliberately. -/
theorem traceForm_comm (x y : J) : traceForm x y = traceForm y x := sorry

/-- **The trace form is associative**: `τ(x * y, z) = τ(y, x * z)`.

This is the compatibility that the standard presentation of a Euclidean Jordan algebra *assumes*
of its inner product, here proved of a form manufactured from the multiplication alone. It is the
main theorem of this file.

Note the hypotheses, which are weaker than one expects. Beyond the commutative product and the
`ℝ`-module structure only `IsCommJordan` — the Jordan identity — is assumed: **no finite
dimension, no formal reality, no unit, no positivity, no idempotents, no spectral theory.**
`LinearMap.trace` is total, so the statement is meaningful (and true) even when `J` has no finite
basis and every trace in sight is `0`. -/
theorem traceForm_assoc [IsCommJordan J] (x y z : J) :
    traceForm (x * y) z = traceForm y (x * z) := sorry

/-- **The trace form is positive semidefinite**: `τ(x, x) ≥ 0`.

`hfr` is formal reality: a vanishing sum of squares has vanishing summands. With
`Module.Finite ℝ J` it yields a spectral resolution `x = ∑ᵢ λᵢ qᵢ` into orthogonal idempotents,
whence `x * x = ∑ᵢ λᵢ² qᵢ` and `τ(x, x) = ∑ᵢ λᵢ² tr(L_{qᵢ})`; and for an idempotent `c` the Peirce
split `L_c = P₁(c) + ½ P_{1/2}(c)` writes `tr(L_c)` as a nonnegative combination of traces of
idempotent endomorphisms, which are the ranks of their ranges.

Formal reality is essential: `ℂ` over `ℝ` is a finite-dimensional commutative associative Jordan
algebra with `τ(i, i) = -2`. See the module docstring, which is also honest about the weaker
role `Module.Finite ℝ J` plays in this particular statement. -/
theorem traceForm_self_nonneg [IsCommJordan J] [Module.Finite ℝ J]
    (hfr : ∀ (k : ℕ) (f : Fin k → J), (∑ i, f i * f i) = 0 → ∀ i, f i = 0) (x : J) :
    0 ≤ traceForm x x := sorry

/-- **The trace form is definite**: `τ(x, x) = 0 ↔ x = 0`.

Together with `traceForm_comm`, `traceForm_assoc` and `traceForm_self_nonneg` this is the whole
of the assertion that `τ` is a symmetric associative positive definite bilinear form — the
Euclidean form supplied by the multiplication itself. It is only the form: unitality, which a
Euclidean Jordan algebra also requires, is neither assumed nor concluded here.

The nontrivial direction is `→`. It rests on a sharpening of the estimate behind
`traceForm_self_nonneg`: for a **nonzero** idempotent `c` one has `tr(L_c) ≥ 1`, because
`P₁(c) c = c` makes the range of the Peirce projection `P₁(c)` nonzero, hence of rank at least
one. So a vanishing `∑ᵢ λᵢ² tr(L_{qᵢ})` kills every `λᵢ` whose idempotent is nonzero, and the
terms with `qᵢ = 0` contribute nothing to `x` anyway. -/
theorem traceForm_self_eq_zero_iff [IsCommJordan J] [Module.Finite ℝ J]
    (hfr : ∀ (k : ℕ) (f : Fin k → J), (∑ i, f i * f i) = 0 → ∀ i, f i = 0) (x : J) :
    traceForm x x = 0 ↔ x = 0 := sorry

end JordanTraceForm

/-! # Part II: the frame Peirce decomposition -/

/-!
# The Peirce decomposition of a Euclidean Jordan algebra relative to a Jordan frame

A **Euclidean Jordan algebra** is a real inner-product space `J` carrying a commutative bilinear
product `∘` with unit `1`, satisfying the Jordan identity `x ∘ (x² ∘ y) = x² ∘ (x ∘ y)` and the
associativity of the inner product `⟪x ∘ y, z⟫ = ⟪y, x ∘ z⟫` (Faraut–Korányi, *Analysis on
Symmetric Cones*, Definition III.1.1).  `EuclideanJordanAlgebra` below is exactly that, written
as a class.

An idempotent `c` (`c ∘ c = c`) is **primitive** when it is nonzero and cannot be split: the only
idempotents `d` of the Peirce subalgebra `J₂(c) = {x | c ∘ x = x}` are `0` and `c`.  A **Jordan
frame** is a family `p₁, …, pₙ` of pairwise-orthogonal (`pᵢ ∘ pⱼ = 0` for `i ≠ j`) primitive
idempotents that is complete (`∑ᵢ pᵢ = 1`).

Left multiplication `L_c : x ↦ c ∘ x` by an idempotent is diagonalisable with eigenvalues `1`,
`½` and `0`; that is the Peirce decomposition at a single idempotent.  For a Jordan frame the
operators `L_{p₁}, …, L_{pₙ}` are simultaneously diagonalisable, and the surviving joint
eigenspaces — the **blocks** — are indexed by *unordered pairs* of indices:

* `V_{ii} := {x | pᵢ ∘ x = x}`, the `1`-eigenspace of `L_{pᵢ}`;
* `V_{ij} := {x | pᵢ ∘ x = ½ • x ∧ pⱼ ∘ x = ½ • x}` for `i ≠ j`, the joint `½`-eigenspace of
  `L_{pᵢ}` and `L_{pⱼ}`.

This file states the two theorems that turn that list of subspaces into a decomposition of `J`:

1. **`frameBlock_isInternal`** — the blocks are an internal direct sum, `J = ⨁_{i ≤ j} V_{ij}`.
   Equivalently: they are independent and they span.
2. **`finrank_frameBlock_diag`** — each diagonal block is a line, `dim_ℝ V_{ii} = 1`.  (It is in
   fact `ℝ ∙ pᵢ`, but the dimension is the form the coordinatization consumes.)

Together these are Faraut–Korányi Theorem IV.2.1.  They are the starting point of the
Jordan–von Neumann–Wigner classification: once `J = ⨁_{i ≤ j} V_{ij}` with one-dimensional
diagonal, the off-diagonal blocks `V_{ij}` all carry a common composition algebra structure and
`J` is recognised as a matrix algebra `H_n(K)`.  The multiplication table of the blocks
(`V_{ij} ∘ V_{jk} ⊆ V_{ik}`, `V_{ij} ∘ V_{kl} = 0` for disjoint index pairs, and so on) is the
next step and is *not* stated here.

## Why the blocks are indexed by `Sym2 (Fin n)`

`V_{ij}` and `V_{ji}` are literally the same subspace — the defining conditions are a conjunction
that is symmetric in `i` and `j`, and the eigenvalue `blockCoef i j` is symmetric too.  So the
honest index set for the family is the type of *unordered* pairs `Sym2 (Fin n)`, and the direct
sum runs over it with no double counting.  That is what "`⨁_{i ≤ j}`" means in the informal
statement, and using `Sym2` rather than `{q : Fin n × Fin n // q.1 ≤ q.2}` avoids having to
choose a representative.  `frameBlockRaw` is the ordered-pair family, `frameBlockRaw_comm` is its
symmetry, and `frameBlock` is the descent of the former along the latter; `frameBlock_mk`
(`frameBlock F s(i, j) = frameBlockRaw F i j`, by `rfl`) is the bridge a reader should use to see
what the statement says at a concrete pair of indices.

`DirectSum.IsInternal (frameBlock F)` is Mathlib's predicate saying that the canonical map
`⨁_{s : Sym2 (Fin n)} V_s → J` is bijective — that is, independence *and* spanning, which is the
full strength of the decomposition and not merely the spanning half.

## What is and is not assumed

Assumed for both theorems: `J` is a real inner-product space (`NormedAddCommGroup` plus
`InnerProductSpace ℝ`) carrying `EuclideanJordanAlgebra`, and `F : JordanFrame J n` is a Jordan
frame of some cardinality `n`, carried as **data**.

★ **Finite-dimensionality is assumed only for the second theorem.**  `frameBlock_isInternal`
holds with no dimension hypothesis at all; `finrank_frameBlock_diag` takes
`[FiniteDimensional ℝ J]`, because the proof that a primitive idempotent's Peirce subalgebra is a
line runs the spectral theorem inside that subalgebra, and the spectral theorem is false without
the dimension hypothesis (`ℝ[X]` satisfies every other hypothesis with no nonconstant
resolution).

★ **The inner product is an arbitrary associative one, not the trace form.**  Faraut–Korányi fix
`⟪x, y⟫ = tr(x ∘ y)`; the class below asks only that *some* positive-definite associative inner
product exist.  That is the weaker hypothesis, so the theorems below are the stronger statements.
Positive-definiteness is not stated as a field: it is already part of `InnerProductSpace ℝ J`.
Formal reality is not a hypothesis either — it follows from the associativity of the inner
product, by pairing a vanishing sum of squares against `1`.

★ **Primitivity is a formal hypothesis of both theorems; only the second one spends it.**
`JordanFrame` carries primitivity, so `frameBlock_isInternal` assumes it formally even though its
proof never uses it.  The stronger statement — that the blocks of a merely orthogonal complete
idempotent family already decompose `J` — is **not formalized here**.  It is
`dim V_{ii} = 1` that cashes primitivity out, and that is why the two theorems are stated
together: the decomposition is useless for classification without the one-dimensionality.

★ **No claim is made about the rank of `J`.**  A frame is carried as data of a given cardinality
`n`; that `n` equals the rank of `J`, or that all frames have the same cardinality
(Faraut–Korányi IV.2.5, conjugacy of frames), is neither assumed nor concluded here.  Do not read
`frameBlock_isInternal` as a statement about `rank J`.

Not assumed: no associativity or power-associativity as a hypothesis, no simplicity, no
classification, no identification of `J` with a matrix algebra, no ordered-space structure, no
continuity beyond what the norm gives for free, and no `n ≥ 3`.

## The vocabulary used here

Everything the two statements mention is defined below from Mathlib alone: the class
`EuclideanJordanAlgebra`, the predicates `IsOrthIdemFamily` and `IsPrimitive`, the structure
`JordanFrame`, the eigenspace `eigSub`, the eigenvalue `blockCoef`, and the block families
`frameBlockRaw` and `frameBlock`.  Nothing else is imported beyond core Mathlib.
-/

noncomputable section

namespace JordanFramePeirce

/-- A **Euclidean Jordan algebra**: a real inner-product space carrying a commutative bilinear
product with unit, satisfying the Jordan identity and the associativity of the inner product.

This is Faraut–Korányi's definition (FK III.1.1) with two deliberate weakenings, both of which
make the theorems below *stronger*: finite-dimensionality is not a field (it is carried as a
separate `[FiniteDimensional ℝ J]` argument exactly where it is needed), and the inner product is
an arbitrary associative one rather than the Jordan trace form.

Distributivity and homogeneity are stated on the left only; commutativity supplies the right-hand
versions. -/
class EuclideanJordanAlgebra (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    extends Mul J, One J where
  /-- The Jordan product is commutative. -/
  mul_comm : ∀ x y : J, x * y = y * x
  /-- The Jordan product is additive in its left argument. -/
  add_mul : ∀ x y z : J, (x + y) * z = x * z + y * z
  /-- The Jordan product is homogeneous in its left argument. -/
  smul_mul : ∀ (r : ℝ) (x y : J), (r • x) * y = r • (x * y)
  /-- `1` is a unit for the Jordan product. -/
  one_mul : ∀ x : J, (1 : J) * x = x
  /-- The Jordan identity, `x ∘ (x² ∘ y) = x² ∘ (x ∘ y)`. -/
  jordan : ∀ x y : J, x * ((x * x) * y) = (x * x) * (x * y)
  /-- The inner product is associative: `⟪x ∘ y, z⟫ = ⟪y, x ∘ z⟫`.  This is what "Euclidean"
  adds to "formally real". -/
  inner_assoc : ∀ x y z : J, inner ℝ (x * y) z = inner ℝ y (x * z)

variable {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J] [EuclideanJordanAlgebra J]

namespace EuclideanJordanAlgebra

/-- Left multiplication by `0` is `0` — the one ring axiom the class does not state, obtained
from additivity at `(0, 0, a)`. -/
theorem zero_mul' (a : J) : (0 : J) * a = 0 := by
  have h : (0 : J) * a + (0 : J) * a = (0 : J) * a + 0 := by
    rw [add_zero, ← add_mul, add_zero]
  exact add_left_cancel h

theorem mul_zero' (a : J) : a * (0 : J) = 0 := by rw [mul_comm, zero_mul']

theorem mul_add' (a x y : J) : a * (x + y) = a * x + a * y := by
  rw [mul_comm a (x + y), add_mul, mul_comm x a, mul_comm y a]

theorem mul_smul' (r : ℝ) (a x : J) : a * (r • x) = r • (a * x) := by
  rw [mul_comm a (r • x), smul_mul, mul_comm x a]

end EuclideanJordanAlgebra

/-! ## Orthogonal idempotent families, primitivity, and Jordan frames -/

/-- A family of pairwise-orthogonal idempotents.  Completeness is deliberately *not* part of this
predicate; it is a separate field of `JordanFrame`. -/
structure IsOrthIdemFamily {n : ℕ} (p : Fin n → J) : Prop where
  /-- Each member is idempotent. -/
  idem : ∀ i, p i * p i = p i
  /-- Distinct members are orthogonal. -/
  orth : ∀ i j, i ≠ j → p i * p j = 0

/-- A **primitive idempotent**: a nonzero idempotent that cannot be split, i.e. the only
idempotents of the Peirce subalgebra `J₂(c) = {x | c ∘ x = x}` are `0` and `c` itself.

The third clause is stated in the ambient algebra — `d` idempotent with `c ∘ d = d`, which is
membership in `J₂(c)` — rather than over a subtype, so that it can be checked without first
producing the subalgebra. -/
def IsPrimitive (c : J) : Prop :=
  c * c = c ∧ c ≠ 0 ∧ ∀ d : J, d * d = d → c * d = d → d = 0 ∨ d = c

/-- A **Jordan frame**: a complete family of pairwise-orthogonal primitive idempotents.

Carried as data, indexed by `Fin n`, so that its cardinality is available without any
well-definedness theorem.  In particular `n` is *not* asserted to be the rank of `J`. -/
structure JordanFrame (J : Type*) [NormedAddCommGroup J] [InnerProductSpace ℝ J]
    [EuclideanJordanAlgebra J] (n : ℕ) where
  /-- The idempotents. -/
  p : Fin n → J
  /-- They are idempotent and pairwise orthogonal. -/
  orthIdem : IsOrthIdemFamily p
  /-- Each is primitive. -/
  primitive : ∀ i, IsPrimitive (p i)
  /-- They sum to the unit. -/
  complete : ∑ i, p i = 1

/-! ## The blocks -/

/-- The `r`-eigenspace of `L_a : x ↦ a ∘ x`, as a submodule. -/
def eigSub (a : J) (r : ℝ) : Submodule ℝ J where
  carrier := {x : J | a * x = r • x}
  add_mem' := fun {u v} hu hv => by
    change a * (u + v) = r • (u + v)
    rw [EuclideanJordanAlgebra.mul_add', hu, hv, smul_add]
  zero_mem' := by
    change a * 0 = r • (0 : J)
    rw [EuclideanJordanAlgebra.mul_zero', smul_zero]
  smul_mem' := fun t x hx => by
    change a * (t • x) = r • (t • x)
    rw [EuclideanJordanAlgebra.mul_smul', hx, smul_comm]

@[simp] theorem mem_eigSub {a : J} {r : ℝ} {x : J} : x ∈ eigSub a r ↔ a * x = r • x := Iff.rfl

variable {n : ℕ}

/-- The eigenvalue attached to the pair `(i, j)`: `1` on the diagonal, `½` off it. -/
def blockCoef (i j : Fin n) : ℝ := if i = j then 1 else (2 : ℝ)⁻¹

theorem blockCoef_comm (i j : Fin n) : blockCoef i j = blockCoef j i := by
  unfold blockCoef
  by_cases h : i = j
  · simp [h]
  · simp [h, Ne.symm h]

/-- `V_{ij}` before it is pushed through `Sym2`: the joint `blockCoef i j`-eigenspace of `L_{pᵢ}`
and `L_{pⱼ}`.  On the diagonal this is `J₂(pᵢ) = {x | pᵢ ∘ x = x}`; off it, the joint
`½`-eigenspace. -/
def frameBlockRaw (F : JordanFrame J n) (i j : Fin n) : Submodule ℝ J :=
  eigSub (F.p i) (blockCoef i j) ⊓ eigSub (F.p j) (blockCoef i j)

theorem frameBlockRaw_comm (F : JordanFrame J n) (i j : Fin n) :
    frameBlockRaw F i j = frameBlockRaw F j i := by
  unfold frameBlockRaw
  rw [blockCoef_comm i j, inf_comm]

/-- **`V_{ij}`**, indexed by unordered pairs.  For `i ≠ j` the joint `½`-eigenspace of `L_{pᵢ}`
and `L_{pⱼ}`; on the diagonal, `J₂(pᵢ)`. -/
def frameBlock (F : JordanFrame J n) : Sym2 (Fin n) → Submodule ℝ J :=
  Sym2.lift ⟨frameBlockRaw F, frameBlockRaw_comm F⟩

@[simp] theorem frameBlock_mk (F : JordanFrame J n) (i j : Fin n) :
    frameBlock F s(i, j) = frameBlockRaw F i j := rfl

theorem mem_frameBlock_diag {F : JordanFrame J n} {i : Fin n} {x : J} :
    x ∈ frameBlock F s(i, i) ↔ F.p i * x = x := by
  simp [frameBlockRaw, blockCoef]

theorem mem_frameBlock_off {F : JordanFrame J n} {i j : Fin n} (hij : i ≠ j) {x : J} :
    x ∈ frameBlock F s(i, j) ↔ F.p i * x = (2 : ℝ)⁻¹ • x ∧ F.p j * x = (2 : ℝ)⁻¹ • x := by
  simp [frameBlockRaw, blockCoef, hij]

/-! ## The two theorems -/

/-- **The frame Peirce decomposition: `J = ⨁_{i ≤ j} V_{ij}`.**

For a Jordan frame `p₁, …, pₙ` of a Euclidean Jordan algebra `J`, the blocks `V_{ij}` — indexed
by unordered pairs, so that `V_{ij}` and `V_{ji}` are counted once — form an internal direct sum
decomposition of `J`: the canonical map `⨁_{s : Sym2 (Fin n)} V_s → J` is bijective.  That is
independence *and* spanning.

Reference: J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford 1994, Theorem IV.2.1.

No dimension hypothesis is needed.  Primitivity remains a *formal hypothesis* of this statement —
it is carried by `JordanFrame` — but the proof does not spend it: see the module docstring. -/
theorem frameBlock_isInternal (F : JordanFrame J n) : DirectSum.IsInternal (frameBlock F) := sorry

/-- **The diagonal blocks are lines: `dim V_{ii} = 1`.**

This is where primitivity of the frame's members is spent, and where finite-dimensionality is
needed.  `V_{ii}` is the Peirce subalgebra `J₂(pᵢ)`, which is itself a Euclidean Jordan algebra
with unit `pᵢ`; the spectral theorem inside it writes every element as a real combination of
idempotents of `J₂(pᵢ)`, and primitivity says each of those is `0` or `pᵢ`.  So
`V_{ii} = ℝ ∙ pᵢ`, and `pᵢ ≠ 0`.

Reference: J. Faraut and A. Korányi, *Analysis on Symmetric Cones*, Oxford 1994, Theorem IV.2.1.

★ This is a statement about one block of a frame carried as data.  It is *not* a statement about
`rank J`, and nothing here converts it into one. -/
theorem finrank_frameBlock_diag [FiniteDimensional ℝ J] (F : JordanFrame J n) (i : Fin n) :
    Module.finrank ℝ ↥(frameBlock F s(i, i)) = 1 := sorry

end JordanFramePeirce

end
