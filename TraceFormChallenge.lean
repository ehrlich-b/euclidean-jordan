/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import Mathlib.Algebra.Jordan.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Data.Real.Basic

/-!
# The Jordan trace form: a Euclidean structure produced, not postulated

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
**positive definite**: `τ(x, x) ≥ 0` always, with equality only at `x = 0`. Substituting `τ` for
`⟪·, ·⟫` therefore turns any finite-dimensional formally real commutative Jordan algebra into a
Euclidean Jordan algebra in the presented sense, with no inner product having been assumed
anywhere. The classical treatments are J. Faraut and A. Koranyi, *Analysis on Symmetric Cones*
(Oxford, 1994), Chapters II-III, and K. McCrimmon, *A Taste of Jordan Algebras* (Springer, 2004),
Chapter II.

## Everything the statement mentions, from Mathlib

`IsCommJordan` is Mathlib's Jordan-identity typeclass; `NonUnitalNonAssocCommRing` carries the
commutative, non-associative, non-unital product; `LinearMap.trace` is Mathlib's trace of an
endomorphism of a module; `LinearMap.mk₂` is Mathlib's bundler for a bilinear map;
`Module.Finite ℝ J` is Mathlib's finite generation. The only definitions made here are `mulL`,
`mulLₗ`, `jtr` and `traceForm`, together with the scalar-commutation lemma they need, and none of
them mentions a norm, an inner product, an order, an idempotent, a spectrum or a unit.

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
of the assertion that `τ` is a symmetric associative positive definite bilinear form, that is,
that a finite-dimensional formally real commutative Jordan algebra *is* Euclidean without an
inner product having been supplied.

The nontrivial direction is `→`. It rests on a sharpening of the estimate behind
`traceForm_self_nonneg`: for a **nonzero** idempotent `c` one has `tr(L_c) ≥ 1`, because
`P₁(c) c = c` makes the range of the Peirce projection `P₁(c)` nonzero, hence of rank at least
one. So a vanishing `∑ᵢ λᵢ² tr(L_{qᵢ})` kills every `λᵢ` whose idempotent is nonzero, and the
terms with `qᵢ = 0` contribute nothing to `x` anyway. -/
theorem traceForm_self_eq_zero_iff [IsCommJordan J] [Module.Finite ℝ J]
    (hfr : ∀ (k : ℕ) (f : Fin k → J), (∑ i, f i * f i) = 0 → ∀ i, f i = 0) (x : J) :
    traceForm x x = 0 ↔ x = 0 := sorry

end JordanTraceForm
