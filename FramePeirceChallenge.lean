/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option linter.style.longLine false

/-!
# The frame Peirce decomposition

A **Jordan frame** is a complete family of pairwise-orthogonal primitive idempotents
`c₁, …, c_n` summing to the unit. Relative to it, `J` decomposes into the joint eigenspaces

  `V_{ij} = { x | c_k * x = δ-weighted x }`,  `i ≤ j`,

and the two theorems registered here say that decomposition is an **internal direct sum**
(`frameBlock_isInternal`) and that the diagonal blocks are lines, `dim V_{ii} = 1`
(`finrank_frameBlock_diag`) — the Faraut–Korányi table entry. Classical reference:
Faraut–Korányi, *Analysis on Symmetric Cones*, Theorem IV.2.1.

★ **The frame is carried as data, not produced.** Frame conjugacy is deliberately sidestepped,
so nothing here is a claim about the rank of `J`, and no coordinatization is attempted.
★ **Primitivity is a formal hypothesis** of `frameBlock_isInternal`, not something derived.

★ **Full scope notes — every hypothesis, what is deliberately absent, and what the statement
does NOT claim — are in `README.md` under "Frame Peirce entry".** They live there rather than
inline so this module stays small.
-/

noncomputable section

namespace JordanFramePeirce

/-- A **Euclidean Jordan algebra**: a f.d. real inner-product space whose commutative
product satisfies the Jordan identity and is associative against the inner product.
See `README.md`, "Frame Peirce entry". -/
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

/-- **The frame Peirce decomposition: `J = ⨁_{i ≤ j} V_{ij}` is an internal direct sum.**
Primitivity of the frame is a formal hypothesis. See `README.md`, "Frame Peirce entry". -/
theorem frameBlock_isInternal (F : JordanFrame J n) : DirectSum.IsInternal (frameBlock F) := sorry

/-- **The diagonal blocks are lines: `dim V_{ii} = 1`** — the Faraut–Korányi table entry.
See `README.md`, "Frame Peirce entry". -/
theorem finrank_frameBlock_diag [FiniteDimensional ℝ J] (F : JordanFrame J n) (i : Fin n) :
    Module.finrank ℝ ↥(frameBlock F s(i, i)) = 1 := sorry

end JordanFramePeirce
