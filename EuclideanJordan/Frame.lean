/-
Copyright (c) 2026 Bryan Ehrlich. All rights reserved.
Released under Apache 2.0 license.
Authors: Bryan Ehrlich
-/
import EuclideanJordan.Orthogonal
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option linter.style.longLine false

/-!
# Orthogonal idempotent families, and the three Faraut–Korányi fields

**ARC-9 block 9.7, 2026-08-12.**

`MasterTheorem/Coalescence.lean` proves `lem:coalescence` (manifest row 16) over
`CoalescenceSetup` from four hypotheses. One, `Θ_fix`, is van de Wetering's Prop 5.5 and
stays cited. The other three are Faraut–Korányi facts about a Jordan frame:

| field | content | derived here as |
| --- | --- | --- |
| `simDiag_opCommute` | scalar-on-`range q` and `J₂(q)` operator-commute | `opCommute_scalarOn_frame` |
| `block_mem_J2` | `V_{ij} ⊆ J₂(pᵢ + pⱼ)` | `mem_J2_of_half_half` |
| `aOf_scalarOn` | `rᵢ = rⱼ ⟹ a(r)` is scalar on `range(pᵢ + pⱼ)` | `diagFamily_scalarOn` |

**All three are theorems rather than hypotheses**, and together with `EuclideanJordan/PeirceMul.lean`
that settles the mathematical half of the ARC-9 block 9.2 pricing: what stands between rows
16/17 and FORMALIZED is not Jordan theory, it is that `ComparisonSetup` does not currently
*say* its frame is a frame.

★ **But not all three are theorems of the same depth, and the first draft of this paragraph
claimed they were** ("all three are theorems of the Jordan identity"). Only
`opCommute_scalarOn_frame` uses the Jordan identity — through `EuclideanJordan/PeirceMul.lean`. The
other two do not use it at all: `mem_J2_of_half_half` is `1/2 + 1/2 = 1`, and
`diagFamily_scalarOn` is a `Finset` split. Their `omit` lines say so, and a reader should
take the FK content of this file to be **one** theorem plus two pieces of bookkeeping that
become available once the frame equations exist. The bookkeeping still has to be done; it
is just not where the difficulty is.

## The gap that remains, stated exactly

`ComparisonSetup` carries `p : Fin n → J` and `aOf : (Fin n → ℝ) → J` as bare data. It has
no field asserting

* `p i * p i = p i`,
* `p i * p j = 0` for `i ≠ j`,
* `∑ i, p i = e`, or
* `aOf r = ∑ i, Real.exp (r i) • p i`.

Each theorem below takes exactly those as hypotheses, in that shape.

★★ **But "add the four equations and apply these lemmas" UNDERSTATES the refactor, and the
correction is worth stating precisely** (found 2026-08-13, ARC-9 block 9.15, by checking
whether the EJA layer can actually plug in — it cannot, yet). There is an **impedance
mismatch**: `ComparisonSetup` carries its product as a *bundled bilinear map*
`jordan : J →ₗ[ℝ] J →ₗ[ℝ] J`, with `OpCommute` defined through `mulOp jordan`, whereas this
layer uses the *typeclass* `Mul J` from `NonUnitalNonAssocCommRing` together with Mathlib's
`IsCommJordan`. **Nothing in the tree bridges the two** — `grep -rn "IsCommJordan"
RadicalRelativity` outside `EJA/` returns exactly one hit, the vendored `HermitianMat`
instance. So the refactor is three things, not one: the four frame equations, the bridge, and
the `AxiomAudit.lean` Layer-6 constructor freeze (which must move deliberately and in the same
commit — it exists precisely to make silent field drift fail).

★★★ **THE BRIDGE IS NOW BUILT** — `EuclideanJordan/Bridge.lean` (block 9.21) derives
`MasterTheorem.OpCommute` from the Jordan identity, by constructing the ring on the ambient
additive group so only one `AddCommGroup` is in play. So of the three things listed above, the
bridge is done; the frame equations and the Layer-6 freeze remain. The diagnosis that made it
possible is kept below because it is what turned a vague obstruction into a fixable one.

★★ **The bridge was harder than "impedance mismatch" suggested** (pinned 2026-08-13, block
9.20): `ComparisonSetup` needs `[NormedAddCommGroup J] [InnerProductSpace ℝ J]` and this layer
needs `[NonUnitalNonAssocCommRing J] [Module ℝ J]`; **both supply an `AddCommGroup J` and they
are different instances**, so with both in scope `Module ℝ J` fails to synthesise at
`peirceOne`'s use site. It is an `AddCommGroup` diamond. Concrete carriers are unaffected —
`EuclideanJordan/Witness.lean` uses both worlds on `HermitianMat`, where the two are the same instance.

★ **The low-risk shape, for whoever does it:** an *extension* structure
`… extends ComparisonSetup` carrying the ring/Jordan instances plus `jordan x y = x * y`,
rather than editing `ComparisonSetup` itself. That leaves the audited constructor and every
existing instance untouched, and the FK facts can be derived on the extension. Restating this
layer over a bilinear map is the other option and is worse: it would forfeit `IsCommJordan`
and everything Mathlib proves from it. **Not attempted here** — it is design work, and the
arc's own record says design work done solo at the end of a long session is where the defects
come from.

★ **Completeness (`∑ p i = e`) is not assumed anywhere in this file.** None of the three
fields needs it; it is what the *spectral* theorem (E1) produces and what the rank argument
consumes. Keeping it out makes visible which results are (E1)-free.
-/

namespace EuclideanJordan

open Finset

section Family

variable {J : Type*} [NonUnitalNonAssocCommRing J] [IsCommJordan J] [Module ℝ J]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A family of pairwise-orthogonal idempotents. Completeness is deliberately *not* part of
this definition — see the module docstring. -/
structure IsOrthIdemFamily (p : ι → J) : Prop where
  /-- Each member is idempotent. -/
  idem : ∀ i, p i * p i = p i
  /-- Distinct members are orthogonal. -/
  orth : ∀ i j, i ≠ j → p i * p j = 0

namespace IsOrthIdemFamily

variable {p : ι → J}

omit [IsCommJordan J] [Module ℝ J] [Fintype ι] [DecidableEq ι] in
/-- **A sum over any subset of an orthogonal idempotent family is an idempotent.** In
particular `p i + p j` is, which is the rank-two block the interface's `q` ranges over. -/
theorem sum_idem (hp : IsOrthIdemFamily p) (s : Finset ι) :
    (∑ i ∈ s, p i) * (∑ i ∈ s, p i) = ∑ i ∈ s, p i := by
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single i (fun j hj hne => hp.orth i j (Ne.symm hne)) (fun h => absurd hi h)]
  exact hp.idem i

omit [IsCommJordan J] [Module ℝ J] [Fintype ι] [DecidableEq ι] in
/-- A member outside a subset is orthogonal to that subset's sum. -/
theorem sum_mul_of_notMem (hp : IsOrthIdemFamily p) {s : Finset ι} {k : ι} (hk : k ∉ s) :
    (∑ i ∈ s, p i) * p k = 0 := by
  rw [Finset.sum_mul]
  refine Finset.sum_eq_zero fun i hi => hp.orth i k ?_
  rintro rfl
  exact hk hi

end IsOrthIdemFamily

end Family

section Fields

variable {J : Type*} [NonUnitalNonAssocCommRing J] [IsCommJordan J] [Module ℝ J]
  [IsScalarTower ℝ J J]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ι → J}

omit [IsCommJordan J] [IsScalarTower ℝ J J] [Fintype ι] [DecidableEq ι] in
/-- **`CoalescenceSetup.block_mem_J2`, derived.** An element halved by `p i` and by `p j` —
that is, an element of the coherence block `V_{ij}` — lies in `J₂(p i + p j)`.

The proof is that `1/2 + 1/2 = 1`; the content is entirely in the *definition* of `V_{ij}`
as a joint half-eigenspace, which is what the Peirce theory of `EuclideanJordan/Peirce.lean` licenses. -/
theorem mem_J2_of_half_half {i j : ι} {x : J} (hi : p i * x = (2 : ℝ)⁻¹ • x)
    (hj : p j * x = (2 : ℝ)⁻¹ • x) : (p i + p j) * x = x := by
  rw [add_mul, hi, hj]
  module

omit [IsCommJordan J] [Module ℝ J] [IsScalarTower ℝ J J] [Fintype ι] [DecidableEq ι] in
/-- The complement of a rank-two block annihilates it: `(p i + p j) ∘ p k = 0` for
`k ∉ {i, j}`. -/
theorem pair_mul_of_ne (hp : IsOrthIdemFamily p) {i j k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    (p i + p j) * p k = 0 := by
  rw [add_mul, hp.orth i k (Ne.symm hki), hp.orth j k (Ne.symm hkj), add_zero]

omit [IsCommJordan J] in
/-- The off-block part of a diagonal family is annihilated by the block. -/
theorem pair_mul_offblock (hp : IsOrthIdemFamily p) (f : ι → ℝ) (i j : ι) :
    (p i + p j) * (∑ k ∈ univ \ {i, j}, f k • p k) = 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun k hk => ?_
  have hk' := Finset.mem_sdiff.mp hk
  have hki : k ≠ i := fun h => hk'.2 (by simp [h])
  have hkj : k ≠ j := fun h => hk'.2 (by simp [h])
  rw [mul_smul_comm', pair_mul_of_ne hp hki hkj, smul_zero]

omit [IsCommJordan J] [IsScalarTower ℝ J J] in
/-- **`CoalescenceSetup.aOf_scalarOn`, derived.** When two coordinates of `r` agree, the
diagonal family `a(r) = ∑ f k • p k` is *scalar on the range of* `p i + p j`: it splits as
`f i • (p i + p j)` plus a part the block annihilates.

This is the decomposition `aOf_scalarOn` asserts, exhibited rather than assumed. -/
theorem diagFamily_scalarOn (f : ι → ℝ) {i j : ι} (hij : i ≠ j) (h : f i = f j) :
    ∑ k, f k • p k = f i • (p i + p j) + ∑ k ∈ univ \ {i, j}, f k • p k := by
  have hsd := Finset.sum_sdiff (f := fun k => f k • p k) (Finset.subset_univ ({i, j} : Finset ι))
  rw [← hsd, Finset.sum_pair hij, ← h, ← smul_add]
  abel

omit [IsCommJordan J] [IsScalarTower ℝ J J] in
/-- The `i = j` case of `diagFamily_scalarOn`, which the interface's `aOf_scalarOn` also needs
because that field carries no `i ≠ j` hypothesis. -/
theorem diagFamily_scalarOn_self (f : ι → ℝ) (i : ι) :
    ∑ k, f k • p k = (f i / 2) • (p i + p i) + ∑ k ∈ univ \ {i}, f k • p k := by
  have hsd := Finset.sum_sdiff (f := fun k => f k • p k) (Finset.subset_univ ({i} : Finset ι))
  rw [← hsd, Finset.sum_singleton]
  have : (f i / 2) • (p i + p i) = f i • p i := by module
  rw [this]
  abel

/-- **`CoalescenceSetup.simDiag_opCommute`, derived at the interface's own shape.** For a
rank-two block `q = p i + p j` of an orthogonal idempotent family, a diagonal family with
`f i = f j` operator-commutes with every element of `J₂(q)`. -/
theorem opCommute_scalarOn_frame (hp : IsOrthIdemFamily p) (f : ι → ℝ) {i j : ι} (hij : i ≠ j)
    (h : f i = f j) {b : J} (hb : (p i + p j) * b = b) (w : J) :
    (∑ k, f k • p k) * (b * w) = b * ((∑ k, f k • p k) * w) :=
  opCommute_scalarOn (add_idem_of_orthogonal (hp.idem i) (hp.idem j) (hp.orth i j hij))
    (diagFamily_scalarOn f hij h) (pair_mul_offblock hp f i j) hb w

end Fields

end EuclideanJordan
