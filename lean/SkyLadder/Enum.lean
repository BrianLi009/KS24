/-
Certified enumeration of basis structures.

A *family* is a finite set of 3-sets of vertices. The triangles of a squarefree graph form a `Valid`
family (linear, squarefree collinearity graph, every collinear triangle a base). Valid families are
closed under deleting a base, so they can be enumerated level by level (by number of bases): if every
valid one-base extension of every listed family at level `k` is isomorphic to a listed family at level
`k+1`, then every valid family is isomorphic to a listed one.

`enumCheck` verifies such a level certificate: for each listed family `M` and each candidate new base
`t`, it decides (soundly) whether `M ∪ {t}` might be valid, and if so demands a witness permutation
mapping `M ∪ {t}` onto a listed family. nauty proposes the witnesses; nothing about it is trusted.
-/
import SkyLadder.Combine
import SkyLadder.EnumDefs

namespace SkyLadder
open Finset

abbrev Fam := Finset (Finset ℕ)

/-- `a ≠ b` lie in a common base of `B`. -/
def Col (B : Fam) (a b : ℕ) : Prop := a ≠ b ∧ ∃ t ∈ B, a ∈ t ∧ b ∈ t

structure Valid (n : ℕ) (B : Fam) : Prop where
  card3 : ∀ t ∈ B, t.card = 3
  lt : ∀ t ∈ B, ∀ x ∈ t, x < n
  linear : ∀ t ∈ B, ∀ t' ∈ B, t ≠ t' → (t ∩ t').card ≤ 1
  sqf : ∀ a b c d, a ≠ c → b ≠ d → Col B a b → Col B b c → Col B c d → Col B d a → False
  closed : ∀ a b c, Col B a b → Col B b c → Col B a c → ({a, b, c} : Finset ℕ) ∈ B

/-! ### Computational side: families as lists of triples -/

def tset (t : ℕ × ℕ × ℕ) : Finset ℕ := {t.1, t.2.1, t.2.2}

/-- The family described by a list of triples. -/
def fam (l : List (ℕ × ℕ × ℕ)) : Fam := (l.map tset).toFinset

end SkyLadder

