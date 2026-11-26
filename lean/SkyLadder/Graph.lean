/-
Combinatorial layer: graphs on the vertices `0, …, n-1` given by a Boolean adjacency function.
Everything the SAT certificates talk about is stated here; the geometry (ℝ³) is in `Spec.lean`
and `Reduction.lean`.
-/
namespace SkyLadder

/-- A finite simple graph on `{0, …, n-1}`. -/
structure Gr (n : Nat) where
  adj : Nat → Nat → Bool
  symm : ∀ a b, adj a b = adj b a
  irrefl : ∀ a, adj a a = false
  bound : ∀ a b, adj a b = true → a < n ∧ b < n

variable {n : Nat}

/-- `a, b, c` span a triangle. -/
def IsTri (G : Gr n) (a b c : Nat) : Prop := G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = true

/-- A 010-colouring: no edge with both ends coloured 1, and every triangle (= basis) has a 1. -/
def Colouring (G : Gr n) (f : Nat → Bool) : Prop :=
  (∀ a b, G.adj a b = true → ¬ (f a = true ∧ f b = true)) ∧
  (∀ a b c, IsTri G a b c → f a = true ∨ f b = true ∨ f c = true)

def Colourable (G : Gr n) : Prop := ∃ f, Colouring G f

/-- No two distinct vertices share two distinct common neighbours (no 4-cycle `a-b-c-d-a`). -/
def Squarefree (G : Gr n) : Prop :=
  ∀ a b c d, a ≠ c → b ≠ d → G.adj a b = true → G.adj b c = true → G.adj c d = true → G.adj d a = true → False

/-- Number of neighbours of `v`. -/
def nbrCount (G : Gr n) (v : Nat) : Nat := ((List.range n).filter (G.adj v)).length

def MinDeg3 (G : Gr n) : Prop := ∀ v, v < n → 3 ≤ nbrCount G v

/-- The combinatorial shadow of a minimum KS set (see `Reduction.lean`). -/
def Reduced (G : Gr n) : Prop := Squarefree G ∧ MinDeg3 G ∧ ¬ Colourable G

/-- An obstruction: a graph on `{0, …, m-1}` given by its edge list. -/
structure Obs where
  m : Nat
  edges : List (Nat × Nat)
  deriving Inhabited

/-- `G` contains a copy of `H` (injective map sending edges to edges; non-edges unconstrained). -/
def Contains (G : Gr n) (H : Obs) : Prop :=
  ∃ f : Nat → Nat, (∀ i j, i < H.m → j < H.m → f i = f j → i = j) ∧ (∀ i, i < H.m → f i < n) ∧
    ∀ e ∈ H.edges, G.adj (f e.1) (f e.2) = true

/-- `G` contains no graph of the library. -/
def ObsFree (G : Gr n) (lib : Array Obs) : Prop := ∀ H ∈ lib.toList, ¬ Contains G H

end SkyLadder
