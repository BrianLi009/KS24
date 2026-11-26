import SkyLadder.Final

/-!
# Extending the obstruction library

Every per-structure check reads library entries only at indices its `obs` items cite, and `guard`
requires those indices to be in range. So appending entries to the library keeps every accepted check
accepted. This lets orders certified against a library `lib` be combined with an order certified
against `lib ++ ext` (e.g. order 24 needing new obstructions) without re-running the earlier orders.
-/

namespace SkyLadder

theorem guard_clause_append (S : Struc) (lib ext : Array Obs) (it : Item)
    (h : guard S lib it = true) :
    guard S (lib ++ ext) it = true ∧ clause S (lib ++ ext) it = clause S lib it := by
  cases it with
  | obs i f =>
    simp only [guard] at h
    split at h
    · rename_i hi
      have hi' : i < (lib ++ ext).size := by simp; omega
      have hget : (lib ++ ext)[i] = lib[i] := Array.getElem_append_left hi
      have hget! : (lib ++ ext)[i]! = lib[i]! := by
        rw [getElem!_pos (lib ++ ext) i hi', getElem!_pos lib i hi, hget]
      refine ⟨?_, ?_⟩
      · simp only [guard, dif_pos hi', hget]; exact h
      · simp only [clause, if_pos hi', if_pos hi, hget!]
    · exact absurd h (by simp)
  | _ => exact ⟨by simpa [guard] using h, by simp [clause]⟩

theorem all_guard_append (S : Struc) (lib ext : Array Obs) (items : List Item)
    (h : items.all (guard S lib) = true) :
    items.all (guard S (lib ++ ext)) = true ∧ structCNF S (lib ++ ext) items = structCNF S lib items := by
  simp only [List.all_eq_true] at h ⊢
  refine ⟨fun it hit => (guard_clause_append S lib ext it (h it hit)).1, ?_⟩
  simp only [structCNF]
  exact List.map_congr_left fun it hit => (guard_clause_append S lib ext it (h it hit)).2

theorem checkSym_append (S : Struc) (lib ext : Array Obs) (items syms proof)
    (h : checkSym S lib items syms proof = true) : checkSym S (lib ++ ext) items syms proof = true := by
  simp only [checkSym, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨hg, hs⟩, hr⟩ := h
  obtain ⟨hg', hc⟩ := all_guard_append S lib ext items hg
  simp only [fullCNF, hc] at hr ⊢
  exact ⟨⟨hg', hs⟩, hr⟩

theorem checkSymSplit_append (S : Struc) (lib ext : Array Obs) (items syms cubes cov proofs)
    (h : checkSymSplit S lib items syms cubes cov proofs = true) :
    checkSymSplit S (lib ++ ext) items syms cubes cov proofs = true := by
  simp only [checkSymSplit, Bool.and_eq_true] at h ⊢
  obtain ⟨⟨⟨hg, hs⟩, hcov⟩, hr⟩ := h
  obtain ⟨hg', hc⟩ := all_guard_append S lib ext items hg
  simp only [fullCNF, hc] at hr ⊢
  exact ⟨⟨⟨hg', hs⟩, hcov⟩, hr⟩

theorem allCheckedSym_append (lib ext : Array Obs) (L : List Struc) (h : AllCheckedSym lib L) :
    AllCheckedSym (lib ++ ext) L := by
  intro S hS
  obtain ⟨items, syms, h1 | h2⟩ := h S hS
  · obtain ⟨proof, hp⟩ := h1
    exact ⟨items, syms, Or.inl ⟨proof, checkSym_append S lib ext items syms proof hp⟩⟩
  · obtain ⟨cubes, cov, proofs, hp⟩ := h2
    exact ⟨items, syms, Or.inr ⟨cubes, cov, proofs, checkSymSplit_append S lib ext items syms cubes cov proofs hp⟩⟩

theorem orderCertified_append {lib : Array Obs} (ext : Array Obs) {n : ℕ}
    (h : OrderCertified lib n) : OrderCertified (lib ++ ext) n := by
  obtain ⟨levels, wits, he, hc⟩ := h
  exact ⟨levels, wits, he, allCheckedSym_append lib ext _ hc⟩

/-- Orders `1 … M` certified against `lib`, orders `M+1 … N` against `lib ++ ext`, and every graph of
`lib ++ ext` with an accepted obstruction certificate: no KS set with at most `N` vectors. -/
theorem noKS_of_certified_extended (M N : ℕ) (lib ext : Array Obs)
    (hlib : ∀ H ∈ (lib ++ ext).toList, ∃ c, obsCheck H c = true)
    (hlow : ∀ n, 1 ≤ n → n ≤ M → OrderCertified lib n)
    (hhigh : ∀ n, M < n → n ≤ N → OrderCertified (lib ++ ext) n) : NoKSUpTo N :=
  noKS_of_all_certified N (lib ++ ext) hlib fun n h1 h2 => by
    by_cases hn : n ≤ M
    · exact orderCertified_append ext (hlow n h1 hn)
    · exact hhigh n (by omega) h2

end SkyLadder
