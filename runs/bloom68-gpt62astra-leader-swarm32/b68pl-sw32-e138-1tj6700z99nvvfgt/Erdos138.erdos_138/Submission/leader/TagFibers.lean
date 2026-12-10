import FormalConjecturesUtil

/-! # Two-point fiber bound for progression keys -/

namespace E138

/-- Ordered triples witness all failures of the two-point multiplicity bound. -/
theorem fibers_le_two_of_no_triple {k : ℕ} {α : Type*} (f : Fin k → α) [DecidableEq α]
    (h : ∀ t u v : Fin k, t < u → u < v → f t = f u → f t = f v → False) :
    ∀ x, (Finset.univ.filter (fun t : Fin k => f t = x)).card ≤ 2 := by
  intro x
  let s := Finset.univ.filter (fun t : Fin k => f t = x)
  change s.card ≤ 2
  by_contra! hs
  let emb := s.orderEmbOfFin rfl
  let i : Fin s.card := ⟨0, by omega⟩
  let j : Fin s.card := ⟨1, by omega⟩
  let l : Fin s.card := ⟨2, by omega⟩
  have hv (w : Fin s.card) : f (emb w) = x := (Finset.mem_filter.mp (s.orderEmbOfFin_mem rfl w)).2
  exact h (emb i) (emb j) (emb l) (emb.strictMono (by exact Fin.mk_lt_mk.mpr (by decide)))
    (emb.strictMono (by exact Fin.mk_lt_mk.mpr (by decide))) ((hv i).trans (hv j).symm)
    ((hv i).trans (hv l).symm)

end E138
