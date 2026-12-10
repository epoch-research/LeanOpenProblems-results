import FormalConjecturesUtil

/-! # Cardinality bounds for spaced fibers -/

namespace Torus138

/-- A fiber whose successive indices are at least `h` apart meets each block of
`h` consecutive indices starting at a multiple of `h` at most once. -/
theorem spaced_fiber_bound {k h : ℕ} {M : Type*} [DecidableEq M] (m : Fin k → M)
    (hh : 0 < h) (hs : ∀ s t : Fin k, s < t → m s = m t → h ≤ t.val - s.val) (v : M) :
    ((Finset.univ : Finset (Fin k)).filter (fun t => m t = v)).card ≤ k / h + 1 := by
  have block_lt {s t : Fin k} (hst : s < t) (hm : m s = m t) : s.val / h < t.val / h := by
    have hgap := hs s t hst hm
    have hadd : s.val + h ≤ t.val := by omega
    calc
      s.val / h < s.val / h + 1 := Nat.lt_succ_self _
      _ = (s.val + h) / h := (Nat.add_div_right _ hh).symm
      _ ≤ t.val / h := Nat.div_le_div_right hadd
  rw [← Finset.card_range (k / h + 1)]
  apply Finset.card_le_card_of_injOn (fun t : Fin k => t.val / h)
  · intro t _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right t.isLt.le))
  · intro s hsf t htf heq
    have hm : m s = m t := (Finset.mem_filter.mp hsf).2.trans (Finset.mem_filter.mp htf).2.symm
    rcases lt_trichotomy s t with hst | rfl | hts
    · exact ((block_lt hst hm).ne heq).elim
    · rfl
    · exact ((block_lt hts hm.symm).ne heq.symm).elim

/-- A positive lower threshold `H` for the spacing suffices for the coarser bound. -/
theorem spaced_fiber_bound_of_le {k h H : ℕ} {M : Type*} [DecidableEq M] (m : Fin k → M)
    (hH : 0 < H) (hHh : H ≤ h) (hs : ∀ s t : Fin k, s < t → m s = m t → h ≤ t.val - s.val)
    (v : M) : ((Finset.univ : Finset (Fin k)).filter (fun t => m t = v)).card ≤ k / H + 1 :=
  spaced_fiber_bound m hH (fun s t hst hm => hHh.trans (hs s t hst hm)) v

/-- An injective map has at most one index in each fiber. -/
theorem injective_fiber_bound {k : ℕ} {M : Type*} [DecidableEq M] (m : Fin k → M)
    (hm : Function.Injective m) (v : M) :
    ((Finset.univ : Finset (Fin k)).filter (fun t => m t = v)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro s hs t ht
  exact hm ((Finset.mem_filter.mp hs).2.trans (Finset.mem_filter.mp ht).2.symm)

end Torus138
