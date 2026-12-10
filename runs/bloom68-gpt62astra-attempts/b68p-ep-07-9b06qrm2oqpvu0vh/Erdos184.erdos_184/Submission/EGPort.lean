import Submission.EGPortSelect
import Submission.EGPortCycle

/-! # A long mixed cycle via choices of hubs

`EG.port_cycle` is the combinatorial port selection lemma. The type `I`
indexes the base paths; the two end lists need not be disjoint and a hub can
occur on arbitrarily many paths. `swap p` is the Bool index of the start of
path `p`. In the result, `hubs[i]` joins the finish of `paths[i]` to the
start of the following path, including the wraparound join. The paths and
hubs are separately nodup, so callers with disjoint real paths outside the
hub set may traverse each selected path in its indicated direction.
-/

namespace EG

variable {I V : Type*}

/-- The lists and joining conditions for one cyclic selection of oriented
paths. `finish` and `nextStart` are `List.Forall₂` witnesses, with the path
list rotated by one for `nextStart`. -/
abbrev PortCycle (P : Finset I) (B : Finset V) (U : I → Bool → Finset V) (swap : I → Bool) :=
  Port.Circuit P B (fun p h ↦ h ∈ U p (!(swap p))) (fun h p ↦ h ∈ U p (swap p))

/-- Index form of the two join conditions. In particular the *same* hub
appears on the finish list and on the next start list. -/
theorem PortCycle.join_at {P : Finset I} {B : Finset V} {U : I → Bool → Finset V} {swap : I → Bool}
    (c : PortCycle P B U swap) (i : ℕ) (hi : i < c.paths.length) :
    let h := c.hubs[i]'(c.length_eq ▸ hi)
    let p := c.paths[i]
    let q := c.paths[(i+1)%c.paths.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi))
    h ∈ U p (!(swap p)) ∧ h ∈ U q (swap q) := by
  have hh : i < c.hubs.length := c.length_eq ▸ hi
  have hr : i < (c.paths.rotate 1).length := by simpa using hi
  exact ⟨c.finish.get hi hh, by simpa only [List.get_eq_getElem, List.getElem_rotate] using c.nextStart.get hh hr⟩

/-- **Long mixed port cycle.** The nonempty hub shore is at most `K` times
as large as the path shore. Every path has at least `d` available hubs at
each end. When `d ≥ 4096 K²`, one can orient paths independently and form
one cyclic selection using at least `d/(16*K)` paths (natural division).
The second bound gives the rounding-free guarantee `length ≥ d/(32*K)`.
No ownership assignment or bound on hub degree is assumed. -/
theorem port_cycle [DecidableEq I] [DecidableEq V]
    (P : Finset I) (B : Finset V) (U : I → Bool → Finset V) (d K : ℕ)
    (hB : B.Nonempty) (hK : 1 ≤ K) (hd : 4096*K^2 ≤ d) (hratio : B.card ≤ K*P.card)
    (hU : ∀ p ∈ P, ∀ e, U p e ⊆ B ∧ d ≤ (U p e).card) :
    ∃ (swap : I → Bool) (c : PortCycle P B U swap),
      d/(16*K) ≤ c.paths.length ∧ d ≤ 32*K*c.paths.length := by
  classical
  obtain ⟨Q, hQP, C, hCB, swap, hQ, exits, starts⟩ := Port.select P B U d K hB hK hd hratio hU
  obtain ⟨ht, _, _, hd'⟩ := Port.parameters d K hK hd
  let out := fun p ↦ U p (!(swap p)) ∩ C
  let back := fun h ↦ Q.filter (fun p ↦ h ∈ U p (swap p))
  obtain ⟨c, hc⟩ := Port.digraph_cycle Q C out back (d/(16*K)) ht hQ
    (fun p hp ↦ ⟨Finset.inter_subset_right, exits p hp⟩)
    (fun h hh ↦ ⟨Finset.filter_subset .., starts h hh⟩)
  let c' : PortCycle P B U swap := c.mono hQP hCB
    (fun h ↦ (Finset.mem_inter.mp h).1) (fun h ↦ (Finset.mem_filter.mp h).2)
  exact ⟨swap, c', hc, hd'.trans (Nat.mul_le_mul_left _ hc)⟩

/-- Convenience form with two separate end-list functions: without a swap,
`U₀` is the start list and `U₁` is the finish list. -/
theorem port_cycle_two_ends [DecidableEq I] [DecidableEq V]
    (P : Finset I) (B : Finset V) (U₀ U₁ : I → Finset V) (d K : ℕ)
    (hB : B.Nonempty) (hK : 1 ≤ K) (hd : 4096*K^2 ≤ d) (hratio : B.card ≤ K*P.card)
    (h₀ : ∀ p ∈ P, U₀ p ⊆ B ∧ d ≤ (U₀ p).card) (h₁ : ∀ p ∈ P, U₁ p ⊆ B ∧ d ≤ (U₁ p).card) :
    ∃ (swap : I → Bool) (c : PortCycle P B (fun p e ↦ if e then U₁ p else U₀ p) swap),
      d/(16*K) ≤ c.paths.length ∧ d ≤ 32*K*c.paths.length := by
  apply port_cycle P B _ d K hB hK hd hratio
  intro p hp e; cases e <;> first | exact h₀ p hp | exact h₁ p hp

end EG
