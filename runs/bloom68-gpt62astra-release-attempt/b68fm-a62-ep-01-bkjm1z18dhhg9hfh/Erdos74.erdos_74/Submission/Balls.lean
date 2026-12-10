import Submission.ScaleDefs

/-!
# Coloring a finite union of balls

If a walk of length at most `2 * r + 1` joins two centers, we can merge their
balls by increasing the radius to `3 * r + 1`. If no such distinct centers
exist, an edge in the union, together with walks from its endpoints to their
centers, gives a short closed walk.
-/

open SimpleGraph

namespace Erdos74.Aux

/-- A closed-walk length bound sufficient for coloring `m` balls of radius `r`. -/
def ballBound (m r : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | m + 1 => max (2 * r + 1) (ballBound m (3 * r + 1))

variable {V : Type*}

/-- Color each vertex in the union by the parity of a chosen walk to its center.
An edge with equal colors would give a short odd walk between centers. -/
private theorem goodOn_of_even_between_centers {G : SimpleGraph V} {S : Finset V} {r : ℕ}
    (he : ∀ a ∈ S, ∀ b ∈ S, ∀ w : G.Walk a b, w.length ≤ 2 * r + 1 → Even w.length) :
    ∃ c : V → Fin 2, GoodOn G (Near G S r) c := by
  classical
  choose center hmem path hlen using fun v : {v // Near G S r v} => v.property
  let c (v : V) : Fin 2 := if hv : Near G S r v then
    ⟨(path ⟨v, hv⟩).length % 2, Nat.mod_lt _ (by decide)⟩ else 0
  refine ⟨c, ?_⟩
  intro x y hx hy hxy hsame
  let X : {v // Near G S r v} := ⟨x, hx⟩
  let Y : {v // Near G S r v} := ⟨y, hy⟩
  let w : G.Walk (center X) (center Y) := (path X).reverse.append (.cons hxy (path Y))
  have hw : w.length = (path X).length + ((path Y).length + 1) := by simp [w]
  have hshort : w.length ≤ 2 * r + 1 := by
    have := hlen X
    have := hlen Y
    omega
  obtain ⟨k, hk⟩ := he _ (hmem X) _ (hmem Y) w hshort
  have hpar : (path X).length % 2 = (path Y).length % 2 := by
    simpa only [c, dif_pos hx, dif_pos hy, X, Y] using congrArg Fin.val hsame
  omega

/-- A union of at most `m` balls of radius `r` is properly two-colorable if all
closed walks up to length `ballBound m r` are even. -/
theorem goodOn_near {V : Type*} (G : SimpleGraph V) (S : Finset V) (m r : ℕ)
    (hm : S.card ≤ m) (h : ShortEven G (ballBound m r)) :
    ∃ c : V → Fin 2, GoodOn G (Near G S r) c := by
  classical
  induction m generalizing S r with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst S
    exact ⟨fun _ => 0, by simp [GoodOn, Near]⟩
  | succ m ih =>
    rw [ballBound] at h
    by_cases close : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ w : G.Walk a b, w.length ≤ 2 * r + 1
    · obtain ⟨a, ha, b, hb, hab, w, hw⟩ := close
      have hlt := Finset.card_erase_lt_of_mem ha
      obtain ⟨c, hc⟩ := ih (S.erase a) (3 * r + 1) (by omega)
        (fun x p hp => h x p (hp.trans (le_max_right _ _)))
      -- Every walk to the erased center can be extended to `b`.
      have incl {x : V} (hx : Near G S r x) : Near G (S.erase a) (3 * r + 1) x := by
        obtain ⟨z, hz, p, hp⟩ := hx
        by_cases hza : z = a
        · subst z
          exact ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩, p.append w, by
            rw [Walk.length_append]; omega⟩
        · exact ⟨z, Finset.mem_erase.mpr ⟨hza, hz⟩, p, by omega⟩
      exact ⟨c, fun {_ _} hx hy => hc (incl hx) (incl hy)⟩
    · apply goodOn_of_even_between_centers
      intro a ha b hb w hw
      have hab : a = b := by
        by_contra hne
        exact close ⟨a, ha, b, hb, hne, w, hw⟩
      subst b
      exact h a w (hw.trans (le_max_left _ _))

end Erdos74.Aux
