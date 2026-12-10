import Submission.Basic

/-! # Two-coloring a union of balls in a graph with no short odd walk -/

namespace E74

open SimpleGraph

variable {V : Type*}

/-- A walk-length bound for two-coloring a union of at most `m` radius-`r` balls. -/
def coverBound (m r : ℕ) : ℕ :=
  match m with
  | 0 => 0
  | k + 1 => max (2 * r + 1) (coverBound k (3 * r + 1))

/-- When distinct centers cannot be joined by a short walk, every edge in the
union closes up a short loop with the two chosen access walks from its center. -/
private theorem colorable_of_separated (G : SimpleGraph V) (S : Finset V) (r : ℕ)
    (hsep : ∀ a ∈ S, ∀ b ∈ S, ∀ p : G.Walk a b, p.length ≤ 2 * r + 1 → a = b)
    (he : shortEven G (2 * r + 1)) : (G.induce (near G S r)).Colorable 2 := by
  classical
  have access (v : near G S r) : ∃ c ∈ S, ∃ p : G.Walk c v.val, p.length ≤ r := v.property
  choose c hc p hp using access
  refine ⟨Coloring.mk (fun v ↦ ⟨(p v).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro u v huv hcol
  change G.Adj u.val v.val at huv
  let q : G.Walk (c u) (c v) := ((p u).concat huv).append (p v).reverse
  have hlen : q.length = (p u).length + 1 + (p v).length := by simp [q]
  have hshort : q.length ≤ 2 * r + 1 := by
    have := hp u
    have := hp v
    omega
  have hcenter := hsep (c u) (hc u) (c v) (hc v) q hshort
  have hev := he (c v) (q.copy hcenter rfl) (by simpa only [Walk.length_copy] using hshort)
  have heq : (p u).length % 2 = (p v).length % 2 := congrArg Fin.val hcol
  simp only [Walk.length_copy, hlen, Nat.even_iff] at hev
  omega

/-- If closed walks up to `coverBound m r` are even, the union of at most `m`
radius-`r` balls induces a bipartite subgraph. -/
theorem coverBound_spec (G : SimpleGraph V) (S : Finset V) (m r : ℕ)
    (hs : S.card ≤ m) (he : shortEven G (coverBound m r)) :
    (G.induce (near G S r)).Colorable 2 := by
  classical
  induction m generalizing S r with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (by omega)
    have hnear : near G S r = ∅ := by simp [hS, near]
    rw [hnear]
    exact Colorable.of_isEmpty 2
  | succ m ih =>
    change shortEven G (max (2 * r + 1) (coverBound m (3 * r + 1))) at he
    by_cases hsep : ∀ a ∈ S, ∀ b ∈ S, ∀ p : G.Walk a b, p.length ≤ 2 * r + 1 → a = b
    · exact colorable_of_separated G S r hsep (fun x p hp ↦ he x p (hp.trans (le_max_left ..)))
    · push Not at hsep
      obtain ⟨a, ha, b, hb, p, hp, hab⟩ := hsep
      -- Absorb the ball at `b` into the enlarged ball at `a`.
      have hsub : near G S r ⊆ near G (S.erase b) (3 * r + 1) := by
        rintro v ⟨s, hsS, q, hq⟩
        by_cases h : s = b
        · subst s
          exact ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, p.append q, by
            rw [Walk.length_append]; omega⟩
        · exact ⟨s, Finset.mem_erase.mpr ⟨h, hsS⟩, q, by omega⟩
      have hcard : (S.erase b).card ≤ m := by rw [Finset.card_erase_of_mem hb]; omega
      have hc := ih (S.erase b) (3 * r + 1) hcard
        (fun x w hw ↦ he x w (hw.trans (le_max_right ..)))
      exact hc.of_hom (G.induceHomOfLE hsub).toHom

end E74
