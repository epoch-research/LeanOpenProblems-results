import FormalConjecturesUtil

/-!
# Truncated distance to a finite set of roots

The distance to `U`, truncated at `r + 1`, is defined on every vertex, including
vertices in components disjoint from `U`. It changes by at most one across an
edge. The induced radius-`r` neighborhood has a radius cover by at most `U.card`
roots, without any connectedness or nonemptiness assumption.
-/

namespace E74

open SimpleGraph

universe u
variable {V : Type u}

/-- Distance to the roots `U`, with the fallback value `r + 1` for vertices
that have no walk of length at most `r` to a root. -/
noncomputable def nearDistance (G : SimpleGraph V) (U : Finset V) (r : ℕ) (v : V) : ℕ :=
  sInf {n : ℕ | r + 1 ≤ n ∨ ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ n}

/-- The fallback value always bounds the truncated distance. -/
theorem nearDistance_le (G : SimpleGraph V) (U : Finset V) (r : ℕ) (v : V) :
    nearDistance G U r v ≤ r + 1 :=
  Nat.sInf_le (Or.inl le_rfl)

/-- The defining minimum is attained, since the fallback value is admissible. -/
private lemma nearDistance_spec (G : SimpleGraph V) (U : Finset V) (r : ℕ) (v : V) :
    r + 1 ≤ nearDistance G U r v ∨
      ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ nearDistance G U r v :=
  Nat.sInf_mem
    (s := {n : ℕ | r + 1 ≤ n ∨ ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ n})
    ⟨r + 1, Or.inl le_rfl⟩

private lemma nearDistance_le_of_walk (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    {v u : V} (hu : u ∈ U) (p : G.Walk v u) :
    nearDistance G U r v ≤ p.length :=
  Nat.sInf_le (Or.inr ⟨u, hu, p, le_rfl⟩)

/-- Every root has truncated distance zero. -/
theorem nearDistance_zero_of_mem (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    {v : V} (hv : v ∈ U) : nearDistance G U r v = 0 :=
  Nat.eq_zero_of_le_zero (nearDistance_le_of_walk G U r hv Walk.nil)

/-- Truncated distance is globally 1-Lipschitz along edges. -/
theorem nearDistance_adj (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    {v w : V} (hadj : G.Adj v w) :
    nearDistance G U r v ≤ nearDistance G U r w + 1 ∧
      nearDistance G U r w ≤ nearDistance G U r v + 1 := by
  have hstep : ∀ {x y : V}, G.Adj x y →
      nearDistance G U r x ≤ nearDistance G U r y + 1 := by
    intro x y hxy
    rcases nearDistance_spec G U r y with h | ⟨u, hu, p, hp⟩
    · exact (nearDistance_le G U r x).trans (h.trans (Nat.le_succ _))
    · exact (nearDistance_le_of_walk G U r hu (p.cons hxy)).trans
        (by simpa only [Walk.length_cons] using Nat.add_le_add_right hp 1)
  exact ⟨hstep hadj, hstep hadj.symm⟩

/-- Below the fallback value, truncated distance is witnessed by an actual walk
to a root. -/
theorem nearDistance_walk (G : SimpleGraph V) (U : Finset V) (r : ℕ)
    {v : V} (hd : nearDistance G U r v ≤ r) :
    ∃ u ∈ U, ∃ p : G.Walk v u, p.length ≤ nearDistance G U r v := by
  rcases nearDistance_spec G U r v with h | h
  · omega
  · exact h

/-- The induced radius-`r` neighborhood is covered by at most `U.card` roots,
using walks that stay entirely inside the neighborhood. -/
theorem neighborhood_radius_cover [Finite V] (G : SimpleGraph V) (U : Finset V) (r : ℕ) :
    ∃ R : Finset {v : V | nearDistance G U r v ≤ r}, R.card ≤ U.card ∧
      ∀ v, ∃ u ∈ R,
        ∃ p : (G.induce {v : V | nearDistance G U r v ≤ r}).Walk v u, p.length ≤ r := by
  classical
  let Q : Set V := {v : V | nearDistance G U r v ≤ r}
  let root : {u : V // u ∈ U} → Q := fun u =>
    ⟨u.val, by
      change nearDistance G U r u.val ≤ r
      rw [nearDistance_zero_of_mem G U r u.property]
      exact Nat.zero_le r⟩
  refine ⟨U.attach.image root, ?_, ?_⟩
  · calc
      (U.attach.image root).card ≤ U.attach.card := Finset.card_image_le
      _ = U.card := Finset.card_attach
  · intro v
    obtain ⟨u, hu, p, hp⟩ := nearDistance_walk G U r v.property
    have hsupp : ∀ x ∈ p.support, x ∈ Q := by
      intro x hx
      obtain ⟨p₁, p₂, hdecomp⟩ := Walk.mem_support_iff_exists_append.mp hx
      change nearDistance G U r x ≤ r
      calc
        nearDistance G U r x ≤ p₂.length := nearDistance_le_of_walk G U r hu p₂
        _ ≤ p.length := by rw [hdecomp, Walk.length_append]; omega
        _ ≤ r := hp.trans v.property
    refine ⟨root ⟨u, hu⟩,
      Finset.mem_image_of_mem root (Finset.mem_attach U ⟨u, hu⟩), p.induce Q hsupp, ?_⟩
    have hlen : (p.induce Q hsupp).length = p.length :=
      (Walk.length_map (Embedding.induce Q).toHom (p.induce Q hsupp)).symm.trans
        (congrArg (fun q : G.Walk v.val u => q.length) (p.map_induce hsupp))
    exact hlen.le.trans (hp.trans v.property)

end E74
