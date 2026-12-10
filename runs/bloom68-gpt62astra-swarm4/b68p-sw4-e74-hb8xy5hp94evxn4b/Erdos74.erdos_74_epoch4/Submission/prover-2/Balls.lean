import FormalConjecturesUtil

/-! # Bicoloring unions of balls via the parity of short closed walks -/

open SimpleGraph

namespace E74

/-- Replace the edges of a walk by walks of length at most `k` in the other graph. -/
private theorem expand_walk {V U : Type*} {G : SimpleGraph V} {H : SimpleGraph U}
    (f : U → V) (k : ℕ)
    (hf : ∀ {u v}, H.Adj u v → ∃ w : G.Walk (f u) (f v), w.length ≤ k)
    {u v : U} (w : H.Walk u v) : ∃ q : G.Walk (f u) (f v), q.length ≤ k*w.length := by
  induction w with
  | nil => exact ⟨.nil, by simp⟩
  | cons h w ih =>
    obtain ⟨p, hp⟩ := hf h
    obtain ⟨q, hq⟩ := ih
    exact ⟨p.append q, by simpa [Nat.mul_add, add_comm] using add_le_add hp hq⟩

/-- A set covered by finitely many balls of bounded radius can be bicolored if the
ambient graph has no short odd closed walks (with the cutoff controlled by the number
of balls). The graph on the centers detects which balls can be joined by an edge. -/
theorem colorBalls {V : Type*} (G : SimpleGraph V) (S : Set V) (C : Finset V) (r : ℕ)
    (hcover : ∀ v ∈ S, ∃ c ∈ C, ∃ p : G.Walk c v, p.length ≤ r)
    (heven : ∀ v (p : G.Walk v v), p.length ≤ 2*((2*r+1)*C.card + r)+1 → Even p.length) :
    (G.induce S).Colorable 2 := by
  classical
  have near (v : S) : ∃ c : C, ∃ p : G.Walk c.val v.val, p.length ≤ r := by
    obtain ⟨c, hc, p, hp⟩ := hcover v v.2
    exact ⟨⟨c, hc⟩, p, hp⟩
  choose c p hp using near
  let k := 2*r+1
  let H : SimpleGraph C :=
    { Adj := fun a b ↦ a ≠ b ∧ ∃ w : G.Walk a.val b.val, w.length ≤ k
      symm := ⟨fun _ _ ⟨hn, w, hw⟩ ↦ ⟨hn.symm, w.reverse, by simpa using hw⟩⟩
      loopless := ⟨fun a ha ↦ ha.1 rfl⟩ }
  let cls (x : S) := H.connectedComponentMk (c x)
  let root (a : H.ConnectedComponent) : C := a.out
  have same {x y : S} (h : (G.induce S).Adj x y) : cls x = cls y := by
    change G.Adj x.val y.val at h
    apply ConnectedComponent.sound
    by_cases hc : c x = c y
    · rw [hc]
    · apply Adj.reachable
      exact ⟨hc, ((p x).concat h).append (p y).reverse, by
        simp only [Walk.length_append, Walk.length_concat, Walk.length_reverse]
        dsimp [k]; have := hp x; have := hp y; omega⟩
  have short (x : S) : ∃ q : G.Walk (root (cls x)).val x.val, q.length ≤ k * C.card + r := by
    have hreach : H.Reachable (root (cls x)) (c x) :=
      ConnectedComponent.exact (cls x).out_eq
    apply hreach.elim_path
    intro z
    obtain ⟨q, hq⟩ := expand_walk (G := G) (H := H) Subtype.val k (fun h ↦ h.2) z.val
    have hz : z.val.length ≤ C.card := by simpa using z.property.length_lt.le
    exact ⟨q.append (p x), by
      simp only [Walk.length_append]
      exact add_le_add (hq.trans (Nat.mul_le_mul_left _ hz)) (hp x)⟩
  choose q hq using short
  refine ⟨Coloring.mk (fun x ↦ ⟨(q x).length % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
  intro x y h he
  have hr : (root (cls y)).val = (root (cls x)).val :=
    congrArg (fun j ↦ (root j).val) (same h).symm
  change G.Adj x.val y.val at h
  let w := ((q x).concat h).append ((q y).reverse.copy rfl hr)
  have hw : w.length = (q x).length + 1 + (q y).length := by simp [w]
  have hb : w.length ≤ 2*((2*r+1)*C.card+r)+1 := by
    rw [hw]; have := hq x; have := hq y; dsimp [k] at *; omega
  have ht := heven _ w hb
  rw [hw, Nat.even_iff] at ht
  have he' := congrArg Fin.val he
  dsimp only at he'
  omega

end E74
