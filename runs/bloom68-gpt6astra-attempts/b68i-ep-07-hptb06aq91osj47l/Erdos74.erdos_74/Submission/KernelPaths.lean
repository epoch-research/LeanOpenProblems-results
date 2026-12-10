import Submission.Basic

/-! Short surviving walks in graphs with a finite bounded-radius cover. -/

namespace E74
namespace Kernel

open SimpleGraph
universe u
variable {V : Type u}

/-- Delete unordered edges represented by either orientation of an ordered pair. -/
def avoid (Q : SimpleGraph V) (Z : Finset (V × V)) : SimpleGraph V where
  Adj x y := Q.Adj x y ∧ (x, y) ∉ Z ∧ (y, x) ∉ Z
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => Q.irrefl h.1⟩

/-- A finite radius cover bounds the length needed to witness any connectivity. -/
lemma short_walk_of_cover (H : SimpleGraph V) (A : Finset V) (D : ℕ)
    (cover : ∀ v : V, ∃ a : V, a ∈ A ∧ ∃ w : H.Walk v a, w.length ≤ D)
    {x y : V} (hxy : H.Reachable x y) :
    ∃ w : H.Walk x y, w.length ≤ (2 * D + 1) * (A.card + 1) := by
  classical
  choose a ha w hw using cover
  let B : SimpleGraph {v // v ∈ A} := {
    Adj := fun a b => a ≠ b ∧ ∃ w : H.Walk a.val b.val, w.length ≤ 2 * D + 1
    symm := ⟨by
      rintro a b ⟨hne, w, hw⟩
      exact ⟨hne.symm, w.reverse, by simpa using hw⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  let f : V → {v // v ∈ A} := fun v => ⟨a v, ha v⟩
  have hedge {v z : V} (h : H.Adj v z) : B.Reachable (f v) (f z) := by
    by_cases he : f v = f z
    · rw [he]
    · apply SimpleGraph.Adj.reachable
      refine ⟨he, (w v).reverse.append (h.toWalk.append (w z)), ?_⟩
      simp only [Walk.length_append, Walk.length_reverse, Adj.length_toWalk]
      have := hw v
      have := hw z
      omega
  have hreach : B.Reachable (f x) (f y) := by
    obtain ⟨q⟩ := hxy
    induction q with
    | nil => exact .rfl
    | cons h q ih => exact (hedge h).trans ih
  have lift {a b : {v // v ∈ A}} (q : B.Walk a b) :
      ∃ w : H.Walk a.val b.val, w.length ≤ (2 * D + 1) * q.length := by
    induction q with
    | nil => exact ⟨.nil, by simp⟩
    | cons h q ih =>
      obtain ⟨w₁, hw₁⟩ := h.2
      obtain ⟨w₂, hw₂⟩ := ih
      refine ⟨w₁.append w₂, ?_⟩
      simp only [Walk.length_append, Walk.length_cons]
      calc
        w₁.length + w₂.length ≤ (2 * D + 1) + (2 * D + 1) * q.length :=
          Nat.add_le_add hw₁ hw₂
        _ = (2 * D + 1) * (q.length + 1) := by ring
  obtain ⟨q, hq⟩ := hreach.exists_isPath
  obtain ⟨r, hr⟩ := lift q
  have hlen : q.length < A.card := by simpa using hq.length_lt
  refine ⟨(w x).append (r.append (w y).reverse), ?_⟩
  simp only [Walk.length_append, Walk.length_reverse]
  have hx := hw x
  have hy := hw y
  have hm := Nat.mul_le_mul_left (2 * D + 1) (Nat.le_of_lt hlen)
  change r.length ≤ (2 * D + 1) * q.length at hr
  nlinarith

/-- Following a radius witness until its first deleted edge reaches a terminal or
an endpoint of a deleted pair, without increasing its length. -/
lemma cover_after_failures [DecidableEq V] (Q : SimpleGraph V) (S : Finset V) (Z : Finset (V × V))
    {v t : V} (ht : t ∈ S) (w : Q.Walk v t) :
    ∃ a : V, a ∈ S ∪ (Z.image Prod.fst ∪ Z.image Prod.snd) ∧
      ∃ r : (avoid Q Z).Walk v a, r.length ≤ w.length := by
  classical
  induction w with
  | nil => exact ⟨_, Finset.mem_union_left _ ht, .nil, by simp⟩
  | @cons v z t h w ih =>
    by_cases hf : (avoid Q Z).Adj v z
    · obtain ⟨a, ha, r, hr⟩ := ih ht
      exact ⟨a, ha, .cons hf r, by simpa using hr⟩
    · have hz : (v, z) ∈ Z ∨ (z, v) ∈ Z := by
        simpa only [avoid, h, true_and, not_and_or, not_not] using hf
      have hv : v ∈ S ∪ (Z.image Prod.fst ∪ Z.image Prod.snd) := by
        apply Finset.mem_union_right
        rcases hz with hz | hz
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v,z), hz, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(z,v), hz, rfl⟩)
      exact ⟨v, hv, .nil, Nat.zero_le _⟩

lemma short_walk_after_failures (Q : SimpleGraph V) (S : Finset V) (D : ℕ)
    (cover : ∀ v : V, ∃ t : V, t ∈ S ∧ ∃ w : Q.Walk v t, w.length ≤ D)
    (Z : Finset (V × V)) {x y : V} (hxy : (avoid Q Z).Reachable x y) :
    ∃ w : (avoid Q Z).Walk x y,
      w.length ≤ (2 * D + 1) * (S.card + 2 * Z.card + 1) := by
  classical
  let A := S ∪ (Z.image Prod.fst ∪ Z.image Prod.snd)
  have hcover : ∀ v : V, ∃ a : V, a ∈ A ∧
      ∃ r : (avoid Q Z).Walk v a, r.length ≤ D := by
    intro v
    obtain ⟨t, ht, w, hw⟩ := cover v
    obtain ⟨a, ha, r, hr⟩ := cover_after_failures Q S Z ht w
    exact ⟨a, ha, r, hr.trans hw⟩
  obtain ⟨w, hw⟩ := short_walk_of_cover (avoid Q Z) A D hcover hxy
  refine ⟨w, hw.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right ?_ 1))⟩
  dsimp [A]
  calc
    (S ∪ (Z.image Prod.fst ∪ Z.image Prod.snd)).card ≤
        S.card + (Z.image Prod.fst ∪ Z.image Prod.snd).card := Finset.card_union_le ..
    _ ≤ S.card + ((Z.image Prod.fst).card + (Z.image Prod.snd).card) :=
      Nat.add_le_add_left (Finset.card_union_le ..) _
    _ ≤ S.card + (Z.card + Z.card) :=
      Nat.add_le_add_left (Nat.add_le_add (Finset.card_image_le) (Finset.card_image_le)) _
    _ = S.card + 2 * Z.card := by omega

end Kernel
end E74
