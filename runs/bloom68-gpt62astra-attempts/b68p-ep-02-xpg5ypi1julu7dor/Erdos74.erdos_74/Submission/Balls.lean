import Submission.Local

/-! # Two-coloring a union of bounded-radius graph balls -/

namespace Erdos74Aux

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma bipOn_iff_colorable_induce {X : Set V} :
    BipOn G X ↔ (G.induce X).Colorable 2 := by
  classical
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨Coloring.mk (fun v ↦ c v.1) (fun {v w} e ↦ hc v.2 w.2 e)⟩
  · rintro ⟨c⟩
    refine ⟨fun v ↦ if hv : v ∈ X then c ⟨v, hv⟩ else 0, ?_⟩
    intro v w hv hw evw
    simp only [dif_pos hv, dif_pos hw]
    exact c.valid evw

/-- A short closed walk is even: its own support is one of the test sets. -/
private lemma even_length_of_smallBip {l : ℕ} (h : SmallBip G l) {a : V}
    (w : G.Walk a a) (hw : w.length + 1 ≤ l) : Even w.length := by
  classical
  let X := w.support.toFinset
  have hcard : X.card ≤ l := w.support.toFinset_card_le.trans (w.length_support.trans_le hw)
  have hX (x : V) (hx : x ∈ w.support) : x ∈ (X : Set V) := List.mem_toFinset.mpr hx
  have he := two_colorable_iff_forall_loop_even.mp (bipOn_iff_colorable_induce.mp (h X hcard))
    _ (w.induce (X : Set V) hX)
  rwa [← Walk.length_map (Embedding.induce (X : Set V)).toHom, Walk.map_induce] at he

/-- With separated centers, color each covered vertex by the parity of a walk to its center. -/
private lemma bipOn_near_of_separated (S : Finset V) (r : ℕ) (h : SmallBip G (2 * r + 2))
    (hsep : ∀ a ∈ S, ∀ b ∈ S, ∀ w : G.Walk a b, w.length ≤ 2 * r + 1 → a = b) :
    BipOn G {v | Near G S r v} := by
  classical
  apply bipOn_iff_colorable_induce.mpr
  choose a ha p hp using fun v : {v // Near G S r v} ↦ v.property
  refine ⟨Coloring.mk (fun v ↦ ⟨(p v).length % 2, Nat.mod_lt _ Nat.zero_lt_two⟩) ?_⟩
  intro x y hxy
  change G.Adj (x : V) (y : V) at hxy
  -- The edge between x and y joins their chosen walks into a short walk between centers.
  let w := (p x).reverse.append ((p y).cons hxy)
  have hw : w.length = (p x).length + ((p y).length + 1) := by simp [w]
  have hlen : w.length ≤ 2 * r + 1 := by
    have hx := hp x
    have hy := hp y
    omega
  have hab := hsep _ (ha x) _ (ha y) w hlen
  have he := even_length_of_smallBip h (w.copy rfl hab.symm) (by rw [Walk.length_copy]; omega)
  rw [Walk.length_copy, hw, Nat.even_iff] at he
  intro hcolor
  have hc : (p x).length % 2 = (p y).length % 2 := congrArg Fin.val hcolor
  omega

/-- Size of the local test sets needed for `m` balls of radius `r`. Merging two nearby
centers costs one center and increases the radius to `3 * r + 1`. -/
def ballBudget : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, r => max (2 * r + 2) (ballBudget m (3 * r + 1))

/-- The vertices within `r` steps of at most `m` centers have a common two-coloring. -/
theorem bipOn_near {V : Type*} (G : SimpleGraph V) (S : Finset V) (m r : ℕ)
    (hm : S.card ≤ m) (h : SmallBip G (ballBudget m r)) : BipOn G {v | Near G S r v} := by
  classical
  induction m generalizing S r with
  | zero =>
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hm)
    refine ⟨fun _ ↦ 0, ?_⟩
    simp [hS, Near]
  | succ m ih =>
    rw [ballBudget] at h
    by_cases hclose : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ∃ q : G.Walk a b, q.length ≤ 2 * r + 1
    · obtain ⟨a, ha, b, hb, hab, q, hq⟩ := hclose
      have hcard : (S.erase a).card ≤ m := by rw [Finset.card_erase_of_mem ha]; omega
      have h' : SmallBip G (ballBudget m (3 * r + 1)) :=
        fun X hX ↦ h X (hX.trans (le_max_right _ _))
      apply (ih (S.erase a) (3 * r + 1) hcard h').mono
      rintro v ⟨c, hc, p, hp⟩
      by_cases hca : c = a
      · subst c
        refine ⟨b, Finset.mem_erase.mpr ⟨hab.symm, hb⟩, p.append q, ?_⟩
        rw [Walk.length_append]
        omega
      · exact ⟨c, Finset.mem_erase.mpr ⟨hca, hc⟩, p, by omega⟩
    · apply bipOn_near_of_separated S r (fun X hX ↦ h X (hX.trans (le_max_left _ _)))
      intro a ha b hb q hq
      by_contra hab
      exact hclose ⟨a, ha, b, hb, hab, q, hq⟩

end Erdos74Aux
