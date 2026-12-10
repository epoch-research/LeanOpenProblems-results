import FormalConjecturesUtil

/-!
# Coloring a bounded union of graph balls

Short walks from separated centers give parity colors. If two centers are close,
one can be removed after increasing the radius, reducing the number of centers.
-/

namespace Erdos74

open _root_.SimpleGraph

/-- Closed-walk length bound for coloring the union of at most `m` balls of radius `r`. -/
def ballCost (m r : ℕ) : ℕ :=
  match m with
  | 0 => 2 * r + 1
  | k + 1 => max (2 * r + 1) (ballCost k (3 * r + 1))

variable {V : Type*}

/-- The vertices reachable from a center in `s` by a walk of length at most `r`. -/
def tube (G : SimpleGraph V) (s : Finset V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ s, ∃ p : G.Walk z x, p.length ≤ r}

private def CentersSeparated (G : SimpleGraph V) (s : Finset V) (r : ℕ) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ∀ w : G.Walk a b, w.length ≤ 2 * r + 1 → a = b

private lemma separatedColor (G : SimpleGraph V) (s : Finset V) (r : ℕ)
    (hsep : CentersSeparated G s r)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ 2 * r + 1 → Even p.length) :
    ∃ c : V → Fin 2, ∀ ⦃x y⦄, x ∈ tube G s r → y ∈ tube G s r → G.Adj x y → c x ≠ c y := by
  classical
  -- An edge between two balls gives a short walk between their centers. By separation
  -- it is a loop, and its even length forces opposite parities for the walks to the endpoints.
  have opposite {a b x y : V} (ha : a ∈ s) (hb : b ∈ s) (p : G.Walk a x) (q : G.Walk b y)
      (hp : p.length ≤ r) (hq : q.length ≤ r) (hxy : G.Adj x y) :
      p.length % 2 ≠ q.length % 2 := by
    let w := (p.concat hxy).append q.reverse
    have hl : w.length = p.length + 1 + q.length := by simp [w]
    have hw : w.length ≤ 2 * r + 1 := by omega
    have hab := hsep a ha b hb w hw
    subst b
    have hev := Nat.even_iff.mp (h a w hw)
    rw [hl] at hev
    omega
  have cover (x : V) (hx : x ∈ tube G s r) : ∃ a ∈ s, ∃ p : G.Walk a x, p.length ≤ r := hx
  choose a ha p hp using cover
  refine ⟨fun x => if hx : x ∈ tube G s r then Fin.ofNat 2 (p x hx).length else 0, ?_⟩
  intro x y hx hy hxy heq
  simp only [dif_pos hx, dif_pos hy] at heq
  exact opposite (ha x hx) (ha y hy) _ _ (hp x hx) (hp y hy) hxy (congrArg Fin.val heq)

/-- If `a` is close to `b`, its enlarged ball covers the original ball around `b`. -/
private lemma tube_subset_erase [DecidableEq V] {G : SimpleGraph V} {s : Finset V} {r : ℕ}
    {a b : V} (ha : a ∈ s) (hab : a ≠ b) (w : G.Walk a b) (hw : w.length ≤ 2 * r + 1) :
    tube G s r ⊆ tube G (s.erase b) (3 * r + 1) := by
  rintro x ⟨z, hz, p, hp⟩
  by_cases hzb : z = b
  · subst z
    refine ⟨a, Finset.mem_erase.mpr ⟨hab, ha⟩, w.append p, ?_⟩
    rw [Walk.length_append]
    omega
  · exact ⟨z, Finset.mem_erase.mpr ⟨hzb, hz⟩, p, by omega⟩

/-- If every sufficiently short closed walk is even, the tube admits a proper vertex two-coloring. -/
lemma tubeColor (G : SimpleGraph V) (s : Finset V) (m r : ℕ) (hs : s.card ≤ m)
    (h : ∀ (x : V) (p : G.Walk x x), p.length ≤ ballCost m r → Even p.length) :
    ∃ c : V → Fin 2, ∀ ⦃x y⦄, x ∈ tube G s r → y ∈ tube G s r → G.Adj x y → c x ≠ c y := by
  classical
  induction m generalizing s r with
  | zero =>
    have hs₀ : s = ∅ := Finset.card_eq_zero.mp (by omega)
    subst s
    exact ⟨fun _ => 0, by simp [tube]⟩
  | succ m ih =>
    rw [ballCost] at h
    by_cases hsep : CentersSeparated G s r
    · exact separatedColor G s r hsep (fun x p hp => h x p (hp.trans (le_max_left ..)))
    · unfold CentersSeparated at hsep
      push Not at hsep
      obtain ⟨a, ha, b, hb, w, hw, hab⟩ := hsep
      have hcard : (s.erase b).card ≤ m :=
        Nat.le_of_lt_succ ((Finset.card_erase_lt_of_mem hb).trans_le hs)
      obtain ⟨c, hc⟩ := ih (s.erase b) (3 * r + 1) hcard
        (fun x p hp => h x p (hp.trans (le_max_right ..)))
      have hsub := tube_subset_erase ha hab w hw
      exact ⟨c, fun ⦃_ _⦄ hx hy => hc (hsub hx) (hsub hy)⟩

end Erdos74
