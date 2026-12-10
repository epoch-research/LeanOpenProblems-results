import Submission.Local

/-! Two-coloring bounded walk neighborhoods of finitely many centers. -/

namespace E74

open SimpleGraph

/-- Two walks of at most `r + 1` vertices for each possible coloring of the centers. -/
def ballBound (t r : ℕ) : ℕ := 2 ^ t * (2 * (r + 1))

variable {V : Type*}

/-- Along a walk in the colored set, its length modulo two gives the color change. -/
private lemma colorAlong {G : SimpleGraph V} {A : Set V} {c : V → Fin 2}
    (hc : ∀ ⦃x y : V⦄, x ∈ A → y ∈ A → G.Adj x y → c x ≠ c y)
    {x a : V} (p : G.Walk x a) (hs : ∀ v ∈ p.support, v ∈ A) :
    c x = c a + Fin.ofNat 2 p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv p ih =>
    have hs' (z : V) (hz : z ∈ p.support) : z ∈ A := hs z (p.support_subset_support_cons huv hz)
    have hne := hc (hs u (p.cons huv).start_mem_support) (hs' v p.start_mem_support) huv
    have flip : ∀ i j : Fin 2, i ≠ j → i = j + 1 := by decide
    calc
      c u = c v + 1 := flip _ _ hne
      _ = c w + Fin.ofNat 2 (p.cons huv).length := by
        rw [ih hs', add_assoc, Fin.ofNat_add]
        rfl

/-- If no global function colors `A` properly, any function on `A` has a bad edge. -/
private lemma badEdge {G : SimpleGraph V} {A : Set V} (h : ¬ BicolOn G A) (d : A → Fin 2) :
    ∃ x y : A, G.Adj x.val y.val ∧ d x = d y := by
  classical
  by_contra hn
  apply h
  refine ⟨fun v => if hv : v ∈ A then d ⟨v, hv⟩ else 0, ?_⟩
  intro x y hx hy hxy heq
  exact hn ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, by simpa only [dif_pos hx, dif_pos hy] using heq⟩

/-- Bicolorability on all sets up to `ballBound t r` implies bicolorability on the
entire radius-`r` neighborhood of at most `t` centers, even if that neighborhood is infinite. -/
theorem bicolNear {V : Type*} (G : SimpleGraph V) (S : Finset V) (t r : ℕ) (ht : S.card ≤ t)
    (hg : SmallGood G (ballBound t r)) : BicolOn G (near G S r) := by
  classical
  have walks (u : near G S r) : ∃ a : S, ∃ p : G.Walk u.val a.val, p.length ≤ r := by
    obtain ⟨a, ha, p, hp⟩ := u.property
    exact ⟨⟨a, ha⟩, p, hp⟩
  choose a p hp using walks
  let color (f : S → Fin 2) (u : near G S r) : Fin 2 := f (a u) + Fin.ofNat 2 (p u).length
  by_contra hbad
  -- Each assignment fails on some edge; retain the walks from both endpoints.
  choose x y hadj heq using fun (f : S → Fin 2) => badEdge hbad (color f)
  let P (u : near G S r) := (p u).support.toFinset
  let branch (f : S → Fin 2) := P (x f) ∪ P (y f)
  let W := Finset.univ.biUnion branch
  have hP (u : near G S r) : (P u).card ≤ r + 1 := calc
    _ ≤ (p u).support.length := List.toFinset_card_le _
    _ ≤ r + 1 := by rw [Walk.length_support]; exact Nat.succ_le_succ (hp u)
  have hbranch (f : S → Fin 2) : (branch f).card ≤ 2 * (r + 1) := calc
    _ ≤ (P (x f)).card + (P (y f)).card := Finset.card_union_le _ _
    _ ≤ 2 * (r + 1) := by rw [two_mul]; exact Nat.add_le_add (hP _) (hP _)
  have hW : W.card ≤ ballBound t r := calc
    _ ≤ (Finset.univ : Finset (S → Fin 2)).card * (2 * (r + 1)) :=
      Finset.card_biUnion_le_card_mul _ branch _ fun f _ => hbranch f
    _ = 2 ^ S.card * (2 * (r + 1)) := by simp
    _ ≤ ballBound t r := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht)
  -- A coloring on `W` determines an assignment and agrees with its predictions
  -- on the two walks retained for that assignment.
  obtain ⟨c, hc⟩ := hg W hW
  let f (a : S) := c a.val
  have hb : branch f ⊆ W := Finset.subset_biUnion_of_mem branch (Finset.mem_univ f)
  have hx : P (x f) ⊆ W := Finset.subset_union_left.trans hb
  have hy : P (y f) ⊆ W := Finset.subset_union_right.trans hb
  have hstart (u : near G S r) (hu : P u ⊆ W) : u.val ∈ W :=
    hu (List.mem_toFinset.mpr (p u).start_mem_support)
  have forced (u : near G S r) (hu : P u ⊆ W) : c u.val = color f u :=
    colorAlong hc (p u) (fun _ hv => hu (List.mem_toFinset.mpr hv))
  exact hc (hstart _ hx) (hstart _ hy) (hadj f)
    ((forced _ hx).trans ((heq f).trans (forced _ hy).symm))

end E74
