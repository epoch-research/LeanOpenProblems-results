import FormalConjecturesUtil

/-! A graph covered by bounded-radius neighborhoods of finitely many vertices
has a bounded certificate for non-bipartiteness, even after allowing a bounded
number of edge deletions. -/

open SimpleGraph
namespace Erdos74.Cert

variable {V : Type*}

/-- The edges on `U` are properly two-coloured with at most `k` exceptions. -/
def CheapOn (G : SimpleGraph V) (U : Finset V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ∃ c : V → Fin 2,
    ∀ x y, x ∈ U → y ∈ U → G.Adj x y → s(x,y) ∉ F → c x ≠ c y

private def Cheap (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ∃ c : V → Fin 2,
    ∀ x y, G.Adj x y → s(x,y) ∉ F → c x ≠ c y

private def small (s r : ℕ) : ℕ := 2 ^ s * ((r + 1) + (r + 1))

/-- Maximum size needed for a certificate against `k` repairs in a graph
with an `r`-cover by `s` centers. -/
def bound (s r k : ℕ) : ℕ := match k with
  | 0 => small s r
  | k+1 => small s r + (small s r * small s r) * bound (s+2) r k

private def flip (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0

private lemma eq_flip (a b : Fin 2) (h : a ≠ b) : a = flip b := by
  fin_cases a <;> fin_cases b <;> simp_all [flip]

/-- The forced color at the start of a walk, given its endpoint color. -/
private def force {G : SimpleGraph V} {x y : V} (p : G.Walk x y) (a : Fin 2) : Fin 2 :=
  match p with
  | .nil => a
  | .cons _ q => flip (force q a)

private lemma color_start {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (c : V → Fin 2)
    (hc : ∀ v w, v ∈ p.support → w ∈ p.support → G.Adj v w → c v ≠ c w) :
    c x = force p (c y) := by
  induction p with
  | nil => rfl
  | @cons x y z h q ih =>
    have hs := q.support_subset_support_cons h
    have hq := ih fun v w hv hw hvw => hc v w (hs hv) (hs hw) hvw
    have hx := eq_flip (c x) (c y) (hc x y (Walk.start_mem_support _) (hs q.start_mem_support) h)
    rw [hx, hq]; rfl

private lemma small_witness (G : SimpleGraph V) (S : Finset V) (s r : ℕ)
    (hS : S.card ≤ s)
    (cover : ∀ v : V, ∃ t ∈ S, ∃ p : G.Walk v t, p.length ≤ r)
    (hn : ¬ ∃ c : V → Fin 2, ∀ x y, G.Adj x y → c x ≠ c y) :
    ∃ U : Finset V, U.card ≤ small s r ∧
      ∀ c : V → Fin 2, ∃ x ∈ U, ∃ y ∈ U, G.Adj x y ∧ c x = c y := by
  classical
  choose t ht p hp using cover
  let ext (a : S → Fin 2) (v : V) := force (p v) (a ⟨t v, ht v⟩)
  have ha (a : S → Fin 2) : ∃ x y, G.Adj x y ∧ ext a x = ext a y := by
    by_contra! h
    exact hn ⟨ext a, h⟩
  choose x y ha hxy using ha
  let B (v : V) := (p v).support.toFinset
  let A (a : S → Fin 2) := B (x a) ∪ B (y a)
  let U := Finset.univ.biUnion A
  have hB (v : V) : (B v).card ≤ r+1 :=
    (List.toFinset_card_le _).trans ((p v).length_support ▸ Nat.succ_le_succ (hp v))
  refine ⟨U, ?_, ?_⟩
  · have h := Finset.card_biUnion_le_card_mul (Finset.univ : Finset (S → Fin 2)) A
        ((r+1) + (r+1)) fun a _ =>
        (Finset.card_union_le _ _).trans (Nat.add_le_add (hB _) (hB _))
    have hs : 2 ^ S.card ≤ 2 ^ s := Nat.pow_le_pow_right (by decide) hS
    simpa [U, small] using h.trans (Nat.mul_le_mul_right ((r+1)+(r+1))
      (by simpa using hs))
  · intro c
    by_contra! hnu
    let a (v : S) := c v
    have inc : A a ⊆ U := fun _ ht => Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ _, ht⟩
    have recover (v : V) (hv : B v ⊆ U) : c v = ext a v :=
      color_start (p v) c fun z w hz hw hzw =>
        hnu z (hv (List.mem_toFinset.mpr hz)) w (hv (List.mem_toFinset.mpr hw)) hzw
    have L : B (x a) ⊆ U := Finset.Subset.trans Finset.subset_union_left inc
    have R : B (y a) ⊆ U := Finset.Subset.trans Finset.subset_union_right inc
    have ne := hnu _ (L (List.mem_toFinset.mpr (p _).start_mem_support))
      _ (R (List.mem_toFinset.mpr (p _).start_mem_support)) (ha a)
    exact ne ((recover _ L).trans ((hxy a).trans (recover _ R).symm))

private lemma truncate_walk (G : SimpleGraph V) (a b : V) {v t : V} (p : G.Walk v t) :
    ∃ z : V, (z = a ∨ z = b ∨ z = t) ∧
      ∃ q : (G.deleteEdges {s(a,b)}).Walk v z, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, .inr (.inr rfl), .nil, le_rfl⟩
  | @cons x y z h p ih =>
    by_cases he : s(x,y) = s(a,b)
    · have hxb : x = a ∨ x = b := (Sym2.eq_iff.mp he).imp And.left And.left
      exact ⟨x, hxb.imp_right Or.inl, .nil, Nat.zero_le _⟩
    · obtain ⟨w, hw, q, hq⟩ := ih
      have hxy : (G.deleteEdges {s(a,b)}).Adj x y := by simp [h, he]
      exact ⟨w, hw, .cons hxy q, Nat.succ_le_succ hq⟩

private lemma cheap_add_edge (G : SimpleGraph V) (e : Sym2 V) {k : ℕ}
    (h : Cheap (G.deleteEdges {e}) k) : Cheap G (k+1) := by
  classical
  obtain ⟨F, hF, c, hc⟩ := h
  refine ⟨insert e F, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hF), c, ?_⟩
  intro x y hxy hnot
  simp only [Finset.mem_insert, not_or] at hnot
  exact hc x y (by simp [hxy, hnot.1]) hnot.2

private lemma cheap_of_color (G : SimpleGraph V) (k : ℕ)
    (h : ∃ c : V → Fin 2, ∀ x y, G.Adj x y → c x ≠ c y) : Cheap G k := by
  obtain ⟨c, hc⟩ := h
  exact ⟨∅, Nat.zero_le _, c, fun x y h _ => hc x y h⟩

private lemma bad_witness (G : SimpleGraph V) (S : Finset V) (s r k : ℕ)
    (hS : S.card ≤ s)
    (cover : ∀ v : V, ∃ t ∈ S, ∃ p : G.Walk v t, p.length ≤ r)
    (hn : ¬ Cheap G k) : ∃ U : Finset V, U.card ≤ bound s r k ∧ ¬ CheapOn G U k := by
  classical
  induction k generalizing G S s with
  | zero =>
    obtain ⟨B, hB, hbad⟩ := small_witness G S s r hS cover (mt (cheap_of_color G _) hn)
    refine ⟨B, hB, ?_⟩
    rintro ⟨F, hF, c, hc⟩
    have hex : F = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hF)
    obtain ⟨x, hx, y, hy, hxy, heq⟩ := hbad c
    exact hc x y hx hy hxy (by simp [hex]) heq
  | succ k ih =>
    obtain ⟨B, hB, hbad⟩ := small_witness G S s r hS cover (mt (cheap_of_color G _) hn)
    let del (e : B × B) := G.deleteEdges ({s((e.1 : V),(e.2 : V))} : Set (Sym2 V))
    have hrec (e : B × B) : ∃ T : Finset V, T.card ≤ bound (s+2) r k ∧ ¬ CheapOn (del e) T k := by
      let a : V := e.1
      let b : V := e.2
      let S' : Finset V := insert a (insert b S)
      have hc' (v : V) : ∃ t ∈ S', ∃ p : (del e).Walk v t, p.length ≤ r := by
        obtain ⟨t, ht, p, hp⟩ := cover v
        obtain ⟨w, hw, q, hq⟩ := truncate_walk G a b p
        refine ⟨w, ?_, q, hq.trans hp⟩
        rcases hw with rfl | rfl | rfl <;> simp [S', *]
      have hs' : S'.card ≤ s+2 := by
        have h₁ := Finset.card_insert_le a (insert b S)
        have h₂ := Finset.card_insert_le b S
        dsimp [S']; omega
      have nn : ¬ Cheap (del e) k := fun h => hn (cheap_add_edge G _ h)
      exact ih (del e) S' (s+2) hs' hc' nn
    choose T hT hnT using hrec
    let U : Finset V := B ∪ Finset.univ.biUnion T
    have hsub : B ⊆ U := Finset.subset_union_left
    have hTsub (e : B × B) : T e ⊆ U := fun _ hx =>
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ e, hx⟩)
    refine ⟨U, ?_, ?_⟩
    · have hu := Finset.card_biUnion_le_card_mul Finset.univ T (bound (s+2) r k) (fun i _ => hT i)
      have he : (Finset.univ : Finset (B × B)).card ≤ small s r * small s r := by
        simpa using Nat.mul_le_mul hB hB
      exact (Finset.card_union_le ..).trans
        (Nat.add_le_add hB (hu.trans (Nat.mul_le_mul_right _ he)))
    · rintro ⟨F, hF, c, hc⟩
      obtain ⟨x, hx, y, hy, hxy, heq⟩ := hbad c
      have mem : s(x,y) ∈ F := by
        by_contra hnot
        exact hc x y (hsub hx) (hsub hy) hxy hnot heq
      let e : B × B := (⟨x,hx⟩, ⟨y,hy⟩)
      apply hnT e
      refine ⟨F.erase s(x,y), ?_, c, ?_⟩
      · rw [Finset.card_erase_of_mem mem]; omega
      · intro i j hi hj hadj hnot
        obtain ⟨hij, hne⟩ := deleteEdges_adj.mp hadj
        have ne : s(i,j) ≠ s(x,y) := hne
        exact hc i j (hTsub e hi) (hTsub e hj) hij (fun hm => hnot (Finset.mem_erase.mpr ⟨ne,hm⟩))

/-- Under a bounded-radius coverage assumption, a cardinality bound on
finite obstructions permits a local-to-global upgrade for edge repairs. -/
theorem upgrade (G : SimpleGraph V) (S : Finset V) (s r k : ℕ)
    (hS : S.card ≤ s)
    (cover : ∀ v : V, ∃ t ∈ S, ∃ p : G.Walk v t, p.length ≤ r)
    (hlocal : ∀ U : Finset V, U.card ≤ bound s r k → CheapOn G U k) :
    ∃ F : Finset (Sym2 V), F.card ≤ k ∧ ∃ c : V → Fin 2,
      ∀ x y, G.Adj x y → s(x,y) ∉ F → c x ≠ c y := by
  by_contra hn
  obtain ⟨U, hU, h⟩ := bad_witness G S s r k hS cover hn
  exact h (hlocal U hU)

end Erdos74.Cert
