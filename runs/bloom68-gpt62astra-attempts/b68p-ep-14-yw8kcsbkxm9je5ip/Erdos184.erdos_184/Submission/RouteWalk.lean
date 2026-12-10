import Submission.LocalDefs

/-! # Composing routing words

Work in the graph of available edges restricted to a predicate on vertices.
All length budgets in this file count edges, except the lengths of the
input and output words, which also count the first vertex.
-/

namespace EG184.Local.RouteConstruction

/-- The graph in which we actually concatenate walks for a single request. -/
def net (F : Edges) (P : ℕ → Prop) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ s(a,b) ∈ F ∧ P a ∧ P b
  symm := ⟨fun _ _ h => ⟨h.1.symm, Sym2.eq_swap ▸ h.2.1, h.2.2.2, h.2.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A walk of at most `k` edges. Witnesses need not yet be paths. -/
def Short (G : SimpleGraph ℕ) (a b k : ℕ) := ∃ p : G.Walk a b, p.length ≤ k

variable {G : SimpleGraph ℕ} {a b c m n : ℕ}

lemma Short.mono (h : Short G a b m) (hm : m ≤ n) : Short G a b n := by
  obtain ⟨p,hp⟩ := h; exact ⟨p,hp.trans hm⟩

lemma Short.trans (h : Short G a b m) (h' : Short G b c n) : Short G a c (m+n) := by
  obtain ⟨p,hp⟩ := h; obtain ⟨q,hq⟩ := h'
  exact ⟨p.append q, by simpa only [SimpleGraph.Walk.length_append] using Nat.add_le_add hp hq⟩

/-- A coincident pair needs no edge. This lets the router work without an
extra looplessness hypothesis on its edge set. -/
lemma short_edge {F : Edges} {P : ℕ → Prop} (ha : P a) (hb : P b) (he : s(a,b) ∈ F) :
    Short (net F P) a b 1 := by
  by_cases hab : a = b
  · subst b; exact ⟨.nil, Nat.zero_le _⟩
  · exact ⟨.cons ⟨hab,he,ha,hb⟩ .nil, le_rfl⟩

/-- Substitute a bounded walk for each link in a word. -/
lemma follow_chain (w : Word) (hne : w ≠ []) (hc : w.IsChain (fun u v => Short G u v m)) :
    Short G (w.headD 0) (w.getLastD 0) (m*w.length) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons a tail =>
    clear hne
    induction tail generalizing a with
    | nil => exact ⟨.nil, Nat.zero_le _⟩
    | cons b tail ih =>
      have rest := ih b hc.of_cons
      exact (hc.rel.trans rest).mono (by simp only [List.length_cons, Nat.mul_succ]; omega)

/-- `T i u` means that `u` is an available terminal of class `i`. Join to
the first bridge's start in class `i`, cross to its end in class `j`, and
continue there. The one-letter case consists solely of the last class join. -/
lemma follow_hops {T : ℕ → ℕ → Prop} {link : ℕ → ℕ → Prop}
    (join : ∀ {i u v}, T i u → T i v → Short G u v m)
    (bridge : ∀ {i j}, link i j → ∃ u v, T i u ∧ T j v ∧ Short G u v n)
    (w : Word) (hne : w ≠ []) (hc : w.IsChain link) {x y : ℕ}
    (hx : T (w.headD 0) x) (hy : T (w.getLastD 0) y) : Short G x y ((m+n)*w.length) := by
  cases w with
  | nil => exact (hne rfl).elim
  | cons i tail =>
    clear hne
    induction tail generalizing i x with
    | nil => exact (join hx hy).mono (by simp)
    | cons j tail ih =>
      obtain ⟨u,v,hu,hv,cross⟩ := bridge hc.rel
      have rest := ih j hc.of_cons hv hy
      exact (((join hx hu).trans cross).trans rest).mono
        (by simp only [List.length_cons, Nat.mul_succ]; omega)

lemma chain_of_edges {w : Word} {F : Edges} (h : edgeSet w ⊆ F) : w.IsChain (Rotation.Adj F) :=
  (Rotation.chain_iff_edges F w).mpr fun _ he => h (List.mem_toFinset.mpr he)

private lemma inside {F : Edges} {P : ℕ → Prop} (p : (net F P).Walk a b) (ha : P a) :
    ∀ z ∈ p.support, P z := by
  induction p with
  | nil => simpa using ha
  | cons he _ ih => simpa using And.intro ha (ih he.2.2.2)

/-- Loop erasure stays in the same allowed graph and preserves the endpoints.
Only the shortened path will be committed to the used edge set. -/
lemma finish {F : Edges} {P : ℕ → Prop} {x y k m : ℕ} {U bad : Finset ℕ}
    (sh : Short (net F P) x y k) (hx : P x) (hok : ∀ z, P z → z = x ∨ z = y ∨ z ∈ U)
    (hbad : ∀ z, P z → z ∉ bad) (hlen : k+1 ≤ m) :
    ∃ p : Word, Via x y U m p ∧ p.Nodup ∧ edgeSet p ⊆ F ∧ Disjoint p.toFinset bad := by
  obtain ⟨w,hw⟩ := sh
  let q := w.bypass
  have hP := inside q hx
  have hc : q.support.IsChain (Rotation.Adj F) := q.isChain_adj_support.imp fun {_ _} h => h.2.1
  refine ⟨q.support, ⟨q.support_ne_nil, ?_, ?_, ?_, fun z hz => hok z (hP z hz)⟩,
    w.bypass_isPath.support_nodup, fun e he => (Rotation.chain_iff_edges F q.support).mp hc e (List.mem_toFinset.mp he),
    Finset.disjoint_left.mpr (fun {z} hz => hbad z (hP _ (List.mem_toFinset.mp hz)))⟩
  · simp [List.head?_eq_some_head q.support_ne_nil]
  · simp [List.getLast?_eq_some_getLast q.support_ne_nil]
  · exact q.length_support.trans_le ((Nat.add_le_add_right (w.length_bypass_le_length.trans hw) 1).trans hlen)

end EG184.Local.RouteConstruction
