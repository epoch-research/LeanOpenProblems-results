import Submission.SignedCycle28
import Submission.SignedPotential

/-! # Binary consistency of finitely many ports at a bounded distance

If every sufficiently short closed walk has zero signature, then finitely many
ports have binary labels reproducing the signature of every short walk between
them.  This is the finite compression step of the multiscale argument.
-/

open SimpleGraph

namespace Erdos74Signed

universe u
variable {V : Type u} {G : SimpleGraph V}

attribute [local instance] Classical.propDecidable

/-- Ports are adjacent when distinct and joined by a short original walk. -/
def shortWalkGraph (G : SimpleGraph V) (S : Finset V) (M : ℕ) : SimpleGraph S where
  Adj a b := a ≠ b ∧ ∃ q : G.Walk a.val b.val, q.length ≤ M
  symm := ⟨by
    intro a b h
    obtain ⟨hne, q, hq⟩ := h
    exact ⟨hne.symm, q.reverse, by simpa using hq⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

/-- A short negative walk between two vertices. -/
def shortNegative (G : SimpleGraph V) (w : Sym2 V → ZMod 2) (M : ℕ) (a b : V) : Prop :=
  ∃ q : G.Walk a b, q.length ≤ M ∧ walkParity w q = 1

lemma shortNegative_symm (G : SimpleGraph V) (w : Sym2 V → ZMod 2) (M : ℕ) (a b : V) :
    shortNegative G w M a b ↔ shortNegative G w M b a := by
  constructor <;> rintro ⟨q, hq, hw⟩ <;> exact ⟨q.reverse, by simpa using hq, by simpa using hw⟩

/-- The parity of a short port-to-port walk (once consistency is known). -/
noncomputable def shortWalkSignature (G : SimpleGraph V) (w : Sym2 V → ZMod 2)
    (S : Finset V) (M : ℕ) : Sym2 S → ZMod 2 := by
  classical
  exact Sym2.lift ⟨fun a b => if shortNegative G w M a.val b.val then 1 else 0,
    fun a b => by
      dsimp only
      rw [shortNegative_symm G w M a.val b.val]⟩

lemma shortWalkSignature_mk (G : SimpleGraph V) (w : Sym2 V → ZMod 2)
    (S : Finset V) (M : ℕ) (a b : S) :
    shortWalkSignature G w S M s(a, b) =
      if shortNegative G w M a.val b.val then 1 else 0 := by
  classical
  rfl

lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have h : a.val = 0 ∨ a.val = 1 := by have := a.val_lt; omega
  rcases h with h | h
  · exact Or.inl (ZMod.val_injective 2 (by simpa using h))
  · exact Or.inr (ZMod.val_injective 2 (by simpa [ZMod.val_one_eq_one_mod] using h))

/-- Each auxiliary edge has an actual short witness with its declared parity. -/
theorem shortWalkGraph_edge_lift (G : SimpleGraph V) (w : Sym2 V → ZMod 2)
    (S : Finset V) (M : ℕ) {a b : S} (hab : (shortWalkGraph G S M).Adj a b) :
    ∃ q : G.Walk a.val b.val, q.length ≤ M ∧
      walkParity w q = shortWalkSignature G w S M s(a, b) := by
  classical
  rw [shortWalkSignature_mk]
  by_cases h : shortNegative G w M a.val b.val
  · rcases h with ⟨q, hq, hw⟩
    exact ⟨q, hq, by simp [show shortNegative G w M a.val b.val from ⟨q, hq, hw⟩, hw]⟩
  · obtain ⟨q, hq⟩ := hab.2
    refine ⟨q, hq, ?_⟩
    rw [if_neg h]
    rcases zmod_two_eq_zero_or_one (walkParity w q) with hz | ho
    · exact hz
    · exact (h ⟨q, hq, ho⟩).elim

/-- Concatenating edge witnesses lifts every auxiliary walk with a linear length bound. -/
theorem shortWalkGraph_walk_lift (G : SimpleGraph V) (w : Sym2 V → ZMod 2)
    (S : Finset V) (M : ℕ) {a b : S} (p : (shortWalkGraph G S M).Walk a b) :
    ∃ q : G.Walk a.val b.val, q.length ≤ M * p.length ∧
      walkParity w q = walkParity (shortWalkSignature G w S M) p := by
  induction p with
  | nil => exact ⟨.nil, by simp, by simp⟩
  | cons hab p ih =>
    obtain ⟨q, hq, hqw⟩ := shortWalkGraph_edge_lift G w S M hab
    obtain ⟨r, hr, hrw⟩ := ih
    refine ⟨q.append r, ?_, ?_⟩
    · simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons]
      nlinarith
    · simp [hqw, hrw]

/-- A simple cycle has at most as many edges as vertices of its ambient finite type. -/
lemma cycle_length_le_card {W : Type*} [Fintype W] {H : SimpleGraph W}
    {a : W} {c : H.Walk a a} (hc : c.IsCycle) : c.length ≤ Fintype.card W := by
  have h := hc.isPath_tail.length_lt
  have hlen := SimpleGraph.Walk.length_tail_add_one hc.not_nil
  omega

/-- Short closed-walk consistency induces global signed consistency on the finite port graph. -/
theorem shortWalkGraph_balanced (G : SimpleGraph V) (w : Sym2 V → ZMod 2)
    (S : Finset V) (M : ℕ)
    (hbalanced : ∀ (a : V) (q : G.Walk a a), q.length ≤ S.card * M → walkParity w q = 0)
    (a : S) (p : (shortWalkGraph G S M).Walk a a) :
    walkParity (shortWalkSignature G w S M) p = 0 := by
  classical
  by_contra hp
  obtain ⟨v, c, hc, _, hcp⟩ :=
    exists_cycle_nonzero_of_walkParity_ne_zero (shortWalkSignature G w S M) p hp
  obtain ⟨q, hq, hqw⟩ := shortWalkGraph_walk_lift G w S M c
  have hcl : c.length ≤ S.card := by
    simpa using cycle_length_le_card hc
  have hql : q.length ≤ S.card * M := by
    calc
      q.length ≤ M * c.length := hq
      _ ≤ M * S.card := Nat.mul_le_mul_left M hcl
      _ = S.card * M := Nat.mul_comm _ _
  exact hcp (hqw.symm.trans (hbalanced v.val q hql))

/-- All short walks between the same two distinct ports have the same parity. -/
theorem shortWalk_parity_unique (G : SimpleGraph V) (w : Sym2 V → ZMod 2)
    (S : Finset V) (M : ℕ)
    (hbalanced : ∀ (a : V) (q : G.Walk a a), q.length ≤ S.card * M → walkParity w q = 0)
    {a b : S} (hab : a ≠ b) (q r : G.Walk a.val b.val)
    (hq : q.length ≤ M) (hr : r.length ≤ M) : walkParity w q = walkParity w r := by
  classical
  have hcard : 2 ≤ S.card := by
    have : 1 < S.card := Finset.one_lt_card.mpr ⟨a.val, a.prop, b.val, b.prop,
      fun h => hab (Subtype.ext h)⟩
    omega
  have hclosed : (q.append r.reverse).length ≤ S.card * M := by
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    have hm : 2 * M ≤ S.card * M := Nat.mul_le_mul_right M hcard
    omega
  have hz := hbalanced a.val (q.append r.reverse) hclosed
  simp only [walkParity_append, walkParity_reverse] at hz
  have hz' := congrArg (fun x : ZMod 2 => x + walkParity w r) hz
  simpa [add_assoc] using hz'

/-- A finite set of ports admits binary labels matching the parity of all short walks,
provided all closed walks through at most `card(S) * M` edges are balanced. -/
theorem exists_port_bits_of_short_closed_walks (G : SimpleGraph V)
    (w : Sym2 V → ZMod 2) (S : Finset V) (M : ℕ)
    (hbalanced : ∀ (a : V) (q : G.Walk a a), q.length ≤ S.card * M → walkParity w q = 0) :
    ∃ b : S → ZMod 2, ∀ (a c : S) (q : G.Walk a.val c.val), q.length ≤ M →
      walkParity w q = b a + b c := by
  classical
  obtain ⟨b, hb⟩ := Erdos74.exists_binary_potential_of_closed_walks (shortWalkGraph G S M)
    (shortWalkSignature G w S M) (fun a q => shortWalkGraph_balanced G w S M hbalanced a q)
  refine ⟨b, ?_⟩
  intro a c q hq
  by_cases hac : a = c
  · subst c
    rw [zmod_two_add_self]
    apply hbalanced a.val q
    have hcard : 1 ≤ S.card := Finset.card_pos.mpr ⟨a.val, a.prop⟩
    have hM : M ≤ S.card * M := by simpa using Nat.mul_le_mul_right M hcard
    exact hq.trans hM
  · have hadj : (shortWalkGraph G S M).Adj a c := ⟨hac, q, hq⟩
    obtain ⟨r, hr, hrw⟩ := shortWalkGraph_edge_lift G w S M hadj
    calc
      walkParity w q = walkParity w r := shortWalk_parity_unique G w S M hbalanced hac q r hq hr
      _ = shortWalkSignature G w S M s(a, c) := hrw
      _ = b a + b c := hb hadj

/-- The vertices incident with a finite family of unordered pairs. -/
noncomputable def edgeSupport (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

lemma mem_edgeSupport {F : Finset (Sym2 V)} {v : V} :
    v ∈ edgeSupport F ↔ ∃ e ∈ F, v ∈ e := by
  classical
  simp [edgeSupport]

lemma endpoints_mem_edgeSupport {F : Finset (Sym2 V)} {a b : V}
    (hab : s(a, b) ∈ F) : a ∈ edgeSupport F ∧ b ∈ edgeSupport F := by
  constructor
  · exact mem_edgeSupport.mpr ⟨s(a, b), hab, by simp⟩
  · exact mem_edgeSupport.mpr ⟨s(a, b), hab, by simp⟩

lemma edgeSupport_card_le (F : Finset (Sym2 V)) : (edgeSupport F).card ≤ 2 * F.card := by
  classical
  calc
    (edgeSupport F).card ≤ ∑ e ∈ F, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ F, 2 := by
      apply Finset.sum_le_sum
      intro e _
      rw [Sym2.card_toFinset]
      split_ifs <;> omega
    _ = 2 * F.card := by simp [Nat.mul_comm]

/-- The mod-two indicator of a finite edge signature. -/
noncomputable def finsetSignature (F : Finset (Sym2 V)) (e : Sym2 V) : ZMod 2 :=
  if e ∈ F then 1 else 0

lemma finsetSignature_eq (F : Finset (Sym2 V)) (e : Sym2 V) :
    finsetSignature F e = if e ∈ F then 1 else 0 := rfl

/-- A walk avoiding the signature has zero signature parity. -/
theorem walkParity_deleted_zero (G : SimpleGraph V) (F : Finset (Sym2 V))
    {a b : V} (q : (G.deleteEdges (↑F : Set (Sym2 V))).Walk a b) :
    walkParity (finsetSignature F) (q.mapLe (G.deleteEdges_le (↑F : Set (Sym2 V)))) = 0 := by
  classical
  have hzero : walkParity (finsetSignature F) q = 0 := by
    induction q with
    | nil => simp
    | @cons a b c hab q ih =>
      have he : s(a, b) ∉ F := (SimpleGraph.deleteEdges_adj.mp hab).2
      simp [finsetSignature, he, ih]
  simpa only [walkParity, SimpleGraph.Walk.edges_mapLe_eq_edges] using hzero

/-- Sparse signatures with no short negative closed walk admit consistent binary port bits. -/
theorem exists_sparse_port_bits (G : SimpleGraph V) (F : Finset (Sym2 V))
    (M : ℕ) (hM : 0 < M)
    (hbalanced : ∀ (a : V) (q : G.Walk a a), q.length ≤ 2 * F.card * M →
      walkParity (finsetSignature F) q = 0) :
    ∃ p : edgeSupport F → ZMod 2,
      (∀ (a b : edgeSupport F), G.Adj a.val b.val → s(a.val, b.val) ∈ F → p a ≠ p b) ∧
      (∀ (a b : edgeSupport F) (q : (G.deleteEdges (↑F : Set (Sym2 V))).Walk a.val b.val),
        q.length ≤ M → p a = p b) := by
  classical
  obtain ⟨p, hp⟩ := exists_port_bits_of_short_closed_walks G (finsetSignature F)
    (edgeSupport F) M (by
      intro a q hq
      apply hbalanced a q
      exact hq.trans (Nat.mul_le_mul_right M (edgeSupport_card_le F)))
  refine ⟨p, ?_, ?_⟩
  · intro a b hab he heq
    have hw := hp a b hab.toWalk (by simp; omega)
    have hval : walkParity (finsetSignature F) hab.toWalk = 1 := by
      simp [walkParity, finsetSignature, he]
    rw [hval, heq, zmod_two_add_self] at hw
    exact one_ne_zero hw
  · intro a b q hq
    have hw := hp a b (q.mapLe (G.deleteEdges_le (↑F : Set (Sym2 V)))) (by simpa using hq)
    rw [walkParity_deleted_zero] at hw
    have hw' := congrArg (fun x : ZMod 2 => x + p b) hw
    simpa [add_assoc] using hw'.symm

end Erdos74Signed

