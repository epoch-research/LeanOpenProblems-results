import Submission.Proof.BoundaryCriterionDepFanoWeakPairDepExtractionDepBinaryPolarityH2
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Generic, ordinary (not shorewise) finite graph interfaces. -/
namespace Finite713

universe u v
variable {α : Type u} {β : Type v}

/-- Six pairwise inequalities, with no reference to a bipartition. -/
def Distinct4 (a b c d : α) : Prop :=
  a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d

instance [DecidableEq α] (a b c d : α) : Decidable (Distinct4 a b c d) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

/-- No four distinct vertices in any WHOLE fiber. -/
def Capacity3 (f : α → β) : Prop :=
  ∀ a b c d, Distinct4 a b c d → f a = f b → f a = f c → f a = f d → False

/-- Every closed four-step walk identifies an opposite diagonal. -/
def OppositeDiagonal (G : SimpleGraph β) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a = c ∨ b = d

theorem Distinct4.map {a b c d : α} (h : Distinct4 a b c d)
    {f : α → β} (hf : Function.Injective f) : Distinct4 (f a) (f b) (f c) (f d) := by
  rcases h with ⟨hab, hac, had, hbc, hbd, hcd⟩
  exact ⟨fun h => hab (hf h), fun h => hac (hf h), fun h => had (hf h),
    fun h => hbc (hf h), fun h => hbd (hf h), fun h => hcd (hf h)⟩

/-- The literal oriented edge list defines an ordinary undirected loopless graph. -/
def edgeGraph (es : List (α × α)) : SimpleGraph α where
  Adj a b := a ≠ b ∧ ((a, b) ∈ es ∨ (b, a) ∈ es)
  symm.symm := by intro a b h; exact ⟨Ne.symm h.1, h.2.symm⟩
  loopless.irrefl := by intro a h; exact h.1 rfl

instance [DecidableEq α] (es : List (α × α)) : DecidableRel (edgeGraph es).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

theorem edgeGraph_hom {es : List (α × α)} {G : SimpleGraph β} {f : α → β}
    (h : ∀ e ∈ es, G.Adj (f e.1) (f e.2)) :
    ∀ {a b}, (edgeGraph es).Adj a b → G.Adj (f a) (f b) := by
  intro a b hab
  rcases hab.2 with hab | hba
  · exact h (a, b) hab
  · exact (h (b, a) hba).symm

theorem edgeGraph_bipartite {es : List (α × α)} (c : α → Bool)
    (h : ∀ e ∈ es, c e.1 ≠ c e.2) : (edgeGraph es).IsBipartite := by
  apply SimpleGraph.IsBipartiteWith.isBipartite (s := {a | c a = false})
    (t := {a | c a = true})
  constructor
  · rw [Set.disjoint_left]
    intro a ha hb
    exact Bool.false_ne_true (ha.symm.trans hb)
  · intro a b hab
    have hn : c a ≠ c b := by
      rcases hab.2 with hab | hba
      · exact h (a,b) hab
      · exact Ne.symm (h (b,a) hba)
    cases ha : c a <;> cases hb : c b <;> simp_all

/-- A small edge-list counting lemma, avoiding enumeration of all vertex pairs. -/
theorem edgeGraph_edgeFinset [Fintype α] [DecidableEq α] (es : List (α × α))
    [Fintype (edgeGraph es).edgeSet] (hne : ∀ e ∈ es, e.1 ≠ e.2) :
    (edgeGraph es).edgeFinset = (es.map (fun e => s(e.1, e.2))).toFinset := by
  apply Finset.ext
  intro e
  induction e using Sym2.inductionOn with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    change (a ≠ b ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)) ↔ _
    simp only [List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨_, h | h⟩
      · exact ⟨(a,b), h, rfl⟩
      · exact ⟨(b,a), h, Sym2.eq_swap⟩
    · rintro ⟨⟨x,y⟩, hxy, he⟩
      rcases Sym2.eq_iff.mp he with h | h
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨hne (x,y) hxy, Or.inl hxy⟩
      · rcases h with ⟨rfl, rfl⟩
        exact ⟨Ne.symm (hne (x,y) hxy), Or.inr hxy⟩

theorem edgeGraph_edgecard [Fintype α] [DecidableEq α] (es : List (α × α))
    [Fintype (edgeGraph es).edgeSet] (hne : ∀ e ∈ es, e.1 ≠ e.2)
    (hnd : (es.map (fun e => s(e.1, e.2))).Nodup) :
    (edgeGraph es).edgeFinset.card = es.length := by
  rw [edgeGraph_edgeFinset es hne, List.toFinset_card_of_nodup hnd, List.length_map]

/-- The literal 12-edge, nine-vertex `K_(1,2) □ P_3` lock interface.
Indices 0,1,2 are its central row. In particular, index 1 is the MIDDLE. -/
def LockCertificate (F : SimpleGraph α) (s : Fin 9 → α) : Prop :=
  Function.Injective s ∧
  F.Adj (s 0) (s 1) ∧ F.Adj (s 1) (s 2) ∧
  F.Adj (s 3) (s 4) ∧ F.Adj (s 4) (s 5) ∧
  F.Adj (s 6) (s 7) ∧ F.Adj (s 7) (s 8) ∧
  F.Adj (s 0) (s 3) ∧ F.Adj (s 1) (s 4) ∧ F.Adj (s 2) (s 5) ∧
  F.Adj (s 0) (s 6) ∧ F.Adj (s 1) (s 7) ∧ F.Adj (s 2) (s 8)

instance [DecidableEq α] (F : SimpleGraph α) [DecidableRel F.Adj] (s : Fin 9 → α) :
    Decidable (LockCertificate F s) := by unfold LockCertificate; infer_instance

/-- A symmetric numeric key used only for linear-time edge-list certificates. -/
def edgeCode {n : ℕ} : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun a b => min a.val b.val * n + max a.val b.val,
    by intro a b; simp only [min_comm, max_comm]⟩

/-- Adjacent strict comparisons suffice for nodup; no quadratic enumeration. -/
theorem edge_nodup_of_chain {n : ℕ} (es : List (Fin n × Fin n))
    (h : ((es.map (fun e => s(e.1, e.2))).map edgeCode).IsChain (· < ·)) :
    (es.map (fun e => s(e.1, e.2))).Nodup := by
  apply List.Nodup.of_map edgeCode
  have hp := List.isChain_iff_pairwise.mp h
  exact hp.imp (fun hab => Nat.ne_of_lt hab)

/-- Flatten a directed adjacency table in the canonical finite vertex order. -/
def enumerateEdges {n : ℕ} (out : Fin n → List (Fin n)) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun a => (out a).map (fun b => (a,b)))

theorem mem_enumerateEdges {n : ℕ} (out : Fin n → List (Fin n)) (a b : Fin n) :
    (a,b) ∈ enumerateEdges out ↔ b ∈ out a := by
  simp only [enumerateEdges, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, y, hy, he⟩
    cases he
    exact hy
  · intro h
    exact ⟨a, b, h, rfl⟩

/-- The faster adjacency decision is justified by exact equality of edge lists. -/
theorem edgeGraph_adj_table {n : ℕ} (es : List (Fin n × Fin n))
    (out : Fin n → List (Fin n)) (h : es = enumerateEdges out) (a b : Fin n) :
    (edgeGraph es).Adj a b ↔ a ≠ b ∧ (b ∈ out a ∨ a ∈ out b) := by
  change (a ≠ b ∧ ((a,b) ∈ es ∨ (b,a) ∈ es)) ↔ _
  rw [h, mem_enumerateEdges, mem_enumerateEdges]

end Finite713
