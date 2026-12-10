import Submission.RouteStepWalk

/-! Turn a simple vertex cycle and optional extra red edges into a spending
certificate.  A cycle uses at most two spokes at every vertex: zip its vertex
list with the list shifted by one to find the predecessor and successor. -/
namespace EG.Route
open Finset
open scoped Classical

def cycleEdges (a : ℕ) (l : List ℕ) : Edges := (links ((a :: l) ++ [a])).toFinset

def TwoNeighbors (A : Edges) : Prop :=
  ∀ x : ℕ, ∃ u v : ℕ, ∀ y, s(x,y) ∈ A → y ∈ ({u,v} : Finset ℕ)

private theorem links_zip (a z : ℕ) (t : List ℕ) :
    links ((a :: t) ++ [z]) = ((a :: t).zip (t ++ [z])).map ends := by
  induction t generalizing a with
  | nil => rfl
  | cons b t ih => exact congrArg (s(a,b) :: ·) (ih b)

private theorem zip_unique (x : ℕ) (u v : List ℕ) (hn : u.Nodup) :
    ∃ b, ∀ y, (x,y) ∈ u.zip v → y = b := by
  induction u generalizing v with
  | nil => exact ⟨0, by simp⟩
  | cons a t ih =>
    cases v with
    | nil => exact ⟨0, by simp⟩
    | cons b vs =>
      obtain ⟨hf, ht⟩ := List.nodup_cons.mp hn
      by_cases eq : x = a
      · subst x
        refine ⟨b, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with he | hm
        · exact (Prod.mk.inj he).2
        · exact False.elim (hf (List.of_mem_zip hm).1)
      · obtain ⟨v, hv⟩ := ih vs ht
        refine ⟨v, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with he | hm
        · exact False.elim (eq (Prod.mk.inj he).1)
        · exact hv y hm

theorem cycle_two {a : ℕ} {l : List ℕ} (hn : (a :: l).Nodup) : TwoNeighbors (cycleEdges a l) := by
  have hs : (l ++ [a]).Nodup := List.nodup_append_comm.mpr (show ([a] ++ l).Nodup from hn)
  intro x
  obtain ⟨u, hu⟩ := zip_unique x (a :: l) (l ++ [a]) hn
  obtain ⟨v, hv⟩ := zip_unique x (l ++ [a]) (a :: l) hs
  refine ⟨u, v, fun y hy => ?_⟩
  rw [cycleEdges, List.mem_toFinset, links_zip] at hy
  obtain ⟨⟨i,j⟩, hm, he⟩ := List.mem_map.mp hy
  change s(i,j) = s(x,y) at he
  rcases Sym2.eq_iff.mp he with ⟨hi,hj⟩ | ⟨hi,hj⟩
  · exact mem_insert.mpr (Or.inl (hu y (by simpa [hi,hj] using hm)))
  · have hswap : (j,i) ∈ (l ++ [a]).zip (a :: l) := by
      rw [← List.zip_swap]; exact List.mem_map.mpr ⟨(i,j), hm, rfl⟩
    exact mem_insert.mpr (Or.inr (mem_singleton.mpr (hv y (by simpa [hi,hj] using hswap))))

private theorem mem_of_link {v : ℕ} {e : Sym2 ℕ} : ∀ (l : List ℕ), e ∈ links l → v ∈ e → v ∈ l
  | [], h, _ => by simp [links] at h
  | [_], h, _ => by simp [links] at h
  | a :: b :: t, h, hv => by
    rcases List.mem_cons.mp h with rfl | ht
    · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    · exact List.mem_cons_of_mem _ (mem_of_link (b :: t) ht hv)

theorem mem_of_cycle {a v : ℕ} {l : List ℕ} {e : Sym2 ℕ} (he : e ∈ cycleEdges a l) (hv : v ∈ e) :
    v ∈ a :: l := by
  have h := mem_of_link ((a :: l) ++ [a]) (List.mem_toFinset.mp he) hv
  simpa [List.mem_cons, or_assoc, or_comm, or_left_comm] using h

/-- A union of paid edges: `A` has degree at most two and consists of legal
edges, while `R` contains only edges of the retired rods. -/
def Bought (Q : Finset Rod) (opts : ℕ → Finset ℕ) (k : ℕ) : Prop :=
  ∃ A R : Edges, TwoNeighbors A ∧ (∀ e ∈ A, Legal Q opts e) ∧ R ⊆ rodEdges Q ∧
    rodEdges Q ⊆ R ∪ A ∧ Pay (R ∪ A) k

def Charge (P Q : Finset Rod) (d : ℕ → ℕ) (opts : ℕ → Finset ℕ) (j k : ℕ) : Prop :=
  (k = 1 ∧ j ≤ 48 * Q.card) ∨
    (k ≤ 3 ∧ ∃ x, (∃ p ∈ Q, x ∈ p.tips) ∧ ∃ S ⊆ opts x, d x ≤ 4*S.card ∧
       ∀ p ∈ P \ Q, ∀ z ∈ p.tips, Disjoint S (opts z))

theorem Bought.step {P Q : Finset Rod} {d : ℕ → ℕ} {opts : ℕ → Finset ℕ} {j k : ℕ}
    (h : Bought Q opts k) (hs : Q ⊆ P) (hn : Q.Nonempty) (hc : Charge P Q d opts j k) :
    Nonempty (Step P d opts j) := by
  classical
  obtain ⟨A, R, hdeg, huse, hred, hcov, hpay⟩ := h
  let spend (x : ℕ) := (opts x).filter fun y => (∃ p ∈ Q, x ∈ p.tips) ∧ s(x,y) ∈ A
  refine ⟨{ Q := Q, sub := hs, nonempty := hn, spend := spend, F := R ∪ A, k := k,
            paid := hpay, charge := hc, covers := hcov, spend_sub := fun x => filter_subset ..,
            spend_le := ?_, spend_at := ?_, uses := ?_ }⟩
  · intro x
    obtain ⟨u,v, h⟩ := hdeg x
    exact (card_le_card (show spend x ⊆ {u,v} from fun y hy => h y (mem_filter.mp hy).2.2)).trans card_le_two
  · rintro x ⟨y, hy⟩
    exact (mem_filter.mp hy).2.1
  · intro e he
    rcases mem_union.mp he with he | he
    · exact Or.inl (hred he)
    rcases huse e he with hr | ⟨x, y, htip, hy, rfl⟩
    · exact Or.inl hr
    · exact Or.inr ⟨x, y, mem_filter.mpr ⟨hy, htip, he⟩, rfl⟩

theorem payRod {p : Rod} (hs : p.a ≠ p.b ∧ p.b ≠ p.c ∧ p.a ≠ p.c) : Pay p.edges 2 := by
  have hne : s(p.a,p.b) ≠ s(p.c,p.b) := by simp [hs.2.2, hs.1]
  exact Pay.add (Finset.disjoint_singleton.mpr hne) (Pay.edge _ _ hs.1) (Pay.edge _ _ hs.2.1.symm)

theorem buy_one {P : Finset Rod} {opts : ℕ → Finset ℕ} (g : Geometry P opts) {r : Piece}
    (hr : r.rod ∈ P) : Bought {r.rod} opts 2 := by
  refine ⟨∅, r.rod.edges, ?_, by simp, ?_, ?_, ?_⟩
  · exact fun _ => ⟨0, 0, by simp⟩
  · simp [rodEdges]
  · simp [rodEdges]
  · simpa using payRod (g.shape _ hr)

end EG.Route
