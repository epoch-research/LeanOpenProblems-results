import Submission.EG.InteriorGraphs
import Submission.EG.PathPartitionBasic

/-! List calculus for attaching at most one fresh vertex at each end. -/
namespace EG.Interior

lemma first_spec {p : List ℕ} (h : p ≠ []) : p.head? = some (first p) := by
  simp [first, List.head?_eq_some_head h]

lemma last_spec {p : List ℕ} (h : p ≠ []) : p.getLast? = some (last p) := by
  simp [last, List.getLast?_eq_some_getLast h]

def padded (a : Option ℕ) (p : List ℕ) (b : Option ℕ) := a.toList ++ p ++ b.toList

lemma padded_first (a b : Option ℕ) {p : List ℕ} (hp : p ≠ []) :
    first (padded a p b) = a.getD (first p) := by
  cases a <;> simp [padded, first, List.head?_eq_some_head hp]

lemma padded_last (a b : Option ℕ) {p : List ℕ} (hp : p ≠ []) :
    last (padded a p b) = b.getD (last p) := by
  cases b <;> simp [padded, last, List.getLast?_eq_some_getLast hp]

lemma padded_nodup {p : List ℕ} {a b : Option ℕ} (hp : p.Nodup)
    (ha : ∀ x, a = some x → x ∉ p) (hb : ∀ x, b = some x → x ∉ p)
    (hab : ∀ x, a = some x → b ≠ some x) : (padded a p b).Nodup := by
  have one (o : Option ℕ) : o.toList.Nodup := by cases o <;> simp
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨one a,hp,?_⟩,one b,?_⟩
  · intro x hx y hy he; subst y
    exact ha x (Option.mem_toList.mp hx) hy
  · intro x hx y hy he; subst y; rw [Option.mem_toList] at hy
    rcases List.mem_append.mp hx with hx | hx
    · exact hab x (Option.mem_toList.mp hx) hy
    · exact hb x hy hx

/-- Edges incident to the optional new terminal. -/
def padEdge (z : ℕ) (o : Option ℕ) : Edges ℕ := (o.toList.map fun x => s(z,x)).toFinset

lemma mem_padEdge {z : ℕ} {o : Option ℕ} {e : Sym2 ℕ} :
    e ∈ padEdge z o ↔ ∃ x, o = some x ∧ s(z,x) = e := by simp [padEdge]

private lemma front_edges (a : Option ℕ) {p : List ℕ} (hp : p ≠ []) :
    pathEdges (a.toList ++ p) = pathEdges p ∪ padEdge (first p) a := by
  cases a with
  | none => simp [padEdge]
  | some x =>
    cases p with
    | nil => contradiction
    | cons z p => simp [padEdge, first, pathEdges, Sym2.eq_swap (a := x) (b := z)]

private lemma back_edges (b : Option ℕ) {p : List ℕ} (hp : p ≠ []) :
    pathEdges (p ++ b.toList) = pathEdges p ∪ padEdge (last p) b := by
  cases b with
  | none => simp [padEdge]
  | some x =>
    obtain ⟨r,he⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast hp)
    generalize p.getLast hp = z at he
    subst p
    simpa [padEdge, last, List.append_assoc] using
      congrArg Multiset.toFinset (PathPartition.links_concat r z x)

lemma padded_edges (a b : Option ℕ) {p : List ℕ} (hp : p ≠ []) :
    pathEdges (padded a p b) = pathEdges p ∪ padEdge (first p) a ∪ padEdge (last p) b := by
  have hn : a.toList ++ p ≠ [] := by simp [hp]
  have hl : last (a.toList ++ p) = last p := by simp [last,List.getLast?_eq_some_getLast hp]
  rw [padded, back_edges b hn, hl, front_edges a hp]

end EG.Interior
