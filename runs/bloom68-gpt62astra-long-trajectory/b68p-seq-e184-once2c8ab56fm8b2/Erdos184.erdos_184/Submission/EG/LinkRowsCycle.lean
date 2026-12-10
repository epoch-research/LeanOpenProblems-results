import Submission.EG.LinkRowsGaps

/-! A marked row gives a vertex-simple cycle: the original path edges together
with two spokes per gap. -/

namespace EG.LinkRows

def unionMap {α : Type*} (s : α → Edges) (l : List α) : Edges := (l.map s).foldr (· ∪ ·) ∅

@[simp] theorem unionMap_nil {α : Type*} (s : α → Edges) : unionMap s [] = ∅ := rfl
@[simp] theorem unionMap_cons {α : Type*} (s : α → Edges) (a : α) (l : List α) :
    unionMap s (a :: l) = s a ∪ unionMap s l := rfl

theorem mem_unionMap {α : Type*} {s : α → Edges} {l : List α} {e : Edge} :
    e ∈ unionMap s l ↔ ∃ a ∈ l, e ∈ s a := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem unionMap_append {α : Type*} (s : α → Edges) (l k : List α) :
    unionMap s (l ++ k) = unionMap s l ∪ unionMap s k := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih, Finset.union_assoc]

abbrev inner (r : Row) := unionMap edgesOf r

def spokePair (b : Mark) : Edges := {edge (src b.1) b.2, edge (dst b.1) b.2}
abbrev wires (D : List Mark) := unionMap spokePair D

def word (D : List Mark) : List ℕ := D.flatMap fun b => b.1.1 ++ [b.2]

private theorem word_cons (b : Mark) (D : List Mark) : word (b :: D) = b.1.1 ++ b.2 :: word D := by
  simp [word, List.append_assoc]

private theorem word_perm (D : List Mark) :
    (word D).Perm ((D.map (fun b => b.1.1)).flatten ++ D.map Prod.snd) := by
  induction D with
  | nil => rfl
  | cons b D ih =>
    simp only [word_cons, List.map_cons, List.flatten_cons, List.append_assoc]
    exact ((ih.cons b.2).trans List.perm_middle.symm).append_left b.1.1

private theorem edges_prefix (p : List ℕ) (hn : p ≠ []) (c : ℕ) (w : List ℕ) :
    edgesOf (p ++ c :: w) = edgesOf p ∪ insert (edge (p.getLastD 0) c) (edgesOf (c :: w)) := by
  match p with
  | [] => contradiction
  | [x] => simp [edgesOf]
  | x :: y :: t =>
    change insert (edge x y) (edgesOf ((y :: t) ++ c :: w)) =
      insert (edge x y) (edgesOf (y :: t)) ∪ _
    rw [edges_prefix (y :: t) (by simp), Finset.insert_union]
    rfl

private theorem edges_cons (c : ℕ) (w : List ℕ) (hn : w ≠ []) :
    edgesOf (c :: w) = insert (edge c (w.headD 0)) (edgesOf w) := by
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hn
  rfl

/-- For a linear run, append the head of its designated closing path. This
supplies the second spoke even for the last marked gap. -/
private theorem run_edges (r : Row) (z : List ℕ) (D : List Mark)
    (hD : D.map Prod.fst = gaps r z) (hn : ∀ p ∈ r, p ≠ []) :
    (word D ++ [z.headD 0]).headD 0 = (r.headD z).headD 0 ∧
    edgesOf (word D ++ [z.headD 0]) = inner r ∪ wires D := by
  induction r generalizing D with
  | nil =>
    have : D = [] := List.map_eq_nil_iff.mp hD
    subst D
    exact ⟨rfl, by simp [word, edgesOf, inner, wires]⟩
  | cons p r ih =>
    cases D with
    | nil => simp [gaps] at hD
    | cons b D =>
      obtain ⟨hb,ht⟩ := List.cons.inj hD
      rcases b with ⟨g,c⟩
      change g = (p,r.headD z) at hb
      subst g
      obtain ⟨hs,he⟩ := ih D ht fun q hq => hn q (List.mem_cons_of_mem p hq)
      have hp := hn p List.mem_cons_self
      let w := word D ++ [z.headD 0]
      have hw : word (((p, r.headD z), c) :: D) ++ [z.headD 0] = p ++ c :: w := by
        simp only [word_cons, List.append_assoc, List.cons_append, w]
      rw [hw]
      constructor
      · obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hp
        rfl
      · rw [edges_prefix p hp c w, edges_cons c w (by simp [w]),
          show w.headD 0 = (r.headD z).headD 0 from hs, show edgesOf w = _ from he,
          edge_comm c ((r.headD z).headD 0)]
        ext e
        simp only [inner, wires, unionMap_cons, spokePair, src, dst, Finset.mem_union,
          Finset.mem_insert, Finset.mem_singleton]
        tauto

/-- Spokes have an oriented description because their two ends live in separate sets. -/
def Port (T U : Finset ℕ) (P : ℕ → ℕ → Prop) (e : Edge) : Prop :=
  ∃ x ∈ T, ∃ c ∈ U, e = edge x c ∧ P x c

private theorem wires_ok {D : List Mark} {T U : Finset ℕ} {E : Edges} {used : ℕ → List ℕ}
    (hf : ∀ b ∈ D, Fresh U E used b)
    (hT : ∀ b ∈ D, src b.1 ∈ T ∧ dst b.1 ∈ T) : ∀ e ∈ wires D,
    e ∈ E ∧ Port T U (fun x c => c ∈ ledger D x ∧ c ∉ used x) e := by
  intro e he
  obtain ⟨b,hb,h⟩ := mem_unionMap.mp he
  have hF := hf b hb
  have hT' := hT b hb
  rcases Finset.mem_insert.mp h with rfl | ht
  · exact ⟨hF.leftEdge, _, hT'.1, _, hF.center, rfl, mem_ledger hb (.inl rfl), hF.leftNew⟩
  · obtain rfl := Finset.mem_singleton.mp ht
    exact ⟨hF.rightEdge, _, hT'.2, _, hF.center, rfl, mem_ledger hb (.inr rfl), hF.rightNew⟩

private theorem piece_of_marks {D : List Mark} {p : List ℕ} {r : Row} {T U : Finset ℕ}
    (hD : D.map Prod.fst = gaps (p :: r) p) (hc : (D.map Prod.snd).Nodup)
    (hu : ∀ b ∈ D, b.2 ∈ U) (htu : Disjoint T U) (hn : (p :: r).flatten.Nodup)
    (hp : ∀ q ∈ p :: r, 2 ≤ q.length ∧ q.toFinset ⊆ T) : IsPiece (inner (p :: r) ∪ wires D) := by
  have hpath : D.map (fun b => b.1.1) = p :: r := by
    simpa only [List.map_map, Function.comp_def, paths_gaps] using congrArg (List.map Prod.fst) hD
  have hperm := word_perm D
  rw [hpath] at hperm
  have hnodup : (word D).Nodup := by
    apply hperm.nodup_iff.mpr <| List.nodup_append'.mpr ⟨hn,hc,?_⟩
    intro x hx hx'
    obtain ⟨q,hq,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx'
    exact Finset.disjoint_left.mp htu ((hp _ hq).2 (List.mem_toFinset.mpr hx)) (hu _ hb)
  have hlen : 3 ≤ (word D).length := by
    have hw := hperm.length_eq
    have hl : D.length = (p :: r).length := by simpa using congrArg List.length hD
    have hh := (hp p List.mem_cons_self).1
    simp only [List.flatten_cons, List.length_append, List.length_map] at hw
    simp only [List.length_cons] at hl
    omega
  obtain ⟨hs,he⟩ := run_edges (p :: r) p D hD (fun q hq => by
    have := (hp q hq).1; rintro rfl; simp at this)
  obtain ⟨a,l,hw⟩ := List.exists_cons_of_ne_nil (show word D ≠ [] by rintro h; simp [h] at hlen)
  rw [hw] at hnodup hs he hlen
  change a = p.headD 0 at hs
  exact .inr ⟨a,l,hnodup,by simp at hlen; omega, by simpa only [← hs] using he.symm⟩

/-- The new spokes are certified both by the row's own ledger and by their
absence from the old one. -/
structure Filling (r : Row) (T U : Finset ℕ) (E : Edges) (old : ℕ → List ℕ)
    (S : Edges) (use : ℕ → List ℕ) : Prop where
  piece : IsPiece (inner r ∪ S)
  load : ∀ x, (use x).length = (r.flatMap endsList).count x
  spokes : ∀ e ∈ S, e ∈ E ∧ Port T U (fun x c => c ∈ use x ∧ c ∉ old x) e

theorem fill_row {r : Row} {T U : Finset ℕ} {f : ℕ → ℕ} {E : Edges} {m d L : ℕ}
    (hv : r ≠ [] ∧ r.flatten.Nodup ∧ Joined f r ∧ r.length ≤ m ∧
      ∀ p ∈ r, 2 ≤ p.length ∧ p.toFinset ⊆ T)
    (htu : Disjoint T U) (hc : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → f x = f y → L ≤ (nbr U E x ∩ nbr U E y).card)
    (hsize : m + 2*d < L) (old : ℕ → List ℕ) (ho : ∀ x, (old x).length ≤ d) :
    ∃ S use, Filling r T U E old S use := by
  obtain ⟨hr,hn,hj,hlen,hp⟩ := hv
  obtain ⟨p,r,rfl⟩ := List.exists_cons_of_ne_nil hr
  have hg := valid_gaps hn hj hp
  obtain ⟨D,hD,hd,hf⟩ := mark_gaps (G := gaps (p :: r) p) (by simpa using hlen) ho (fun g h => by
    obtain ⟨hx,hy,hne,he⟩ := hg _ h
    exact hc _ hx _ hy hne he) hsize
  refine ⟨wires D, ledger D, piece_of_marks hD hd (fun b hb => (hf b hb).center) htu hn hp,
    ledger_count hD (fun q hq => by have := (hp q hq).1; rintro rfl; simp at this), wires_ok hf ?_⟩
  intro b hb
  have h := hg b.1 (hD ▸ List.mem_map_of_mem (f := Prod.fst) hb)
  exact ⟨h.1, h.2.1⟩

end EG.LinkRows
