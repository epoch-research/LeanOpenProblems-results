import FormalConjecturesUtil

/-! # Edge-rooted generation of finite trees by swing and two-piece gluing -/

open SimpleGraph Finset
namespace Erdos548.EdgeInduction
variable {V : Type*} [DecidableEq V] (G : SimpleGraph V)

/-- Relative connectedness expressed by cuts. -/
private def Linked (S : Finset V) : Prop :=
  ∀ (P : V → Prop), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → (P x ↔ P y)) →
    ∀ x ∈ S, ∀ y ∈ S, P x ↔ P y

private theorem linked_sep {S A B : Finset V} {u w : V}
    (h : Linked G S) (hu : u ∈ A) (_hw : w ∈ B) (hAB : Disjoint A B)
    (hS : S = A ∪ B)
    (hcross : ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = w) :
    Linked G A := by
  classical
  intro P hp x hx y hy
  have dis := Finset.disjoint_left.mp hAB
  have excl {t : V} (ht : t ∈ B) : t ∉ A := fun htA ↦ dis htA ht
  let P' : V → Prop := fun z ↦ if z ∈ A then P z else P u
  have h' : ∀ i ∈ S, ∀ j ∈ S, G.Adj i j → (P' i ↔ P' j) := by
    intro i hi j hj hij
    rw [hS, mem_union] at hi hj
    rcases hi with hi|hi <;> rcases hj with hj|hj
    · simpa [P',hi,hj] using hp _ hi _ hj hij
    · have e := (hcross i hi j hj hij).1
      simp only [P',if_neg (excl hj),e,if_pos hu]
    · have e := (hcross j hj i hi hij.symm).1
      simp only [P',if_neg (excl hi),e,if_pos hu]
    · simp only [P',if_neg (excl hi),if_neg (excl hj)]
  simpa [P',hx,hy] using h P' h' x (hS ▸ mem_union_left _ hx) y (hS ▸ mem_union_left _ hy)

private theorem linked_add {A : Finset V} {x z : V} (hA : Linked G A) (hz : z ∈ A)
    (had : G.Adj x z) : Linked G (insert x A) := by
  intro P h i hi j hj
  have h' : ∀ u ∈ A, P u ↔ P z := fun u hu ↦ hA P (fun a ha b hb ↦ h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)) u hu z hz
  have hx : P x ↔ P z := h x (mem_insert_self ..) z (mem_insert_of_mem hz) had
  rw [mem_insert] at hi hj
  rcases hi with rfl|hi <;> rcases hj with rfl|hj
  · rfl
  · exact hx.trans (h' _ hj).symm
  · exact (h' _ hi).trans hx.symm
  · exact (h' _ hi).trans (h' _ hj).symm

private theorem sides {S : Finset V} (hacyc : G.IsAcyclic) {u w : V} (hu : u∈S) (hw : w∈S)
    (huw : G.Adj u w) : ∃ A B : Finset V, S = A∪B ∧ Disjoint A B ∧ u∈A ∧ w∈B ∧
    ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → x = u ∧ y = w := by
  classical
  let H := G.deleteEdges {s(u,w)}
  let B := S.filter fun x ↦ H.Reachable w x
  let A := S \ B
  have hnot : ¬ H.Reachable w u := fun h ↦ ((isAcyclic_iff_forall_adj_isBridge.mp hacyc huw) : ¬H.Reachable u w) h.symm
  have huB : u∉B := fun h ↦ hnot (mem_filter.mp h).2
  have hwB : w∈B := mem_filter.mpr ⟨hw,.rfl⟩
  refine ⟨A,B,(sdiff_union_of_subset <| filter_subset ..).symm,disjoint_sdiff.symm,mem_sdiff.mpr ⟨hu,huB⟩,hwB,?_⟩
  intro x hx y hy hxy
  have hne : s(x,y) = s(u,w) := by
    by_contra hn
    have had : H.Adj x y := deleteEdges_adj.mpr ⟨hxy,by simpa using hn⟩
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,(mem_filter.mp hy).2.trans had.symm.reachable⟩)
  rw [Sym2.eq_iff] at hne
  rcases hne with h|⟨-,rfl⟩
  · exact h
  · exact (huB hy).elim

variable {G}
/-- `P S a b` pertains to the induced guest on `S` rooted at the ordered edge `ab`.
A swing from `w,a` inserts the vertex `b` adjacent only to `a`, and re-anchors at `a,b`.
The join pieces meet exactly at the anchor edge, with no edge between their exclusive parts. -/
structure Rules (G : SimpleGraph V) (P : Finset V → V → V → Prop) : Prop where
  base : ∀ a b, G.Adj a b → P {a,b} a b
  flip : ∀ {S a b}, a ∈ S → b ∈ S → G.Adj a b → P S a b → P S b a
  swing : ∀ {S w a b}, w ∈ S → a ∈ S → b ∉ S → G.Adj w a → G.Adj a b →
    (∀ z ∈ S, G.Adj b z → z = a) → P S w a → P (insert b S) a b
  join : ∀ {A B a b}, a ∈ A → b ∈ A → a ∈ B → b ∈ B → G.Adj a b →
    A ∩ B = {a,b} → (∀ x ∈ A, x ∉ B → ∀ y ∈ B, y ∉ A → ¬G.Adj x y) →
    P A a b → P B a b → P (A ∪ B) a b

private theorem go {P : Finset V → V → V → Prop} (hr : Rules G P) (hac : G.IsAcyclic)
    (S : Finset V) (hc : Linked G S) (a b : V) (ha : a ∈ S) (hb : b ∈ S) (hab : G.Adj a b) :
    P S a b := by
  classical
  suffices main : ∀ n, ∀ S : Finset V, S.card = n → Linked G S →
      ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → P S a b from main _ _ rfl hc _ ha _ hb hab
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hn hc a ha b hb hab
    have step {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
        (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) : P S u v := by
      obtain ⟨A,B,hS,dis,huA,hwB,cross⟩ := sides G hac hu hw huw
      have hdis := Finset.disjoint_left.mp dis
      have hvA : v ∈ A := by
        rcases mem_union.mp (hS ▸ hv) with h|h
        · exact h
        · exact (hvw (cross u huA v h huv).2).elim
      have hA := linked_sep G hc huA hwB dis hS cross
      have hB := linked_sep G hc hwB huA dis.symm (hS.trans <| union_comm _ _) fun x hx y hy h ↦
        ⟨(cross y hy x hx h.symm).2, (cross y hy x hx h.symm).1⟩
      let C := insert u B
      have hC : Linked G C := linked_add G hB hwB huw
      have uC : u ∈ C := mem_insert_self ..
      have wC : w ∈ C := mem_insert_of_mem hwB
      have vC : v ∉ C := by simpa [C,huv.ne.symm] using (hdis hvA)
      have hAS : A ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨hS ▸ subset_union_left,?_⟩
        exact fun h ↦ hdis (h ▸ hw) hwB
      have hCS : C ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨insert_subset hu (hS ▸ subset_union_right),?_⟩
        exact fun h ↦ vC (h ▸ hv)
      have pA : P A u v := ih _ (hn ▸ card_lt_card hAS) _ rfl hA _ huA _ hvA huv
      have pC : P C w u := ih _ (hn ▸ card_lt_card hCS) _ rfl hC _ wC _ uC huw.symm
      have pD := hr.swing wC uC vC huw.symm huv (by
        intro z hz hvz
        rcases mem_insert.mp hz with h|h
        · exact h
        · exact (huv.ne (cross v hvA z h hvz).1.symm).elim) pC
      let D := insert v C
      have hAD : A ∩ D = {u,v} := by
        ext x
        simp only [D,C,mem_inter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨h,h'|h'|h'⟩
          · exact Or.inr h'
          · exact Or.inl h'
          · exact (hdis h h').elim
        · rintro (rfl|rfl) <;> simp [huA,hvA]
      have eS : A∪D = S := by
        rw [hS]; ext x; simp [D,C]; grind
      rw [←eS]; apply hr.join huA hvA (show u ∈ D from mem_insert_of_mem uC) (mem_insert_self ..) huv hAD _ pA pD
      intro x hx hx' y hy hy' hxy
      have hyB : y ∈ B := by
        rcases mem_insert.mp hy with rfl|hy
        · contradiction
        · rcases mem_insert.mp hy with rfl|hy <;> tauto
      have eq := (cross x hx y hyB hxy).1
      subst x; exact hx' (mem_insert_of_mem uC)
    by_cases he : ∃ w ∈ S, w ≠ b ∧ G.Adj a w
    · obtain ⟨w,hw,hn',had⟩ := he
      exact step ha hb hw hab had hn'.symm
    by_cases he' : ∃ w ∈ S, w ≠ a ∧ G.Adj b w
    · obtain ⟨w,hw,hn',had⟩ := he'
      exact hr.flip hb ha hab.symm (step hb ha hw hab.symm had hn'.symm)
    have eqS : S = {a,b} := by
      ext x
      constructor
      · intro hx
        have hconst := hc (fun z ↦ z = a ∨ z = b) (by
          intro y hy z hz hyz
          constructor
          · rintro (rfl|rfl)
            · exact Or.inr (by_contra fun hn ↦ he ⟨z,hz,hn,hyz⟩)
            · exact Or.inl (by_contra fun hn ↦ he' ⟨z,hz,hn,hyz⟩)
          · rintro (rfl|rfl)
            · exact Or.inr (by_contra fun hn ↦ he ⟨y,hy,hn,hyz.symm⟩)
            · exact Or.inl (by_contra fun hn ↦ he' ⟨y,hy,hn,hyz.symm⟩)) a ha x hx
        simpa using hconst.mp (Or.inl rfl)
      · simp only [mem_insert,mem_singleton]; rintro (rfl|rfl) <;> assumption
    rw [eqS]; exact hr.base _ _ hab

/-- Every oriented edge of a finite tree generates the full tree under the above rules. -/
theorem generate [Fintype V] {P : Finset V → V → V → Prop} (hG : G.IsTree) (h : Rules G P)
    (a b : V) (hab : G.Adj a b) : P univ a b := by
  apply go h hG.isAcyclic univ _ a b (mem_univ _) (mem_univ _) hab
  intro Q hQ x _ y _
  obtain ⟨w⟩ := hG.connected x y
  induction w with
  | nil => rfl
  | cons had w ih => exact (hQ _ (mem_univ _) _ (mem_univ _) had).trans (ih (mem_univ _) (mem_univ _))

end Erdos548.EdgeInduction
