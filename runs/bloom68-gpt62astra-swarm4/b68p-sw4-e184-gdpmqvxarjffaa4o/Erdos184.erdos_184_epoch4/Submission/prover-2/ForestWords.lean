import Submission.PathFlip

/-! # A path-word decomposition for forests

Removing a leaf frees one edge, which we splice onto a path ending at its neighbor.
If the splice uses the neighbor's last end, a singleton word supplies two new ends there.
-/

namespace EGPath
open SimpleGraph

variable {V : Type*}

/-- A nonempty finite forest has a vertex with at most one neighbor. -/
private theorem forest_low [Fintype V] [Nonempty V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ v : V, ∀ a b, G.Adj v a → G.Adj v b → a = b := by
  classical
  rcases subsingleton_or_nontrivial V with h | h
  · exact ⟨Classical.arbitrary _, fun _ _ _ _ ↦ Subsingleton.elim _ _⟩
  obtain ⟨T, hGT, _, hT⟩ := connected_top.exists_isTree_le_of_le_of_isAcyclic le_top hG
  obtain ⟨v, hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨w, _, hw⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  exact ⟨v, fun a b ha hb ↦ (hw a (hGT ha)).trans (hw b (hGT hb)).symm⟩

private theorem active_low (G : SimpleGraph V) (hG : G.IsAcyclic) {S : Finset V} (hS : S.Nonempty) :
    ∃ v ∈ S, ∀ a ∈ S, ∀ b ∈ S, G.Adj v a → G.Adj v b → a = b := by
  classical
  let : Nonempty S := ⟨⟨hS.choose, hS.choose_spec⟩⟩
  obtain ⟨v, hv⟩ := forest_low _ (hG.induce (S : Set V))
  exact ⟨v.val, v.property, fun a ha b hb hva hvb ↦
    congrArg Subtype.val (hv ⟨a, ha⟩ ⟨b, hb⟩ hva hvb)⟩

open scoped Classical in
private noncomputable def activeEdges [Fintype V] (G : SimpleGraph V) (S : Finset V) :
    Finset (Sym2 V) := G.edgeFinset ∩ S.sym2

private theorem mem_activeEdges [Fintype V] {G : SimpleGraph V} {S : Finset V} {a b : V} :
    s(a,b) ∈ activeEdges G S ↔ G.Adj a b ∧ a ∈ S ∧ b ∈ S := by
  classical
  simp [activeEdges]

open scoped Classical in
private theorem erase_isolate_edges [Fintype V] {G : SimpleGraph V} {S : Finset V} {v : V}
    (h : ∀ w ∈ S, ¬ G.Adj v w) : activeEdges G (S.erase v) = activeEdges G S := by
  ext e
  induction e using Sym2.ind with | h a b =>
    simp only [mem_activeEdges, Finset.mem_erase]
    constructor
    · rintro ⟨hab, ⟨_, ha⟩, _, hb⟩; exact ⟨hab, ha, hb⟩
    · rintro ⟨hab, ha, hb⟩
      exact ⟨hab, ⟨fun e ↦ h b hb (e ▸ hab), ha⟩, fun e ↦ h a ha (e ▸ hab.symm), hb⟩

open scoped Classical in
private theorem erase_leaf_edges [Fintype V] {G : SimpleGraph V} {S : Finset V} {v w : V}
    (hv : v ∈ S) (hw : w ∈ S) (hvw : G.Adj v w) (hu : ∀ a ∈ S, G.Adj v a → a = w) :
    {s(v,w)} + (activeEdges G (S.erase v)).val = (activeEdges G S).val := by
  have H : activeEdges G S = insert s(v,w) (activeEdges G (S.erase v)) := by
    ext e
    induction e using Sym2.ind with | h a b =>
      simp only [mem_activeEdges, Finset.mem_insert, Finset.mem_erase, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, ha, hb⟩
        by_cases hav : a = v
        · subst a; exact Or.inl (Or.inl ⟨rfl, hu b hb hab⟩)
        by_cases hbv : b = v
        · subst b; exact Or.inl (Or.inr ⟨hu a ha hab.symm, rfl⟩)
        exact Or.inr ⟨hab, ⟨hav, ha⟩, hbv, hb⟩
      · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨hab, ⟨_, ha⟩, _, hb⟩)
        · exact ⟨hvw, hv, hw⟩
        · exact ⟨hvw.symm, hw, hv⟩
        · exact ⟨hab, ha, hb⟩
  have hfresh : s(v,w) ∉ activeEdges G (S.erase v) := by simp [mem_activeEdges]
  rw [H, Finset.insert_val_of_notMem hfresh, Multiset.singleton_add]

/-- The exact change contributed by a single replaced summand also holds for the total. -/
private theorem sum_replace {I B M : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid M]
    (f : B → M) (p : I → B) (i : I) (r : B) (a b : M) (hr : f r + a = f (p i) + b) :
    (∑ j, f (Function.update p i r j)) + a = (∑ j, f (p j)) + b := by
  have he : (∑ j ∈ Finset.univ.erase i, f (Function.update p i r j)) =
      ∑ j ∈ Finset.univ.erase i, f (p j) :=
    Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [← Finset.sum_erase_add _ (fun j ↦ f (Function.update p i r j)) (Finset.mem_univ i),
    ← Finset.sum_erase_add _ (fun j ↦ f (p j)) (Finset.mem_univ i), he, Function.update_self,
    add_assoc, hr, add_assoc]

/-- Extend one of the words having `w` as an end, using the fresh vertex `v`. -/
private theorem extend_one {m : ℕ} {p : Fin m → List V} {v w : V} (hp : ∀ i, Simple (p i))
    (hv : ∀ i, v ∉ p i) (hw : w ∈ endSum p) :
    ∃ q : Fin m → List V, (∀ i, Simple (q i)) ∧ edgeSum q = {s(v,w)} + edgeSum p ∧
      endSum q + {w} = endSum p + {v} := by
  classical
  obtain ⟨i, _, hwi⟩ := Multiset.mem_sum.mp hw
  obtain ⟨r, hr, he, ht⟩ := can_extend_away (hp i) (hv i) hwi
  refine ⟨Function.update p i r, ?_, ?_, sum_replace endBag p i r {w} {v} ht⟩
  · intro j
    by_cases h : j = i
    · subst j; simpa using hr
    · simpa [Function.update_of_ne h] using hp j
  · simpa [edgeSum, add_comm] using
      sum_replace edgeBag p i r 0 {s(v,w)} (by simpa [add_comm] using he)

private def addSingle {m : ℕ} (a : V) (p : Fin m → List V) : Fin (m + 1) → List V :=
  Fin.cons [a] p

private theorem simple_single_cons {m : ℕ} {p : Fin m → List V} (a : V) (hp : ∀ i, Simple (p i)) :
    ∀ i, Simple (addSingle a p i) :=
  Fin.cases (by simp [addSingle, Simple]) (fun i ↦ by simpa [addSingle] using hp i)

private theorem edge_single_cons {m : ℕ} (a : V) (p : Fin m → List V) :
    edgeSum (addSingle a p) = edgeSum p := by
  simp [addSingle, edgeSum, Fin.sum_univ_succ, edgeBag]

private theorem end_single_cons {m : ℕ} (a : V) (p : Fin m → List V) :
    endSum (addSingle a p) = {a} + {a} + endSum p := by
  rw [endSum, Fin.sum_univ_succ]
  rfl

open scoped Classical in
/-- The active vertices have one or two ends, and no other vertex has an end. -/
private def Loads (S : Finset V) (ends : Multiset V) : Prop :=
  ∀ x, (0 < ends.count x ↔ x ∈ S) ∧ ends.count x ≤ 2

private theorem word_subset_aux {S : Finset V} (a : V) (l : List V) (ha : a ∈ S)
    (he : ∀ e ∈ edgeBag (a :: l), e ∈ S.sym2) : ∀ x ∈ a :: l, x ∈ S := by
  induction l generalizing a with
  | nil => simpa using ha
  | cons b l ih =>
    have hab : s(a,b) ∈ S.sym2 := he _ (by simp [edgeBag])
    have ht : ∀ e ∈ edgeBag (b :: l), e ∈ S.sym2 :=
      fun e h ↦ he e (Multiset.mem_add.mpr (Or.inr h))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih b (Finset.mk_mem_sym2_iff.mp hab).2 ht x hx

/-- The first vertex is accounted for by the ends, and every subsequent vertex by an edge. -/
private theorem words_subset [Fintype V] {G : SimpleGraph V} {S : Finset V} {m : ℕ}
    {p : Fin m → List V} (ht : Loads S (endSum p)) (he : edgeSum p = (activeEdges G S).val) :
    ∀ i x, x ∈ p i → x ∈ S := by
  classical
  intro i
  have hE (e : Sym2 V) (h : e ∈ edgeBag (p i)) : e ∈ S.sym2 := by
    have h' : e ∈ edgeSum p := Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, h⟩
    rw [he] at h'
    exact (Finset.mem_inter.mp (show e ∈ activeEdges G S from h')).2
  have hT (a : V) (h : a ∈ endBag (p i)) : a ∈ S :=
    (ht a).1.mp (Multiset.count_pos.mpr (Multiset.mem_sum.mpr ⟨i, Finset.mem_univ _, h⟩))
  cases hi : p i with
  | nil => simp
  | cons a l =>
    apply word_subset_aux a l (hT a (by simp [hi, endBag]))
    exact fun e h ↦ hE e (by simpa [hi] using h)

open scoped Classical in
private theorem loads_isolate {S : Finset V} {old : Multiset V} {v : V}
    (hv : v ∉ S) (ht : Loads S old) : Loads (insert v S) ({v} + {v} + old) := by
  have h₀ : old.count v = 0 := Nat.eq_zero_of_not_pos (mt (ht v).1.mp hv)
  intro x
  by_cases hx : x = v
  · subst x; simp [h₀]
  · simpa [Multiset.count_add, Multiset.count_singleton, hx] using ht x

open scoped Classical in
private theorem loads_leaf {S : Finset V} {old mid : Multiset V} {v w : V}
    (hv : v ∉ S) (hw : w ∈ S) (ht : Loads S old) (hm : mid + {w} = old + {v}) :
    Loads (insert v S) (if old.count w = 1 then {w} + {w} + mid else mid) := by
  have hvw : v ≠ w := fun h ↦ hv (h ▸ hw)
  have h₀ : old.count v = 0 := Nat.eq_zero_of_not_pos (mt (ht v).1.mp hv)
  have h₁ := (ht w).1.mpr hw
  have h₂ := (ht w).2
  intro x
  have H := congrArg (Multiset.count x) hm
  simp only [Multiset.count_add, Multiset.count_singleton] at H
  by_cases hxv : x = v
  · subst x
    have hd : mid.count v = 1 := by simpa [hvw, h₀] using H
    split <;> simp [hvw, hd]
  by_cases hxw : x = w
  · subst x
    have hd : mid.count w + 1 = old.count w := by simpa [hxv] using H
    split <;> rename_i hOne
    · have hz : mid.count w = 0 := by omega
      simp [hz, hw]
    · have hz : mid.count w = 1 := by omega
      simp [hz, hw]
  · have hd : mid.count x = old.count x := by simpa [hxv, hxw] using H
    split <;> simpa [Multiset.count_add, Multiset.count_singleton, hxw, hxv, hd] using ht x

open scoped Classical in
private theorem forest_active [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (S : Finset V) :
    ∃ m ≤ S.card, ∃ p : Fin m → List V, (∀ i, Simple (p i)) ∧ Loads S (endSum p) ∧
      edgeSum p = (activeEdges G S).val := by
  classical
  induction S using Finset.strongInductionOn with | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · refine ⟨0, by simp, Fin.elim0, fun i ↦ Fin.elim0 i, ?_, ?_⟩
      · simp [Loads, endSum]
      · simp [edgeSum, activeEdges]
    obtain ⟨v, hv, hleaf⟩ := active_low G hG hS
    obtain ⟨m, hm, p, hp, ht, he⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
    have hm' : m + 1 ≤ S.card := (Nat.add_le_add_right hm 1).trans_eq (Finset.card_erase_add_one hv)
    have hv' := Finset.notMem_erase v S
    by_cases hn : ∃ w ∈ S, G.Adj v w
    · obtain ⟨w, hw, hvw⟩ := hn
      have hw' : w ∈ S.erase v := Finset.mem_erase.mpr ⟨hvw.ne.symm, hw⟩
      have hpend : w ∈ endSum p := Multiset.count_pos.mp ((ht w).1.mpr hw')
      have hfresh (i : Fin m) : v ∉ p i := fun h ↦ hv' (words_subset ht he i v h)
      obtain ⟨q, hq, hqe, hqt⟩ := extend_one hp hfresh hpend
      have hE : edgeSum q = (activeEdges G S).val := by
        rw [hqe, he]
        exact erase_leaf_edges hv hw hvw (fun a ha hadj ↦ hleaf a ha w hw hadj hvw)
      have hload := loads_leaf hv' hw' ht hqt
      rw [Finset.insert_erase hv] at hload
      by_cases h : (endSum p).count w = 1
      · refine ⟨m + 1, hm', addSingle w q, simple_single_cons w hq, ?_, (edge_single_cons w q).trans hE⟩
        simpa only [end_single_cons, if_pos h] using hload
      · exact ⟨m, by omega, q, hq, by simpa only [if_neg h] using hload, hE⟩
    · refine ⟨m + 1, hm', addSingle v p, simple_single_cons v hp, ?_, ?_⟩
      · rw [end_single_cons]
        simpa only [Finset.insert_erase hv] using loads_isolate hv' ht
      · rw [edge_single_cons, he, erase_isolate_edges (fun w hw hvw ↦ hn ⟨w, hw, hvw⟩)]

open scoped Classical in
/-- Partition a finite forest's edges into at most one simple word per vertex.  Every vertex
occurs once or twice among the ends; the two ends of a singleton word are both counted. -/
theorem forest_words {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ m ≤ Fintype.card V, ∃ p : Fin m → List V, (∀ i, Simple (p i)) ∧
      (∀ x, x ∈ endSum p ∧ (endSum p).count x ≤ 2) ∧ edgeSum p = G.edgeFinset.val := by
  classical
  obtain ⟨m, hm, p, hp, ht, he⟩ := forest_active G hG Finset.univ
  refine ⟨m, by simpa using hm, p, hp, fun x ↦ ?_, by simpa [activeEdges] using he⟩
  exact ⟨Multiset.count_pos.mp ((ht x).1.mpr (Finset.mem_univ _)), (ht x).2⟩

end EGPath
