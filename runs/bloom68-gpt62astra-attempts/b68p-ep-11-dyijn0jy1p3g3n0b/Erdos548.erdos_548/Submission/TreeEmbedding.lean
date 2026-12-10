import Submission.RootedScore

/-!
# Injective tree placements

Cutting at an edge incident to the root writes an ordinary `SimpleGraph.IsTree`
as a join of one rooted piece and the extension of the other. This gives a
rooted-tree expression with the correct number of edges, whose `ok` witnesses
decode to injective copies (`represent`). For the final cut we use `split_exists`
to place both sides disjointly and `joinPlace` to put back the cut edge.
-/

namespace Erdos548

namespace Embedding
open SimpleGraph
variable {A : Type*} {T : SimpleGraph A}

private lemma propagate {p : A → Prop} (step : ∀ {a b}, T.Adj a b → p a → p b)
    {a b : A} (w : T.Walk a b) : p a → p b := by
  induction w with
  | nil => exact id
  | cons h _ ih => exact ih ∘ step h

/-- Removing any edge of a tree partitions it into two trees, with exactly that crossing edge. -/
theorem edgeCut (hT : T.IsTree) {r q : A} (hrq : T.Adj r q) :
    ∃ S : Set A, r ∈ S ∧ q ∉ S ∧ (T.induce S).IsTree ∧ (T.induce Sᶜ).IsTree ∧
    ∀ {a b}, a ∈ S → b ∉ S → T.Adj a b → a = r ∧ b = q := by
  classical
  let H := T.deleteEdges {s(r,q)}
  let C := H.connectedComponentMk r
  let D := H.connectedComponentMk q
  have hCD : C ≠ D := fun e => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hrq)
      (ConnectedComponent.exact (G := H) e)
  have hr : r ∈ C.supp := rfl
  have hq : q ∈ D.supp := rfl
  have hnq : q ∉ C.supp := fun h => hCD h.symm
  have disj {v} (ha : v ∈ C.supp) (hb : v ∈ D.supp) : False :=
    hCD (ha.symm.trans hb)
  have allTwo (v : A) : v ∈ C.supp ∨ v ∈ D.supp := by
    apply propagate (p := fun a => a ∈ C.supp ∨ a ∈ D.supp) (T := T) _ (hT.connected.preconnected r v).some (.inl hr)
    intro a b h
    by_cases h' : s(a,b) = s(r,q)
    · rcases Sym2.eq_iff.mp h' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fun _ => .inr hq
      · exact fun _ => .inl hr
    · have hab : H.Adj a b := deleteEdges_adj.mpr ⟨h,h'⟩
      exact Or.imp (C.mem_supp_congr_adj hab).mp (D.mem_supp_congr_adj hab).mp
  have hd : C.suppᶜ = D.supp := by
    ext v
    exact ⟨fun hn => (allTwo v).resolve_left hn, fun hb ha => disj ha hb⟩
  have tree (K : H.ConnectedComponent) : (T.induce K.supp).IsTree :=
    ⟨K.connected_toSimpleGraph.mono (fun _ _ h => (deleteEdges_le {s(r,q)} (G:=T)) h), hT.isAcyclic.induce _⟩
  refine ⟨C.supp, hr, hnq, tree _, hd.symm ▸ tree D, ?_⟩
  intro a b ha hb hab
  by_cases he : s(a,b) = s(r,q)
  · rcases Sym2.eq_iff.mp he with h | ⟨rfl,rfl⟩
    · exact h
    · exact (hnq ha).elim
  · exact (hb ((C.mem_supp_congr_adj (deleteEdges_adj.mpr ⟨hab,he⟩ : H.Adj a b)).mp ha)).elim

end Embedding

namespace Embedding
open SimpleGraph Finset
variable {A V : Type*} {T : SimpleGraph A} {G : SimpleGraph V}
noncomputable section

/-- Rooted injective copy with the nonroot images in the indicated available set. -/
def Place (T : SimpleGraph A) (r : A) (G : SimpleGraph V) (x : V) (P : Finset V) : Prop :=
  ∃ f : T.Copy G, f r = x ∧ ∀ a, a ≠ r → f a ∈ P

private theorem spliceCopies {S : Set A} {r q : A} (hr : r ∈ S) (hq : q ∉ S)
    (cross : ∀ {a b}, a ∈ S → b ∉ S → T.Adj a b → a = r ∧ b = q)
    (fa : (T.induce S).Copy G) (fb : (T.induce Sᶜ).Copy G)
    (disj : ∀ i j, fa i ≠ fb j) (hadj : G.Adj (fa ⟨r,hr⟩) (fb ⟨q,hq⟩)) :
    ∃ f : T.Copy G, (∀ i : S, f i.val = fa i) ∧ (∀ j : ↥Sᶜ, f j.val = fb j) := by
  classical
  let g (a : A) : V := if h : a ∈ S then fa ⟨a,h⟩ else fb ⟨a,h⟩
  have ga (i : A) (hi : i ∈ S) : g i = fa ⟨i,hi⟩ := dif_pos hi
  have gb (j : A) (hj : j ∉ S) : g j = fb ⟨j,hj⟩ := dif_neg hj
  have cross' {i j} (hi : i ∈ S) (hj : j ∉ S) (hij : T.Adj i j) : G.Adj (g i) (g j) := by
    obtain ⟨rfl,rfl⟩ := cross hi hj hij
    rwa [ga _ hr, gb _ hq]
  have hom : ∀ {i j}, T.Adj i j → G.Adj (g i) (g j) := by
    intro i j hij
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [ga _ hi, ga _ hj]; exact fa.toHom.map_rel (show (T.induce S).Adj ⟨i,hi⟩ ⟨j,hj⟩ from hij)
    · exact cross' hi hj hij
    · exact (cross' hj hi hij.symm).symm
    · rw [gb _ hi, gb _ hj]; exact fb.toHom.map_rel (show (T.induce Sᶜ).Adj ⟨i,hi⟩ ⟨j,hj⟩ from hij)
  have inj : Function.Injective g := by
    intro i j he
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S
    · rw [ga _ hi, ga _ hj] at he; exact congrArg Subtype.val (fa.injective he)
    · rw [ga _ hi, gb _ hj] at he; exact (disj _ _ he).elim
    · rw [gb _ hi, ga _ hj] at he; exact (disj _ _ he.symm).elim
    · rw [gb _ hi, gb _ hj] at he; exact congrArg Subtype.val (fb.injective he)
  exact ⟨⟨⟨g,hom⟩,inj⟩, fun i => ga _ i.2, fun j => gb _ j.2⟩

theorem joinPlace [DecidableEq V] {S : Set A} {r q : A} (hr : r ∈ S) (hq : q ∉ S)
    (cross : ∀ {a b}, a ∈ S → b ∉ S → T.Adj a b → a = r ∧ b = q)
    {x y : V} {P P₁ P₂ : Finset V} (hx : x ∉ P) (hxy : G.Adj x y)
    (h₁ : P₁ ⊆ P) (h₂ : insert y P₂ ⊆ P \ P₁)
    (pa : Place (T.induce S) ⟨r,hr⟩ G x P₁) (pb : Place (T.induce Sᶜ) ⟨q,hq⟩ G y P₂) :
    Place T r G x P := by
  obtain ⟨fa,fr,fo⟩ := pa
  obtain ⟨fb,fq,go⟩ := pb
  have hfb (j : ↥Sᶜ) : fb j ∈ P \ P₁ := by
    apply h₂
    by_cases h : j = ⟨q,hq⟩
    · simp [h, fq]
    · exact mem_insert_of_mem (go j h)
  have disj (i : S) (j : ↥Sᶜ) : fa i ≠ fb j := by
    have h := mem_sdiff.mp (hfb j)
    intro he
    by_cases h' : i = ⟨r,hr⟩
    · rw [h',fr] at he; exact hx (he ▸ h.1)
    · exact h.2 (he ▸ fo _ h')
  obtain ⟨f,fa',fb'⟩ := spliceCopies hr hq cross fa fb disj (by simpa only [fr,fq] using hxy)
  refine ⟨f, (fa' ⟨r,hr⟩).trans fr, ?_⟩
  intro a hn
  by_cases ha : a ∈ S
  · rw [show f a = _ from fa' ⟨a,ha⟩]; exact h₁ (fo _ (fun e => hn (congrArg Subtype.val e)))
  · rw [show f a = _ from fb' ⟨a,ha⟩]; exact (mem_sdiff.mp (hfb ⟨a,ha⟩)).1

end
end Embedding

namespace Embedding
open SimpleGraph Finset RootedScore
universe u v
variable {V : Type v} [DecidableEq V] (G : SimpleGraph V)

/-- Decode rooted-tree expressions into genuine injective copies of an arbitrary Mathlib tree. -/
theorem represent (m : ℕ) : ∀ {A : Type u} [Fintype A] (T : SimpleGraph A) (r : A), T.IsTree →
    Fintype.card A = m → ∃ t : RTree, t.edges + 1 = m ∧
    ∀ x P, x ∉ P → ok G t x P → Place T r G x P := by
  classical
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro A inst T r hT hm
    rcases subsingleton_or_nontrivial A with h | h
    · let _ : Subsingleton A := h
      have hc : Fintype.card A = 1 := Fintype.card_eq_one_iff.mpr ⟨r, fun _ => Subsingleton.elim _ _⟩
      refine ⟨.point, hc.symm.trans hm, ?_⟩
      intro x P _ _
      let f : T →g G := ⟨fun _ => x, fun {a b} hab => False.elim (hab.ne (Subsingleton.elim _ _))⟩
      exact ⟨⟨f, fun _ _ _ => Subsingleton.elim _ _⟩, rfl, fun a ha => (ha (Subsingleton.elim _ _)).elim⟩
    · let _ : Nontrivial A := h
      obtain ⟨q,hrq⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
      obtain ⟨S,hr,hq,hA,hB,hcross⟩ := edgeCut hT hrq
      have hsa : Fintype.card S < m := hm ▸ Fintype.card_subtype_lt hq
      have hsb : Fintype.card ↥Sᶜ < m := hm ▸ Fintype.card_subtype_lt (x:=r) (p:=fun a=>a∈Sᶜ) (fun hc => hc hr)
      obtain ⟨t,ht,dec₁⟩ := ih _ hsa (T.induce S) ⟨r,hr⟩ hA rfl
      obtain ⟨u,hu,dec₂⟩ := ih _ hsb (T.induce Sᶜ) ⟨q,hq⟩ hB rfl
      refine ⟨.join t (.extend u), ?_, ?_⟩
      · have hc := Fintype.card_compl_set S
        simp only [RTree.edges]; omega
      · intro x P hx hOK
        obtain ⟨P₁,h₁,ht₁,y,hy,hxy,ht₂⟩ := hOK
        have p₁ := dec₁ x P₁ (fun h => hx (h₁ h)) ht₁
        have p₂ := dec₂ y ((P \ P₁).erase y) (notMem_erase _ _) ht₂
        exact joinPlace hr hq hcross hx hxy h₁ (insert_subset hy (erase_subset _ _)) p₁ p₂

end Embedding

namespace Embedding
open Finset SimpleGraph RootedScore
variable {V : Type*} [Fintype V] [DecidableEq V]

lemma arcCount_univ (G : SimpleGraph V) : arcCount G univ = 2 * G.edgeSet.ncard := by
  classical
  have step (x : V) : (∑ y ∈ univ.erase x, if G.Adj x y then 1 else (0 : ℕ)) = G.degree x := by
    have h := sum_erase_add univ (fun y => if G.Adj x y then 1 else (0 : ℕ)) (mem_univ x)
    simp only [G.loopless.irrefl, if_false, Nat.add_zero] at h
    rw [h, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, ← card_neighborFinset_eq_degree]
    exact congrArg card (show univ.filter (G.Adj x) = G.neighborFinset x by ext y; simp)
  calc
    _ = ∑ x, G.degree x := sum_congr rfl fun x _ => step x
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges, edgeFinset_card, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

/-- The two rooted components of a tree minus one edge have `|A| - 2` edges
altogether. A strict surplus over their score bound gives disjoint placements
with adjacent roots. -/
theorem contained_of_edge_surplus {A : Type*} [Fintype A] [Nontrivial A]
    (G : SimpleGraph V) (T : SimpleGraph A) (hT : T.IsTree)
    (hg : (Fintype.card A - 2) * Fintype.card V < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  let r := Classical.arbitrary A
  obtain ⟨q, hrq⟩ := hT.connected.preconnected.exists_adj_of_nontrivial r
  obtain ⟨S, hr, hq, hS, hC, hcross⟩ := edgeCut hT hrq
  obtain ⟨t, ht, dec₁⟩ := represent G _ (T.induce S) ⟨r, hr⟩ hS rfl
  obtain ⟨u, hu, dec₂⟩ := represent G _ (T.induce Sᶜ) ⟨q, hq⟩ hC rfl
  have hedges : t.edges + u.edges = Fintype.card A - 2 := by
    have hc := Fintype.card_compl_set S
    omega
  have hsplit : (t.edges + u.edges) * (univ : Finset V).card < arcCount G univ := by
    rwa [hedges, card_univ, arcCount_univ]
  obtain ⟨x, _, y, hy, hxy, X, hX, hoX, hoY⟩ := split_exists G univ t u hsplit
  let P : Finset V := univ.erase x
  let D := P.erase y
  have h₁ : X ⊆ P := hX.trans (erase_subset _ _)
  have hn : y ∉ X := fun h => notMem_erase _ _ (hX h)
  have h₂ : insert y (D \ X) ⊆ P \ X :=
    insert_subset (mem_sdiff.mpr ⟨hy, hn⟩) (sdiff_subset_sdiff_left X (erase_subset _ _))
  have pa := dec₁ x X (fun h => notMem_erase _ _ (h₁ h)) hoX
  have pb := dec₂ y (D \ X) (fun h => notMem_erase _ _ (mem_sdiff.mp h).1) hoY
  obtain ⟨f, _, _⟩ := joinPlace hr hq hcross (notMem_erase _ _) hxy h₁ h₂ pa pb
  exact ⟨f⟩

end Embedding
end Erdos548
