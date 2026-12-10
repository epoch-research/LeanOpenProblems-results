import Submission.EGTools
import Submission.StrongInterfaces

/-! Pay a strongly expanding graph with monochromatic paths closed by fresh
cross-colour returns. The two bipartite payments apply to the unused edges,
not to the whole reserve: `q` is not assumed monotone. -/
namespace EG
open SimpleGraph Finset
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V}

/-- Two nontrivial simple paths, with only their tips in common and no common
edge, buy one simple cycle. In particular, a one-edge main path is allowed. -/
theorem PointPiece.of_two_paths {x y : V} {p r : G.Walk x y} (hxy : x ≠ y)
    (hp : p.IsPath) (hr : r.IsPath) (hd : Disjoint p.edges.toFinset r.edges.toFinset)
    (away : ∀ z ∈ p.support, z ∈ r.support → z ≠ x → z ≠ y → False) :
    PointPiece G (p.edges.toFinset ∪ r.edges.toFinset) := by
  have start {a b : V} {w : G.Walk a b} (hw : w.IsPath) : a ∉ w.support.tail :=
    (List.nodup_cons.mp (w.cons_tail_support.symm ▸ hw.support_nodup)).1
  have tail : p.support.tail.Disjoint r.reverse.support.tail := by
    intro z hz hz'
    apply away z (List.mem_of_mem_tail hz)
      (by simpa only [Walk.support_reverse,List.mem_reverse] using List.mem_of_mem_tail hz')
    · exact fun eq ↦ start hp (eq ▸ hz)
    · exact fun eq ↦ start hr.reverse (eq ▸ hz')
  have ne : p ≠ r := by
    rintro rfl
    have he := List.mem_toFinset.mpr (Walk.mk_start_snd_mem_edges (p := p) (fun hn ↦ hxy hn.eq))
    exact disjoint_left.mp hd he he
  have long : 1 < p.length ∨ 1 < r.reverse.length := by
    rw [Walk.length_reverse]; by_contra! h; exact ne (Walk.eq_of_length_le_one h.1 h.2)
  refine Or.inr ⟨x,p.append r.reverse,hp.isCycle_append hr.reverse tail long,?_⟩
  ext e; simp

private def sameLabel (G : SimpleGraph V) (c : V → Fin 3) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ c a = c b
  symm.symm _ _ h := ⟨h.1.symm,h.2.symm⟩
  loopless.irrefl _ h := h.1.ne rfl

private theorem label_on_walk {c : V → Fin 3} {x y : V} (p : (sameLabel G c).Walk x y) :
    ∀ z ∈ p.support, c z = c x := by
  induction p with
  | nil => simp
  | cons h p ih =>
    intro z hz; rcases List.mem_cons.mp hz with rfl | ht
    · rfl
    · exact (ih _ ht).trans h.2.symm

/-- An arbitrary graph with a proper three-colouring splits into two actual
bipartite edge owners: `0` versus `{1,2}`, and `1` versus `2`. -/
theorem q_le_four_mul_of_threeColor [Fintype V] (c : V → Fin 3)
    (proper : ∀ {a b}, G.Adj a b → c a ≠ c b) : q G ≤ 4 * Fintype.card V := by
  let S (i : Fin 3) : Set V := {z | c z = i}
  let B := G.between (S 0) (S 0)ᶜ
  have bip : B.IsBipartite := G.between_isBipartite disjoint_compl_right
  have bip' : (G.between (S 1) (S 2)).IsBipartite := G.between_isBipartite (Set.disjoint_left.mpr
    fun _ h₁ h₂ ↦ (by decide : (1 : Fin 3) ≠ 2) (h₁.symm.trans h₂))
  have colors : ∀ a b : Fin 3, a ≠ b → ¬(a=0 ∧ b≠0 ∨ a≠0 ∧ b=0) →
      (a=1 ∧ b=2 ∨ a=2 ∧ b=1) := by decide
  have sub : G \ B ≤ G.between (S 1) (S 2) := fun a b h ↦
    ⟨h.1,colors _ _ (proper h.1) (fun hc ↦ h.2 ⟨h.1,hc⟩)⟩
  exact (q_split (show B ≤ G from between_le)).trans
    ((Nat.add_le_add (q_bip bip) (q_bip (bip'.mono_left sub))).trans_eq (by omega))

/-- Close each selected same-label path into a genuine simple cycle. At most
`A*n` cycles and `A*n` unused same-label edges are charged; the remaining
cross-label edges cost at most `4*n`. -/
theorem strongPay_of_closure {A : ℕ} (hp : LinearPaths A) (hc : ColorClosure A) : StrongPay := by
  classical
  obtain ⟨N,hN⟩ := hc
  refine ⟨N,2*A+4,?_⟩
  intro V _ G hn hex
  obtain ⟨c,close⟩ := hN G hn hex
  let M := sameLabel G c
  have subM : M ≤ G := fun _ _ h ↦ h.1
  obtain ⟨k,x,y,p,hk,paths,mainSep,load,leftover⟩ := hp M
  have mono (i) := label_on_walk (p i)
  obtain ⟨r,hpath,retSep,away,cross⟩ := close k x y hk
    (fun i ↦ ⟨(paths i).1,(mono i _ (p i).end_mem_support).symm⟩) load
  have unlike (i j) : Disjoint (p i).edges.toFinset (r j).edges.toFinset := by
    apply Finset.disjoint_left.mpr
    intro e he he'; induction e using Sym2.ind with
    | h a b => exact cross j a b (List.mem_toFinset.mp he') ((p i).adj_of_mem_edges (List.mem_toFinset.mp he)).2
  let T (i : Fin k) := (p i).edges.toFinset ∪ (r i).edges.toFinset
  have legal (i) : PointPiece G (T i) := by
    let main := (p i).mapLe subM
    have simple : main.IsPath := (Walk.isPath_mapLe subM).2 (paths i).2
    have dis : Disjoint main.edges.toFinset (r i).edges.toFinset := by
      simpa only [main,Walk.edges_mapLe_eq_edges] using unlike i i
    have hh := PointPiece.of_two_paths (paths i).1 simple (hpath i) dis (fun z hm hr hx hy ↦
      away i z hr hx hy (mono i z (by simpa only [main,Walk.support_mapLe_eq_support] using hm)))
    simpa only [main,Walk.edges_mapLe_eq_edges] using hh
  have sep : Pairwise (fun i j ↦ Disjoint (T i) (T j)) := by
    intro i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨mainSep _ _ hij,unlike i j⟩,
      disjoint_union_right.mpr ⟨(unlike j i).symm,retSep _ _ hij⟩⟩
  let R := G.deleteEdges (univ.biUnion T)
  have price : q G ≤ k + q R := by simpa only [Fintype.card_fin] using q_purchase T legal sep
  let K := M \ usedGraph p
  have used {a b : V} : (usedGraph p).Adj a b ↔ ∃ i, s(a,b) ∈ (p i).edges :=
    ⟨fun h ↦ h.1,fun h ↦ ⟨h,by obtain ⟨i,hi⟩ := h; exact ((p i).adj_of_mem_edges hi).ne⟩⟩
  have paid {a b : V} : s(a,b) ∈ univ.biUnion T ↔ ∃ i, s(a,b) ∈ (p i).edges ∨ s(a,b) ∈ (r i).edges := by
    simp only [mem_biUnion,mem_univ,true_and,T,mem_union,List.mem_toFinset]
  have sub : K ≤ R := by
    intro a b h
    apply deleteEdges_adj.mpr
    refine ⟨h.1.1,?_⟩; intro he
    obtain ⟨i,hm|hr⟩ := paid.mp he
    · exact h.2 (used.mpr ⟨i,hm⟩)
    · exact cross i a b hr h.1.2
  have proper : ∀ {a b}, (R \ K).Adj a b → c a ≠ c b := by
    intro a b h eq
    have ha := deleteEdges_adj.mp h.1
    apply h.2
    refine ⟨⟨ha.1,eq⟩,?_⟩; intro hused
    obtain ⟨i,hi⟩ := used.mp hused
    exact ha.2 (paid.mpr ⟨i,Or.inl hi⟩)
  have singletons : q K ≤ A * Fintype.card V := by
    have h := q_le_edges K
    simp only [edgeFinset_card,Set.fintypeCard_eq_ncard] at h leftover
    exact h.trans leftover
  have rest := (q_split sub).trans (Nat.add_le_add singletons (q_le_four_mul_of_threeColor c proper))
  exact (price.trans (Nat.add_le_add hk rest)).trans_eq (by ring)

end
end EG
