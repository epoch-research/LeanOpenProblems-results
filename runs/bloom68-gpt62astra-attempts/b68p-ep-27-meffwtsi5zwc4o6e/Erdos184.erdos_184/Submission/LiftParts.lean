import Submission.LiftTour

/-! Lift projected pieces with the old reserve expenditure forbidden. A
nontrivial junction uses one spoke at each of two body incidences. Within
a projected simple cycle, a physical terminal occurs at only one junction;
across pieces the witnessing body edges are disjoint. -/
namespace EG.Lift
open SimpleGraph

variable {B R : ES} {X Z : VS} {π : ℕ → ℕ} {D : ℕ}

lemma pull_image (A : ES) (π : ℕ → ℕ) : pull A π (A.image (Sym2.map π)) = A := by
  ext e; simp only [mem_pull,and_iff_left_iff_imp]; exact Finset.mem_image_of_mem _

lemma image_pull {C : ES} (hC : C ⊆ B.image (Sym2.map π)) : (pull B π C).image (Sym2.map π) = C := by
  ext e; constructor
  · intro he; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp he; exact (mem_pull.mp hf).2
  · intro he; obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp (hC he); exact Finset.mem_image_of_mem _ (mem_pull.mpr ⟨hf,he⟩)

lemma pull_union (B : ES) (π : ℕ → ℕ) (C K : ES) : pull B π (C ∪ K) = pull B π C ∪ pull B π K := by
  ext; simp only [mem_pull,Finset.mem_union]; tauto

/-- One projected cycle costs one uncharged closing cycle. The degree load
at a terminal in this call is at most one, and only at a vertex of `A`. -/
lemma Setup.piece (s : Setup B R X Z π D) {A F : ES} (hA : A ⊆ B)
    (hF : ∀ x ∈ X, deg F x ≤ D) (h : Piece (A.image (Sym2.map π))) :
    ∃ W ⊆ R \ F, Batch (fun t ↦ t ∈ X ∧ t ∈ verts A) Z W ∧
      cost (A ∪ W) * (D+1) ≤ (D+1) + W.card := by
  rcases h with ⟨i,p,hp,he⟩ | single
  · cases p with
    | nil => exact (hp.not_nil (by simp)).elim
    | @cons _ j _ e q =>
      obtain ⟨hq,ne⟩ := (q.cons_isCycle_iff e).mp hp
      rw [Walk.edges_cons,List.toFinset_cons] at he
      change insert s(i,j) (walkEdges q) = A.image (Sym2.map π) at he
      obtain ⟨a,root,hb,ai,rj⟩ := orient (he ▸ Finset.mem_insert_self ..)
      have ha : s(root,a) ∈ A := Sym2.eq_swap ▸ hb
      have mapC : Sym2.map π s(root,a) = s(i,j) := by rw [Sym2.map_mk,rj,ai,Sym2.eq_swap]
      have adj : Full.Adj root a := fun eq ↦ e.ne ((ai.symm.trans (congrArg π eq.symm)).trans rj)
      have hr := (ends_mem ha).1
      have nr := Finset.disjoint_left.mp s.cleared (verts_mono hA hr)
      have done : todo A π s(root,a) q = A := by
        rw [todo, ← pull_insert (s.uniqueEdge.mono hA) ha, mapC, he, pull_image]
      let l := Live.start root
      have emptyE : l.all = ∅ := by simp [l,Live.start,Live.all,walkEdges]
      have zeroB : l.bill Z D = 0 := by simp [l,Live.start,Live.bill,middles,nr]
      have clean : ∀ t ∈ l.path.support, t ∉ Z → π t ∈ q.support → t = root := by simp [l,Live.start]
      obtain ⟨W,hW,bt,hc⟩ := s.scan hA hF ha adj q hq ai (mapC ▸ ne) (he ▸ Finset.subset_insert ..)
        l hr rj clean (by simp [emptyE]) (by simp [emptyE])
      exact ⟨W,hW,bt.mono (fun _ ht ↦ ⟨ht.1,ht.2.1⟩),by simpa [emptyE,done,zeroB] using hc⟩
  · rw [Finset.card_image_of_injOn (s.uniqueEdge.mono hA)] at single
    have hc := Nat.mul_le_mul_right (D+1) (cost_piece (Or.inr single))
    exact ⟨∅,by simp,Batch.empty ..,by simpa using hc⟩

/-- A partial partition account. Unlike the within-tour bound `Batch.once`,
the used degree may accumulate, but never faster than the *processed* body
degree. Adding another child piece therefore never spends an incidence twice. -/
structure Account (A U : ES) (X Z : VS) (n D : ℕ) : Prop where
  ends : ∀ e ∈ U, ∃ x ∈ X, ∃ z ∈ Z, e = s(x,z)
  load : ∀ x ∈ X, deg U x ≤ deg A x
  bill : cost (A ∪ U) * (D+1) ≤ n*(D+1) + U.card

/-- Process an arbitrary finite collection of disjoint projected pieces. -/
lemma Setup.collect (s : Setup B R X Z π D) (P : Finset ES)
    (pieces : ∀ C ∈ P, Piece C) (apart : (P : Set ES).PairwiseDisjoint id)
    (cover : P.biUnion id ⊆ B.image (Sym2.map π)) :
    ∃ U ⊆ R, Account (pull B π (P.biUnion id)) U X Z P.card D := by
  induction P using Finset.induction_on with
  | empty =>
    refine ⟨∅,by simp,?_,?_,?_⟩ <;> simp [pull,deg]
  | @insert C P fresh ih =>
    rw [Finset.coe_insert,Set.pairwiseDisjoint_insert] at apart
    simp only [Finset.biUnion_insert,id_eq] at cover ⊢
    let A := pull B π C
    let K := pull B π (P.biUnion id)
    have hA : A ⊆ B := Finset.filter_subset ..
    have hK : K ⊆ B := Finset.filter_subset ..
    obtain ⟨F,hF,acc⟩ := ih (fun f hf ↦ pieces f (Finset.mem_insert_of_mem hf)) apart.1 (Finset.subset_union_right.trans cover)
    have cap (t) (ht : t ∈ X) := (acc.load t ht).trans ((deg_mono hK t).trans (s.degree t ht))
    have hc : Piece (A.image (Sym2.map π)) := by rw [image_pull (Finset.subset_union_left.trans cover)]; exact pieces _ (Finset.mem_insert_self ..)
    obtain ⟨W,hW,batch,price⟩ := s.piece hA cap hc
    have hWR : W ⊆ R := hW.trans Finset.sdiff_subset
    have wf : Disjoint W F := Finset.sdiff_disjoint.mono_left hW
    have ak : Disjoint A K := by
      apply Finset.disjoint_left.mpr; intro e he hf
      obtain ⟨T,hT,ht⟩ := Finset.mem_biUnion.mp (mem_pull.mp hf).2
      exact Finset.disjoint_left.mp (apart.2 T hT (fun eq ↦ fresh (eq ▸ hT))) (mem_pull.mp he).2 ht
    rw [pull_union, Finset.card_insert_of_notMem fresh]
    change ∃ U ⊆ R, Account (A ∪ K) U X Z (P.card+1) D
    refine ⟨W ∪ F,Finset.union_subset hWR hF,?_,?_,?_⟩
    · intro e he; rcases Finset.mem_union.mp he with he | he
      · obtain ⟨x,hx,_,hm⟩ := batch.ends e he; exact ⟨x,hx.1,hm⟩
      · exact acc.ends e he
    · intro t ht; rw [deg_add wf,deg_add ak]
      have nt := Finset.disjoint_left.mp s.outside ht
      apply Nat.add_le_add _ (acc.load t ht)
      by_cases hv : t ∈ verts A
      · exact (batch.once t nt).trans (deg_pos hv)
      · rw [batch.zero nt (fun h ↦ hv h.2)]; exact Nat.zero_le _
    · have d : Disjoint (A ∪ W) (K ∪ F) := by
        rw [Finset.disjoint_union_left,Finset.disjoint_union_right,Finset.disjoint_union_right]
        exact ⟨⟨ak,s.separate.mono hA hF⟩,s.separate.symm.mono hWR hK,wf⟩
      have eqn : (A ∪ K) ∪ (W ∪ F) = (A ∪ W) ∪ (K ∪ F) := by ac_rfl
      have old : cost (K ∪ F) * (D+1) ≤ P.card*(D+1) + F.card := acc.bill
      have sum := Nat.mul_le_mul_right (D+1) (cost_union d)
      rw [Nat.add_mul] at sum
      rw [eqn,Nat.add_mul,Nat.one_mul,Finset.card_union_of_disjoint wf]; omega

/-- Summing the spoke-incidence witnesses over all terminals covers every
selected reserve edge. There is no payment for isolated ambient vertices. -/
lemma Account.card_le {U : ES} {n : ℕ} (h : Account B U X Z n D) (cap : ∀ x ∈ X, deg B x ≤ D) :
    U.card ≤ X.card * D := by
  let star (x : ℕ) := U.filter (x ∈ ·)
  have sub : U ⊆ X.biUnion star := by
    intro e he; obtain ⟨x,hx,z,_,rfl⟩ := h.ends e he
    exact Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_filter.mpr ⟨he,by simp⟩⟩
  exact (Finset.card_le_card sub).trans (Finset.card_biUnion_le_card_mul _ _ _ (fun x hx ↦ (h.load x hx).trans (cap x hx)))

lemma Setup.of_parts (s : Setup B R X Z π D) {P : Finset ES} (h : Parts (B.image (Sym2.map π)) P) :
    ∃ U ⊆ R, Account B U X Z P.card D ∧ cost (B ∪ U) ≤ P.card + X.card := by
  obtain ⟨U,hU,ac⟩ := s.collect P h.1 h.2.1 h.2.2.subset
  rw [h.2.2,pull_image] at ac
  refine ⟨U,hU,ac,Nat.le_of_mul_le_mul_right ?_ (Nat.succ_pos D)⟩
  rw [Nat.add_mul]; exact ac.bill.trans (Nat.add_le_add_left ((ac.card_le s.degree).trans (Nat.mul_le_mul_left _ (Nat.le_succ D))) _)

end EG.Lift
