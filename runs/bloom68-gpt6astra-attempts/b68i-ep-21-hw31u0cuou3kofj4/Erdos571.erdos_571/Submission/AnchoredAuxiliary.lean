import Submission.AnchoredSelector
import Submission.AnchoredOrientation

/-! The role-safe auxiliary graph. Every edge has a selected replacement path;
all interiors are disjoint from all old vertices, not merely their own ends. -/
open scoped BigOperators
open SimpleGraph Finset PathCounting PathCleaning AnchoredGraph
namespace AnchoredUpper

section Auxiliary
variable {V U W : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
variable (B : U → W → Prop) (hB : (base B).Connected)
variable (k : ℕ) (hk : 1 ≤ k) (a b : V) (c : V → Fin (k+2+1))
variable (ha : c a = 0) (hb : c b = Fin.last (k+2))
variable (S : Finset (Fin (k+2+1) → V))
variable (hP : ∀ p ∈ S, IsSimplePath G p ∧ p 0 = a ∧ p (Fin.last (k+2)) = b ∧ ∀ i, c (p i) = i)
variable (hdis : (S : Set (Fin (k+2+1) → V)).PairwiseDisjoint (tokens k))

include hB hk ha hb hP hdis

/-- The auxiliary graph is an ordinary `B`-free graph on at most the sum of
the two anchor degrees. The proof supplies the actual `PathCertificate`. -/
theorem compatible_auxiliary (hfree : (Tk B k).Free G) :
    ∃ N : ℕ, N ≤ G.degree a + G.degree b ∧ S.card ≤ extremalNumber N (base B) := by
  classical
  let X := (G.neighborFinset a).filter (fun v => c v = 1)
  let Y := (G.neighborFinset b).filter (fun v => c v = ⟨k+1, by omega⟩)
  have hx (x : X) : c x.val = 1 := (mem_filter.mp x.property).2
  have hy (y : Y) : c y.val = ⟨k+1, by omega⟩ := (mem_filter.mp y.property).2
  have hxadj (x : X) : G.Adj a x.val := (G.mem_neighborFinset _ _).mp (mem_filter.mp x.property).1
  have hyadj (y : Y) : G.Adj b y.val := (G.mem_neighborFinset _ _).mp (mem_filter.mp y.property).1
  have hpX (p : S) : p.val 1 ∈ X := by
    have hp := hP p.val p.property
    apply mem_filter.mpr
    refine ⟨(G.mem_neighborFinset _ _).mpr ?_, hp.2.2.2 1⟩
    simpa [hp.2.1] using hp.1.1 0
  have hpY (p : S) : p.val ⟨k+1, by omega⟩ ∈ Y := by
    have hp := hP p.val p.property
    apply mem_filter.mpr
    refine ⟨(G.mem_neighborFinset _ _).mpr ?_, hp.2.2.2 _⟩
    have hh := (hp.1.1 (Fin.last (k+1))).symm
    change G.Adj (p.val (Fin.last (k+2))) (p.val ⟨k+1, by omega⟩) at hh
    rwa [hp.2.2.1] at hh
  have pair_inj : Set.InjOn (oldPair k) (S : Set (Fin (k+2+1) → V)) := by
    intro p hp q hq h
    by_contra hne
    have hd := hdis hp hq hne
    exact Finset.disjoint_left.mp hd
      ((pair_mem_tokens k p (oldPair k p)).mpr rfl)
      ((pair_mem_tokens k q (oldPair k p)).mpr h)
  let R : X → Y → Prop := fun x y => ∃ p ∈ S, oldPair k p = (x.val,y.val)
  have he : ∀ e : Edge R, ∃ p ∈ S, oldPair k p = (e.val.1.val,e.val.2.val) := fun e => e.property
  choose path hpath hpair using he
  have hpath_inj : Function.Injective path := by
    intro e f h
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      exact (congrArg Prod.fst (hpair e)).symm.trans
        ((congrArg (fun p => (oldPair k p).1) h).trans (congrArg Prod.fst (hpair f)))
    · apply Subtype.ext
      exact (congrArg Prod.snd (hpair e)).symm.trans
        ((congrArg (fun p => (oldPair k p).2) h).trans (congrArg Prod.snd (hpair f)))
  let branch : ((X ⊕ Y) ⊕ Fin 2) → V := Sum.elim
    (Sum.elim Subtype.val Subtype.val) (fun i => if i=0 then a else b)
  have hbranch : Function.Injective branch := by
    rintro ((x|y)|i) ((x'|y')|j) h
    · exact congrArg (fun x : X => Sum.inl (Sum.inl x)) (Subtype.ext h)
    · have hh := congrArg (fun v => (c v).val) h
      simp only [branch,Sum.elim_inl,Sum.elim_inr,hx,hy,Fin.val_one,Fin.val_mk] at hh
      omega
    · fin_cases j <;> have hh := congrArg (fun v => (c v).val) h <;>
        simp [branch,hx,ha,hb] at hh <;> omega
    · have hh := congrArg (fun v => (c v).val) h
      simp only [branch,Sum.elim_inl,Sum.elim_inr,hx,hy,Fin.val_one,Fin.val_mk] at hh
      omega
    · exact congrArg (fun y : Y => Sum.inl (Sum.inr y)) (Subtype.ext h)
    · fin_cases j <;> have hh := congrArg (fun v => (c v).val) h <;>
        simp [branch,hy,ha,hb] at hh <;> omega
    · fin_cases i <;> have hh := congrArg (fun v => (c v).val) h <;>
        simp [branch,hx,ha,hb] at hh <;> omega
    · fin_cases i <;> have hh := congrArg (fun v => (c v).val) h <;>
        simp [branch,hy,ha,hb] at hh <;> omega
    · fin_cases i <;> fin_cases j
      all_goals first | rfl | (have hh := congrArg (fun v => (c v).val) h; simp [branch,ha,hb] at hh)
  have hmid (p : Fin (k+2+1) → V) (t : Fin (k-1)) :
      mid k p (interiorIndex t) = p ⟨t.val+2, by omega⟩ := by
    simp [mid,PathCleaning.segment,interiorIndex,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  have htoken (p : Fin (k+2+1) → V) (t : Fin (k-1)) :
      Sum.inr (mid k p (interiorIndex t)) ∈ tokens k p := by
    apply (vertex_mem_tokens k p _).mpr
    exact (mem_interior _ _).mpr ⟨t,rfl⟩
  let cert : PathCertificate R k G := {
    branch := branch
    branch_injective := hbranch
    path := fun e => mid k (path e)
    path_start := by intro e; exact congrArg Prod.fst (hpair e)
    path_end := by
      intro e
      simpa [mid,oldPair,PathCleaning.segment,branch,Nat.add_comm] using congrArg Prod.snd (hpair e)
    path_adj := by intro e; exact (segment_simple G (hP _ (hpath e)).1 1 k (by omega)).1
    interiors_injective := by
      rintro ⟨e,t⟩ ⟨f,s⟩ h
      change mid k (path e) (interiorIndex t) = mid k (path f) (interiorIndex s) at h
      have heq : path e = path f := by
        by_contra hn
        exact Finset.disjoint_left.mp (hdis (hpath e) (hpath f) hn) (htoken _ t) (h ▸ htoken _ s)
      have hef := hpath_inj heq
      subst f
      have hts : t = s := by
        rw [hmid,hmid] at h
        have hh := congrArg Fin.val ((hP _ (hpath e)).1.2 h)
        apply Fin.ext
        simp only [Fin.val_mk] at hh
        omega
      subst s
      rfl
    interiors_avoid := by
      intro e t z h
      have hh := congrArg (fun v => (c v).val) h
      rw [hmid] at hh
      rw [(hP _ (hpath e)).2.2.2] at hh
      rcases z with (x|y)|i
      · simp [branch,hx] at hh <;> omega
      · simp [branch,hy] at hh <;> omega
      · fin_cases i <;> simp [branch,ha,hb] at hh <;> omega
    anchor_left := by intro x; exact hxadj x
    anchor_right := by intro y; simpa [branch] using hyadj y
  }
  have hRfree : (base B).Free (base R) := by
    rintro ⟨f⟩
    obtain ⟨g⟩ := lift_base_copy hB hk f
    exact hfree ⟨cert.toCopy.comp g⟩
  let edge (p : S) : (base R).edgeSet :=
    ⟨s(Sum.inl (⟨p.val 1,hpX p⟩ : X),Sum.inr (⟨p.val ⟨k+1,by omega⟩,hpY p⟩ : Y)),
      (show R ⟨p.val 1,hpX p⟩ ⟨p.val ⟨k+1,by omega⟩,hpY p⟩ from ⟨p.val,p.property,rfl⟩)⟩
  have hedge : Function.Injective edge := by
    intro p q h
    have hh := Sym2.eq_iff.mp (congrArg Subtype.val h)
    apply Subtype.ext
    apply pair_inj p.property q.property
    rcases hh with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · exact Prod.ext (congrArg Subtype.val (Sum.inl.inj h1)) (congrArg Subtype.val (Sum.inr.inj h2))
    · cases h1
  have hcard : S.card ≤ (base R).edgeFinset.card := by
    have hh := Fintype.card_le_of_injective edge hedge
    simpa only [Fintype.card_coe,SimpleGraph.card_edgeSet] using hh
  refine ⟨Fintype.card (X ⊕ Y), ?_, hcard.trans (card_edgeFinset_le_extremalNumber hRfree)⟩
  simp only [Fintype.card_sum,Fintype.card_coe]
  exact Nat.add_le_add ((card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree a))
    ((card_filter_le _ _).trans_eq (G.card_neighborFinset_eq_degree b))

end Auxiliary
end AnchoredUpper
