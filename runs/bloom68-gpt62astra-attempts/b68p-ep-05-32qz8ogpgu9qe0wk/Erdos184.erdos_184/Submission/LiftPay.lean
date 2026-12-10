import Submission.LiftTrail
import Submission.KernelPath

/-! Certificates on subfamilies of a single vertex-disjoint class. Their
supports may share hubs; the certificate union uses disjoint *tails* and the
fact that every hub lies outside the entire physical footprint. -/
namespace EG184.Lifting
open Finset Kernel

structure ClassData (P : Segs) (labels : Family) (lab ok : ℕ → Block) (t : ℕ) : Prop where
  pos : 0 < t
  short : ∀ z ∈ P, z.mid.length ≤ 1
  separate : (P : Set (Path ℕ)).PairwiseDisjoint fun z => z.vs.toFinset
  ports : ∀ x ∈ endsOf P, lab x ∈ labels ∧ Disjoint (ok x) (footOf P)
  supply : ∀ x ∈ endsOf P, ∀ y ∈ endsOf P, x ≠ y → lab x = lab y → t+2 ≤ (ok x ∩ ok y).card

variable {P Q R : Segs} {labels : Family} {lab ok : ℕ → Block} {t : ℕ}

lemma on_segment {p : Path ℕ} {x : ℕ} (hx : x ∈ p.ends) : x ∈ p.vs := by
  rcases (show x = p.first ∨ x = p.last by simpa [Path.ends] using hx) with rfl | rfl <;> simp [Path.vs]
lemma in_ends {p : Path ℕ} (hp : p ∈ Q) {x : ℕ} (hx : x ∈ p.ends) : x ∈ endsOf Q := mem_biUnion.mpr ⟨p,hp,hx⟩
lemma in_foot {p : Path ℕ} (hp : p ∈ Q) {x : ℕ} (hx : x ∈ p.vs) : x ∈ footOf Q :=
  mem_biUnion.mpr ⟨p,hp,List.mem_toFinset.mpr hx⟩
lemma ends_sub_foot (Q : Segs) : endsOf Q ⊆ footOf Q := by
  intro x hx; obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx; exact in_foot hp (on_segment hx)
lemma ends_mono (hs : Q ⊆ R) : endsOf Q ⊆ endsOf R := by
  intro x hx; obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx; exact in_ends (hs hp) hx
lemma foot_mono (hs : Q ⊆ R) : footOf Q ⊆ footOf R := by
  intro x hx; obtain ⟨p,hp,hx⟩ := mem_biUnion.mp hx; exact mem_biUnion.mpr ⟨p,hs hp,hx⟩

lemma ClassData.same_seg (D : ClassData P labels lab ok t) {p q : Path ℕ} (hp : p ∈ P) (hq : q ∈ P)
    {x : ℕ} (hx : x ∈ p.vs) (hx' : x ∈ q.vs) : p = q := by
  by_contra hn; exact disjoint_left.mp (D.separate hp hq hn) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hx')
lemma ClassData.disjoint_foot (D : ClassData P labels lab ok t) (hp : Q ⊆ P) (hr : R ⊆ P) (hd : Disjoint Q R) :
    Disjoint (footOf Q) (footOf R) := by
  apply disjoint_left.mpr; intro x hx hx'
  obtain ⟨p,hp',hx⟩ := mem_biUnion.mp hx; obtain ⟨q,hq',hx'⟩ := mem_biUnion.mp hx'
  have he := D.same_seg (hp hp') (hr hq') (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hx')
  exact disjoint_left.mp hd hp' (he ▸ hq')
lemma ClassData.outside (D : ClassData P labels lab ok t) {x h : ℕ} (hx : x ∈ endsOf P) (hy : h ∈ ok x) : h ∉ footOf P :=
  disjoint_left.mp (D.ports x hx).2 hy

abbrev Spokes := Finset (ℕ × ℕ)
def Legal (Q : Segs) (ok : ℕ → Block) (L : Spokes) : Prop := ∀ z ∈ L, z.1 ∈ endsOf Q ∧ z.2 ∈ ok z.1
def Bill (Q : Segs) (ok : ℕ → Block) (k : ℕ) : Prop := ∃ L, Legal Q ok L ∧ Set.InjOn Prod.fst (L : Set (ℕ × ℕ)) ∧
  Pay (pathBody Q ∪ spokeE L) k

lemma Bill.mono {k j : ℕ} (h : Bill Q ok k) (hk : k ≤ j) : Bill Q ok j := by
  obtain ⟨L,hL,hi,hp⟩ := h; exact ⟨L,hL,hi,hp.mono hk⟩

lemma ClassData.singles (D : ClassData P labels lab ok t) (hQ : Q ⊆ P) : Bill Q ok (2*Q.card) := by
  refine ⟨∅,by simp [Legal],by simp,?_⟩
  simp only [spokeE,image_empty,union_empty]
  apply (Pay.singles _).mono
  rw [Nat.mul_comm]
  apply card_biUnion_le_card_mul; intro p hp
  have hc := walk_card p.simple
  change p.edges.card = _ at hc
  have := D.short p (hQ hp); simp only [List.length_append,List.length_singleton] at hc; omega

/-- Edges assigned to `Q` have a physical vertex in `Q`. Every physical
vertex of the ambient class on such an edge also belongs to `Q`. -/
private lemma owned (D : ClassData P labels lab ok t) (hQ : Q ⊆ P) {L : Spokes} (hl : Legal Q ok L)
    {e : Sym2 ℕ} (he : e ∈ pathBody Q ∪ spokeE L) :
    (∃ x ∈ footOf Q, x ∈ e) ∧ ∀ y ∈ e, y ∈ footOf P → y ∈ footOf Q := by
  rcases mem_union.mp he with he | he
  · obtain ⟨p,hp,hep⟩ := mem_biUnion.mp he
    have all {x} (hx : x ∈ e) : x ∈ footOf Q := in_foot hp (walk_vertices hep hx)
    induction e using Sym2.ind with | _ a b =>
      exact ⟨⟨a,all (Sym2.mem_mk_left ..),Sym2.mem_mk_left ..⟩,fun _ hx _ => all hx⟩
  · obtain ⟨z,hz,rfl⟩ := mem_image.mp he
    obtain ⟨hx,hy⟩ := hl z hz
    have hxQ := ends_sub_foot Q hx
    refine ⟨⟨z.1,hxQ,Sym2.mem_mk_left ..⟩,?_⟩
    intro y hm hyP; rcases Sym2.mem_iff.mp hm with rfl | rfl
    · exact hxQ
    · exact (D.outside (ends_mono hQ hx) hy hyP).elim

open scoped Classical in
/-- Union the certificates, not just their budgets: the oriented spoke set
still has injective first projection, and `Pay.add` gets edge disjointness. -/
lemma ClassData.join (D : ClassData P labels lab ok t) (hQ : Q ⊆ P) (hR : R ⊆ P) (hd : Disjoint Q R)
    {k j : ℕ} (bQ : Bill Q ok k) (bR : Bill R ok j) : Bill (Q ∪ R) ok (k+j) := by
  classical
  obtain ⟨L,hL,iL,pL⟩ := bQ; obtain ⟨M,hM,iM,pM⟩ := bR
  have hf := D.disjoint_foot hQ hR hd
  have apart {x y : ℕ × ℕ} (hx : x ∈ L) (hy : y ∈ M) : x.1 ≠ y.1 := fun eq =>
    disjoint_left.mp hf (ends_sub_foot Q (hL x hx).1) (eq ▸ ends_sub_foot R (hM y hy).1)
  refine ⟨L ∪ M,?_,?_,?_⟩
  · intro z hz; rcases mem_union.mp hz with hz | hz
    · exact ⟨ends_mono subset_union_left (hL z hz).1,(hL z hz).2⟩
    · exact ⟨ends_mono subset_union_right (hM z hz).1,(hM z hz).2⟩
  · intro x hx y hy eq
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    exacts [iL hx hy eq,(apart hx hy eq).elim,(apart hy hx eq.symm).elim,iM hx hy eq]
  · have hdis : Disjoint (pathBody Q ∪ spokeE L) (pathBody R ∪ spokeE M) := by
      apply disjoint_left.mpr; intro e he he'
      obtain ⟨x,hx,hxe⟩ := (owned D hQ hL he).1
      exact disjoint_left.mp hf hx ((owned D hR hM he').2 x hxe (foot_mono hQ hx))
    simpa only [pathBody,spokeE,union_biUnion,image_union,union_assoc,union_left_comm,union_comm] using pL.add pM hdis

end EG184.Lifting
