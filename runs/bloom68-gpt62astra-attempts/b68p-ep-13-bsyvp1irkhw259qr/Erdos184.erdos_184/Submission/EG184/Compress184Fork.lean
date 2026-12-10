import Submission.EG184.Compress184Host
import Submission.EG184.Pure184Pattern

/-! Pair incidences in the fibers of the quotient projection. -/
open SimpleGraph
open scoped Classical
set_option maxHeartbeats 800000
namespace EG184Work.Compress184
open Pure184 (Tile)
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {H T : Finset V} {g : ℕ} {f : H → Fin g}

structure Fork (V : Type*) where
  (x w y : V)

def Fork.tile (t : Fork V) : Tile V := .fork t.x t.w t.y
noncomputable abbrev Fork.edges (t : Fork V) := t.tile.edges
noncomputable abbrev Fork.verts (t : Fork V) := t.tile.verts

structure Fork.Good (t : Fork V) (H T : Finset V) {g : ℕ} (f : H → Fin g) : Prop where
  ne : t.x ≠ t.y
  out : t.w ∉ H
  same : ∃ c, label H T f t.x = .inr (.inr c) ∧ label H T f t.y = .inr (.inr c)

@[simp] theorem label_exterior {v : V} (w : ↥(Hᶜ : Finset V)) :
    label H T f v = .inl w ↔ v = w.val := by
  by_cases h : v ∈ H
  · have ne : v ≠ w.val := fun e ↦ Finset.mem_compl.mp w.prop (e ▸ h)
    simp [label,h,ne];split_ifs <;> simp
  · simp [label,h,Subtype.ext_iff]

theorem orient_out {e : Sym2 V} (h : e ∈ (G \ block G H).edgeFinset) :
    ∃ x w : V, w ∉ H ∧ e = s(x,w) := by
  induction e using Sym2.ind with | h a b =>
  obtain ⟨adj,n⟩ := (mem_edgeFinset.mp h : (G \ block G H).Adj a b)
  by_cases hb : b ∈ H
  · exact ⟨b,a,fun ha ↦ n (block_adj.mpr ⟨adj,ha,hb⟩),Sym2.eq_swap⟩
  · exact ⟨a,b,hb,rfl⟩

theorem dup_fork {E : Finset (Sym2 V)} (sub : E ⊆ (G \ block G H).edgeFinset)
    {a b : Sym2 V} (ha : a ∈ E) (hb : b ∈ E) (hn : a ≠ b)
    (eq : Sym2.map (label H T f) a = Sym2.map (label H T f) b) :
    ∃ t : Fork V, t.Good H T f ∧ t.edges ⊆ E := by
  obtain ⟨x,w,hw,rfl⟩ := orient_out (sub ha)
  obtain ⟨y,z,hz,rfl⟩ := orient_out (sub hb)
  let L := label H T f
  have ew : L w = Sum.inl ⟨w,Finset.mem_compl.mpr hw⟩ := label_exterior _ |>.mpr rfl
  have ez : L z = Sum.inl ⟨z,Finset.mem_compl.mpr hz⟩ := label_exterior _ |>.mpr rfl
  rcases Sym2.eq_iff.mp eq with ⟨hxy,hwz⟩|⟨hxz,hwy⟩
  · have h : w=z := (label_exterior ⟨z,Finset.mem_compl.mpr hz⟩).mp (hwz.trans ez); subst z
    have ne : x≠y := fun e ↦ hn (e ▸ rfl)
    obtain ⟨c,hc⟩ := label_pair hxy ne
    exact ⟨⟨x,w,y⟩,⟨ne,hw,c,hc,hxy ▸ hc⟩,by simpa [Fork.edges,Fork.tile,Tile.edges,Finset.insert_subset_iff,Finset.singleton_subset_iff,Sym2.eq_swap (a:=w) (b:=y)] using And.intro ha hb⟩
  · have h1 : x=z := (label_exterior ⟨z,Finset.mem_compl.mpr hz⟩).mp (hxz.trans ez)
    have h2 : y=w := (label_exterior ⟨w,Finset.mem_compl.mpr hw⟩).mp (hwy.symm.trans ew)
    subst x;subst y;exact (hn Sym2.eq_swap).elim

/-- Removing a pair leaves a disjoint ordinary inventory. When no pair can be
removed the physical edges project injectively, not merely surjectively. -/
theorem extract (E : Finset (Sym2 V)) (sub : E ⊆ (G \ block G H).edgeFinset) (T : Finset V) (f : H → Fin g) :
    ∃ (U : Finset (Fork V)) (K : Finset (Sym2 V)), (∀ t ∈ U, t.Good H T f) ∧
      (U : Set (Fork V)).PairwiseDisjoint Fork.edges ∧ Disjoint (U.biUnion Fork.edges) K ∧
      U.biUnion Fork.edges ∪ K = E ∧ Set.InjOn (Sym2.map (label H T f)) K := by
  classical
  by_cases hi : Set.InjOn (Sym2.map (label H T f)) E
  · exact ⟨∅,E,by simp,by simp,by simp,by simp,hi⟩
  · unfold Set.InjOn at hi; push Not at hi
    obtain ⟨a,ha,b,hb,eq,ne⟩ := hi
    obtain ⟨t,hgood,ht⟩ := dup_fork sub ha hb ne eq
    let E' := E \ t.edges
    have lt : E'.card < E.card := Finset.card_lt_card (Finset.sdiff_ssubset ht t.tile.edges_nonempty)
    obtain ⟨U,K,good,dis,rem,cov,inj⟩ := extract E' (Finset.sdiff_subset.trans sub) T f
    have sep : Disjoint t.edges (U.biUnion Fork.edges ∪ K) := by rw [cov];exact Finset.disjoint_sdiff
    refine ⟨insert t U,K,fun u hu ↦ (Finset.mem_insert.mp hu).elim (fun e ↦ e ▸ hgood) (good _),?_,?_,?_,inj⟩
    · rw [Finset.coe_insert,Set.pairwiseDisjoint_insert]; refine ⟨dis,fun u hu _ ↦ sep.mono_right ?_⟩
      exact (Finset.subset_biUnion_of_mem Fork.edges hu).trans Finset.subset_union_left
    · rw [Finset.biUnion_insert,Finset.disjoint_union_left];exact ⟨sep.mono_right Finset.subset_union_right,rem⟩
    · rw [Finset.biUnion_insert,Finset.union_assoc,cov,Finset.union_sdiff_of_subset ht]
termination_by E.card

omit [Fintype V] in
theorem size_cells (f : H → Fin g) : ∑ c, (cell f c).card = H.card := by
  simp only [cell,Finset.card_map]
  simpa using (Finset.card_eq_sum_card_fiberwise (s:=Finset.univ) (t:=Finset.univ) (f:=f) (by simp)).symm

/-- A palette per *normal* part, with no dependence on exterior order. -/
theorem colors (f : H → Fin g) (r : ℕ) (U : Finset (Fork V))
    (hotSub : hot G H r ⊆ T) (good : ∀ t ∈ U, t.Good H T f)
    (sep : (U : Set (Fork V)).PairwiseDisjoint Fork.edges) (sub : U.biUnion Fork.edges ⊆ (G \ block G H).edgeFinset) :
    ∃ (n : ℕ) (col : U → Fin n), n ≤ g*(2*r+1) + H.card ∧
      (∀ a b : U, col a = col b → label H T f a.val.x = label H T f b.val.x) ∧
      ∀ a b : U, a ≠ b → col a = col b → Disjoint a.val.verts b.val.verts := by
  classical
  let c (t : U) := (good t t.prop).same.choose
  have lx (a : U) : label H T f a.val.x = Sum.inr (.inr (c a)) := (good a a.prop).same.choose_spec.1
  have ly (a : U) : label H T f a.val.y = Sum.inr (.inr (c a)) := (good a a.prop).same.choose_spec.2
  have core {v : V} {c : Fin g} (h : label H T f v = .inr (.inr c)) : v ∈ H := by
    obtain ⟨w,_,eq⟩ := Finset.mem_map.mp (label_virtual.mp h).1;exact eq ▸ w.prop
  have hcross {a : U} {e} (h : e ∈ a.val.edges) : e ∈ (cross G H).edgeFinset := by
    have he := mem_edgeFinset.mp (sub (Finset.mem_biUnion.mpr ⟨_,a.prop,h⟩))
    rcases (show e=s(a.val.x,a.val.w) ∨ e=s(a.val.w,a.val.y) by simpa [Fork.edges,Fork.tile,Tile.edges] using h) with rfl|rfl
    · exact mem_edgeFinset.mpr ⟨he.1,by have := core (lx a);have := (good a a.prop).out; tauto⟩
    · exact mem_edgeFinset.mpr ⟨he.1,by have := core (ly a);have := (good a a.prop).out; tauto⟩
  let atV (v : V) := Finset.univ.filter fun a : U ↦ v ∈ a.val.verts
  have normal {v : V} {d : Fin g} (h : label H T f v = .inr (.inr d)) : (atV v).card ≤ r := by
    have d : (cross G H).degree v ≤ r := le_of_not_gt fun h' ↦ (label_virtual.mp h).2 (hotSub (mem_hot.mpr ⟨core h,h'⟩))
    apply le_trans _ d; rw [←card_incidenceFinset_eq_degree]
    apply Pure184.card_by_witness _ _ (fun a : U ↦ a.val.edges)
    · exact fun a _ b _ hn ↦ sep a.prop b.prop (fun e ↦ hn (Subtype.ext e))
    · intro a ha; obtain ⟨e,he,hit⟩ := a.val.tile.incident (Finset.mem_filter.mp ha).2
      exact ⟨e,he,((cross G H).mem_incidenceFinset ..).mpr ⟨mem_edgeFinset.mp (hcross he),hit⟩⟩
  let centers (a : U) := Finset.univ.filter fun b : U ↦ b.val.w = a.val.w ∧ c b = c a
  have mid (a : U) : (centers a).card ≤ (cell f (c a)).card := by
    apply Finset.card_le_card_of_injOn (fun b : U ↦ b.val.x)
    · intro b hb; rw [←(Finset.mem_filter.mp hb).2.2]; exact (label_virtual.mp (lx b)).1
    · intro b hb d hd eq; by_contra hn
      have hw := (Finset.mem_filter.mp hb).2.1.trans (Finset.mem_filter.mp hd).2.1.symm
      change b.val.x = d.val.x at eq
      refine Finset.disjoint_left.mp (sep b.prop d.prop (fun e ↦ hn (Subtype.ext e))) (show s(b.val.x,b.val.w) ∈ b.val.edges from ?_) ?_
      · simp [Fork.edges,Fork.tile,Tile.edges]
      · simp [Fork.edges,Fork.tile,Tile.edges,eq,hw]
  let cap (d) := (2*r+1) + (cell f d).card
  have enough (a : U) (_ : a ∈ Finset.univ) : (Finset.univ.filter (fun b : U ↦ c b = c a ∧ ¬ Disjoint a.val.verts b.val.verts)).card < cap (c a) := by
    let S := Finset.univ.filter (fun b : U ↦ c b = c a ∧ ¬ Disjoint a.val.verts b.val.verts)
    have incl : S ⊆ (atV a.val.x ∪ atV a.val.y) ∪ centers a := by
      intro b hb; obtain ⟨hk,hd⟩ := (Finset.mem_filter.mp hb).2
      obtain ⟨v,ha,hb'⟩ := Finset.not_disjoint_iff.mp hd
      simp only [Fork.verts,Fork.tile,Tile.verts,Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl|rfl|rfl
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩))
      · have hw := (good a a.prop).out; have hx := core (lx b); have hy := core (ly b)
        simp only [Fork.verts,Fork.tile,Tile.verts,Finset.mem_insert,Finset.mem_singleton] at hb'
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rcases hb' with e|e|e; exact (hw (e ▸ hx)).elim; exact e.symm; exact (hw (e ▸ hy)).elim,hk⟩)
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb'⟩))
    have bound := (Finset.card_le_card incl).trans ((Finset.card_union_le ..).trans (Nat.add_le_add (Finset.card_union_le ..) (mid a)))
    change S.card < _; dsimp [cap];have := normal (lx a);have := normal (ly a);omega
  obtain ⟨n,hn,df⟩ := Pure184.fiber_color Finset.univ c cap (fun a : U ↦ a.val.verts) (by
    intro a ha;convert enough a ha using 1;congr 1;ext;simp)
  let C := Σ d, Fin (cap d)
  let p (a : U) : C := ⟨c a,n a,hn a (Finset.mem_univ _)⟩
  have card : Fintype.card C = g*(2*r+1) + H.card := by
    change Fintype.card (Σ d, Fin (cap d)) = _
    simp only [Fintype.card_sigma,Fintype.card_fin,cap,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,smul_eq_mul,size_cells];ring
  refine ⟨Fintype.card C,fun a ↦ Fintype.equivFin C (p a),card.le,?_,?_⟩
  · intro a b eq; rw [lx,lx];exact congrArg _ (congrArg _ (congrArg Sigma.fst ((Fintype.equivFin C).injective eq)))
  · intro a b ne eq; have h := (Fintype.equivFin C).injective eq
    exact df a (Finset.mem_univ _) b (Finset.mem_univ _) ne (congrArg Sigma.fst h) (congrArg (fun t : C ↦ t.2.val) h)

end EG184Work.Compress184
