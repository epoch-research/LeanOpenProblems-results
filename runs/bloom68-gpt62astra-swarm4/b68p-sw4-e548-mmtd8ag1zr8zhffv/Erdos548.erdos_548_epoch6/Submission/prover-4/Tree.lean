import FormalConjecturesUtil

/-! # Induction for a tree with an oriented distinguished edge

Every step is either extension by a leaf at a distinguished endpoint, or gluing
across the distinguished edge. The bounds for counting eligible sets are kept
abstract in `FrontierLaws`.
-/

namespace Erdos548

open SimpleGraph Finset Function

variable {V W : Type*}

/-- Interior-set predicates, indexed by the two ordered images of a marked edge. -/
abbrev DartPred (W : Type*) := W → W → Finset W → Prop

/-- The four local rules that the bad-dart count must obey. -/
structure FrontierLaws [DecidableEq W] (G : SimpleGraph W) (bad : DartPred W → ℕ)
    (budget : ℕ) : Prop where
  edge (P : DartPred W) : (∀ u v, G.Adj u v → ∀ S, P u v S) → bad P = 0
  flip (P : DartPred W) : bad (fun u v => P v u) = bad P
  leaf (P Q : DartPred W) : (∀ u v x S R, G.Adj u v → u ∉ S → v ∉ S → x ∈ S → R ⊆ S →
    P x v R → Q u v S) → bad Q ≤ bad P + budget
  glue (A B C : DartPred W) : (∀ u v S R, Disjoint S R → A u v S → B u v R → C u v (S ∪ R)) →
    (∀ u v, Monotone (C u v)) → bad C ≤ bad A + bad B

/-- A copy of a labelled tree with the given endpoints, all interior vertices landing in `S`. -/
def hasCopy (T : SimpleGraph V) (G : SimpleGraph W) (a b : V) : DartPred W :=
  fun u v S => ∃ f : T.Copy G, f a = u ∧ f b = v ∧ ∀ z, z ≠ a → z ≠ b → f z ∈ S

lemma hasCopy_flip (T : SimpleGraph V) (G : SimpleGraph W) (a b : V) :
    (fun u v => hasCopy T G a b v u) = hasCopy T G b a := by
  funext u v S; apply propext
  constructor <;> rintro ⟨f,ha,hb,hf⟩ <;> exact ⟨f,hb,ha,fun z h₁ h₂ => hf z h₂ h₁⟩

lemma hasCopy_mono (T : SimpleGraph V) (G : SimpleGraph W) (a b : V) (u v : W) :
    Monotone (hasCopy T G a b u v) := by
  intro S R hSR h
  obtain ⟨f,ha,hb,hf⟩ := h
  exact ⟨f,ha,hb,fun z h₁ h₂ => hSR (hf z h₁ h₂)⟩

/-- The two edge-rooted parts of a tree split across an internal edge. -/
structure MarkedCut (T : SimpleGraph V) (a b : V) where
  L : Set V
  R : Set V
  aL : a ∈ L
  bL : b ∈ L
  aR : a ∈ R
  bR : b ∈ R
  cover (z : V) : z ∈ L ∨ z ∈ R
  meet (z : V) : z ∈ L → z ∈ R → z = a ∨ z = b
  edges {x y : V} : T.Adj x y → (x ∈ L ∧ y ∈ L) ∨ (x ∈ R ∧ y ∈ R)
  treeL : (T.induce L).IsTree
  treeR : (T.induce R).IsTree
  missL : ∃ z, z ∉ L
  missR : ∃ z, z ∉ R

private lemma closed_of_walk {T : SimpleGraph V} {P : V → Prop}
    (h : ∀ x y, P x → T.Adj x y → P y) {x y : V} (w : T.Walk x y) (hx : P x) : P y := by
  induction w with
  | nil => exact hx
  | cons hxy _ ih => exact ih (h _ _ hx hxy)

/-- Remove the marked edge, and then put both endpoints back into each component. -/
lemma exists_markedCut (T : SimpleGraph V) (hT : T.IsTree) {a b : V} (hab : T.Adj a b)
    (ha : ∃ x ≠ b, T.Adj a x) (hb : ∃ y ≠ a, T.Adj b y) : Nonempty (MarkedCut T a b) := by
  classical
  let H := T.deleteEdges {s(a,b)}
  let A := H.connectedComponentMk a
  let B := H.connectedComponentMk b
  have hAB : A ≠ B := fun he => isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp
    hT.isAcyclic hab) (ConnectedComponent.exact he)
  have haA : a ∈ A.supp := (A.mem_supp_iff _).mpr rfl
  have hbB : b ∈ B.supp := (B.mem_supp_iff _).mpr rfl
  have hdis (z : V) : z ∈ A.supp → z ∉ B.supp := fun x y =>
    hAB (((A.mem_supp_iff _).mp x).symm.trans ((B.mem_supp_iff _).mp y))
  have move (x y : V) (hx : x ∈ A.supp ∨ x ∈ B.supp) (hxy : T.Adj x y) : y ∈ A.supp ∨ y ∈ B.supp := by
    by_cases he : s(x,y) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨_,rfl⟩ | ⟨_,rfl⟩
      · exact .inr hbB
      · exact .inl haA
    have had : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
    exact hx.imp (A.mem_supp_congr_adj had).mp (B.mem_supp_congr_adj had).mp
  have cov (z : V) : z ∈ A.supp ∨ z ∈ B.supp :=
    closed_of_walk move (hT.connected a z).some (.inl haA)
  let L := A.supp ∪ {b}
  let R := B.supp ∪ {a}
  have hcA : (T.induce A.supp).Connected := A.connected_toSimpleGraph.mono
    (fun _ _ h => (deleteEdges_le _ : H ≤ T) h)
  have hcB : (T.induce B.supp).Connected := B.connected_toSimpleGraph.mono
    (fun _ _ h => (deleteEdges_le _ : H ≤ T) h)
  have hL : (T.induce L).Connected := connected_induce_union hcA.preconnected
    Preconnected.of_subsingleton haA (Set.mem_singleton _) hab
  have hR : (T.induce R).Connected := connected_induce_union hcB.preconnected
    Preconnected.of_subsingleton hbB (Set.mem_singleton _) hab.symm
  refine ⟨⟨L,R,.inl haA,.inr rfl,.inr rfl,.inl hbB,
    fun z => (cov z).imp Or.inl Or.inl,?_,?_,⟨hL,hT.isAcyclic.induce L⟩,⟨hR,hT.isAcyclic.induce R⟩,?_,?_⟩⟩
  · intro z hzL hzR
    rcases hzL with hzA | hzb <;> rcases hzR with hzB | hza
    · exact False.elim (hdis _ hzA hzB)
    · exact .inl hza
    · exact .inr hzb
    · exact .inl hza
  · intro x y hxy
    by_cases he : s(x,y) = s(a,b)
    · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact .inl ⟨.inl haA,.inr rfl⟩
      · exact .inl ⟨.inr rfl,.inl haA⟩
    have had : H.Adj x y := deleteEdges_adj.mpr ⟨hxy, he⟩
    rcases cov x with h | h
    · exact .inl ⟨.inl h,.inl ((A.mem_supp_congr_adj had).mp h)⟩
    · exact .inr ⟨.inl h,.inl ((B.mem_supp_congr_adj had).mp h)⟩
  · obtain ⟨z,hza,hbz⟩ := hb
    have had : H.Adj b z := deleteEdges_adj.mpr ⟨hbz,by simp [hab.ne',hza]⟩
    exact ⟨z,fun h => h.elim (fun hz => hdis z hz ((B.mem_supp_congr_adj had).mp hbB)) hbz.ne'⟩
  · obtain ⟨z,hzb,haz⟩ := ha
    have had : H.Adj a z := deleteEdges_adj.mpr ⟨haz,by simp [hab.ne,hzb]⟩
    exact ⟨z,fun h => h.elim (hdis z ((A.mem_supp_congr_adj had).mp haA)) haz.ne'⟩

private lemma card_lt_of_missing [Fintype V] (S : Set V) [Fintype S] (h : ∃ z, z∉S) :
    Fintype.card S < Fintype.card V := by
  obtain ⟨z,hz⟩ := h
  apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
  intro hs; obtain ⟨x,hx⟩ := hs z; exact hz (hx ▸ x.2)

lemma MarkedCut.card_sum [Fintype V] {T : SimpleGraph V} {a b : V}
    (h : MarkedCut T a b) [Fintype h.L] [Fintype h.R] (hab : a ≠ b) :
    Fintype.card h.L + Fintype.card h.R = Fintype.card V + 2 := by
  classical
  have hu : h.L.toFinset ∪ h.R.toFinset = univ := by ext z; simpa using h.cover z
  have hi : h.L.toFinset ∩ h.R.toFinset = {a,b} := by
    ext z; simp only [mem_inter, Set.mem_toFinset, mem_insert, mem_singleton]
    refine ⟨fun h' => h.meet z h'.1 h'.2, ?_⟩
    rintro (he|he)
    · rw [he]; exact ⟨h.aL,h.aR⟩
    · rw [he]; exact ⟨h.bL,h.bR⟩
  simpa only [hu, hi, card_univ, card_pair hab, Set.toFinset_card] using
    (card_union_add_card_inter h.L.toFinset h.R.toFinset).symm

/-- Glue two compatible copies. Only their two marked endpoints can agree,
since the other images are in the given disjoint finite sets. -/
lemma MarkedCut.glue_hasCopy [DecidableEq W] {T : SimpleGraph V} (G : SimpleGraph W)
    {a b : V} (h : MarkedCut T a b) (u v : W) (S R : Finset W) (hd : Disjoint S R)
    (hL : hasCopy (T.induce h.L) G ⟨a,h.aL⟩ ⟨b,h.bL⟩ u v S)
    (hR : hasCopy (T.induce h.R) G ⟨a,h.aR⟩ ⟨b,h.bR⟩ u v R) : hasCopy T G a b u v (S ∪ R) := by
  classical
  obtain ⟨f,fa,fb,hf⟩ := hL
  obtain ⟨g,ga,gb,hg⟩ := hR
  let F (z : V) := if hz : z ∈ h.L then f ⟨z,hz⟩ else g ⟨z,(h.cover z).resolve_left hz⟩
  have cf (z : h.L) : F z = f z := by simp [F,z.property]
  have cg (z : h.R) : F z = g z := by
    by_cases hz : z.val ∈ h.L
    · obtain hza | hzb := h.meet z hz z.property
      · have e : z = ⟨a,h.aR⟩ := Subtype.ext hza
        rw [e]; exact (cf ⟨a,h.aL⟩).trans (fa.trans ga.symm)
      · have e : z = ⟨b,h.bR⟩ := Subtype.ext hzb
        rw [e]; exact (cf ⟨b,h.bL⟩).trans (fb.trans gb.symm)
    · simp [F,hz]
  have fhom {x y : V} (hxy : T.Adj x y) : G.Adj (F x) (F y) := by
    obtain hxy' | hxy' := h.edges hxy
    · rw [cf ⟨x,hxy'.1⟩,cf ⟨y,hxy'.2⟩]
      exact f.toHom.map_adj (show (T.induce h.L).Adj _ _ from hxy)
    · rw [cg ⟨x,hxy'.1⟩,cg ⟨y,hxy'.2⟩]
      exact g.toHom.map_adj (show (T.induce h.R).Adj _ _ from hxy)
  have injL {x y : V} (hx : x∈h.L) (hy : y∈h.L) (he : F x = F y) : x=y := by
    rw [cf ⟨x,hx⟩,cf ⟨y,hy⟩] at he
    exact congr_arg Subtype.val (f.injective he)
  have injR {x y : V} (hx : x∈h.R) (hy : y∈h.R) (he : F x = F y) : x=y := by
    rw [cg ⟨x,hx⟩,cg ⟨y,hy⟩] at he
    exact congr_arg Subtype.val (g.injective he)
  have injLR {x y : V} (hx : x∈h.L) (hy : y∈h.R) (he : F x = F y) : x=y := by
    by_cases hxa : x=a
    · exact injR (hxa ▸ h.aR) hy he
    by_cases hxb : x=b
    · exact injR (hxb ▸ h.bR) hy he
    by_cases hya : y=a
    · exact injL hx (hya ▸ h.aL) he
    by_cases hyb : y=b
    · exact injL hx (hyb ▸ h.bL) he
    have h₁ := hf ⟨x,hx⟩ (fun e => hxa (congr_arg Subtype.val e)) (fun e => hxb (congr_arg Subtype.val e))
    have h₂ := hg ⟨y,hy⟩ (fun e => hya (congr_arg Subtype.val e)) (fun e => hyb (congr_arg Subtype.val e))
    rw [cf ⟨x,hx⟩,cg ⟨y,hy⟩] at he
    exact False.elim (disjoint_left.mp hd (he ▸ h₁) h₂)
  have Finj : Injective F := by
    intro x y he
    rcases h.cover x with hx|hx <;> rcases h.cover y with hy|hy
    · exact injL hx hy he
    · exact injLR hx hy he
    · exact (injLR hy hx he.symm).symm
    · exact injR hx hy he
  refine ⟨⟨⟨F,fhom⟩,Finj⟩,(cf ⟨a,h.aL⟩).trans fa,(cf ⟨b,h.bL⟩).trans fb, ?_⟩
  intro z hza hzb; change F z ∈ S ∪ R
  rcases h.cover z with hz|hz
  · rw [cf ⟨z,hz⟩]; apply mem_union_left
    exact hf _ (fun e => hza (congr_arg Subtype.val e)) (fun e => hzb (congr_arg Subtype.val e))
  · rw [cg ⟨z,hz⟩]; apply mem_union_right
    exact hg _ (fun e => hza (congr_arg Subtype.val e)) (fun e => hzb (congr_arg Subtype.val e))

private lemma hasCopy_two (T : SimpleGraph V) (G : SimpleGraph W) {a b : V}
    (hab : a ≠ b) (h : ∀ z, z=a ∨ z=b) {u v : W} (huv : G.Adj u v) (S : Finset W) :
    hasCopy T G a b u v S := by
  classical
  let f (z : V) := if z=a then u else v
  have fa : f a = u := by simp [f]
  have fb : f b = v := by simp [f,hab.symm]
  have hom {x y} (hxy : T.Adj x y) : G.Adj (f x) (f y) := by
    rcases h x with rfl|rfl <;> rcases h y with rfl|rfl
    · exact False.elim (hxy.ne rfl)
    · simpa only [fa,fb] using huv
    · simpa only [fa,fb] using huv.symm
    · exact False.elim (hxy.ne rfl)
  have inj : Injective f := by
    intro x y he
    rcases h x with rfl|rfl <;> rcases h y with rfl|rfl
    · rfl
    · exact False.elim (huv.ne (fa.symm.trans (he.trans fb)))
    · exact False.elim (huv.ne' (fb.symm.trans (he.trans fa)))
    · rfl
  exact ⟨⟨⟨f,hom⟩,inj⟩,fa,fb,fun z hz hz' => False.elim ((h z).elim hz hz')⟩

/-- The old left endpoint and all other non-right vertices land strictly in
the available set. Therefore a new marked leaf can be placed outside that set. -/
private lemma extend_marked_leaf (T : SimpleGraph V) (G : SimpleGraph W) {a b c : V}
    (hab : T.Adj a b) (hleaf : ∀ z, T.Adj a z → z=b) (hca : c ≠ a)
    (u v x : W) (S R : Finset W) (huv : G.Adj u v) (hu : u ∉ S) (hx : x ∈ S)
    (hRS : R ⊆ S) :
    hasCopy (T.induce {a}ᶜ) G ⟨c,hca⟩ ⟨b,hab.ne'⟩ x v R → hasCopy T G a b u v S := by
  classical
  let D : Set V := {a}ᶜ
  let b' : D := ⟨b,hab.ne'⟩
  let c' : D := ⟨c,hca⟩
  rintro ⟨f,fc,fb,hf⟩
  have interior (z : D) (hz : z ≠ b') : f z ∈ S := by
    by_cases hc : z=c'
    · simpa only [hc,show f c' = x from fc] using hx
    · exact hRS (hf z hc hz)
  have fresh (z : D) : u ≠ f z := by
    by_cases hz : z=b'
    · simpa only [hz,show f b' = v from fb] using huv.ne
    · intro he; exact hu (he ▸ interior z hz)
  let F (z : V) := if hz : z=a then u else f ⟨z,hz⟩
  have Fa : F a = u := by simp [F]
  have ctr (z : D) : F z = f z := by
    rcases z with ⟨z,hz⟩; exact dif_neg (show z ≠ a from hz)
  have Fb : F b = v := (ctr b').trans fb
  have Finj : Injective F := by
    intro z y hzy
    by_cases hz : z = a <;> by_cases hy : y = a
    · exact hz.trans hy.symm
    · exact False.elim (fresh ⟨y,hy⟩ (by simpa only [hz,Fa,ctr ⟨y,hy⟩] using hzy))
    · exact False.elim (fresh ⟨z,hz⟩ (by simpa only [hy,Fa,ctr ⟨z,hz⟩] using hzy.symm))
    · rw [ctr ⟨z,hz⟩,ctr ⟨y,hy⟩] at hzy; exact congr_arg Subtype.val (f.injective hzy)
  have Fhom {z y} (hzy : T.Adj z y) : G.Adj (F z) (F y) := by
    by_cases hz : z=a
    · have hy := hleaf y (hz ▸ hzy); simpa only [hz,hy,Fa,Fb] using huv
    by_cases hy : y=a
    · have hz' := hleaf z (hy ▸ hzy.symm); simpa only [hz',hy,Fa,Fb] using huv.symm
    rw [ctr ⟨z,hz⟩,ctr ⟨y,hy⟩]; exact f.toHom.map_adj (show (T.induce D).Adj _ _ from hzy)
  refine ⟨⟨⟨F,Fhom⟩,Finj⟩,Fa,Fb,?_⟩
  intro z hza hzb; change F z ∈ S
  rw [ctr ⟨z,hza⟩]
  exact interior _ (fun he => hzb (congr_arg Subtype.val he))

universe vsrc

/-- The budget lost at a single marked leaf is `budget`; when an edge is
internal, the budgets for the two rooted pieces add. -/
theorem tree_bad_bound_aux [DecidableEq W] (G : SimpleGraph W) (bad : DartPred W → ℕ)
    (budget : ℕ) (laws : FrontierLaws G bad budget) : ∀ m (V : Type vsrc) [Fintype V]
    (T : SimpleGraph V), T.IsTree → ∀ a b, T.Adj a b → Fintype.card V = m →
    bad (hasCopy T G a b) ≤ (m-2)*budget := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro V _ T hT a b hab hm
    have leafcase (p q : V) (hpq : T.Adj p q) (hp : ¬ ∃ x ≠ q, T.Adj p x)
        (hq : ∃ c ≠ p, T.Adj q c) : bad (hasCopy T G p q) ≤ (m-2)*budget := by
      let D : Set V := {p}ᶜ
      obtain ⟨c,hcp,hqc⟩ := hq
      have hsmall : Fintype.card D < m := hm ▸ card_lt_of_missing D ⟨p,by simp [D]⟩
      have only (z : V) (hz : T.Adj p z) : z=q := by by_contra h; exact hp ⟨z,h,hz⟩
      have hdeg : T.degree p = 1 := degree_eq_one_iff_existsUnique_adj.mpr ⟨q,hpq,only⟩
      have ht : (T.induce D).IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hdeg,hT.isAcyclic.induce D⟩
      let c' : D := ⟨c,hcp⟩; let q' : D := ⟨q,hpq.ne'⟩
      have hcq : (T.induce D).Adj c' q' := hqc.symm
      let P := hasCopy (T.induce D) G c' q'
      have ho : bad P ≤ (Fintype.card D-2)*budget := ih _ hsmall D (T.induce D) ht c' q' hcq rfl
      have hs := laws.leaf P (hasCopy T G p q) (fun u v x S R huv hu _ hx hRS =>
        extend_marked_leaf T G hpq only hcp u v x S R huv hu hx hRS)
      have he : Fintype.card D = m-1 := by
        change Fintype.card ↑(({p} : Set V)ᶜ) = m-1
        rw [Fintype.card_compl_set]; simpa only [Fintype.card_unique] using congr_arg (·-1) hm
      have htwo : 1 < Fintype.card D := Fintype.one_lt_card_iff.mpr ⟨c',q',hcq.ne⟩
      have hval : Fintype.card D - 2 + 1 = m - 2 := by omega
      calc
        bad (hasCopy T G p q) ≤ bad P + budget := hs
        _ ≤ (Fintype.card D-2)*budget+budget := Nat.add_le_add_right ho budget
        _ = (m-2)*budget := by rw [←hval,Nat.add_mul,one_mul]
    by_cases ha : ∃ x ≠ b, T.Adj a x
    · by_cases hb : ∃ y ≠ a, T.Adj b y
      · obtain ⟨cut⟩ := exists_markedCut T hT hab ha hb
        let A := hasCopy (T.induce cut.L) G ⟨a,cut.aL⟩ ⟨b,cut.bL⟩
        let B := hasCopy (T.induce cut.R) G ⟨a,cut.aR⟩ ⟨b,cut.bR⟩
        have la : Fintype.card cut.L < m := hm ▸ card_lt_of_missing _ cut.missL
        have lb : Fintype.card cut.R < m := hm ▸ card_lt_of_missing _ cut.missR
        have h₁ : (T.induce cut.L).Adj ⟨a,cut.aL⟩ ⟨b,cut.bL⟩ := hab
        have h₂ : (T.induce cut.R).Adj ⟨a,cut.aR⟩ ⟨b,cut.bR⟩ := hab
        have ba : bad A ≤ (Fintype.card cut.L-2)*budget := ih _ la _ _ cut.treeL _ _ h₁ rfl
        have bb : bad B ≤ (Fintype.card cut.R-2)*budget := ih _ lb _ _ cut.treeR _ _ h₂ rfl
        have hs := cut.card_sum hab.ne
        have ha' : 1 < Fintype.card cut.L := Fintype.one_lt_card_iff.mpr ⟨_,_,h₁.ne⟩
        have hb' : 1 < Fintype.card cut.R := Fintype.one_lt_card_iff.mpr ⟨_,_,h₂.ne⟩
        have hm' : Fintype.card cut.L - 2 + (Fintype.card cut.R - 2) = m - 2 := by omega
        calc
          bad (hasCopy T G a b) ≤ bad A + bad B := laws.glue A B _ (cut.glue_hasCopy G) (hasCopy_mono T G a b)
          _ ≤ _ := Nat.add_le_add ba bb
          _ = (m-2)*budget := by rw [←Nat.add_mul,hm']
      · have hflip := laws.flip (hasCopy T G a b)
        rw [hasCopy_flip] at hflip; rw [←hflip]
        exact leafcase b a hab.symm hb ha
    · by_cases hb : ∃ y ≠ a, T.Adj b y
      · exact leafcase a b hab ha hb
      · have move (x y : V) (hx : x=a ∨ x=b) (hy : T.Adj x y) : y=a ∨ y=b := by
          rcases hx with rfl|rfl
          · exact .inr (by by_contra he; exact ha ⟨y,he,hy⟩)
          · exact .inl (by by_contra he; exact hb ⟨y,he,hy⟩)
        have two (z : V) : z=a ∨ z=b := closed_of_walk move (hT.connected a z).some (.inl rfl)
        rw [laws.edge _ (fun _ _ huv S => hasCopy_two T G hab.ne two huv S)]
        exact Nat.zero_le _

/-- The total bad-dart count of a marked tree is proportional to at most the
number of its interior vertices. -/
theorem tree_bad_bound [Fintype V] [DecidableEq W] (T : SimpleGraph V) (hT : T.IsTree)
    (G : SimpleGraph W) (bad : DartPred W → ℕ) (budget : ℕ) (laws : FrontierLaws G bad budget)
    (a b : V) (h : T.Adj a b) : bad (hasCopy T G a b) ≤ (Fintype.card V-2)*budget :=
  tree_bad_bound_aux G bad budget laws _ V T hT a b h rfl

/-- With the natural normalizing factor, the bound for the bad-dart count gives
the strict Erdős–Sós inequality. -/
theorem erdos_548_of_frontier (n k : ℕ) (hk : k+1 ≤ n) (G : SimpleGraph (Fin n))
    (H : ((k : ℚ) - 1) / 2 * n + 1 ≤ (G.edgeSet.ncard : ℚ))
    (T : SimpleGraph (Fin (k+1))) (hT : T.IsTree) (bad : DartPred (Fin n) → ℕ)
    (laws : FrontierLaws G bad (n*(n-1).factorial))
    (full : ∀ P, (∀ u v S, ¬ P u v S) → bad P = 2*G.edgeSet.ncard*(n-1).factorial) :
    T.IsContained G := by
  classical
  cases k with
  | zero =>
    have ht : T=⊥ := by ext u v; have he : u=v := Fin.ext (by omega); simp [he]
    rw [ht,bot_isContained_iff_card_le]; simpa using hk
  | succ k =>
    have hn : 1 < Fintype.card (Fin (k+1+1)) := by simp
    let : Nontrivial (Fin (k+1+1)) := Fintype.one_lt_card_iff_nontrivial.mp hn
    let a : Fin (k+1+1) := 0
    obtain ⟨b,hab⟩ := hT.preconnected.exists_adj_of_nontrivial a
    have hb := tree_bad_bound T hT G bad _ laws a b hab
    by_contra hneg
    rw [full _ (fun _ _ _ h => by obtain ⟨f,_⟩ := h; exact hneg ⟨f⟩)] at hb
    simp only [Fintype.card_fin] at hb
    have hb' : 2*G.edgeSet.ncard ≤ k*n := by
      apply (Nat.mul_le_mul_right_iff (Nat.factorial_pos (n-1))).mp
      calc
        2*G.edgeSet.ncard*(n-1).factorial ≤ _ := hb
        _ = k*n*(n-1).factorial := by
          rw [show k+1+1-2=k by omega,Nat.mul_assoc]
    have hq : (2:ℚ)*G.edgeSet.ncard ≤ k*n := by exact_mod_cast hb'
    push_cast at H
    linarith

end Erdos548
