import Submission.PathSystem
import Submission.NearRoute

/-! # Bounded multiplicity path partitions from ordered even-graph transitions -/
open SimpleGraph
open scoped Classical
universe u v
set_option maxHeartbeats 1200000
namespace EGPaths
namespace LH
variable {V : Type u} [LinearOrder V] (G : SimpleGraph V)
abbrev Clone (V : Type u) := V ⊕ₗ Vᵒᵈ
abbrev lo (x : V) : Clone V := toLex (Sum.inl x)
abbrev hi (x : V) : Clone V := toLex (Sum.inr (OrderDual.toDual x))
def lab (x : Clone V) := (ofLex x).elim id OrderDual.ofDual
@[simp] lemma lab_lo (x : V) : lab (lo x) = x := rfl
@[simp] lemma lab_hi (x : V) : lab (hi x) = x := rfl

def side (a b : V) := if a < b then lo a else hi a
@[simp] lemma lab_side (x y : V) : lab (side x y) = x := by unfold side; split <;> rfl

def Adj : Clone V → Clone V → Prop
  | .inl a, .inr b | .inr b, .inl a => a < OrderDual.ofDual b ∧ G.Adj a (OrderDual.ofDual b)
  | _, _ => False

def graph : SimpleGraph (Clone V) where
  Adj := Adj G
  symm := ⟨by rintro (a|a) (b|b) h <;> exact h⟩
  loopless := ⟨by rintro (a|a) h <;> exact h⟩

lemma adj_side {a b : V} (h : G.Adj a b) : (graph G).Adj (side a b) (side b a) := by
  by_cases hab : a < b
  · rw [side, if_pos hab, side, if_neg hab.not_gt]; exact ⟨hab,h⟩
  · have hba := lt_of_le_of_ne (le_of_not_gt hab) h.ne.symm
    rw [side, if_neg hab, side, if_pos hba]; exact ⟨hba,h.symm⟩

lemma info {x y : Clone V} (h : (graph G).Adj x y) : G.Adj (lab x) (lab y) ∧ side (lab x) (lab y) = x := by
  rcases x with a|a <;> rcases y with b|b
  · cases h
  · have h' : a < OrderDual.ofDual b ∧ G.Adj a (OrderDual.ofDual b) := h
    exact ⟨h'.2, if_pos h'.1⟩
  · have h' : b < OrderDual.ofDual a ∧ G.Adj b (OrderDual.ofDual a) := h
    exact ⟨h'.2.symm, if_neg h'.1.not_gt⟩
  · cases h

lemma inward {x y z : Clone V} (h1 : (graph G).Adj x y) (h2 : (graph G).Adj y z) (hu : x < z) :
    (lab x < lab z ∧ lab z < lab y) ∨ (lab y < lab z ∧ lab z < lab x) := by
  rcases x with a|a <;> rcases y with b|b <;> rcases z with c|c <;>
    (first | exact False.elim h1 | exact False.elim h2 | skip)
  · exact Or.inl ⟨Sum.Lex.inl_lt_inl_iff.mp hu, h2.1⟩
  · have h : a < c := (Sum.Lex.inr_lt_inr_iff (α := V) (β := Vᵒᵈ)).mp hu
    exact Or.inr ⟨h2.1,h⟩

def liftE : Sym2 V → Sym2 (Clone V) := Sym2.lift ⟨fun x y ↦ s(side x y,side y x),fun _ _ ↦ Sym2.eq_swap⟩

variable {A : Type v} [Fintype A]
def pd (N : NearRoute (graph G) A) (a : A) : G.Dart :=
  ⟨(lab (N.dart a).fst,lab (N.dart a).snd), (info G (N.dart a).adj).1⟩

lemma liftE_pd (N : NearRoute (graph G) A) (a : A) : liftE (pd G N a).edge = (N.dart a).edge := by
  change s(side (lab (N.dart a).fst) (lab (N.dart a).snd),side (lab (N.dart a).snd) (lab (N.dart a).fst)) = s(_,_)
  rw [(info G (N.dart a).adj).2, (info G (N.dart a).adj.symm).2]

lemma pd_edge (N : NearRoute (graph G) A) (a : A) : (pd G N a).edge = Sym2.map lab (N.dart a).edge := rfl

lemma uniquePD (N : NearRoute (graph G) A) (e : Sym2 V) (he : e ∈ G.edgeSet) : ∃! a, (pd G N a).edge = e := by
  have h₁ : liftE e ∈ (graph G).edgeSet := by
    cases e using Sym2.ind with | _ x y => exact (graph G).mem_edgeSet.mpr (adj_side G (G.mem_edgeSet.mp he))
  have h₂ : Sym2.map lab (liftE e) = e := by
    cases e using Sym2.ind with | _ x y => simp [liftE]
  obtain ⟨a,ha,hu⟩ := N.uniqueDart _ h₁
  refine ⟨a, ?_, fun b hb ↦ hu _ ?_⟩
  · change (pd G N a).edge = e
    rw [pd_edge,ha,h₂]
  · change (N.dart b).edge = liftE e
    rw [← liftE_pd, hb]

noncomputable def convert [Fintype V] (N : NearRoute (graph G) A) : PartialRoute G A where
  dart := pd G N
  uniqueDart := uniquePD G N
  link := N.link
  succ_unique := N.succ_unique
  pred_unique := N.pred_unique
  joins h := congrArg lab (N.joins h)
  window a := Finset.univ.filter fun v ↦ min (pd G N a).fst (pd G N a).snd ≤ v ∧ v ≤ max (pd G N a).fst (pd G N a).snd
  fst_mem _ := by simp
  snd_mem _ := by simp
  nested {a b} h := by
    have hj := N.joins h
    have hi := inward G (N.dart a).adj (hj ▸ (N.dart b).adj) (N.increases h)
    intro w hw
    have hw := (Finset.mem_filter.mp hw).2
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    dsimp only [pd] at hw ⊢
    rw [← hj] at hw
    rcases hi with hi | hi <;> grind
  shrink {a b} h := by
    have hj := N.joins h
    have hi := inward G (N.dart a).adj (hj ▸ (N.dart b).adj) (N.increases h)
    intro hm
    have hw := (Finset.mem_filter.mp hm).2
    dsimp only [pd] at hw
    rw [← hj] at hw
    rcases hi with hi | hi <;> grind

lemma lab_alts {x : Clone V} {w : V} (h : lab x = w) : x = lo w ∨ x = hi w := by
  subst w; cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

end LH

/-- Every graph has a partition into at most `4 * n` nonempty simple paths in
which each vertex starts at most four paths and ends at most four paths. The
only input is the local wrap-injectivity theorem for routes in even graphs. -/
theorem bounded_paths_of_local_route (LC : LocalRouteExists.{u}) {V : Type u} [Fintype V]
    (G : SimpleGraph V) : ∃ (I : Type u) (_ : Fintype I) (P : PathSystem G I),
      (∀ v, (Finset.univ.filter (fun i ↦ P.src i = v)).card ≤ 4 ∧
            (Finset.univ.filter (fun i ↦ P.dst i = v)).card ≤ 4) ∧
        Fintype.card I ≤ 4 * Fintype.card V := by
  classical
  let _ : LinearOrder V := linearOrderOfSTO WellOrderingRel
  obtain ⟨A,iA,⟨N⟩⟩ := exists_nearRoute LC (LH.graph G)
  let R := LH.convert G N
  let I := {a : A // R.IsStart a}
  obtain ⟨P,hs,z,hzi,ht⟩ := R.exists_pathSystem
  let S (v : LH.Clone V) := Finset.univ.filter (fun i : A ↦ (N.dart i).fst = v ∧ ¬∃ b, N.link b i)
  let T (v : LH.Clone V) := Finset.univ.filter (fun i : A ↦ (N.dart i).snd = v ∧ ¬∃ b, N.link i b)
  have bnd (v : V) : (Finset.univ.filter (fun i ↦ P.src i = v)).card ≤ 4 ∧
      (Finset.univ.filter (fun i ↦ P.dst i = v)).card ≤ 4 := by
    constructor
    · have bs : (S (LH.lo v) ∪ S (LH.hi v)).card ≤ 4 :=
        (Finset.card_union_le _ _).trans (add_le_add (N.start_bound _) (N.start_bound _))
      apply le_trans _ bs
      apply Finset.card_le_card_of_injOn (fun i : I ↦ i.1) _ Subtype.val_injective.injOn
      intro i hi
      have h : LH.lab (N.dart i.1).fst = v := (hs i).symm.trans (Finset.mem_filter.mp hi).2
      rcases LH.lab_alts h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,i.2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,i.2⟩)
    · have bt : (T (LH.lo v) ∪ T (LH.hi v)).card ≤ 4 :=
        (Finset.card_union_le _ _).trans (add_le_add (N.end_bound _) (N.end_bound _))
      apply le_trans _ bt
      apply Finset.card_le_card_of_injOn (fun i : I ↦ (z i).1) _ (Subtype.val_injective.comp hzi).injOn
      intro i hi
      have h : LH.lab (N.dart (z i).1).snd = v := (ht i).symm.trans (Finset.mem_filter.mp hi).2
      rcases LH.lab_alts h with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(z i).2⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,(z i).2⟩)
  refine ⟨I,inferInstance,P,?_,?_⟩
  · intro v
    convert! bnd v using 2 <;> congr 2 <;> apply Subsingleton.elim
  exact Finset.card_le_mul_card_image_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (f := P.src) (fun _ _ ↦ Finset.mem_univ _) 4 (fun v _ ↦ (bnd v).1)

end EGPaths
