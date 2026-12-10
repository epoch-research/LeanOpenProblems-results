import Submission.EGThinGraph

/-! # Oriented matchings and their covering sets -/
namespace EG.Thin
open Finset
variable {V : Type*} [DecidableEq V]

def endpoint (p : V × V) (e : Bool) := if e then p.2 else p.1

def Matching (P : Finset (V × V)) (F : Edges V) : Prop :=
  (∀ p ∈ P, s(p.1,p.2) ∈ F) ∧ ∀ p ∈ P, ∀ q ∈ P, ∀ a b, endpoint p a = endpoint q b → p=q ∧ a=b

def marks (P : Finset (V × V)) := P.biUnion fun p ↦ {p.1,p.2}

theorem end_mem {P : Finset (V × V)} {p : V × V} (hp : p ∈ P) (e : Bool) : endpoint p e ∈ marks P :=
  mem_biUnion.mpr ⟨p,hp,by cases e <;> simp [endpoint]⟩

theorem marks_card (P : Finset (V × V)) : (marks P).card ≤ 2*P.card := calc
  _ ≤ ∑ p ∈ P, ({p.1,p.2} : Finset V).card := card_biUnion_le
  _ ≤ ∑ _p ∈ P, 2 := sum_le_sum fun p _ ↦ card_le_two
  _ = _ := by simp [mul_comm]

theorem marks_sub {P : Finset (V × V)} {F : Edges V} {S : Finset V} (hP : Matching P F) (hF : On F S) : marks P ⊆ S := by
  intro v hv; obtain ⟨p,hp,hv⟩ := mem_biUnion.mp hv; obtain ⟨h₀,h₁,_⟩ := hF _ _ (hP.1 _ hp); simpa using (show v ∈ S from by simp only [mem_insert,mem_singleton] at hv; rcases hv with rfl|rfl <;> assumption)

theorem maximal_matching (F : Edges V) (S : Finset V) (hF : On F S) : ∃ P : Finset (V × V), Matching P F ∧
    ∀ x y, s(x,y) ∈ F → x ∈ marks P ∨ y ∈ marks P := by
  classical
  let T := (S ×ˢ S).powerset.filter fun P ↦ Matching P F
  have h0 : ∅ ∈ T := by simp [T,Matching]
  obtain ⟨P,hP,hm⟩ := T.exists_max_image Finset.card ⟨∅,h0⟩
  obtain ⟨hPS,hP⟩ := mem_filter.mp hP
  refine ⟨P,hP,fun x y he ↦ ?_⟩; by_contra! bad
  obtain ⟨hx,hy,hne⟩ := hF _ _ he
  let p := (x,y)
  have hn (e : Bool) : endpoint p e ∉ marks P := by cases e <;> first | exact bad.1 | exact bad.2
  have pn : p ∉ P := fun hp ↦ hn false (end_mem hp false)
  have hh : insert p P ∈ T := by
    apply mem_filter.mpr; refine ⟨mem_powerset.mpr (insert_subset (mem_product.mpr ⟨hx,hy⟩) (mem_powerset.mp hPS)), ?_⟩
    constructor
    · intro q hq; rcases mem_insert.mp hq with rfl|hq <;> first | exact he | exact hP.1 _ hq
    · intro q hq r hr a b hab
      rcases mem_insert.mp hq with eq|hq <;> rcases mem_insert.mp hr with eq'|hr
      · subst q; subst r; refine ⟨rfl,?_⟩; cases a <;> cases b <;> simp_all [endpoint,p,Ne.symm hne]
      · subst q; exact (hn a (hab ▸ end_mem hr b)).elim
      · subst r; exact (hn b (hab ▸ end_mem hq a)).elim
      · exact hP.2 q hq r hr a b hab
  simpa [pn] using hm _ hh

/-- The two ends at each matching edge are sampled only once globally, so hub witness
frequencies are bounded by their ordinary degrees rather than by the order of the host. -/
theorem end_frequency {P : Finset (V × V)} {F J : Edges V} {S B : Finset V}
    (hP : Matching P F) (hF : On F S) (h : V) :
    ((P ×ˢ (univ : Finset Bool)).filter fun a ↦ h ∈ nbr J B (endpoint a.1 a.2)).card ≤ (nbr J S h).card := by
  apply card_le_card_of_injOn (fun a : (V×V) × Bool ↦ endpoint a.1 a.2)
  · intro a ha; obtain ⟨ha,hb⟩ := mem_filter.mp ha; have hp := (mem_product.mp ha).1
    exact mem_nbr.mpr ⟨marks_sub hP hF (end_mem hp _),Sym2.eq_swap ▸ (mem_nbr.mp hb).2⟩
  · intro a ha b hb ab; obtain ⟨h₁,h₂⟩ := hP.2 a.1 (mem_product.mp (mem_filter.mp ha).1).1 b.1 (mem_product.mp (mem_filter.mp hb).1).1 _ _ ab
    exact Prod.ext h₁ h₂

end EG.Thin
