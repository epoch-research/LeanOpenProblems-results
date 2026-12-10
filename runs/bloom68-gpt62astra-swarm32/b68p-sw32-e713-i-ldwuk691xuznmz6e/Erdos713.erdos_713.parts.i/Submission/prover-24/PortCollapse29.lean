import FormalConjecturesUtil

/-! # Collapsing one-sided port groups in bounded-width blowups

All hypotheses use the projected incidences. The proof does not assume that the two sorts of
original labels project to disjoint types or that the line projection is itself injective. -/

open SimpleGraph Finset Fintype Function
open scoped Classical

namespace Erdos713.PortCollapse

/-- An injective set of labels in a single fiber of a `V × T`-valued map has size at most `#T`. -/
lemma fit {V T S : Type*} [Fintype T] [Fintype S] (u : S → V × T) (hu : Injective u)
    (a : V) (ha : ∀ v, (u v).1 = a) : Fintype.card S ≤ Fintype.card T :=
  Fintype.card_le_of_injective (fun v => (u v).2) (fun x y eq => hu (Prod.ext ((ha x).trans (ha y).symm) eq))

/-- In a bipartite array with too few stamp positions, all row and column colors coincide if each
mismatched cell demands a complete distinct block of stamps at one common location. -/
theorem monochromatic {I J V T : Type*} [Fintype I] [Fintype J] [Fintype T]
    (x y : I → V) (stamp : (I × I × J) ↪ (V × T)) (a : V)
    (hs : ∀ i j, x i ≠ y j → ∀ k, (stamp (i,j,k)).1 = a)
    (hT : Fintype.card T < Fintype.card I * Fintype.card J) :
    ∃ c : V, ∀ i, x i = c ∧ y i = c := by
  have noMatching (f : I → I × I) (hf : Injective f) : ¬ ∀ j, x (f j).1 ≠ y (f j).2 := by
    intro h
    let g (v : I × J) := stamp ((f v.1).1, (f v.1).2, v.2)
    have hg : Injective g := by
      rintro ⟨i,k⟩ ⟨j,h⟩ he
      have ht := stamp.injective he
      change ((f i).1, (f i).2, k) = ((f j).1, (f j).2, h) at ht
      obtain ⟨e₀,e₁⟩ := Prod.mk.inj ht
      obtain ⟨e₂,e₃⟩ := Prod.mk.inj e₁
      exact Prod.ext (hf (Prod.ext e₀ e₂)) e₃
    have hfit := fit g hg a (fun v => hs _ _ (h v.1) v.2)
    rw [Fintype.card_prod] at hfit
    exact hT.not_ge hfit
  have col : ∃ j, ∀ i, x i = y j := by
    by_contra! h
    choose f hf using h
    exact noMatching (fun j => (f j,j)) (fun _ _ h => congrArg Prod.snd h) hf
  have row : ∃ i, ∀ j, x i = y j := by
    by_contra! h
    choose f hf using h
    exact noMatching (fun i => (i,f i)) (fun _ _ h => congrArg Prod.fst h) hf
  obtain ⟨j,hj⟩ := col
  obtain ⟨i,hi⟩ := row
  exact ⟨y j,fun z => ⟨hj z,(hi z).symm.trans (hj i)⟩⟩

/-- Project any copy of a compiled configuration in a `V × T` blowup of a graph with pair
codegree at most one.  The two color classes of each port cluster are copies of `I`; `J` counts
private markers per cross pair. True/false port choice is irrelevant for the collapse. -/
theorem project {P L V I J T : Type*} [Fintype I] [Fintype J] [Fintype T] [Fintype L]
    (G : SimpleGraph V) (Inc : P → L → Prop) (slot : P → L → I)
    (port : (P × Bool × I) ↪ (V × T)) (line : L ↪ (V × T))
    (anchor : P → V) (mark : P → (I × I × J) ↪ (V × T))
    (hc4 : ∀ {b c a w}, b ≠ c → G.Adj b w → G.Adj c w → G.Adj b a → G.Adj c a → w = a)
    (anch : ∀ p b i, G.Adj (port (p,b,i)).1 (anchor p))
    (inc : ∀ p l, Inc p l → G.Adj (port (p,true,slot p l)).1 (line l).1)
    (stamp : ∀ p i j k, G.Adj (port (p,true,i)).1 (mark p (i,j,k)).1 ∧
                          G.Adj (port (p,false,j)).1 (mark p (i,j,k)).1)
    (hT : Fintype.card T < Fintype.card I * Fintype.card J)
    (hP : Fintype.card T < 4*Fintype.card I) :
    ∃ f : P ↪ V, (∀ p b i, (port (p,b,i)).1 = f p) ∧
      (∀ p l, Inc p l → G.Adj (f p) (line l).1) ∧
      ∀ v : V, #(univ.filter (fun l => (line l).1 = v)) ≤ Fintype.card T := by
  choose c h using fun p : P =>
    monochromatic (fun i => (port (p,true,i)).1) (fun j => (port (p,false,j)).1)
      (mark p) (anchor p) (fun i j ne k => hc4 ne (stamp p i j k).1 (stamp p i j k).2
        (anch p true i) (anch p false j)) hT
  have hp (p : P) (b : Bool) (i : I) : (port (p,b,i)).1 = c p :=
    by cases b; exact (h p i).2; exact (h p i).1
  have hf : Injective c := by
    intro p q eq
    by_contra hn
    let which : Bool → P := fun b => if b then p else q
    have hwhich : Injective which := by
      rintro (b|b) <;> rintro (d|d) <;> simp [which,hn,Ne.symm hn]
    let g (z : Bool × Bool × I) := port (which z.1, z.2)
    have hg : Injective g := by
      intro x y hh
      have he := port.injective hh
      obtain ⟨hf,hs⟩ := Prod.mk.inj he
      exact Prod.ext (hwhich hf) hs
    have he := fit g hg (c p) (by
      rintro ⟨_|_,b,i⟩
      · exact (hp q b i).trans eq.symm
      · exact hp p b i)
    simp only [Fintype.card_prod,Fintype.card_bool] at he
    omega
  refine ⟨⟨c,hf⟩,hp,?_,?_⟩
  · intro p l hl
    change G.Adj (c p) (line l).1
    rw [← hp p true (slot p l)]
    exact inc p l hl
  intro v
  let fiber := univ.filter (fun l => (line l).1 = v)
  have hh := fit (fun l : fiber => line l.val) (line.injective.comp Subtype.val_injective) v
    (fun l => (mem_filter.mp l.prop).2)
  simpa only [Fintype.card_coe] using hh

end Erdos713.PortCollapse
#print axioms Erdos713.PortCollapse.project
