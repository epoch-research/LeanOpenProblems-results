import Submission.Sampling
import Submission.Locks

/-!
# Finite obstructions

A family of forbidden induced subgraphs is called bad if no finite subfamily suffices
for the polynomial bound. We use the graph class of patterns which are forced by the
failure of the bound under some finite subfamily of restrictions.
-/

open SimpleGraph Finset Function

namespace Erdos61

variable {X Y I V : Type}

/-- A bundled obstruction. -/
structure Obstruction where
  points : Type
  finite : Finite points
  graph : SimpleGraph points

attribute [instance] Obstruction.finite

namespace Obstruction

def ofGraph [Finite X] (G : SimpleGraph X) : Obstruction := ⟨X,inferInstance,G⟩

def Contains (G : SimpleGraph V) (A : SimpleGraph X) : Prop := ∃ f : X ↪ V, A = G.comap f

def Avoids (G : SimpleGraph V) (s : Finset Obstruction) : Prop :=
  ∀ r ∈ s, ¬Contains G r.graph

lemma Avoids.pull {G : SimpleGraph V} {s : Finset Obstruction} (h : Avoids G s) (f : X ↪ V) :
    Avoids (G.comap f) s := by
  rintro r hr ⟨e,he⟩
  exact h r hr ⟨e.trans f,he⟩

lemma Avoids.mono {G : SimpleGraph V} {s t : Finset Obstruction} (h : Avoids G s)
    (hst : t ⊆ s) : Avoids G t := fun _ hr => h _ (hst hr)

noncomputable def size (G : SimpleGraph V) : ℕ := homSize G + 2

lemma size_ge (G : SimpleGraph V) : 2 ≤ size G := Nat.le_add_left _ _

lemma size_pull [Finite V] (G : SimpleGraph V) (f : X ↪ V) : size (G.comap f) ≤ size G :=
  Nat.add_le_add_right (homSize_pull_le G f) _

def Bad (S : Set Obstruction) : Prop :=
  ∀ s : Finset Obstruction, ↑s ⊆ S → ∀ d : ℕ,
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V), Avoids G s ∧ size G ^ d < Fintype.card V

/-- `Forces S A` means that the absence of `A`, together with finitely many of the
restrictions, already gives a polynomial bound. -/
def Forces (S : Set Obstruction) (A : SimpleGraph X) : Prop :=
  ∃ s : Finset Obstruction, ↑s ⊆ S ∧ ∃ d : ℕ,
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), Avoids G s →
      size G ^ d < Fintype.card V → Contains G A

variable {S : Set Obstruction} {A : SimpleGraph X} {B : SimpleGraph Y}

lemma bad_of_failure [Finite X] (h : ¬FiniteBound A) : Bad {ofGraph A} := by
  classical
  intro s hs d
  obtain ⟨n,hn,G,hG,hg⟩ := (not_finiteBound_iff A).mp h (d*2+1) (by omega)
  refine ⟨Fin n,inferInstance,G,?_,?_⟩
  · intro r hr
    have he : r = ofGraph A := hs hr
    subst r
    exact hG
  · have h2 := two_le_homSize G hn
    have hsize : size G ≤ homSize G ^ 2 := by unfold size; nlinarith
    rw [Fintype.card_fin]
    refine lt_of_le_of_lt (Nat.pow_le_pow_left hsize d) (lt_of_le_of_lt ?_ hg)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)

lemma maximal_bad (hS : Bad S) : ∃ U, S ⊆ U ∧ Maximal Bad U := by
  classical
  apply zorn_subset_nonempty {U : Set Obstruction | Bad U} _ S hS
  intro c hc hchainhne hne
  refine ⟨⋃₀ c,?_,fun _ h => Set.subset_sUnion_of_mem h⟩
  intro t ht d
  have hfin : ∃ u ∈ c, ↑t ⊆ u := by
    induction t using Finset.induction_on with
    | empty =>
      obtain ⟨u,hu⟩ := hne
      exact ⟨u,hu,by simp⟩
    | @insert r t _ ih =>
      obtain ⟨u,hu,hr⟩ := ht (show r ∈ (↑(insert r t) : Set Obstruction) from mem_insert_self _ _)
      obtain ⟨v,hv,hv'⟩ := ih (fun _ hx => ht (mem_insert_of_mem hx))
      obtain ⟨w,hw,hu',hv''⟩ := hchainhne.directedOn u hu v hv
      exact ⟨w,hw,fun _ hh => (mem_insert.mp hh).elim
        (fun he => he.symm ▸ hu' hr) (fun hx => hv'' (hv' hx))⟩
  obtain ⟨u,hu,ht'⟩ := hfin
  exact hc hu t ht' d

lemma not_forced [Finite X] (hS : Bad S) (ha : ofGraph A ∈ S) : ¬Forces S A := by
  classical
  rintro ⟨s,hs,d,hd⟩
  have hs' : ↑(insert (ofGraph A) s) ⊆ S := by rw [coe_insert]; exact Set.insert_subset ha hs
  obtain ⟨V,_,G,hG,hg⟩ := hS _ hs' d
  exact hG _ (mem_insert_self _ _) (hd G (hG.mono (subset_insert _ _)) hg)

lemma mem_of_not_forced [Finite X] (hS : Maximal Bad S) (ha : ¬Forces S A) :
    ofGraph A ∈ S := by
  classical
  have hu : Bad (insert (ofGraph A) S) := by
    intro s hs d
    have hs' : (↑(s.erase (ofGraph A)) : Set Obstruction) ⊆ S := by
      intro r hr
      exact (hs (mem_erase.mp hr).2).resolve_left (mem_erase.mp hr).1
    unfold Forces at ha
    push Not at ha
    obtain ⟨V,hV,G,hG,hg,hn⟩ := ha _ hs' d
    refine ⟨V,hV,G,?_,hg⟩
    intro r hr
    by_cases he : r = ofGraph A
    · subst r; exact hn
    exact hG _ (mem_erase.mpr ⟨he,hr⟩)
  exact hS.2 hu (Set.subset_insert _ _) (Set.mem_insert _ _)

lemma Forces.pull (h : Forces S A) (e : I ↪ X) : Forces S (A.comap e) := by
  obtain ⟨s,hs,d,hd⟩ := h
  refine ⟨s,hs,d,?_⟩
  intro V _ G hG hg
  obtain ⟨f,rfl⟩ := hd G hG hg
  exact ⟨e.trans f,rfl⟩

lemma forces_empty [IsEmpty X] (A : SimpleGraph X) : Forces S A := by
  refine ⟨∅,by simp,0,?_⟩
  intro V _ G _ _
  exact ⟨Embedding.ofIsEmpty,by ext x; exact isEmptyElim x⟩

private lemma add_pow_le (k a b : ℕ) (hk : 2 ≤ k) : k^a + k^b ≤ k^(a+b+1) := by
  rw [pow_succ]
  have hp : 0 < k := by omega
  exact le_trans (Nat.add_le_add (Nat.pow_le_pow_right hp (Nat.le_add_right a b))
      (Nat.pow_le_pow_right hp (Nat.le_add_left b a)))
    (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hk)

private lemma many_choices [Fintype X] [DecidableEq X] [Fintype V]
    (a : X) (t u : ℕ) (p : (X → V) → Prop)
    (hn : t^2 + t^Fintype.card X * u < Fintype.card V)
    (h : ∀ f : Fin t ↪ V, ∃ g : X ↪ Fin t, p (f ∘ g)) :
    ∃ f : X → V, u < tally (fun w : V => p (update f a w)) := by
  classical
  have hp : 0 < Fintype.card V := by omega
  have hm := tally_of_samples hp t p h
  by_contra! he
  have hs : Fintype.card V * tally p ≤ Fintype.card V ^ Fintype.card X * u := by
    rw [← tally_resample a p]
    exact (sum_le_sum fun f _ => he f).trans (by simp)
  refine (not_lt_of_ge (hm.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs) _))) ?_
  apply lt_of_eq_of_lt _ (Nat.mul_lt_mul_of_pos_right hn (pow_pos hp (Fintype.card X)))
  ring

/-- Replace one vertex `a` with a graph on a set of new positions. The map `r` sends
those positions to `a` and is injective elsewhere, and `s` indexes the new vertices. -/
lemma Forces.inflate [Finite X] (hA : Forces S A) (hB : Forces S B) (a : X)
    {D : SimpleGraph I} (r : I → X) (s : I → Y)
    (hr : ∀ i j, i ≠ j → r i = r j → r i = a ∧ s i ≠ s j)
    (hD : ∀ i j, D.Adj i j ↔ A.Adj (r i) (r j) ∨ r i = r j ∧ B.Adj (s i) (s j)) :
    Forces S D := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨t,ht,d,hd⟩ := hA
  obtain ⟨u,hu,c,hc⟩ := hB
  refine ⟨t ∪ u,?_,(d+1)*2+((d+1)*Fintype.card X+c)+1,?_⟩
  · rw [coe_union]; exact Set.union_subset ht hu
  intro V _ G hG hsize
  let k := size G
  let b := k ^ (d+1)
  have hk : 2 ≤ k := size_ge _
  have hm : b^2 + b^Fintype.card X * k^c < Fintype.card V := by
    apply lt_of_le_of_lt _ hsize
    unfold b
    rw [← pow_mul,← pow_mul,← pow_add]
    exact add_pow_le _ _ _ hk
  let p (f : X → V) := Injective f ∧ A = G.comap f
  have he : ∀ f : Fin b ↪ V, ∃ g : X ↪ Fin b, p (f ∘ g) := by
    intro f
    have hl : size (G.comap f) ^ d < Fintype.card (Fin b) := by
      rw [Fintype.card_fin]
      refine lt_of_le_of_lt (Nat.pow_le_pow_left (size_pull G f) _) ?_
      exact pow_lt_pow_right₀ (by omega : 1 < k) (by omega : d < d+1)
    obtain ⟨g,hg⟩ := hd _ ((hG.pull f).mono subset_union_left) hl
    exact ⟨g,f.injective.comp g.injective,hg⟩
  obtain ⟨f,hf⟩ := many_choices a b (k^c) p hm he
  let W : Finset V := {x | p (update f a x)}
  have hw : size (G.comap (Embedding.subtype (· ∈ W))) ^ c < Fintype.card W := by
    refine lt_of_le_of_lt (Nat.pow_le_pow_left (size_pull G _) c) ?_
    rw [Fintype.card_coe]
    simpa only [tally_card,W] using hf
  obtain ⟨g,hg⟩ := hc _ ((hG.pull _).mono subset_union_right) hw
  let q (y : Y) := update f a (g y).val
  have hq (y : Y) : Injective (q y) ∧ A = G.comap (q y) := (mem_filter.mp (g y).property).2
  let l (i : I) := q (s i) (r i)
  have hl (i : I) (e : r i = a) : l i = (g (s i)).val := by simp [l,q,e]
  have hl' (i : I) (e : r i ≠ a) (y : Y) : l i = q y (r i) := by simp [l,q,e]
  have hl'' (i j : I) (e : r i ≠ r j) : ∃ y : Y, l i = q y (r i) ∧ l j = q y (r j) := by
    by_cases h : r i = a
    · exact ⟨s i,rfl,hl' j (fun eh => e (h.trans eh.symm)) _⟩
    · exact ⟨s j,hl' i h _,rfl⟩
  have hi : Injective l := by
    intro i j hij
    by_contra hn
    by_cases e : r i = r j
    · obtain ⟨ha,hb⟩ := hr _ _ hn e
      rw [hl i ha,hl j (e.symm.trans ha)] at hij
      exact hb (g.injective (Subtype.ext hij))
    obtain ⟨y,hy,hy'⟩ := hl'' i j e
    rw [hy,hy'] at hij
    exact e ((hq y).1 hij)
  refine ⟨⟨l,hi⟩,?_⟩
  ext i j
  change D.Adj i j ↔ G.Adj (l i) (l j)
  by_cases h : i = j
  · simp [h]
  rw [hD]
  by_cases e : r i = r j
  · obtain ⟨ha,_⟩ := hr i j h e
    rw [hl i ha,hl j (e.symm.trans ha)]
    simp only [e,A.loopless.irrefl,false_or,true_and,hg]
    rfl
  obtain ⟨y,hy,hy'⟩ := hl'' i j e
  rw [hy,hy',(hq y).2]
  simp [e]

/-- Inflate the fibers one at a time. -/
lemma Forces.lex [Finite X] [Finite Y] (hA : Forces S A) (hB : Forces S B) :
    Forces S (lexGraph A B) := by
  classical
  let _ := Fintype.ofFinite X
  cases isEmpty_or_nonempty Y with
  | inl => exact forces_empty _
  | inr hy =>
  obtain ⟨z⟩ := hy
  let Z (s : Finset X) := {p : X × Y // p.1 ∈ s ∨ p.2 = z}
  let P (s : Finset X) := (lexGraph A B).comap (fun p : Z s => p.val)
  have hall (s : Finset X) : Forces S (P s) := by
    induction s using Finset.induction_on with
    | empty =>
      have eq (p : Z ∅) : p.val.2 = z := by simpa using p.property
      let f : Z ∅ ↪ X := ⟨fun p => p.val.1,fun p q hpq =>
        Subtype.ext (Prod.ext hpq ((eq p).trans (eq q).symm))⟩
      have he : P ∅ = A.comap f := by
        ext p q
        change A.Adj p.val.1 q.val.1 ∨ p.val.1 = q.val.1 ∧ B.Adj p.val.2 q.val.2 ↔ _
        rw [eq p,eq q]
        simp only [B.loopless.irrefl,and_false,or_false]
        rfl
      exact he.symm ▸ hA.pull f
    | @insert a s _ ih =>
      let u : Z s := ⟨(a,z),Or.inr rfl⟩
      let r (i : Z (insert a s)) : Z s :=
        ⟨(i.val.1,if i.val.1 = a then z else i.val.2),by
          have hi : i.val.1 ∈ insert a s ∨ i.val.2 = z := i.property
          simp only [mem_insert] at hi
          dsimp
          split <;> tauto⟩
      refine ih.inflate hB u r (fun i => i.val.2) ?_ ?_
      · intro i j hij he
        have he' : i.val.1 = j.val.1 := congrArg (fun x : Z s => x.val.1) he
        have hne : i.val.2 ≠ j.val.2 := fun ht => hij (Subtype.ext (Prod.ext he' ht))
        refine ⟨?_,hne⟩
        have h : i.val.1 = a := by
          by_contra hn
          have hv := congrArg (fun x : Z s => x.val.2) he
          simp [r,← he',hn,hne] at hv
        exact Subtype.ext (Prod.ext h (by simp [r,h,u]))
      · intro i j
        by_cases h : i.val.1 = a <;> by_cases h' : j.val.1 = a
        · simp [P,lexGraph,r,h,h']
        · have he : a ≠ j.val.1 := Ne.symm h'
          simp [P,lexGraph,r,h,h',he]
          intro he'; exact (he (congrArg (fun w : Z s => w.val.1) he')).elim
        · simp [P,lexGraph,r,h,h']
          intro he; exact (h (congrArg (fun w : Z s => w.val.1) he)).elim
        · simp [P,lexGraph,r,h,h']
          exact fun he hb => Or.inr ⟨congrArg (fun w : Z s => w.val.1) he,hb⟩
  let e : X × Y ↪ Z univ := ⟨fun p => ⟨p,Or.inl (mem_univ _)⟩,fun _ _ h => congrArg Subtype.val h⟩
  exact (hall univ).pull e

/-- The forced graphs form a hereditary, substitution-closed proper class. -/
def age (hS : Bad S) {A : SimpleGraph X} [Finite X] (ha : ofGraph A ∈ S) : Age where
  has := Forces S
  pull h e := h.pull e
  lex h h' := h.lex h'
  proper := ⟨X,Fintype.ofFinite X,A,not_forced hS ha⟩

end Obstruction
end Erdos61
