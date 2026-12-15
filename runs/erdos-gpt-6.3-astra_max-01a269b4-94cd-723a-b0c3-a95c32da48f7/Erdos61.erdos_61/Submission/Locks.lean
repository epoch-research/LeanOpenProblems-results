import FormalConjecturesUtil

/-!
# Forcing individual adjacencies in a graph class

In a proper hereditary class of finite graphs closed under lexicographic products, every
member has a finite extension in which all of its pairs are locked: changing just that
pair in the extension takes the graph out of the class. The trick is that if a pair can
*always* be changed, then a lexicographic product allows adjoining one vertex with an
arbitrary prescribed neighborhood.
-/

open SimpleGraph Function Finset

namespace Erdos61

variable {I X Y : Type}

/-- Substitute a copy of `B` for each vertex of `A`. -/
def lexGraph (A : SimpleGraph X) (B : SimpleGraph Y) : SimpleGraph (X × Y) where
  Adj u v := A.Adj u.1 v.1 ∨ u.1 = v.1 ∧ B.Adj u.2 v.2
  symm := ⟨by
    rintro u v (h|⟨h,h'⟩)
    · exact .inl h.symm
    · exact .inr ⟨h.symm,h'.symm⟩⟩
  loopless := ⟨by simp⟩

/-- The hypotheses used in the locking argument. -/
structure Age where
  has : {X : Type} → SimpleGraph X → Prop
  pull : ∀ {X Y : Type} [Finite X] [Finite Y] {A : SimpleGraph Y},
    has A → ∀ e : X ↪ Y, has (A.comap e)
  lex : ∀ {X Y : Type} [Finite X] [Finite Y] {A : SimpleGraph X} {B : SimpleGraph Y},
    has A → has B → has (lexGraph A B)
  proper : ∃ (X : Type) (_ : Fintype X) (A : SimpleGraph X), ¬has A

namespace Age

/-- `B` can only differ from `A` on the pair `x,y`. -/
def Change (A B : SimpleGraph X) (x y : X) : Prop :=
  ∀ u v, ¬(u = x ∧ v = y ∨ u = y ∧ v = x) → (A.Adj u v ↔ B.Adj u v)

variable (C : Age)

/-- No graph in the class can differ from `A` in just the pair `x,y`. -/
def Locked (A : SimpleGraph X) (x y : X) : Prop :=
  ∀ B : SimpleGraph X, C.has B → Change A B x y → (A.Adj x y ↔ B.Adj x y)

lemma release {A : SimpleGraph X} {x y : X} (hA : C.has A) (h : ¬C.Locked A x y)
    (p : Prop) : ∃ B : SimpleGraph X, C.has B ∧ Change A B x y ∧ (B.Adj x y ↔ p) := by
  by_cases he : A.Adj x y ↔ p
  · exact ⟨A,hA,fun _ _ _ => Iff.rfl,he⟩
  unfold Locked at h
  push Not at h
  obtain ⟨B,hB,hc,hne⟩ := h
  exact ⟨B,hB,hc,by tauto⟩

lemma inherited [Finite X] [Finite Y] {A : SimpleGraph X} {B : SimpleGraph Y}
    {x y : X} {e : X ↪ Y} (h : C.Locked A x y) (he : A = B.comap e) :
    C.Locked B (e x) (e y) := by
  subst A
  intro D hD hd
  exact h _ (C.pull hD e) (fun u v huv => hd (e u) (e v) (by
    simpa only [e.injective.eq_iff] using huv))

variable {A : SimpleGraph X} {a b : X}

/-- In every extension, it is still possible to change this one pair. -/
def Free (A : SimpleGraph X) (a b : X) : Prop :=
  ∀ {Y : Type} [Finite Y] {B : SimpleGraph Y} (e : X ↪ Y),
    C.has B → A = B.comap e → ¬C.Locked B (e a) (e b)

lemma set_star [Finite X] [Finite Y] {B : SimpleGraph Y} (h : C.Free A a b) (hB : C.has (lexGraph A B))
    (hab : a ≠ b) (z : Y) (s : Finset Y) (p : Y → Prop) :
    ∃ D : SimpleGraph (X × Y), C.has D ∧
      (∀ i ∈ s, D.Adj (a,z) (b,i) ↔ p i) ∧
      ∀ u v : X × Y,
        (¬∃ i ∈ s, (u = (a,z) ∧ v = (b,i) ∨ u = (b,i) ∧ v = (a,z))) →
        ((lexGraph A B).Adj u v ↔ D.Adj u v) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨_,hB,by simp,fun _ _ _ => Iff.rfl⟩
  | @insert i s hi ih =>
    obtain ⟨D,hD,hd,hd'⟩ := ih
    let e : X ↪ X × Y := ⟨fun x => (x, if x = a then z else i),
      fun _ _ hh => congrArg Prod.fst hh⟩
    have ha : e a = (a,z) := by change (a, if a = a then z else i) = (a,z); simp
    have hb : e b = (b,i) := by change (b, if b = a then z else i) = (b,i); simp [hab.symm]
    have he : A = D.comap e := by
      ext u v
      have hst : ¬∃ j ∈ s, e u = (a,z) ∧ e v = (b,j) ∨ e u = (b,j) ∧ e v = (a,z) := by
        rintro ⟨j,hj,⟨_,hj'⟩|⟨hj',_⟩⟩
        · have hv : v = b := congrArg Prod.fst hj'
          subst v
          rw [hb] at hj'
          exact hi ((show j = i from (congrArg Prod.snd hj').symm) ▸ hj)
        · have hu : u = b := congrArg Prod.fst hj'
          subst u
          rw [hb] at hj'
          exact hi ((show j = i from (congrArg Prod.snd hj').symm) ▸ hj)
      change A.Adj u v ↔ D.Adj (e u) (e v)
      rw [← hd' _ _ hst]
      change A.Adj u v ↔ A.Adj u v ∨ u = v ∧ _
      constructor
      · exact Or.inl
      rintro (hh|⟨rfl,hh⟩)
      · exact hh
      · exact (B.loopless.irrefl _ hh).elim
    have hf := h e hD he
    rw [ha,hb] at hf
    obtain ⟨G,hG,hg,hc⟩ := C.release hD hf (p i)
    refine ⟨G,hG,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · exact hc
      refine (hg _ _ ?_).symm.trans (hd j hj)
      simp [hab, show j ≠ i from fun hh => hi (hh ▸ hj)]
    · intro u v hno
      exact (hd' u v fun ⟨j,hj,hj'⟩ => hno ⟨j,mem_insert_of_mem hj,hj'⟩).trans
        (hg _ _ fun ht => hno ⟨i,mem_insert_self _ _,ht⟩)

lemma add_point [Finite X] [Fintype Y] [Nonempty Y] (h : C.Free A a b)
    (hA : C.has A) (hab : a ≠ b) (G : SimpleGraph (Option Y))
    (hG : C.has (G.comap some)) : C.has G := by
  obtain ⟨z⟩ : Nonempty Y := inferInstance
  obtain ⟨D,hD,hd,hd'⟩ :=
    C.set_star h (C.lex hA hG) hab z univ (fun i => G.Adj none (some i))
  let f : Option Y → X × Y := fun i => i.elim (a,z) (fun j => (b,j))
  have hf : Injective f := by
    rintro (_|u) (_|v) <;> simp [f,hab,hab.symm]
  have he : G = D.comap (⟨f,hf⟩ : Option Y ↪ X × Y) := by
    ext u v
    change G.Adj u v ↔ D.Adj (f u) (f v)
    cases u <;> cases v
    · simp
    · exact (hd _ (mem_univ _)).symm
    · rw [G.adj_comm,D.adj_comm]
      exact (hd _ (mem_univ _)).symm
    · rename_i i j
      rw [← hd' _ _ (by simp [f,hab.symm])]
      change G.Adj (some i) (some j) ↔ A.Adj b b ∨ b = b ∧ G.Adj (some i) (some j)
      simp
  exact he.symm ▸ C.pull hD (⟨f,hf⟩ : Option Y ↪ X × Y)

lemma free_all [Finite X] (h : C.Free A a b) (hA : C.has A) (hab : a ≠ b)
    (Y : Type) [Fintype Y] (G : SimpleGraph Y) : C.has G := by
  classical
  by_cases hY : Nontrivial Y
  · obtain ⟨u,v,huv⟩ := hY.exists_pair_ne
    let V := {x : Y // x ≠ u}
    have : Nonempty V := ⟨⟨v,huv.symm⟩⟩
    let e := Equiv.optionSubtypeNe u
    have hlt : Fintype.card V < Fintype.card Y :=
      Fintype.card_subtype_lt (p := (· ≠ u)) (x := u) (by simp)
    have hB := free_all h hA hab V ((G.comap e).comap some)
    have hc := C.add_point h hA hab (G.comap e) hB
    have he : (G.comap e).comap e.symm.toEmbedding = G := by ext; simp
    exact he ▸ C.pull hc e.symm.toEmbedding
  · have := not_nontrivial_iff_subsingleton.mp hY
    let f : Y ↪ X := ⟨fun _ => a, fun x y _ => Subsingleton.elim x y⟩
    have he : A.comap f = G := by
      ext x y
      rw [Subsingleton.elim x y]
      simp
    exact he ▸ C.pull hA f
termination_by Fintype.card Y

/-- Any specified pair in a member can be locked in some extension. -/
theorem lock_pair [Finite X] (hA : C.has A) (hab : a ≠ b) :
    ∃ (Y : Type) (_ : Finite Y) (B : SimpleGraph Y) (e : X ↪ Y),
      C.has B ∧ A = B.comap e ∧ C.Locked B (e a) (e b) := by
  by_contra! hn
  have hf : C.Free A a b := fun e hB he => hn _ inferInstance _ e hB he
  obtain ⟨Y,_,B,hB⟩ := C.proper
  exact hB (C.free_all hf hA hab _ B)

lemma lock_set [Finite X] (hA : C.has A) (s : Finset (X × X)) :
    ∃ (Y : Type) (_ : Finite Y) (B : SimpleGraph Y) (e : X ↪ Y),
      C.has B ∧ A = B.comap e ∧ ∀ p ∈ s, C.Locked B (e p.1) (e p.2) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨X,inferInstance,A,Embedding.refl X,hA,rfl,by simp⟩
  | @insert p s _ ih =>
    obtain ⟨Y,_,B,e,hB,he,hl⟩ := ih
    by_cases hp : p.1 = p.2
    · refine ⟨Y,inferInstance,B,e,hB,he,?_⟩
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · rw [hp]
        intro D _ _
        simp
      · exact hl q hq
    obtain ⟨Z,_,D,f,hD,hf,hp'⟩ := C.lock_pair hB (e.injective.ne hp)
    refine ⟨Z,inferInstance,D,e.trans f,hD,he.trans (congrArg (SimpleGraph.comap e) hf),?_⟩
    intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hp'
    · exact C.inherited (e := f) (hl q hq) hf

/-- Simultaneously lock all pairs of the distinguished copy of `A`. -/
theorem lock_all [Finite X] (hA : C.has A) :
    ∃ (Y : Type) (_ : Finite Y) (B : SimpleGraph Y) (e : X ↪ Y),
      C.has B ∧ A = B.comap e ∧ ∀ x y, C.Locked B (e x) (e y) := by
  classical
  let _ := Fintype.ofFinite X
  obtain ⟨Y,hY,B,e,hB,he,hl⟩ := C.lock_set hA univ
  exact ⟨Y,hY,B,e,hB,he,fun x y => hl (x,y) (mem_univ _)⟩

end Age
end Erdos61
