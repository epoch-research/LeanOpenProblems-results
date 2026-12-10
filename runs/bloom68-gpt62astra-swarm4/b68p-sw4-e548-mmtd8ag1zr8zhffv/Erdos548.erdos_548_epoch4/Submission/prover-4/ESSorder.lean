import FormalConjecturesUtil

/-!
# Last-leaf parent codes for finite trees

A finite tree may be enumerated starting at the parent of a deleted leaf, appending that leaf
last.  Thus absence of a copy forbids one particular parent-before-child scan pattern.
-/

open SimpleGraph
namespace ESS

private def ParentEdge {V : Type*} (r : V → ℕ) (p : ℕ → ℕ) (x y : V) : Prop :=
  ∃ i, r y = i + 1 ∧ p i = r x

/-- Rank a rooted tree from `0` to `j` with all parents before their children. -/
private theorem parent_code {V : Type*} [Fintype V] (j : ℕ) (hc : Fintype.card V = j+1)
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    ∃ (rk : V → ℕ) (p : ℕ → ℕ), Function.Injective rk ∧ rk r = 0 ∧
      (∀ x, rk x ≤ j) ∧ (∀ i, p i ≤ i) ∧
      ∀ x y, T.Adj x y → ParentEdge rk p x y ∨ ParentEdge rk p y x := by
  classical
  induction j generalizing V with
  | zero =>
    have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ ↦ Subsingleton.elim _ _, rfl,
      fun _ ↦ le_rfl, fun _ ↦ Nat.zero_le _, fun x y h ↦ (h.ne (Subsingleton.elim x y)).elim⟩
  | succ j ih =>
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨a,b,hab,ha,hb⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨z, hzr, hz⟩ : ∃ z, z ≠ r ∧ T.degree z = 1 := by
      by_cases e : a = r
      · exact ⟨b, e ▸ hab.symm, hb⟩
      · exact ⟨a, e, ha⟩
    let S := ({z} : Set V)ᶜ
    let r' : S := ⟨r, hzr.symm⟩
    obtain ⟨q,hzq,huq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
    let q' : S := ⟨q,hzq.ne.symm⟩
    have ht : (T.induce S).IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hz, hT.isAcyclic.induce S⟩
    have hcard : Fintype.card S = j+1 := by
      have hh := Fintype.card_congr (Equiv.optionSubtypeNe z)
      rw [Fintype.card_option] at hh
      change Fintype.card {x // x ≠ z} = j+1
      omega
    obtain ⟨rk,p,hrki,hrk0,hrkb,hp,hedge⟩ := ih hcard (T.induce S) ht r'
    let rk' (x : V) := if hx : x = z then j+1 else rk ⟨x,hx⟩
    let p' (i : ℕ) := if i = j then rk q' else p i
    have hro (x : S) : rk' x.val = rk x := dif_neg x.property
    have hrz : rk' z = j+1 := by simp [rk']
    have hri : Function.Injective rk' := by
      intro x y he
      by_cases hx : x = z
      · subst x; rw [hrz] at he
        by_contra hy
        rw [hro (⟨y,Ne.symm hy⟩ : S)] at he
        have hb := hrkb (⟨y,Ne.symm hy⟩ : S)
        omega
      · rw [hro (⟨x,hx⟩ : S)] at he
        by_cases hy : y = z
        · subst y; rw [hrz] at he
          have hb := hrkb (⟨x,hx⟩ : S)
          omega
        · rw [hro (⟨y,hy⟩ : S)] at he
          exact congrArg Subtype.val (hrki he)
    have hp' (i : ℕ) : p' i ≤ i := by
      by_cases h : i = j
      · subst i; simpa [p'] using hrkb q'
      · simpa [p',h] using hp i
    have keep {x y : S} (h : ParentEdge rk p x y) : ParentEdge rk' p' x.val y.val := by
      obtain ⟨i,hi,hpi⟩ := h
      have hb := hrkb y
      have hij : i ≠ j := by omega
      exact ⟨i,(hro y).trans hi, by simpa [p',hij,hro] using hpi⟩
    have added : ParentEdge rk' p' q z := ⟨j,hrz, by simpa [p'] using (hro q').symm⟩
    refine ⟨rk',p',hri,(hro r').trans hrk0,?_,hp',?_⟩
    · intro x
      by_cases hx : x = z
      · subst x; rw [hrz]
      · rw [hro (⟨x,hx⟩ : S)]; exact (hrkb _).trans (Nat.le_succ _)
    · intro x y hxy
      by_cases hx : x = z
      · subst x; have : y = q := huq y hxy; subst y; exact Or.inr added
      by_cases hy : y = z
      · subst y; have : x = q := huq x hxy.symm; subst x; exact Or.inl added
      exact (hedge (⟨x,hx⟩ : S) ⟨y,hy⟩ hxy).imp keep keep

/-- From any forbidden `(j+2)`-vertex tree, extract one forbidden scan pattern with `j` ordinary
parent steps and the additional edge from label `0` to label `j+1`. -/
theorem exists_parent_test {V W : Type*} [Fintype V] {j : ℕ} (hc : Fintype.card V = j+2)
    (T : SimpleGraph V) (hT : T.IsTree) (G : SimpleGraph W) (hfree : ¬ T ⊑ G) :
    ∃ (p : ℕ → ℕ) (hp : ∀ i, p i ≤ i), ¬ ∃ f : Fin (j+2) ↪ W,
      G.Adj (f 0) (f (Fin.last (j+1))) ∧
      ∀ i : Fin j, G.Adj (f ⟨p i, by have := hp i; omega⟩) (f ⟨i.val+1, by omega⟩) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z,_,_,hz,_⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨q,hzq,huq⟩ := degree_eq_one_iff_existsUnique_adj.mp hz
  let S := ({z} : Set V)ᶜ
  let q' : S := ⟨q,hzq.ne.symm⟩
  have ht : (T.induce S).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hz, hT.isAcyclic.induce S⟩
  have hcard : Fintype.card S = j+1 := by
    have hh := Fintype.card_congr (Equiv.optionSubtypeNe z)
    rw [Fintype.card_option] at hh
    change Fintype.card {x // x ≠ z} = j+1
    omega
  obtain ⟨rk,p,hinj,hq,hb,hp,hedge⟩ := parent_code j hcard (T.induce S) ht q'
  refine ⟨p,hp,?_⟩
  rintro ⟨f,hleaf,hscan⟩
  let idx (x : S) : Fin (j+2) := ⟨rk x, by have := hb x; omega⟩
  let pos (x : V) : Fin (j+2) := if hx : x = z then Fin.last (j+1) else idx ⟨x,hx⟩
  have hpo (x : S) : pos x.val = idx x := dif_neg x.property
  have hpz : pos z = Fin.last (j+1) := by simp [pos]
  have hpq : pos q = 0 := (hpo q').trans (Fin.ext hq)
  have hpi : Function.Injective pos := by
    intro x y h
    by_cases hx : x = z
    · subst x; rw [hpz] at h
      by_contra hy
      rw [hpo (⟨y,Ne.symm hy⟩ : S)] at h
      have he : j+1 = rk (⟨y,Ne.symm hy⟩ : S) := congrArg Fin.val h
      have hb := hb (⟨y,Ne.symm hy⟩ : S)
      omega
    · rw [hpo (⟨x,hx⟩ : S)] at h
      by_cases hy : y = z
      · subst y; rw [hpz] at h
        have he : rk (⟨x,hx⟩ : S) = j+1 := congrArg Fin.val h
        have hb := hb (⟨x,hx⟩ : S)
        omega
      · rw [hpo (⟨y,hy⟩ : S)] at h
        exact congrArg Subtype.val (hinj (congrArg Fin.val h))
  have heo {x y : S} (h : ParentEdge rk p x y) : G.Adj (f (idx x)) (f (idx y)) := by
    obtain ⟨i,hi,hpi⟩ := h
    have hy := hb y
    let t : Fin j := ⟨i, by omega⟩
    have ha : (⟨p t, by have := hp t; omega⟩ : Fin (j+2)) = idx x := Fin.ext hpi
    have hb' : (⟨t.val+1,by omega⟩ : Fin (j+2)) = idx y := Fin.ext hi.symm
    simpa only [ha,hb'] using hscan t
  have ha (x y : V) (h : T.Adj x y) : G.Adj (f (pos x)) (f (pos y)) := by
    by_cases hx : x = z
    · subst x; have : y = q := huq y h; subst y; rwa [hpz,hpq,adj_comm]
    by_cases hy : y = z
    · subst y; have : x = q := huq x h.symm; subst x; rwa [hpz,hpq]
    rw [hpo (⟨x,hx⟩ : S), hpo (⟨y,hy⟩ : S)]
    exact (hedge (⟨x,hx⟩ : S) ⟨y,hy⟩ h).elim heo (fun e ↦ (heo e).symm)
  exact hfree ⟨⟨⟨fun x ↦ f (pos x),fun {x y} h ↦ ha x y h⟩, f.injective.comp hpi⟩⟩

end ESS
