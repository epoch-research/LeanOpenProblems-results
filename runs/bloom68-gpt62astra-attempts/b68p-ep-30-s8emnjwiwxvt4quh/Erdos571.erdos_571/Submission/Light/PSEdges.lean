import Submission.Light.PLGrowth

/-! Geometry of the *actual ordered edges* of `PBase`. A nonempty connected
position set induces exactly one fewer edges than positions. This applies to
arbitrary tests, not just a particular implementation of the pin classifier. -/
namespace PP.PS
open Finset PL

variable {T : Page}

def edgesOn (T : Page) (S : Finset Pos) : Finset (Pos × Pos) :=
  T.edges.filter fun e => e.1 ∈ S ∧ e.2 ∈ S

@[simp] theorem mem_edgesOn {D : Finset Pos} {e : Pos × Pos} :
    e ∈ edgesOn T D ↔ e ∈ T.edges ∧ e.1 ∈ D ∧ e.2 ∈ D := mem_filter

theorem edgesOn_mono {D E : Finset Pos} (h : D ⊆ E) : edgesOn T D ⊆ edgesOn T E :=
  fun _ he => let ⟨m,x,y⟩ := mem_edgesOn.mp he; mem_edgesOn.mpr ⟨m,h x,h y⟩

@[simp] theorem edgesOn_vertices (T : Page) : edgesOn T T.vertices = T.edges := by
  ext e; exact ⟨fun h => (mem_edgesOn.mp h).1,fun h => mem_edgesOn.mpr ⟨h,edge_ends h⟩⟩

theorem depth_at {l : Link} (hl : l ∈ T.links) {s : ℕ} (hs : s ≤ T.k) :
    depth T (l.atPos T.k s) = depth T l.start + s := by
  by_cases zero : s = 0
  · simp [zero]
  by_cases last : s = T.k
  · subst s; rw [at_last l (by omega : 0 < T.k)]
    cases l with
    | arm => rfl
    | spine i =>
      have h := (has_spine ..).mp hl
      change (i+1-T.lo)*T.k = (i-T.lo)*T.k+T.k
      rw [show i+1-T.lo = i-T.lo+1 by omega,Nat.succ_mul]
  cases l <;> simp [Link.atPos,zero,last,depth]

theorem depth_edge {e : Pos × Pos} (he : e ∈ T.edges) : depth T e.2 = depth T e.1 + 1 := by
  rcases mem_union.mp he with h|h
  · obtain ⟨i,_,rfl⟩ := mem_image.mp h; rfl
  · obtain ⟨l,hl,h⟩ := mem_biUnion.mp h; obtain ⟨s,hs,rfl⟩ := mem_image.mp h
    have lt := mem_range.mp hs
    simp only [depth_at hl lt,depth_at hl lt.le,Nat.add_assoc]

theorem touch_parity {x y} (h : Touch T x y) : depth T y % 2 = (depth T x + 1) % 2 := by
  rcases h with h|h
  · exact congrArg (· % 2) (depth_edge h)
  · have e : depth T x = depth T y+1 := depth_edge h; omega

theorem walk_parity {p : ℕ → Pos} {j s : ℕ}
    (edge : ∀ i < j, Touch T (p i) (p (i+1))) (hs : s ≤ j) :
    depth T (p s) % 2 = (depth T (p 0) + s) % 2 := by
  induction s with
  | zero => simp
  | succ s ih => have := touch_parity (edge s (by omega)); have := ih (by omega); omega

/-- Arborescence upper bound, even for disconnected nonempty tests. -/
lemma edgesOn_upper (hk : 2 ≤ T.k) (A : Finset Pos) (ne : A.Nonempty) :
    (edgesOn T A).card ≤ A.card - 1 := by
  obtain ⟨z,hz,least⟩ := A.exists_min_image (depth T) ne
  rw [←card_erase_of_mem hz]
  apply card_le_card_of_injOn Prod.snd
  · intro e he
    obtain ⟨he,ha,hb⟩ := mem_edgesOn.mp he
    refine mem_erase.mpr ⟨?_,hb⟩
    intro eq; have h := least e.1 ha; have hh := depth_edge he; rw [eq] at hh; omega
  · intro e he f hf eq
    apply Prod.ext _ eq
    have a := (edge_parent hk (mem_edgesOn.mp he).1).1
    have b := (edge_parent hk (mem_edgesOn.mp hf).1).1
    exact a.symm.trans ((congrArg (parent T) eq).trans b)

/-- Each step of connected growth contributes at least one previously absent
ordered edge, irrespective of which way the path enters the old set. -/
lemma edgesOn_lower {A : Finset Pos} (ne : A.Nonempty) (linked : Linked A (Touch T)) :
    A.card - 1 ≤ (edgesOn T A).card := by
  have grow (D : Finset Pos) (sub : D ⊆ A) (hne : D.Nonempty) :
      A.card-D.card+(edgesOn T D).card ≤ (edgesOn T A).card := by
    induction hn : A.card-D.card using Nat.strong_induction_on generalizing D with
    | h n ih =>
      by_cases full : D=A
      · subst D; simp at hn; simp [←hn]
      obtain ⟨x,hx,fresh,y,hy,edge⟩ := linked D sub hne full
      let E := insert x D
      have sz : E.card = D.card+1 := card_insert_of_notMem fresh
      have ss : D ⊆ E := subset_insert ..
      have proper : D.card < A.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,full⟩)
      have more : (edgesOn T D).card < (edgesOn T E).card := by
        apply card_lt_card; apply (ssubset_iff_of_subset (edgesOn_mono ss)).mpr
        rcases edge with h|h
        · exact ⟨(y,x),mem_edgesOn.mpr ⟨h,ss hy,mem_insert_self ..⟩,fun bad => fresh (mem_edgesOn.mp bad).2.2⟩
        · exact ⟨(x,y),mem_edgesOn.mpr ⟨h,mem_insert_self ..,ss hy⟩,fun bad => fresh (mem_edgesOn.mp bad).2.1⟩
      have := ih (A.card-E.card) (by omega) E (insert_subset hx sub) (insert_nonempty ..) rfl
      omega
  obtain ⟨z,hz⟩ := ne
  have h := grow {z} (singleton_subset_iff.mpr hz) (singleton_nonempty z)
  rw [card_singleton] at h; omega

theorem edgesOn_card (hk : 2 ≤ T.k) {A : Finset Pos} (ne : A.Nonempty) (linked : Linked A (Touch T)) :
    (edgesOn T A).card = A.card - 1 := Nat.le_antisymm (edgesOn_upper hk A ne) (edgesOn_lower ne linked)

theorem page_edge_card (hk : 2 ≤ T.k) (h : T.lo < T.hi) : T.edges.card = T.e := by
  have ne : T.vertices.Nonempty := ⟨.hub T.lo,(has_hub ..).mpr (mem_Ico.mpr ⟨le_rfl,h⟩)⟩
  simpa [size_page h (show 0<T.k by omega)] using edgesOn_card hk ne (linked_page hk)

end PP.PS
