import FormalConjecturesUtil

/-!
# Short odd walks and finite colorings

This file constructs the scales for a counterexample function in Erdős problem 74.
Two ingredients are used:

* Failure to hit a family of sets of size at most `L` with `t` elements has a
  certificate supported on at most `treeBound L t` elements.
* Suppose that at each scale `i` we can delete at most `i` edges so that all
  closed walks of length at most `stepL i` are even. Expand the set of endpoints
  seen up to scale `i` by radius `i`. Each successive shell of these expansions
  is bipartite, and alternating the two-color palettes of the shells gives a
  four-coloring.
-/

open Filter SimpleGraph

namespace Erdos74.Obstruction

variable {α V : Type*}

/-- Bound on the size of the union of a branching witness family. -/
def treeBound (L : ℕ) : ℕ → ℕ
  | 0 => L
  | t+1 => L + L * treeBound L t

theorem card_biUnion_le_bound [DecidableEq α] {ι : Type*} (s : Finset ι) (g : ι → Finset α) {d : ℕ}
    (h : ∀ i ∈ s, (g i).card ≤ d) : (s.biUnion g).card ≤ s.card * d := by
  calc
    _ ≤ ∑ i ∈ s, (g i).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ s, d := Finset.sum_le_sum h
    _ = _ := by simp

/-- Branch on which element of a missed set is to be included in a hitting set. -/
theorem finite_hitting_witness (L t : ℕ) (F : Set (Finset α))
    (hL : ∀ a ∈ F, a.card ≤ L)
    (h : ∀ E : Finset α, E.card ≤ t → ∃ a ∈ F, Disjoint a E) :
    ∃ C : Finset α, C.card ≤ treeBound L t ∧
      ∀ E : Finset α, E.card ≤ t → ∃ a ∈ F, a ⊆ C ∧ Disjoint a E := by
  classical
  induction t generalizing F with
  | zero =>
    obtain ⟨a,ha,-⟩ := h ∅ (by simp)
    refine ⟨a,hL a ha,?_⟩
    intro E hE
    have : E = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hE)
    exact ⟨a,ha,Finset.Subset.rfl, by simp [this]⟩
  | succ t ih =>
    obtain ⟨b,hb,-⟩ := h ∅ (by simp)
    have children (e : α) : ∃ C : Finset α, C.card ≤ treeBound L t ∧
        ∀ E : Finset α, E.card ≤ t → ∃ a ∈ F, e ∉ a ∧ a ⊆ C ∧ Disjoint a E := by
      let F' := {a : Finset α | a ∈ F ∧ e ∉ a}
      have h' (E : Finset α) (hE : E.card ≤ t) : ∃ a ∈ F', Disjoint a E := by
        obtain ⟨a,ha,hd⟩ := h (insert e E) ((Finset.card_insert_le _ _).trans (by omega))
        rw [Finset.disjoint_insert_right] at hd
        exact ⟨a,⟨ha,hd.1⟩,hd.2⟩
      obtain ⟨C,hC,hC'⟩ := ih F' (fun a ha => hL a ha.1) h'
      refine ⟨C,hC,?_⟩
      intro E hE
      obtain ⟨a,ha,hs,hd⟩ := hC' E hE
      exact ⟨a,ha.1,ha.2,hs,hd⟩
    choose g hg hfind using children
    refine ⟨b ∪ b.biUnion g, ?_, ?_⟩
    · exact (Finset.card_union_le ..).trans ((Nat.add_le_add (hL b hb) <|
        (card_biUnion_le_bound b g (fun e _ => hg e)).trans
          (Nat.mul_le_mul_right _ (hL b hb))) : _ ≤ treeBound L (t+1))
    · intro E hE
      by_cases hd : Disjoint b E
      · exact ⟨b,hb,Finset.subset_union_left,hd⟩
      obtain ⟨e,he,hEe⟩ := Finset.not_disjoint_iff.mp hd
      obtain ⟨a,ha,hen,hs,had⟩ := hfind e (E.erase e) (by rw [Finset.card_erase_of_mem hEe]; omega)
      refine ⟨a,ha,?_,?_⟩
      · exact fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e,he,hs hx⟩)
      · rw [← Finset.insert_erase hEe, Finset.disjoint_insert_right]
        exact ⟨hen,had⟩

noncomputable def ends (C : Finset (Sym2 V)) : Finset V := by
  classical exact C.biUnion Sym2.toFinset

theorem ends_mem {C : Finset (Sym2 V)} {e : Sym2 V} {v : V} (he : e ∈ C) (hv : v ∈ e) :
    v ∈ ends C := by
  classical exact Finset.mem_biUnion.mpr ⟨e,he,Sym2.mem_toFinset.mpr hv⟩

theorem ends_card (C : Finset (Sym2 V)) : (ends C).card ≤ C.card * 2 := by
  classical
  apply card_biUnion_le_bound
  intro i _
  rw [Sym2.card_toFinset]
  split <;> decide

/-- All closed walks up to the specified length have even length. -/
def NoShort (G : SimpleGraph V) (L : ℕ) := ∀ u (w : G.Walk u u), w.length ≤ L → Even w.length

section Balls

variable {G : SimpleGraph V} {s t : Set V}

def ColOn (G : SimpleGraph V) (s : Set V) := ∃ c : V → Fin 2,
  ∀ ⦃u v⦄, u ∈ s → v ∈ s → G.Adj u v → c u ≠ c v

lemma ColOn.mono (h : ColOn G t) (hst : s ⊆ t) : ColOn G s := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun _ _ hu hv => hc (hst hu) (hst hv)⟩

lemma ColOn.union (hs : ColOn G s) (ht : ColOn G t)
    (hcross : ∀ ⦃u v⦄, u ∈ s → v ∈ t → ¬G.Adj u v) : ColOn G (s ∪ t) := by
  classical
  obtain ⟨a,ha⟩ := hs
  obtain ⟨b,hb⟩ := ht
  refine ⟨fun x => if x ∈ s then a x else b x,?_⟩
  intro x y hx hy hxy
  dsimp only
  split_ifs with h1 h2 h2
  · exact ha h1 h2 hxy
  · exact (hcross h1 (hy.resolve_left h2) hxy).elim
  · exact (hcross h2 (hx.resolve_left h1) hxy.symm).elim
  · exact hb (hx.resolve_left h1) (hy.resolve_left h2) hxy

def Near (G : SimpleGraph V) (a : V) (r : ℕ) := {x | ∃ w : G.Walk a x, w.length ≤ r}
def Covered (G : SimpleGraph V) (S : Finset V) (r : ℕ) := {x | ∃ a ∈ S, x ∈ Near G a r}

lemma near_col {r : ℕ} (h : NoShort G (2*r+1)) (a : V) : ColOn G (Near G a r) := by
  refine ⟨fun x => Fin.ofNat 2 (G.dist a x),?_⟩
  rintro u v ⟨p,hp⟩ ⟨q,hq⟩ huv he
  have hpu := (dist_le p).trans hp
  have hqv := (dist_le q).trans hq
  obtain ⟨p',hp'⟩ := p.reachable.exists_walk_length_eq_dist
  obtain ⟨q',hq'⟩ := q.reachable.exists_walk_length_eq_dist
  let z := (p'.concat huv).append q'.reverse
  have hlen : z.length = G.dist a u + 1 + G.dist a v := by
    simp only [z, Walk.length_append, Walk.length_concat, Walk.length_reverse,hp',hq']
  have heven := Nat.even_iff.mp (h a z (by omega))
  have hemod : G.dist a u % 2 = G.dist a v % 2 := congrArg Fin.val he
  omega

/-- A sufficient length cutoff for two-coloring a union of `k` balls of radius `r`. -/
def coverLimit : ℕ → ℕ → ℕ
  | 0,r => 2*r+1
  | k+1,r => max (2*r+1) (coverLimit k (3*r+1))

lemma covered_col (k : ℕ) (S : Finset V) (r : ℕ) (hS : S.card ≤ k)
    (h : NoShort G (coverLimit k r)) : ColOn G (Covered G S r) := by
  classical
  induction k generalizing S r with
  | zero =>
    have hz : S = ∅ := Finset.card_eq_zero.mp (by omega)
    refine ⟨fun _ => 0, ?_⟩
    simp [Covered, hz]
  | succ k ih =>
    rcases S.eq_empty_or_nonempty with hs | ⟨a,ha⟩
    · refine ⟨fun _ => 0, ?_⟩
      simp [Covered, hs]
    have hrest : ColOn G (Covered G (S.erase a) (3*r+1)) :=
      ih (S.erase a) (3*r+1) (by rw [Finset.card_erase_of_mem ha]; omega)
        (fun u w hw => h u w (hw.trans (le_max_right ..)))
    -- Merge a nearby ball into an enlarged ball, or color it separately.
    by_cases hclose : ∃ b ∈ S.erase a, a ∈ Near G b (2*r+1)
    · obtain ⟨b,hb,p,hp⟩ := hclose
      apply hrest.mono
      rintro x ⟨c,hc,q,hq⟩
      by_cases hej : c = a
      · subst c
        exact ⟨b,hb,p.append q,by rw [Walk.length_append]; omega⟩
      · exact ⟨c,Finset.mem_erase.mpr ⟨hej,hc⟩,q,by omega⟩
    · have hrest' : ColOn G (Covered G (S.erase a) r) := hrest.mono (by
        rintro x ⟨c,hc,p,hp⟩
        exact ⟨c,hc,p,by omega⟩)
      have hnear := near_col (G := G) (r := r) (fun u w hw => h u w (hw.trans (le_max_left ..))) a
      apply (hnear.union hrest' ?_).mono
      · rintro x ⟨b,hb,p,hp⟩
        by_cases H : b = a
        · subst b; exact Or.inl ⟨p,hp⟩
        · exact Or.inr ⟨b,Finset.mem_erase.mpr ⟨H,hb⟩,p,hp⟩
      · rintro x y ⟨p,hp⟩ ⟨b,hb,q,hq⟩ hxy
        exact hclose ⟨b,hb,(q.concat hxy.symm).append p.reverse,by
          rw [Walk.length_append, Walk.length_concat, Walk.length_reverse]; omega⟩

end Balls

def grow (G : SimpleGraph V) (s : Set V) : ℕ → Set V
  | 0 => s
  | r+1 => grow G s r ∪ {y | ∃ x ∈ grow G s r, G.Adj x y}

lemma grow_seed (G : SimpleGraph V) (s : Set V) (r : ℕ) : s ⊆ grow G s r := by
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih => exact ih.trans Set.subset_union_left

lemma grow_mono (G : SimpleGraph V) {s t : Set V} (h : s ⊆ t) (r : ℕ) :
    grow G s r ⊆ grow G t r := by
  induction r with
  | zero => exact h
  | succ r ih =>
    rintro y (hy | ⟨x,hx,he⟩)
    · exact Or.inl (ih hy)
    · exact Or.inr ⟨x,ih hx,he⟩

lemma grow_covered (G : SimpleGraph V) (S : Finset V) (r : ℕ) :
    grow G (S : Set V) r ⊆ Covered G S r := by
  induction r with
  | zero => exact fun x hx => ⟨x,hx,Walk.nil,by simp⟩
  | succ r ih =>
    rintro y (hy | ⟨x,hx,he⟩)
    · obtain ⟨a,ha,p,hp⟩ := ih hy
      exact ⟨a,ha,p,by omega⟩
    · obtain ⟨a,ha,p,hp⟩ := ih hx
      exact ⟨a,ha,p.concat he,by rw [Walk.length_concat]; omega⟩

/-- Deleting edges with both endpoints among the seeds cannot shrink the grown set. -/
lemma grow_clip (G : SimpleGraph V) (E : Finset (Sym2 V)) (S : Finset V) (r : ℕ)
    (h : ends E ⊆ S) : grow G S r ⊆ grow (G.deleteEdges E) S r := by
  induction r with
  | zero => exact Set.Subset.rfl
  | succ r ih =>
    rintro y (hy | ⟨x,hx,hxy⟩)
    · exact Or.inl (ih hy)
    · by_cases hc : s(x, y) ∈ E
      · exact grow_seed _ _ _ (h (ends_mem hc (Sym2.mem_mk_right ..)))
      · exact Or.inr ⟨x,ih hx,deleteEdges_adj.mpr ⟨hxy,hc⟩⟩

lemma ends_mono {S T : Finset (Sym2 V)} (h : S ⊆ T) : ends S ⊆ ends T := by
  classical
  intro x hx
  obtain ⟨e,he,het⟩ := Finset.mem_biUnion.mp hx
  exact ends_mem (h he) (Sym2.mem_toFinset.mp het)

lemma layer_coloring (G : SimpleGraph V) (B : ℕ → Set V) (hz : B 0 = ∅)
    (hclose : ∀ i, ∀ ⦃u v⦄, u ∈ B i → G.Adj u v → v ∈ B (i+1))
    (hsh : ∀ i, ColOn G (B (i+1) \ B i))
    (ht : ColOn G {u | ¬∃ i, u ∈ B i}) : G.Colorable 4 := by
  classical
  let hit (u : V) := ∃ i, u ∈ B i
  let lvl (u : V) := if h : hit u then Nat.find h else 0
  have hmem (u) (h : hit u) : u ∈ B (lvl u) := by
    simpa only [lvl,dif_pos h] using Nat.find_spec h
  have hmin (u) (i : ℕ) (h : u ∈ B i) : lvl u ≤ i := by
    have h' : hit u := ⟨i,h⟩
    simpa only [lvl,dif_pos h'] using Nat.find_min' h' h
  have layer (u) (h : hit u) : u ∈ B (lvl u - 1 + 1) \ B (lvl u - 1) := by
    have pos : 0 < lvl u := by
      by_contra! he
      have hz' := hmem u h
      rw [Nat.eq_zero_of_le_zero he,hz] at hz'
      exact hz'
    exact ⟨(show lvl u - 1 + 1 = lvl u by omega) ▸ hmem u h,
      fun hn => by have := hmin u _ hn; omega⟩
  choose c hc using hsh
  obtain ⟨d,hd⟩ := ht
  let col (x : V) : Fin 2 × Fin 2 := (Fin.ofNat 2 (lvl x), if hit x then c (lvl x - 1) x else d x)
  have C : G.Coloring (Fin 2 × Fin 2) := Coloring.mk col (by
    intro u v huv heq
    have hadv (x y) (hxy : G.Adj x y) (hx : hit x) : y ∈ B (lvl x+1) :=
      hclose _ (hmem _ hx) hxy
    by_cases hu : hit u
    · have hv : hit v := ⟨_,hadv u v huv hu⟩
      have hvu := hmin _ _ (hadv u v huv hu)
      have huv' := hmin _ _ (hadv v u huv.symm hv)
      have hc0 : lvl u % 2 = lvl v % 2 := congrArg (fun p : Fin 2 × Fin 2 => p.1.val) heq
      have hlevel : lvl u = lvl v := by omega
      have hn := hc (lvl u - 1) (layer u hu) (by simpa only [hlevel] using layer v hv) huv
      apply hn
      simpa only [col,if_pos hu,if_pos hv,hlevel] using congrArg Prod.snd heq
    · have hv : ¬ hit v := fun hv => hu ⟨_,hadv v u huv.symm hv⟩
      apply hd hu hv huv
      simpa only [col,if_neg hu,if_neg hv] using congrArg Prod.snd heq)
  simpa using C.colorable

def stepL (i : ℕ) : ℕ := max i (coverLimit ((i+2)*(i+1)*2) (i+1))

theorem four_of_transversals (G : SimpleGraph V) (E : ℕ → Finset (Sym2 V))
    (hE : ∀ i, (E i).card ≤ i) (hN : ∀ i, NoShort (G.deleteEdges (E i)) (stepL i)) :
    G.Colorable 4 := by
  classical
  let D (i : ℕ) := (Finset.range (i+1)).biUnion E
  let X (i : ℕ) := ends (D i)
  let B (i : ℕ) := grow G (X i : Set V) i
  have inc (i : ℕ) : E i ⊆ D i := fun x hx => Finset.mem_biUnion.mpr ⟨i,Finset.mem_range.mpr (by omega),hx⟩
  have step (i : ℕ) : D i ⊆ D (i+1) := by
    intro e he
    obtain ⟨j,hj,hje⟩ := Finset.mem_biUnion.mp he
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),hje⟩
  have xCard (i) : (X i).card ≤ (i+1)*i*2 := (ends_card _).trans (Nat.mul_le_mul_right _ (by
    calc
      (D i).card ≤ (Finset.range (i+1)).card * i := card_biUnion_le_bound _ _ fun j hj =>
        (hE j).trans (Finset.mem_range_succ_iff.mp hj)
      _ = _ := by simp))
  have eend (i) {x y : V} (he : s(x, y) ∈ E i) : x ∈ B i :=
    grow_seed G _ _ (ends_mem (inc i he) (Sym2.mem_mk_left ..))
  -- In the graph with `E i` deleted, the entire next region is covered by balls.
  -- Restoring those edges does not affect the shell: their endpoints are in `B i`.
  have hsh (i : ℕ) : ColOn G (B (i+1) \ B i) := by
    let R := G.deleteEdges (E i)
    obtain ⟨c,hc⟩ := covered_col (G := R) _ (X (i+1)) (i+1) (xCard _) (by
      intro u w hw
      exact hN i u w (hw.trans (le_max_right ..)))
    have hb : B (i+1) ⊆ Covered R (X (i+1)) (i+1) :=
      (grow_clip G (E i) _ _ (ends_mono ((inc i).trans (step i)))).trans (grow_covered ..)
    exact ⟨c,fun u v hu hv hxy => hc (hb hu.1) (hb hv.1)
      (show R.Adj u v from deleteEdges_adj.mpr ⟨hxy,fun he => hu.2 (eend i he)⟩)⟩
  -- A walk outside all the regions avoids every deletion set, including the
  -- one for a scale at least its length.
  let W := {u : V | ¬ ∃ i, u ∈ B i}
  have φ (i : ℕ) : G.induce W →g G.deleteEdges (E i) :=
    ⟨Subtype.val, fun {u v} huv => deleteEdges_adj.mpr ⟨huv,fun he => u.2 ⟨i,eend i he⟩⟩⟩
  have ht : (G.induce W).IsBipartite := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro u w
    have h := hN w.length _ (w.map (φ w.length)) (by
      rw [Walk.length_map]; exact le_max_left ..)
    simpa only [Walk.length_map] using h
  apply layer_coloring G B ?_ ?_ hsh
  · obtain ⟨c⟩ := ht
    refine ⟨fun x => if h : x ∈ W then c ⟨x,h⟩ else 0,?_⟩
    intro u v hu hv huv
    simpa only [dif_pos (show u ∈ W from hu),dif_pos (show v ∈ W from hv)] using
      (c.valid (show (G.induce W).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv))
  · have hx : X 0 = ∅ := Finset.card_eq_zero.mp (by have := xCard 0; omega)
    change (X 0 : Set V) = ∅
    simp [hx]
  · intro i u v hu hxy
    exact Or.inr ⟨u,grow_mono G (show (X i : Set V) ⊆ X (i+1) from ends_mono (step i)) i hu,hxy⟩

/- The least scale whose certificate size covers `n` tends to infinity, since
finitely many scales cover only bounded sizes. -/

def scale (i : ℕ) := max i (treeBound (stepL i) i * 2)
lemma reaches (n : ℕ) : ∃ i, n ≤ scale i := ⟨n,le_max_left ..⟩
noncomputable def slow (n : ℕ) := Nat.find (reaches n)
lemma slow_le (i n : ℕ) (h : n ≤ treeBound (stepL i) i * 2) : slow n ≤ i :=
  Nat.find_min' (reaches n) (h.trans (le_max_right ..))
lemma slow_tendsto : Tendsto slow atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  refine ⟨(Finset.range b).sup scale + 1, ?_⟩
  intro a ha
  have hl : a ≤ scale (slow a) := Nat.find_spec (reaches a)
  by_contra! h
  have := Finset.le_sup (f := scale) (Finset.mem_range.mpr h)
  omega

end Erdos74.Obstruction
