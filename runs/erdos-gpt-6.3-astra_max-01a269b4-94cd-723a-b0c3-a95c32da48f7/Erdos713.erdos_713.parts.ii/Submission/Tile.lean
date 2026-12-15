import Submission.Reduction

/-!
## Attaching a symmetric piece

The three-arm obstruction does not require any symmetry of the arms. With a
suitable symmetry we can use two arms instead: all but few edges of a host
can support a copy of the symmetric piece in *both* orientations.
-/

open SimpleGraph Finset Filter Topology

namespace Erdos713

variable {W U V : Type*} {H : SimpleGraph W} {J : SimpleGraph U} {G : SimpleGraph V}
  {x y a : W} {u v : V} {A : Set W} {r : ℕ}

/-- A graph with a reversible edge at every ordered incidence. -/
structure Reversible (J : SimpleGraph U) : Prop where
  supported : ∀ p, p ∈ J.support
  flip : ∀ p q, J.Adj p q → ∃ t : J.Copy J, t p = q ∧ t q = p

lemma Reversible.along_both (h : Reversible J) {p q : U} (hpq : J.Adj p q)
    (h' : Usable J p q G s(u,v) r) : Along J p q G u v r := by
  rcases usable_iff.mp h' with h'|h'
  · exact h'
  obtain ⟨t,ht,ht'⟩ := h.flip _ _ hpq
  intro S hs hu hv
  obtain ⟨f,h₁,h₂,hf⟩ := h' S hs hv hu
  refine ⟨f.comp t,?_,?_,fun i => hf _⟩
  · exact (congrArg f ht).trans h₂
  · exact (congrArg f ht').trans h₁

/-- The part on one side of a cut, including the attachment vertices. -/
def tile (H : SimpleGraph W) (A : Set W) (x y : W) := H.induce (A ∪ {x,y})

lemma attach_tile (ha : a ∈ A) (hA : Arm H x y A)
    (f : (H.deleteIncidenceSet a).Copy G) (g : (tile H A x y).Copy G)
    (hx : ∀ t : ↥(A ∪ {x,y}), t.val = x → g t = f x)
    (hy : ∀ t : ↥(A ∪ {x,y}), t.val = y → g t = f y)
    (hd : ∀ t : ↥(A ∪ {x,y}), t.val ∈ A → ∀ j, g t ≠ f j) : H ⊑ G := by
  classical
  let T := A ∪ {x,y}
  let k (i : W) := if hi : i ∈ T then g ⟨i,hi⟩ else f i
  have he (i : W) (hi : i ∉ A) : k i = f i := by
    by_cases ht : i ∈ T
    · rw [show k i = g ⟨i,ht⟩ from dif_pos ht]
      rcases (Set.mem_insert_iff.mp ((Set.mem_union _ _ _).mp ht |>.resolve_left hi)) with e | e
      · exact (hx _ e).trans (congrArg f e.symm)
      · have e' : i = y := e
        exact (hy _ e').trans (congrArg f e'.symm)
    · exact dif_neg ht
  have hm {i j} (hi : i ∈ A) (hij : H.Adj i j) : G.Adj (k i) (k j) := by
    have hi' : i ∈ T := Or.inl hi
    have hj : j ∈ T := by
      by_cases h : j ∈ A
      · exact Or.inl h
      · exact Or.inr (hA.boundary i hi j hij h)
    dsimp [k]
    rw [dif_pos hi',dif_pos hj]
    exact g.toHom.map_adj (induce_adj.mpr hij)
  refine ⟨⟨⟨k,?_⟩,?_⟩⟩
  · intro i j hij
    by_cases hi : i ∈ A
    · exact hm hi hij
    by_cases hj : j ∈ A
    · exact (hm hj hij.symm).symm
    rw [he i hi,he j hj]
    exact f.toHom.map_adj (deleteIncidenceSet_adj.mpr
      ⟨hij,(ne_of_mem_of_not_mem ha hi).symm,(ne_of_mem_of_not_mem ha hj).symm⟩)
  · intro i j hij
    change k i = k j at hij
    by_cases hi : i ∈ A
    · have hi' : i ∈ T := Or.inl hi
      rw [show k i = g ⟨i,hi'⟩ from dif_pos hi'] at hij
      by_cases hj : j ∈ A
      · have hj' : j ∈ T := Or.inl hj
        rw [show k j = g ⟨j,hj'⟩ from dif_pos hj'] at hij
        exact congrArg Subtype.val (g.injective hij)
      · rw [he j hj] at hij
        exact (hd _ hi j hij).elim
    · rw [he i hi] at hij
      by_cases hj : j ∈ A
      · have hj' : j ∈ T := Or.inl hj
        rw [show k j = g ⟨j,hj'⟩ from dif_pos hj'] at hij
        exact (hd _ hj i hij.symm).elim
      · rw [he j hj] at hij
        exact f.injective hij

variable [Fintype W]

lemma tile_on_edge (ha : a ∈ A) (hA : Arm H x y A)
    (f : (tile H A x y).Copy J) {p q : U}
    (hp : ∀ t : ↥(A ∪ {x,y}), t.val = x → f t = p)
    (hq : x ≠ y → ∀ t : ↥(A ∪ {x,y}), t.val = y → f t = q)
    (huv : u ≠ v) (hf : Placed (H.deleteIncidenceSet a) x y G u v (Fintype.card W))
    (hg : Along J p q G u v (Fintype.card W)) : H ⊑ G := by
  classical
  let T : Finset V := if x = y then {v} else ∅
  have hc : T.card ≤ Fintype.card W := by
    have : Nonempty W := ⟨x⟩
    by_cases h : x = y
    · simp [T,h]; exact Nat.succ_le_of_lt Fintype.card_pos
    simp [T,h]
  obtain ⟨b,hb,hb',ht⟩ := hf T hc (by by_cases h : x = y <;> simp [T,h,huv]) (fun h => by simp [T,h])
  let S := univ.image b \ {b x,b y}
  have hs : S.card ≤ Fintype.card W := (card_le_card sdiff_subset).trans
    (card_image_le.trans (le_of_eq card_univ))
  have hu : u ∉ S := by simp [S,hb]
  have hv : v ∉ S := by
    by_cases h : x = y
    · have hne (i) : b i ≠ v := by simpa [T,h] using ht i
      exact fun hv => by
        obtain ⟨i,_,hi⟩ := mem_image.mp (mem_sdiff.mp hv).1
        exact hne i hi
    simp [S,hb' h]
  obtain ⟨g,hg,hg',hd⟩ := hg S hs hu hv
  have hx (t : ↥(A ∪ {x,y})) (e : t.val = x) : g (f t) = b x := by
    rw [hp t e,hg,hb]
  have hy (t : ↥(A ∪ {x,y})) (e : t.val = y) : g (f t) = b y := by
    by_cases h : x = y
    · exact (hx _ (e.trans h.symm)).trans (congrArg b h)
    rw [hq h t e,hg',hb' h]
  refine attach_tile ha hA b (g.comp f) hx hy ?_
  intro t hat j he
  change g (f t) = b j at he
  have hne (s : ↥(A ∪ {x,y})) (hs : s.val ∉ A) : g (f t) ≠ g (f s) := by
    intro e
    exact hs ((congrArg Subtype.val (f.injective (g.injective e))) ▸ hat)
  apply hd (f t)
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨j,mem_univ _,he.symm⟩,?_⟩
  let X : ↥(A ∪ {x,y}) := ⟨x,by simp⟩
  let Y : ↥(A ∪ {x,y}) := ⟨y,by simp⟩
  rw [mem_insert,mem_singleton,← hx X rfl,← hy Y rfl]
  exact not_or.mpr ⟨hne X hA.left,hne Y hA.right⟩

variable [Fintype U]

/-- Only the image of the attachment must be reversible. -/
theorem tile_bound_at [DecidableRel H.Adj] (ha : a ∈ A) (hA : Arm H x y A)
    (hxy : H.Adj x y ∨ x = y) (hx : 2 ≤ H.degree x)
    (f : (tile H A x y).Copy J) {p q : U}
    (hp : ∀ t : ↥(A ∪ {x,y}), t.val = x → f t = p)
    (hq : x ≠ y → ∀ t : ↥(A ∪ {x,y}), t.val = y → f t = q)
    (he : J.Adj p q) (hrev : ∃ t : J.Copy J, t p = q ∧ t q = p)
    {n : ℕ} (hn : Fintype.card W + Fintype.card U + 2*Fintype.card W ≤ n) :
    extremalNumber n H ≤ armCost H a n + 2^(2*Fintype.card W+2) * extremalNumber n J := by
  classical
  have both {G' : SimpleGraph (Fin n)} {u v : Fin n} (h' : Usable J p q G' s(u,v) (Fintype.card W)) :
      Along J p q G' u v (Fintype.card W) := by
    rcases usable_iff.mp h' with h'|h'
    · exact h'
    obtain ⟨t,ht,ht'⟩ := hrev
    intro S hs hu hv
    obtain ⟨f,h₁,h₂,hf⟩ := h' S hs hv hu
    refine ⟨f.comp t,?_,?_,fun i => hf _⟩
    · exact (congrArg f ht).trans h₂
    · exact (congrArg f ht').trans h₁
  rw [← Fintype.card_fin n,extremalNumber_le_iff]
  intro G _ hG
  let D := defects (H.deleteIncidenceSet a) x y G (Fintype.card W)
  let E := unfit J p q G (Fintype.card W)
  have ha' {u v : Fin n} (huv : u ≠ v)
      (hd : Placed (H.deleteIncidenceSet a) x y G u v (Fintype.card W))
      (he' : Along J p q G u v (Fintype.card W)) : False := by
    exact hG (tile_on_edge ha hA f hp hq huv hd he')
  have hm : G.edgeFinset ⊆ D ∪ E := by
    intro z hz
    induction z using Sym2.inductionOn with
    | _ u v =>
      by_contra h
      obtain ⟨hd,he'⟩ := notMem_union.mp h
      have he'' := not_unfit hz he'
      have huv : u ≠ v := (show G.Adj u v from mem_edgeFinset.mp hz).ne
      rcases not_defective hz hd with h|h
      · exact ha' huv h (both he'')
      · rw [show s(u,v) = s(v,u) from Sym2.eq_iff.mpr (Or.inr ⟨rfl,rfl⟩)] at he''
        exact ha' huv.symm h (both he'')
  exact (card_le_card hm).trans <| (card_union_le ..).trans <| Nat.add_le_add
    (defects_bound (hA.after_deletion ha hxy hx) G (by rw [Fintype.card_fin]; omega))
    (unfit_bound he G (by rw [Fintype.card_fin]; omega))

/-- If one arm fits in a reversible graph, we can remove a vertex from that
arm at the cost of an extremal estimate for the reversible graph. -/
theorem tile_bound [DecidableRel H.Adj] (ha : a ∈ A) (hA : Arm H x y A)
    (hxy : H.Adj x y ∨ x = y) (hx : 2 ≤ H.degree x)
    (hf : tile H A x y ⊑ J) (hr : Reversible J)
    {n : ℕ} (hn : Fintype.card W + Fintype.card U + 2*Fintype.card W ≤ n) :
    extremalNumber n H ≤ armCost H a n + 2^(2*Fintype.card W+2) * extremalNumber n J := by
  classical
  obtain ⟨f⟩ := hf
  let T := A ∪ {x,y}
  let X : T := ⟨x,by simp [T]⟩
  let Y : T := ⟨y,by simp [T]⟩
  obtain ⟨w,hw⟩ := J.mem_support.mp (hr.supported (f X))
  let q := if x = y then w else f Y
  have he : J.Adj (f X) q := by
    by_cases h : x = y
    · simpa [q,h] using hw
    rw [show q = f Y from if_neg h]
    exact f.toHom.map_adj (induce_adj.mpr (hxy.resolve_right h))
  refine tile_bound_at ha hA hxy hx f ?_ ?_ he (hr.flip _ _ he) hn
  · exact fun t e => congrArg f (Subtype.ext e)
  · intro h t ht
    rw [show q = f Y from if_neg h]
    exact congrArg f (Subtype.ext ht)

theorem Critical.no_tile_at {α : ℝ} (hH : Critical H α) (hα : 1 < α)
    (hA : Arm H x y A) (hxy : H.Adj x y ∨ x = y) (ht : Thin J α)
    (f : (tile H A x y).Copy J) {p q : U}
    (hp : ∀ t : ↥(A ∪ {x,y}), t.val = x → f t = p)
    (hq : x ≠ y → ∀ t : ↥(A ∪ {x,y}), t.val = y → f t = q)
    (he : J.Adj p q) (hrev : ∃ t : J.Copy J, t p = q ∧ t q = p) : False := by
  classical
  obtain ⟨a,ha⟩ := hA.nonempty
  apply hH.thick
  have hl := hH.arm_limit hα a
  unfold Thin at ht
  have ht' := ht.const_mul (((2:ℕ)^(2*Fintype.card W + 2)):ℝ)
  refine thin_of_bound (b := fun n => armCost H a n +
      2^(2*Fintype.card W+2) * extremalNumber n J) ?_ ?_
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_div,mul_div_assoc,mul_zero,add_zero]
      using hl.add ht'
  · filter_upwards [eventually_ge_atTop (Fintype.card W + Fintype.card U +
      2*Fintype.card W)] with n hn
    exact tile_bound_at ha hA hxy (hH.min_degree hα x) f hp hq he hrev hn

/-- A minimal subgraph at a superlinear power cannot have a piece attached
at one vertex or along one edge if this piece fits inside a reversible
pattern that is negligible at that power. -/
theorem Critical.no_tile {α : ℝ} (hH : Critical H α) (hα : 1 < α)
    (hA : Arm H x y A) (hxy : H.Adj x y ∨ x = y)
    (hr : Reversible J) (ht : Thin J α) (hf : tile H A x y ⊑ J) : False := by
  classical
  obtain ⟨a,ha⟩ := hA.nonempty
  apply hH.thick
  have hl := hH.arm_limit hα a
  unfold Thin at ht
  have ht' := ht.const_mul (((2:ℕ)^(2*Fintype.card W + 2)):ℝ)
  refine thin_of_bound (b := fun n => armCost H a n +
      2^(2*Fintype.card W+2) * extremalNumber n J) ?_ ?_
  · simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,add_div,mul_div_assoc,mul_zero,add_zero]
      using hl.add ht'
  · filter_upwards [eventually_ge_atTop (Fintype.card W + Fintype.card U +
      2*Fintype.card W)] with n hn
    exact tile_bound ha hA hxy (hH.min_degree hα x) hf hr hn

section Examples

private def swapCross {n : ℕ} (i j : Fin n) : (Fin n ⊕ Fin n) → (Fin n ⊕ Fin n)
  | .inl a => .inr (Equiv.swap i j a)
  | .inr a => .inl (Equiv.swap i j a)

private lemma swapCross_inj {n : ℕ} (i j : Fin n) : Function.Injective (swapCross i j) := by
  rintro (a|a) (b|b) h <;> simp [swapCross] at h ⊢ <;> exact h

lemma biclique_reversible {n : ℕ} (hn : 0 < n) :
    Reversible (completeBipartiteGraph (Fin n) (Fin n)) := by
  let K := completeBipartiteGraph (Fin n) (Fin n)
  have ht (i j : Fin n) : ∃ t : K.Copy K,
      t (.inl i) = .inr j ∧ t (.inr j) = .inl i := by
    have he : ∀ {a b}, K.Adj a b → K.Adj (swapCross i j a) (swapCross i j b) := by
      rintro (a|a) (b|b) h <;> simp [K,swapCross] at h ⊢
    refine ⟨⟨⟨swapCross i j,he⟩,swapCross_inj _ _⟩,?_,?_⟩
    · change Sum.inr (Equiv.swap i j i) = (Sum.inr j : Fin n ⊕ Fin n)
      simp
    · change Sum.inl (Equiv.swap i j j) = (Sum.inl i : Fin n ⊕ Fin n)
      simp
  constructor
  · rintro (a|a)
    · exact K.mem_support.mpr ⟨.inr ⟨0,hn⟩,by simp [K]⟩
    · exact K.mem_support.mpr ⟨.inl ⟨0,hn⟩,by simp [K]⟩
  · rintro (a|a) (b|b) h
    · simp at h
    · exact ht a b
    · obtain ⟨t,h₁,h₂⟩ := ht b a
      exact ⟨t,h₂,h₁⟩
    · simp at h

lemma hex_reversible : Reversible hexGraph := by
  have ht (i j : Fin 3) : ∃ t : hexGraph.Copy hexGraph,
      t (.inl i) = .inr j ∧ t (.inr j) = .inl i := by
    have he : ∀ {a b}, hexGraph.Adj a b → hexGraph.Adj (swapCross i j a) (swapCross i j b) := by
      rintro (a|a) (b|b) h
      · exact False.elim h
      · exact fun e => h (((Equiv.swap i j).injective e).symm)
      · exact fun e => h (((Equiv.swap i j).injective e).symm)
      · exact False.elim h
    refine ⟨⟨⟨swapCross i j,he⟩,swapCross_inj _ _⟩,?_,?_⟩
    · change Sum.inr (Equiv.swap i j i) = (Sum.inr j : Fin 3 ⊕ Fin 3)
      simp
    · change Sum.inl (Equiv.swap i j j) = (Sum.inl i : Fin 3 ⊕ Fin 3)
      simp
  constructor
  · rintro (a|a) <;> obtain ⟨b,hb⟩ := exists_ne a
    · exact hexGraph.mem_support.mpr ⟨.inr b,hb.symm⟩
    · exact hexGraph.mem_support.mpr ⟨.inl b,hb⟩
  · rintro (a|a) (b|b) h
    · exact False.elim h
    · exact ht a b
    · obtain ⟨t,h₁,h₂⟩ := ht b a
      exact ⟨t,h₂,h₁⟩
    · exact False.elim h

end Examples
end Erdos713
