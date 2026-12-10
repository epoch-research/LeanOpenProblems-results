import Submission.ExtractFanGrowth

namespace E571.Extracting
open Finset SimpleGraph
open scoped Classical
noncomputable section

/-- Enumerate the bounded words by length and by their letters. Only the
cardinality `Nat.card (Node m l)` will enter the global constants. -/
local instance nodeFintype (m l : ℕ) : Fintype (Node m l) :=
  Fintype.ofSurjective (fun p : (j : Fin (l+1)) × (Fin j.val → Fin m) =>
    (⟨List.ofFn p.2,by simpa using p.1.is_le⟩ : Node m l))
    (fun w => ⟨⟨⟨w.val.length,by have := w.property; omega⟩, w.val.get⟩, Subtype.ext (List.ofFn_get _)⟩)

def treeRoot (m l : ℕ) : Node m l := ⟨[],by simp⟩
def treeChild {m l : ℕ} (u : Node m l) (i : Fin m) (h : u.val.length < l) : Node m l :=
  ⟨i :: u.val, by simpa using h⟩

/-- A shortest missing word has its parent already placed. -/
private theorem boundary {m l : ℕ} (s : Finset (Node m l)) (hr : treeRoot m l ∈ s) (hne : s ≠ univ) :
    ∃ (u : Node m l) (i : Fin m) (h : u.val.length < l), u ∈ s ∧ treeChild u i h ∉ s := by
  obtain ⟨z,hz⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hne)
  let missing := univ \ s
  have hne' : missing.Nonempty := ⟨z, mem_sdiff.mpr ⟨mem_univ _,hz⟩⟩
  obtain ⟨⟨w,hw⟩,hmiss,hmin⟩ := missing.exists_min_image (fun u => u.val.length) hne'
  have hout := (mem_sdiff.mp hmiss).2
  cases w with
  | nil => exact False.elim (hout hr)
  | cons i w =>
    have h : w.length < l := by simpa using hw
    let u : Node m l := ⟨w,h.le⟩
    refine ⟨u,i,h,?_,hout⟩
    by_contra hu
    have hle := hmin u (mem_sdiff.mpr ⟨mem_univ _,hu⟩)
    exact Nat.not_succ_le_self w.length hle

variable {W : Type} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj]

/-- Invariant of the greedy partial embedding. The edge field includes closure
of the placed vertices under taking parents. -/
private structure Placed (G : SimpleGraph W) [DecidableRel G.Adj] (Z A : Finset W) (x : W)
    (K m l : ℕ) (s : Finset (Node m l)) (f : Node m l → W) : Prop where
  root_mem : treeRoot m l ∈ s
  root_eq : f (treeRoot m l) = x
  inj : Set.InjOn f ↑s
  avoid : ∀ u ∈ s, f u ∉ A
  live : ∀ u ∈ s, Viable G Z K (l-u.val.length) (f u)
  edge : ∀ u i h, treeChild u i h ∈ s → u ∈ s ∧ G.Adj (f u) (f (treeChild u i h))

private theorem place_one {Z A : Finset W} {x : W} {K m l : ℕ} {s : Finset (Node m l)}
    {f : Node m l → W} (cap : A.card + Nat.card (Node m l) < K)
    (H : Placed G Z A x K m l s f) (hne : s ≠ univ) :
    ∃ t ∉ s, ∃ g, Placed G Z A x K m l (insert t s) g := by
  obtain ⟨u,i,h,hu,ht⟩ := boundary s H.root_mem hne
  let t := treeChild u i h
  change t ∉ s at ht
  have hd : l-u.val.length = (l-t.val.length)+1 := by simp only [t,treeChild,List.length_cons]; omega
  have hv := H.live u hu
  rw [hd] at hv
  let opts := (G.neighborFinset (f u)).filter (Viable G Z K (l-t.val.length))
  change K ≤ opts.card at hv
  have hb : (A ∪ s.image f).card < opts.card := by
    calc
      _ ≤ A.card + (s.image f).card := card_union_le ..
      _ ≤ A.card + Nat.card (Node m l) := Nat.add_le_add_left
        (card_image_le.trans (s.card_le_univ.trans_eq Nat.card_eq_fintype_card.symm)) _
      _ < K := cap
      _ ≤ _ := hv
  obtain ⟨y,hy,hyfree⟩ := exists_mem_notMem_of_card_lt_card hb
  obtain ⟨hyadj,hylive⟩ := mem_filter.mp hy
  have hyn : y ∉ s.image f := fun ha => hyfree (mem_union_right _ ha)
  let g := Function.update f t y
  have gn : g t = y := Function.update_self ..
  have go {a : Node m l} (ha : a ∈ s) : g a = f a := Function.update_of_ne (show a ≠ t from fun e => ht (e ▸ ha)) ..
  refine ⟨t,ht,g,mem_insert_of_mem H.root_mem,(go H.root_mem).trans H.root_eq,?_,?_,?_,?_⟩
  · rw [coe_insert]; refine (Set.injOn_insert ht).mpr ⟨?_,?_⟩
    · intro a ha b hb' e; exact H.inj ha hb' ((go ha).symm.trans (e.trans (go hb')))
    · rintro ⟨a,ha,eq⟩; exact hyn (mem_image.mpr ⟨a,ha,(go ha).symm.trans (eq.trans gn)⟩)
  · intro a ha; rcases mem_insert.mp ha with rfl | ha
    · rw [gn]; exact fun ha => hyfree (mem_union_left _ ha)
    · rw [go ha]; exact H.avoid _ ha
  · intro a ha; rcases mem_insert.mp ha with rfl | ha
    · rwa [gn]
    · rw [go ha]; exact H.live _ ha
  · intro z j h' ha; rcases mem_insert.mp ha with he | ha
    · have he' : z = u := Subtype.ext (List.cons.inj (congrArg Subtype.val he)).2
      refine ⟨he' ▸ mem_insert_of_mem hu,?_⟩
      rw [he,gn,he',go hu]; exact (G.mem_neighborFinset ..).mp hyadj
    · obtain ⟨hz,he⟩ := H.edge _ _ _ ha
      exact ⟨mem_insert_of_mem hz,by rw [go hz,go ha]; exact he⟩

/-- Greedily embed a fully branching tree rooted at a viable vertex. The
entire image avoids `A`, and the leaves belong to `Z`. -/
theorem embed_viable {Z A : Finset W} {x : W} {K m l : ℕ}
    (cap : A.card + Nat.card (Node m l) < K) (hx : x ∉ A) (hv : Viable G Z K l x) :
    ∃ f : Node m l ↪ W, f (treeRoot m l) = x ∧ (∀ u, f u ∉ A) ∧
      (∀ u i h, G.Adj (f u) (f (treeChild u i h))) ∧ (∀ u, u.val.length = l → f u ∈ Z) := by
  have init : Placed G Z A x K m l {treeRoot m l} (fun _ => x) := by
    refine ⟨mem_singleton_self _,rfl,by simp,
      fun _ _ => hx,?_,?_⟩
    · intro u hu; obtain rfl := mem_singleton.mp hu; simpa [treeRoot] using hv
    · intro u i h he
      have eq := congrArg Subtype.val (mem_singleton.mp he)
      simp [treeChild,treeRoot] at eq
  have finish (n : ℕ) (s : Finset (Node m l)) (f : Node m l → W)
      (hn : Fintype.card (Node m l) - s.card = n) (H : Placed G Z A x K m l s f) :
      ∃ g, Placed G Z A x K m l univ g := by
    induction n using Nat.strong_induction_on generalizing s f with
    | h n ih =>
      by_cases he : s = univ
      · exact ⟨f,he ▸ H⟩
      obtain ⟨t,ht,g,H'⟩ := place_one cap H he
      apply ih _ _ _ _ rfl H'
      have hle := (insert t s).card_le_univ
      rw [card_insert_of_notMem ht] at hle ⊢; omega
  obtain ⟨g,H⟩ := finish _ _ _ rfl init
  have hi : Function.Injective g := fun a b => H.inj (mem_univ a) (mem_univ b)
  refine ⟨⟨g,hi⟩,H.root_eq,fun u => H.avoid u (mem_univ _),fun u i h => (H.edge u i h (mem_univ _)).2,?_⟩
  intro u hu
  have hv' := H.live u (mem_univ _)
  rwa [hu,Nat.sub_self] at hv'

end
end E571.Extracting
