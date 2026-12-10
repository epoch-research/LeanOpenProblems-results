import Submission.OuterInduction

/-!
# A weighted Pósa rotation alternative

Path positions are recorded by a map on the integers `0, …, k`. A rotation
reverses an entire terminal interval, and deletes only an edge incident to
the new last vertex. This permits the usual endpoint count for all paths
obtained by rotations with a fixed prefix.
-/

open SimpleGraph Finset
open scoped Classical

namespace EG.Posa

universe u
variable {V : Type u}

/-- A simple path indexed by its positions (values above `k` are irrelevant). -/
private structure IdxPath (G : SimpleGraph V) (k : ℕ) (p : ℕ → V) : Prop where
  inj : ∀ {i j : ℕ}, i ≤ k → j ≤ k → p i = p j → i = j
  adj : ∀ i < k, G.Adj (p i) (p (i + 1))

private theorem two_path {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    IdxPath G 1 (fun j : ℕ ↦ if j = 0 then x else y) := by
  constructor
  · intro i j hi hj he
    interval_cases i <;> interval_cases j <;> simp_all [h.ne, h.ne.symm]
  · intro i hi
    have : i = 0 := by omega
    simpa [this] using h

private theorem path_bound [Fintype V] {G : SimpleGraph V} {k : ℕ} {p : ℕ → V}
    (h : IdxPath G k p) : k+1 ≤ Fintype.card V := by
  have inj : Set.InjOn p (↑(range (k+1))) := by
    intro i hi j hj hij
    exact h.inj (by simpa [Nat.lt_succ_iff] using hi) (by simpa [Nat.lt_succ_iff] using hj) hij
  have := card_le_univ ((range (k+1)).image p)
  simpa [card_image_of_injOn inj] using this

private theorem longest [Fintype V] {G : SimpleGraph V} (hG : G ≠ ⊥) :
    ∃ k p, 0 < k ∧ IdxPath G k p ∧ ∀ j q, IdxPath G j q → j ≤ k := by
  classical
  obtain ⟨x,y,hxy⟩ := ne_bot_iff_exists_adj.mp hG
  let P (k : ℕ) := ∃ p, IdxPath G k p
  have one : P 1 := ⟨_, two_path hxy⟩
  have h1 : 1 ≤ Fintype.card V := (Nat.le_succ _).trans (path_bound (two_path hxy))
  have hf : P (Nat.findGreatest P (Fintype.card V)) := Nat.findGreatest_spec h1 one
  obtain ⟨p, hp⟩ := hf
  exact ⟨_, p, Nat.le_findGreatest h1 one, hp, fun j q h ↦
    Nat.le_findGreatest ((Nat.le_succ j).trans (path_bound h)) ⟨q,h⟩⟩

/-- Consecutive positions in either direction. -/
private def Near (i j : ℕ) := i+1=j ∨ j+1=i

/-- The index involution for one pivot move. -/
private def revAfter (i k j : ℕ) : ℕ := if j ≤ i then j else k+i+1-j

private theorem rev_le {i k j : ℕ} (_hi : i < k) (hj : j ≤ k) : revAfter i k j ≤ k := by
  dsimp [revAfter]; split <;> omega

private theorem rev_invol {i k j : ℕ} (_hi : i < k) (hj : j ≤ k) :
    revAfter i k (revAfter i k j) = j := by
  by_cases h : j ≤ i
  · simp [revAfter, h]
  · have hh : ¬ k+i+1-j ≤ i := by omega
    simp [revAfter, h, hh]; omega

private theorem rev_tail {i k : ℕ} (hi : i < k) : revAfter i k k = i+1 := by
  simp [revAfter, not_le.mpr hi]; omega

private theorem rev_ge {i k j s : ℕ} (_hi : i < k) (hsi : s ≤ i) (hsj : s ≤ j) (hjk : j ≤ k) :
    s ≤ revAfter i k j := by
  dsimp [revAfter]; split <;> omega

private theorem rotated_path {G : SimpleGraph V} {k : ℕ} {p : ℕ → V}
    (hp : IdxPath G k p) {i : ℕ} (hi : i < k) (hadj : G.Adj (p i) (p k)) :
    IdxPath G k (p ∘ revAfter i k) := by
  constructor
  · intro a b ha hb h
    have hh := hp.inj (rev_le hi ha) (rev_le hi hb) h
    simpa [rev_invol hi ha, rev_invol hi hb] using congrArg (revAfter i k) hh
  · intro j hj
    by_cases h : j < i
    · simpa [Function.comp, revAfter, h.le, Nat.succ_le_of_lt h] using hp.adj j hj
    by_cases h' : j = i
    · subst j; simpa [Function.comp, revAfter] using hadj
    have aa : ¬j ≤ i := by omega
    have bb : ¬j+1 ≤ i := by omega
    have cc : k+i+1-(j+1)<k := by omega
    have dd : k+i+1-(j+1)+1=k+i+1-j := by omega
    simpa only [Function.comp_apply, revAfter, if_neg aa, if_neg bb, dd] using (hp.adj _ cc).symm

/-- Rotations never remove an old path edge except at the pivot break. -/
private theorem rev_near {i k j l : ℕ} (_hi : i < k) (hj : j ≤ k) (hl : l ≤ k)
    (hn : Near j l) (hjne : j ≠ i+1) (hlne : l ≠ i+1) :
    Near (revAfter i k j) (revAfter i k l) := by
  unfold Near at hn ⊢; unfold revAfter
  split <;> split <;> omega

private def Step (G : SimpleGraph V) (s k : ℕ) (p q : ℕ → V) : Prop :=
  ∃ i, s ≤ i ∧ i < k ∧ G.Adj (p i) (p k) ∧ q = p ∘ revAfter i k

private abbrev Reach (G : SimpleGraph V) (s k : ℕ) := Relation.ReflTransGen (Step G s k)

private theorem reach_path {G : SimpleGraph V} {s k : ℕ} {p q : ℕ → V}
    (hp : IdxPath G k p) (h : Reach G s k p q) : IdxPath G k q := by
  induction h with
  | refl => exact hp
  | tail h step ih =>
    obtain ⟨i,_,hi,hadj,rfl⟩ := step
    exact rotated_path ih hi hadj

private noncomputable def chunk (p : ℕ → V) (s k : ℕ) : Finset V := (Icc s k).image p

private theorem mem_chunk {p : ℕ → V} {s k : ℕ} {v : V} :
    v ∈ chunk p s k ↔ ∃ j, s ≤ j ∧ j ≤ k ∧ p j = v := by simp [chunk, and_assoc]

private theorem chunk_rot {s i k : ℕ} {p : ℕ → V} (hs : s ≤ i) (hi : i < k) :
    chunk (p ∘ revAfter i k) s k = chunk p s k := by
  ext v
  simp only [mem_chunk, Function.comp_apply]
  constructor
  · rintro ⟨j,hsj,hjk,rfl⟩
    exact ⟨_, rev_ge hi hs hsj hjk, rev_le hi hjk, rfl⟩
  · rintro ⟨j,hsj,hjk,rfl⟩
    exact ⟨_, rev_ge hi hs hsj hjk, rev_le hi hjk, by rw [rev_invol hi hjk]⟩

private theorem reach_chunk {G : SimpleGraph V} {s k : ℕ} {p q : ℕ → V}
    (h : Reach G s k p q) : chunk q s k = chunk p s k := by
  induction h with
  | refl => rfl
  | tail h step ih =>
    obtain ⟨i,hsi,hi,_,rfl⟩ := step
    exact (chunk_rot hsi hi).trans ih

private noncomputable def ends [Fintype V] (G : SimpleGraph V) (s k : ℕ) (p : ℕ → V) : Finset V :=
  univ.filter fun x ↦ ∃ q, Reach G s k p q ∧ q k = x

private theorem endpoint_mem [Fintype V] {G : SimpleGraph V} {s k : ℕ} {p q : ℕ → V}
    (h : Reach G s k p q) : q k ∈ ends G s k p := mem_filter.mpr ⟨mem_univ _, q, h, rfl⟩

private theorem protected_pair [Fintype V] {G : SimpleGraph V} {s k a b : ℕ} {p q : ℕ → V}
    (hab : Near a b) (ha : a ≤ k) (hb : b ≤ k) (hx : p a ∉ ends G s k p)
    (hy : p b ∉ ends G s k p) (hr : Reach G s k p q) :
    ∃ j l, j ≤ k ∧ l ≤ k ∧ Near j l ∧ q j=p a ∧ q l=p b := by
  induction hr with
  | refl => exact ⟨a, b, ha, hb, hab, rfl, rfl⟩
  | @tail q r h st ih =>
    obtain ⟨i,hsi,hi,hadj,rfl⟩ := st
    have hnew : Reach G s k p (q ∘ revAfter i k) := h.tail ⟨_,hsi,hi,hadj,rfl⟩
    have hsuc : q (i+1) ∈ ends G s k p := by simpa [rev_tail hi] using endpoint_mem hnew
    obtain ⟨j,l,hj,hl,hn,hxj,hyl⟩ := ih
    have hjne : j ≠ i+1 := by rintro rfl; exact hx (hxj ▸ hsuc)
    have hlne : l ≠ i+1 := by rintro rfl; exact hy (hyl ▸ hsuc)
    exact ⟨_,_,rev_le hi hj, rev_le hi hl, rev_near hi hj hl hn hjne hlne,
      by simpa [rev_invol hi hj], by simpa [rev_invol hi hl]⟩

private theorem reach_zero {G : SimpleGraph V} {s k : ℕ} {p q : ℕ → V}
    (hr : Reach G s k p q) : q 0 = p 0 := by
  induction hr with
  | refl => rfl
  | tail _ st ih => obtain ⟨_,_,_,_,rfl⟩ := st; simpa [revAfter] using ih

private theorem reach_all {G : SimpleGraph V} {s k : ℕ} {p q : ℕ → V}
    (hr : Reach G s k p q) : chunk q 0 k = chunk p 0 k := by
  induction hr with
  | refl => rfl
  | tail _ st ih => obtain ⟨_,_,hi,_,rfl⟩ := st; exact (chunk_rot (Nat.zero_le _) hi).trans ih

private theorem nbr_on_path {G : SimpleGraph V} {k : ℕ} {p : ℕ → V}
    (hp : IdxPath G k p) (hmax : ∀ j q, IdxPath G j q → j ≤ k) {z : V} (hz : G.Adj (p k) z) :
    ∃ j ≤ k, p j = z := by
  by_contra! h
  let q (j : ℕ) := if j ≤ k then p j else z
  have hq : IdxPath G (k+1) q := by
    constructor
    · intro i j hi hj e
      by_cases h1 : i ≤ k <;> by_cases h2 : j ≤ k
      · exact hp.inj h1 h2 (by simpa [q,h1,h2] using e)
      · exact (h i h1 (by simpa [q,h1,h2] using e)).elim
      · exact (h j h2 (by simpa [q,h1,h2] using e.symm)).elim
      · omega
    · intro i hi
      by_cases h1 : i < k
      · simpa [q,h1.le,Nat.succ_le_of_lt h1] using hp.adj i h1
      · have : i=k := by omega
        subst i; simpa [q] using hz
  have := hmax _ _ hq
  omega

private theorem from_indices_cycle {G : SimpleGraph V} {k i : ℕ} {q : ℕ → V}
    (hq : IdxPath G k q) (hik : i+2 ≤ k) (hiz : G.Adj (q k) (q i)) :
    ∃ p : G.Walk (q k) (q k), p.IsCycle ∧ chunk q i k ⊆ p.support.toFinset := by
  let f : Fin (k-i+1) → V := fun j ↦ q (i+j)
  let l := List.ofFn f
  have hn : l ≠ [] := by simp [l]
  have hch : l.IsChain G.Adj := by
    apply List.isChain_ofFn.mpr
    intro j hj
    exact hq.adj (i+j) (by omega)
  have hhead : l.head hn = q i := by simp [l,f]
  have hlast : l.getLast hn = q k := by
    change (List.ofFn f).getLast _ = _
    rw [List.getLast_ofFn]; apply congrArg q; change i+(k-i+1-1) = k; omega
  let t := (Walk.ofSupport l hn hch).copy hhead hlast
  have ht : t.support=l := by simp [t,Walk.support_ofSupport]
  have htlen : t.length=k-i := by simp [t,Walk.length_ofSupport,l]
  let c := Walk.cons hiz t
  have hc : c.IsCycle := by
    apply Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    constructor
    · change (Walk.cons hiz t).tail.IsPath
      rw [Walk.tail_cons]
      apply (Walk.isPath_copy t _ _).mpr
      rw [Walk.isPath_def, ht]
      apply List.nodup_ofFn.mpr
      intro a b hab
      apply Fin.ext
      have h := hq.inj (show i+a.val≤k by have := a.isLt; omega)
        (show i+b.val≤k by have := b.isLt; omega) hab
      omega
    · simp [c, htlen]; omega
  refine ⟨c,hc,?_⟩
  intro z hz
  obtain ⟨j,hij,hjk,rfl⟩ := mem_chunk.mp hz
  simp only [c,Walk.support_cons,ht,List.mem_toFinset,List.mem_cons,l,List.mem_ofFn]
  exact Or.inr ⟨⟨j-i,by omega⟩, congrArg q (show i+(j-i)=j by omega)⟩

private theorem choose_suffix {k : ℕ} {p : ℕ → V} (hk : 0 < k)
    (w : V → ℝ) (hw : ∀ x, w x ≤ 1) :
    ∃ s, s < k ∧ (∑ x ∈ chunk p s k, w x) ≤ 3 ∧
      (0 < s → 2 ≤ ∑ x ∈ chunk p s k, w x) := by
  let P (s : ℕ) : Prop := 2 ≤ ∑ x ∈ chunk p s k, w x
  by_cases h : P 0
  · let s := Nat.findGreatest P k
    have hs : P s := Nat.findGreatest_spec (Nat.zero_le _) h
    have hsk : s ≤ k := Nat.findGreatest_le k
    have hn : s < k := by
      apply lt_of_le_of_ne hsk
      intro eq
      have : 2 ≤ w (p k) := by simpa [P, eq, chunk] using hs
      linarith [hw (p k)]
    have h' := Nat.findGreatest_is_greatest (P := P) (n := k) (show s < s+1 by omega) hn
    change ¬ 2 ≤ ∑ x ∈ chunk p (s+1) k, w x at h'
    refine ⟨s,hn,?_,fun _ ↦ hs⟩
    have hi : chunk p s k = insert (p s) (chunk p (s+1) k) := by
      ext z; simp only [mem_chunk,mem_insert,eq_comm (a := z) (b := p s)]
      constructor
      · rintro ⟨j,hj,hj',rfl⟩; rcases hj.eq_or_lt with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨_,hlt,hj',rfl⟩
      · rintro (rfl | ⟨j,hj,hj',rfl⟩)
        · exact ⟨s,le_rfl,hsk,rfl⟩
        · exact ⟨_,by omega,hj',rfl⟩
    rw [hi]
    by_cases hm : p s ∈ chunk p (s+1) k
    · rw [insert_eq_of_mem hm]; linarith
    · rw [sum_insert hm]; linarith [hw (p s)]
  · change ¬2 ≤ ∑ x ∈ chunk p 0 k, w x at h
    exact ⟨0,hk,by linarith,by omega⟩

private theorem original_neighbor [Fintype V] {G : SimpleGraph V} {s k : ℕ} {p q : ℕ → V}
    (hp : IdxPath G k p) (hr : Reach G s k p q) {j : ℕ} (hj : j < k) (hsi : s ≤ j)
    (hadj : G.Adj (q j) (q k)) :
    ∃ t ≤ k, p t=q j ∧ (p t ∈ ends G s k p ∨
      ∃ b ≤ k, Near t b ∧ p b ∈ ends G s k p) := by
  classical
  have hq := reach_path hp hr
  have hm : q j ∈ chunk q 0 k := mem_chunk.mpr ⟨_,Nat.zero_le _,hj.le,rfl⟩
  rw [reach_all hr] at hm
  obtain ⟨t,_,ht,hpt⟩ := mem_chunk.mp hm
  refine ⟨_,ht,hpt,?_⟩
  by_contra! hn
  have hx := hn.1
  have hnon : ∀ b ≤ k, Near t b → p b ∉ ends G s k p := hn.2
  have hlast : p k ∈ ends G s k p := endpoint_mem (.refl : Reach G s k p p)
  have htk : t<k := by apply lt_of_le_of_ne ht; rintro rfl; contradiction
  have nxt : q (j+1) ∈ ends G s k p := by
    have hr' := hr.tail (show Step G s k q (q ∘ revAfter j k) from ⟨_,hsi,hj,hadj,rfl⟩)
    simpa only [Function.comp_apply, rev_tail hj] using endpoint_mem hr'
  have lost (b : ℕ) (hb : b≤k) (hnb : Near t b) : ∃ l, l+1=j ∧ q l=p b := by
    have hxb := hnon b hb hnb
    obtain ⟨j',l,hj',hl,hnj,hqj,hql⟩ := protected_pair hnb ht hb hx hxb hr
    have ej := hq.inj hj' hj.le (hqj.trans hpt)
    subst j'
    rcases hnj with e | e
    · exact False.elim (hxb (hql ▸ e ▸ nxt))
    · exact ⟨l,e,hql⟩
  obtain ⟨l,hl,hql⟩ := lost (t+1) htk (Or.inl rfl)
  by_cases ht0 : t=0
  · subst t
    have e := hq.inj (Nat.zero_le k) hj.le ((reach_zero hr).trans hpt)
    omega
  · obtain ⟨l',hl',hql'⟩ := lost (t-1) (by omega) (Or.inr (by omega))
    have he : l=l' := by omega
    have := hp.inj htk (show t-1 ≤k by omega) (hql.symm.trans (he ▸ hql'))
    omega

/-- The Pósa set for an arbitrary vertex price bounded by one. -/
theorem weighted_alternative [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥)
    (w : V → ℝ) (hw₀ : ∀ x, 0 ≤ w x) (hw₁ : ∀ x, w x ≤ 1) :
    (∃ (v : V) (c : G.Walk v v), c.IsCycle ∧ 1 ≤ ∑ x ∈ c.support.toFinset, w x) ∨
    (∃ X W : Finset V, X.Nonempty ∧ X ⊆ W ∧ W.card ≤ 3 * X.card ∧
      (∑ x ∈ X, w x) ≤ 3 ∧ (∀ x ∈ X, G.neighborSet x ⊆ (W : Set V)) ∧
      (∀ x ∈ X, 0 < G.degree x)) := by
  classical
  apply or_iff_not_imp_left.mpr
  intro hlight
  obtain ⟨k,p,hk,hp,hmax⟩ := longest hG
  obtain ⟨s,hsk,hlightChunk,hlarge⟩ := choose_suffix (p := p) hk w hw₁
  let X := ends G s k p
  let I := (range (k+1)).filter fun j ↦ p j ∈ X
  let W := (I ∪ (I.image (fun j : ℕ ↦ j-1)) ∪ (I.image (fun j : ℕ ↦ j+1))).image p
  have hXch : X ⊆ chunk p s k := by
    intro x hx
    obtain ⟨q,hr,rfl⟩ := (mem_filter.mp hx).2
    rw [← reach_chunk hr]
    exact mem_chunk.mpr ⟨_,hsk.le,le_rfl,rfl⟩
  have hI {j : ℕ} : j ∈ I ↔ j ≤ k ∧ p j ∈ X := by simp [I]
  have hIW {t : ℕ} (ht : t ≤ k) (h : p t ∈ X ∨ ∃ b ≤ k, Near t b ∧ p b ∈ X) : p t ∈ W := by
    apply mem_image.mpr
    refine ⟨t,?_,rfl⟩
    rw [mem_union, mem_union]
    rcases h with hx | ⟨b,hb,hn,x⟩
    · exact Or.inl (Or.inl (hI.mpr ⟨ht,hx⟩))
    · rcases hn with e | e
      · exact Or.inl (Or.inr (mem_image.mpr ⟨b,hI.mpr ⟨hb,x⟩,by omega⟩))
      · exact Or.inr (mem_image.mpr ⟨b,hI.mpr ⟨hb,x⟩,e⟩)
  have hinj : Set.InjOn p (I : Set ℕ) :=
    fun _ hi _ hj h ↦ hp.inj (hI.mp hi).1 (hI.mp hj).1 h
  have hIcard : I.card ≤ X.card := by
    rw [← card_image_of_injOn hinj]
    exact card_le_card fun z hz ↦ by
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
      exact (hI.mp hi).2
  have hWcard : W.card ≤ 3 * X.card := by
    have a : W.card ≤ _ := card_image_le (s := I ∪ I.image (fun j : ℕ ↦ j-1) ∪ I.image (fun j : ℕ ↦ j+1)) (f := p)
    have b := card_union_le (I ∪ I.image (fun j : ℕ ↦ j-1)) (I.image (fun j : ℕ ↦ j+1))
    have c := card_union_le I (I.image (fun j : ℕ ↦ j-1))
    have d := card_image_le (s := I) (f := fun j : ℕ ↦ j-1)
    have e := card_image_le (s := I) (f := fun j : ℕ ↦ j+1)
    omega
  refine ⟨X,W,⟨_,endpoint_mem (.refl : Reach G s k p p)⟩,?_,hWcard,?_,?_,?_⟩
  · intro x hx
    obtain ⟨j,_,hj,rfl⟩ := mem_chunk.mp (hXch hx)
    exact hIW hj (.inl hx)
  · exact (sum_le_sum_of_subset_of_nonneg hXch (fun x _ _ ↦ hw₀ x)).trans hlightChunk
  · intro x hx y hy
    obtain ⟨q,hr,rfl⟩ := (mem_filter.mp hx).2
    have hq := reach_path hp hr
    obtain ⟨j,hj,rfl⟩ := nbr_on_path hq hmax hy
    have hn : j < k := by apply lt_of_le_of_ne hj; rintro rfl; exact G.irrefl hy
    have hs : s ≤ j := by
      by_contra! hbefore
      obtain ⟨c,hc,sub⟩ := from_indices_cycle hq (show j+2 ≤ k by omega) hy
      have sub' : chunk p s k ⊆ c.support.toFinset := by
        rw [← reach_chunk hr]
        intro z hz; obtain ⟨r,h1,h2,rfl⟩ := mem_chunk.mp hz
        exact sub (mem_chunk.mpr ⟨_,by omega,h2,rfl⟩)
      exact hlight ⟨_,c,hc,(by linarith [hlarge (show 0<s by omega),
        sum_le_sum_of_subset_of_nonneg sub' (fun x _ _ ↦ hw₀ x)])⟩
    obtain ⟨t,ht,pt,hnbr⟩ := original_neighbor hp hr hn hs (show G.Adj _ _ from G.adj_symm hy)
    exact pt ▸ hIW ht hnbr
  · intro x hx
    obtain ⟨q,hr,rfl⟩ := (mem_filter.mp hx).2
    refine (G.degree_pos_iff_exists_adj _).mpr ⟨q (k-1),?_⟩
    simpa [show k-1+1=k by omega] using ((reach_path hp hr).adj (k-1) (by omega)).symm

end EG.Posa

open scoped Classical in
/-- Verified global reduction of the conjecture to the dense local elimination lemma. -/
theorem EG.weightedDichotomy {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G ≠ ⊥) :
    EG.WeightedDichotomy G :=
  EG.Posa.weighted_alternative G hG (fun x ↦ EG.weight (G.degree x))
    (fun _ ↦ EG.weight_nonneg _) (fun _ ↦ EG.weight_le_one _)
