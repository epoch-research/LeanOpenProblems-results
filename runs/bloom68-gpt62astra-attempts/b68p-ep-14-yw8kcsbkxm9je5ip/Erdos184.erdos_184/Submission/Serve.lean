import Submission.Jobs

/-!
# Serving the jobs of one channel

A connector pays for its edges from the reservoir and charges its two
ends, but no other off-channel vertex, for their incident used edges.
For a two-path job the first connector's *vertices* are forbidden on the
second call. This leaves a single simple cycle even when the routes have
arbitrary lengths.
-/

namespace EG184.Local

namespace ServeConstruction

/-- A path with its two ends exposed. `i` contains just its internal vertices. -/
private def seg (a : ℕ) (i : Word) (b : ℕ) : Word := (a :: i) ++ [b]

@[simp] private lemma head_seg (a : ℕ) (i : Word) (b : ℕ) : (seg a i b).headD 0 = a := rfl

@[simp] private lemma last_seg (a : ℕ) (i : Word) (b : ℕ) : (seg a i b).getLastD 0 = b := List.getLastD_concat

@[simp] private lemma mem_seg {a b z : ℕ} {i : Word} : z ∈ seg a i b ↔ z = a ∨ z ∈ i ∨ z = b := by
  simp [seg]

@[simp] private lemma ends_seg (a : ℕ) (i : Word) (b : ℕ) : Lovasz.endpoints (seg a i b) = [a,b] := by
  simp only [Lovasz.endpoints, head_seg, last_seg]

private lemma expose {w : Word} (hl : 2 ≤ w.length) : ∃ a i b, w = seg a i b := by
  cases w with
  | nil => simp at hl
  | cons a t =>
    obtain ⟨i,b,rfl⟩ := (List.eq_nil_or_concat' t).resolve_left (by rintro rfl; simp at hl)
    exact ⟨a,i,b,rfl⟩

private lemma nodup_seg {a b : ℕ} {i : Word} (hn : (seg a i b).Nodup) :
    i.Nodup ∧ a ∉ i ∧ b ∉ i ∧ a ≠ b := by
  have h := List.nodup_append.mp hn
  obtain ⟨ha,hi⟩ := List.nodup_cons.mp h.1
  exact ⟨hi,ha,fun hb => h.2.2 _ (List.mem_cons_of_mem a hb) _ List.mem_cons_self rfl,
    h.2.2 _ List.mem_cons_self _ List.mem_cons_self⟩

/-- Cutting a word at a shared vertex partitions its traversed edge set. -/
private lemma words_splice (u : Word) (b : ℕ) (v : Word) :
    wordEdges (u ++ b :: v) = wordEdges (u ++ [b]) ++ wordEdges (b :: v) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons c u => exact congrArg (s(a,c) :: ·) ih

private lemma edges_splice (u : Word) (b : ℕ) (v : Word) :
    edgeSet (u ++ b :: v) = edgeSet (u ++ [b]) ∪ edgeSet (b :: v) := by
  unfold edgeSet
  rw [words_splice, List.toFinset_append]

private lemma edges_join (a b c : ℕ) (i k : Word) :
    edgeSet (seg a (i ++ b :: k) c) = edgeSet (seg a i b) ∪ edgeSet (seg b k c) := by
  simpa only [seg, List.append_assoc, List.cons_append] using edges_splice (a :: i) b (k ++ [c])

@[simp] private lemma edges_reverse (w : Word) : edgeSet w.reverse = edgeSet w := by
  have sub (u : Word) : edgeSet u.reverse ⊆ edgeSet u := by
    have hc := (Rotation.chain_iff_edges (edgeSet u) u).mpr (fun _ he => List.mem_toFinset.mpr he)
    have hr : u.reverse.IsChain (Rotation.Adj (edgeSet u)) := List.isChain_reverse.mpr
      (hc.imp (fun {x y} h => by
        change s(y,x) ∈ edgeSet u
        rwa [Sym2.eq_swap (a := y) (b := x)]))
    exact fun e he => (Rotation.chain_iff_edges _ _).mp hr e (List.mem_toFinset.mp he)
  exact Finset.Subset.antisymm (sub w) (by simpa using sub w.reverse)

private lemma reverse_seg (a : ℕ) (i : Word) (b : ℕ) : (seg a i b).reverse = seg b i.reverse a := by
  simp [seg, List.reverse_append]

private lemma degree_union_le (P Q : Edges) (v : ℕ) : degree (P ∪ Q) v ≤ degree P v + degree Q v := by
  simp only [degree, Lovasz.degree, Finset.filter_union]
  exact Finset.card_union_le ..

private lemma degree_single_le (x y v : ℕ) : degree {s(x,y)} v ≤ [x,y].count v := by
  by_cases hx : x = v <;> by_cases hy : y = v <;>
    simp [Lovasz.degree, Finset.filter_singleton, Sym2.mem_iff, *, eq_comm]

/-- Outside the interior, at most one edge is charged per occurrence as an end. -/
private lemma degree_seg {v : ℕ} (a : ℕ) (i : Word) (b : ℕ) (hv : v ∉ i) :
    degree (edgeSet (seg a i b)) v ≤ [a,b].count v := by
  induction i generalizing a with
  | nil => exact degree_single_le a b v
  | cons z i ih =>
    have hz : v ≠ z := fun h => hv (List.mem_cons.mpr (.inl h))
    have ht := ih z (fun h => hv (List.mem_cons_of_mem _ h))
    rw [show edgeSet (seg a (z :: i) b) = {s(a,z)} ∪ edgeSet (seg z i b) from edges_join a z b [] i]
    refine (degree_union_le ..).trans ((Nat.add_le_add (degree_single_le a z v) ht).trans ?_)
    simp [List.count_cons, Ne.symm hz, Nat.add_comm]

private abbrev off (A : Finset ℕ) (col : ℕ → Hue) (l : Hue) := A.filter fun z => col z ≠ l

/-- A routed segment, after removing the two endpoint exceptions in `Via`. -/
private structure Link (t : ℕ) (col : ℕ → Hue) (l : Hue) (pool : Edges) (a : ℕ) (i : Word) (b : ℕ) : Prop where
  nodup : (seg a i b).Nodup
  channel : ∀ z ∈ i, col z = l
  len : (seg a i b).length ≤ t^5
  edges : edgeSet (seg a i b) ⊆ pool

private lemma route_link {t : ℕ} {A T : Finset ℕ} {tag : ℕ → ℕ} {col : ℕ → Hue} {R : Hue → Edges}
    (routes : Routes t A T tag col R) (l : Hue) {a b : ℕ} (ha : a ∈ T) (hb : b ∈ T) (hne : a ≠ b)
    (heq : tag a = tag b) (ca : col a ≠ l) (cb : col b ≠ l) {used : Edges} (hu : used ⊆ R l)
    (hn : used.card ≤ t^1006) (da : degree used a ≤ 2*t^950) (db : degree used b ≤ 2*t^950)
    (bad : Finset ℕ) (hnBad : bad.card ≤ t^5) (fa : a ∉ bad) (fb : b ∉ bad) :
    ∃ i, Link t col l (R l \ used) a i b ∧ Disjoint (seg a i b).toFinset bad := by
  obtain ⟨w,hw,hs,he,hd⟩ := routes l a b ha hb hne heq ca cb used hu hn da db bad hnBad fa fb
  have hlen : 2 ≤ w.length := by
    cases w with
    | nil => exact (hw.ne rfl).elim
    | cons x tail =>
      cases tail with
      | nil => exact (hne (hw.head.symm.trans hw.last)).elim
      | cons y tail => simp
  obtain ⟨x,i,y,rfl⟩ := expose hlen
  have hx : x = a := hw.head
  have hy : y = b := (last_seg x i y).symm.trans hw.last
  subst x; subst y
  obtain ⟨_,hia,hib,_⟩ := nodup_seg hs
  refine ⟨i,⟨hs,?_,hw.len,he⟩,hd⟩
  intro z hz
  rcases hw.inside z (mem_seg.mpr (.inr (.inl hz))) with rfl | rfl | h
  · exact (hia hz).elim
  · exact (hib hz).elim
  · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).2

private lemma Link.card {t col l pool a i b} (p : Link t col l pool a i b) :
    (edgeSet (seg a i b)).card ≤ t^5 := by
  refine (List.toFinset_card_le _).trans (le_trans ?_ p.len)
  simp [Lovasz.edges, List.length_zipWith]

private lemma Link.deg {t col l pool a i b} (p : Link t col l pool a i b) {v : ℕ} (hv : col v ≠ l) :
    degree (edgeSet (seg a i b)) v ≤ [a,b].count v := degree_seg _ _ _ (fun h => hv (p.channel v h))

private lemma Link.avoid {t col l pool a i b} (p : Link t col l pool a i b) {z : ℕ}
    (hz : col z ≠ l) (ha : z ≠ a) (hb : z ≠ b) : z ∉ (seg a i b).toFinset := by
  intro h
  rcases mem_seg.mp (List.mem_toFinset.mp h) with h | hi | h
  · exact ha h
  · exact hz (p.channel _ hi)
  · exact hb h

private lemma body_off {A T col l w} (p : GoodPath (off A col l) T w) (v : ℕ) (hv : v ∈ w) :
    col v ≠ l := (Finset.mem_filter.mp (p.path.2.2 v hv)).2

private lemma separated {col : ℕ → Hue} {l : Hue} {p i : Word}
    (hp : ∀ z ∈ p, col z ≠ l) (hi : ∀ z ∈ i, col z = l) : p.Disjoint i :=
  fun {_} hz hz' => hp _ hz (hi _ hz')

/-- Follow the body forward and the route backward. The only putative
cycle of length two would use exactly the same edge in both sets. -/
private lemma cost_one {t A T col l pool a p b i}
    (hp : GoodPath (off A col l) T (seg a p b)) (r : Link t col l pool a i b)
    (hd : Disjoint (edgeSet (seg a p b)) (edgeSet (seg a i b))) :
    cost (edgeSet (seg a p b) ∪ edgeSet (seg a i b)) ≤ 1 := by
  let m := p ++ b :: i.reverse
  have hw : a :: m = seg a p b ++ i.reverse := by simp [m, seg, List.append_assoc]
  have hsimple : (a :: m).Nodup := by
    rw [hw]
    exact hp.path.2.1.append (List.nodup_reverse.mpr (nodup_seg r.nodup).1)
      (separated (body_off hp) (fun z hz => r.channel z (List.mem_reverse.mp hz)))
  have hnon : ¬ (p = [] ∧ i = []) := by
    rintro ⟨rfl,rfl⟩
    have he : s(a,b) ∈ edgeSet (seg a [] b) := List.mem_toFinset.mpr List.mem_cons_self
    exact Finset.disjoint_left.mp hd he he
  have hlen : 3 ≤ (a :: m).length := by
    simp only [m, List.length_cons, List.length_append, List.length_reverse]
    by_contra! h
    exact hnon ⟨List.length_eq_zero_iff.mp (by omega),List.length_eq_zero_iff.mp (by omega)⟩
  have he := edges_join a b a p i.reverse
  rw [← reverse_seg a i b, edges_reverse] at he
  rw [← he]
  exact cost_cycle (w := seg a m a) ⟨a,m,rfl,hlen,hsimple⟩

/-- In cyclic order the four segments are `a--b`, `b--c`, `c--d`, `d--a`.
For simplicity, regroup their vertices into the two bodies followed by
both channel interiors; this only permutes the unrepeated cycle word. -/
private lemma cost_two {t A T col l pool a p b c q d i k}
    (hp : GoodPath (off A col l) T (seg a p b)) (hq : GoodPath (off A col l) T (seg c q d))
    (hd : Disjoint (seg a p b).toFinset (seg c q d).toFinset)
    (r : Link t col l pool b i c) (s : Link t col l pool d k a)
    (avoid : Disjoint (seg d k a).toFinset (seg b i c).toFinset) :
    cost ((edgeSet (seg a p b) ∪ edgeSet (seg c q d)) ∪
      (edgeSet (seg b i c) ∪ edgeSet (seg d k a))) ≤ 1 := by
  let m := p ++ b :: (i ++ c :: (q ++ d :: k))
  have hw : a :: m = seg a p b ++ i ++ seg c q d ++ k := by simp [m, seg, List.append_assoc]
  have hOff := hp.path.2.1.append hq.path.2.1 (List.disjoint_toFinset_iff_disjoint.mp hd)
  have hik : i.Disjoint k := fun {_} hi hk => Finset.disjoint_left.mp avoid
    (List.mem_toFinset.mpr (mem_seg.mpr (.inr (.inl hk)))) (List.mem_toFinset.mpr (mem_seg.mpr (.inr (.inl hi))))
  have hOn := (nodup_seg r.nodup).1.append (nodup_seg s.nodup).1 hik
  have hsep := separated (List.forall_mem_append.mpr ⟨body_off hp,body_off hq⟩)
    (List.forall_mem_append.mpr ⟨r.channel,s.channel⟩)
  have perm : (seg a p b ++ i ++ seg c q d ++ k).Perm ((seg a p b ++ seg c q d) ++ (i ++ k)) := by
    simpa only [List.append_assoc] using
      ((List.perm_append_comm (l₁ := i) (l₂ := seg c q d)).append_left (seg a p b)).append_right k
  have hsimple : (a :: m).Nodup := hw ▸ perm.nodup_iff.mpr (hOff.append hOn hsep)
  have hlen : 3 ≤ (a :: m).length := by simp only [m, List.length_cons, List.length_append]; omega
  have he : edgeSet (seg a m a) = _ := calc
    _ = edgeSet (seg a p b) ∪ (edgeSet (seg b i c) ∪ (edgeSet (seg c q d) ∪ edgeSet (seg d k a))) := by
      dsimp only [m]; rw [edges_join a b a, edges_join b c a, edges_join c d a]
    _ = (edgeSet (seg a p b) ∪ edgeSet (seg c q d)) ∪ (edgeSet (seg b i c) ∪ edgeSet (seg d k a)) := by ac_rfl
  rw [← he]
  exact cost_cycle ⟨a,m,rfl,hlen,hsimple⟩

/-- Interface to a reservoir with the already committed edges removed. -/
private def Ready (t : ℕ) (T : Finset ℕ) (tag : ℕ → ℕ) (col : ℕ → Hue) (l : Hue) (F : Edges) : Prop :=
  ∀ {a b}, a ∈ T → b ∈ T → a ≠ b → tag a = tag b → col a ≠ l → col b ≠ l →
    ∀ bad : Finset ℕ, bad.card ≤ t^5 → a ∉ bad → b ∉ bad →
      ∃ i, Link t col l F a i b ∧ Disjoint (seg a i b).toFinset bad

private def Patch (t : ℕ) (col : ℕ → Hue) (l : Hue) (F : Edges) (W : List Word) (K : Edges) : Prop :=
  K ⊆ F ∧ cost ((W.flatMap wordEdges).toFinset ∪ K) ≤ 1 ∧ K.card ≤ W.length * t^5 ∧
    ∀ v, col v ≠ l → degree K v ≤ (W.flatMap Lovasz.endpoints).count v

private lemma patch_one_iff {t col l F p K} : Patch t col l F [p] K ↔
    K ⊆ F ∧ cost (edgeSet p ∪ K) ≤ 1 ∧ K.card ≤ t^5 ∧
      ∀ v, col v ≠ l → degree K v ≤ (Lovasz.endpoints p).count v := by simp [Patch]

private lemma patch_two_iff {t col l F p q K} : Patch t col l F [p,q] K ↔
    K ⊆ F ∧ cost ((edgeSet p ∪ edgeSet q) ∪ K) ≤ 1 ∧ K.card ≤ 2*t^5 ∧
      ∀ v, col v ≠ l → degree K v ≤ (Lovasz.endpoints p).count v + (Lovasz.endpoints q).count v := by
  simp [Patch]

private lemma patch_one {t A T tag col l F p} (ask : Ready t T tag col l F)
    (hp : GoodPath (off A col l) T p) (heq : tag (p.headD 0) = tag (p.getLastD 0))
    (hd : Disjoint (edgeSet p) F) : ∃ K, Patch t col l F [p] K := by
  obtain ⟨a,p,b,rfl⟩ := expose hp.path.1
  obtain ⟨i,r,_⟩ := ask (a := a) (b := b) hp.source (by simpa only [last_seg] using hp.target)
    (nodup_seg hp.path.2.1).2.2.2 (by simpa only [head_seg, last_seg] using heq)
    (body_off hp _ (by simp)) (body_off hp _ (by simp)) ∅ (by simp) (by simp) (by simp)
  refine ⟨_, patch_one_iff.mpr ⟨r.edges,cost_one hp r (hd.mono_right r.edges),r.card,?_⟩⟩
  intro v hv
  simpa only [ends_seg] using r.deg hv

/-- The two calls can use the same remaining edge pool: excluding the full
first word on the second call excludes its edges too. Commit both together. -/
private lemma patch_aligned {t A T tag col l F p q} (ask : Ready t T tag col l F)
    (hp : GoodPath (off A col l) T p) (hq : GoodPath (off A col l) T q)
    (hd : Disjoint p.toFinset q.toFinset)
    (h₁ : tag (p.headD 0) = tag (q.getLastD 0)) (h₂ : tag (p.getLastD 0) = tag (q.headD 0)) :
    ∃ K, Patch t col l F [p,q] K := by
  obtain ⟨a,p,b,rfl⟩ := expose hp.path.1
  obtain ⟨c,q,d,rfl⟩ := expose hq.path.1
  simp only [head_seg, last_seg] at h₁ h₂
  have ca := body_off hp a (by simp)
  have cb := body_off hp b (by simp)
  have cc := body_off hq c (by simp)
  have cd := body_off hq d (by simp)
  have cross := List.disjoint_iff_ne.mp (List.disjoint_toFinset_iff_disjoint.mp hd)
  have hac := cross a (by simp) c (by simp)
  have had := cross a (by simp) d (by simp)
  have hbc := cross b (by simp) c (by simp)
  have hbd := cross b (by simp) d (by simp)
  obtain ⟨i,r,_⟩ := ask (a := b) (b := c) (by simpa only [last_seg] using hp.target) hq.source
    hbc h₂ cb cc ∅ (by simp) (by simp) (by simp)
  obtain ⟨k,s,avoid⟩ := ask (a := d) (b := a) (by simpa only [last_seg] using hq.target) hp.source
    had.symm h₁.symm cd ca (seg b i c).toFinset ((List.toFinset_card_le _).trans r.len)
    (r.avoid cd hbd.symm (nodup_seg hq.path.2.1).2.2.2.symm) (r.avoid ca (nodup_seg hp.path.2.1).2.2.2 hac)
  refine ⟨_, patch_two_iff.mpr ⟨Finset.union_subset r.edges s.edges,cost_two hp hq hd r s avoid,?_,?_⟩⟩
  · exact (Finset.card_union_le ..).trans (by have := r.card; have := s.card; omega)
  · intro v hv
    refine (degree_union_le ..).trans ((Nat.add_le_add (r.deg hv) (s.deg hv)).trans ?_)
    apply le_of_eq
    simp only [ends_seg, List.count_cons, List.count_nil, Nat.zero_add]
    ac_rfl

private lemma head_reverse (q : Word) : q.reverse.headD 0 = q.getLastD 0 := by
  simp only [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?]

private lemma last_reverse (q : Word) : q.reverse.getLastD 0 = q.headD 0 := by
  simp only [List.headD_eq_head?_getD, List.getLast?_reverse, List.getLastD_eq_getLast?]

private lemma good_reverse {V T q} (hq : GoodPath V T q) : GoodPath V T q.reverse :=
  ⟨⟨by simpa only [List.length_reverse] using hq.path.1,List.nodup_reverse.mpr hq.path.2.1,
     fun z hz => hq.path.2.2 z (List.mem_reverse.mp hz)⟩,head_reverse q ▸ hq.target,last_reverse q ▸ hq.source⟩

private lemma ends_reverse (w : Word) (v : ℕ) : (Lovasz.endpoints w.reverse).count v = (Lovasz.endpoints w).count v := by
  simp only [Lovasz.endpoints, head_reverse, last_reverse, List.count_cons, List.count_nil, Nat.zero_add]
  exact Nat.add_comm ..

private lemma patch_job {t A T tag col l F} (ask : Ready t T tag col l F) (j : Job)
    (hj : j.Good (off A col l) T tag) (hd : Disjoint (j.words.flatMap wordEdges).toFinset F) :
    ∃ K, Patch t col l F j.words K := by
  cases j with
  | one p => exact patch_one ask hj.1 hj.2 (by simpa [Job.words] using hd)
  | two p q =>
    obtain ⟨hp,hq,hd,h⟩ := hj
    rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · obtain ⟨K,hK⟩ := patch_aligned ask hp (good_reverse hq) (by simpa only [List.toFinset_reverse] using hd)
        (by simpa only [last_reverse] using h₁) (by simpa only [head_reverse] using h₂)
      refine ⟨K,patch_two_iff.mpr ?_⟩
      simpa only [edges_reverse, ends_reverse] using patch_two_iff.mp hK
    · exact patch_aligned ask hp hq hd h₁ h₂

set_option exponentiation.threshold 1100 in
private lemma edge_budget {t n m : ℕ} (ht : 1000 ≤ t) (hn : n ≤ 2*t^1000) (hm : m ≤ 7*n) :
    m*t^5 ≤ t^1006 := calc
  _ ≤ (14*t^1000)*t^5 := Nat.mul_le_mul_right _ (by omega)
  _ = 14*t^1005 := by rw [Nat.mul_assoc, ← pow_add]
  _ ≤ t*t^1005 := Nat.mul_le_mul_right _ (by omega)
  _ = t^1006 := (pow_succ' t 1005).symm

private lemma jobList_cons (j : Job) (J : List Job) :
    jobList (j :: J) = j.words.flatMap wordEdges ++ jobList J := List.flatMap_append

private lemma jobEdges_cons (j : Job) (J : List Job) :
    jobEdges (j :: J) = (j.words.flatMap wordEdges).toFinset ∪ jobEdges J := by
  rw [jobEdges, jobList_cons, List.toFinset_append]

private lemma words_count_cons (j : Job) (J : List Job) :
    (jobWords (j :: J)).length = j.words.length + (jobWords J).length := List.length_append

private lemma jobLoad_cons (j : Job) (J : List Job) (v : ℕ) :
    jobLoad (j :: J) v = (j.words.flatMap Lovasz.endpoints).count v + jobLoad J v := by
  change ((j.words ++ jobWords J).flatMap Lovasz.endpoints).count v = _
  rw [List.flatMap_append, List.count_append]

private lemma jobs_le_words (J : List Job) : J.length ≤ (jobWords J).length := by
  induction J with
  | nil => rfl
  | cons j J ih =>
    have h : 1 ≤ j.words.length := by cases j <;> simp [Job.words]
    rw [List.length_cons, words_count_cons]; omega

/-- Serve the tail first. The used-edge and used-degree bounds count *only*
that tail. Thus the same induction hypothesis supplies both the absolute
routing budgets and the accounting after the next job has been added. -/
private lemma serve_aux {t : ℕ} (ht : 1000 ≤ t) {A T : Finset ℕ} (hi : A.card ≤ 2*t^1000)
    {tag : ℕ → ℕ} {col : ℕ → Hue} {R : Hue → Edges} (routes : Routes t A T tag col R) (l : Hue)
    {B : Edges} (hBR : Disjoint B (R l)) (J : List Job) (hg : ∀ j ∈ J, j.Good (off A col l) T tag)
    (hn : (jobList J).Nodup) (hs : jobEdges J ⊆ B) (hc : (jobWords J).length ≤ 7*A.card)
    (hl : ∀ v, jobLoad J v ≤ 2*t^950) :
    ∃ U ⊆ R l, U.card ≤ (jobWords J).length*t^5 ∧ (∀ v, col v ≠ l → degree U v ≤ jobLoad J v) ∧
      cost (jobEdges J ∪ U) ≤ J.length := by
  induction J with
  | nil => exact ⟨∅,Finset.empty_subset _,by simp,fun _ _ => by simp [Lovasz.degree],by simp [jobEdges, jobList, jobWords]⟩
  | cons j J ih =>
    rw [jobList_cons, List.nodup_append'] at hn
    rw [jobEdges_cons, Finset.union_subset_iff] at hs
    rw [words_count_cons] at hc
    obtain ⟨hj,hg⟩ := List.forall_mem_cons.mp hg
    have hcount : (jobWords J).length ≤ 7*A.card := (Nat.le_add_left ..).trans hc
    have hload (v : ℕ) : jobLoad J v ≤ 2*t^950 := (Nat.le_add_left ..).trans
      (by simpa only [jobLoad_cons] using hl v)
    obtain ⟨U,hUR,hcard,hdeg,hcost⟩ := ih hg hn.2.1 hs.2 hcount hload
    have ask : Ready t T tag col l (R l \ U) := by
      intro a b ha hb hab he ca cb bad hbad hfa hfb
      exact route_link routes l ha hb hab he ca cb hUR (hcard.trans (edge_budget ht hi hcount))
        ((hdeg a ca).trans (hload a)) ((hdeg b cb).trans (hload b)) bad hbad hfa hfb
    have hbody := hBR.mono_left hs.1
    obtain ⟨K,hK,hpay,hsize,hinc⟩ := patch_job ask j hj (hbody.mono_right Finset.sdiff_subset)
    obtain ⟨hKR,hKU⟩ := Finset.subset_sdiff.mp hK
    refine ⟨K ∪ U,Finset.union_subset hKR hUR,?_,?_,?_⟩
    · rw [words_count_cons, Nat.add_mul]
      exact (Finset.card_union_le ..).trans (Nat.add_le_add hsize hcard)
    · intro v hv
      rw [jobLoad_cons]; exact (degree_union_le ..).trans (Nat.add_le_add (hinc v hv) (hdeg v hv))
    · have hd : Disjoint ((j.words.flatMap wordEdges).toFinset ∪ K) (jobEdges J ∪ U) :=
        Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_right.mpr
          ⟨List.disjoint_toFinset_iff_disjoint.mpr hn.2.2,hbody.mono_right hUR⟩,
          Finset.disjoint_union_right.mpr ⟨(hBR.mono hs.2 hKR).symm,hKU⟩⟩
      have he : ((j.words.flatMap wordEdges).toFinset ∪ jobEdges J) ∪ (K ∪ U) =
          ((j.words.flatMap wordEdges).toFinset ∪ K) ∪ (jobEdges J ∪ U) := by ac_rfl
      rw [jobEdges_cons, he]
      simpa only [List.length_cons, Nat.add_comm 1] using (cost_union hd).trans (Nat.add_le_add hpay hcost)

end ServeConstruction

/-- Close every job of one channel using just reservoir edges. The bodies
are edge-disjoint; the routing load is counted with endpoint multiplicity. -/
theorem serve_jobs {t : ℕ} (ht : 1000 ≤ t) {A T : Finset ℕ} (hi : A.card ≤ 2*t^1000) (_hTA : T ⊆ A)
    {col : ℕ → Hue} {tag : ℕ → ℕ} {R : Hue → Edges} (routes : Routes t A T tag col R) (l : Hue)
    {V : Finset ℕ} (hV : V = A.filter fun v => col v ≠ l) {B : Edges} (hBR : Disjoint B (R l))
    (J : List Job) (hg : ∀ j ∈ J, j.Good V T tag) (hn : (jobList J).Nodup) (hs : jobEdges J ⊆ B)
    (hc : (jobWords J).length ≤ 7*A.card) (hl : ∀ v, jobLoad J v ≤ 2*t^950) :
    ∃ U ⊆ R l, cost (jobEdges J ∪ U) ≤ (jobWords J).length := by
  subst V
  obtain ⟨U,hUR,_,_,hcost⟩ := ServeConstruction.serve_aux ht hi routes l hBR J hg hn hs hc hl
  exact ⟨U,hUR,hcost.trans (ServeConstruction.jobs_le_words J)⟩

end EG184.Local
