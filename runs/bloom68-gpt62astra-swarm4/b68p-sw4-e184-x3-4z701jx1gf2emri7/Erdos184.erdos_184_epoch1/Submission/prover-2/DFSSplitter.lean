import Submission.HereditarySparse

/-!
# A small-overlap splitter at bounded circumference

Follow a connected region of unexposed vertices down a simple path, cutting away all
other components at each step. Any boundary vertex still adjacent to the region must
lie close to the tip of the path: a far boundary vertex makes a long cycle using a
path inside the region. By taking a minimal union of components of size at least `k`
a whole step removes between `k` and `2*k` vertices, with at most `t` boundary vertices.
-/

namespace E184
namespace DFS

private abbrev step (e : Edges) (x y : ℕ) := s(x,y) ∈ e
private theorem step_symm {e : Edges} {x y : ℕ} (h : step e x y) : step e y x :=
  by change s(y,x) ∈ e; rwa [Sym2.eq_swap (a := y) (b := x)]

private def graphOn (e : Edges) (w : Nodes) : SimpleGraph w where
  Adj x y := step e x.1 y.1 ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨step_symm h.1, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

/-- `s` is a union of components relative to `w`. -/
private def Closed (e : Edges) (w s : Nodes) : Prop :=
  ∀ ⦃x y : ℕ⦄, x ∈ s → y ∈ w → step e x y → y ∈ s

private theorem closed_trans {e : Edges} {s u w : Nodes}
    (hu : Closed e w u) (hs : Closed e u s) (hsu : s ⊆ u) : Closed e w s :=
  fun _ _ hx hy hxy => hs hx (hu (hsu hx) hy hxy) hxy

private theorem closed_compl {e : Edges} {w s : Nodes} (h : Closed e w s) :
    Closed e w (w \ s) := by
  intro x y hx hy hxy
  obtain ⟨hxw, hxs⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hy, fun hys => hxs (h hys hxw (step_symm hxy))⟩

private theorem reach_closed {e : Edges} {w s : Nodes} (hs : Closed e w s) {u v : w}
    (hr : (graphOn e w).Reachable u v) (hu : u.1 ∈ s) : v.1 ∈ s := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hr
  induction hr with
  | refl => exact hu
  | @tail x y _ h ih => exact hs ih y.2 h.1

private theorem preconnected_closed {e : Edges} {w s : Nodes} (hc : (graphOn e w).Preconnected)
    (hs : Closed e w s) (hsw : s ⊆ w) (hne : s.Nonempty) : s = w := by
  obtain ⟨x, hx⟩ := hne
  apply Finset.Subset.antisymm hsw
  intro y hy
  exact reach_closed hs (hc ⟨x, hsw hx⟩ ⟨y, hy⟩) hx

private theorem exists_component_split {e : Edges} {w : Nodes}
    (hn : ¬ (graphOn e w).Preconnected) :
    ∃ u : Nodes, u ⊆ w ∧ u.Nonempty ∧ (w \ u).Nonempty ∧ Closed e w u := by
  classical
  simp only [SimpleGraph.Preconnected, not_forall] at hn
  obtain ⟨x, y, hxy⟩ := hn
  let u := w.filter fun z => ∃ hz : z ∈ w, (graphOn e w).Reachable x ⟨z,hz⟩
  refine ⟨u, Finset.filter_subset _ _, ⟨x.1, Finset.mem_filter.mpr ⟨x.2, x.2, .rfl⟩⟩,
    ⟨y.1, Finset.mem_sdiff.mpr ⟨y.2, fun hy => ?_⟩⟩, ?_⟩
  · obtain ⟨_, _, hr⟩ := Finset.mem_filter.mp hy
    exact hxy hr
  · intro z b hz hb hzb
    obtain ⟨_, hzw, hr⟩ := Finset.mem_filter.mp hz
    by_cases h : z = b
    · simpa [← h] using hz
    · have ha : (graphOn e w).Adj ⟨z,hzw⟩ ⟨b,hb⟩ := ⟨hzb, fun eq => h (congrArg Subtype.val eq)⟩
      exact Finset.mem_filter.mpr ⟨hb, hb, hr.trans ha.reachable⟩

/-- A minimal closed set of size at least `k` is either small already, or connected. -/
private theorem choose_region (e : Edges) (w : Nodes) (k : ℕ) (hk : k ≤ w.card) :
    ∃ s : Nodes, s ⊆ w ∧ k ≤ s.card ∧ Closed e w s ∧
      (s.card ≤ 2*k ∨ (graphOn e s).Preconnected) := by
  classical
  let fs := w.powerset.filter (fun u => k ≤ u.card ∧ Closed e w u)
  have hw : w ∈ fs := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), hk,
    fun _ _ _ hy _ => hy⟩
  obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image fs Finset.card ⟨w, hw⟩
  obtain ⟨hsw, hks, hcl⟩ := Finset.mem_filter.mp hs
  replace hsw : s ⊆ w := Finset.mem_powerset.mp hsw
  refine ⟨s, hsw, hks, hcl, ?_⟩
  by_cases h : s.card ≤ 2*k
  · exact .inl h
  right
  by_contra hn
  obtain ⟨u, hus, hne, hne', hcu⟩ := exists_component_split hn
  have small (a : Nodes) (has : a ⊆ s) (hcn : Closed e s a) (hlt : a.card < s.card) :
      a.card < k := by
    by_contra! hak
    exact (Nat.not_le_of_gt hlt) (hmin a (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (has.trans hsw), hak, closed_trans hcl hcn has⟩))
  have hadd := Finset.card_sdiff_add_card_eq_card hus
  have h1 := Finset.card_pos.mpr hne
  have h2 := Finset.card_pos.mpr hne'
  have := small u hus hcu (by omega)
  have := small (s \ u) Finset.sdiff_subset (closed_compl hcu) (by omega)
  omega

private theorem path_in {e : Edges} {w : Nodes} (hconn : (graphOn e w).Preconnected)
    {a z : ℕ} (haz : a ∈ w) (hzz : z ∈ w) :
    ∃ q : List ℕ, q.Nodup ∧ q.IsChain (step e) ∧ q.head? = some z ∧ q.getLast? = some a ∧
      ∀ b ∈ q, b ∈ w := by
  obtain ⟨p,hp⟩ := (hconn (⟨z,hzz⟩ : w) ⟨a,haz⟩).exists_isPath
  refine ⟨p.support.map Subtype.val, List.Nodup.map Subtype.val_injective hp.support_nodup,
    (List.isChain_map _).mpr ((p.isChain_adj_support).imp (fun _ _ h => h.1)), ?_, ?_, ?_⟩
  · rw [List.head?_map, List.head?_eq_some_head p.support_ne_nil, p.head_support]; rfl
  · rw [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil, p.getLast_support]; rfl
  · intro b hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
    exact v.2

private theorem chain_edges {p : List ℕ} {e : Edges} (h : p.IsChain (step e)) : pedges p ⊆ e := by
  induction p with
  | nil => simp
  | cons a p ih =>
    cases p with
    | nil => simp
    | cons b p =>
      obtain ⟨hab,ht⟩ := List.isChain_cons_cons.mp h
      simpa [pedges_cons_cons] using Finset.insert_subset hab (ih ht)


/-- Every edge from the region to the path ends within `t` vertices of its tip. -/
private theorem near_tip {t a z y : ℕ} {e : Edges} {p : List ℕ} {w : Nodes}
    (hcirc : ∀ q : List ℕ, q.Nodup → 3 ≤ q.length → cedges q ⊆ e → q.length ≤ t)
    (ht : 2 ≤ t) (hn : (a::p).Nodup) (hc : (a::p).IsChain (step e))
    (hout : ∀ b ∈ p, b ∉ w) (hconn : (graphOn e w).Preconnected) (ha : a ∈ w) (hz : z ∈ w)
    (hy : y ∈ a::p) (hzy : step e z y) : y ∈ (a::p).take t := by
  rcases List.mem_cons.mp hy with rfl | hyp
  · cases t with | zero => omega | succ n => simp
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp hyp
  let d := (a::u) ++ [y]
  have hd : a :: (u ++ y::v) = d ++ v := by simp [d]
  have hpre : d <+: a :: (u ++ y::v) := ⟨v,hd.symm⟩
  have hdlen : d.length ≤ t := by
    by_contra! hgt
    obtain ⟨q,hqn,hqc,hqz,hqa,hqw⟩ := path_in hconn ha hz
    obtain ⟨r, rfl⟩ := List.getLast?_eq_some_iff.mp hqa
    have hqn' := List.nodup_append'.mp hqn
    have hdp : (d ++ r).Nodup := hpre.sublist.nodup hn |>.append hqn'.1 (by
      intro b hb hb'
      have hbr : b ∈ w := hqw b (List.mem_append_left _ hb')
      rcases List.mem_cons.mp (hpre.subset hb) with rfl | hb''
      · exact hqn'.2.2 hb' (by simp)
      · exact hout b hb'' hbr)
    have hcc : (d ++ (r ++ [a])).IsChain (step e) := (hc.prefix hpre).append hqc (by
      intro i hi j hj
      have hi' : y = i := by simpa only [d, List.getLast?_concat, Option.mem_some_iff] using hi
      have hj' : z = j := by simpa [hqz] using hj
      subst i; subst j; exact step_symm hzy)
    have he : cedges (d ++ r) ⊆ e := by simpa [cedges,d,List.append_assoc] using chain_edges hcc
    have hlen : (d ++ r).length = d.length + r.length := List.length_append
    have := hcirc (d++r) hdp (by omega) he
    omega
  rw [hd, List.take_append, List.take_of_length_le hdlen]
  exact List.mem_append_left _ (by simp [d])

/-- `GoodRegion` gives the set to peel, together with a small set containing its boundary. -/
private def GoodRegion (v : Nodes) (e : Edges) (k t : ℕ) :=
  ∃ s b : Nodes, s ⊆ v ∧ b ⊆ v ∧ k ≤ s.card ∧ s.card ≤ 2*k ∧ b.card ≤ t ∧
    ∀ ⦃x y : ℕ⦄, x ∈ s → y ∈ v → step e x y → y ∉ s → y ∈ b

private theorem descend {v : Nodes} {e : Edges} {t k : ℕ} (hk : 0 < k) (ht : 2 ≤ t)
    (hcirc : ∀ q : List ℕ, q.Nodup → 3 ≤ q.length → cedges q ⊆ e → q.length ≤ t)
    (w : Nodes) (a : ℕ) (p : List ℕ) (hwv : w ⊆ v) (hw : 2*k < w.card)
    (hconn : (graphOn e w).Preconnected) (ha : a ∈ w)
    (hn : (a::p).Nodup) (hc : (a::p).IsChain (step e))
    (hpv : ∀ b ∈ p, b ∈ v) (hout : ∀ b ∈ p, b ∉ w)
    (hbd : ∀ ⦃x y : ℕ⦄, x ∈ w → y ∈ v → step e x y → y ∉ w → y ∈ p) :
    GoodRegion v e k t := by
  classical
  obtain ⟨s, hsw', hsmin, hcl, hs⟩ := choose_region e (w.erase a) k (by
    rw [Finset.card_erase_of_mem ha]; omega)
  have hsw : s ⊆ w := hsw'.trans (Finset.erase_subset _ _)
  have has : a ∉ s := fun h => (Finset.notMem_erase _ _) (hsw' h)
  have hbd' ⦃x y : ℕ⦄ (hx : x ∈ s) (hy : y ∈ v) (hxy : step e x y) (hys : y ∉ s) : y ∈ a::p := by
    by_cases h : y ∈ w
    · by_cases hya : y = a
      · simp [hya]
      · exact False.elim <| hys <| hcl hx (Finset.mem_erase.mpr ⟨hya, h⟩) hxy
    · exact List.mem_cons_of_mem _ (hbd (hsw hx) hy hxy h)
  by_cases hsmall : s.card ≤ 2*k
  · refine ⟨s, ((a::p).take t).toFinset, hsw.trans hwv, ?_, hsmin, hsmall,
      (List.toFinset_card_le _).trans (List.length_take_le ..), ?_⟩
    · intro b hb
      rcases List.mem_cons.mp ((List.take_sublist _ _).subset (List.mem_toFinset.mp hb)) with rfl | hp
      · exact hwv ha
      · exact hpv b hp
    · intro x y hx hy hxy hys
      exact List.mem_toFinset.mpr (near_tip hcirc ht hn hc hout hconn ha (hsw hx) (hbd' hx hy hxy hys) hxy)
  · have hcs := hs.resolve_left hsmall
    have hnb : ∃ b ∈ s, step e b a := by
      by_contra! hnot
      have hcw : Closed e w s := by
        intro b y hb hy hby
        by_cases hya : y = a
        · exact False.elim ((hnot b hb) (hya ▸ hby))
        · exact hcl hb (Finset.mem_erase.mpr ⟨hya, hy⟩) hby
      have hs_eq := preconnected_closed hconn hcw hsw (Finset.card_pos.mp (by omega))
      exact has (hs_eq ▸ ha)
    obtain ⟨b, hb, hba⟩ := hnb
    have hout' : ∀ i ∈ a::p, i ∉ s := by
      intro i hi his
      rcases List.mem_cons.mp hi with rfl | hi'
      · exact has his
      · exact hout _ hi' (hsw his)
    exact descend hk ht hcirc s b (a::p) (hsw.trans hwv) (by omega) hcs hb
      (List.nodup_cons.mpr ⟨fun h => hout' _ h hb, hn⟩) (.cons_cons hba hc)
      (by intro i hi; rcases List.mem_cons.mp hi with rfl | hp; exact hwv ha; exact hpv _ hp)
      hout' hbd'
termination_by w.card
decreasing_by
  exact (Finset.card_le_card hsw').trans_lt (Finset.card_lt_card (Finset.erase_ssubset ha))


private theorem small_boundary {v : Nodes} {e : Edges} {k t : ℕ} (hk : 0<k) (ht : 2≤t)
    (hcirc : ∀ q : List ℕ, q.Nodup → 3 ≤ q.length → cedges q ⊆ e → q.length ≤ t)
    (hv : k ≤ v.card) : GoodRegion v e k t := by
  obtain ⟨s, hsv, hsmin, hcl, hs⟩ := choose_region e v k hv
  by_cases hsmall : s.card ≤ 2*k
  · exact ⟨s, ∅, hsv, Finset.empty_subset _, hsmin, hsmall, by simp, fun _ _ hx hy hxy hys => (hys (hcl hx hy hxy)).elim⟩
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
  exact descend hk ht hcirc s a [] hsv (by omega) (hs.resolve_left hsmall) ha (by simp) (by simp)
    (by simp) (by simp) (fun _ _ hx hy hxy hys => (hys (hcl hx hy hxy)).elim)

private theorem mem_induced {x y : ℕ} {w : Nodes} {e : Edges} :
    s(x,y) ∈ cut e w w ↔ s(x,y) ∈ e ∧ x ∈ w ∧ y ∈ w := by
  classical
  constructor
  · intro h
    obtain ⟨h, z, hz, b, hb, he⟩ := Finset.mem_filter.mp h
    rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨h,hz,hb⟩
    · exact ⟨h,hb,hz⟩
  · exact fun ⟨h,hx,hy⟩ => Finset.mem_filter.mpr ⟨h,x,hx,y,hy,rfl⟩

end DFS

/-- Split a graph of circumference at most `t` with only `t / k` relative vertex overhead. -/
theorem bounded_circumference_splitter : SparseSplitterHypothesis := by
  intro v e k t hg hc hk ht
  induction hv : v.card using Nat.strong_induction_on generalizing v e with
  | h n ih =>
    by_cases hsmall : v.card ≤ 2*k+t
    · refine ⟨[(v,e)], ?_, ?_, ?_⟩
      · simp [Tiles]
      · simpa using And.intro (Finset.Subset.refl v) (And.intro hg hsmall)
      · rw [← hv]; simpa using Nat.mul_le_mul_right v.card (Nat.le_add_right k t)
    obtain ⟨s,b,hsv,hbv,hsmin,hsmax,hbmax,hbd⟩ := DFS.small_boundary (v := v) hk ht hc (by omega)
    let r := v \ s
    let w := s ∪ b
    let g := cut e r r
    let f := e \ g
    have hsg : g ⊆ e := Finset.filter_subset _ _
    have hgr : IsGraph r g := by
      intro x y hxy
      obtain ⟨h, hx, hy⟩ := DFS.mem_induced.mp hxy
      exact ⟨hx, hy, (hg h).2.2⟩
    have hfs : IsGraph w f := by
      intro x y hxy
      obtain ⟨h,hn⟩ := Finset.mem_sdiff.mp hxy
      obtain ⟨hxv,hyv,hne⟩ := hg h
      suffices hw : x ∈ w ∧ y ∈ w from ⟨hw.1,hw.2,hne⟩
      by_cases hx : x ∈ s <;> by_cases hy : y ∈ s
      · exact ⟨Finset.mem_union_left _ hx,Finset.mem_union_left _ hy⟩
      · exact ⟨Finset.mem_union_left _ hx, Finset.mem_union_right _ (hbd hx hyv h hy)⟩
      · exact ⟨Finset.mem_union_right _ (hbd hy hxv (DFS.step_symm h) hx), Finset.mem_union_left _ hy⟩
      · exact (hn <| DFS.mem_induced.mpr ⟨h,Finset.mem_sdiff.mpr ⟨hxv,hx⟩,Finset.mem_sdiff.mpr ⟨hyv,hy⟩⟩).elim
    have hrsize : r.card+s.card = v.card := Finset.card_sdiff_add_card_eq_card hsv
    obtain ⟨l, htiles, hm, hsum⟩ := ih r.card (by omega) r g hgr
      (fun q hn hl he => hc q hn hl (he.trans hsg)) rfl
    have hwsize : w.card ≤ s.card + t := (Finset.card_union_le _ _).trans (Nat.add_le_add_left hbmax _)
    refine ⟨(w,f)::l, ?_, ?_, ?_⟩
    · change Tiles (f :: l.map Prod.snd) e
      constructor
      · refine List.pairwise_cons.mpr ⟨?_, htiles.1⟩
        intro a ha
        refine Finset.disjoint_left.mpr ?_
        intro z hz hza
        have hz' : z ∈ Union (l.map Prod.snd) := mem_union_iff.mpr ⟨a,ha,hza⟩
        exact (Finset.mem_sdiff.mp hz).2 (htiles.2 ▸ hz')
      · rw [union_cons, htiles.2]
        exact Finset.sdiff_union_of_subset hsg
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact ⟨Finset.union_subset hsv hbv, hfs, by dsimp; omega⟩
      · obtain ⟨hs, hg', hsize⟩ := hm z hz'
        exact ⟨hs.trans Finset.sdiff_subset, hg', hsize⟩
    · simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      calc
        _ ≤ k*(s.card + t) + (k+t)*r.card := Nat.add_le_add (Nat.mul_le_mul_left _ hwsize) hsum
        _ ≤ (k+t)*(r.card + s.card) := by
          have hkt := Nat.mul_le_mul_left t hsmin
          nlinarith
        _ = _ := by rw [hrsize, hv]

/-- Consequently a hereditarily subquadratic graph admits linearly many parts. -/
theorem sparse_hasParts {β A : ℝ} (hβ : 0 < β) (hβ' : β < 1) (hA : 1 ≤ A) :
    ∃ C : ℕ, ∀ v e, IsGraph v e → HereditarySparse β A v e → HasParts e (C*v.card) :=
  hasParts_of_hereditarySparse bounded_circumference_splitter hβ hβ' hA

end E184
