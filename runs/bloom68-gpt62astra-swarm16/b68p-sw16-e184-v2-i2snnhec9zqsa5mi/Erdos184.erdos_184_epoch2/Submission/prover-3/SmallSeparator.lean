import FormalConjecturesUtil

/-! A separator for an undirected graph with no long cycles. -/
namespace EGSeparator
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} (G : SimpleGraph V)

/-- Reachability by walks staying in a prescribed vertex set. -/
def Within (s : Finset V) (x y : V) : Prop :=
  ∃ p : G.Walk x y, ∀ ⦃z⦄, z ∈ p.support → z ∈ s

variable {G}

theorem Within.refl {s : Finset V} {x : V} (hx : x ∈ s) : Within G s x x := by
  exact ⟨.nil, by simpa using hx⟩

theorem Within.symm {s : Finset V} {x y : V} : Within G s x y → Within G s y x := by
  rintro ⟨p,h⟩
  exact ⟨p.reverse, by intro z hz; exact h (by simpa using hz)⟩

theorem Within.trans {s : Finset V} {x y z : V} : Within G s x y → Within G s y z → Within G s x z := by
  rintro ⟨p,h⟩ ⟨q,h'⟩
  refine ⟨p.append q, ?_⟩
  intro a ha
  rw [Walk.support_append, List.mem_append] at ha
  exact ha.elim (fun h₁ ↦ h h₁) (fun h₂ ↦ h' (List.mem_of_mem_tail h₂))

theorem Within.of_adj {s : Finset V} {x y : V} (hx : x ∈ s) (hy : y ∈ s)
    (h : G.Adj x y) : Within G s x y := by
  exact ⟨h.toWalk, by simpa using And.intro hx hy⟩

variable (G)
/-- The component of `x` after restricting to `s`, as a finset in the ambient type. -/
noncomputable def part (s : Finset V) (x : V) : Finset V := s.filter (Within G s x)

variable {G}
@[simp] theorem mem_part {s : Finset V} {x y : V} : y ∈ part G s x ↔ Within G s x y := by
  rw [part, Finset.mem_filter, and_iff_right_iff_imp]
  rintro ⟨p,hp⟩; exact hp p.end_mem_support

theorem part_subset (s : Finset V) (x : V) : part G s x ⊆ s := by classical exact Finset.filter_subset ..

theorem mem_part_self {s : Finset V} {x : V} (hx : x ∈ s) : x ∈ part G s x := mem_part.mpr (.refl hx)

def ClosedIn (s a : Finset V) : Prop := ∀ ⦃x y⦄, x ∈ a → y ∈ s → G.Adj x y → y ∈ a

theorem part_closed (s : Finset V) (x : V) : ClosedIn (G := G) s (part G s x) := by
  intro u v hu hv huv
  exact mem_part.mpr ((mem_part.mp hu).trans (.of_adj (part_subset _ _ hu) hv huv))

/-- Walks starting in a relatively closed subset stay inside. -/
theorem closed_walk {s a : Finset V} (h : ClosedIn (G := G) s a) {x y} (p : G.Walk x y)
    (hx : x ∈ a) (hs : ∀ ⦃u⦄, u ∈ p.support → u ∈ s) : ∀ ⦃u⦄, u ∈ p.support → u ∈ a := by
  induction p with
  | nil => simpa using hx
  | @cons x z y hxy p ih =>
    have hz : z ∈ a := h hx (hs (by simp)) hxy
    intro u hu
    rcases List.mem_cons.mp hu with h|h
    · simpa [h] using hx
    · exact ih hz (fun w hw ↦ hs (List.mem_cons_of_mem _ hw)) h

theorem within_part {s : Finset V} {x y u : V} (hx : x ∈ part G s u) (hy : y ∈ part G s u) :
    Within G (part G s u) x y := by
  obtain ⟨p,hp⟩ := (mem_part.mp hx).symm.trans (mem_part.mp hy)
  exact ⟨p, closed_walk (part_closed _ u) p hx hp⟩

/-- If all components are small, group some together to get a prescribed scale. -/
theorem group_small {s : Finset V} {k : ℕ} (hk : k ≤ s.card)
    (h : ∀ x ∈ s, (part G s x).card < k) :
    ∃ a ⊆ s, k ≤ a.card ∧ a.card ≤ 2*k ∧ ClosedIn (G := G) s a := by
  classical
  have aux (a : Finset V) (has : a ⊆ s) (hac : a.card ≤ 2*k) (ha : ClosedIn (G := G) s a) :
      ∃ b ⊆ s, k ≤ b.card ∧ b.card ≤ 2*k ∧ ClosedIn (G := G) s b := by
    induction l : (s \ a).card using Nat.strong_induction_on generalizing a with
    | h l ih =>
      by_cases hka : k ≤ a.card
      · exact ⟨a,has,hka,hac,ha⟩
      obtain ⟨x,hx,hxa⟩ : ∃ x ∈ s, x ∉ a := by
        by_contra! h'
        exact hka (hk.trans (Finset.card_le_card h'))
      let c := part G s x
      have hxc : x ∈ c := mem_part_self hx
      have hc : c ⊆ s := part_subset _ _
      have hdiff : s \ (a ∪ c) ⊂ s \ a := by
        apply Finset.ssubset_iff_of_subset (Finset.sdiff_subset_sdiff (by rfl) Finset.subset_union_left) |>.mpr
        exact ⟨x, Finset.mem_sdiff.mpr ⟨hx,hxa⟩, by simp [hxc]⟩
      refine ih _ (l ▸ Finset.card_lt_card hdiff) _ (Finset.union_subset has hc) ?_ ?_ rfl
      · have := Finset.card_union_le a c; have : c.card < k := h x hx; omega
      · intro z w hz hw hzw; rcases Finset.mem_union.mp hz with hz|hz
        · exact Finset.mem_union_left _ (ha hz hw hzw)
        · exact Finset.mem_union_right _ (part_closed _ _ hz hw hzw)
  exact aux ∅ (Finset.empty_subset _) (by simp) (by simp [ClosedIn])

variable (G)
/-- The neighborhood of a set outside itself, taken inside `s`. -/
noncomputable def border (s a : Finset V) : Finset V :=
  s.filter (fun b ↦ b ∉ a ∧ ∃ x ∈ a, G.Adj x b)

/-- Circumference at most `t`, allowing forests. -/
def CircLE (t : ℕ) : Prop := ∀ ⦃x : V⦄ (p : G.Walk x x), p.IsCycle → p.length ≤ t
variable {G}

private theorem near_stack {t : ℕ} (ht : CircLE G t) {X : Finset V} {w r b v : V}
    (p : G.Walk w r) (hp : p.IsPath) (hb : b ∈ p.support)
    (hcap : ∀ ⦃z⦄, z ∈ p.support → z ∈ X → z = w)
    (hr : Within G X v w) (hadj : G.Adj v b) : b ∈ p.support.take (t+2) := by
  classical
  apply (List.mem_take_iff_idxOf_lt hb).mpr
  by_contra! hl
  let s := p.takeUntil b hb
  have hs : s.IsPath := hp.takeUntil hb
  have hlong : t + 2 ≤ s.length := by simpa [s, Walk.length_takeUntil] using hl
  have hbw : b ≠ w := by
    rintro rfl
    have hz : s.length = 0 := by simp [s]
    omega
  obtain ⟨q,hq⟩ := hr
  let q' := (q.toPath : G.Walk v w)
  have hxq : ∀ ⦃z⦄, z ∈ q'.support → z ∈ X := fun _ hh ↦ hq (q.support_toPath_subset_support hh)
  have hpathq : q'.IsPath := q.toPath.property
  have hback : (Walk.cons hadj.symm q').IsPath := hpathq.cons (fun h ↦ hbw (hcap hb (hxq h)))
  have hd : List.Disjoint s.support.tail (Walk.cons hadj.symm q').support.tail := by
    intro z hz hz'
    have hpz : z ∈ p.support := p.support_takeUntil_subset_support hb (List.mem_of_mem_tail hz)
    have hzw := hcap hpz (hxq hz')
    subst z
    have hnodup := hs.support_nodup
    rw [← s.cons_tail_support] at hnodup
    exact (List.nodup_cons.mp hnodup).1 hz
  have hcy := hs.isCycle_append hback hd (.inl (by omega))
  have := ht _ hcy
  rw [Walk.length_append] at this
  omega

/-- The induction step for the separator: `p` is the current search stack, with its
head `w` the sole stack vertex of a large connected residual piece `X`. -/
private theorem drill {s : Finset V} {t k : ℕ} (ht : CircLE G t) (hk : 0 < k)
    {X : Finset V} {w r : V} (p : G.Walk w r) (hp : p.IsPath)
    (hxs : X ⊆ s) (hw : w ∈ X) (hbig : k ≤ X.card)
    (hreach : ∀ ⦃v⦄, v ∈ X → Within G X w v)
    (hcap : ∀ ⦃z⦄, z ∈ p.support → z ∈ X → z = w)
    (hbord : ∀ ⦃v z⦄, v ∈ X → z ∈ s → G.Adj v z → z ∈ X ∨ z ∈ p.support) :
    ∃ a ⊆ s, k ≤ a.card ∧ a.card ≤ 2*k ∧ (border G s a).card ≤ t+2 := by
  classical
  induction l : X.card using Nat.strong_induction_on generalizing X w with
  | h l ih =>
    by_cases hlarge : ∃ y ∈ X.erase w, k ≤ (part G (X.erase w) y).card
    · obtain ⟨y,hy,hybig⟩ := hlarge
      let c := part G (X.erase w) y
      have hcx : c ⊆ X.erase w := part_subset _ _
      have hcy : y ∈ c := mem_part_self hy
      obtain ⟨x,hx,hxw⟩ : ∃ x ∈ c, G.Adj w x := by
        by_contra! hn
        have hclosed : ClosedIn (G := G) X c := by
          intro u v hu hv huv
          by_cases hvw : v=w
          · subst v; exact False.elim (hn u hu huv.symm)
          · exact part_closed (X.erase w) y hu (Finset.mem_erase.mpr ⟨hvw,hv⟩) huv
        obtain ⟨q,hq⟩ := (hreach (Finset.mem_erase.mp hy).2).symm
        have hh := closed_walk hclosed q hcy hq q.end_mem_support
        simpa using hcx hh
      have hnstack : x ∉ p.support := fun hx' ↦ (Finset.mem_erase.mp (hcx hx)).1
        (hcap hx' (Finset.mem_erase.mp (hcx hx)).2)
      have hcsmall : c.card < X.card := (Finset.card_le_card hcx).trans_lt (Finset.card_erase_lt_of_mem hw)
      refine ih _ (l ▸ hcsmall) (Walk.cons hxw.symm p) (hp.cons hnstack) ?_ hx hybig ?_ ?_ ?_ rfl
      · exact hcx.trans ((Finset.erase_subset w X).trans hxs)
      · exact fun v hv ↦ within_part hx hv
      · intro z hz hz'
        rcases List.mem_cons.mp hz with h|h
        · exact h
        · have hne := (Finset.mem_erase.mp (hcx hz')).1
          exact False.elim (hne (hcap h (Finset.mem_erase.mp (hcx hz')).2))
      · intro v z hv hz hav
        rcases hbord (Finset.mem_erase.mp (hcx hv)).2 hz hav with hzX|hzp
        · by_cases hzw : z=w
          · exact .inr (List.mem_cons_of_mem _ (hzw ▸ p.start_mem_support))
          · exact .inl (part_closed _ _ hv (Finset.mem_erase.mpr ⟨hzw,hzX⟩) hav)
        · exact .inr (List.mem_cons_of_mem _ hzp)
    · have hsmall : ∀ y ∈ X.erase w, (part G (X.erase w) y).card < k := by simpa using hlarge
      obtain ⟨a,ha,hka,ha2,hab⟩ : ∃ a ⊆ X, k ≤ a.card ∧ a.card ≤ 2*k ∧
          ∀ ⦃v z⦄, v ∈ a → z ∈ X → G.Adj v z → z ∈ a ∨ z=w := by
        by_cases hX2 : X.card ≤ 2*k
        · exact ⟨X,by rfl,hbig,hX2,fun _ _ _ hv _ ↦ .inl hv⟩
        · have hcard := Finset.card_erase_of_mem hw
          obtain ⟨a,ha,h₁,h₂,hc⟩ := group_small (by omega : k ≤ (X.erase w).card) hsmall
          refine ⟨a,ha.trans (Finset.erase_subset _ _),h₁,h₂,?_⟩
          intro v z hv hz hadj
          by_cases hzw : z = w
          · exact .inr hzw
          · exact .inl (hc hv (Finset.mem_erase.mpr ⟨hzw,hz⟩) hadj)
      refine ⟨a,ha.trans hxs,hka,ha2,?_⟩
      calc
        (border G s a).card ≤ (p.support.take (t+2)).toFinset.card := by
          apply Finset.card_le_card
          intro z hz
          obtain ⟨hzs,hza,v,hva,hvz⟩ := Finset.mem_filter.mp hz
          have hzp : z ∈ p.support := by
            rcases hbord (ha hva) hzs hvz with hzX|hzp
            · rcases hab hva hzX hvz with h|h
              · exact (hza h).elim
              · exact h ▸ p.start_mem_support
            · exact hzp
          exact List.mem_toFinset.mpr (near_stack ht p hp hzp hcap (hreach (ha hva)).symm hvz)
        _ ≤ (p.support.take (t+2)).length := List.toFinset_card_le _
        _ ≤ t+2 := by simp

/-- A medium-sized set with a small outside boundary. -/
theorem exists_chunk {s : Finset V} {t k : ℕ} (ht : CircLE G t) (hk : 0<k)
    (hks : k ≤ s.card) : ∃ a ⊆ s, k ≤ a.card ∧ a.card ≤ 2*k ∧ (border G s a).card ≤ t+2 := by
  classical
  by_cases hbig : ∃ x ∈ s, k ≤ (part G s x).card
  · obtain ⟨x,hx,hc⟩ := hbig
    exact drill ht hk (Walk.nil : G.Walk x x) Walk.IsPath.nil (part_subset _ _) (mem_part_self hx)
      hc (fun _ hv ↦ within_part (mem_part_self hx) hv) (by simp)
      (fun _ _ hu hz huz ↦ .inl (part_closed _ _ hu hz huz))
  · obtain ⟨a,ha,h₁,h₂,hc⟩ := group_small hks (G := G) (by simpa using hbig)
    refine ⟨a,ha,h₁,h₂,?_⟩
    have : border G s a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzs,hza,v,hv,hvz⟩ := Finset.mem_filter.mp hz
      exact hza (hc hv hzs hvz)
    simp [this]

/-- Splitting certificate after removing `z` from `s`: a partition into relatively
closed sets of size at most `2*k`. -/
structure Split {V : Type u} (G : SimpleGraph V) (s z : Finset V) (k : ℕ) where
  parts : Finset (Finset V)
  cover : ∀ x, (∃ a ∈ parts, x ∈ a) ↔ x ∈ s ∧ x ∉ z
  pairwise : ∀ ⦃a⦄, a ∈ parts → ∀ ⦃b⦄, b ∈ parts → a ≠ b → Disjoint a b
  small : ∀ ⦃a⦄, a ∈ parts → a.card ≤ 2*k
  closed : ∀ ⦃a⦄, a ∈ parts → ClosedIn (G := G) (s \ z) a

/-- Small-separator theorem for graphs with bounded circumference. -/
theorem exists_split_with_count (s : Finset V) {t k : ℕ} (ht : CircLE G t) (hk : 0<k) :
    ∃ z ⊆ s, z.card*k ≤ s.card*(t+2) ∧ ∃ D : Split G s z k, D.parts.card*k ≤ s.card + k := by
  classical
  induction l : s.card using Nat.strong_induction_on generalizing s with
  | h l ih =>
    by_cases hs : s.card < k
    · refine ⟨∅,by simp, by simp, ⟨{ parts := {s}, cover := ?_, pairwise := ?_, small := ?_, closed := ?_ }, by simp⟩⟩
      · simp
      · simp
      · simp; omega
      · simp [ClosedIn]
        exact fun _ _ _ h _ ↦ h
    · obtain ⟨a,ha,hka,ha2,hb⟩ := exists_chunk ht hk (by omega : k ≤ s.card)
      let b := border G s a
      let r := (s \ a) \ b
      have hbs : b ⊆ s := Finset.filter_subset ..
      have hrs : r ⊆ s := Finset.sdiff_subset.trans Finset.sdiff_subset
      have hr' : r ⊆ s \ a := Finset.sdiff_subset
      have hra : r.card + a.card ≤ s.card := by
        have := Finset.card_le_card hr'
        rw [Finset.card_sdiff_of_subset ha] at this
        have := Finset.card_le_card ha
        omega
      have hrlt : r.card < s.card := by omega
      obtain ⟨z,hzr,hzc,⟨D,hcount⟩⟩ := ih r.card (l ▸ hrlt) r rfl
      have hmeet : ∀ ⦃A⦄, A ∈ D.parts → Disjoint a A := by
        intro A hA
        apply Finset.disjoint_left.mpr
        intro x hx hA'
        exact (Finset.mem_sdiff.mp (hr' ((D.cover x).1 ⟨A,hA,hA'⟩).1)).2 hx
      have hareach : ∀ ⦃u v⦄, u ∈ a → v ∈ s → G.Adj u v → v ∉ a → v ∈ b := by
        intro u v hu hv huv hv'; exact Finset.mem_filter.mpr ⟨hv,hv',u,hu,huv⟩
      refine ⟨b ∪ z,Finset.union_subset hbs (hzr.trans hrs), ?_,
        ⟨{parts := insert a D.parts, cover := ?_, pairwise := ?_, small := ?_, closed := ?_}, ?_⟩⟩
      · calc
          (b ∪ z).card * k ≤ (b.card + z.card)*k := Nat.mul_le_mul_right _ (Finset.card_union_le ..)
          _ ≤ a.card*(t+2) + r.card*(t+2) := by
            rw [Nat.add_mul]; exact Nat.add_le_add (Nat.mul_le_mul hb hka |>.trans (Nat.le_of_eq (Nat.mul_comm _ _))) hzc
          _ ≤ s.card*(t+2) := by rw [← Nat.add_mul, Nat.add_comm]; exact Nat.mul_le_mul_right _ hra
          _ = _ := by rw [l]
      · intro x
        simp only [Finset.mem_insert, or_and_right, exists_or, exists_eq_left, D.cover,
          Finset.mem_union, r, Finset.mem_sdiff]
        constructor
        · rintro (h|⟨⟨⟨hx,hxa⟩,hxb⟩,hxz⟩)
          · exact ⟨ha h,not_or.mpr ⟨fun hxb ↦ (Finset.mem_filter.mp hxb).2.1 h,
              fun hxz ↦ (Finset.mem_sdiff.mp (hr' (hzr hxz))).2 h⟩⟩
          · exact ⟨hx,not_or.mpr ⟨hxb,hxz⟩⟩
        · rintro ⟨hxs,hx⟩
          by_cases hxa : x ∈ a
          · exact .inl hxa
          · exact .inr ⟨⟨⟨hxs,hxa⟩,(not_or.mp hx).1⟩,(not_or.mp hx).2⟩
      · intro A hA B hB hne
        rcases Finset.mem_insert.mp hA with rfl|hA <;> rcases Finset.mem_insert.mp hB with rfl|hB
        · exact False.elim (hne rfl)
        · exact hmeet hB
        · exact (hmeet hA).symm
        · exact D.pairwise hA hB hne
      · intro A hA; rcases Finset.mem_insert.mp hA with rfl|hA
        · exact ha2
        · exact D.small hA
      · intro A hA u v hu hv huv
        obtain ⟨hvs,hvbz⟩ := Finset.mem_sdiff.mp hv
        have hvb : v ∉ b := fun h ↦ hvbz (Finset.mem_union_left _ h)
        have hvz : v ∉ z := fun h ↦ hvbz (Finset.mem_union_right _ h)
        rcases Finset.mem_insert.mp hA with rfl|hA
        · exact of_not_not (fun h ↦ hvb (hareach hu hvs huv h))
        · have hur := ((D.cover u).1 ⟨A,hA,hu⟩).1
          have hua : u ∉ a := (Finset.mem_sdiff.mp (hr' hur)).2
          have hub : u ∉ b := (Finset.mem_sdiff.mp hur).2
          have hva : v ∉ a := fun h ↦ hub (hareach h (hrs hur) huv.symm hua)
          exact D.closed hA hu (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_sdiff.mpr ⟨hvs,hva⟩,hvb⟩,hvz⟩) huv

      · change (insert a D.parts).card*k ≤ _
        have h₁ := Nat.mul_le_mul_right k (Finset.card_insert_le a D.parts)
        rw [Nat.add_mul,Nat.one_mul] at h₁
        omega

theorem exists_split (s : Finset V) {t k : ℕ} (ht : CircLE G t) (hk : 0<k) :
    ∃ z ⊆ s, z.card*k ≤ s.card*(t+2) ∧ Nonempty (Split G s z k) := by
  obtain ⟨z,hz,hc,D,_⟩ := exists_split_with_count s ht hk
  exact ⟨z,hz,hc,⟨D⟩⟩

end EGSeparator
