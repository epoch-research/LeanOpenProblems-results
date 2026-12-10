import FormalConjecturesUtil

/-! # Compact regular graphs between a guard level and finite sites

A locus with locally unique graph charts on a compact, guarded region can be covered,
on any specified finite data set, by disjoint graph pieces starting at that guard level.
The number of needed strips is bounded by the number of level-set witnesses. -/

namespace Erdos1083.ArcTopology

open Set Filter Metric
open scoped Topology

abbrev Plane := ℝ × ℝ

/-- Rectangular local chart of a locus, with an actual continuous graph over the entire
open horizontal interval.  The graph need not stay in the rectangle on the whole interval. -/
structure Chart (Q : Set Plane) where
  I : Set ℝ
  J : Set ℝ
  openI : IsOpen I
  openJ : IsOpen J
  f : ℝ → ℝ
  cont : ContinuousOn f I
  trace : ∀ x ∈ I, (x, f x) ∈ Q
  unique : ∀ p ∈ Q, p.1 ∈ I → p.2 ∈ J → f p.1 = p.2

def ChartedOn (Q K : Set Plane) := ∀ p ∈ K, ∃ c : Chart Q, p.1 ∈ c.I ∧ p.2 ∈ c.J

/-- Any two sections into a charted locus that meet at one point coincide throughout
their common connected base. Only one of the sections must stay in the charted part. -/
theorem unique_section {Q K : Set Plane} (atlas : ChartedOn Q K) {S : Set ℝ}
    {f g : ℝ → ℝ} (hS : IsPreconnected S) (hf : ContinuousOn f S) (hg : ContinuousOn g S)
    (hfK : ∀ x ∈ S, (x,f x) ∈ K) (hfQ : ∀ x ∈ S, (x,f x) ∈ Q)
    (hgQ : ∀ x ∈ S, (x,g x) ∈ Q) {a : ℝ} (ha : a ∈ S) (hag : f a = g a) :
    EqOn f g S := by
  let := isPreconnected_iff_preconnectedSpace.mp hS
  let A : Set S := {x | f x = g x}
  have fc : Continuous (fun x : S ↦ f x) := continuousOn_iff_continuous_domRestrict.mp hf
  have gc : Continuous (fun x : S ↦ g x) := continuousOn_iff_continuous_domRestrict.mp hg
  have ho : IsOpen A := isOpen_iff_mem_nhds.2 (by
    intro x hx
    have eqx : f x = g x := hx
    obtain ⟨c,hI,hJ⟩ := atlas _ (hfK x x.2)
    have hJ' : g x ∈ c.J := eqx ▸ hJ
    filter_upwards [(continuous_subtype_val.continuousAt.eventually_mem (c.openI.mem_nhds hI)),
      (fc.continuousAt.eventually_mem (c.openJ.mem_nhds hJ)),
      (gc.continuousAt.eventually_mem (c.openJ.mem_nhds hJ'))] with y hi hj hk
    exact (c.unique _ (hfQ _ y.2) hi hj).symm.trans (c.unique _ (hgQ _ y.2) hi hk))
  have hc : IsClosed A := isClosed_eq fc gc
  have hall := (show IsClopen A from ⟨hc,ho⟩).eq_univ ⟨⟨a,ha⟩, hag⟩
  intro x hx
  exact (show (⟨x,hx⟩ : S) ∈ A by rw [hall]; trivial)

private theorem uniform_chart {Q K : Set Plane} (atlas : ChartedOn Q K) (hK : IsCompact K)
    (hKQ : K ⊆ Q) : ∃ h > (0:ℝ), ∀ p ∈ K, ∃ f : ℝ → ℝ,
      f p.1 = p.2 ∧ ContinuousOn f (Icc (p.1-h) p.1) ∧
      ∀ t ∈ Icc (p.1-h) p.1, (t,f t) ∈ Q := by
  obtain ⟨r,hr,hh⟩ := lebesgue_number_lemma_of_metric (c := fun c : Chart Q ↦ c.I ×ˢ c.J)
    hK (fun c ↦ c.openI.prod c.openJ) (fun p hp ↦ by
      obtain ⟨c,hi,hj⟩ := atlas p hp; exact mem_iUnion.mpr ⟨c,hi,hj⟩)
  refine ⟨r/2,by positivity,?_⟩
  intro p hp
  obtain ⟨c,hc⟩ := hh p hp
  have hI : Icc (p.1-r/2) p.1 ⊆ c.I := by
    intro t ht
    have d : dist (t,p.2) p < r := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨Real.dist_eq t p.1 ▸ abs_lt.mpr (by constructor <;> linarith [ht.1,ht.2]),by simpa⟩
    exact (hc d).1
  have hp' := hc (Metric.mem_ball_self hr)
  exact ⟨c.f,c.unique _ (hKQ hp) hp'.1 hp'.2, c.cont.mono hI,fun t ht ↦ c.trace t (hI ht)⟩

/-- An increasing-in-abscissa strip entering the strict guard region at `left`
and proceeding until the indicated site `p`. -/
structure Strip (Q : Set Plane) (guard : Plane → ℝ) (δ : ℝ) (p : Plane) where
  left : ℝ
  f : ℝ → ℝ
  lt_right : left < p.1
  dest : f p.1 = p.2
  cont : ContinuousOn f (Icc left p.1)
  trace : ∀ t ∈ Icc left p.1, (t,f t) ∈ Q
  level : guard (left,f left) = δ
  good : ∀ t ∈ Ioc left p.1, δ < guard (t,f t)

namespace Strip

variable {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ} {p : Plane}

def witness (s : Strip Q guard δ p) : Plane := (s.left, s.f s.left)

theorem witness_mem (s : Strip Q guard δ p) : s.witness ∈ Q :=
  s.trace _ (left_mem_Icc.mpr s.lt_right.le)

theorem in_guard (s : Strip Q guard δ p) {t : ℝ} (ht : t ∈ Icc s.left p.1) :
    δ ≤ guard (t,s.f t) := by
  rcases ht.1.eq_or_lt with e | e
  · rw [← e, s.level]
  · exact (s.good t ⟨e,ht.2⟩).le

private noncomputable def append {q : Plane} (s : Strip Q guard δ q) (f : ℝ → ℝ)
    (hq : q.1 < p.1) (h1 : f q.1 = q.2) (h2 : f p.1 = p.2)
    (hc : ContinuousOn f (Icc q.1 p.1))
    (ht : ∀ t ∈ Icc q.1 p.1, (t,f t) ∈ Q)
    (hg : ∀ t ∈ Icc q.1 p.1, δ < guard (t,f t)) : Strip Q guard δ p := by
  let F t := if t ≤ q.1 then s.f t else f t
  refine ⟨s.left,F,s.lt_right.trans hq,by simp [F,not_le.mpr hq,h2],?_,?_,?_,?_⟩
  · apply ContinuousOn.if (p := fun t ↦ t ≤ q.1)
    · intro t h; have : t ∈ frontier (Iic q.1) := h.2
      have : t = q.1 := by simpa using this
      subst t; exact s.dest.trans h1.symm
    · apply s.cont.mono; intro t h
      have l : t ∈ closure (Iic q.1) := h.2
      rw [isClosed_Iic.closure_eq] at l; exact ⟨h.1.1,l⟩
    · apply hc.mono; intro t h
      have l : t ∈ closure (Ioi q.1) := by
        convert h.2 using 2
        ext z; exact (not_le (a := z) (b := q.1)).symm
      rw [closure_Ioi] at l; exact ⟨l,h.1.2⟩
  · intro t h; dsimp [F]; split_ifs with he
    · exact s.trace t ⟨h.1,he⟩
    · exact ht t ⟨le_of_not_ge he,h.2⟩
  · simpa [F,s.lt_right.le] using s.level
  · intro t h; dsimp [F]; split_ifs with he
    · exact s.good t ⟨h.1,he⟩
    · exact hg t ⟨le_of_not_ge he,h.2⟩

end Strip

private lemma no_level_gt {G : ℝ → ℝ} {δ a b : ℝ} (h : ContinuousOn G (Icc a b))
    (hb : δ < G b) {t : ℝ} (ht : t ∈ Icc a b) (hn : ∀ u ∈ Icc t b, G u ≠ δ) : δ < G t := by
  by_contra! hv
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc ht.2 (h.mono (Icc_subset_Icc ht.1 le_rfl))
    (show δ ∈ Icc (G t) (G b) from ⟨hv,hb.le⟩)
  exact hn u hu he

/-- Continue the chart from a strict-guard site backwards until the last guard-level event.
Compactness only enters through one finite chart-cover Lebesgue number and a left bound. -/
theorem exists_strip {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ}
    (atlas : ChartedOn Q {p | p ∈ Q ∧ δ ≤ guard p})
    (hc : IsCompact {p | p ∈ Q ∧ δ ≤ guard p}) (hg : ContinuousOn guard Q)
    (p : Plane) (hp : p ∈ Q) (hgp : δ < guard p) : Nonempty (Strip Q guard δ p) := by
  let K := {p | p ∈ Q ∧ δ ≤ guard p}
  obtain ⟨h,hh,charts⟩ := uniform_chart atlas hc (fun _ h ↦ h.1)
  obtain ⟨lo,hlo⟩ := (hc.image continuous_fst).bddBelow
  have lo_mem (p' : Plane) (h' : p' ∈ K) : lo ≤ p'.1 := hlo ⟨p',h',rfl⟩
  have aux (N : ℕ) : ∀ q : Plane, q ∈ Q → δ < guard q → q.1 < lo + (N:ℝ)*h →
      Nonempty (Strip Q guard δ q) := by
    induction N with
    | zero =>
      intro q hq hgood hlt; have := lo_mem q ⟨hq,hgood.le⟩
      simp only [Nat.cast_zero, zero_mul, add_zero] at hlt; order
    | succ n ih =>
      intro q hq hgood hlt
      obtain ⟨f,hd,hf,hT⟩ := charts _ ⟨hq,hgood.le⟩
      let a := q.1-h
      let G t := guard (t,f t)
      have ha : a < q.1 := by unfold a; linarith
      have hg' : ContinuousOn G (Icc a q.1) := hg.comp (continuousOn_id.prodMk hf) hT
      have hGq : δ < G q.1 := by simpa [G,hd] using hgood
      let T := Icc a q.1 ∩ G ⁻¹' {δ}
      by_cases hne : T.Nonempty
      · have hmem : sSup T ∈ T := by
          apply IsClosed.csSup_mem (hg'.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) hne
          exact ⟨q.1,fun t ht ↦ ht.1.2⟩
        obtain ⟨⟨hu,hv⟩,(he : G (sSup T) = δ)⟩ := hmem
        have hv' : sSup T < q.1 := hv.lt_of_ne (by rintro eq; rw [eq] at he; linarith)
        refine ⟨⟨sSup T,f,hv',hd,hf.mono (Icc_subset_Icc hu le_rfl),
          fun t ht ↦ hT t ⟨hu.trans ht.1,ht.2⟩,he,?_⟩⟩
        intro t ht
        refine no_level_gt hg' hGq ⟨hu.trans ht.1.le,ht.2⟩ ?_
        intro v hve hbad
        have hw : v ∈ T := ⟨⟨hu.trans (ht.1.le.trans hve.1),hve.2⟩,hbad⟩
        exact (ht.1.trans_le hve.1).not_ge (le_csSup ⟨q.1,fun x hx ↦ hx.1.2⟩ hw)
      · have allgood : ∀ t ∈ Icc a q.1, δ < G t := by
          intro t ht
          apply no_level_gt hg' hGq ht
          intro v hve he; exact hne ⟨v,⟨⟨ht.1.trans hve.1,hve.2⟩,he⟩⟩
        have hat : a ∈ Icc a q.1 := left_mem_Icc.mpr ha.le
        obtain ⟨s⟩ := ih (a,f a) (hT a hat) (allgood a hat) (by
          dsimp [a]; rw [Nat.cast_succ] at hlt; linarith)
        exact ⟨s.append f ha rfl hd hf hT allgood⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((p.1-lo)/h)
  exact aux N p hp hgp (by linarith [(div_lt_iff₀ hh).mp hN])

namespace Strip

variable {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ} {p q : Plane}

private theorem overlap {s : Strip Q guard δ p} {r : Strip Q guard δ q}
    (atlas : ChartedOn Q {v | v ∈ Q ∧ δ ≤ guard v}) {S : Set ℝ}
    (hS : IsPreconnected S) (hs : S ⊆ Icc s.left p.1) (hr : S ⊆ Icc r.left q.1)
    {t : ℝ} (ht : t ∈ S) (he : s.f t = r.f t) : EqOn s.f r.f S :=
  unique_section atlas hS (s.cont.mono hs) (r.cont.mono hr)
    (fun x hx ↦ ⟨s.trace x (hs hx), s.in_guard (hs hx)⟩)
    (fun x hx ↦ s.trace x (hs hx)) (fun x hx ↦ r.trace x (hr hx)) ht he

/-- Strips with different witnesses are disjoint, even including endpoints. -/
theorem witness_eq_of_meet {s : Strip Q guard δ p} {r : Strip Q guard δ q}
    (atlas : ChartedOn Q {v | v ∈ Q ∧ δ ≤ guard v}) {t : ℝ}
    (hts : t ∈ Icc s.left p.1) (htr : t ∈ Icc r.left q.1) (he : s.f t = r.f t) :
    s.witness = r.witness := by
  let a := max s.left r.left
  have hat : a ≤ t := max_le hts.1 htr.1
  have hs := Icc_subset_Icc (le_max_left s.left r.left) hts.2
  have hr := Icc_subset_Icc (le_max_right s.left r.left) htr.2
  have e := overlap atlas isPreconnected_Icc hs hr (right_mem_Icc.mpr hat) he
    (left_mem_Icc.mpr hat)
  rcases lt_trichotomy s.left r.left with hl|hl|hl
  · rw [max_eq_right hl.le] at e
    have h := s.good _ ⟨hl, htr.1.trans hts.2⟩; rw [e, r.level] at h; exact h.false.elim
  · rw [hl, max_self] at e
    exact Prod.ext hl (by change s.f s.left = r.f r.left; rwa [hl])
  · rw [max_eq_left hl.le] at e
    have h := r.good _ ⟨hl, hts.1.trans htr.2⟩; rw [← e, s.level] at h; exact h.false.elim

/-- Strips starting at the very same witness agree on the common interval. -/
theorem agree {s : Strip Q guard δ p} {r : Strip Q guard δ q}
    (atlas : ChartedOn Q {v | v ∈ Q ∧ δ ≤ guard v}) (he : s.witness = r.witness)
    {t : ℝ} (hts : t ∈ Icc s.left p.1) (htr : t ≤ q.1) : s.f t = r.f t := by
  have e1 : s.left = r.left := congrArg Prod.fst he
  have e2 : s.f s.left = r.f r.left := congrArg Prod.snd he
  rw [← e1] at e2
  exact overlap atlas isPreconnected_Icc (Icc_subset_Icc le_rfl hts.2) (Icc_subset_Icc e1.ge htr)
    (left_mem_Icc.mpr hts.1) e2 (right_mem_Icc.mpr hts.1)

end Strip

/-- Finite curve columns with positive guard excess can be grouped in full continuous
strips, with distinct actual witnesses at the guard level indexing the strips. -/
theorem finite_cover {Q : Set Plane} {guard : Plane → ℝ} {δ : ℝ}
    (atlas : ChartedOn Q {p | p ∈ Q ∧ δ ≤ guard p})
    (hc : IsCompact {p | p ∈ Q ∧ δ ≤ guard p}) (hg : ContinuousOn guard Q)
    (S : Finset Plane) (hS : ∀ p ∈ S, p ∈ Q ∧ δ < guard p) :
    ∃ W : Finset Plane, (∀ w ∈ W, w ∈ Q ∧ guard w = δ) ∧
      ∃ (p : W → Plane) (s : ∀ w : W, Strip Q guard δ (p w)),
        (∀ w, (s w).witness = w.val) ∧
        ∀ v ∈ S, ∃ w : W, v.1 ∈ Ioc (s w).left (p w).1 ∧ (s w).f v.1 = v.2 := by
  classical
  let s (z : S) := (exists_strip atlas hc hg z.val (hS z.val z.2).1 (hS z.val z.2).2).some
  let W := Finset.univ.image (fun z : S ↦ (s z).witness)
  have iw (w : W) : ∃ z : S, (s z).witness = w.val ∧
      ∀ y : S, (s y).witness = w.val → y.val.1 ≤ z.val.1 := by
    let T := Finset.univ.filter fun z : S ↦ (s z).witness = w.val
    obtain ⟨k,-,hk⟩ := Finset.mem_image.mp w.2
    have hne : T.Nonempty := ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩⟩
    obtain ⟨z,hz,hm⟩ := T.exists_max_image (fun z ↦ z.val.1) hne
    exact ⟨z,(Finset.mem_filter.mp hz).2,fun y hy ↦ hm y (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩)⟩
  choose z hz hm using iw
  refine ⟨W,?_,fun w ↦ (z w).val,fun w ↦ s (z w),hz,?_⟩
  · intro w hw
    obtain ⟨y,-,rfl⟩ := Finset.mem_image.mp hw
    exact ⟨(s y).witness_mem,(s y).level⟩
  · intro v hv
    let y : S := ⟨v,hv⟩
    let w : W := ⟨(s y).witness, Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩⟩
    have he : (s (z w)).witness = (s y).witness := hz w
    have e1 : (s (z w)).left = (s y).left := congrArg Prod.fst he
    have hright := hm w y rfl
    refine ⟨w,⟨e1 ▸ (s y).lt_right,hright⟩,?_⟩
    exact ((s y).agree atlas he.symm (right_mem_Icc.mpr (s y).lt_right.le) hright).symm.trans (s y).dest

end Erdos1083.ArcTopology
