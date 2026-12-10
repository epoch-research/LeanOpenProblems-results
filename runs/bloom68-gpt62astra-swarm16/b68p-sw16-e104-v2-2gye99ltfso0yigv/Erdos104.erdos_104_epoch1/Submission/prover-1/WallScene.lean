import Submission.WallCircles
noncomputable section
namespace WallScene
open WallStrands WallCuts WallCircles QuadStrands Finset
attribute [local instance low] Classical.propDecidable
private theorem preimages {c : Chart} (hi : Set.InjOn c.γ c.I) (S : Finset Pt) :
    ∃ T : Finset ℝ, T.card ≤ S.card ∧ ∀ t ∈ c.I, c.γ t ∈ S → t ∈ T := by
  let f (p : Pt) : ℝ := if h : ∃ t ∈ c.I, c.γ t = p then h.choose else 0
  refine ⟨S.image f, card_image_le, fun t ht hh => mem_image.mpr ⟨_, hh, ?_⟩⟩
  have h : ∃ s ∈ c.I, c.γ s = c.γ t := ⟨t,ht,rfl⟩
  exact (dif_pos h).trans (hi h.choose_spec.1 ht h.choose_spec.2)
structure Exceptions (c : Chart) (D : ℕ) where
  bad : Finset Pt
  card_bad : bad.card ≤ 1
  contains : ∀ r ∈ bad, ∀ t ∈ c.I, On r (c.γ t)
  cuts : ∀ r ∉ bad, ∃ T : Finset ℝ, T.card ≤ cutBound D 2 ∧ ∀ t ∈ c.I, On r (c.γ t) → t ∈ T
theorem exists_exceptions {c : Chart} {D : ℕ} (hi : Set.InjOn c.γ c.I) (hc : Controlled c D) :
    Nonempty (Exceptions c D) := by
  by_cases h : ∃ r, ∀ t ∈ c.I, On r (c.γ t)
  · obtain ⟨q,hq⟩ := h
    refine ⟨⟨{q}, by simp, fun r hr => mem_singleton.mp hr ▸ hq, ?_⟩⟩
    intro r hr
    have hne : r ≠ q := by simpa only [mem_singleton] using hr
    obtain ⟨S, hS, hs⟩ := centers_cover hne
    obtain ⟨T, hT, ht⟩ := preimages hi S
    exact ⟨T, hT.trans (hS.trans (Nat.le_add_left ..)), fun t hti hrt => ht t hti
      (hs _ hrt (hq t hti))⟩
  · refine ⟨⟨∅, by simp, by simp, fun r _ => ?_⟩⟩
    rcases hc (P.circle r) 2 (P.deg_circle _) with hn | ⟨T, hT, ht⟩
    · exact (h ⟨r, fun t ht => on_comm.mp ((P.read_circle_iff ..).mp (hn t ht))⟩).elim
    · exact ⟨T, hT, fun t hti hrt => ht t hti ((P.read_circle_iff ..).mpr (on_comm.mp hrt))⟩
structure Labels {c : Chart} {D : ℕ} (E : Exceptions c D) (z : Pt) where
  branches : Finset (Branch c)
  card_le : branches.card ≤ 8*cutBound D 4 + 2
  active_le : ∀ t, (branches.filter fun b => t ∈ b.J).card ≤ 2
  no_repeat : ∀ b ∈ branches, ∀ d ∈ branches, ∀ t h, b.Covers t h → d.Covers t h → b = d
  unit : ∀ b ∈ branches, ∀ t ∈ b.J, On z (center (c.γ t) (b.h t))
  at_bad : ∀ b ∈ branches, ∀ t ∈ b.J, ∀ r ∈ E.bad, center (c.γ t) (b.h t) = r → dir (b.h t) = z-r
  covers : ∀ t ∈ c.I, c.γ t ≠ z → ∀ q ∉ E.bad, On (c.γ t) q → On z q → NotPole (c.γ t) q →
    ∃ b ∈ branches, b.Covers t (height (c.γ t) q)
private theorem ordinaryLabels {c : Chart} {D : ℕ} (E : Exceptions c D) {z : Pt}
    (hc : Controlled c D) (he : ¬∃ r ∈ E.bad, On z r) : Nonempty (Labels E z) := by
  obtain ⟨F,hF⟩ := exists_raw c D hc z
  have hu b (hb : b ∈ F.branches) t (ht : t ∈ b.J) : On z (center (c.γ t) (b.h t)) :=
    ((root_iff c z t _).mp (((F.covers_iff t _).mp ⟨b,hb,ht,rfl⟩).2)).2
  refine ⟨⟨F.branches, hF, F.active_card_le, F.eq_of_covers, hu, ?_, ?_⟩⟩
  · intro b hb t ht r hr heq
    exact (he ⟨r,hr,heq ▸ (hu b hb t ht)⟩).elim
  · intro t ht haz q _ ha hz hn
    exact (F.covers_iff ..).mpr ⟨ht, (root_iff ..).mpr ⟨haz, by rwa [center_height ha hn]⟩⟩
private theorem opposite_dir {z r : Pt} (hz : On z r) (hn : NotPole r z) :
    dir (height r z) = z-r := by
  have hq : r + dir (height r z) = z := center_height (on_comm.mp hz) hn
  calc dir (height r z) = (r + dir (height r z)) - r := by abel
       _ = z-r := congrArg (· - r) hq
private theorem opposite_on {a r z : Pt} (ha : On r a) : On z (a+z-r) := by
  unfold On sqGap at *
  simp only [Prod.fst_sub, Prod.fst_add, Prod.snd_sub, Prod.snd_add]; linear_combination ha
private theorem labelsSpecial {c : Chart} {D : ℕ} (E : Exceptions c D) {z r : Pt}
    (hr : r ∈ E.bad) (hz : On z r) : Nonempty (Labels E z) := by
  have alt (t : ℝ) (ht : t ∈ c.I) (haz : c.γ t ≠ z) (q : Pt) (hqb : q ∉ E.bad)
      (ha : On (c.γ t) q) (hs : On z q) : q = c.γ t+z-r :=
    (center_alternative haz ha hs (on_comm.mp (E.contains _ hr t ht)) hz).resolve_left
      (fun e => hqb (e ▸ hr))
  by_cases hn : c.I.Nonempty ∧ NotPole r z
  · let b : Branch c := ⟨c.I, fun _ => height r z, Set.Subset.rfl, hn.1, c.ordConnected, continuousOn_const⟩
    have hb (t : ℝ) : dir (b.h t) = z-r := opposite_dir hz hn.2
    have ce (t : ℝ) : center (c.γ t) (b.h t) = c.γ t+z-r := by rw [center, hb]; abel
    refine ⟨⟨{b}, by simp, fun t => (card_filter_le ..).trans (by simp), ?_, ?_, ?_, ?_⟩⟩
    · intro b' h' d hd t h _ _; exact (mem_singleton.mp h').trans (mem_singleton.mp hd).symm
    · intro b' hb' t ht
      obtain rfl := mem_singleton.mp hb'; rw [ce]; exact opposite_on (E.contains _ hr t ht)
    · intro b' hb' t _ r' hr' _
      rw [mem_singleton.mp hb', (card_le_one_iff.mp E.card_bad hr' hr), hb]
    · intro t ht haz q hqb ha hs hnp
      refine ⟨b,mem_singleton_self _,ht, ?_⟩
      have eqc := (ce t).trans (alt t ht haz q hqb ha hs).symm
      rw [←eqc, height_center]
  · refine ⟨⟨∅, by simp, by simp, by simp, by simp, by simp, ?_⟩⟩
    intro t ht haz q hqb ha hs hp
    obtain rfl := alt t ht haz q hqb ha hs
    apply False.elim (hn ⟨⟨t,ht⟩, ?_⟩)
    change 1+z.1-r.1 ≠ 0
    intro hz
    apply hp
    simp only [Prod.fst_sub,Prod.fst_add]; linarith
theorem exists_labels {c : Chart} {D : ℕ} (E : Exceptions c D) (hc : Controlled c D) (z : Pt) :
    Nonempty (Labels E z) := by
  by_cases h : ∃r ∈ E.bad, On z r
  · obtain ⟨r,hr,hz⟩ := h; exact labelsSpecial E hr hz
  · exact ordinaryLabels E hc h
structure Scene (c : Chart) (D : ℕ) where
  excl : Exceptions c D
  labels : (z : Pt) → Labels excl z
  ties : ∀ z w : Pt, z ≠ w → ∃ T : Finset ℝ, T.card ≤ 2*cutBound D 2 ∧
    ∀ b ∈ (labels z).branches, ∀ d ∈ (labels w).branches,
      ∀ t ∈ b.J, t ∈ d.J → b.h t = d.h t → t ∈ T
theorem exists_scene {c : Chart} {D : ℕ} (hi : Set.InjOn c.γ c.I) (hc : Controlled c D) :
    Nonempty (Scene c D) := by
  let E := (exists_exceptions hi hc).some
  let L z := (exists_labels E hc z).some
  refine ⟨⟨E,L, fun z w hzw => ?_⟩⟩
  obtain ⟨Q,hQ,hmQ⟩ := centers_cover hzw
  let F := Q \ E.bad
  let times (q : Pt) : Finset ℝ := if h : q ∈ F then (E.cuts q (mem_sdiff.mp h).2).choose else ∅
  have hs {q} (hq : q ∈ F) : (times q).card ≤ cutBound D 2 ∧ ∀ t ∈ c.I, On q (c.γ t) → t ∈ times q := by
    simpa only [times,dif_pos hq] using (E.cuts q (mem_sdiff.mp hq).2).choose_spec
  refine ⟨F.biUnion times, (card_biUnion_le_card_mul _ _ _ fun q hq => (hs hq).1).trans
    (Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hQ)), ?_⟩
  intro b hb d hd t ht ht' eqh
  let q := center (c.γ t) (b.h t)
  have eq' : center (c.γ t) (d.h t) = q := by rw [←eqh]
  have hqQ : q ∈ Q := hmQ q ((L z).unit b hb t ht) (eq' ▸ ((L w).unit d hd t ht'))
  have hqb : q ∉ E.bad := by
    intro hh
    have he := ((L z).at_bad b hb t ht q hh rfl).symm.trans
      ((congrArg dir eqh).trans ((L w).at_bad d hd t ht' q hh eq'))
    exact hzw (sub_left_inj.mp he)
  have hqF := mem_sdiff.mpr ⟨hqQ, hqb⟩
  exact mem_biUnion.mpr ⟨q,hqF,(hs hqF).2 t (b.subset ht) (on_comm.mp (center_unit ..))⟩
theorem polynomial_sweep (p : Poly) {D : ℕ} (hp : p ≠ 0) (hd : p.totalDegree ≤ D) :
    ∃ C : Finset Chart, C.card ≤ D*chartBound D ∧
      (∀ c ∈ C, Set.InjOn c.γ c.I ∧ Nonempty (Scene c D)) ∧
      ∀ x y, WallCuts.read p (x,y) = 0 → ∃ c ∈ C, c.Covers x y := by
  obtain ⟨C,hC,hcs,hcov⟩ := exists_controlled_cover p hp hd
  exact ⟨C,hC,fun c hc => ⟨(hcs c hc).1, exists_scene (hcs c hc).1 (hcs c hc).2⟩,hcov⟩
end WallScene
