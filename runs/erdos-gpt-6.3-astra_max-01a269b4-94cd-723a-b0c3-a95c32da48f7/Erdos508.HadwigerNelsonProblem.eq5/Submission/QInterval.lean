import Submission.QIntOrder

/-!
# Impossibility of a four-interface angular system

With two positive gaps both bands must jump at both ends, giving too many
bad angles. With one gap the bands clash at antipodal copies of the point
where they touch. With no gaps the locking rule and the jump obstruction
still force a clash across antipodal points.
-/

open Set Filter Topology
noncomputable section
namespace HN.Four
namespace QInt

variable {D : System} {b : Bool} {a z c d : ℝ}

private lemma antipodes (h : ∀ᶠ u in 𝓝[>] a, Off D b u)
    (k : ∀ᶠ u in 𝓝[<] (a+3), Off D (!b) u) : False :=
  D.conflict b a (h.frequently.filter_mono nhdsWithin_le_nhds)
    (k.frequently.filter_mono nhdsWithin_le_nhds)

/-- The bands touch at `z`. The `E` interval following the second band is
also the interval preceding the next copy of the first band. -/
private lemma one_gap (f : Layout D b a z z d) (hg : d < a+3) : False := by
  have h := force_start f.second f.len₂ f.gap₂.fill hg
  have k := force_end f.first.next (by linarith [f.len₁]) f.gap₂.fill hg
  exact antipodes h (by simpa only [Bool.not_not] using k)

/-- With positive gaps on both sides, each end of the second band is a jump.
This forces length exactly one, hence both jumps are bad. -/
private lemma bad_ends (f : Layout D b a z c d) (hm : z < c) (hl : d < a+3) :
    D.Bad c ∧ D.Bad d := by
  have jc : Jump D.E (D.X (!b)) c :=
    .inl ⟨f.gap₁.fill.before hm, force_start f.second f.len₂ f.gap₂.fill hl⟩
  have jd : Jump D.E (D.X (!b)) d :=
    .inr ⟨f.gap₂.fill.after hl, force_end f.second f.len₂ f.gap₁.fill hm⟩
  have hd : d = c+1 := by
    rcases f.len₂.eq_or_lt with h | h
    · exact h.symm
    · exact ((D.swap (!b) c (c+1) (.inl rfl) jc).1 (f.second _ (by linarith) h)).elim
  exact ⟨(D.swap (!b) d c (.inr hd) jd).2 jc, (D.swap (!b) c d (.inl hd) jc).2 jd⟩

private lemma five_bad (haz : a < z) (hzc : z < c) (hcd : c < d) (hda : d < a+3)
    (ha : D.Bad a) (hz : D.Bad z) (hc : D.Bad c) (hd : D.Bad d) (ha' : D.Bad (a+3)) : False := by
  obtain ⟨S, hs, hcard, cover⟩ := D.few a
  have hsub : {a,z,c,d,a+3} ⊆ S := by
    intro u hu
    simp only [mem_insert_iff, mem_singleton_iff] at hu
    apply cover u
    · rcases hu with h | h | h | h | h <;> constructor <;> linarith
    · rcases hu with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hm := (ncard_le_ncard hsub hs).trans hcard
  rw [ncard_insert_of_notMem, ncard_insert_of_notMem, ncard_insert_of_notMem,
    ncard_pair hda.ne] at hm
  · norm_num at hm
  all_goals
    simp
    grind

private lemma two_gaps (f : Layout D b a z c d) (hm : z < c) (hl : d < a+3) : False := by
  obtain ⟨hc, hd⟩ := bad_ends f hm hl
  obtain ⟨ha', hz'⟩ := bad_ends f.rotate hl (by linarith)
  have hc' := (bad_ends f.rotate.rotate (by linarith) (by linarith)).1
  exact five_bad (by linarith [f.len₂]) hl (by linarith [f.len₁]) (by linarith)
    hc hd ha' hz' hc'

/-- The first band has opposite labels at its two ends. At the `E` end,
apply the endpoint rule to the adjacent lift of the second band. Its far
end is antipodal to the `Off` end of the first band. This argument includes
the case where the second band is exactly one unit long. -/
private lemma long_first (f : Layout D b a z z (a+3)) (hp : a+1 < z) : False := by
  rcases locked f.first hp with ⟨he, ho⟩ | ⟨ho, he⟩
  · have y : Run (D.X (!b)) (z-3) a := by
      simpa only [add_sub_cancel_right] using f.second.prev
    have h := force_start y (by linarith [f.len₂]) he (by linarith)
    exact antipodes h (by simpa only [sub_add_cancel, Bool.not_not] using ho.before hp)
  · exact antipodes (ho.after (by linarith)) (force_end f.second f.len₂ he hp)

private lemma gapless (f : Layout D b a z z (a+3)) : False := by
  rcases f.len₁.eq_or_lt with hp | hp
  · exact long_first f.rotate (by linarith)
  · exact long_first f hp

end QInt

open QInt in
/-- The interval, edge, lock, conflict, swap and rarity conditions of the
four-interface case cannot all hold. -/
theorem system_impossible (D : System) : False := by
  obtain ⟨a, z, c, d, f⟩ := exists_layout D
  rcases f.mid.eq_or_lt with rfl | hm
  · rcases f.last.eq_or_lt with rfl | hl
    · exact gapless f
    · exact one_gap f hl
  · rcases f.last.eq_or_lt with rfl | hl
    · exact one_gap f.rotate (by linarith)
    · exact two_gaps f hm hl

end HN.Four
