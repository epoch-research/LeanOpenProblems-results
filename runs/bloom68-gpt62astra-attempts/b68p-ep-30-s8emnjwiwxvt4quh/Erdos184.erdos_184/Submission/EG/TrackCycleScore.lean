import Submission.EG.RouteDefs

/-! # A bounded rank for oppositely ordered common vertices

For a pair of tracks, look southwest in the product of the first track's order
and the reverse of the second track's order. Count the distinct pairs of colors
seen there. Moving strictly ahead in both orders adds a new pair of colors.
This implements the reverse-width rank bound without choosing longest chains.
-/

namespace EG184.TrackCycle
open Finset
open scoped Classical
variable {V : Type*}

noncomputable def pos (t : Track V) (v : V) : ℕ := t.vs.idxOf v

/-- The two ends of an arc have consecutive positions. -/
theorem arc_pos {t : Track V} {v w : V} (h : t.vs.Nodup) (hm : (v,w) ∈ t.arcs) :
    v ∈ t.vs ∧ w ∈ t.vs ∧ pos t w = pos t v + 1 := by
  classical
  obtain ⟨a,L⟩ := t
  induction L generalizing a with
  | nil => simp [Track.arcs, Track.vs] at hm
  | cons b L ih =>
    change (v,w) ∈ (a,b) :: (Track.mk b L).arcs at hm
    obtain ⟨ha,ht⟩ := List.nodup_cons.mp h
    change a ∉ b :: L at ha
    change v ∈ a :: b :: L ∧ w ∈ a :: b :: L ∧
      (a :: b :: L).idxOf w = (a :: b :: L).idxOf v + 1
    rcases List.mem_cons.mp hm with he | hm
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      simp [List.idxOf_cons_ne _ (show v ≠ w from fun e => ha (e ▸ List.mem_cons_self ..))]
    · obtain ⟨hv, hw, hr⟩ := ih b ht hm
      have hav : a ≠ v := fun e => ha (e ▸ hv)
      have haw : a ≠ w := fun e => ha (e ▸ hw)
      exact ⟨List.mem_cons_of_mem _ hv, List.mem_cons_of_mem _ hw, by
        rw [List.idxOf_cons_ne _ hav, List.idxOf_cons_ne _ haw]; exact congrArg Nat.succ hr⟩

variable (x : V → ℕ)

private noncomputable def shade (t : Track V) : V → Fin 4 :=
  if h : t.Nice x then h.2.choose else fun _ => 0

private theorem shade_increases {t : Track V} (ht : t.Nice x) {v w : V}
    (hv : v ∈ t.vs) (hw : w ∈ t.vs) (hp : pos t v < pos t w)
    (hc : shade x t v = shade x t w) : x v < x w := by
  classical
  have H := ht.2.choose_spec (shade x t w)
  rw [List.pairwise_map, List.pairwise_filter, List.pairwise_iff_getElem] at H
  specialize H _ _ (List.idxOf_lt_length_iff.mpr hv) (List.idxOf_lt_length_iff.mpr hw) hp
  simp only [List.getElem_idxOf, beq_iff_eq] at H
  simpa only [shade, dif_pos ht] using H (by simpa [shade,ht] using hc) (by simp [shade,ht])

variable [Fintype V]

private noncomputable def pairs (i j : Track V) (v : V) : Finset (Fin 4 × Fin 4) :=
  (univ.filter fun z => z ∈ i.vs ∧ z ∈ j.vs ∧ pos i z ≤ pos i v ∧ pos j v ≤ pos j z).image
    fun z => (shade x i z, shade x j z)

private theorem mem_pairs {i j : Track V} {v : V} {p : Fin 4 × Fin 4} :
    p ∈ pairs x i j v ↔ ∃ z, z ∈ i.vs ∧ z ∈ j.vs ∧ pos i z ≤ pos i v ∧ pos j v ≤ pos j z ∧
      (shade x i z, shade x j z) = p := by
  classical
  simp [pairs, and_assoc]

private noncomputable def height (i j : Track V) (v : V) : ℕ := max 1 (pairs x i j v).card

private theorem height_bounds (i j : Track V) (v : V) :
    1 ≤ height x i j v ∧ height x i j v ≤ 16 := by
  have h := (pairs x i j v).card_le_univ
  have e : Fintype.card (Fin 4 × Fin 4) = 16 := by simp
  exact ⟨le_max_left .., max_le (by decide) (e ▸ h)⟩

private theorem height_rises {i j : Track V} (hi : i.Nice x) (hj : j.Nice x) {v w : V}
    (hiv : v ∈ i.vs) (hjv : v ∈ j.vs) (hiw : w ∈ i.vs) (hjw : w ∈ j.vs)
    (h₁ : pos i v < pos i w) (h₂ : pos j w < pos j v) : height x i j v < height x i j w := by
  classical
  have sub : pairs x i j v ⊆ pairs x i j w := by
    intro c hc
    obtain ⟨z,hzi,hzj,h₃,h₄,rfl⟩ := (mem_pairs x).mp hc
    exact (mem_pairs x).mpr ⟨z,hzi,hzj,h₃.trans h₁.le,h₂.le.trans h₄,rfl⟩
  have contains (a : V) (hai : a ∈ i.vs) (haj : a ∈ j.vs) :
      (shade x i a, shade x j a) ∈ pairs x i j a :=
    (mem_pairs x).mpr ⟨a,hai,haj,le_rfl,le_rfl,rfl⟩
  have grow : (pairs x i j v).card < (pairs x i j w).card := by
    apply card_lt_card ((ssubset_iff_of_subset sub).mpr ⟨_, contains w hiw hjw, ?_⟩)
    intro hm
    obtain ⟨z,hzi,hzj,h₃,h₄,hc⟩ := (mem_pairs x).mp hm
    have hlt := shade_increases x hi hzi hiw (h₃.trans_lt h₁) (Prod.mk.inj hc).1
    exact hlt.not_gt (shade_increases x hj hjw hzj (h₂.trans_le h₄) (Prod.mk.inj hc).2.symm)
  have hpos := card_pos.mpr (show (pairs x i j v).Nonempty from ⟨_,contains v hiv hjv⟩)
  unfold height; omega

/-- Charge a switch, but not a continuation. -/
noncomputable def price (i j : Track V) (v : V) : ℕ :=
  if i = j then 0 else 47 + height x i j v - height x j i v

@[simp] theorem price_self (i : Track V) (v : V) : price x i i v = 0 := by simp [price]

theorem price_le (i j : Track V) (v : V) : price x i j v ≤ 62 := by
  have := height_bounds x i j v
  have := height_bounds x j i v
  unfold price; split <;> omega

theorem price_ge {i j : Track V} (hne : i ≠ j) (v : V) : 32 ≤ price x i j v := by
  have := height_bounds x i j v
  have := height_bounds x j i v
  rw [price, if_neg hne]; omega

/-- Swapping two incoming edges at the same vertex costs at most 94. -/
theorem price_swap (i j k l : Track V) (v : V) :
    price x j k v + price x i l v ≤ price x i k v + price x j l v + 94 := by
  have upper₁ := price_le x j k v
  have upper₂ := price_le x i l v
  by_cases e₁ : i = k
  · subst k
    by_cases e₂ : j = l
    · subst l
      have := height_bounds x i j v
      have := height_bounds x j i v
      by_cases h : i = j
      · simp [h]
      · simp [price, h, Ne.symm h]; omega
    · have := price_ge x e₂ v; omega
  · have := price_ge x e₁ v; omega

/-- The two turns at the ends of oppositely directed segments cost at least 96. -/
theorem price_return {i j : Track V} (hi : i.Nice x) (hj : j.Nice x) (hne : i ≠ j) {v w : V}
    (hiv : v ∈ i.vs) (hjv : v ∈ j.vs) (hiw : w ∈ i.vs) (hjw : w ∈ j.vs)
    (h₁ : pos i v < pos i w) (h₂ : pos j w < pos j v) :
    96 ≤ price x j i v + price x i j w := by
  have := height_rises x hi hj hiv hjv hiw hjw h₁ h₂
  have := height_rises x hj hi hjw hiw hjv hiv h₂ h₁
  simp only [price, if_neg hne, if_neg hne.symm]; omega

end EG184.TrackCycle
