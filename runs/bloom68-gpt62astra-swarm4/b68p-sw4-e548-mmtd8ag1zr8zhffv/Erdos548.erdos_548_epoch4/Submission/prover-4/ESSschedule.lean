import Submission.ESSbase

/-! # Re-rooted permutation-scan schedule by last-leaf deletion -/
namespace ESS

private def bump (i x : ℕ) := if x = i then i+1 else x
private theorem bump_small {i x : ℕ} (h : x < i) : bump i x = x := if_neg (by omega)
private theorem bump_self (i : ℕ) : bump i i = i+1 := if_pos rfl
private theorem bump_range (i : ℕ) : (List.range i).map (bump i) = List.range i := by
  conv_rhs => rw [← List.map_id (l := List.range i)]
  apply List.map_congr_left
  intro x hx
  exact bump_small (List.mem_range.mp hx)

private theorem bump_perm (i : ℕ) :
    (((List.range (i+1)).map (bump i)) ++ [i]).Perm (List.range (i+2)) := by
  rw [(@List.range_succ i), List.map_append, bump_range, List.map_singleton, bump_self,
    (@List.range_succ (i+1)), (@List.range_succ i)]
  simp only [List.append_assoc, List.singleton_append]
  exact (List.Perm.swap _ _ []).append_left _

private theorem reach_mono (p : ℕ → ℕ) (steps : List (ℕ × ℕ)) {L M : List ℕ}
    (h : ReachSchedule p L steps) (hl : ∀ a∈L, a∈M) : ReachSchedule p M steps := by
  induction steps generalizing L M with
  | nil => trivial
  | cons bv s ih =>
    rcases bv with ⟨b,v⟩
    refine ⟨hl _ h.1, ih h.2 ?_⟩
    intro a ha; simp only [List.mem_cons] at ha ⊢; exact ha.imp_right (hl a)

private theorem reach_rename {p q fb fv : ℕ → ℕ} (steps : List (ℕ × ℕ))
    {L : List ℕ} (hr : ReachSchedule q L steps)
    (hc : ∀ b v, (b,v)∈steps → p (fb b) = fv (q b)) :
    ReachSchedule p (L.map fv) (steps.map (Prod.map fb fv)) := by
  induction steps generalizing L with
  | nil => trivial
  | cons bv s ih =>
    rcases bv with ⟨b,v⟩
    constructor
    · rw [hc b v (by simp)]
      exact List.mem_map_of_mem hr.1
    · apply ih hr.2
      intro b' v' hh
      exact hc b' v' (by simp [hh])

private theorem reach_snoc {p : ℕ → ℕ} (steps : List (ℕ × ℕ)) {L : List ℕ}
    {b v : ℕ} (hr : ReachSchedule p L steps) (ha : p b ∈ L ∨ p b ∈ steps.map Prod.snd) :
    ReachSchedule p L (steps ++ [(b,v)]) := by
  induction steps generalizing L with
  | nil => exact ⟨by simpa using ha, trivial⟩
  | cons bv s ih =>
    rcases bv with ⟨c,z⟩
    refine ⟨hr.1, ih hr.2 ?_⟩
    simp only [List.map_cons, List.mem_cons] at ha ⊢
    tauto

private theorem block_le {p : ℕ → ℕ} {m : ℕ} (s : Schedule p m) {b v} (h : (b,v) ∈ s.steps) : b ≤ m := by
  have := s.blocks.mem_iff.mp (List.mem_map_of_mem (f := Prod.fst) h)
  simpa using this

private theorem vert_le {p : ℕ → ℕ} {m : ℕ} (s : Schedule p m) {b v} (h : (b,v) ∈ s.steps) : v ≤ m+1 := by
  have := s.verts.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_map_of_mem (f := Prod.snd) h))
  have hh : v < m + 2 := by simpa using this
  omega

private theorem map_fst_rename (steps : List (ℕ × ℕ)) (fb fv : ℕ → ℕ) :
    (steps.map (Prod.map fb fv)).map Prod.fst = (steps.map Prod.fst).map fb := by
  simp [List.map_map, Function.comp_def, Prod.map]
private theorem map_snd_rename (steps : List (ℕ × ℕ)) (fb fv : ℕ → ℕ) :
    (steps.map (Prod.map fb fv)).map Prod.snd = (steps.map Prod.snd).map fv := by
  simp [List.map_map, Function.comp_def, Prod.map]

/-- Delete the last old vertex and relabel the marker. If the deleted vertex is the new root, read its parent first; otherwise put it back as the final ordinary delimiter. -/
theorem exists_schedule (p : ℕ → ℕ) (hp : ∀ i, p i ≤ i) (m : ℕ) : Nonempty (Schedule p m) := by
  induction m generalizing p with
  | zero =>
    have h : p 0 = 0 := by have := hp 0; omega
    exact ⟨⟨[(0,1)], by simp [ReachSchedule], by simp [List.range_succ],
      by simp [List.range_succ, h], by simp +contextual [h]⟩⟩
  | succ m ih =>
    let u := p (m+1)
    by_cases hu : u = m+1
    · obtain ⟨s⟩ := ih p hp
      let fv := bump (m+1)
      let steps := (m+1, p m) :: s.steps.map (Prod.map id fv)
      have hfv (x) (hx : x ≤ m) : fv x = x := bump_small (by omega)
      have hmap := reach_rename (p := p) (fb := id) (fv := fv) s.steps s.reach (by
        intro b v hb
        have h := block_le s hb
        exact (hfv _ ((hp _).trans h)).symm)
      have hr : ReachSchedule p [p (m+1)] steps := by
        refine ⟨by simp, reach_mono _ _ hmap ?_⟩
        intro a ha
        have he : a = p m := by simpa [hfv _ (hp _)] using ha
        simp [he]
      refine ⟨⟨steps, hr, ?_, ?_, ?_⟩⟩
      · change ((m+1) :: (s.steps.map (Prod.map id fv)).map Prod.fst).Perm _
        rw [map_fst_rename, List.map_id, (@List.range_succ (m+1))]
        exact (s.blocks.cons _).trans (List.perm_append_singleton _ _).symm
      · change (p (m+1) :: p m :: (s.steps.map (Prod.map id fv)).map Prod.snd).Perm _
        change p (m+1) = m+1 at hu
        rw [hu, map_snd_rename]
        have h := s.verts.map fv
        simp only [List.map_cons, hfv _ (hp _)] at h
        exact ((h.cons (m+1)).trans (List.perm_append_singleton _ _).symm).trans (bump_perm (m+1))
      · intro b v hb
        rcases List.mem_cons.mp hb with he | he
        · cases he
          exact Or.inr (Or.inr ⟨m, by omega, Or.inr ⟨rfl, hu⟩⟩)
        · rcases List.mem_map.mp he with ⟨⟨a,z⟩, haz, heq⟩
          cases heq
          have ha := block_le s haz
          have hpa := (hp a).trans ha
          rcases s.edge _ _ haz with ⟨h0,hz⟩ | ⟨hz,h0⟩ | ⟨t,ht,⟨ha',hz⟩ | ⟨hz,ha'⟩⟩
          · exact Or.inl ⟨h0, by rw [hz]; exact bump_self _⟩
          · omega
          · exact Or.inr (Or.inr ⟨t, by omega, Or.inl ⟨ha', by rw [hfv _ (by omega), hz]⟩⟩)
          · exact Or.inr (Or.inr ⟨t, by omega, Or.inr ⟨by rw [hfv _ (by have := hp t; omega), hz], ha'⟩⟩)
    · have hum : u ≤ m := by have := hp (m+1); dsimp [u] at *; omega
      let q := Function.update p m u
      have q_eq (a) (ha : a < m) : q a = p a := Function.update_of_ne (by omega) ..
      have qm : q m = u := Function.update_self ..
      have hq (a) : q a ≤ a := by
        by_cases h : a = m
        · simpa [h, qm] using hum
        · rw [show q a = p a from Function.update_of_ne h ..]; apply hp
      obtain ⟨s⟩ := ih q hq
      let fb := bump m
      let fv := bump (m+1)
      let delta := s.steps.map (Prod.map fb fv)
      have hfv (x) (hx : x ≤ m) : fv x = x := bump_small (by omega)
      have hfb (b) (hb : b ≤ m) : p (fb b) = q b := by
        by_cases h : b = m
        · subst b; rw [qm]; change p (bump m m) = p (m+1); rw [bump_self]
        · rw [show fb b = b from bump_small (by omega), q_eq _ (by omega)]
      have hmap := reach_rename (p := p) (fb := fb) (fv := fv) s.steps s.reach (by
        intro b v hb
        have h := block_le s hb
        rw [hfb b h, hfv _ ((hq _).trans h)])
      have hroot : fv (q m) = p (m+1) := by rw [hfv _ (hq _), qm]
      have hr : ReachSchedule p [p (m+1)] delta := by simpa [hroot, delta] using hmap
      have hvperm : (p (m+1) :: delta.map Prod.snd).Perm ((List.range (m+2)).map fv) := by
        have hh := s.verts.map fv
        change (p (m+1) :: (s.steps.map (Prod.map fb fv)).map Prod.snd).Perm _
        rw [map_snd_rename]; simpa only [List.map_cons, hroot] using hh
      refine ⟨⟨delta ++ [(m,m+1)], reach_snoc _ hr ?_, ?_, ?_, ?_⟩⟩
      · have hh : p m ∈ (List.range (m+2)).map fv := by
          exact List.mem_map.mpr ⟨p m, List.mem_range.mpr (by have := hp m; omega), hfv _ (hp _)⟩
        simpa [List.mem_cons] using hvperm.mem_iff.mpr hh
      · simp only [List.map_append, List.map_singleton]
        rw [show delta.map Prod.fst = (s.steps.map Prod.fst).map fb from map_fst_rename ..]
        exact ((s.blocks.map fb).append_right [m]).trans (bump_perm m)
      · simp only [List.map_append, List.map_singleton]
        exact (hvperm.append_right [m+1]).trans (bump_perm (m+1))
      · intro b v hb
        rcases List.mem_append.mp hb with he | he
        · rcases List.mem_map.mp he with ⟨⟨a,z⟩,haz,heq⟩
          cases heq
          have ha := block_le s haz
          have hqa := (hq a).trans ha
          rcases s.edge _ _ haz with ⟨h0,hz⟩ | ⟨hz,h0⟩ | ⟨t,ht,⟨ha',hz⟩ | ⟨hz,ha'⟩⟩
          · exact Or.inl ⟨(hfb a ha).trans h0, by rw [hz]; exact bump_self _⟩
          · omega
          · exact Or.inr (Or.inr ⟨t, by omega, Or.inl ⟨(hfb a ha).trans (ha'.trans (q_eq t ht)), by rw [hfv _ (by omega), hz]⟩⟩)
          · exact Or.inr (Or.inr ⟨t, by omega, Or.inr ⟨by rw [hfv _ (by have := hq t; omega), hz, q_eq t ht], (hfb a ha).trans ha'⟩⟩)
        · have h : (b,v) = (m,m+1) := by simpa using he
          cases h
          exact Or.inr (Or.inr ⟨m, by omega, Or.inl ⟨rfl, rfl⟩⟩)

end ESS
