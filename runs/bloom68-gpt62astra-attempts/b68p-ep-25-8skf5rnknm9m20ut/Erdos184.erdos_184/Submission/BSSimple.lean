import Submission.BipInterface

/-! A simple bipartite word has a two-step descent on each side. -/
namespace EG184.BS

/-- The two ends of an edge have opposite colors. -/
def BipOn (A : Finset ℕ) (E : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, s(x,y) ∈ E → (x ∈ A ↔ y ∉ A)

theorem BipOn.mono {A : Finset ℕ} {E F : Edges} (hb : BipOn A E) (hs : F ⊆ E) :
    BipOn A F := fun _ _ h => hb (hs h)

theorem tail_ne_nil {A : Finset ℕ} {x : ℕ} {t : List ℕ}
    (hb : BipOn A (cyclicEdges (x :: t)).toFinset) : t ≠ [] := by
  rintro rfl
  have h := hb (x := x) (y := x) (by simp [cyclicEdges])
  tauto

theorem three_le_length {A : Finset ℕ} {w : List ℕ} (hw : w ≠ [])
    (he : (cyclicEdges w).Nodup) (hb : BipOn A (cyclicEdges w).toFinset) : 3 ≤ w.length := by
  obtain ⟨x, t, rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil (tail_ne_nil hb)
  cases t with
  | nil => simp [cyclicEdges, Sym2.eq_swap] at he
  | cons z t => simp

/-- Position `k` steps ahead, wrapping at the end of the word. -/
private def ahead {n : ℕ} (i : Fin n) (k : ℕ) : Fin n :=
  ⟨(i.val + k) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem ahead_twice {n : ℕ} (i : Fin n) : ahead (ahead i 1) 1 = ahead i 2 := by
  apply Fin.ext
  simp [ahead, Nat.add_assoc]

private theorem ahead_two_ne {n : ℕ} (hn : 3 ≤ n) (i : Fin n) : ahead i 2 ≠ i := by
  intro h
  have he := congrArg Fin.val h
  change (i.val + 2) % n = i.val at he
  have hi := i.isLt
  by_cases hl : i.val + 2 < n
  · rw [Nat.mod_eq_of_lt hl] at he
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at he
    omega

private theorem edge_at (w : List ℕ) (i : Fin w.length) :
    s(w.get i, w.get (ahead i 1)) ∈ (cyclicEdges w).toFinset := by
  have hi : i.val < (cyclicEdges w).length := by simp [cyclicEdges]
  simpa [cyclicEdges, List.get_eq_getElem, List.getElem_rotate, ahead] using List.getElem_mem hi

private theorem desc_card (w : List ℕ) :
    desc w = (Finset.univ.filter fun i : Fin w.length => w.get (ahead i 2) < w.get i).card := by
  let v : List.Vector Bool w.length :=
    ⟨List.zipWith (fun a b : ℕ => decide (b < a)) w (w.rotate 2), by simp⟩
  change v.toList.count true = _
  rw [← Fin.card_filter_univ_eq_vector_get_eq_count]
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro i _
  simp [v, List.Vector.get, List.get_eq_getElem, List.getElem_rotate, ahead]

/-- From a maximum label on either side, taking two steps preserves its side
and changes the label, so strictly decreases it. -/
theorem two_le_desc {A : Finset ℕ} {w : List ℕ} (hn : w.Nodup) (hl : 3 ≤ w.length)
    (hb : BipOn A (cyclicEdges w).toFinset) : 2 ≤ desc w := by
  let color (i : Fin w.length) := decide (w.get i ∈ A)
  have flip (i : Fin w.length) : color (ahead i 1) = !(color i) := by
    have h := hb (edge_at w i)
    by_cases hi : w.get i ∈ A
    · simp [color, -List.get_eq_getElem, hi, h.mp hi]
    · have h' : w.get (ahead i 1) ∈ A := by by_contra hc; exact hi (h.mpr hc)
      simp [color, -List.get_eq_getElem, hi, h']
  have stay (i : Fin w.length) : color (ahead i 2) = color i := by
    rw [← ahead_twice, flip, flip, Bool.not_not]
  have pick (i : Fin w.length) :
      ∃ j, color j = color i ∧ w.get (ahead j 2) < w.get j := by
    let S := Finset.univ.filter fun j => color j = color i
    obtain ⟨j, hj, hmax⟩ := S.exists_max_image w.get ⟨i, by simp [S]⟩
    have hc := (Finset.mem_filter.mp hj).2
    have hnext : ahead j 2 ∈ S := by simp [S, stay, hc]
    exact ⟨j, hc, lt_of_le_of_ne (hmax _ hnext) fun he => ahead_two_ne hl j (hn.injective_get he)⟩
  let i : Fin w.length := ⟨0, by omega⟩
  obtain ⟨j, hj, hdj⟩ := pick i
  obtain ⟨k, hk, hdk⟩ := pick (ahead i 1)
  have hne : j ≠ k := by
    rintro rfl
    exact (Bool.eq_not_self (color i)).mp (hj.symm.trans (hk.trans (flip i)))
  rw [desc_card]
  exact Finset.one_lt_card.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩,
    k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdk⟩, hne⟩

end EG184.BS
