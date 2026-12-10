import Submission.OuterData

/-!
# Pair the crossing ports at a fixed exterior vertex

Read the neighbors in each class in increasing order, two at a time. An
ordered pair is used only to orient a triple; the actual edges are unordered.
-/

namespace EG184.OuterBuild

/-- The consecutive disjoint pairs of a list, starting at the front. -/
def pairs : List ℕ → Finset (ℕ × ℕ)
  | [] | [_] => ∅
  | x :: y :: l => insert (x, y) (pairs l)

/-- There is only one slot for an unpaired neighbor. -/
def residue : List ℕ → Option ℕ
  | [] => none
  | [x] => some x
  | _ :: _ :: l => residue l

abbrev Uses (q : ℕ × ℕ) (v : ℕ) := v = q.1 ∨ v = q.2

theorem pair_spec : ∀ (l : List ℕ), l.Nodup → ∀ q ∈ pairs l,
    q.1 ∈ l ∧ q.2 ∈ l ∧ q.1 ≠ q.2
  | [], _, _, h | [_], _, _, h => by simp [pairs] at h
  | x :: y :: l, hn, q, h => by
    obtain ⟨hx, hy, hl⟩ := (show x ≠ y ∧ x ∉ l ∧ l.Nodup from by
      simp only [List.nodup_cons, List.mem_cons, not_or] at hn; tauto)
    rcases Finset.mem_insert.mp h with rfl | h
    · exact ⟨by simp, by simp, hx⟩
    · obtain ⟨h₁, h₂, h₃⟩ := pair_spec l hl q h
      exact ⟨by simp [h₁], by simp [h₂], h₃⟩

theorem used_mem {l : List ℕ} (hn : l.Nodup) {q : ℕ × ℕ} (hq : q ∈ pairs l)
    {v : ℕ} (hv : Uses q v) : v ∈ l := by
  obtain ⟨h₁, h₂, _⟩ := pair_spec l hn q hq
  rcases hv with rfl | rfl <;> assumption

theorem use_unique : ∀ (l : List ℕ), l.Nodup → ∀ q ∈ pairs l, ∀ r ∈ pairs l,
    ∀ v, Uses q v → Uses r v → q = r
  | [], _, _, h, _, _, _, _, _ | [_], _, _, h, _, _, _, _, _ => by simp [pairs] at h
  | x :: y :: l, hn, q, hq, r, hr, v, h₁, h₂ => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    have excl {p : ℕ × ℕ} (hp : p ∈ pairs l) (hv : Uses p v) (h : Uses (x,y) v) : False := by
      have hm := used_mem hn.2.2 hp hv
      rcases h with rfl | rfl
      · exact hn.1.2 hm
      · exact hn.2.1 hm
    rcases Finset.mem_insert.mp hq with rfl | hq <;> rcases Finset.mem_insert.mp hr with rfl | hr
    · rfl
    · exact (excl hr h₂ h₁).elim
    · exact (excl hq h₁ h₂).elim
    · exact use_unique l hn.2.2 q hq r hr v h₁ h₂

theorem covered : ∀ (l : List ℕ) (v : ℕ), v ∈ l →
    residue l = some v ∨ ∃ q ∈ pairs l, Uses q v
  | [], _, h => by simp at h
  | [x], v, h => by obtain rfl := List.mem_singleton.mp h; exact Or.inl rfl
  | x :: y :: l, v, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr ⟨_, Finset.mem_insert_self .., Or.inl rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact Or.inr ⟨_, Finset.mem_insert_self .., Or.inr rfl⟩
    rcases covered l v h with h | ⟨q, hq, hv⟩
    · exact Or.inl h
    · exact Or.inr ⟨q, Finset.mem_insert_of_mem hq, hv⟩

theorem residue_mem : ∀ (l : List ℕ) {v : ℕ}, residue l = some v → v ∈ l
  | [], _, h => by simp [residue] at h
  | [_], _, h => by simpa [residue, eq_comm] using h
  | _ :: _ :: l, v, h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (residue_mem l h))

theorem residue_unused : ∀ (l : List ℕ), l.Nodup → ∀ {v : ℕ}, residue l = some v →
    ∀ q ∈ pairs l, ¬Uses q v
  | [], _, _, _, _, h | [_], _, _, _, _, h => by simp [pairs] at h
  | x :: y :: l, hn, v, h, q, hq => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hn
    rcases Finset.mem_insert.mp hq with rfl | hq
    · have hv := residue_mem l h
      rintro (rfl | rfl)
      · exact hn.1.2 hv
      · exact hn.2.1 hv
    · exact residue_unused l hn.2.2 h q hq

noncomputable section
variable (g : Region)

def neighbors (b : ℕ) (U : Finset ℕ) := (N g.F U b).sort (· ≤ ·)

theorem neighbors_nodup (b : ℕ) (U : Finset ℕ) : (neighbors g b U).Nodup := Finset.sort_nodup ..

@[simp] theorem mem_neighbors {x b : ℕ} {U : Finset ℕ} :
    x ∈ neighbors g b U ↔ x ∈ U ∧ ed b x ∈ g.F := by simp [neighbors, N]

def triples : Finset Trip :=
  g.X.biUnion fun b => g.us.biUnion fun U =>
    (pairs (neighbors g b U)).image (fun (q : ℕ × ℕ) => (q.1, b, q.2))

theorem mem_triples {t : Trip} : t ∈ triples g ↔ t.b ∈ g.X ∧
    ∃ U ∈ g.us, (t.x, t.y) ∈ pairs (neighbors g t.b U) := by
  constructor
  · intro h
    obtain ⟨b, hb, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨U, hU, h⟩ := Finset.mem_biUnion.mp h
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp h
    exact ⟨hb, U, hU, hq⟩
  · rintro ⟨hb, U, hU, hq⟩
    exact Finset.mem_biUnion.mpr ⟨_, hb, Finset.mem_biUnion.mpr ⟨_, hU,
      Finset.mem_image.mpr ⟨_, hq, rfl⟩⟩⟩

theorem triple_info {t : Trip} (ht : t ∈ triples g) : t.b ∈ g.X ∧
    ∃ U ∈ g.us, t.x ∈ U ∧ t.y ∈ U ∧ ed t.b t.x ∈ g.F ∧ ed t.b t.y ∈ g.F ∧ t.x ≠ t.y := by
  obtain ⟨hb, U, hU, hq⟩ := (mem_triples g).mp ht
  obtain ⟨hx, hy, hxy⟩ := pair_spec _ (neighbors_nodup g ..) _ hq
  obtain ⟨hx, he⟩ := (mem_neighbors g).mp hx
  obtain ⟨hy, hf⟩ := (mem_neighbors g).mp hy
  exact ⟨hb, U, hU, hx, hy, he, hf, hxy⟩

theorem triple_use {t : Trip} (ht : t ∈ triples g) {v : ℕ} (hv : Uses (t.x,t.y) v) :
    (∃ U ∈ g.us, v ∈ U) ∧ t.b ∈ N g.F g.X v := by
  obtain ⟨hb, U, hU, hx, hy, he, hf, _⟩ := triple_info g ht
  refine ⟨⟨U,hU, ?_⟩, Finset.mem_filter.mpr ⟨hb, ?_⟩⟩
  · rcases hv with rfl | rfl <;> assumption
  · rw [show ed v t.b = ed t.b v from Sym2.eq_swap]
    rcases hv with rfl | rfl <;> assumption

theorem triple_unique {t r : Trip} (ht : t ∈ triples g) (hr : r ∈ triples g)
    (hb : t.b = r.b) {v : ℕ} (htv : Uses (t.x,t.y) v) (hrv : Uses (r.x,r.y) v) : t = r := by
  obtain ⟨_, U, hU, hq⟩ := (mem_triples g).mp ht
  obtain ⟨_, V, hV, hk⟩ := (mem_triples g).mp hr
  have hu := ((mem_neighbors g).mp (used_mem (neighbors_nodup g ..) hq htv)).1
  have hv := ((mem_neighbors g).mp (used_mem (neighbors_nodup g ..) hk hrv)).1
  have : U = V := (g.part_eq hU hu).symm.trans (g.part_eq hV hv)
  subst V
  rw [← hb] at hk
  have hp := use_unique _ (neighbors_nodup g ..) _ hq _ hk _ htv hrv
  have hx := congrArg (fun p : ℕ × ℕ => p.1) hp
  have hy := congrArg (fun p : ℕ × ℕ => p.2) hp
  exact Prod.ext hx (Prod.ext hb hy)

def tripleData : TripleData g where
  tr := triples g
  ports t ht := by
    obtain ⟨hb, U, hU, hx, hy, _, _, hxy⟩ := triple_info g ht
    exact ⟨hxy, hb, U, hU, hx, hy⟩
  load v := by
    classical
    let A := (triples g).filter fun t => v = t.x ∨ v = t.y
    change A.card ≤ g.D
    by_cases h : A.Nonempty
    · obtain ⟨t, ht⟩ := h
      obtain ⟨ht, hv⟩ := Finset.mem_filter.mp ht
      obtain ⟨⟨U,hU,hu⟩, _⟩ := triple_use g ht hv
      refine (Finset.card_le_card_of_injOn Trip.b (t := N g.F g.X v) ?_ ?_).trans (g.cls.degree U hU v hu)
      · intro r hr
        exact (triple_use g (Finset.mem_filter.mp hr).1 (Finset.mem_filter.mp hr).2).2
      · intro r hr t ht he
        obtain ⟨hr, hrv⟩ := Finset.mem_filter.mp hr
        obtain ⟨ht, htv⟩ := Finset.mem_filter.mp ht
        exact triple_unique g hr ht he hrv htv
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  center U _ b := by
    classical
    apply Finset.card_le_card_of_injOn Trip.x
    · intro t ht; exact (Finset.mem_filter.mp ht).2.2
    · intro t ht r hr he
      obtain ⟨ht, htb, _⟩ := Finset.mem_filter.mp ht
      obtain ⟨hr, hrb, _⟩ := Finset.mem_filter.mp hr
      exact triple_unique g ht hr (htb.trans hrb.symm) (Or.inl rfl) (Or.inl he)

end
end EG184.OuterBuild
