import FormalConjecturesUtil

/-! # Splitting directed transition words into cycles -/

namespace Erdos184.Turns

/-- A nonempty word, used with cyclic adjacency from the last letter back to the first. -/
structure Word (α : Type*) where
  start : α
  rest : List α

namespace Word

variable {α β γ : Type*}

def entries (w : Word α) := w.start :: w.rest

@[ext]
theorem ext' {p q : Word α} (h : p.entries = q.entries) : p = q := by
  cases p; cases q; simpa [entries] using h

def join (p q : Word α) : Word α := ⟨p.start, p.rest ++ q.entries⟩

@[simp] theorem entries_join (p q : Word α) : (join p q).entries = p.entries ++ q.entries := rfl
@[simp] theorem start_join (p q : Word α) : (join p q).start = p.start := rfl

theorem join_assoc (p q r : Word α) : (p.join q).join r = p.join (q.join r) := by
  ext1; simp

private def lastRec (x : α) : List α → α
  | [] => x
  | y :: l => lastRec y l

def last (w : Word α) := lastRec w.start w.rest

private theorem lastRec_append (x y : α) (u v : List α) :
    lastRec x (u ++ y :: v) = lastRec y v := by
  induction u generalizing x with
  | nil => rfl
  | cons _ _ ih => exact ih _

@[simp] theorem last_join (p q : Word α) : (p.join q).last = q.last := lastRec_append ..

private def links (x : α) : List α → List (α × α)
  | [] => []
  | y :: l => (x, y) :: links y l

def linear (w : Word α) := links w.start w.rest

def turns (w : Word α) := w.linear ++ [(w.last, w.start)]

private theorem links_append (x y : α) (u v : List α) :
    links x (u ++ y :: v) = links x u ++ (lastRec x u, y) :: links y v := by
  induction u generalizing x with
  | nil => rfl
  | cons a l ih => simp [links, lastRec, ih]

@[simp] theorem linear_join (p q : Word α) :
    (p.join q).linear = p.linear ++ (p.last, q.start) :: q.linear := links_append ..

theorem turns_join (p q : Word α) :
    (p.join q).turns = (p.linear ++ [(p.last, q.start)]) ++ (q.linear ++ [(q.last, p.start)]) := by
  simp [turns, List.append_assoc]

theorem turnPerm_flip (p q : Word α) : (p.join q).turns.Perm (q.join p).turns := by
  rw [turns_join, turns_join]
  apply List.perm_append_comm

/-- A generic local transition cost. -/
def cost (c : α → α → ℕ) (w : Word α) : ℕ :=
  (w.turns.map (Function.uncurry c)).sum

/-- Compatibility of the endpoints of cyclically successive darts. -/
def Aligned (s t : α → β) (w : Word α) : Prop :=
  ∀ e ∈ w.turns, t e.1 = s e.2

/-- A simple word has only one departure from each vertex. -/
def Simple (s : α → β) (w : Word α) : Prop := (w.entries.map s).Nodup

private theorem factor_aux (s : α → β) (l : List α) (h : ¬ (l.map s).Nodup) :
    ∃ z : List α, ∃ p q : Word α, l = z ++ (p.join q).entries ∧ s p.start = s q.start := by
  classical
  induction l with
  | nil => simp at h
  | cons x l ih =>
    by_cases h' : s x ∈ l.map s
    · obtain ⟨y, hy, hxy⟩ := List.mem_map.mp h'
      obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
      exact ⟨[], ⟨x, a⟩, ⟨y, b⟩, rfl, hxy.symm⟩
    · have h'' : ¬ (l.map s).Nodup := by simpa [h'] using h
      obtain ⟨z,p,q,hl,hs⟩ := ih h''
      exact ⟨x::z,p,q,by simp only [hl, List.cons_append],hs⟩

/-- Cut at two departures from a repeated source, rotating the initial word as needed. -/
theorem cut (s : α → β) (w : Word α) (h : ¬w.Simple s) :
    ∃ p q : Word α, w.entries.Perm (p.join q).entries ∧
      w.turns.Perm (p.join q).turns ∧ s p.start = s q.start := by
  obtain ⟨z,p,q,hl,hs⟩ := factor_aux s w.entries h
  cases z with
  | nil =>
    have hw : w = p.join q := ext' hl
    exact ⟨p,q,hw ▸ List.Perm.refl _,hw ▸ List.Perm.refl _,hs⟩
  | cons z zs =>
    let r : Word α := ⟨z,zs⟩
    have hw : w = r.join (p.join q) := ext' hl
    refine ⟨p,q.join r,?_,?_,hs⟩
    · rw [hw, ← join_assoc p q r]
      simpa only [entries_join] using (List.perm_append_comm (l₁ := r.entries)
        (l₂ := (p.join q).entries))
    · rw [hw, ← join_assoc p q r]
      exact turnPerm_flip _ _

private theorem aligned_cut (s t : α → β) {p q : Word α} (h : (p.join q).Aligned s t)
    (hs : s p.start = s q.start) : p.Aligned s t ∧ q.Aligned s t := by
  unfold Aligned at *
  rw [turns_join] at h
  simp only [List.mem_append, List.mem_singleton, forall_and, or_imp,
    forall_eq] at h
  constructor <;> intro e he
  · rcases List.mem_append.1 he with he | he
    · exact h.1.1 _ he
    · rw [List.mem_singleton.mp he, hs]; exact h.1.2
  · rcases List.mem_append.1 he with he | he
    · exact h.2.1 _ he
    · rw [List.mem_singleton.mp he, ← hs]; exact h.2.2

/-- Any bound on the increase of cost from interchanging two transitions propagates to a
complete splitting into simple directed cycles. Each extra piece costs at most `K`. -/
theorem split (s t : α → β) (c : α → α → ℕ) (K : ℕ)
    (swap : ∀ a b x y, t a = s x → t b = s y → s x = s y →
      c a y + c b x ≤ c a x + c b y + K)
    (w : Word α) (hw : w.Aligned s t) :
    ∃ P : List (Word α), P ≠ [] ∧ (P.flatMap entries).Perm w.entries ∧
      (∀ p ∈ P, p.Aligned s t ∧ p.Simple s) ∧
      (P.map (cost c)).sum + K ≤ w.cost c + K * P.length := by
  classical
  by_cases h : w.Simple s
  · refine ⟨[w], by simp, by simp, by simpa using And.intro hw h, by simp⟩
  · obtain ⟨p,q,hents,hturns,hs⟩ := cut s w h
    have hpq : (p.join q).Aligned s t := fun e he => hw _ (hturns.mem_iff.mpr he)
    obtain ⟨hp, hq⟩ := aligned_cut s t hpq hs
    have hlen : w.entries.length = p.entries.length + q.entries.length := by
      simpa using hents.length_eq
    have hlt₁ : p.entries.length < w.entries.length := by
      have : 0 < q.entries.length := by simp [entries]
      omega
    have hlt₂ : q.entries.length < w.entries.length := by
      have : 0 < p.entries.length := by simp [entries]
      omega
    obtain ⟨P,hPne,hPmem,hP,hPc⟩ := split s t c K swap p hp
    obtain ⟨Q,hQne,hQmem,hQ,hQc⟩ := split s t c K swap q hq
    refine ⟨P ++ Q, by simp [hPne], ?_, ?_, ?_⟩
    · rw [List.flatMap_append]
      exact (hPmem.append hQmem).trans hents.symm
    · intro r hr
      exact (List.mem_append.mp hr).elim (hP r) (hQ r)
    · have hwgt : w.cost c = (p.join q).cost c := (hturns.map _).sum_eq
      have ha : t p.last = s q.start := hpq (p.last, q.start) (by simp [turns_join])
      have hb : t q.last = s p.start := hpq (q.last, p.start) (by simp [turns_join])
      have himp := swap _ _ _ _ ha hb hs.symm
      have hweight : p.cost c + q.cost c ≤ w.cost c + K := by
        rw [hwgt]
        simp only [cost, turns, linear_join, last_join, start_join, List.map_append, List.sum_append,
          List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Function.uncurry_apply_pair]
        omega
      simp only [List.map_append, List.sum_append, List.length_append, Nat.mul_add]
      omega
termination_by w.entries.length

private theorem zip_links (x y : α) (a : List α) :
    (x :: a).zip (a ++ [y]) = links x a ++ [(lastRec x a, y)] := by
  induction a generalizing x with
  | nil => rfl
  | cons h tl ih => simpa only [List.cons_append, List.zip_cons_cons, links, lastRec] using (
      congrArg (List.cons (x,h)) (ih h))

theorem turns_eq_zip (w : Word α) : w.turns = w.entries.zip (w.entries.rotate 1) := by
  rw [entries, List.rotate_cons_succ, List.rotate_zero, zip_links]; rfl

private theorem zip_map_self (f : α → β) (l : List α) :
    l.zip (l.map f) = l.map (fun a ↦ (a,f a)) := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The letters in an orbit, with their actual transition pairs. -/
private theorem exists_orbit [Fintype α] (p : Equiv.Perm α) (x : α) :
    ∃ w : Word α, w.entries.Nodup ∧ (∀ y, y ∈ w.entries ↔ p.SameCycle x y) ∧
      w.turns = w.entries.map (fun a ↦ (a,p a)) := by
  classical
  by_cases hx : p x = x
  · refine ⟨⟨x,[]⟩, by simp [entries], ?_, by simp [turns,linear,links,last,lastRec,entries,hx]⟩
    intro y
    simp only [entries, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨by rintro rfl; exact .rfl, fun h => (h.eq_of_left hx).symm⟩
  · have hx' : x ∈ p.support := Equiv.Perm.mem_support.mpr hx
    obtain ⟨y,l,hl⟩ := List.exists_cons_of_ne_nil (l := p.toList x) (by simpa using hx')
    let w : Word α := ⟨y,l⟩
    have hw : w.entries = p.toList x := hl.symm
    refine ⟨w, hw ▸ p.nodup_toList _, ?_, ?_⟩
    · intro z
      simp only [hw, Equiv.Perm.mem_toList_iff, hx', and_true]
    · rw [turns_eq_zip, hw, ← zip_map_self]
      congr 1
      rw [← List.pmap_next_eq_rotate_one _ (p.nodup_toList x)]
      apply List.ext_getElem (by simp)
      intro i _ _
      simp only [List.getElem_map, List.getElem_pmap]
      apply p.next_toList_eq_apply

/-- Encode a permutation on an invariant set as a list of nonempty transition words. -/
theorem cycles_subset [Fintype α] (f : Equiv.Perm α) (S : Finset α)
    (hS : ∀ a ∈ S, ∀ b, f.SameCycle a b → b ∈ S) :
    ∃ W : List (Word α), (W.flatMap entries).Perm S.toList ∧
      (∀ w ∈ W, w.turns = w.entries.map (fun a ↦ (a,f a))) := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · exact ⟨[],by simp,by simp⟩
  obtain ⟨w,hnd,hm,hlink⟩ := exists_orbit f x
  let A := w.entries.toFinset
  have hAm : ∀ y, y ∈ A ↔ f.SameCycle x y := by simpa [A] using hm
  have hsub : A ⊆ S := fun y hy => hS _ hx y ((hAm y).mp hy)
  have hA : A.Nonempty := ⟨x,(hAm _).mpr .rfl⟩
  have hlt : (S \ A).card < S.card := Finset.card_lt_card (Finset.sdiff_ssubset hsub hA)
  obtain ⟨U,hu,hum⟩ := cycles_subset f (S \ A) (by
    intro a ha b hab
    obtain ⟨ha,ha'⟩ := Finset.mem_sdiff.mp ha
    refine Finset.mem_sdiff.mpr ⟨hS a ha b hab, fun hb => ha' ?_⟩
    exact (hAm a).mpr <| ((hAm b).mp hb).trans hab.symm)
  refine ⟨w::U,?_,?_⟩
  · simp only [List.flatMap_cons]
    apply (List.Perm.append_left _ hu).trans
    apply (List.perm_ext_iff_of_nodup ?_ S.nodup_toList).mpr
    · intro a
      simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
      by_cases h : a ∈ A
      · simp [h, hsub h, (by simpa [A] using h : a ∈ w.entries)]
      · have : a ∉ w.entries := by simpa [A] using h
        simp [h,this]
    · rw [List.nodup_append]
      refine ⟨hnd,Finset.nodup_toList _,?_⟩
      intro a ha b hb hab
      subst b
      exact (Finset.mem_sdiff.mp <| Finset.mem_toList.mp hb).2 <| by simpa [A] using ha
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact hlink
    · exact hum u hu
termination_by S.card

/-- Encode all orbits of a permutation. -/
theorem cycles [Fintype α] (f : Equiv.Perm α) :
    ∃ W : List (Word α), (W.flatMap entries).Perm Finset.univ.toList ∧
      (∀ w ∈ W, w.turns = w.entries.map (fun a ↦ (a,f a))) :=
  cycles_subset f Finset.univ (by simp)

end Word
end Erdos184.Turns
