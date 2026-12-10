import Submission.Cover184Words

/-! # Injectively filling a single template

There are spare tokens of every needed type. A type represented more times
than the number of forbidden colors has an available uncolored (dummy) token
or a token with a fresh real color. Indeed the original graph has no repeated
edges, so a real token of a given type and color occurs at most once.
-/

namespace EG184.CoverPacking

variable {V : Type*}

theorem tracks_le {P S : Multiset (Token V)} (hle : P ≤ S) : tracks P ≤ tracks S := by
  obtain ⟨T,rfl⟩ := Multiset.le_iff_exists_add.mp hle
  simp only [tracks, Multiset.add_bind]; exact le_self_add

private theorem tokens_nodup (P : Multiset (Token V)) (hn : (tracks P).Nodup)
    (hr : ∀ t ∈ P, ∃ z, t.2 = some z) : P.Nodup := by
  induction P using Multiset.induction with
  | empty => simp
  | cons t P ih =>
    have hsum : (track t + tracks P).Nodup := by simpa only [tracks, Multiset.cons_bind] using hn
    obtain ⟨_, hdP, hdj⟩ := Multiset.nodup_add.mp hsum
    obtain ⟨z, hz⟩ := hr t (Multiset.mem_cons_self ..)
    have he : s(z,t.1.1) ∈ track t := by simp [track, hz]
    refine Multiset.nodup_cons.mpr ⟨?_, ih hdP (fun u hu => hr u (Multiset.mem_cons_of_mem hu))⟩
    intro h
    exact Multiset.disjoint_left.mp hdj he (Multiset.mem_of_le (Multiset.le_bind P h) he)

open scoped Classical in
private theorem get_fresh (P : Multiset (Token V)) (hn : (tracks P).Nodup)
    (k : V × V) (F : Finset V) (hmany : F.card < (keys P).count k) :
    ∃ t ∈ P, t.1 = k ∧ ∀ z ∈ F, t.2 ≠ some z := by
  classical
  by_contra! h
  let C := P.filter (fun t => k = t.1)
  have hc (t : Token V) (ht : t ∈ C) : ∃ z ∈ F, t = (k,some z) := by
    obtain ⟨hm,hk⟩ := Multiset.mem_filter.mp ht
    obtain ⟨z,hz,he⟩ := h t hm hk.symm
    exact ⟨z,hz,Prod.ext hk.symm he⟩
  have hnd := tokens_nodup C (Multiset.nodup_of_le (tracks_le (Multiset.filter_le ..)) hn) (by
    intro t ht; obtain ⟨z,_,rfl⟩ := hc t ht; exact ⟨z,rfl⟩)
  have hle : C ≤ F.val.map (fun z => (k,some z)) := (Multiset.le_iff_subset hnd).mpr (by
    intro t ht; obtain ⟨z,hz,rfl⟩ := hc t ht; exact Multiset.mem_map_of_mem _ hz)
  have hcard : C.card ≤ F.card := by simpa only [Multiset.card_map, Finset.card_def] using Multiset.card_le_card hle
  rw [keys, Multiset.count_map] at hmany
  exact (not_lt_of_ge hcard) hmany

open scoped Classical in
/-- Consume one token per slot, keeping an exact residual pool, in order.
Only real colors must not repeat: dummy tokens may repeat. -/
theorem fill (s : List (V × V)) (P : Multiset (Token V)) (R : Multiset (V × V))
    (he : keys P = (s : Multiset _) + R) (hn : (tracks P).Nodup)
    (hr : ∀ k ∈ s, s.length ≤ R.count k) :
    ∃ (L : List (Token V)) (S : Multiset (Token V)), P = (L : Multiset _) + S ∧
      L.map Prod.fst = s ∧ keys S = R ∧ (L.filterMap Prod.snd).Nodup := by
  classical
  induction s generalizing P R with
  | nil => exact ⟨[],P,by simp, rfl, by simpa using he, by simp⟩
  | cons k s ih =>
    obtain ⟨L,S,hpool,hkeys,hS,hd⟩ := ih P ({k} + R) (by
      rw [he, ← Multiset.cons_coe, Multiset.cons_add]; simp only [Multiset.singleton_add, Multiset.add_cons]) hn
      (by intro p hp; have := hr p (List.mem_cons_of_mem k hp); simp only [Multiset.count_add];
          simp only [List.length_cons] at this; omega)
    let F := (L.filterMap Prod.snd).toFinset
    have hlen : L.length = s.length := by simpa using congrArg List.length hkeys
    have hf : F.card ≤ s.length := ((List.toFinset_card_le _).trans (List.length_filterMap_le ..)).trans_eq hlen
    have hmany : F.card < (keys S).count k := by
      rw [hS, Multiset.count_add, Multiset.count_singleton_self]
      have := hr k (List.mem_cons_self ..); simp only [List.length_cons] at this; omega
    have hndS := Multiset.nodup_of_le (tracks_le (show S ≤ P by rw [hpool]; exact le_add_self)) hn
    obtain ⟨t,ht,hk,hfresh⟩ := get_fresh S hndS k F hmany
    have hins := Multiset.cons_erase ht
    have hrem : keys (S.erase t) = R := by
      have h := congrArg keys hins
      simp only [keys, Multiset.map_cons, hk] at h
      rw [show S.map Prod.fst = {k} + R from hS, Multiset.singleton_add] at h
      exact (Multiset.cons_inj_right k).mp h
    refine ⟨t::L, S.erase t, ?_, by simp [hk,hkeys], hrem, ?_⟩
    · rw [hpool, ← Multiset.cons_coe, Multiset.cons_add, ← Multiset.add_cons, hins]
    · cases hec : t.2 with
      | none => simpa [List.filterMap_cons, hec] using hd
      | some z =>
        simp only [List.filterMap_cons, hec, List.nodup_cons]
        exact ⟨fun hz => hfresh z (List.mem_toFinset.mpr hz) hec, hd⟩

end EG184.CoverPacking
